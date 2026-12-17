#!/usr/bin/env bash
# Usage: scripts/check-axioms.sh BUILD_LOG
#
# Reads the `#print axioms` output in BUILD_LOG. Lean can wrap one axiom list over several lines,
# so the script joins each list first. It fails if a list has an axiom outside the allowlist, or
# if a main theorem has no `#print axioms` output.
set -euo pipefail
log=$1

# Lean's three standard axioms, and the two specs that SparsePostQuantumRatchet-verify assumes
# for the HMAC and HKDF calls of libcrux. Lean prints the HKDF name with or without `spqr.`,
# depending on the open namespaces.
allowed='propext|Classical\.choice|Quot\.sound|libcrux_hmac\.hmac_sha256_tag32_spec|(spqr\.)?kdf\.hkdf_to_slice_spec'

# The theorems whose axioms CI must see.
required='SpqrBridge.bridgeObligations SpqrBridge.code_correctness_error_le SpqrBridge.real_correctness_error_le'

lists=$(awk '
  /depends on axioms: \[/ { buf = ""; on = 1 }
  on { sub(/^ +/, ""); buf = buf $0 }
  on && /\]/ { print buf; on = 0 }' "$log")

status=0
while IFS= read -r line; do
  [ -z "$line" ] && continue
  name=$(sed -E "s/.*'([^']*)' depends on axioms.*/\1/" <<<"$line")
  extra=$(sed -E 's/.*depends on axioms: \[(.*)\].*/\1/' <<<"$line" \
    | tr ',' '\n' | sed 's/^ *//; s/ *$//' | grep -vxE "$allowed" || true)
  if [ -n "$extra" ]; then
    echo "::error::$name uses axioms outside the allowlist: $(tr '\n' ' ' <<<"$extra")"
    status=1
  fi
done <<<"$lists"

for thm in $required; do
  if ! grep -qF "'$thm' depends on axioms" <<<"$lists"; then
    echo "::error::No #print axioms output for $thm."
    status=1
  fi
done
exit $status
