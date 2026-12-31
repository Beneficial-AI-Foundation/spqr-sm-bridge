#!/usr/bin/env bash
set -euo pipefail

# Build the Verso Blueprint manual and render it as HTML under `_out/site`.
# Pass `--output <dir>` to render into another directory.
output_root="_out/site"
while [[ $# -gt 0 ]]; do
  case "$1" in
    --output)
      output_root="$2"
      shift 2
      ;;
    *)
      echo "unknown argument: $1" >&2
      exit 2
      ;;
  esac
done

# `vbp build` finds `SpqrBridgeDocs.Site` and renders the manual through `SpqrBridgeDocs.site`.
lake exe vbp build --output "$output_root"
