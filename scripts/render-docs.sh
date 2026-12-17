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

lake build SecureMessagingDocs.Render SpqrBridgeDocs.Contents
# `lake lean` loads the native code of the dependencies, which the renderer calls (MD4Lean).
renderer=docs/SpqrBridgeDocs/Renderers/ContentsMain.lean
lake lean "$renderer" -- --run "$renderer" --output "$output_root"
