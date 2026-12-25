#!/usr/bin/env bash
# Usage:
#   ./scripts/verify.sh                   # full proof + audit + leanchecker
#   ./scripts/verify.sh --opposite-only   # standalone opposite-parity proof (zero TwoBand core)
#   ./scripts/verify.sh --no-checker      # skip leanchecker
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
[[ -d "$HOME/.elan/bin" ]] && export PATH="$HOME/.elan/bin:$PATH"
unset LEAN_PATH
[[ -d "$ROOT/OAI" ]] || { echo "ERROR: OAI/ not found. Run ./scripts/setup.sh first." >&2; exit 1; }
lean --version | grep -q 'version 4\.34\.1' || { echo "ERROR: Expected Lean 4.34.1" >&2; exit 1; }

if grep -rnE '\b(sorry|axiom|native_decide)\b' TwoBand/A245046/ Proofs/     --exclude='A245046Audit.lean' --exclude='A245046OppositeAudit.lean'; then
  echo "ERROR: Forbidden keyword found!" >&2; exit 1
fi

if [[ "${1:-}" == "--opposite-only" ]]; then
  lake build Proofs.A245046OppositeOnly
  lake env lean -DautoImplicit=false -DwarningAsError=true Proofs/A245046OppositeAudit.lean
  echo "OPPOSITE-ONLY CHECKS PASSED."
  exit 0
fi

lake build TwoBand.A245046.OppositeParity Proofs.A245046
lake env lean -DautoImplicit=false -DwarningAsError=true Proofs/A245046Audit.lean
if [[ "${1:-}" != "--no-checker" ]]; then
  lake env leanchecker -v Proofs.A245046
fi
echo "ALL A245046 CHECKS PASSED."
