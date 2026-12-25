#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$PWD/.lean-runtime/lean-4.24.0-linux/bin:$HOME/.elan/bin:$PATH"
export MATHLIB_CACHE_DIR="$PWD/.lean-runtime/cache"
mode="${1:---release}"
case "$mode" in
  --source|--conditional|--release) ;;
  *) echo "Usage: bash check.sh [--source|--conditional|--release]" >&2; exit 2 ;;
esac
if [ "$mode" = --release ] && [ ! -f Twisted/Solution.lean ]; then
  echo 'INCOMPLETE. No Twisted/Solution.lean supplies the closed theorem.' >&2
  echo 'For the conditional development use bash check.sh --conditional.' >&2
  exit 3
fi
python3 -B checks/validate.py
python3 -B checks/round.py
python3 -B checks/geometry.py
python3 -B checks/family.py
python3 -B checks/assemble.py
python3 -B checks/section6.py
python3 -B checks/section10.py
python3 -B checks/section4.py
python3 -B checks/section13.py
python3 -B checks/replay.py
if [ "$mode" = --source ]; then
  echo "Source and arithmetic only. No Lean verification."
  exit 0
fi
if ! command -v lake >/dev/null || ! command -v lean >/dev/null; then
  echo 'Lean and Lake are required. The source check alone is insufficient.' >&2
  exit 127
fi
lean --version
lean --version | grep -F 'version 4.24.0,' >/dev/null
lake --version
if [ "${TWISTED_NO_CACHE:-0}" != 1 ]; then
  lake exe cache get
fi
lake build Twisted.Standard
lake build Twisted
lake env lean Audit.lean
lake env lean -o .lake/build/lib/lean/Section6.olean Section6.lean
lake env lean Section6Audit.lean
lake env lean -o .lake/build/lib/lean/Section10.olean Section10.lean
lake env lean Section10Audit.lean
lake env lean -j 5 -o .lake/build/lib/lean/Section4.olean Section4.lean
lake env lean Section4Audit.lean
lake env python3 -B checks/round_build.py
lake env python3 -B checks/geometry_build.py
lake env python3 -B checks/family_build.py
lake env lean -o .lake/build/lib/lean/Section13.olean Section13.lean
lake env lean Section13Audit.lean
lake env lean -s 65536 -j 4 TwistedStandard.lean
if [ "$mode" = --conditional ]; then
  echo 'Conditional development checked. The closed existence theorem was not tested.'
  exit 0
fi
# The assembly imports root-level modules compiled by checks/family_build.py.
lake env lean -j 2 -o .lake/build/lib/lean/Twisted/Solution.olean Twisted/Solution.lean
tmp="$(mktemp ./FinalAuditXXXXXXXX.lean)"
trap 'rm -f "$tmp"' EXIT
python3 -B checks/release.py > "$tmp"
lake env lean "$tmp"
echo 'The closed coordinate theorem and smooth metric passed the restricted-axiom audit.'
echo 'Run bash VerifySurface.sh for the tangent, projective and connected-sum comparisons and kernel replay.'
