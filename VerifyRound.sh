#!/usr/bin/env bash
# Rebuild the round comparison and the family calculations that use it.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PATH="$PWD/.lean-runtime/lean-4.24.0-linux/bin:$HOME/.elan/bin:$PATH"
export MATHLIB_CACHE_DIR="$PWD/.lean-runtime/cache"
bash LeanSetup.sh "$@"
lean --version | grep -F 'version 4.24.0,'
python3 -B checks/validate.py
python3 -B checks/round.py
python3 -B checks/geometry.py
python3 -B checks/family.py
lake build Twisted
lake env lean -o .lake/build/lib/lean/Section6.olean Section6.lean
lake env lean -o .lake/build/lib/lean/Section10.olean Section10.lean
lake env lean -j 4 -o .lake/build/lib/lean/Section4.olean Section4.lean
lake env python3 -B checks/round_build.py
lake env python3 -B checks/geometry_build.py
lake env python3 -B checks/family_build.py
echo 'Round reference, all-plane curvature limit and both period inequalities verified.'
echo 'For the closed and connected-sum results run bash Run.sh.'
