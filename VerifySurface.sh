#!/usr/bin/env bash
# Recompile the comparisons and replay the proof over a fresh Mathlib environment.
set -euo pipefail
cd -- "$(dirname -- "$0")"
unset LEAN_PATH LEAN_SRC_PATH
export PATH="$PWD/.lean-runtime/lean-4.24.0-linux/bin:$HOME/.elan/bin:$PATH"
export MATHLIB_CACHE_DIR="$PWD/.lean-runtime/cache"
if ! test -f .lake/build/lib/lean/Twisted/Solution.olean; then
  echo "Build the coordinate result first with bash check.sh --release" >&2
  exit 3
fi
lean --version | grep -F 'version 4.24.0,'
python3 -B checks/validate.py
python3 -B checks/surface.py
lake env python3 -B checks/surface_build.py
lake env lean -s 65536 -j 2 --run checks/KernelReplay.lean
echo 'The connected-sum proof passed the statement, axiom and kernel checks.'
