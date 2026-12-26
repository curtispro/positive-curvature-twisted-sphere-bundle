#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
setup=()
build=()
for arg in "$@"; do
    case "$arg" in
        --offline) setup=(--offline) ;;
        --resume) build=(--resume) ;;
        *) echo 'Usage: bash Run.sh [--offline] [--resume]' >&2; exit 2 ;;
    esac
done
mkdir -p .lake
exec 8>.lake/short-build.lock
flock -n 8 || { echo 'A build is already running.' >&2; exit 1; }
exec > >(tee .lake/verification.log) 2>&1
sha256sum --check --strict --quiet checks/SHA256SUMS
bash LeanSetup.sh "${setup[@]}"
export PATH="$PWD/.lean-runtime/lean-4.24.0-linux/bin:$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=3
export LEAN_PATH="$PWD/.lake/build/lib/lean"
for p in "$PWD"/.lake/packages/{Cli,LeanSearchClient,Qq,aesop,batteries,importGraph,mathlib,plausible,proofwidgets}; do
    export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"
done
python3 -B checks/replay.py
python3 -B checks/build.py "${build[@]}"
python3 -B checks/controls.py
lean -s 65536 -j 2 --run checks/KernelReplay.lean Verification
sha256sum --check --strict --quiet checks/SHA256SUMS
echo 'The connected-sum proof passed the statement, axiom and kernel checks.'
