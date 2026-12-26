#!/usr/bin/env bash
# Run after Run.sh. Pass another built project directory to measure that edition.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
directory="$here/.."
counter=ProofSize.in
for arg in "$@"; do
    case "$arg" in
        --all) counter=FullCount.in ;;
        *) directory="$arg" ;;
    esac
done
cd "$directory"
test -f .lake/build/lib/lean/SumPositive.olean || { echo 'Build the project with bash Run.sh first.' >&2; exit 1; }
export PATH="$PWD/.lean-runtime/lean-4.24.0-linux/bin:$HOME/.elan/bin:$PATH"
export LEAN_PATH="$PWD/.lake/build/lib/lean"
for p in "$PWD"/.lake/packages/{Cli,LeanSearchClient,Qq,aesop,batteries,importGraph,mathlib,plausible,proofwidgets}; do
    export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"
done
lean -s 65536 -j 2 --stdin < "$here/$counter"
