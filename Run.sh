#!/usr/bin/env bash
# Run inside the extracted project on a Linux x86-64 machine.
set -euo pipefail
cd -- "$(dirname -- "$0")"
unset LEAN_PATH LEAN_SRC_PATH
log="$PWD/Lean-run-$(date +%Y%m%d-%H%M%S)-$$.log"
echo "Saving output to $log"
(
  set -euo pipefail
  echo 'Checking prerequisites'
  missing=()
  for command_name in bash tar curl git python3 flock sha256sum zstd; do
    if ! command -v "$command_name" >/dev/null; then missing+=("$command_name"); fi
  done
  if (( ${#missing[@]} )); then
    printf 'Missing command: %s\n' "${missing[@]}"
    echo 'Ubuntu package names include curl, git, python3, zstd and util-linux (flock).'
    exit 2
  fi
  echo 'Checking source and exact arithmetic'
  bash check.sh --source
  echo 'Preparing Lean 4.24.0 and Mathlib'
  bash LeanSetup.sh
  echo 'Rebuilding the proof and auditing the closed theorems'
  TWISTED_NO_CACHE=1 bash check.sh --release
  bash VerifySurface.sh
) 2>&1 | tee "$log"
