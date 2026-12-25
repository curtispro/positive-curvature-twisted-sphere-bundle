#!/usr/bin/env bash
# Project-local Lean for Linux x86_64, with no sudo, profile edits or uploads.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--offline|--toolchain-only) ;;
  *) echo 'Usage: bash LeanSetup.sh [--offline|--toolchain-only]' >&2; exit 2 ;;
esac
test -f lakefile.toml || { echo 'Run the copy beside lakefile.toml.' >&2; exit 2; }
python3 -B checks/validate.py
dest="$PWD/.lean-runtime"
export MATHLIB_CACHE_DIR="$dest/cache"
mkdir -p "$MATHLIB_CACHE_DIR"
exec 9>"$dest/setup.lock"
flock -n 9 || { echo 'Setup already running' >&2; exit 1; }
export PATH="$dest/lean-4.24.0-linux/bin:$HOME/.elan/bin:$PATH"
if ! lean --version 2>/dev/null | grep -Fq 'version 4.24.0,'; then
  [[ "$(uname -sm)" = 'Linux x86_64' ]] || { echo 'Install the pinned Lean with elan on this platform.' >&2; exit 2; }
  url='https://github.com/leanprover/lean4/releases/download/v4.24.0/lean-4.24.0-linux.tar.zst'
  digest='b14f5e5159219dd1a1956c3b806813319f5e94ccd5bdfd56f54520609a5bb5ec'
  archive="$dest/lean-4.24.0-linux.tar.zst"
  if [ ! -f "$archive" ]; then
    if [ "${1:-}" = --offline ]; then echo "Missing $archive" >&2; exit 4; fi
    curl --silent --show-error --fail --location --proto '=https' --proto-redir '=https' --retry 2 --connect-timeout 15 --output "$archive.part" "$url"
    printf '%s  %s\n' "$digest" "$archive.part" | sha256sum --check -
    mv "$archive.part" "$archive"
  fi
  printf '%s  %s\n' "$digest" "$archive" | sha256sum --check -
  dir="$(mktemp -d "$dest/unpack.XXXXXXXX")"
  trap 'rm -rf -- "$dir"' EXIT
  tar --zstd --no-same-owner -xf "$archive" -C "$dir"
  test -x "$dir/lean-4.24.0-linux/bin/lean"
  test ! -e "$dest/lean-4.24.0-linux" || { echo 'Preserved the existing installation.' >&2; exit 5; }
  mv "$dir/lean-4.24.0-linux" "$dest/"
  hash -r
fi
lean --version | grep -F 'version 4.24.0,'
lake --version
if [ "${1:-}" = --toolchain-only ]; then exit 0; fi
if [ "${1:-}" != --offline ]; then lake exe cache get; fi
python3 -B checks/validate.py
python3 -B - <<'PY'
import json,subprocess,pathlib
for p in json.loads(pathlib.Path('lake-manifest.json').read_text())['packages']:
    repo=pathlib.Path('.lake/packages')/p['name']
    if not (repo/'.git').exists(): raise SystemExit('Missing checkout: '+str(repo))
    actual=subprocess.check_output(['git','-C',str(repo),'rev-parse','HEAD'],text=True).strip()
    if actual!=p['rev']: raise SystemExit('Unexpected revision of '+p['name'])
print("All dependency commits agree with the lockfile.")
PY
lake build Twisted.Standard
echo 'Lean, Lake, Mathlib and the statement module are ready. Proofs still require separate checks.'
