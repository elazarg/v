#!/usr/bin/env bash
# Run after lake build. Pass --legacy DIR to reuse a built original checkout
# with .lake/build/bin/v and examples/. Otherwise build from local Git history.
set -euo pipefail

usage() {
  echo "Usage: bash tests/compare_legacy.sh [--legacy DIR]"
}
case "$#:${1:-}" in
  0:) legacy="" ;;
  1:--help|1:-h) usage; exit 0 ;;
  2:--legacy) legacy=$(cd -- "$2" && pwd) ;;
  *) usage >&2; exit 2 ;;
esac

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
v=.lake/build/bin/v
if [[ ! -x $v ]]; then
  echo "Build the current checker with lake build first." >&2
  exit 1
fi

if [[ -z $legacy ]]; then
  # pre-greenfield may be a local tag. Pin the same commit for CI clones.
  rev=704ef7f464497197b4923171c3b99f76486282a9
  if ! git cat-file -e "$rev^{commit}" 2>/dev/null; then
    echo "Missing pre-greenfield history. Use a full clone or pass --legacy DIR." >&2
    exit 1
  fi
  legacy=$(mktemp -d)
  trap 'rm -rf -- "$legacy"' EXIT
  git archive "$rev" | tar -x -C "$legacy"
  (cd -- "$legacy" && lake build v)
fi

old=$legacy/.lake/build/bin/v
library=$legacy/examples/library
if [[ ! -x $old || ! -d $library ]]; then
  echo "Expected .lake/build/bin/v and examples/library under the legacy directory." >&2
  exit 1
fi

python3 -B tests/differential.py --v1 "$old" --library "$library" --cases 128 --seed 2026
python3 -B tests/arrays.py --v1 "$old" --library "$library" --cases 24 --seed 2026
python3 -B tests/loan_compat.py --library "$library" --strict
timeout 20s "$v" trace "$library/selection-sort.v"
timeout 20s "$v" check "$legacy/examples/exact-words/compact.vlib" \
  --against "$legacy/examples/exact-words/reference.vlib"
