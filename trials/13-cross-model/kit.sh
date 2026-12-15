#!/usr/bin/env bash
# Reproduce the exact initial author prompt, including the public docs.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.."
trial=trials/13-cross-model
rev=$(head -1 "$trial/checker.txt")
cat "$trial/author.txt" "$trial/task.md"
git show "$rev:README.md"
git show "$rev:docs/Language.md"
git show "$rev:docs/Guide.md" | sed -n '/^## Language$/,/^### Receipts/p'
git show "$rev:docs/Resources.md" | sed -n '/^## Returning early/,/^### Descending through/p'
