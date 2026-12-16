#!/usr/bin/env bash
# Run after lake build.
set -euo pipefail
set -E
trap 'printf "CLI test failed at %s line %s (status %s) — %s\n" "${BASH_SOURCE[0]}" "$LINENO" "$?" "$BASH_COMMAND" >&2' ERR

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
v=.lake/build/bin/v
if [[ ! -x "$v" ]]; then
  printf 'Build the CLI with lake build before running this test.\n' >&2
  exit 1
fi

# Trial 07 reads two sealed providers from the live example directory.
# Catch a source-only change here even when every trace still agrees.
python3 -B - <<'PYTHON'
import sys
sys.path.insert(0, 'trials/07-intake')
from harness import verify
verify('protocol.sha256')
PYTHON

# One seed reproduces the complete randomized run.
export V_TEST_SEED="${V_TEST_SEED:-$(python3 -B -c 'import secrets; print(secrets.randbits(63))')}"

scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

# Keep the tested executable stable if another build relinks the CLI.
cp "$v" "$scratch/v"
v="$scratch/v"

cat >"$scratch/terminal.v" <<'V'
fn ticks(n) steps exact 1 + 2*n {
  repeat n { inc; }
}
terminal session steps 50 frames 1 {
  state count = 0;
  start { say "Ready"; }
  on add amount {
    repeat min(amount, 3) { set count = count + 1; }
    show "count=" count;
  }
  on calc amount {
    call ticks(min(amount, 2), count) into count;
    show "count=" count;
  }
  on done { say "Bye"; stop; }
}
V

"$v" check "$scratch/terminal.v" >"$scratch/actual"
grep -Fqx 'ticks(n) steps exact 2*n + 1 frames 0 register {zero -> unknown, positive -> positive}' "$scratch/actual"
grep -Fqx 'terminal session steps 50 frames 1 per event' "$scratch/actual"
grep -Eq '^on add steps at_most [0-9]+ frames 0$' "$scratch/actual"
grep -Eq '^on calc steps at_most [0-9]+ frames 1$' "$scratch/actual"

"$v" play "$scratch/terminal.v" >"$scratch/actual" 2>"$scratch/errors" <<'INPUT'

add 0
add 400
calc invalid
unknown
add
calc 900
done
add 5
INPUT
cat >"$scratch/expected" <<'OUTPUT'
Ready
count=0
count=3
count=5
Bye
OUTPUT
diff -u "$scratch/expected" "$scratch/actual"
cat >"$scratch/expected" <<'ERRORS'
expected a natural number for 'amount'
unknown command 'unknown'
usage: add amount
ERRORS
diff -u "$scratch/expected" "$scratch/errors"

printf 'calc 0\nquit\ncalc 400\n' |
  "$v" play "$scratch/terminal.v" --meter >"$scratch/actual" 2>"$scratch/errors"
test ! -s "$scratch/errors"
grep -Fqx 'meter steps 1/50 frames 0/1' "$scratch/actual"
grep -Eq '^meter steps [0-9]+/50 frames 1/1$' "$scratch/actual"
grep -Fqx 'meter steps 0/50 frames 0/1' "$scratch/actual"
sed '/^meter /d' "$scratch/actual" >"$scratch/output"
printf 'Ready\ncount=0\n' >"$scratch/expected"
diff -u "$scratch/expected" "$scratch/output"

# EOF immediately after the start block, and a final command without a newline.
"$v" play "$scratch/terminal.v" </dev/null >"$scratch/actual"
printf 'Ready\n' >"$scratch/expected"
diff -u "$scratch/expected" "$scratch/actual"
printf 'add 1' | "$v" play "$scratch/terminal.v" >"$scratch/actual"
printf 'Ready\ncount=1\n' >"$scratch/expected"
diff -u "$scratch/expected" "$scratch/actual"

# Static budget rejection must precede any partial summary or startup output.
sed 's/terminal session steps 50/terminal session steps 0/' "$scratch/terminal.v" >"$scratch/bad.v"
for command in check play; do
  if "$v" "$command" "$scratch/bad.v" </dev/null >"$scratch/actual" 2>"$scratch/errors"; then
    printf 'Expected %s to reject the zero-step terminal.\n' "$command" >&2
    exit 1
  fi
  test ! -s "$scratch/actual"
  grep -Fq 'start needs 1 step, limit 0' "$scratch/errors"
done

# The function commands check the complete file and print only function results.
cat >"$scratch/pool.v" <<'V'
fn ticks(n) steps exact 1 + 2*n {
  repeat n { inc; }
}
pool steps 12 cells 0 slots 1 frames 0 {
  draw 12;
  spawn j ticks(1, 4);
  grant j 3;
  dispatch j;
}
V

for file in "$scratch/terminal.v" "$scratch/pool.v"; do
  "$v" run "$file" ticks 2 4 6 >"$scratch/actual"
  printf 'register = 6, fuel remaining = 1\n' >"$scratch/expected"
  diff -u "$scratch/expected" "$scratch/actual"
  "$v" price "$file" ticks inline >"$scratch/actual"
  printf 'ticks(n) target steps exact 2*n + 1 frames 0 (inline)\n' >"$scratch/expected"
  diff -u "$scratch/expected" "$scratch/actual"
done

sed 's/grant j 3/grant j 2/' "$scratch/pool.v" >"$scratch/bad-pool.v"
expect_preflight_error() {
  local detail=$1
  shift
  if "$v" "$@" >"$scratch/actual" 2>"$scratch/errors"; then
    printf 'Expected driver validation to reject %s.\n' "$*" >&2
    exit 1
  fi
  test ! -s "$scratch/actual"
  grep -Fq "$detail" "$scratch/errors"
}
expect_preflight_error 'start needs 1 step, limit 0' run "$scratch/bad.v" ticks 2 4 6
expect_preflight_error 'start needs 1 step, limit 0' price "$scratch/bad.v" ticks direct
expect_preflight_error "job 'j' needs 3 private steps, granted 2" run "$scratch/bad-pool.v" ticks 2 4 6
expect_preflight_error "job 'j' needs 3 private steps, granted 2" price "$scratch/bad-pool.v" ticks inline

# A caller's budget can depend on an opaque callee's public register result.
printf 'fn child(n) steps at_most 1 { inc; }\n' >"$scratch/inc.v"
printf 'fn child(n) steps at_most 1 { dec; }\n' >"$scratch/dec.v"
"$v" check "$scratch/inc.v" >"$scratch/actual"
grep -Fqx 'child(n) steps at_most 1 frames 0 register {zero -> positive, positive -> positive}' "$scratch/actual"
"$v" check "$scratch/dec.v" >"$scratch/actual"
grep -Fqx 'child(n) steps at_most 1 frames 0 register {zero -> zero, positive -> unknown}' "$scratch/actual"
for implementation in inc dec; do
  cat >>"$scratch/$implementation.v" <<'V'
fn parent(n) steps at_most 3 {
  call child;
  ifzero { inc; inc; } else {}
}
V
done
"$v" check "$scratch/inc.v" >"$scratch/actual"
grep -Fqx 'parent(n) steps at_most 3 frames 1 register {zero -> positive, positive -> positive}' "$scratch/actual"
expect_preflight_error 'in parent: cannot prove 5 ≤ 3' check "$scratch/dec.v"

"$v" check examples/receipt.v >"$scratch/actual"
grep -Fqx 'settle(n) steps at_most ifzero(2, 4) frames 0 spent ifzero(2, 4) register {zero -> zero, positive -> unknown}' "$scratch/actual"
grep -Fq 'unequal(n) steps at_most ifzero(5, 6) frames 1' "$scratch/actual"
"$v" price examples/receipt.v unequal direct 6 1 >"$scratch/actual"
if "$v" price examples/receipt.v unequal direct 5 1 >"$scratch/actual" 2>"$scratch/errors"; then
  exit 1
fi
grep -Fq "target budget failed" "$scratch/errors"

# A first-visit bound works well except at zero. Keep the ordinary proof
# available for an inferred function and for a separate forwarding caller.
cat >"$scratch/head.vlib" <<'V'
fn head(mut array a) returns word steps infer {
  for x in a { return x; }
  return 0;
}
fn forwardHead(mut array a) returns word steps infer { return call head(a); }
V
"$v" price "$scratch/head.vlib" head auto '3*n + 3' 1 >"$scratch/actual"
grep -Fqx 'head(n) target steps at_most 3*n + 3 frames 1 (direct-all)' "$scratch/actual"
cp "$scratch/actual" "$scratch/expected"
"$v" price "$scratch/head.vlib" head direct-all '3*n + 3' 1 >"$scratch/actual"
diff -u "$scratch/expected" "$scratch/actual"
"$v" quote "$scratch/head.vlib" head direct-all 0 0 >"$scratch/actual"
grep -Fqx 'head reserved=3 frames=1 ceiling=3 (direct-all)' "$scratch/actual"
"$v" price "$scratch/head.vlib" head direct >"$scratch/actual"
grep -Fqx 'head(n) target steps at_most 4 frames 1 (direct)' "$scratch/actual"
"$v" quote "$scratch/head.vlib" head direct 0 0 >"$scratch/actual"
grep -Fqx 'head reserved=4 frames=1 ceiling=4 (direct)' "$scratch/actual"
"$v" price "$scratch/head.vlib" forwardHead auto '3*n + 5' 2 >"$scratch/actual"
grep -Fqx 'forwardHead(n) target steps at_most 3*n + 5 frames 2 (direct-all)' "$scratch/actual"
expect_preflight_error 'no certified target' price "$scratch/head.vlib" head auto '3*n + 2' 1
sed '1s/steps infer/steps at_most 10/' "$scratch/head.vlib" >"$scratch/opaque-head.vlib"
"$v" price "$scratch/opaque-head.vlib" head auto '3*n + 3' 1 >"$scratch/actual"
grep -Fqx 'head(n) target steps at_most 3*n + 3 frames 1 (inline-all)' "$scratch/actual"
cp "$scratch/actual" "$scratch/expected"
"$v" price "$scratch/opaque-head.vlib" head inline-all '3*n + 3' 1 >"$scratch/actual"
diff -u "$scratch/expected" "$scratch/actual"
"$v" quote "$scratch/opaque-head.vlib" head inline-all 0 0 >"$scratch/actual"
grep -Fqx 'head reserved=3 frames=1 ceiling=3 (inline-all)' "$scratch/actual"
"$v" price "$scratch/opaque-head.vlib" head direct-all >"$scratch/actual"
grep -Fqx 'head(n) target steps at_most 10 frames 1 (direct-all)' "$scratch/actual"
"$v" quote "$scratch/opaque-head.vlib" head direct-all 0 0 >"$scratch/actual"
grep -Fqx 'head reserved=10 frames=1 ceiling=10 (direct-all)' "$scratch/actual"
for mode in direct-all inline-all; do
  expect_preflight_error "backend '$mode' requires an array function" price "$scratch/pool.v" ticks "$mode"
  expect_preflight_error 'unknown array function: ticks' quote "$scratch/pool.v" ticks "$mode" 0 0
done

mkdir -p "$scratch/lib/branches"
cat >"$scratch/lib/shared.vlib" <<'V'
fn shared(mut array buf, word w) steps infer { return; }
V
ln -s shared.vlib "$scratch/lib/alias.vlib"
cat >"$scratch/lib/branches/left.vlib" <<'V'
use "../shared.vlib";
fn left(mut array buf, word w) steps infer {
  set w = w + 1;
  call shared(buf, w);
}
V
cat >"$scratch/lib/branches/right.vlib" <<'V'
use "../alias.vlib";
fn right(mut array buf, word w) steps infer { call shared(buf, w); }
V
cat >"$scratch/library-pool.v" <<'V'
pool steps 100 cells 10 slots 0 frames 10 {
  use "lib/branches/left.vlib";
  use "lib/branches/right.vlib";
  use "lib/branches/left.vlib";
  draw 100;
  array buf;
  call left(buf, 1);
  call right(buf, 2);
  drop buf;
}
V
"$v" check "$scratch/lib/branches/left.vlib" >"$scratch/actual"
grep -q '^shared(' "$scratch/actual"
grep -q '^left(' "$scratch/actual"
test "$(wc -l <"$scratch/actual")" -eq 2
expect_preflight_error 'trace requires a pool client' trace "$scratch/lib/branches/left.vlib"
"$v" check "$scratch/library-pool.v" >"$scratch/actual"
test "$(grep -c '^shared(' "$scratch/actual")" -eq 1
"$v" trace "$scratch/library-pool.v" >"$scratch/actual"
grep -Eq '^call left\(' "$scratch/actual"
grep -Eq '^call right\(' "$scratch/actual"

cat >"$scratch/missing-import.v" <<'V'
pool steps 0 cells 0 slots 0 frames 0 { use "lib/missing.vlib"; }
V
expect_preflight_error 'lib/missing.vlib' check "$scratch/missing-import.v"
expect_preflight_error 'lib/missing.vlib' trace "$scratch/missing-import.v"

printf 'use "cycle-b.vlib";\n' >"$scratch/lib/cycle-a.vlib"
printf 'use "cycle-a.vlib";\n' >"$scratch/lib/cycle-b.vlib"
expect_preflight_error 'library import cycle:' check "$scratch/lib/cycle-a.vlib"
grep -Fq 'cycle-b.vlib' "$scratch/errors"

cat >"$scratch/lib/duplicate.vlib" <<'V'
fn shared(mut array buf, word w) steps infer { return; }
V
cat >"$scratch/duplicate-import.v" <<'V'
pool steps 0 cells 0 slots 0 frames 0 {
  use "lib/shared.vlib";
  use "lib/duplicate.vlib";
}
V
expect_preflight_error 'duplicate array function' check "$scratch/duplicate-import.v"

cat >"$scratch/lib/leak.vlib" <<'V'
fn leak(mut array buf, word w) steps infer { call hidden(buf, w); }
V
cat >"$scratch/local-visibility.v" <<'V'
pool steps 0 cells 0 slots 0 frames 0 {
  use "lib/leak.vlib";
  fn hidden(mut array buf, word w) steps infer { return; }
}
V
cat >"$scratch/lib/unrelated.vlib" <<'V'
fn hidden(mut array buf, word w) steps infer { return; }
V
cat >"$scratch/sibling-visibility.v" <<'V'
pool steps 0 cells 0 slots 0 frames 0 {
  use "lib/unrelated.vlib";
  use "lib/leak.vlib";
}
V
expect_preflight_error "array function 'hidden' is not visible" check "$scratch/local-visibility.v"
expect_preflight_error "array function 'hidden' is not visible" trace "$scratch/sibling-visibility.v"

cat >"$scratch/lib/branch-root.vlib" <<'V'
use "unrelated.vlib";
use "branch-leak.vlib";
V
for below in hidden visible; do
  full=hidden
  if [[ "$below" == hidden ]]; then full=visible; fi
  cat >"$scratch/lib/branch-leak.vlib" <<V
fn visible(mut array buf, word w) steps infer { return; }
fn leak(mut array buf, array src, word limit) steps infer {
  for x in src {
    if len(buf) < limit { call $below(buf, x); }
    else { call $full(buf, x); }
  }
}
V
  expect_preflight_error "in leak: array function 'hidden' is not visible" \
    check "$scratch/lib/branch-root.vlib"
done

for declaration in 'fn ping(mut array a) steps infer {}' 'own fn ping(array) returns array {}'; do
  cat >"$scratch/collision.v" <<V
fn ping(n) steps infer { inc; }
pool steps 0 cells 0 slots 0 frames 0 {
  $declaration
  fn buffer(mut array a) steps infer {}
}
V
  duplicate="duplicate function 'ping'"
  expect_preflight_error "$duplicate" check "$scratch/collision.v"
  expect_preflight_error "$duplicate" trace "$scratch/collision.v"
  expect_preflight_error "$duplicate" run "$scratch/collision.v" ping 1 0 1
  for mode in direct inline auto; do
    expect_preflight_error "$duplicate" price "$scratch/collision.v" ping "$mode"
    expect_preflight_error "$duplicate" price "$scratch/collision.v" buffer "$mode"
  done
  for mode in direct inline; do
    expect_preflight_error "$duplicate" quote "$scratch/collision.v" buffer "$mode" 0 0
  done
done

# The execution tree has 2^40 leaves. Price it from published summaries and
# reject insufficient resources before evaluating the tree for its refund.
{
  printf 'fn f0(mut array x) steps infer { return; }\n'
  for i in {1..40}; do
    printf 'fn f%d(mut array x) steps infer { call f%d(x); call f%d(x); }\n' \
      "$i" "$((i-1))" "$((i-1))"
  done
} >"$scratch/chain.vlib"
timeout 8 "$v" check "$scratch/chain.vlib" >"$scratch/actual"
grep -Fxq 'f40(mut array x) steps at_most 3298534883326 frames 41 length n capacity unchanged' "$scratch/actual"
check_chain_limit() {
  local steps=$1 frames=$2 detail=$3
  cat >"$scratch/chain.v" <<V
pool steps $steps cells 1 slots 0 frames $frames {
  use "chain.vlib";
  draw $steps;
  array a;
  call f40(a);
  drop a;
}
V
  if timeout 8 "$v" check "$scratch/chain.v" >"$scratch/actual" 2>"$scratch/errors"; then
    printf 'Underfunded call was accepted.\n' >&2
    exit 1
  fi
  test ! -s "$scratch/actual"
  grep -Fq "$detail" "$scratch/errors"
}
check_chain_limit 1 41 'need 3298534883327 free steps, only 0 guaranteed'
check_chain_limit 3298534883329 40 'dispatch needs 41 frames, capacity 40'

# Auto pricing selects the first backend that meets both target budgets.
"$v" price examples/nested.v nested auto '3*n*n + 2*n + 1' 1 >"$scratch/actual"
grep -Fqx 'nested(n) target steps exact 3*n*n + 2*n + 1 frames 1 (direct)' "$scratch/actual"
"$v" price examples/nested.v nested auto '3*n*n + 2*n + 1' 0 >"$scratch/actual"
grep -Fqx 'nested(n) target steps exact 2*n*n + 2*n + 1 frames 0 (inline)' "$scratch/actual"
"$v" price examples/nested.v nested auto '2*n*n + 2*n + 1' >"$scratch/actual"
grep -Fqx 'nested(n) target steps exact 2*n*n + 2*n + 1 frames 0 (inline)' "$scratch/actual"
expect_preflight_error "no certified target for 'nested'" price examples/nested.v nested auto 0 0
grep -Fq 'direct: target budget failed' "$scratch/errors"
grep -Fq 'inline: target budget failed' "$scratch/errors"
expect_preflight_error 'start needs 1 step, limit 0' price "$scratch/bad.v" ticks auto
expect_preflight_error "job 'j' needs 3 private steps, granted 2" price "$scratch/bad-pool.v" ticks auto

# Array pricing can use either a library or a checked pool client.
codec=examples/library/codec.vlib
"$v" price "$codec" encodeTwice direct '18*n + 6' 2 >"$scratch/actual"
grep -Fqx 'encodeTwice(n) target steps at_most 18*n + 6 frames 2 (direct)' "$scratch/actual"
"$v" price "$codec" encodeTwice inline '18*n + 4' 1 >"$scratch/actual"
grep -Fqx 'encodeTwice(n) target steps at_most 18*n + 4 frames 1 (inline)' "$scratch/actual"
grep -Fqx 'target budget at_most 18*n + 4 verified' "$scratch/actual"
grep -Fqx 'target frame budget 1 verified' "$scratch/actual"
"$v" price "$codec" encodeTwice auto '18*n + 6' 2 >"$scratch/actual"
grep -Fqx 'encodeTwice(n) target steps at_most 18*n + 6 frames 2 (direct)' "$scratch/actual"
"$v" price "$codec" encodeTwice auto '18*n + 4' 2 >"$scratch/actual"
grep -Fqx 'encodeTwice(n) target steps at_most 18*n + 4 frames 1 (inline)' "$scratch/actual"
"$v" price "$codec" encodeTwice auto '18*n + 6' 1 >"$scratch/actual"
grep -Fqx 'encodeTwice(n) target steps at_most 18*n + 4 frames 1 (inline)' "$scratch/actual"
expect_preflight_error "no certified target for 'encodeTwice'" price "$codec" encodeTwice auto '18*n + 3' 1
grep -Fq 'direct: target budget failed' "$scratch/errors"
grep -Fq 'inline: target budget failed' "$scratch/errors"
"$v" price "$scratch/library-pool.v" left inline 6 1 >"$scratch/actual"
grep -Fqx 'left(n) target steps at_most 6 frames 1 (inline)' "$scratch/actual"
sed 's/draw 100/draw 0/' "$scratch/library-pool.v" >"$scratch/underfunded-client.v"
expect_preflight_error 'need 1 free steps, only 0 guaranteed' price "$scratch/underfunded-client.v" left auto

cat >"$scratch/padded.vlib" <<'V'
fn leaf(mut array buf) steps at_most 10 { return; }
fn twice(mut array buf) steps at_most 40 { call leaf(buf); call leaf(buf); }
V
"$v" price "$scratch/padded.vlib" twice direct >"$scratch/actual"
grep -Fqx 'twice(n) target steps at_most 40 frames 2 (direct)' "$scratch/actual"
"$v" price "$scratch/padded.vlib" twice inline 2 1 >"$scratch/actual"
grep -Fqx 'twice(n) target steps at_most 2 frames 1 (inline)' "$scratch/actual"
sed 's/at_most 10/at_most 0/' "$scratch/padded.vlib" >"$scratch/invalid-budget.vlib"
for mode in inline direct-all inline-all; do
  expect_preflight_error 'cannot prove 1 ≤ 0' price "$scratch/invalid-budget.vlib" twice "$mode"
done

cat >"$scratch/stream.vlib" <<'V'
fn copy(mut array dest, array src) steps infer {
  for item in src { emit dest item; }
}
V
"$v" price "$scratch/stream.vlib" copy auto '20*n + 20' 1 >"$scratch/actual"
grep -Eq '^copy\(n\) target steps at_most .+ frames 1 \(direct\)$' "$scratch/actual"
expect_preflight_error "no certified target for 'copy'" price "$scratch/stream.vlib" copy auto '20*n + 20' 0
grep -Fq 'direct: target frame budget failed' "$scratch/errors"
grep -Fq 'inline: target frame budget failed' "$scratch/errors"

# A batch reserves for every insertion before visiting the first input word.
batch=trials/01-bisect/attempt/batch.vlib
"$v" price "$batch" insert_batch direct '43*n*n + 11*n + 2' 2 >"$scratch/actual"
grep -Eq '^insert_batch\(n\) target steps at_most .+ frames 2 \(direct\)$' "$scratch/actual"
"$v" price "$batch" insert_batch auto '43*n*n + 10*n + 2' 1 >"$scratch/actual"
grep -Eq '^insert_batch\(n\) target steps at_most .+ frames 1 \(inline\)$' "$scratch/actual"
expect_preflight_error "no certified target for 'insert_batch'" \
  price "$batch" insert_batch auto '43*n*n + 10*n + 1' 2
grep -Fq 'direct: target budget failed' "$scratch/errors"
grep -Fq 'inline: target budget failed' "$scratch/errors"

mkdir "$scratch/batch"
cp "$batch" trials/01-bisect/attempt/bisect.vlib "$scratch/batch/"
sed 's/cells 20/cells 13/; /  call insert_batch/c\
  array scratch;\
  call insert_batch(sorted, incoming) else {\
    drop scratch;\
    call insert_batch(sorted, incoming);\
  };' trials/01-bisect/attempt/batch.v >"$scratch/batch/retry.v"
"$v" trace "$scratch/batch/retry.v" >"$scratch/actual"
grep -Fq 'call insert_batch(sorted, incoming) -> full reserved=421 spent=2 returned=419 length=2 capacity=2 words=[1, 3] | work=3 ' "$scratch/actual"
grep -Eq '^call insert_batch\(sorted, incoming\) -> ok reserved=421 .* length=5 capacity=5 words=\[0, 1, 1, 3, 3\] .*cells=11 during=13 ' "$scratch/actual"
sed 's/frames 2/frames 1/' "$scratch/batch/retry.v" >"$scratch/batch/low-frames.v"
expect_preflight_error 'dispatch needs 2 frames, capacity 1' trace "$scratch/batch/low-frames.v"
sed 's/draw 2000/draw 100/' "$scratch/batch/retry.v" >"$scratch/batch/low-fuel.v"
expect_preflight_error 'need 422 free steps' price "$scratch/batch/low-fuel.v" insert_batch auto

# A fixed total length has different prices for a scan, growing batch and
# preallocated batch. The quote requires no input materialization.
"$v" quote "$batch" insert_batch direct 47 64 0 >"$scratch/actual"
grep -Fqx 'insert_batch reserved=2 frames=2 ceiling=95506 (direct)' "$scratch/actual"
"$v" quote "$batch" insert_batch direct 0 0 47 >"$scratch/actual"
grep -Fqx 'insert_batch reserved=46955 frames=2 ceiling=95506 (direct)' "$scratch/actual"
"$v" quote "$batch" insert_batch direct 2 2 3 >"$scratch/actual"
grep -Fqx 'insert_batch reserved=421 frames=2 ceiling=1132 (direct)' "$scratch/actual"
"$v" quote "$batch" insert_batch inline 2 5 3 >"$scratch/actual"
grep -Fqx 'insert_batch reserved=416 frames=1 ceiling=1127 (inline)' "$scratch/actual"
"$v" quote examples/library/concatenate.vlib appendChecked direct 5 8 3 2 >"$scratch/actual"
grep -Fqx 'appendChecked reserved=122 frames=1 ceiling=225 (direct)' "$scratch/actual"
expect_preflight_error 'exceeds capacity' quote "$batch" insert_batch direct 3 2 1
expect_preflight_error 'expects 1 input lengths' quote "$batch" insert_batch direct 3 3
expect_preflight_error 'expects 1 input lengths' quote "$batch" insert_batch direct 3 3 1 1
expect_preflight_error 'needs' quote "$scratch/batch/low-frames.v" insert_batch inline 2 5 3

# Declared interfaces stay opaque even when a tighter formula is available.
sed 's/steps infer/steps at_most 43*n*n + 11*n + 3/' "$batch" >"$scratch/batch/opaque.vlib"
"$v" quote "$scratch/batch/opaque.vlib" insert_batch direct 47 64 0 >"$scratch/actual"
grep -Fqx 'insert_batch reserved=95507 frames=2 ceiling=95507 (direct)' "$scratch/actual"

search=examples/library/search.vlib
"$v" quote "$search" bisect_left direct 47 64 >"$scratch/actual"
grep -Fqx 'bisect_left reserved=30 frames=1 ceiling=30 (direct)' "$scratch/actual"
"$v" price "$search" bisect_right direct '4*bits(n) + 6' 1 >"$scratch/actual"
grep -Fqx 'bisect_right(n) target steps at_most 4*bits(n) + 6 frames 1 (direct)' "$scratch/actual"
"$v" price "$search" bisect_left auto '4*n + 10' 1 >"$scratch/actual"
expect_preflight_error 'no certified target' price "$search" bisect_left auto '3*bits(n) + 6' 1

heap=examples/library/heap.vlib
"$v" price "$heap" nsmallest direct '77*n*bits(n) + 36*n + 7' 3 >"$scratch/actual"
expect_preflight_error 'no certified target' price "$heap" nsmallest auto '76*n*bits(n) + 36*n + 7' 3
"$v" quote "$heap" nsmallest direct 0 0 128 --words 128 >"$scratch/actual"
grep -Fqx 'nsmallest reserved=72159 frames=3 ceiling=83463 (direct)' "$scratch/actual"
"$v" quote "$heap" nlargest direct 0 0 128 --words 0 >"$scratch/actual"
grep -Fqx 'nlargest reserved=2 frames=3 ceiling=83463 (direct)' "$scratch/actual"

# Calls inside a shrinking window obey the same import boundaries as ordinary calls.
cat >"$scratch/lib/prefix-leak.vlib" <<'V'
fn bad(mut array a) steps infer {
  for end in reverse 1 .. len(a) { call secret(a[0 .. end]); }
}
V
printf 'fn secret(mut array a) steps infer {}\n' >"$scratch/lib/secret.vlib"
printf 'use "secret.vlib"; use "prefix-leak.vlib";\n' >"$scratch/lib/prefix-root.vlib"
expect_preflight_error "array function 'secret' is not visible" check "$scratch/lib/prefix-root.vlib"

descent=examples/library/descent.vlib
"$v" price "$descent" siftDown direct '33*bits(n) + 8' 1 >"$scratch/actual"
expect_preflight_error 'no certified target' price "$descent" siftDown auto '32*bits(n) + 8' 1
"$v" price "$descent" treeContains inline '17*bits(n) + 8' 1 >"$scratch/actual"

# Prepared visits cost 4*bits(n)+7. A walk over this many lengths would not finish.
cat >"$scratch/bit-batch.vlib" <<'V'
fn edit(mut array dst, word x) steps infer {
  try reserve dst else return;
  partition item in dst while item < x into x;
  push dst x;
}
fn batch(mut array dst, array src) steps infer {
  for x in src { call edit(dst, x); }
}
V
timeout 10 "$v" quote "$scratch/bit-batch.vlib" batch direct 0 0 1099511627776 >"$scratch/actual"
grep -Fq "batch reserved=$((163 * 1099511627776 + 10)) frames=2 " "$scratch/actual"

indexed=examples/library/indexed.vlib
"$v" price "$indexed" reverseCapture direct '6*n + 3' 1 >"$scratch/actual"
grep -Fqx 'reverseCapture(n) target steps at_most 6*n + 3 frames 1 (direct)' "$scratch/actual"
expect_preflight_error 'no certified target' price "$indexed" reverseCapture auto '6*n + 2' 1

# The same total length needs no comparisons if one cursor starts empty.
combine=examples/library/combine.vlib
"$v" quote "$combine" merge direct 0 0 0 128 >"$scratch/actual"
grep -Fqx 'merge reserved=386 frames=1 ceiling=770 (direct)' "$scratch/actual"
"$v" quote "$combine" merge direct 0 0 64 64 >"$scratch/actual"
grep -Fqx 'merge reserved=767 frames=1 ceiling=770 (direct)' "$scratch/actual"
"$v" price "$combine" merge auto '6*n + 2' 1 >"$scratch/actual"
expect_preflight_error 'no certified target' price "$combine" merge auto '5*n + 2' 1

# Unknown scalar values cover both paths. A zero limit avoids the entire batch.
selection=examples/library/selection.vlib
"$v" quote "$selection" nsmallest direct 0 0 128 >"$scratch/unknown"
grep -Fqx 'nsmallest reserved=140227 frames=3 ceiling=280707 (direct)' "$scratch/unknown"
"$v" quote "$selection" nsmallest direct 0 0 128 --words 1 >"$scratch/actual"
grep -Fqx 'nsmallest reserved=4210 frames=3 ceiling=280707 (direct)' "$scratch/actual"
"$v" quote "$selection" nsmallest direct 0 0 128 --words 4294967295 >"$scratch/actual"
cmp "$scratch/unknown" "$scratch/actual"
"$v" quote "$selection" nsmallest direct 0 0 128 --words 0 >"$scratch/actual"
grep -Fqx 'nsmallest reserved=2 frames=3 ceiling=280707 (direct)' "$scratch/actual"
"$v" quote "$selection" nsmallest inline 0 0 128 --words 0 >"$scratch/actual"
grep -Fqx 'nsmallest reserved=2 frames=1 ceiling=280451 (inline)' "$scratch/actual"
expect_preflight_error 'expects 1 word arguments' quote "$selection" nsmallest direct 0 0 1 --words
expect_preflight_error 'exceeds 4294967295' quote "$selection" nsmallest direct 0 0 1 --words 4294967296

# Distinct scans of one formal add. Two shared loans of the same physical
# array are also permitted and count separately in the length parameter.
cat >"$scratch/loops.v" <<'V'
pool steps 160 cells 20 slots 0 frames 1 {
  fn repeatInput(mut array dst, array a, array b) steps infer {
    for x in a { emit dst x; }
    for y in a { emit dst y; }
    for z in b { emit dst z; }
  }
  draw 160;
  array src;
  push src 17;
  array dst;
  call repeatInput(dst, src, src);
  drop dst;
  drop src;
}
V
"$v" check "$scratch/loops.v" >"$scratch/actual"
grep -Fq 'steps at_most 18*n + 8 frames 1 n=sum of lengths append at_most 2*len(a) + len(b)' "$scratch/actual"
"$v" trace "$scratch/loops.v" >"$scratch/actual"
grep -Fq 'words=[17, 17, 17]' "$scratch/actual"
sed 's/steps infer/steps at_most 17*n + 8/' "$scratch/loops.v" >"$scratch/low.v"
expect_preflight_error 'cannot prove 18*n + 8' check "$scratch/low.v"

"$v" check examples/library/framing.vlib >"$scratch/actual"
grep -Fq 'append at_most 2 + 2*len(payload)' "$scratch/actual"
"$v" price examples/library/continued.vlib appendAndVerify auto '11*n + 28' 1 >"$scratch/actual"
grep -Fqx 'appendAndVerify(n) target steps at_most 11*n + 28 frames 1 (inline)' "$scratch/actual"

mkdir "$scratch/clients"
cp examples/library/*.vlib "$scratch/clients/"
for client in framing continued concatenate gains search combine selection telemetry indexed descent heap scores; do
  path="examples/library/$client.v"
  budget=$(awk '/^  draw / {print $2+0}' "$path")
  sed "s/draw $budget;/draw $((budget - 1));/" "$path" >"$scratch/clients/$client.v"
  expect_preflight_error 'free steps' check "$scratch/clients/$client.v"
done

python3 -B tests/shortlist.py "$v"
python3 -B tests/visits.py "$v"
python3 -B tests/checked_index.py "$v"
python3 -B tests/bounded.py "$v"
python3 -B tests/gallop.py "$v"
python3 -B tests/join.py "$v"
python3 -B tests/sample_extract.py "$v"
python3 -B tests/index_call_scope.py "$v"
python3 -B tests/word_flow.py "$v"
python3 -B tests/duplex.py "$v"
python3 -B tests/settlement.py "$v"
python3 -B tests/walk.py "$v"
python3 -B tests/loan.py "$v"
python3 -B tests/loan_shapes.py "$v"
python3 -B tests/ingest.py "$v"
python3 -B tests/explore.py "$v"
python3 -B tests/linked_binding.py "$v"
python3 -B tests/reference.py "$v"
python3 -B tests/doc_blocks.py "$v"
python3 -B tests/replacement.py "$v"
python3 -B tests/opaque.py "$v"
python3 -B tests/exports.py "$v"
python3 -B tests/provider_example.py "$v"
python3 -B tests/sample_log_demo.py "$v"
python3 -B tests/loan_results.py "$v"
python3 -B tests/loan_completion.py "$v"
python3 -B tests/stream_completion.py "$v"
python3 -B tests/relay.py "$v"
python3 -B tests/nested.py "$v"
python3 -B tests/ranked.py "$v"
python3 -B tests/parcel_report.py "$v"
python3 -B tests/heartbeat.py "$v"
python3 -B tests/focus.py "$v"
python3 -B tests/audit.py "$v"
python3 -B tests/local_words.py "$v"
python3 -B tests/scalars.py "$v"
python3 -B tests/word_functions.py "$v"
python3 -B tests/word_returns.py "$v"
python3 -B tests/word_core.py "$v"
python3 -B tests/word_exact.py "$v"
python3 -B tests/core_language.py "$v"
python3 -B tests/scan_relink.py "$v"
python3 -B tests/pool_comparison.py "$v"
python3 -B tests/queue_contrast.py "$v"
python3 -B tests/expression_work.py "$v"
python3 -B tests/guarded_work.py "$v"
python3 -B tests/cursor_work.py "$v"
python3 -B tests/ordinary_blocks.py "$v"
python3 -B tests/batch_arms.py "$v"
python3 -B tests/nested_visits.py "$v"
python3 -B tests/counted_paths.py "$v"
python3 -B tests/indexed_inputs.py "$v"
python3 -B tests/split_runs.py "$v"
python3 -B tests/first_use.py "$v"
python3 -B tests/operands.py "$v"
python3 -B tests/parcel_audit.py "$v"
python3 -B tests/preview.py "$v"
python3 -B tests/saved_words.py "$v"
python3 -B tests/funding.py "$v"
python3 -B tests/owner_machine.py "$v"
python3 -B tests/spare.py "$v"
python3 -B tests/variable_spare.py "$v"
python3 -B tests/measures.py "$v"
python3 -B tests/paired_booking.py "$v"
python3 -B tests/checkpoints.py "$v"
python3 -B tests/trim.py "$v"
python3 -B tests/trim_bounds.py "$v"
python3 -B tests/modular.py "$v"
python3 -B tests/readiness.py "$v"
python3 -B tests/residuals.py "$v"
python3 -B tests/limited.py "$v"
python3 -B tests/word_scope.py "$v"
python3 -B tests/uniformity.py "$v"
python3 -B tests/packed_reads.py "$v"
python3 -B tests/visit_budget.py "$v"
python3 -B tests/amortized_calls.py "$v"
python3 -B tests/stride_edit.py "$v"
python3 -B tests/owner_alias.py "$v"
python3 -B tests/forest.py "$v"
python3 -B tests/kruskal.py "$v"
python3 -B tests/median.py "$v"
python3 -B tests/distance.py "$v"
python3 -B tests/fuzzy.py "$v"
python3 -B tests/cobs.py "$v"
python3 -B tests/pipe.py "$v"
python3 -B tests/indicator.py "$v"
python3 -B tests/numbered.py "$v"
python3 -B tests/redirect.py "$v"

printf 'CLI smoke tests passed.\n'
