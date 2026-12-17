# Word expressions and helpers

Run these commands from the repository root after `lake build`.

```sh
.lake/build/bin/v price examples/words.v score 0
.lake/build/bin/v price examples/words.v pairScore 0
lake env lean --run tests/Scalar.lean
python3 -B tests/scalar_review.py
```

A word helper reads private parameters and returns one unsigned 32-bit
word. It has a fixed step bound independent of array lengths. The length
argument to `price` is unused for a word helper.

```v
fn score(word input) returns word steps at_most 130 ensures result <= 15 {
  let x = input;
  let total = 0;
  repeat 10 {
    if x == 0 { break; }
    set total = total + x % 10;
    set x = x / 10;
  }
  return min(total, 15);
}

fn pairScore(word a, word b) returns word steps infer ensures result <= 30 {
  return score(a) + score(b);
}
```

## Reading the price

The two initializers cost two steps each. Loop setup costs two. Each full
visit pays one for the immediate test, six and four for the assignments
and one for the loop decision. The final return costs four. The bound
is `4 + 2 + 10*12 + 4 = 130`. On input zero, `score.run` takes the break
on the first visit and reports 12 steps. The first visit still pays for
its test and decision.

A call's static estimate includes each argument expression once and
adds the published body price. An explicit `steps at_most K` checks the
inferred price and keeps it public. Use [`budget steps K`](Modules.md#publishing-a-price)
to publish K instead. Execution of the helper still meters its actual work.
`pairScore` costs at most `2*(1 + 130) + 1 + 1 = 264`. Scalar calls
need no separate frame or array storage on the abstract machine.

A read or literal costs one. Each operator, including `min`, `max` and
`select`, adds one to the sum of its operand costs. All three operands of
`select` are evaluated. A write or return adds one to its expression.
A helper branch tests its condition and enters one arm. Equality or
inequality between a variable and a literal costs one step. All other
tests add one to the expression cost. The static price reserves
the more expensive continuation. Named pool expressions charge the
executed path. A loan or stream can charge the full expression price
even where a helper returns early.

## Early exits and available steps

```v
fn first(word input) returns word steps at_most 7 {
  let x = input;
  repeat 10000000 { break; }
  return x;
}
```

Initialization costs two steps, setup costs two, the first loop decision
costs one and the return costs two. That gives seven steps for the body.
When every path through a loop body breaks, the checker reserves at most
one visit. A zero-count loop still pays for setup and executes no visits.
A path that reaches the end of the body or uses `next` can start a later
visit, so the static checker retains the original limit in that case.

A conditional break stops the evaluator immediately even when the static
bound is much larger. `Expr.runWithin` threads one allowance through
arguments, helper calls and their nested loops. It can reject an expensive
call before finishing it. Both the returned word and the charged work of
an admitted call agree with the reference semantics. An early return
before a loop skips that loop altogether.

## Rules for words

- Decimal and hexadecimal literals must fit in 32 bits. Arithmetic wraps
  modulo 2³². Unsigned division rounds down. `x / 0` gives zero and
  `x % 0` gives `x`.
- Tests use nonzero for true. Comparisons and `!` produce zero or one.
  Right shifts insert zeros. Either shift by 32 or more produces zero.
- From tightest to loosest, precedence is unary `-`, `~`, `!`, then
  `* / %`, then `+ -`, then `<< >>`, then `&`, `^`, `|`, then comparisons
  `== != < <= > >=`. Binary arithmetic associates to the left. Parenthesize
  nested comparisons.
- Use `let x = expr;` or `state r { x = expr; }` at the start of a helper.
  Initializers see earlier bindings. Use `set x = expr;` or
  `set r.x = expr;` to update locals. Parameters remain read-only.
  Helpers can call earlier visible helpers. The surrounding language can
  also expose `len(a)` as a word in scopes with an accessible array.
- A literal `repeat` count may be zero. `break;` exits the innermost loop
  and `next;` skips to its next visit. Both preserve earlier edits.
  A `return` belongs outside loops. Every path must return.
  Both arms of `if` and the body of a zero-count loop are checked.

## Bounds and proof scope

`ensures result <= N` publishes an inclusive range. An omitted clause
publishes the full range through 4294967295. In the example the final
`min` proves the bound 15. The caller uses it twice to establish 30.
A caller cannot rely on a tighter hidden implementation bound.
The analysis combines literals, comparison flags, minima, maxima, both
arms of a selection, and published results. Addition and multiplication
use natural bounds capped at the largest word. A bitwise AND cannot
exceed either operand. A positive literal divisor bounds a remainder
strictly and can tighten a quotient. A literal right shift can tighten
the bound as well. For example, `x & 0xff` and `x >> 24` both establish
`result <= 255`, and `x % 8` establishes `result <= 7`. The expression
`x % min(y,8)` can still equal `x` when `y` is zero. Reads of mutable
locals and parameters can span the full range.

## Exact results

A helper can also publish one `ensures result == EXPR` clause. The
formula can mention parameters and operators. Use either order when
publishing both a range and an exact result. Each promise must pass its
own check.

```v
fn remaining(word ticks) returns word steps infer
    ensures result == select(ticks, ticks - 1, 0) {
  if ticks == 0 { return 0; }
  return ticks - 1;
}
```

At zero the guard returns zero. Replacing the body with
`return ticks - 1;` fails the exact check because the subtraction
alone wraps to 4294967295. A replacement must preserve a published exact
result for all argument values. The formulas refer to parameter positions,
so spelling the first parameter `x` instead of `ticks` is fine.

The checker works backward from returns, substituting assignments and
combining returning branches with `select`. A call in the body can use
an earlier helper's published exact formula. The checker normalizes a few
common identities. It accepts swapped operands of addition,
multiplication, equality, inequality, minima, maxima and bitwise AND,
OR and XOR. It simplifies neutral operations such as `x + 0` and `x * 1`,
zero tests and three successive equal increments. It can unfold simple
assignment loops. An unresolved comparison fails. This can happen even
when the claim is true, for example with a helper lacking a published
formula, a branch that only edits locals, or a loop with `next` or
`break`. The exact checker limits repeat counts to 128, checks symbolic
terms against a 1024-node limit, and uses a 65,536-unit proof search
budget. These limits only apply to the optional proof.

`Helper.correct` links the published positional formula to the executed
word for all inputs. `Replacement.exact_word` in `V.Modules` proves
equality of returned values for an accepted replacement when the old
helper published an exact formula.

## Proof boundary

`V.Scalar.Expr.paid` and `Expr.bounded` prove work and range bounds.
`V.Scalar.WordCode` lowers helpers to `V.Prog`. A return produces a
word carrying its bound. The primitive price proof and
`Prog.quote_sound` justify the price of every composed helper.
`WordCode.visits_eq` justifies the smaller static visit count.
`WordCode.repeatEdit_eq` proves that stopping at a break preserves the
frame and all usage fields of the original guarded loop.
`Expr.runWithin_spec` proves the bounded evaluator returns exactly the
reference pair when affordable and declines otherwise.

The parser checks binding, arity and syntax. These proofs concern the
resulting programs and abstract steps. They give no bound on host time.

The parser allows 64 parameters, 256 mutable locals including fields,
64 levels of nested helper blocks, and 1024 statements per block.
It bounds expression recursion at 64 and each binary chain at 256.
Word literals occupy at most ten characters including a hex prefix.
Loop counts and step caps accept up to 20 decimal digits.
