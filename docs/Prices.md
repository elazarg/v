# Expressions and prices

V measures abstract steps, additional live cells and simultaneous call
frames. The quantities describe one call, including work its helpers do.
The step **grant** is what must be available to open every gate. The
**debit** is what the caller has spent by the end. A refusal can require
a much larger grant than its debit.

## Word expressions

[One parser](../V/ScalarParse.lean) handles expressions in helpers,
fixed-length loans, streams, procedures and named pools. The structural
frontend instead takes literal operands for individual instructions.
Each row below binds more tightly than the row above it.

```text
expression  = union [ ("==" | "!=" | "<" | "<=" | ">" | ">=") union ]
union       = xor { "|" xor }
xor         = intersection { "^" intersection }
intersection = shift { "&" shift }
shift       = sum { ("<<" | ">>") sum }
sum         = product { ("+" | "-") product }
product     = unary { ("*" | "/" | "%") unary }
unary       = ("-" | "~" | "!") unary | atom
atom        = numeral | path | "(" expression ")" | "len(" path ")"
            | name "(" [ expression { "," expression } ] ")"
path        = name { "." name }
```

Repeated binary operators at one level associate left. Use parentheses
for a second comparison. Decimal and hexadecimal literals must fit in
32 bits. A path must name a word visible in this scope. The enclosing
construct determines which array lengths and record fields are visible.
Indexed loads use the enclosing language's checked access rules.
`min` and `max` take two arguments. `select` evaluates all three arguments.
Other calls resolve to visible word helpers. See [word semantics](Scalar.md#rules-for-words)
for wraparound, shifts and zero divisors.

## Reading a charge

For a buffer of length `l` and capacity `c`, the footprint is `1+c`.
The extra cell belongs to the owner. For a reservation of width `w` that
needs a new backing block, let `r = max(l+w, 2*c)`. The entire new block
must fit while the old one is live. A successful allocation releases
the old block only after the copy.

The table gives the charge at each operation. Add evaluated operands
unless the row already includes them. A single number in the steps column
means equal grant and debit. The cells column gives the change in occupied
storage, with temporary peaks stated separately. Only calls marked with
a frame increase call depth.

| Operation | Steps | Cells or frame |
|---|---|---|
| Word literal or read, including an available length | 1 | 0 |
| Word operator, including `min`, `max`, `select` | 1 plus all operands | 0 |
| Word helper | Arguments plus body | 0 |
| Helper write or return | 1 plus expression | 0 |
| Register equality or inequality with a literal in a helper, loan or stream | 1 for the branch test | 0 |
| Other helper test or named pool `if` | 1 plus expression | 0 |
| Helper `repeat` | 2 for setup, 1 per visited iteration plus body | 0 |
| [`if fits resume` or `if fits cancel`](Resumption.md) | 4 for reading the handle size, constant, comparison and branch | 0 |
| Named `repeat` or bounded read-only traversal | 1 per scheduled visit plus any executed body | 0 |
| Named `array` or saved `word` | 1 plus any initializer | +1 |
| Named `set` or saving a returned word | 1 plus any expression | 0 |
| Drop an array or saved word | 1 | −(1+c) or −1 |
| Push with spare capacity | 1 | 0 |
| Push when full | 2+l | peak max(1,2*c), then release c |
| Trim or inspect last | 3 or 2 | 0 |
| Pop | 2 if empty, 5 on success | 0 |
| Named checked read | 1 plus index expression | 0 |
| Structural `testLen` | 2 | 0 |
| Structural `loanGate k` | grant k plus l if full, debit 0 | 0 |
| Reservation already fits | 2+w | 0 |
| Reservation grows | 2+w+l | peak r, then release c |
| Reservation refused | grant 2+w+l, debit 2 | 0 |
| Finish the prepaid write | 0 plus any value expression | 0 |
| Cancel a pending write | grant 0, debit −w | Keep the backing block |
| Procedure, structural or pool-to-kernel call | 1 plus arguments and body | +1 frame during call |
| Loan assignment, store, general test or return | 1 plus expression and address costs | 0 |
| Loan load, break, next or swap | 1, 1, 1 or 3 plus any address costs | 0 |
| Loan loop | 1 for setup plus optional limit, 1 per visit plus body | 0 |
| Stream scan | 1 to open, 1 per single or 2 per paired visit, plus merge comparison when present | 0 |
| Stream write, emission, return or general test | 1 plus expression | 0 |
| Stream checked lookup | 2 plus expression | 0 |
| Pool-to-stream call | 1 plus arguments and plan, any reservation, then arguments and second pass on success | +1 frame during call |
| Structural grouping, projection, match, loop control | 0 | 0 |

In named source, `reserve a 3 { … } else { … }` spends one step evaluating
the literal width. `issue a 3;` embeds it in the primitive at no extra
cost. When a computed width exceeds its declared limit, the program
takes the refusal arm before attempting a reservation.
A named `push a 1;` charges one tick for the literal as well as the push.
A structural `push 1;` embeds the literal directly. For example, creating
an empty array, pushing one literal and dropping the array in a named pool
costs **5 steps** and needs **2 cells**.

[Loan address charges](Loan.md#prices-and-guarantees), [stream scans](Stream.md#reading-prices)
and [word branches](Scalar.md#reading-the-price) specify the special cases.
The [store interpreter](../V/Store.lean) and [reservation semantics](../V/Buffer.lean)
determine exact storage transitions. `funding` reports one path. `check`
also considers branches that a specific pool size might never take.
The [amortized calculation](../V/Offer.lean) can cover a push with four
steps and three cells by accounting for the potential on the input and
output. These figures are for the primitive alone.

## Checker limits

- [Evaluation](../V/Evaluate.lean) starts with 6,000,000 work units per
  run or sweep. A primitive or explicit structural tick takes one unit.
  Push, trim and append operations on lists also spend one unit per pair
  of old words (rounded up), plus one per word in a reserved suffix being
  written. These costs affect checker work only.
- Each edit must fit within 250,000 steps and the remaining work allowance.
  A static ceiling can establish this directly. Scalar expressions, loans
  and streams can instead check the executed path against the limit and
  remaining draw. Argument expressions for loans and streams are prepaid
  at their declared price. The actual edit charge is then debited once.
  A checker limit can leave a statically funded program inconclusive.
- [Sweeps](../V/Scan.lean) can advance across 4,096 changes in reservation
  outcomes. A refusal-free prefix can be reused across larger sizes.
  Exhausting a limit leaves the query inconclusive.
- The linked and portable prices of a named block are each limited to
  16,384 expression nodes.
  [Polynomial comparison](Loan.md#prices-and-guarantees) has its own
  131,072-unit expansion limit. A source ceiling beyond this limit can
  fail before the comparison.
- The [procedure fact checker](Postconditions.md) allows up to 64
  normalized clauses, 128 alternative shapes and 128 independent upper
  bounds per observation after normalization. An equality counts as two clauses. For each
  distinct entry guard and input alternative the checker divides 131,072
  analysis units among subterms, branches and loop visits. A call uses
  its published facts in one unit. An upper-bound proof may also split
  once at a threshold, adding up to two analyses per clause and input
  alternative. Losing precision can leave an exit or amount unproved.
- A compiled procedure carries a [checked summary](../V/Static.lean).
  When a linked core tree exceeds 65,536 nodes counting repeated calls,
  the static checker uses its amortized summary and `price` for a procedure
  reports only the published bound. This avoids expanding shared callees.

These are conservative limits on parts of the compiler. They can prevent
an answer even when a valid V budget exists. They give no bound on the
host time or memory consumed by a unit of work.
