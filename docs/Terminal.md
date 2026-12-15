# Terminals

For binary stdin and stdout from an owning library, see [Binary I/O](Pipes.md).

A terminal reads one command per input line. Its natural-number state persists across commands. The `start` block runs once with the declared initial state. The step and frame limits apply independently to `start` and each invocation of a handler.

## Run a terminal

Save this program as `tally.v`.

```text
terminal tally steps 6 frames 0 {
  state total = 0;

  start { say "Enter add NUMBER or read."; }

  on add amount {
    set total = total + amount;
    show "Total: " total;
  }

  on read { show "Total: " total; }
}
```

```sh
lake exe v check tally.v
lake exe v play tally.v
printf 'add 4\nadd 3\nread\nquit\n' | lake exe v play tally.v
```

`check` prints the inferred step bound and frame requirement for each block. In the sample run, `add 4` prints `Total: 4`, then both `add 3` and `read` print `Total: 7`. Append `--meter` to `play` to print the work and peak frame reservation for each executed block against the declared limits.

Enter the handler name alone or followed by its single natural-number argument. Whitespace separates the words and blank lines are ignored. Invalid commands or arguments produce a diagnostic and leave the session state intact. Enter `quit`, reach end of input, or execute `stop;` to end the session.

## Syntax

Zero or more checked function declarations may precede the terminal. Declare all state fields before `start`, then declare at least one handler. State field and handler names must be unique within their respective lists. An optional handler parameter is read-only and must have a name distinct from all state fields. The host reserves `quit`.

```text
terminal NAME steps NAT frames NAT {
  state NAME = NAT;         // zero or more
  start BLOCK
  on NAME [PARAM] BLOCK      // one or more
}

BLOCK ::= "{" STMT* "}"
STMT  ::= "set" NAME "=" EXPR ";"
        | "say" STRING ";"
        | "show" STRING EXPR ";"
        | "if" EXPR CMP EXPR BLOCK ["else" BLOCK]
        | "repeat" SIZE BLOCK
        | "call" NAME "(" SIZE "," EXPR ")" "into" NAME ";"
        | "stop" ";"
SIZE  ::= NAT | "min" "(" EXPR "," NAT ")"
CMP   ::= "==" | "!=" | "<" | "<=" | ">" | ">="
```

`NAT` is a decimal natural-number literal. An expression can read a literal, state field, or current handler argument. Parentheses group expressions. Multiplication, division and remainder bind more tightly than addition and subtraction. Operators of equal precedence associate to the left. Subtraction saturates at zero. Division rounds down, with `x / 0 = 0` and `x % 0 = x`.

Double-quoted output literals are single-line text. The lexer rejects control characters and reads backslashes literally. Source comments begin with `//` and run to the end of the line.

A syntax error, unknown field or function, duplicate name within a declaration list, or exceeded step or frame limit rejects the file before play. Both arms of every conditional and every loop body are checked.

## Work and frames

An expression charges one step per literal, variable read, and binary operator. Parentheses cost zero. A literal size `N` has limit `N` and costs zero to read. A size `min(EXPR, N)` evaluates `EXPR` once, clamps it to `N`, and charges the expression cost plus two. This form is available in a repeat count or a call's size argument.

| Statement | Effect and step charge |
| --- | --- |
| `set FIELD = EXPR;` | Update the state field. Charge one plus the expression cost. |
| `say "text";` | Print one line. Charge one. |
| `show "label" EXPR;` | Print the label immediately followed by the value on one line. Charge one plus the expression cost. |
| `if A CMP B { ... } else { ... }` | Evaluate both operands and execute the selected arm. Charge their expression costs, one for the test, and the work of the selected arm. Use the larger arm bound in the static check. An omitted arm is empty. |
| `repeat SIZE { ... }` | Evaluate the size before the first iteration and keep that count as state changes. Charge the size cost, one for setup, and one plus the body's work for each iteration entered. Use the size limit and the body bound in the static check. |
| `call FN(SIZE, EXPR) into FIELD;` | Use the size as the callee's `n` and the expression's value as its starting register. Store its result in the field. Charge the size and expression costs, one for the call, and the callee's actual work. The checker reserves the larger of the callee's zero and positive entry budgets at the size limit. |
| `stop;` | Charge one and end the session immediately, keeping output already produced. This skips the rest of the current block and any enclosing sequence or loop. |

Sequences add step bounds and empty blocks cost zero. Static bounds still include commands that a preceding `stop;` can skip. A call reserves one frame plus the callee's advertised capacity. The static bound uses the maximum reservation across a sequence or the two branch arms. Repeats reuse their body's reservation across iterations and have a zero frame bound when the size limit is zero.

## Proof boundary

The Lean block type carries a proof that the evaluator's modeled work and frame reservation stay within its bounds for every argument and starting state. Terminal admission checks those bounds against the declared limits. Function calls reuse the checked, fuel-accounted machine runner. The parser and CLI provide source handling, input, and printing outside the modeled counters. [Terminal admission](../V/Terminal.lean) · [Block costs and bounds](../V/Turn.lean) · [Function dispatch](../V/Job.lean) · [Stack runner](../V/Stack.lean) · [Terminal parser](../V/Parser/Terminal.lean) · [CLI](../Main.lean)
