import TestSuite.Support

namespace TestSuite.Terminals
open V

private def terminalSource (steps frames : Nat) (body : String) : String :=
  s!"terminal smoke steps {steps} frames {frames} " ++ "{" ++ body ++ "}"

private def prepareTerminal (source : String) : IO (Σ t : Terminal, Terminal.Ready t) := do
  let (decls, terminal) ← fromExcept (parseTerminal source)
  let entries ← fromExcept (check decls)
  let ready ← fromExcept (Terminal.compile entries terminal)
  return ⟨terminal, ready⟩

private def expectTerminalError (label detail source : String) : IO Unit := do
  let (decls, terminal) ← fromExcept (parseTerminal source)
  let entries ← fromExcept (check decls)
  expectErrorContaining label detail (Terminal.compile entries terminal)

private def testTerminalValidation : IO Unit := do
  for (label, detail, body) in [
    ("state names are unique", "duplicate state field", "state x = 0; state x = 1; start {} on go {}"),
    ("commands are unique", "duplicate command", "start {} on go {} on go x {}"),
    ("quit is reserved", "'quit' is reserved", "start {} on quit {}"),
    ("parameters cannot shadow fields", "'x' shadows a state field", "state x = 0; start {} on go x {}"),
    ("parameters cannot be assigned", "unknown state field 'x'", "start {} on go x { set x = 1; }"),
    ("parameters are local to the handler", "unknown state field 'x'",
      "start {} on first x {} on next { show \"x=\" x; }"),
    ("unknown functions are rejected", "unknown function 'missing'",
      "state x = 0; start {} on go { call missing(0, x) into x; }")
  ] do
    expectTerminalError label detail (terminalSource 50 2 body)
  expectTerminalError "dead branches still contribute to the step limit" "on go needs 4 steps, limit 3"
    (terminalSource 3 0 "start {} on go { if 0 == 1 { say \"unreachable\"; } }")
  expectTerminalError "dead branches still contribute to the frame limit" "on go needs 1 frame, limit 0"
    ("fn step(n) steps exact 1 { inc; } " ++ terminalSource 50 0
      "state x = 0; start {} on go { if 0 == 1 { call step(0, x) into x; } }")
  for (label, detail, body) in [
    ("start is required", "expected 'start'", "on go {}"),
    ("at least one handler is required", "expected 'on'", "start {}"),
    ("ceiling must be a literal", "a natural number literal for the upper bound",
      "start {} on go x { repeat min(x, x) {} }"),
    ("capped expression is allowed only as a size", "expected ';'",
      "state x = 0; start {} on go { set x = min(x, 2); }"),
    ("comparison must be contiguous", "expected a natural number, variable name, or '('",
      "start {} on go { if 0 < = 1 {} }"),
    ("strings cannot span lines", "control character in string literal",
      "start { say \"line\nline\"; } on go {}")
  ] do
    expectErrorContaining label detail (parseTerminal (terminalSource 50 2 body))
  expectErrorContaining "terminal must be last" "expected end of input"
    (parseFile (terminalSource 50 2 "start {} on go {}" ++ " fn step(n) steps infer {}"))

private def testTerminalTurns : IO Unit := do
  let ⟨_, ready⟩ ← prepareTerminal (terminalSource 100 0 "
    state left = 3;
    start { say \"ready\"; }
    on sample { repeat min(left, 5) { set left = left - 1; } show \"left=\" left; }
    on halt {
      repeat 3 { repeat 3 { if 0 == 0 { say \"stop\"; stop; } say \"inner\"; } say \"outer\"; }
      say \"after\";
    }
  ")
  let start := Terminal.startSession ready
  requireCheck "startup output and work" (start.lines == ["ready"] && start.work == 1)
  expectErrorContaining "unknown event is rejected" "unknown command 'oops'"
    (Terminal.respond ready start "oops")
  expectErrorContaining "event without a parameter rejects extras" "usage: sample"
    (Terminal.respond ready start "sample 1")
  let sampled ← fromExcept (Terminal.respond ready start "sample")
  requireCheck "repeat samples the changing count once"
    (sampled.lines == ["left=0"] && sampled.work == 21 && sampled.frames == 0)
  let zero ← fromExcept (Terminal.respond ready sampled "sample")
  requireCheck "repeat with zero still charges count evaluation and setup"
    (zero.lines == ["left=0"] && zero.work == 6)
  let stopped ← fromExcept (Terminal.respond ready zero "halt")
  requireCheck "nested stop skips later iterations and commands"
    (stopped.stopped && stopped.lines == ["stop"] && stopped.work == 9 && stopped.frames == 0)
  expectErrorContaining "a stopped session cannot respond again" "session has ended"
    (Terminal.respond ready stopped "sample")

private def testTerminalCallAccounting : IO Unit := do
  let worker := "
    fn worker(n) steps at_most ifzero(12, 8) {
      ifzero { inc; inc; } else { dec; }
    }
  "
  let body := "
    state x = 0;
    start {}
    on go { call worker(0, x) into x; show \"x=\" x; }
  "
  expectTerminalError "call reserves the larger entry case" "on go needs 16 steps, limit 15"
    (worker ++ terminalSource 15 1 body)
  let ⟨_, ready⟩ ← prepareTerminal (worker ++ terminalSource 16 1 body)
  let fromZero ← fromExcept (Terminal.respond ready (Terminal.startSession ready) "go")
  requireCheck "zero entry spends actual opaque callee work and retains slack"
    (fromZero.lines == ["x=2"] && fromZero.work == 7 && fromZero.frames == 1)
  let fromPositive ← fromExcept (Terminal.respond ready fromZero "go")
  requireCheck "positive entry spends actual opaque callee work and retains slack"
    (fromPositive.lines == ["x=1"] && fromPositive.work == 6 && fromPositive.frames == 1)

def run : IO Unit := do
  testTerminalValidation
  testTerminalTurns
  testTerminalCallAccounting

end TestSuite.Terminals
