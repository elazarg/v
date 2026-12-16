import V.Decimal
import V.Pool

namespace V.Experiment

/-- Vary one quantity at a time. A draw transfers credits out of the
    host balance, so changing the pool's total steps cannot replace it. -/
inductive Limit where
  | steps | cells | slots | frames | draw
  deriving BEq

def Limit.name : Limit → String
  | .steps => "steps"
  | .cells => "cells"
  | .slots => "slots"
  | .frames => "frames"
  | .draw => "draw"

def Limit.parse (flag : String) : Except String Limit :=
  match ([.steps, .cells, .slots, .frames, .draw] : List Limit).find? (fun l => flag == "--" ++ l.name) with
  | some l => .ok l
  | none => .error s!"unknown pool option '{flag}', expected --steps, --cells, --slots, --frames or --draw"

def Limit.set (p : Pool) (l : Limit) (value : Nat) : Except String Pool :=
  match l with
  | .steps => .ok { p with steps := value }
  | .cells => .ok { p with cells := value }
  | .slots => .ok { p with slots := value }
  | .frames => .ok { p with frames := value }
  | .draw =>
    match p.body with
    | .draw _ :: rest => .ok { p with body := .draw value :: rest }
    | _ => .error "--draw replaces the opening draw, which must be the first pool operation"

abbrev Settings := List (Limit × Nat)

def configure (p : Pool) (settings : Settings) : Except String Pool :=
  settings.foldlM (fun pool pair => pair.1.set pool pair.2) p

private def options : List String → Except String (List (Limit × List Nat))
  | [] => .ok []
  | flag :: rest => do
    let limit ← Limit.parse flag
    let value :: tail := rest | throw s!"expected a natural number after {flag}"
    let values ← (value.splitOn ",").mapM fun token => do
      let some n := decimal? token | throw s!"expected a natural number after {flag}, got '{token}'"
      pure n
    let more ← options tail
    if more.any (·.1 == limit) then throw s!"duplicate option {flag}"
    return (limit, values) :: more

/-- A list denotes independent runs from the same source. Reject a
    second list instead of silently choosing a product or zipping. -/
def parse (args : List String) (multiple : Bool) : Except String (List Settings) := do
  let mut runs : List Settings := [[]]
  for (limit, values) in ← options args do
    if values.length > 1 then
      unless multiple do throw s!"use 'v explore' to compare several values of --{limit.name}"
      if runs.length > 1 then throw "give a list for only one budget at a time"
    runs := runs.flatMap fun settings => values.map fun n => settings ++ [(limit, n)]
  return runs

def single (args : List String) : Except String Settings := do
  let [settings] ← parse args false | throw "expected one pool configuration"
  return settings

def label (settings : Settings) : String :=
  if settings.isEmpty then "source" else
    String.intercalate " " (settings.map fun (l,n) => s!"{l.name}={n}")

private def observation (e : Pool.AuditEvent) : Option String := do
  let op ← e.op
  match op with
  | .apply .. | .bindOwner .. =>
    -- An owning wrapper can handle a refusal internally. Only report
    -- `full` when that is the transfer's actual exit to the pool.
    let status := e.refusal.elim "" (fun r => s!" {r}")
    let receipt := s!"{op.label}{status} need={e.need} spent={e.spent} returned={e.returned}"
    if let some a := e.allowance then
      return receipt ++ s!" pool_held={e.held}\n    sufficient grant={a.grant} free_cells={a.freeCells} frames={a.frames}"
    return receipt
  | .branch .. | .dispatch .. | .pop .. | .read .. | .drop .. => some e.message
  | _ => none

/-- Use the same admitted plan and actual settlement as trace. Do not
    infer an outcome from the amount charged by a call. -/
def report (entries : List Entry) (p : Pool) : Except String (List String) := do
  let ⟨plan, _⟩ ← Pool.prepare entries p
  let audit := plan.execute ()
  let state := plan.state
  let summary := s!"work={audit.spent} peak cells={state.peakCells} slots={state.peakSlots} frames={state.peakFrames}"
  let events := audit.events.foldl (fun lines e =>
    if let some row := observation e then ("  " ++ row) :: lines else lines) []
  return summary :: events

end V.Experiment
