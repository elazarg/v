import V.Linear
import V.ArrayExpr

namespace V.Linear
open Owned

/-- A step can read the current element and immutable word arguments.
    Saved state is confined to the buffer, position and cleanup credit. -/
def compileEdit (params : List String) (item : String) (edit : Expr) :
    Except String (Borrow.Formula (Borrow.Digit params.length)) := do
  if params.contains item then throw s!"walk element '{item}' shadows a word parameter"
  Borrow.formula (fun name => do
    if name == item then return (·.word)
    let i := params.idxOf name
    if h : i < params.length then return fun d => d.args[i]
    throw s!"unknown word '{name}'") edit

instance : Tagged Walk := ⟨fun _ => .hole, fun _ _ => 0⟩

namespace Code

private def startFlow : Flow k := Flow.binaryWith
  { grant := .single (.const 2), debit := .const 2, peak := .single (.const 1), growth := .const 1 }
  { grant := .single (.const 2), debit := .const 1, facts.stable := true }
  false .any .same

private theorem start_covers (args : Vector Word k) (b : Buffer) (s : Nat) :
    startFlow.Covers args (Walk.start b s) := by
  unfold Walk.start
  split
  · exact ⟨_, _, List.mem_cons_self, Path.any_rel.wrap [false],
      by simp [Effect.Covers, cells], by simp [Facts.Holds]⟩
  · exact ⟨_, _, List.mem_cons_of_mem _ List.mem_cons_self, Path.same_rel.wrap [true],
      by simp [Effect.Covers, cells], by simp [Facts.Holds, room]⟩

def start : Body k .array opening :=
  let beginWalk : Code k Buffer (Walk ⊕ Buffer) :=
    ⟨startFlow, fun args b space gate => do
      gate 2
      return ⟨Walk.start b space, start_covers args b space⟩⟩
  beginWalk.seq (branch left (left.seq right))

private def advanceFlow (cost : Nat) : Flow k := Flow.binary
  { grant := .single (.const (4 + cost)), debit := .const (4 + cost) }
  { grant := .single (.const 1), debit := .const 1 }

private theorem advance_covers (args : Vector Word k) (w : Walk) (edit : Word → Word)
    (cost space : Nat) : (advanceFlow cost).Covers args (w.advance edit cost space) := by
  unfold Walk.advance
  split
  · exact ⟨_, _, List.mem_cons_self, Path.emit_rel [false] .hole,
      by simp [Effect.Covers, cells, Buffer.write], by simp [Facts.Holds]⟩
  · exact ⟨_, _, List.mem_cons_of_mem _ List.mem_cons_self, Path.emit_rel [true] (tags w.buf),
      by simp [Effect.Covers, cells], by simp [Facts.Holds]⟩

def advance (formula : Borrow.Formula (Borrow.Digit k)) : Body k .walk progress :=
  let step : Code k Walk (Walk ⊕ Buffer) :=
    ⟨advanceFlow formula.cost, fun args w space gate => do
      let edit := fun word => formula.read ⟨word, args⟩
      gate (if w.pos < w.buf.data.size then 4 + formula.cost else 1)
      return ⟨w.advance edit formula.cost space, advance_covers args w edit formula.cost space⟩⟩
  step.seq (branch left (left.seq right))

def cancelWalk : Body k .walk .array :=
  ⟨.one .any, fun _ w s _ => .ok ⟨w.cancel s,
    ⟨_, _, List.mem_cons_self, Path.any_rel, by simp [Effect.Covers, Walk.cancel]; exact Nat.le_succ _,
      by simp [Facts.Holds]⟩⟩⟩

end Code
end V.Linear
