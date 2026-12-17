import V.Scope
import V.Conservation

/-! A checked removal first inspects the last slot. Only the success arm
shortens the owner, using the same trim primitive as an explicit discard.
The returned word is a local in the success arm. -/
namespace V.Named
open Static Store

abbrev Popped := Kind.sum (.pair .word .buffer) .buffer

/-- Inspecting a last word refines the length on the successful arm.
The ordinary trim rule can then charge exactly one fewer initialized
word and expose another spare slot, even for an unknown entry length. -/
private def lastFlow : Fact.Flow := fun m =>
  let present := Fact.Mark.inl (.pair .unknown (.pair m.fst (.words (Transfer.atLeast m.snd.size 1) m.snd.origin)))
  let absent := Fact.Mark.inr (.pair m.fst (.words (Transfer.atMost m.snd.size 0) m.snd.origin))
  if Transfer.nonempty m then [present]
  else if Transfer.covered m.snd.size (.lit 0) then [absent]
  else [present, absent]

/-- The decision made before removing the last word. -/
def peekLast (b : Buffer) : Sum (Word × Buffer) Buffer :=
  match b.data.getLast? with
  | some x => .inl (x,b)
  | none => .inr b

private def inspectLast : Edit .buffer Popped where
  apply := peekLast
  same b := by
    unfold peekLast
    cases b.data.getLast? <;>
      simp [Popped, Kind.measure, Account.totals, sum, pair, wordSize] <;>
        exact ⟨rfl,rfl,rfl,rfl⟩
  price _ := 2
  mono _ := Nat.le_refl _
  actual _ := 2
  paid _ := Nat.le_refl _
  formula := .lit 2
  agrees _ := rfl
  flow := lastFlow
  describes := by
    intro b root m ok
    change Fact.Holds root m (bufferSize.view b) at ok
    unfold peekLast
    cases eq : b.data.getLast? with
    | none =>
      have empty := List.getLast?_eq_none_iff.mp eq
      have small : Transfer.nonempty m = false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        have := Transfer.nonempty_ok ok yes
        simp [empty] at this
      change Fact.Holds root m (.pair (.atom b.spare) (.words b.data)) at ok
      exact ⟨.inr (.pair m.fst (.words (Transfer.atMost m.snd.size 0) m.snd.origin)), by simp [lastFlow, small]; split <;> simp,
        ok.fst, Transfer.atMost_ok ok.snd.size (by simp [empty]), ok.snd.origin⟩
    | some x =>
      have pos : 1 ≤ b.data.length := by
        obtain ⟨xs,he⟩ := List.getLast?_eq_some_iff.mp eq
        simp [he]
      change Fact.Holds root m (.pair (.atom b.spare) (.words b.data)) at ok
      refine ⟨.inl (.pair .unknown (.pair m.fst (.words (Transfer.atLeast m.snd.size 1) m.snd.origin))), ?_, ?_⟩
      · have possible : Transfer.covered m.snd.size (.lit 0) = false := by
          apply Bool.eq_false_iff.mpr
          intro yes
          have z : b.data.length ≤ 0 := Transfer.covered_ok ok.snd.size yes
          omega
        simp only [lastFlow, possible, Bool.false_eq_true, ite_false]
        split <;> simp
      · exact ⟨trivial, ok.fst, Transfer.atLeast_ok ok.snd.size pos, ok.snd.origin⟩

def popLast : Code .buffer Popped :=
  .seq (.prim (.edit inspectLast))
    (.branch (.seq (.second (.prim .trim)) .inl) .inr)

def popFrom (xs : Fields) (key : String) : Except String
    (Code (layout xs) (.sum (.pair .word (layout xs)) (layout xs))) := do
  let p ← pick key .buffer xs
  return .seq p.take (.seq (.first popLast) (.seq .dist
    (.branch (.seq .assoc (.seq (.second p.put) .inl)) (.seq p.put .inr))))

theorem popLast_run (b : Buffer) (s : Nat) :
    popLast.code.run sem b s =
      match b.data.getLast? with
      | some x => (.inl (x,trim b), Usage.tick 5)
      | none => (.inr b, Usage.tick 2) := by
  cases h : b.data.getLast? <;>
    simp only [popLast, Block.seq, Block.prim, Block.branch, Block.second, Block.swap,
      Block.first, Block.inl, Block.inr, Block.leaf, Prog.run, Prog.thenRun, sem, inspectLast, peekLast, h] <;> rfl

/-- No sentinel is reserved. Even a zero in the final slot is a successful pop. -/
theorem popLast_success (b : Buffer) (s : Nat) (xs : List Word) (x : Word)
    (h : b.data = xs ++ [x]) :
    ∃ out : Buffer, popLast.code.run sem b s = (.inl (x,out), Usage.tick 5) ∧
      out.data = xs ∧ out.cap = b.cap ∧ out.stock.phi ≤ b.stock.phi := by
  refine ⟨trim b, ?_, ?_, rfl, ?_⟩
  · rw [popLast_run, List.getLast?_eq_some_iff.mpr ⟨xs,h⟩]
  · simp [trim, h]
  · simp [Buffer.stock, Stock.ofSize, trim]
    omega

theorem popLast_empty (b : Buffer) (s : Nat) (h : b.data = []) :
    popLast.code.run sem b s = (.inr b, Usage.tick 2) := by
  rw [popLast_run, List.getLast?_eq_none_iff.mpr h]

theorem popLast_accounted (b : Buffer) (s : Nat) :
    let r := popLast.code.run sem b s
    Balanced bufferSize Popped.measure b r ∧ Covered bufferSize Popped.measure b r (.tick 5) := by
  exact ⟨popLast.shape.balanced b s, popLast.shape.covered b s b.data.length (Nat.le_refl _)⟩

end V.Named
