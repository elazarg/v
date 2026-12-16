import V.ScanControl

namespace V.Relink
open Borrow

variable {j k : Nat} {r s : Bool}

/-- For routines that can refuse, compare the complete exit and the
    temporary storage too. Both programs see the same free cells. -/
structure Programs (a b : Program k r) : Prop where
  depth : b.depth = a.depth
  same : ∀ buf args space,
    let x := a.run buf args space
    let y := b.run buf args space
    x.result = y.result ∧ x.after = y.after ∧ x.scratch = y.scratch ∧ x.peak.val = y.peak.val

inductive Routines : Routine k r → Routine k r → Prop
  | fixed {a b} (h : Same a b) : Routines (.fixed a) (.fixed b)
  | growing {a b} (h : Programs a b) : Routines (.growing a) (.growing b)

theorem Routines.refl (a : Routine k r) : Routines a a := by
  cases a
  · exact .fixed (.refl _)
  · exact .growing ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩

theorem Routines.code {a b : Routine k r} (h : Routines a b) : Programs a.code b.code := by
  cases h with
  | growing h => exact h
  | fixed h =>
    refine ⟨h.depth, fun buf args _ => ?_⟩
    obtain ⟨er, ea, ep⟩ := h.same buf args (by simp)
    exact ⟨congrArg Completion.ok er, ea, rfl, ep⟩

theorem Routines.init {a b : Routine k r} (h : Routines a b) (frame : Frame j k) :
    Routines (a.init frame) (b.init frame) := by
  cases h with
  | growing h => exact .growing ⟨h.depth, fun buf xs => h.same buf (frame.run xs)⟩
  | fixed h =>
    refine .fixed ⟨congrArg (0 + ·) h.depth, fun buf xs slot => ?_⟩
    obtain ⟨er, ea, ep⟩ := h.same buf (frame.run xs) slot
    exact ⟨er, ea, congrArg (0 + ·) ep⟩

theorem Same.reserve {a b : Tail k true r} (h : Same a b) :
    Programs (.reserve a) (.reserve b) := by
  refine ⟨h.depth, fun buf args space => ?_⟩
  dsimp only [Program.reserve]
  split
  · rename_i spare
    obtain ⟨er, ea, ep⟩ := h.same buf args (fun _ => spare)
    exact ⟨congrArg Completion.ok er, ea, rfl, ep⟩
  · split
    · have room : buf.data.size < max 1 (2 * buf.capacity) := by have := buf.fits; omega
      obtain ⟨er, ea, ep⟩ := h.same ⟨buf.data, _, Nat.le_of_lt room⟩ args (fun _ => room)
      exact ⟨congrArg Completion.ok er, ea, rfl, ep⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩

theorem Same.bind {a b : Tail k false r} (h : Same a b) (callee : Program j s)
    (dest : Tail.Destination k s) (cost : Nat) (pass : Vector Word k → Timed (Vector Word j) cost)
    (dispatch : Nat) :
    Programs (callee.bind dest cost pass a dispatch) (callee.bind dest cost pass b dispatch) := by
  refine ⟨congrArg (max (dispatch + callee.depth)) h.depth, fun buf args space => ?_⟩
  dsimp only [Program.bind]
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · rename_i result _
    let sub := callee.run buf (pass args).val space
    obtain ⟨er, ea, ep⟩ := h.same sub.after (dest.store result args) (by simp)
    exact ⟨congrArg Completion.ok er, ea, rfl, congrArg (max (dispatch + sub.peak.val)) ep⟩

theorem Same.guard {a b : Tail k false r} (h : Same a b)
    (test : Condition (Vector Word k)) (ret : Exit (Vector Word k) r) :
    Same (.guardReturn test ret a) (.guardReturn test ret b) := by
  refine ⟨h.depth, fun buf args slot => ?_⟩
  dsimp only [Tail.guardReturn]
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact h.same buf args slot

theorem Programs.guard {a b : Program k r} (h : Programs a b)
    (test : Condition (Vector Word k)) (ret : Exit (Vector Word k) r) :
    Programs (.guardReturn test ret a) (.guardReturn test ret b) := by
  refine ⟨h.depth, fun buf args space => ?_⟩
  dsimp only [Program.guardReturn]
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact h.same buf args space

namespace Rebound
variable {env : WordEnv} {f : ArrayFn} {ops linked : List ArrayStmt} {n : Nat}

private theorem empty (h : Rebound env f ops linked n) : ops = [] ↔ linked = [] := by
  cases h <;> simp

private theorem ret (h : Rebound env f ops linked n) (v : Option Expr) :
    ops = [.ret v] ↔ linked = [.ret v] := by
  cases h with
  | step _ _ next => simp [next.empty]
  | _ => simp

private theorem tails (rule : LoopRule) (fs : Table) (room r : Bool)
    (h : Rebound env f ops linked n) :
    Both Same (compileTail rule fs f room r ops) (compileTail rule fs f room r linked) :=
  fun _ _ ha hb => h.sound ha hb

private theorem plain (rule : LoopRule) (fs : Table) (r : Bool) (h : Rebound env f ops linked n) :
    Both Routines (do return .fixed (← compileTail rule fs f false r ops))
      (do return .fixed (← compileTail rule fs f false r linked)) := by
  refine (h.tails rule fs false r).bind ?_
  intro _ _ same
  exact Both.pure (.fixed same)

private theorem noGuard {yes no rest : List ArrayStmt} (test : Expr)
    (normal : ¬ ∃ v, yes = [.ret v] ∧ no = []) (rule : LoopRule) (fs : Table) (f : ArrayFn)
    (r : Bool) :
    compileProgram rule fs f r (.branch test yes no :: rest) =
      (do return .fixed (← compileTail rule fs f false r (.branch test yes no :: rest))) := by
  apply compileProgram.eq_7 <;> try solve | simp
  intros
  rename_i v _ eq
  simp only [List.cons.injEq, ArrayStmt.branch.injEq] at eq
  exact normal ⟨v, eq.1.2⟩

/-- Compare both executions of the ordinary program compiler. Entry
    guards can bypass a reservation, including its refusal, and a
    delegated call can pass a longer array into a fixed continuation. -/
theorem program (rule : LoopRule) (fs : Table) (r : Bool) (h : Rebound env f ops linked n) :
    Both Routines (compileProgram rule fs f r ops) (compileProgram rule fs f r linked) := by
  induction h with
  | done => exact Both.identical Routines.refl _
  | scan array c next =>
    rw [compileProgram, compileProgram] <;> try solve | simp
    exact plain rule fs r (.scan array c next)
  | @branch yes yes' no no' rest rest' m n count test l u next _ _ ih =>
    by_cases guard : ∃ v, yes = [.ret v] ∧ no = []
    · obtain ⟨v, rfl, rfl⟩ := guard
      rw [(l.ret v).mp rfl, (empty u).mp rfl, compileProgram, compileProgram]
      refine Both.shared ?_; intro condition
      refine Both.shared ?_; intro ret
      refine ih.bind ?_; intro a b link
      cases link with
      | fixed same => exact Both.pure (.fixed (same.guard condition ret))
      | growing same => exact Both.pure (.growing (same.guard condition ret))
    · have normal : ¬ ∃ v, yes' = [.ret v] ∧ no' = [] := by
        rintro ⟨v, hv, he⟩
        exact guard ⟨v, (l.ret v).mpr hv, u.empty.mpr he⟩
      rw [noGuard test guard, noGuard test normal]
      exact plain rule fs r (.branch test l u next)
  | @step rest rest' count stmt ok next ih =>
    by_cases trivial : rest = []
    · rw [trivial, next.empty.mp trivial]
      exact Both.identical Routines.refl _
    have nonempty := mt next.empty.mpr trivial
    cases stmt <;> try contradiction
    case guardEq =>
      rw [compileProgram, compileProgram]
      refine Both.shared ?_; intro i
      refine Both.shared ?_; intro w
      refine Both.shared ?_; intro ret
      refine ih.bind ?_; intro a b link
      cases link with
      | fixed same => exact Both.pure (.fixed (same.guardEq i w ret))
      | growing same => exact Both.pure (.growing (same.guard (.eqLit (fun xs => xs[i]) w) ret))
    case reserve =>
      rw [compileProgram, compileProgram]
      refine Both.shared ?_; intro _
      refine (next.tails rule fs true r).bind ?_; intro a b same
      exact Both.pure (.growing same.reserve)
    case tryCall =>
      rw [compileProgram, compileProgram]
      refine Both.shared ?_; intro _
      refine Both.shared ?_; intro g
      refine Both.shared ?_; intro input
      refine Both.shared ?_; intro dest
      refine (next.tails rule fs false r).bind ?_; intro a b same
      cases g.impl with
      | fixed p => exact Both.pure (.fixed (same.call _))
      | growing p => exact Both.pure (.growing (same.bind p dest input.cost input.timed fs.dispatch))
    all_goals
      rw [compileProgram, compileProgram] <;> try solve | simp [trivial, nonempty]
      · exact plain rule fs r (.step _ ok next)
      all_goals intros; simp_all

end Rebound
end V.Relink
