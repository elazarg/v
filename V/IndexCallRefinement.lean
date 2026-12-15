import V.IndexCall
import V.VisitRefinement

namespace V.Borrow.Indexed

variable {k n : Nat} {m : List Domain}

private theorem same_data {a b : Buffer} (eq : a = b) (ha : a.data.size = n)
    (hb : b.data.size = n) : a.data.toVector.cast ha = b.data.toVector.cast hb := by
  cases eq
  rfl

/-- Both helpers see the same argument frame and capacity. Agreement on
    the returned array and word gives the same state to the caller. -/
theorem Scan.Refines.call (c : Tail.FixedCall k) {helper : Tail c.arity false c.returns}
    (callee : helper.Refines c.callee) {dispatch : Nat} (cheaper : dispatch ≤ c.dispatch) :
    (Scan.call {c with callee := helper, dispatch}).Refines (Scan.call c) := by
  refine ⟨Nat.add_le_add cheaper callee.depth, fun ctx s => ?_⟩
  have sub := callee.run (s.buffer ctx.spare) (c.pass s.vars).val (by simp)
  refine ⟨?_, ?_, Nat.add_le_add cheaper sub.peak⟩
  · dsimp only [Scan.call, Tail.FixedCall.run]
    erw [same_data sub.after _ ((c.run (s.buffer ctx.spare) s.vars).length.trans s.data.size_toArray), sub.result]
  · exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right cheaper _) _) sub.work

namespace Path

/-- Changing just one reached call from direct dispatch to inline
    preserves the state and loop decision, saves exactly one step and
    cannot raise the observed peak. The continuation is unchanged. -/
theorem call_inline (c : Tail.FixedCall k) (rest : Path bounded k m Cost)
    (ctx : Scope bounded m n) (s : State k n) :
    let direct := (call {c with dispatch := 1} rest).run ctx s
    let inlined := (call {c with dispatch := 0} rest).run ctx s
    inlined.val.state = direct.val.state ∧ inlined.val.next = direct.val.next ∧
      inlined.val.work + 1 = direct.val.work ∧ inlined.peak.val ≤ direct.peak.val := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;>
    dsimp only [call, withCall, Scan.call, Tail.FixedCall.run, maxPeak] <;> omega

namespace Refines

variable {α β : Type} [Price α] [Price β]

/-- Both the helper and the continuation can change. Each side must
    justify its own price, which can use a different payment argument. -/
theorem withCall {p : Path bounded k m α} {q : Path bounded k m β} (rest : p.Refines q)
    (c : Tail.FixedCall k) {helper : Tail c.arity false c.returns}
    (callee : helper.Refines c.callee) {dispatch : Nat} (cheaper : dispatch ≤ c.dispatch)
    {left : α} {right : β}
    (optPaid : ∀ n, ({c with callee := helper, dispatch} : Tail.FixedCall k).bound.eval n +
      Price.eval p.cost n ≤ Price.eval left n)
    (srcPaid : ∀ n, c.bound.eval n + Price.eval q.cost n ≤ Price.eval right n) :
    (Path.withCall {c with callee := helper, dispatch} p left optPaid).Refines
      (Path.withCall c q right srcPaid) := by
  have calls := Scan.Refines.call c callee cheaper
  have mono {a b u v : Nat} (x : a ≤ u) (y : b ≤ v) : max a b ≤ max u v := by omega
  refine ⟨mono calls.depth rest.depth, fun ctx s => ?_⟩
  let entry : Scope bounded [] _ := ⟨ctx.base, fun i => Fin.elim0 i, ctx.spare⟩
  have sub := calls.run entry s
  dsimp only [Path.withCall]
  rw [sub.state]
  obtain ⟨state, next, work, peak⟩ := rest.run ctx ((Scan.call c).run entry s).state
  exact ⟨state, next, Nat.add_le_add sub.work work, mono sub.peak peak⟩

theorem call {p q : Path bounded k m Cost} (rest : p.Refines q)
    (c : Tail.FixedCall k) {helper : Tail c.arity false c.returns}
    (callee : helper.Refines c.callee) {dispatch : Nat} (cheaper : dispatch ≤ c.dispatch) :
    (Path.call {c with callee := helper, dispatch} p).Refines (Path.call c q) :=
  rest.withCall c callee cheaper (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)

theorem constantCall {p q : Path bounded k m Nat} (rest : p.Refines q)
    (c : Tail.FixedCall k) {helper : Tail c.arity false c.returns}
    (callee : helper.Refines c.callee) {dispatch : Nat} (cheaper : dispatch ≤ c.dispatch)
    {left right : Nat}
    (optPaid : ∀ n, ({c with callee := helper, dispatch} : Tail.FixedCall k).bound.eval n ≤ left)
    (srcPaid : ∀ n, c.bound.eval n ≤ right) :
    (Path.constantCall {c with callee := helper, dispatch} left optPaid p).Refines
      (Path.constantCall c right srcPaid q) :=
  rest.withCall c callee cheaper (fun n => Nat.add_le_add_right (optPaid n) _)
    (fun n => Nat.add_le_add_right (srcPaid n) _)

/-- A stride proof can pay for a call that previously appeared in an
    ordinary bounded visit. Neither price has to dominate the other. -/
theorem constantCall_uniform {p : Path bounded k m Nat} {q : Path bounded k m Cost}
    (rest : p.Refines q) (c : Tail.FixedCall k) {helper : Tail c.arity false c.returns}
    (callee : helper.Refines c.callee) {dispatch : Nat} (cheaper : dispatch ≤ c.dispatch)
    {cap : Nat}
    (paid : ∀ n, ({c with callee := helper, dispatch} : Tail.FixedCall k).bound.eval n ≤ cap) :
    (Path.constantCall {c with callee := helper, dispatch} cap paid p).Refines (Path.call c q) :=
  rest.withCall c callee cheaper (fun n => Nat.add_le_add_right (paid n) _) (fun _ => Nat.le_refl _)

end Refines

/-- Replacing the callee by a refinement also preserves the result
    of the entire current path. The helper may consume less work. -/
theorem call_refines (c : Tail.FixedCall k) (helper : Tail c.arity false c.returns)
    (refines : helper.Refines c.callee) (dispatch : Nat) (cheaper : dispatch ≤ c.dispatch)
    (rest : Path bounded k m Cost) (ctx : Scope bounded m n) (s : State k n) :
    let opt := call {c with callee := helper, dispatch} rest
    let src := call c rest
    let a := opt.run ctx s
    let b := src.run ctx s
    opt.depth ≤ src.depth ∧ a.val.state = b.val.state ∧ a.val.next = b.val.next ∧
      a.val.work ≤ b.val.work ∧ a.peak.val ≤ b.peak.val := by
  have h := (Refines.refl rest).call c refines cheaper
  exact ⟨h.depth, h.run ctx s⟩

end Path
end V.Borrow.Indexed
