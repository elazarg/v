import V.Stream

namespace V.Borrow

/-- A leading parameter test decides whether the caller must fund the
    continuation. Both arms use the same frame and linear destination. -/
def StreamFn.guard (f : StreamFn) (stmt : ArrayStmt) (budget : Option Cost)
    (i : Fin f.decl.params.length) (value : Word)
    (ret : Exit (Vector Word f.decl.params.length) f.decl.returnsWord) :
    Except String StreamFn := do
  let decl : ArrayFn := { f.decl with budget, body := stmt :: f.decl.body }
  let estimate := Cost.add (.lit 1) ((Cost.lit ret.cost).join f.bound)
  let bound := budget.getD estimate.normalize
  let some proof := estimate.proveBound bound | throw (estimate.boundFailure bound)
  let shape := Stream.Plan.guardEq i.val value ret.cost f.plan
  let plan := if budget.isSome then Stream.Plan.uniform bound else shape
  have upper (b : Buffer) (inputs : List Buffer) :
      shape.eval b inputs ≤ bound.eval (b.data.size + Stream.size inputs) := by
    apply Nat.le_trans _ (proof.sound _)
    simp only [shape, Stream.Plan.eval, List.getElem?_nil, Stream.choice]
    exact Nat.add_le_add_left (Nat.max_le.mpr
      ⟨Cost.le_join_left (.lit ret.cost) f.bound _,
       Nat.le_trans (f.ceiling b inputs) (Cost.le_join_right _ _ _)⟩) _
  let run (b : Buffer) (inputs : List Buffer) (args : Vector Word decl.params.length)
      (space : Nat) : StreamOut b space (plan.eval b inputs args.toList)
        (Stream.growth f.limit args b.data.size (f.markers + Stream.bill f.emits inputs))
        f.depth decl.returnsWord :=
    have cover : shape.eval b inputs args.toList ≤ plan.eval b inputs args.toList := by
      unfold plan
      split
      · exact Nat.le_trans (shape.eval_le _ _ _) (upper b inputs)
      · exact Nat.le_refl _
    have key : args.toList[i.val]? = some (args.get i) := by
      rw [List.getElem?_eq_getElem (by simp [decl])]
      simp; rfl
    have paid : 1 + (if (args.get i) = value then ret.cost else
        f.plan.eval b inputs args.toList) ≤ plan.eval b inputs args.toList := by
      simpa only [shape, Stream.Plan.eval, key, Stream.choice] using cover
    if hit : (args.get i) = value then
      let out := ret.run args
      ⟨.ok out.val, b, 1 + out.spent, 0,
        by rw [ite_eq_left hit] at paid; exact Nat.le_trans (Nat.add_le_add_left out.paid _) paid,
        by omega, by simp, 0, by simp [Completion.isFull]⟩
    else
      let out := f.run b inputs args space
      ⟨out.result, out.after, 1 + out.work, out.scratch,
        by rw [ite_eq_right hit] at paid; exact Nat.le_trans (Nat.add_le_add_left out.paid _) paid,
        out.fits, out.length, out.peak, out.unchanged⟩
  return {
    refusal := f.refusal
    decl, bound, plan, limit := f.limit, depth := f.depth, markers := f.markers, emits := f.emits
    ceiling b inputs := by
      unfold plan
      split
      · exact Nat.le_refl _
      · exact upper b inputs
    run
    admission :=
      if same : f.limit = some i ∧ value.val = 0 then
        f.admission.map fun cert =>
          ⟨1 + cert.refusal, fun b inputs args space => by
            dsimp only [run]
            split
            · next hit =>
                have zero : Stream.growth f.limit args b.data.size
                    (f.markers + Stream.bill f.emits inputs) = 0 := by
                  simp [same.1, Stream.growth, hit, same.2]
                have fits := b.fits
                refine ⟨?_, by simp [Completion.isFull], fun _ => ?_⟩
                · simp [Completion.isFull, Stream.required, zero, Nat.not_lt.mpr fits]
                · simp [zero, Nat.max_eq_left fits, Nat.not_lt.mpr fits]
            · have h := cert.sound b inputs args space
              exact ⟨h.full, fun full => Nat.add_le_add_left (h.work full) _, h.success⟩⟩
      else none
  }

/-- A leading guard can inspect a private slot before any stream action.
    Set up the frame once for all tests and the continuation. A private
    index has no meaning in the public argument list, so publish the
    uniform bound and the ordinary output envelope. -/
def StreamFn.withFrame (f : StreamFn) (decl : ArrayFn) (initial : Nat)
    (prepare : Vector Word decl.params.length → Timed (Vector Word f.decl.params.length) initial) :
    Except String StreamFn := do
  let estimate := Cost.add (.lit initial) f.bound
  let bound := decl.budget.getD estimate.normalize
  let some proof := estimate.proveBound bound | throw (estimate.boundFailure bound)
  if ret : f.decl.returnsWord = decl.returnsWord then
    return {
      refusal := f.refusal
      decl, bound, plan := .uniform bound, ceiling _ _ := Nat.le_refl _
      emits := f.emits, markers := f.markers, depth := f.depth
      run b inputs args space := by
        let frame := prepare args
        let words := frame.val
        let out := f.run b inputs words space
        have paid := Nat.le_trans out.paid (Nat.le_trans
          (f.plan.eval_le b inputs words.toList) (f.ceiling b inputs))
        have slots : Stream.growth f.limit words b.data.size
            (f.markers + Stream.bill f.emits inputs) ≤ f.markers + Stream.bill f.emits inputs := by
          unfold Stream.growth
          split
          · exact Nat.le_refl _
          · exact Nat.min_le_left _ _
        rw [← ret]
        exact ⟨out.result, out.after, frame.spent + out.work, out.scratch,
          Nat.le_trans (Nat.add_le_add frame.paid paid) (proof.sound _), out.fits,
          ⟨out.length.1, Nat.le_trans out.length.2 (Nat.add_le_add_left slots _)⟩, out.peak, out.unchanged⟩ }
  else throw "stream frame changed the result type"

end V.Borrow
