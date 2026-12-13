import V.Stream

namespace V.Borrow.Stream

/-- Quote the reservation before the caller has materialized any arrays.
    Only the destination capacity and initialized lengths are needed. -/
def Plan.atLengths (plan : Plan) (d capacity : Nat) (lengths : List Nat) (words : List Word := []) : Nat :=
  match plan with
  | .uniform bound => bound.eval (d + lengths.sum)
  | .scan base rates => base + (rates.zipWith (· * ·) lengths).sum + (2*d - capacity)
  | .capped base i visit => cappedCost base visit d capacity (lengths.headD 0) words[i]?
  | .batch base growing visit =>
    let m := lengths.headD 0
    base + (if capacity < d + growing.toNat * m then d else 0) + visits visit growing d m
  | .finish prior rate index price =>
    prior.atLengths d capacity lengths words +
      price.eval (finalLength d (lengths.headD 0) rate index words)
  | .drain base emits step test =>
    drainCost base emits step test d capacity (lengths.headD 0) (lengths.tail.headD 0)
  | .requireLength width refusal rest =>
    if d < width then refusal else rest.atLengths d capacity lengths words
  | .guardEq i v stop rest =>
    choice words[i]? v stop (fun _ => rest.atLengths d capacity lengths words)

private theorem zip_bill (rates : List Nat) (inputs : List Buffer) :
    (rates.zipWith (· * ·) (inputs.map (·.data.size))).sum = bill rates inputs := by
  induction rates generalizing inputs with
  | nil => simp [bill]
  | cons r rs ih =>
    cases inputs with
    | nil => simp [bill]
    | cons b bs => simp [bill, ih]

theorem Plan.atLengths_eq (plan : Plan) (b : Buffer) (inputs : List Buffer)
    (words : List Word := []) :
    plan.atLengths b.data.size b.capacity (inputs.map (·.data.size)) words = plan.eval b inputs words := by
  induction plan with
  | requireLength _ _ rest ih | guardEq _ _ _ rest ih => simp only [atLengths, eval, ih]
  | finish prior rate index price ih =>
    simp only [atLengths, eval, ih]
    cases inputs <;> rfl
  | uniform => rfl
  | scan => simp only [atLengths, eval, zip_bill, Buffer.potential]
  | batch | capped => cases inputs <;> rfl
  | drain =>
    cases inputs with
    | nil => rfl
    | cons _ rest => cases rest <;> rfl

/-- The same result bounds every execution with this shape, independent
    of word contents, scalar arguments and the caller's available cells. -/
theorem quote_sound (f : StreamFn) (b : Buffer) (inputs : List Buffer)
    (args : Vector Word f.decl.params.length) (space : Nat) :
    let q := f.plan.atLengths b.data.size b.capacity (inputs.map (·.data.size))
    (f.run b inputs args space).work ≤ q ∧ q ≤ f.bound.eval (b.data.size + size inputs) := by
  simp only [Plan.atLengths_eq]
  exact ⟨Nat.le_trans (f.run b inputs args space).paid (f.plan.eval_le _ _ _), f.ceiling b inputs⟩

theorem quote_words_sound (f : StreamFn) (b : Buffer) (inputs : List Buffer)
    (args : Vector Word f.decl.params.length) (space : Nat) :
    let q := f.plan.atLengths b.data.size b.capacity (inputs.map (·.data.size)) args.toList
    (f.run b inputs args space).work ≤ q ∧ q ≤ f.plan.eval b inputs := by
  simp only [Plan.atLengths_eq]
  exact ⟨(f.run b inputs args space).paid, f.plan.eval_le _ _ _⟩

end V.Borrow.Stream
