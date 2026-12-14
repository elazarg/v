import V.LinearComposition

namespace V.Linear.Code
open Owned

variable {k : Nat} {A B : Type} [Footprint A] [Footprint B] [Tagged A] [Tagged B]
  {f g : Code k A B}

/-- The pool knows all word arguments and input tags before entering
    the function. Preflight reserves this depth even on a short path. -/
def estimate (f : Code k A B) (xs : Vector Word k) (x : A) : Effect k :=
  ((f.flow.concrete xs).fromInput (tags x)).summary

private theorem estimated {xs : Vector Word k} {x : A} {s : Nat} {r : Receipt x B s}
    (covered : f.flow.Covers xs r) : (f.estimate xs x).Covers xs r :=
  (covered.concrete.fromInput (Tags.refl _)).summary

/-- Execute the dispatch-inclusive code with the pool's actual gate.
    Keep both proofs, so callers can reuse exit-specific guarantees. -/
def runChecked (f : Code k A B) (xs : Vector Word k) (x : A) (s : Nat)
    (check : Nat → Nat → Except String Unit) :
    Except String {r : Receipt x B s // f.flow.Covers xs r ∧ (f.estimate xs x).Covers xs r} := do
  let ⟨r, h⟩ ← f.run xs x s (fun need => check need (f.estimate xs x).depth)
  return ⟨r, h, estimated h⟩

/-- Obtain a covered receipt before choosing the gate. This implication
    would be false for arbitrary Code, which may fail without any gate. -/
theorem Ready.funded {req : Form k} (h : f.Ready req) (xs : Vector Word k) (x : A) (s : Nat)
    (space : req.eval (cells x - 1) xs ≤ s) :
    ∃ r, ∀ check : Nat → Nat → Except String Unit,
      (∀ n, n ≤ r.val.need → check n (f.estimate xs x).depth = .ok ()) →
      f.runChecked xs x s check = .ok r := by
  obtain ⟨u, hu⟩ := h xs x s space
  refine ⟨⟨u.val, u.property, estimated u.property⟩, ?_⟩
  intro check openGate
  simp only [runChecked, hu (fun n => check n (f.estimate xs x).depth) openGate]
  rfl

theorem Responsive.funded (h : f.Responsive) (xs : Vector Word k) (x : A) (s : Nat) :
    ∃ r, ∀ check : Nat → Nat → Except String Unit,
      (∀ n, n ≤ r.val.need → check n (f.estimate xs x).depth = .ok ()) →
      f.runChecked xs x s check = .ok r := by
  exact (Ready.ofResponsive h).funded xs x s (by simp)

theorem PortableAt.estimate {r : Form k} (h : PortableAt f g r) (xs : Vector Word k) (x : A) :
    f.estimate xs x = g.estimate xs x := by simp only [Code.estimate, h.same]

theorem Portable.estimate (h : Portable f g) (xs : Vector Word k) (x : A) :
    f.estimate xs x = g.estimate xs x := h.atZero.estimate xs x

/-- Admission for either implementation using just the first one's
    specialized grant and depth. The two receipts can differ throughout. -/
theorem Ready.substitute {r t : Form k} (left : f.Ready r) (right : g.Ready t)
    (same : f.flow = g.flow) (xs : Vector Word k) (x : A) (s : Nat)
    (room : max (r.eval (cells x - 1) xs) (t.eval (cells x - 1) xs) ≤ s)
    (check : Nat → Nat → Except String Unit)
    (openGate : ∀ n, n ≤ (f.estimate xs x).grant.eval (cells x - 1) xs →
      check n (f.estimate xs x).depth = .ok ()) :
    ∃ u v, f.runChecked xs x s check = .ok u ∧ g.runChecked xs x s check = .ok v ∧
      f.flow.Covers xs v.val ∧ (f.estimate xs x).Covers xs v.val := by
  obtain ⟨u, hu⟩ := left.funded xs x s (Nat.max_le.mp room).1
  obtain ⟨v, hv⟩ := right.funded xs x s (Nat.max_le.mp room).2
  have eq : f.estimate xs x = g.estimate xs x := by simp only [Code.estimate, same]
  have also := openGate
  rw [eq] at also
  exact ⟨u, v, hu check fun n le => openGate n (Nat.le_trans le u.property.2.1),
    hv check fun n le => also n (Nat.le_trans le v.property.2.1),
    same.symm ▸ v.property.1, eq.symm ▸ v.property.2⟩

/-- One allowance, grant and frame check admit both clients. The
    replacement receipt satisfies the original client's bounds. -/
theorem PortableAt.funded {r : Form k} (h : PortableAt f g r) (xs : Vector Word k) (x : A) (s : Nat)
    (room : r.eval (cells x - 1) xs ≤ s) (check : Nat → Nat → Except String Unit)
    (openGate : ∀ n, n ≤ (f.estimate xs x).grant.eval (cells x - 1) xs →
      check n (f.estimate xs x).depth = .ok ()) :
    ∃ u v, f.runChecked xs x s check = .ok u ∧ g.runChecked xs x s check = .ok v ∧
      f.flow.Covers xs v.val ∧ (f.estimate xs x).Covers xs v.val :=
  h.left.substitute h.right h.same xs x s (Nat.max_le.mpr ⟨room, room⟩) check openGate

theorem Portable.funded (h : Portable f g) (xs : Vector Word k) (x : A) (s : Nat)
    (check : Nat → Nat → Except String Unit)
    (openGate : ∀ n, n ≤ (f.estimate xs x).grant.eval (cells x - 1) xs →
      check n (f.estimate xs x).depth = .ok ()) :
    ∃ u v, f.runChecked xs x s check = .ok u ∧ g.runChecked xs x s check = .ok v ∧
      f.flow.Covers xs v.val ∧ (f.estimate xs x).Covers xs v.val := by
  exact h.atZero.funded xs x s (by simp) check openGate

/-- Reuse a checked client clause verbatim after substitution. The
    advertised grant can replace the inferred grant. Depth still uses
    the same input-specialized frame reservation as the pool. -/
theorem PortableAt.certified {r : Form k} (h : PortableAt f g r) (cert : Certificate f.flow)
    (xs : Vector Word k) (x : A) (s : Nat)
    (room : r.eval (cells x - 1) xs ≤ s) (active : cert.guard.active xs)
    {grant : Time k} (published : grant ∈ cert.grant)
    (check : Nat → Nat → Except String Unit)
    (openGate : ∀ n, n ≤ grant.eval (cells x - 1) xs →
      check n (f.estimate xs x).depth = .ok ()) :
    ∃ v, g.runChecked xs x s check = .ok v ∧ cert.toCaps.Holds xs v.val := by
  obtain ⟨v, hv⟩ := h.right.funded xs x s room
  have covered : f.flow.Covers xs v.val := h.same.symm ▸ v.property.1
  have bounds := cert.sound covered active
  rw [h.estimate xs x] at openGate
  exact ⟨v, hv check fun n le => openGate n (Nat.le_trans le (bounds.grant grant published)), bounds⟩

theorem Portable.certified (h : Portable f g) (cert : Certificate f.flow)
    (xs : Vector Word k) (x : A) (s : Nat) (active : cert.guard.active xs)
    {grant : Time k} (published : grant ∈ cert.grant)
    (check : Nat → Nat → Except String Unit)
    (openGate : ∀ n, n ≤ grant.eval (cells x - 1) xs →
      check n (f.estimate xs x).depth = .ok ()) :
    ∃ v, g.runChecked xs x s check = .ok v ∧ cert.toCaps.Holds xs v.val := by
  exact h.atZero.certified cert xs x s (by simp) active published check openGate

end V.Linear.Code

namespace V.Linear.Function

/-- The compiled body includes its own progress evidence. Dispatch
    adds one charge and one frame, just as in bindOwner. -/
theorem dispatch_responsive (f : Function) (ok : f.mayRequireSpace = false) :
    (f.body.charge 1).Responsive :=
  (f.responsive ok).charge 1

/-- Free cells are sufficient for all mandatory saves. Fallible
    allocations may still return a charged refusal. -/
theorem fundedWithSpace (f : Function)
    (xs : Vector Word f.decl.params.length) (x : f.input.El) (space : Nat)
    (enough : f.requiredSpace.eval (Owned.cells x - 1) xs ≤ space)
    (check : Nat → Nat → Except String Unit)
    (openGate : ∀ n, n ≤ ((f.body.charge 1).estimate xs x).grant.eval (Owned.cells x - 1) xs →
      check n ((f.body.charge 1).estimate xs x).depth = .ok ()) :
    ∃ r, (f.body.charge 1).runChecked xs x space check = .ok r := by
  obtain ⟨r, run⟩ := (f.ready.charge 1).funded xs x space enough
  exact ⟨r, run check fun n le => openGate n (Nat.le_trans le r.property.2.1)⟩

/-- Admission of a compiled owning function at its inferred price. This
    quantifies over all free-space allowances, including zero. -/
theorem funded (f : Function) (ok : f.mayRequireSpace = false)
    (xs : Vector Word f.decl.params.length) (x : f.input.El) (space : Nat)
    (check : Nat → Nat → Except String Unit)
    (openGate : ∀ n, n ≤ ((f.body.charge 1).estimate xs x).grant.eval (Owned.cells x - 1) xs →
      check n ((f.body.charge 1).estimate xs x).depth = .ok ()) :
    ∃ r, (f.body.charge 1).runChecked xs x space check = .ok r := by
  apply f.fundedWithSpace xs x space _ check openGate
  have zero : f.requiredSpace.dominated (.const 0) = true := by simpa [mayRequireSpace] using ok
  exact Nat.le_trans (Form.eval_le_of_dominated zero _ _) (by simp)

end V.Linear.Function
