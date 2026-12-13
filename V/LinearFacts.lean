import V.LinearBound

namespace V.Linear

def Operand.pass (args : Vector (Operand k) j) : Operand j → Operand k
  | .lit x => .lit x
  | .param i => args[i.val]

@[simp] theorem Operand.read_pass (args : Vector (Operand k) j) (xs : Vector Word k)
    (a : Operand j) :
    (a.pass args).read xs = a.read (args.map (Operand.read xs)) := by
  cases a <;> simp [pass, read]

/-- A small set of necessary conditions for following an edge. The first
    two lists describe words. The other two compare requests to the number
    of words the incoming owner can accommodate. -/
structure Facts (k : Nat) where
  zero : List (Operand k) := []
  positive : List (Operand k) := []
  fits : List (Operand k) := []
  refused : List (Operand k) := []
  stable : Bool := false

namespace Facts

def Holds (f : Facts k) (xs : Vector Word k) (before after : Nat) : Prop :=
  (∀ a ∈ f.zero, (a.read xs).val = 0) ∧
  (∀ a ∈ f.positive, 0 < (a.read xs).val) ∧
  (∀ a ∈ f.fits, (a.read xs).val ≤ before) ∧
  (∀ a ∈ f.refused, before < (a.read xs).val) ∧
  (f.stable = true → before = after)

def pass (f : Facts j) (args : Vector (Operand k) j) : Facts k :=
  ⟨f.zero.map (Operand.pass args), f.positive.map (Operand.pass args),
   f.fits.map (Operand.pass args), f.refused.map (Operand.pass args), f.stable⟩

theorem Holds.pass {f : Facts j} {args : Vector (Operand k) j} {xs : Vector Word k}
    (h : f.Holds (args.map (Operand.read xs)) a b) : (f.pass args).Holds xs a b := by
  simpa [Facts.pass, Holds] using h

/-- Dropping a test loses precision only. Limit the number retained when
    a helper is repeatedly composed with itself. -/
private def combine (l r : List (Operand k)) := (l ++ r).take 16

private theorem combine_forall {l r : List (Operand k)} {P : Operand k → Prop}
    (h : ∀ x ∈ l, P x) (j : ∀ x ∈ r, P x) : ∀ x ∈ combine l r, P x := by
  intro x hx
  exact (List.mem_append.mp (List.mem_of_mem_take hx)).elim (h x) (j x)

def seq (f g : Facts k) : Facts k where
  zero := combine f.zero g.zero
  positive := combine f.positive g.positive
  fits := if f.stable then combine f.fits g.fits else f.fits
  refused := if f.stable then combine f.refused g.refused else f.refused
  stable := f.stable && g.stable

theorem Holds.seq {f g : Facts k} {xs : Vector Word k}
    (h : f.Holds xs a b) (j : g.Holds xs b c) : (f.seq g).Holds xs a c := by
  obtain ⟨hz, hp, hf, hr, hs⟩ := h
  obtain ⟨jz, jp, jf, jr, js⟩ := j
  refine ⟨combine_forall hz jz, combine_forall hp jp, ?_⟩
  by_cases eq : f.stable = true
  · have same := hs eq
    subst b
    simp only [Facts.seq, eq, ite_true, Bool.true_and]
    exact ⟨combine_forall hf jf, combine_forall hr jr, js⟩
  · simp [Facts.seq, eq]; exact ⟨hf, hr⟩

/-- Only compare terms when their order is established independently of
    the remaining parameters. Substitution can expose new comparisons. -/
private def le : Operand k → Operand k → Bool
  | .lit a, .lit b => decide (a.val ≤ b.val)
  | .param i, .param j => decide (i = j)
  | .lit a, .param _ => decide (a.val = 0)
  | _, _ => false

private theorem le_sound {a b : Operand k} (h : le a b = true) (xs : Vector Word k) :
    (a.read xs).val ≤ (b.read xs).val := by
  cases a <;> cases b <;> simp_all [le, Operand.read]

private def separated (hi lo : List (Operand k)) : Bool :=
  hi.all fun x => lo.all fun y => !le x y

private theorem separated_of {hi lo : List (Operand k)} {xs : Vector Word k} {bound : Nat}
    (h : ∀ x ∈ hi, bound < (x.read xs).val) (l : ∀ y ∈ lo, (y.read xs).val ≤ bound) :
    separated hi lo = true := by
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  cases eq : le x y with
  | false => rfl
  | true =>
    have := le_sound eq xs
    have := h x hx
    have := l y hy
    omega

private def zeroWord : Operand k := .lit ⟨0, by decide⟩

def possible (f : Facts k) : Bool :=
  separated f.positive (zeroWord :: f.zero) &&
  separated f.refused f.fits &&
  f.zero.all (fun x => match x with | .lit v => v.val == 0 | .param _ => true)

theorem Holds.possible {f : Facts k} {xs : Vector Word k} (h : f.Holds xs a b) :
    f.possible = true := by
  obtain ⟨hz, hp, hf, hr, _⟩ := h
  simp only [Facts.possible, Bool.and_eq_true]
  refine ⟨⟨?_, separated_of hr hf⟩, ?_⟩
  · apply separated_of (xs := xs) (bound := 0)
    · exact hp
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact Nat.le_refl _
      · exact Nat.le_of_eq (hz x h)
  · apply List.all_eq_true.mpr
    intro x hx
    cases x with
    | param => rfl
    | lit => exact beq_iff_eq.mpr (hz _ hx)

end Facts
end V.Linear
