import V2.Post.Path

/-!
# Preservation of procedure postconditions

Match both the public name and its resolved position. A stronger literal
bound suffices. A symbolic promise retains the same input observation.
The order of clauses is irrelevant.
-/
namespace V2.Fact

private def subject (c : Clause) : String :=
  (c.text.splitOn " >= ").headD c.text

/-- A provider can require less room for the same exit, or guarantee
that exit unconditionally. Keep both the public label and its meaning. -/
def Guard.covers : Option Guard → Option Guard → Bool
  | none, _ => true
  | some _, none => false
  | some a, some b =>
    decide (a.label = b.label ∧ a.path = b.path ∧ a.minimum ≤ b.minimum)

theorem Guard.covers_refl (g : Option Guard) : Guard.covers g g = true := by
  cases g <;> simp [covers]

theorem Guard.covers_sound {a b : Option Guard} {x : Tree}
    (ok : Guard.covers a b = true) (h : Met b x) : Met a x := by
  cases a with
  | none => trivial
  | some a =>
    cases b with
    | none => contradiction
    | some b =>
      simp only [covers, decide_eq_true_eq] at ok
      simp only [Met, ok.2.1]
      exact Nat.le_trans ok.2.2 h

def Clause.covers (actual required : Clause) : Bool :=
  Guard.covers actual.guard required.guard && decide (actual.path = required.path) &&
    match actual.bound, required.bound with
    | none, none => decide (actual.text = required.text)
    | some (.lit a), some (.lit b) => decide (subject actual = subject required ∧ b ≤ a)
    | some (.ref p), some (.ref q) => decide (actual.text = required.text ∧ p = q)
    | _, _ => false

theorem Clause.covers_refl (c : Clause) : c.covers c = true := by
  unfold covers
  rw [Guard.covers_refl]
  cases c.bound with
  | none => simp
  | some t => cases t <;> simp

theorem Clause.covers_sound {a b : Clause} {x y : Tree}
    (ok : a.covers b = true) (h : a.Holds x y) : b.Holds x y := by
  obtain ⟨p, aa, ta, ga⟩ := a
  obtain ⟨q, bb, tb, gb⟩ := b
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨guardOk, rfl⟩, valid⟩ := ok
  intro met
  specialize h (Guard.covers_sound guardOk met)
  cases aa with
  | none => cases bb <;> simp_all [Guarantee]
  | some av =>
    cases bb with
    | none => cases av <;> simp_all
    | some bv =>
      cases av <;> cases bv <;> simp_all [Guarantee, Term.eval]
      exact fun present => Nat.le_trans valid.2 (h present)

def covers (actual required : List Clause) : Bool :=
  required.all fun b => actual.any fun a => a.covers b

theorem covers_refl (cs : List Clause) : covers cs cs = true :=
  List.all_eq_true.mpr fun c hc => List.any_eq_true.mpr ⟨c, hc, c.covers_refl⟩

theorem covers_sound {actual required : List Clause} {x y : Tree}
    (ok : covers actual required = true) (h : Satisfies actual x y) : Satisfies required x y := by
  intro b hb
  obtain ⟨a,ha,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok b hb)
  exact Clause.covers_sound yes (h a ha)

end V2.Fact
