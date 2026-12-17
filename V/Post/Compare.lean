import V.Post.Path

/-!
# Preservation of procedure postconditions

Match both the public name and its resolved position. A stronger bound
suffices. A symbolic promise retains the same input observation. The
order of clauses is irrelevant.
-/
namespace V.Fact

/-- A provider can require less room for the same exit, or guarantee
that exit unconditionally. Keep both the public label and its meaning. -/
def Guard.covers : Option Guard → Option Guard → Bool
  | none, _ => true
  | some _, none => false
  | some a, some b =>
    decide (a.label = b.label ∧ a.path = b.path ∧ a.direction = b.direction) &&
      (match a.direction with
        | .lower => decide (a.threshold ≤ b.threshold)
        | .upper => decide (b.threshold ≤ a.threshold))

theorem Guard.covers_refl (g : Option Guard) : Guard.covers g g = true := by
  cases g with
  | none => rfl
  | some g => cases e : g.direction <;> simp [covers, e]

theorem Guard.covers_sound {a b : Option Guard} {x : Tree}
    (ok : Guard.covers a b = true) (h : Met b x) : Met a x := by
  cases a with
  | none => trivial
  | some a =>
    cases b with
    | none => contradiction
    | some b =>
      simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨_, path, dir⟩, le⟩ := ok
      cases e : a.direction <;>
        simp [Met, path, ← dir, e, Direction.holds] at le h ⊢ <;> omega

/-- Order terms by their values. When both refer to an input, its
public name must agree as well as its resolved position. -/
private def namedLe (a b : Term) (ia ib : String) : Bool :=
  a.le b && match a, b with
    | .ref .., .ref .. => decide (ia = ib)
    | _, _ => true

def Clause.covers (actual required : Clause) : Bool :=
  Guard.covers actual.guard required.guard &&
    decide (actual.path = required.path ∧ actual.result = required.result) &&
    match actual.bound, required.bound with
    | .tag, .tag => true
    | .contents a, .contents b => decide (a = b ∧ actual.input = required.input)
    | .lower a, .lower b => namedLe b a required.input actual.input
    | .upper a, .upper b => namedLe a b actual.input required.input
    | _, _ => false

theorem Clause.covers_refl (c : Clause) : c.covers c = true := by
  unfold covers
  rw [Guard.covers_refl]
  cases c.bound with
  | tag | contents => simp
  | lower t | upper t => cases t <;> simp [namedLe]

theorem Clause.covers_sound {a b : Clause} {x y : Tree}
    (ok : a.covers b = true) (h : a.Holds x y) : b.Holds x y := by
  obtain ⟨p, aa, ta, ia, ga⟩ := a
  obtain ⟨q, bb, tb, ib, gb⟩ := b
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨guardOk, rfl, _⟩, valid⟩ := ok
  intro met
  specialize h (Guard.covers_sound guardOk met)
  cases aa <;> cases bb <;> simp only [namedLe, Bool.and_eq_true] at valid <;> try contradiction
  · exact h
  · simp only [decide_eq_true_eq] at valid
    rw [← valid.1]
    exact h
  · exact fun present => Nat.le_trans (Term.le_sound valid.1 x) (h present)
  · exact fun present => Nat.le_trans (h present) (Term.le_sound valid.1 x)

def covers (actual required : List Clause) : Bool :=
  required.all fun b => actual.any fun a => a.covers b

theorem covers_refl (cs : List Clause) : covers cs cs = true :=
  List.all_eq_true.mpr fun c hc => List.any_eq_true.mpr ⟨c, hc, c.covers_refl⟩

theorem covers_sound {actual required : List Clause} {x y : Tree}
    (ok : covers actual required = true) (h : Satisfies actual x y) : Satisfies required x y := by
  intro b hb
  obtain ⟨a,ha,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok b hb)
  exact Clause.covers_sound yes (h a ha)

end V.Fact
