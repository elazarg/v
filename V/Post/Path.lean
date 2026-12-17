import V.Fact

/-!
# Reading observations through an exit

Missing and unknown paths have different meanings. Only a definitely missing
alternative discharges a conditional bound without checking its amount.
-/
namespace V.Fact

theorem locate_append (v : Tree) (p q : Path) :
    locate v (p ++ q) = (locate v p).bind (fun w => locate w q) := by
  induction p generalizing v with
  | nil => simp [locate]
  | cons d p ih => cases v <;> cases d <;> simp [locate, ih]

theorem locate_get {v w : Tree} {p : Path} (ok : locate v p = some w) :
    v.get p = w.get [] := by
  induction p generalizing v with
  | nil => simp [locate] at ok; rw [ok]
  | cons d p ih =>
    cases v <;> cases d <;> simp [locate, Tree.get] at * <;> exact ih ok

/-- A tag assertion requires the selected path to exist. Amount and sequence
assertions are conditional on their exit being present. -/
def Clause.Guarantee (c : Clause) (input output : Tree) : Prop :=
  match c.bound with
  | .tag => (locate output c.path).isSome = true
  | .contents p => ∀ v, locate output c.path = some v → locate input p = some v
  | .lower t => (locate output c.path).isSome = true → t.eval input ≤ output.get c.path
  | .upper t => (locate output c.path).isSome = true → output.get c.path ≤ t.eval input

/-- Guarded progress is owed whenever the entry owner has enough room. -/
def Clause.Holds (c : Clause) (input output : Tree) : Prop :=
  Guard.Met c.guard input → c.Guarantee input output

def Satisfies (cs : List Clause) (input output : Tree) : Prop :=
  ∀ c ∈ cs, c.Holds input output

/-- Eliminate a public sequence clause on a reached result path. The
conclusion is equality of lists, independent of the two capacities. -/
theorem Satisfies.contents_eq {cs : List Clause} {input output : Tree}
    {p q : Path} {result arg : String} {xs ys : List (BitVec 32)}
    (sat : Satisfies cs input output)
    (declared : ⟨p, .contents q, result, arg, none⟩ ∈ cs)
    (before : locate input q = some (.words xs))
    (after : locate output p = some (.words ys)) : ys = xs := by
  have same := sat _ declared (by trivial) _ after
  exact Tree.words.inj (Option.some.inj (same.symm.trans before))

namespace Post

inductive Selection where
  | missing
  | opaquePath
  | here (m : Mark)

def inspect : Mark → Path → Selection
  | m, [] => .here m
  | .unknown, _ :: _ => .opaquePath
  | .pair a _, .fst :: p => inspect a p
  | .pair _ b, .snd :: p => inspect b p
  | .inl a, .inl :: p | .inr a, .inr :: p => inspect a p
  | _, _ => .missing

def Valid (root : Tree) (dest : Option Tree) : Selection → Prop
  | .missing => dest = none
  | .opaquePath => True
  | .here m => ∃ v, dest = some v ∧ Holds root m v

variable {root x : Tree} {m : Mark}

theorem inspect_sound (ok : Holds root m x) (p : Path) :
    Valid root (locate x p) (inspect m p) := by
  induction p generalizing m x with
  | nil => simp [inspect, locate, Valid, ok]
  | cons d p ih =>
    cases m with
    | unknown => trivial
    | atom | words =>
      cases x <;> simp only [Holds] at ok <;> try contradiction
      cases d <;> rfl
    | pair =>
      cases x <;> simp only [Holds] at ok <;> try contradiction
      cases d with
      | fst => exact ih ok.1
      | snd => exact ih ok.2
      | _ => rfl
    | inl =>
      cases x <;> simp only [Holds] at ok <;> try contradiction
      cases d with
      | inl => exact ih ok
      | _ => rfl
    | inr =>
      cases x <;> simp only [Holds] at ok <;> try contradiction
      cases d with
      | inr => exact ih ok
      | _ => rfl

/-- An array length and its sequence share the same address. Only the
numeric projection participates in arithmetic. -/
def numeric : Selection → Selection
  | .here (.words len _) => .here len
  | r => r

def origin : Selection → Option Path
  | .here m => m.origin
  | _ => none

theorem origin_sound (ok : Holds root m x) {p q : Path}
    (yes : origin (inspect m p) = some q) :
    ∃ xs, locate x p = some (.words xs) ∧ locate root q = some (.words xs) := by
  have valid := inspect_sound ok p
  cases h : inspect m p <;> rw [h] at yes valid <;> try contradiction
  obtain ⟨v,hv,good⟩ := valid
  rename_i a
  change a.origin = some q at yes
  cases a <;> try contradiction
  cases v <;> try contradiction
  exact ⟨_, hv, good.origin q yes⟩

private def floorOf : Selection → Amount
  | .here (.atom t _) => t
  | _ => .lit 0

private def ceilingsOf : Selection → List Term
  | .here (.atom _ ts) => ts
  | _ => []

def lower (s : Selection) := floorOf (numeric s)
def uppers (s : Selection) := ceilingsOf (numeric s)

private theorem atom_bounds {n} (ok : Holds root m (.atom n)) :
    (floorOf (.here m)).eval root ≤ n ∧ ∀ t ∈ ceilingsOf (.here m), n ≤ t.eval root := by
  cases m with
  | atom => exact ok
  | _ => exact ⟨Nat.zero_le _, by simp [ceilingsOf]⟩

theorem bounds_sound (ok : Holds root m x) (p : Path) :
    (lower (inspect m p)).eval root ≤ x.get p ∧
      ∀ t ∈ uppers (inspect m p), x.get p ≤ t.eval root := by
  have valid := inspect_sound ok p
  cases h : inspect m p with
  | missing | opaquePath => exact ⟨Nat.zero_le _, by simp [uppers,numeric,ceilingsOf]⟩
  | here y =>
    rw [h, Valid] at valid
    obtain ⟨w,hw,good⟩ := valid
    rw [locate_get hw]
    cases y with
    | atom =>
      cases w <;> simp only [Holds] at good <;> try contradiction
      exact good
    | words =>
      cases w <;> simp only [Holds] at good <;> try contradiction
      exact atom_bounds good.1
    | _ => exact ⟨Nat.zero_le _, by simp [uppers,numeric,ceilingsOf]⟩

theorem lower_sound (ok : Holds root m x) (p : Path) :
    (lower (inspect m p)).eval root ≤ x.get p :=
  (bounds_sound ok p).1

theorem upper_sound (ok : Holds root m x) (p : Path) {t : Term}
    (mem : t ∈ uppers (inspect m p)) : x.get p ≤ t.eval root :=
  (bounds_sound ok p).2 t mem

def absent : Selection → Bool
  | .missing => true
  | _ => false

def present : Selection → Bool
  | .here _ => true
  | _ => false

theorem not_absent (ok : Holds root m x) {p : Path} (has : (locate x p).isSome = true) :
    absent (inspect m p) = false := by
  have valid := inspect_sound ok p
  cases h : inspect m p with
  | missing => rw [h, Valid] at valid; simp [valid] at has
  | _ => rfl

def proves (m : Mark) (c : Clause) : Bool :=
  let r := inspect m c.path
  match c.bound with
  | .tag => present r
  | .contents p => absent r || decide (origin r = some p)
  | .lower t => absent r || t.amount.le (lower r)
  | .upper t => absent r || (uppers r).any (·.le t)

theorem proves_sound {c : Clause} (ok : Holds root m x) (yes : proves m c = true) :
    c.Guarantee root x := by
  simp only [proves, Clause.Guarantee] at *
  cases h : c.bound with
  | tag =>
    have valid := inspect_sound ok c.path
    rw [h] at yes
    cases lookup : inspect m c.path <;> simp [lookup, present] at yes
    rw [lookup, Valid] at valid
    obtain ⟨_, hw, _⟩ := valid
    simp [hw]
  | contents p =>
    intro v here
    have has : (locate x c.path).isSome = true := by simp [here]
    simp only [h, not_absent ok has, Bool.false_or, decide_eq_true_eq] at yes
    obtain ⟨xs, out, orig⟩ := origin_sound ok yes
    exact orig.trans (out.symm.trans here)
  | lower t =>
    intro has
    simp only [h, not_absent ok has, Bool.false_or] at yes
    rw [← Term.eval_amount]
    exact Nat.le_trans (Amount.le_sound yes root) (lower_sound ok _)
  | upper t =>
    intro has
    simp only [h, not_absent ok has, Bool.false_or] at yes
    obtain ⟨s, mem, le⟩ := List.any_eq_true.mp yes
    exact Nat.le_trans (upper_sound ok _ mem) (Term.le_sound le root)

end Post
end V.Fact
