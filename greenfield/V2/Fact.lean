import Std

/-!
# Observable amounts on linear owners

A concrete observation has the shape of the owner's products and sums.
Leaves carry one amount, such as the width of a pending write. A mark
describes one possible shape with symbolic amounts rooted in the input.
Unknown parts are always safe to forget. A list represents alternatives.
-/
namespace V2.Fact

inductive Dir where
  | fst | snd | inl | inr
  deriving Repr, DecidableEq

abbrev Path := List Dir

inductive Term where
  | lit (n : Nat)
  | ref (path : Path)
  deriving Repr, DecidableEq

structure Guard where
  path : Path
  minimum : Nat
  label : String
  deriving Repr, DecidableEq

structure Clause where
  path : Path
  bound : Option Term
  text : String
  guard : Option Guard := none
  deriving Repr, DecidableEq

def Clause.describe (c : Clause) : String :=
  match c.guard with
  | none => c.text
  | some g => s!"{c.text} when {g.label} >= {g.minimum}"

inductive Tree where
  | atom (n : Nat)
  | pair (a b : Tree)
  | inl (x : Tree)
  | inr (x : Tree)
  deriving Repr, DecidableEq

def Tree.get : Tree → Path → Nat
  | .atom n, [] => n
  | .pair a _, .fst :: p => a.get p
  | .pair _ b, .snd :: p => b.get p
  | .inl x, .inl :: p | .inr x, .inr :: p => x.get p
  | _, _ => 0

def Guard.Met (g : Option Guard) (x : Tree) : Prop :=
  match g with
  | none => True
  | some g => g.minimum ≤ x.get g.path

def Term.eval (root : Tree) : Term → Nat
  | .lit n => n
  | .ref p => root.get p

def Term.le : Term → Term → Bool
  | .lit a, .lit b => decide (a ≤ b)
  | .ref p, .ref q => decide (p = q)
  | .lit a, .ref _ => decide (a = 0)
  | .ref _, .lit _ => false

theorem Term.le_sound {a b : Term} (ok : a.le b = true) (root : Tree) :
    a.eval root ≤ b.eval root := by
  cases a <;> cases b <;> simp [le,eval] at *
  all_goals simp_all

inductive Mark where
  | unknown
  | atom (t : Term) (exact : Bool)
  | pair (a b : Mark)
  | inl (x : Mark)
  | inr (x : Mark)
  deriving Repr, DecidableEq

def Holds (root : Tree) : Mark → Tree → Prop
  | .unknown, _ => True
  | .atom t exact, .atom n => t.eval root ≤ n ∧ (exact = true → n = t.eval root)
  | .pair x y, .pair a b => Holds root x a ∧ Holds root y b
  | .inl x, .inl a | .inr x, .inr a => Holds root x a
  | _, _ => False

def Mark.fst : Mark → Mark
  | .pair a _ => a
  | _ => .unknown

def Mark.snd : Mark → Mark
  | .pair _ b => b
  | _ => .unknown

variable {root x a b : Tree} {m : Mark}

theorem Holds.fst (h : Holds root m (.pair a b)) : Holds root m.fst a := by
  cases m <;> simp [Holds,Mark.fst] at *; exact h.1

theorem Holds.snd (h : Holds root m (.pair a b)) : Holds root m.snd b := by
  cases m <;> simp [Holds,Mark.snd] at *; exact h.2

abbrev Flow := Mark → List Mark

def Describes (f : Flow) (x y : Tree) : Prop :=
  ∀ root m, Holds root m x → ∃ out ∈ f m, Holds root out y

def forget : Flow := fun _ => [.unknown]

theorem forget_sound (x y : Tree) : Describes forget x y :=
  fun _ _ _ => ⟨.unknown,by simp [forget],by simp [Holds]⟩

/-- Exceeding the alternative limit discards precision, never a possible exit. -/
def cap (ms : List Mark) : List Mark :=
  if ms.length ≤ 128 then ms else [.unknown]

theorem mem_cap {ms : List Mark} (mem : m ∈ ms) (ok : Holds root m x) :
    ∃ o ∈ cap ms, Holds root o x := by
  unfold cap
  split
  · exact ⟨m,mem,ok⟩
  · exact ⟨.unknown,by simp,by simp [Holds]⟩

end V2.Fact
