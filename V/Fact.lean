import V.Amount
import V.Sort

/-!
# Observable amounts on linear owners

A concrete observation has the shape of the owner's products and sums.
Leaves carry an amount or a sequence of initialized words. A sequence
has a length and may retain its origin in the input. A mark describes
one possible shape using symbolic facts rooted in that input.
Unknown parts are always safe to forget. A list represents alternatives.
-/
namespace V.Fact

/-- The amount remaining after consuming up to `take` and returning `give`.
Keeping both tracks the floor at zero as well as the net change. -/
inductive Term where
  | lit (n : Nat)
  | ref (path : Path) (take : Nat := 0) (give : Nat := 0)
  deriving Repr, DecidableEq

inductive Direction where
  | lower
  | upper
  deriving Repr, DecidableEq

def Direction.op : Direction → String
  | .lower => ">="
  | .upper => "<="

def Direction.holds : Direction → Nat → Nat → Prop
  | .lower, t, n => t ≤ n
  | .upper, t, n => n ≤ t

structure Guard where
  path : Path
  threshold : Nat
  label : String
  direction : Direction
  deriving Repr, DecidableEq

inductive Bound where
  | tag
  | contents (source : Path)
  | lower (t : Term)
  | upper (t : Term)
  deriving Repr, DecidableEq

structure Clause where
  path : Path
  bound : Bound
  result : String
  input : String
  guard : Option Guard := none
  deriving Repr, DecidableEq

private def Term.text (input : String) : Term → String
  | .lit n => toString n
  | .ref _ take give =>
    let debit := if take == 0 then "" else s!" - {take}"
    let credit := if give == 0 then "" else s!" + {give}"
    s!"{input}{debit}{credit}"

/-- Paths determine the semantics. Result and input labels preserve the
published API independently of the formatting used in diagnostics. -/
def Clause.text (c : Clause) : String :=
  match c.bound with
  | .tag => c.result
  | .contents _ => s!"{c.result} == {c.input}"
  | .lower t => s!"{c.result} >= {t.text c.input}"
  | .upper t => s!"{c.result} <= {t.text c.input}"

def Clause.describe (c : Clause) : String :=
  match c.guard with
  | none => c.text
  | some g => s!"{c.text} when {g.label} {g.direction.op} {g.threshold}"

def Guard.Met (g : Option Guard) (x : Tree) : Prop :=
  match g with
  | none => True
  | some g => g.direction.holds g.threshold (x.get g.path)

def Term.eval (root : Tree) : Term → Nat
  | .lit n => n
  | .ref p take give => root.get p - take + give

def Term.amount : Term → Amount
  | .lit n => .lit n
  | .ref p take give => .ref p take give

@[simp] theorem Term.eval_amount (t : Term) (root : Tree) :
    t.amount.eval root = t.eval root := by
  cases t <;> simp [amount, eval]

def Term.le (a b : Term) : Bool := a.amount.le b.amount

@[simp] theorem Term.le_refl (a : Term) : a.le a = true := Amount.le_refl _

theorem Term.le_sound {a b : Term} (ok : a.le b = true) (root : Tree) :
    a.eval root ≤ b.eval root := by
  simpa only [eval_amount] using Amount.le_sound (x := a.amount) (y := b.amount) ok root

/-- A single upper bound remains a single term under substitution. -/
def Term.shift (t : Term) (take give : Nat) : Term :=
  match t with
  | .lit n => .lit (n - take + give)
  | .ref p a b =>
    let g := (Demand.ofGate a b).seq (.ofGate take give)
    .ref p g.peak (g.remaining g.peak)

@[simp] theorem Term.eval_shift (root : Tree) (t : Term) (take give : Nat) :
    (t.shift take give).eval root = t.eval root - take + give := by
  cases t with
  | lit => rfl
  | ref p a b =>
    rw [← eval_amount, shift, amount, ← Amount.shift_ref, Amount.eval_shift, Amount.eval_ref]
    rfl

namespace Upper

def limit : Nat := 128

/-- A strictly stronger term comes first. Break ties by input path to
make the retained facts independent of the order in the source. -/
private def before : Term → Term → Bool
  | .lit x, .lit y | .lit x, .ref _ _ y => decide (x ≤ y)
  | .ref _ _ x, .lit y => decide (x < y)
  | .ref p a x, .ref q b y =>
    if x != y then x < y else if a != b then b < a else (compare p q).isLE

/-- Each pass keeps one ceiling and removes every consequence of it.
Only independent bounds count against the limit. -/
private def select : Nat → List Term → List Term
  | 0, _ | _, [] => []
  | n+1, t :: ts => t :: select n (ts.filter fun u => !t.le u)

def cap (xs : List Term) : List Term :=
  select limit (stableSort xs before)

private theorem mem_select {n : Nat} {xs : List Term} {t : Term} (h : t ∈ select n xs) :
    t ∈ xs := by
  induction n generalizing xs with
  | zero => contradiction
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rcases List.mem_cons.mp h with rfl | rest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_filter.mp (ih rest)).1

theorem mem_cap {xs : List Term} {t : Term} (h : t ∈ cap xs) : t ∈ xs := by
  rw [cap, stableSort_eq] at h
  exact List.mem_mergeSort.mp (mem_select h)

private theorem length_select (n : Nat) (xs : List Term) : (select n xs).length ≤ n := by
  induction n generalizing xs with
  | zero => exact Nat.le_refl _
  | succ n ih => cases xs <;> simp [select, ih]

theorem length_cap (xs : List Term) : (cap xs).length ≤ limit := length_select _ _

private theorem covers_select {n : Nat} {xs : List Term} {t : Term}
    (room : (select n xs).length < n) (mem : t ∈ xs) :
    ∃ u ∈ select n xs, u.le t = true := by
  induction n generalizing xs with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      by_cases h : x.le t = true
      · exact ⟨x, List.mem_cons_self, h⟩
      have rest : t ∈ xs := (List.mem_cons.mp mem).resolve_left (fun eq => h (by simp [eq]))
      obtain ⟨u, hu, yes⟩ := ih (Nat.lt_of_succ_lt_succ room)
        (List.mem_filter.mpr ⟨rest, by simp [h]⟩)
      exact ⟨u, List.mem_cons_of_mem _ hu, yes⟩

/-- Outside the cutoff, every original bound follows from a retained one. -/
theorem covers_cap {xs : List Term} {t : Term}
    (room : (cap xs).length < limit) (mem : t ∈ xs) :
    ∃ u ∈ cap xs, u.le t = true := by
  rw [cap, stableSort_eq] at room ⊢
  exact covers_select room (List.mem_mergeSort.mpr mem)

end Upper

inductive Mark where
  | unknown
  | atom (t : Amount) (uppers : List Term)
  | words (size : Mark) (origin : Option Path)
  | pair (a b : Mark)
  | inl (x : Mark)
  | inr (x : Mark)
  deriving Repr, DecidableEq

def Mark.known (t : Term) : Mark := .atom t.amount [t]

/-- A known origin denotes the entire initialized sequence, including order.
There is no claim about allocation identity, capacity or uninitialized cells. -/
def Tracks (root : Tree) (origin : Option Path) (xs : List (BitVec 32)) : Prop :=
  ∀ p, origin = some p → locate root p = some (.words xs)

def Holds (root : Tree) : Mark → Tree → Prop
  | .unknown, _ => True
  | .atom t us, .atom n => t.eval root ≤ n ∧ (∀ u ∈ us, n ≤ u.eval root)
  | .words len src, .words xs => Holds root len (.atom xs.length) ∧ Tracks root src xs
  | .pair x y, .pair a b => Holds root x a ∧ Holds root y b
  | .inl x, .inl a | .inr x, .inr a => Holds root x a
  | _, _ => False

theorem known_ok {root : Tree} {n : Nat} {t : Term} (h : t.eval root = n) :
    Holds root (Mark.known t) (.atom n) := by
  simp [Mark.known, Holds, h]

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

def Mark.size : Mark → Mark
  | .words len _ => len
  | _ => .unknown

def Mark.origin : Mark → Option Path
  | .words _ src => src
  | _ => none

theorem Holds.size {xs} (h : Holds root m (.words xs)) :
    Holds root m.size (.atom xs.length) := by
  cases m <;> simp [Holds, Mark.size] at *; exact h.1

theorem Holds.origin {xs} (h : Holds root m (.words xs)) :
    Tracks root m.origin xs := by
  cases m <;> simp [Holds, Mark.origin, Tracks] at *; exact h.2

theorem untracked (root : Tree) (xs : List (BitVec 32)) : Tracks root none xs :=
  fun _ h => by contradiction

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

end V.Fact
