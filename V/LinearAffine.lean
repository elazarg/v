import V.Linear

namespace V.Linear
open Owned

/- A local word can be bounded by a natural expression that exceeds
   the word range. Substitute it into prices, never into path facts. -/
variable {j k : Nat} {xs : Vector Word k} {ys : Vector Word j}

abbrev Rates (j k : Nat) := Fin j → Form k

def Rates.Covers (r : Rates j k) (xs : Vector Word k) (ys : Vector Word j) : Prop :=
  ∀ i : Fin j, ys[i.val].val ≤ (r i).eval 0 xs

def Form.price (a : Form j) (r : Rates j k) : Form k :=
  (List.finRange j).foldr (fun i acc =>
    if a.weights[i.val] = 0 then acc else
      ((r i).scale a.weights[i.val]).add acc)
    ⟨a.base, a.cap, Vector.replicate k 0⟩

theorem Form.le_price (a : Form j) {r : Rates j k} (h : r.Covers xs ys) (c : Nat) :
    a.eval c ys ≤ (a.price r).eval c xs := by
  unfold price
  conv => lhs; unfold eval
  generalize List.finRange j = is
  induction is with
  | nil =>
    simp [eval, dot]
  | cons i is ih =>
    have hi := Nat.mul_le_mul_left a.weights[i.val]
      (Nat.le_trans (h i) ((r i).mono xs (Nat.zero_le c)))
    simp only [List.foldr_cons, dot] at *
    split
    · rename_i eq; simpa [eq] using ih
    rw [eval_add, eval_scale]
    omega

def Atom.price (r : Rates j k) : Atom j → Form k
  | .param i => r i
  | .capacity => .capacity

theorem Atom.le_price (a : Atom j) {r : Rates j k} (h : r.Covers xs ys) (c : Nat) :
    a.eval c ys ≤ (a.price r).eval c xs := by
  cases a with
  | capacity => simp [price, eval]
  | param i => exact Nat.le_trans (h i) ((r i).mono xs (Nat.zero_le c))

def Time.price (a : Time j) (r : Rates j k) : Time k :=
  a.terms.foldr (fun t acc =>
    ((product (t.1.1.price r) (t.1.2.price r)).scale t.2).add acc) (ofForm (a.linear.price r))

theorem Time.le_price (a : Time j) {r : Rates j k} (h : r.Covers xs ys) (c : Nat) :
    a.eval c ys ≤ (a.price r).eval c xs := by
  have base := a.linear.le_price h c
  unfold price
  conv => lhs; unfold eval
  generalize a.terms = ts
  induction ts with
  | nil => exact base
  | cons t ts ih =>
    have hi := Nat.mul_le_mul_left t.2 (Nat.mul_le_mul (t.1.1.le_price h c) (t.1.2.le_price h c))
    simp only [List.foldr_cons, Terms.eval, Nat.mul_assoc, eval_add, eval_scale, eval_product] at *
    omega

def Upper.price (a : Upper j) (r : Rates j k) : Upper k :=
  ⟨a.head.price r, a.tail.map (·.price r)⟩

theorem Upper.le_price (a : Upper j) {r : Rates j k} (h : r.Covers xs ys) (c : Nat) :
    a.eval c ys ≤ (a.price r).eval c xs := by
  let total {l : Nat} (v : Vector Word l) (ts : List (Time l)) :=
    ts.foldr (fun f acc => max (f.eval c v) acc) 0
  change total ys (a.head :: a.tail) ≤ total xs ((a.head :: a.tail).map (·.price r))
  induction (a.head :: a.tail) with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have := t.le_price h c
    simp only [total, List.foldr_cons, List.map_cons] at *
    omega

def Effect.price (e : Effect j) (r : Rates j k) (facts : Facts k) : Effect k where
  grant := e.grant.price r
  debit := e.debit.price r
  peak := e.peak.price r
  growth := e.growth.price r
  depth := e.depth
  facts := facts

theorem Effect.Covers.price {A B : Type} [Footprint A] [Footprint B] {x : A}
    {s : Nat} {receipt : Receipt x B s} {e : Effect j} (ok : e.Covers ys receipt)
    {r : Rates j k} (h : r.Covers xs ys) (facts : Facts k) : (e.price r facts).Covers xs receipt :=
  ⟨Nat.le_trans ok.1 (e.grant.le_price h _),
    Nat.le_trans ok.2.1 (Nat.add_le_add_left (e.debit.le_price h _) _),
    Nat.le_trans ok.2.2.1 (e.peak.le_price h _),
    Nat.le_trans ok.2.2.2.1 (Nat.add_le_add_left (e.growth.le_price h _) _), ok.2.2.2.2⟩

end V.Linear
