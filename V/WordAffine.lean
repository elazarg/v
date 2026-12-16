import V.WordNormalize

namespace V.WordTerm

local instance : NeZero radix := ⟨by decide⟩
variable {k : Nat}

/-- A sparse polynomial over the word ring. Each monomial records its
    factors with multiplicity. Division, minima, comparisons and selections
    can be opaque factors, so no field laws or order laws are assumed. -/
private abbrev Factors (k : Nat) := List (WordTerm k)
private abbrev Row (k : Nat) := List (Factors k × Word)

private def product (xs : Vector Word k) : Factors k → Word
  | [] => 1
  | t :: ts => t.eval xs * product xs ts

private def read (xs : Vector Word k) : Row k → Word
  | [] => 0
  | (m, c) :: rest => c * product xs m + read xs rest

private def factors (l r : Factors k) :=
  (l ++ r).mergeSort (fun x y => compare x y != .gt)

private theorem product_factors (xs : Vector Word k) (l r : Factors k) :
    product xs (factors l r) = product xs l * product xs r := by
  have perm {a b : Factors k} (h : a.Perm b) : product xs a = product xs b := by
    induction h <;> simp_all only [product] <;> grind
  rw [factors, perm (List.mergeSort_perm ..)]
  induction l <;> simp only [List.nil_append, List.cons_append, product] <;> grind

private def emit (m : Factors k) (c : Word) (tail : Row k) : Row k :=
  if c = 0 then tail else (m, c) :: tail

private def addTerm (m : Factors k) (c : Word) : Row k → Row k
  | [] => emit m c []
  | (n, d) :: tail =>
    if m = n then emit n (c + d) tail
    else if compare m n == .lt then emit m c ((n, d) :: tail)
    else (n, d) :: addTerm m c tail

private theorem read_emit (xs : Vector Word k) (m : Factors k) (c : Word) (p : Row k) :
    read xs (emit m c p) = c * product xs m + read xs p := by
  unfold emit
  split
  · grind
  · rfl

private theorem read_addTerm (xs : Vector Word k) (m : Factors k) (c : Word) (p : Row k) :
    read xs (addTerm m c p) = c * product xs m + read xs p := by
  induction p with
  | nil => exact read_emit ..
  | cons t p ih =>
    obtain ⟨n, d⟩ := t
    rw [addTerm]
    split
    · subst n; rw [read_emit, read]; grind
    split
    · exact read_emit ..
    · simp only [read, ih]; grind

/-- Accumulate a scaled row without allocating the full Cartesian product. -/
private def accumulate (m : Factors k) (c : Word) (p q : Row k) : Row k :=
  p.foldl (fun out t => addTerm (factors m t.1) (c * t.2) out) q

private theorem read_accumulate (xs : Vector Word k) (m : Factors k) (c : Word) (p q : Row k) :
    read xs (accumulate m c p q) = c * product xs m * read xs p + read xs q := by
  induction p generalizing q with
  | nil => simp only [accumulate, List.foldl_nil, read]; grind
  | cons t p ih =>
    obtain ⟨n, d⟩ := t
    change read xs (accumulate m c p (addTerm (factors m n) (c * d) q)) = _
    rw [ih, read_addTerm, product_factors, read]; grind

private def times (p q : Row k) : Row k :=
  p.foldr (fun t out => accumulate t.1 t.2 q out) []

private theorem read_times (xs : Vector Word k) (p q : Row k) :
    read xs (times p q) = read xs p * read xs q := by
  induction p with
  | nil => simp only [times, List.foldr_nil, read]; grind
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    change read xs (accumulate m c q (times p q)) = _
    rw [read_accumulate, ih, read]; grind

private theorem sub_word (x y : Word) : Bin.sub.evalWord x y = x - y := by
  apply Fin.ext
  rw [Fin.val_sub]
  change (x.val + radix - y.val) % radix = _
  congr 1
  omega

private abbrev Expansion (t : WordTerm k) := {p : Row k // ∀ xs, read xs p = t.eval xs}

/-- Reject a large intermediate expansion before distributing. The guard
    affects proof search alone. Sorting is used only to discover equality. -/
private def expand : (t : WordTerm k) → Option (Expansion t)
  | .lit c => some ⟨emit [] c [], by intro xs; rw [read_emit, product, read, eval]; grind⟩
  | .bin .add a b => do
    let p ← expand a
    let q ← expand b
    guard (p.val.length + q.val.length ≤ 1024)
    return ⟨accumulate [] 1 p.val q.val, by
      intro xs
      rw [read_accumulate, product, p.property, q.property, eval]
      change _ = a.eval xs + b.eval xs
      grind⟩
  | .bin .sub a b => do
    let p ← expand a
    let q ← expand b
    guard (p.val.length + q.val.length ≤ 1024)
    return ⟨accumulate [] (-1) q.val p.val, by
      intro xs
      rw [read_accumulate, product, p.property, q.property, eval, sub_word]
      grind⟩
  | .bin .mul a b => do
    let p ← expand a
    let q ← expand b
    guard (p.val.length * q.val.length ≤ 1024)
    return ⟨times p.val q.val, by
      intro xs
      rw [read_times, p.property, q.property, eval]
      rfl⟩
  | t => some ⟨[([t], 1)], by intro xs; simp only [read, product]; grind⟩

private def compareRows (a b : WordTerm k) : Option (PLift (∀ xs, a.eval xs = b.eval xs)) := do
  let p ← expand a
  let q ← expand b
  if h : p.val = q.val then
    return ⟨by intro xs; rw [← p.property, ← q.property, h]⟩
  else none

/-- Compare polynomial regions independently on both sides of a conditional.
    A guard must itself agree on all inputs, even in a nested branch. -/
private def align (a b : WordTerm k) : Option (PLift (∀ xs, a.eval xs = b.eval xs)) :=
  if h : a = b then some ⟨fun _ => by rw [h]⟩ else
  match a, b with
  | .choose t y n, .choose u z m => do
    let c ← align t u
    let yes ← align y z
    let no ← align n m
    return ⟨fun xs => by rw [eval, eval, c.down xs, yes.down xs, no.down xs]⟩
  | .cmp op x y, .cmp op' z w => do
    if h : op = op' then
      let l ← align x z
      let r ← align y w
      return ⟨fun xs => by rw [eval, eval, h, l.down xs, r.down xs]⟩
    else none
  | .minimum x y, .minimum z w => do
    let l ← align x z
    let r ← align y w
    return ⟨fun xs => by rw [eval, eval, l.down xs, r.down xs]⟩
  | a, b => compareRows a b

def same (a b : WordTerm k) : Bool := (align a.normalize b.normalize).isSome

@[simp] theorem same_refl (a : WordTerm k) : same a a := by
  unfold same
  rw [align]
  simp

theorem same_sound {a b : WordTerm k} (h : a.same b) (xs : Vector Word k) :
    a.eval xs = b.eval xs := by
  obtain ⟨proof, _⟩ := Option.isSome_iff_exists.mp h
  simpa only [eval_normalize] using proof.down xs

end V.WordTerm
