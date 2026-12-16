import V.WordNormalize
import V.Symbolic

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

private def multiply : Factors k → WordTerm k
  | [] => .lit 1
  | [t] => t
  | t :: u :: ts => .bin .mul t (multiply (u :: ts))

private theorem eval_multiply (xs : Vector Word k) (m : Factors k) :
    (multiply m).eval xs = product xs m := by
  induction m with
  | nil => rfl
  | cons t ts ih =>
    rw [product, ← ih]
    cases ts
    · change _ = _ * (1 : Word)
      rw [Fin.mul_one]; rfl
    · rfl

private def reify : Row k → WordTerm k
  | [] => .lit 0
  | (m,c) :: rest =>
    let head := arith .mul (multiply m) (.lit c)
    arith .add head (reify rest)

private theorem eval_reify (xs : Vector Word k) (p : Row k) :
    (reify p).eval xs = read xs p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨m,c⟩ := t
    simp only [reify, eval_arith, eval, eval_multiply, ih, read]
    change product xs m * c + _ = _
    grind

/-- Reuse the checked sparse ring operations to shorten a symbolic
    register. Non-polynomial factors retain their original subterms. -/
def collect (t : WordTerm k) : WordTerm k :=
  match expand t with
  | some p => reify p.val
  | none => t

theorem eval_collect (xs : Vector Word k) (t : WordTerm k) :
    t.collect.eval xs = t.eval xs := by
  unfold collect
  split
  · rename_i p _
    exact (eval_reify xs p.val).trans (p.property xs)
  · rfl

-- Apply the same shortening policy at every arithmetic node, including
-- under opaque operations. Never distribute a large expression here.
private def reduce (t : WordTerm k) : WordTerm k :=
  match t with
  | .bin .add .. | .bin .sub .. | .bin .mul .. =>
    match (Symbolic.inspect t).run 32 with
    | .ok (_, left) =>
      let short := t.collect
      if ((Symbolic.inspect short).run (31 - left)).isOk then short else t
    | .error _ => t
  | _ => t

private theorem eval_reduce (xs : Vector Word k) (t : WordTerm k) :
    (reduce t).eval xs = t.eval xs := by
  unfold reduce
  split <;> first | rfl | (split <;> first | rfl | (dsimp only; split <;> simp [WordTerm.eval_collect]))

/-- Only visit new nodes. A local and its literal expansion now use
    exactly the same bottom-up operations, even for nested comparisons. -/
def simplifyIn (r : Vector (WordTerm k) j) (t : WordTerm j) := normalizeWith reduce r t

theorem eval_simplifyIn (xs : Vector Word k) (r : Vector (WordTerm k) j) (t : WordTerm j) :
    (t.simplifyIn r).eval xs = t.eval (r.map (eval xs)) :=
  eval_normalizeWith xs reduce (eval_reduce xs) r t

def simplify (t : WordTerm k) := t.simplifyIn (Symbolic.vars _)

theorem eval_simplify (xs : Vector Word k) (t : WordTerm k) :
    t.simplify.eval xs = t.eval xs :=
  by rw [simplify, eval_simplifyIn, Symbolic.eval_vars]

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
  | .bin .div x y, .bin .div z w | .bin .mod x y, .bin .mod z w => do
    let l ← align x z
    let r ← align y w
    return ⟨fun xs => by rw [eval, eval, l.down xs, r.down xs]⟩
  | .minimum x y, .minimum z w => do
    let l ← align x z
    let r ← align y w
    return ⟨fun xs => by rw [eval, eval, l.down xs, r.down xs]⟩
  | a, b => compareRows a b

/-- When a suffix uses a merged slot, the selection can occur underneath
    an operator. Read the expression on each edge of the declared guard.
    The guard expression itself must match before we take a shortcut. -/
private def restrict (test : WordTerm k) (take : Bool) : WordTerm k → WordTerm k
  | .bin op x y => .bin op (restrict test take x) (restrict test take y)
  | .cmp op x y => .cmp op (restrict test take x) (restrict test take y)
  | .minimum x y => .minimum (restrict test take x) (restrict test take y)
  | .choose t a b =>
    if test = t then
      if take then restrict test take a else restrict test take b
    else .choose (restrict test take t) (restrict test take a) (restrict test take b)
  | t => t

private theorem eval_restrict (xs : Vector Word k) (test : WordTerm k) (take : Bool)
    (h : ((test.eval xs).val != 0) = take) (t : WordTerm k) :
    (restrict test take t).eval xs = t.eval xs := by
  induction t with
  | choose c a b ih l r =>
    rw [restrict]
    split
    · subst c
      cases take <;> simp only [eval, Word.select, h, Bool.false_eq_true, ↓reduceIte, l, r]
    · simp only [eval, ih, l, r]
  | _ => simp [restrict, eval, *]

/-- Split on one side's selections at a time. Each pass makes at
    most one leaf comparison per leaf of that expression, including when
    the two sides use different syntactic arrangements of the same guard. -/
private def byGuard (actual : WordTerm k) (asked : WordTerm k) :
    Option (PLift (∀ xs, actual.eval xs = asked.eval xs)) :=
  match asked with
  | .choose t y n => do
    let yes ← byGuard (restrict t true actual) y
    let no ← byGuard (restrict t false actual) n
    return ⟨fun xs => by
      rw [eval, Word.select]
      cases h : ((t.eval xs).val != 0)
      · exact (eval_restrict xs t false h actual).symm.trans (no.down xs)
      · exact (eval_restrict xs t true h actual).symm.trans (yes.down xs)⟩
  | t => align actual t

-- A merge can be buried beneath several operations on both sides.
-- Restrict both formulas to the same edge instead of distributing all
-- choices. Each attempt uses at most two additional leaf comparisons.
private def firstGuard : WordTerm k → Option (WordTerm k)
  | .choose t .. => some t
  | .bin _ x y | .cmp _ x y | .minimum x y => firstGuard x <|> firstGuard y
  | _ => none

private def splitInside (a b : WordTerm k) : Option (PLift (∀ xs, a.eval xs = b.eval xs)) := do
  let t ← firstGuard b <|> firstGuard a
  let yes ← align (restrict t true a).simplify (restrict t true b).simplify
  let no ← align (restrict t false a).simplify (restrict t false b).simplify
  return ⟨fun xs => by
    cases h : ((t.eval xs).val != 0)
    · simpa only [eval_simplify, eval_restrict xs t false h] using no.down xs
    · simpa only [eval_simplify, eval_restrict xs t true h] using yes.down xs⟩

private def matchTerms (a b : WordTerm k) : Option (PLift (∀ xs, a.eval xs = b.eval xs)) :=
  align a b <|> byGuard a b <|>
    (byGuard b a).map (fun p => ⟨fun xs => (p.down xs).symm⟩) <|> splitInside a b

def agrees (actual asked : WordTerm k) : Option (PLift (∀ xs, actual.eval xs = asked.eval xs)) := do
  -- The forward pass already visits each source node once. Check that
  -- form before another pass over newly merged frames.
  if h : actual = asked.simplify then
    return ⟨fun xs => by rw [h, eval_simplify]⟩
  let p ← matchTerms actual.simplify asked.simplify
  return ⟨by simpa only [eval_simplify] using p.down⟩

def same (a b : WordTerm k) : Bool := (matchTerms a.simplify b.simplify).isSome

@[simp] theorem same_refl (a : WordTerm k) : same a a := by
  unfold same matchTerms
  rw [align]
  simp

theorem same_sound {a b : WordTerm k} (h : a.same b) (xs : Vector Word k) :
    a.eval xs = b.eval xs := by
  obtain ⟨proof, _⟩ := Option.isSome_iff_exists.mp h
  simpa only [eval_simplify] using proof.down xs

end V.WordTerm
