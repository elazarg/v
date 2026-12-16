import V.WordNormalize

namespace V.WordTerm

local instance : NeZero radix := ⟨by decide⟩
variable {k : Nat}

/-- A linear combination over the word ring, including its constant term.
    Coefficients wrap during checking just like operands during execution. -/
private structure Row (k : Nat) where
  base : Word
  coef : Fin k → Word

private def dot (xs : Vector Word k) (f : Fin k → Word) : List (Fin k) → Word
  | [] => 0
  | i :: is => f i * xs[i] + dot xs f is

private def Row.read (a : Row k) (xs : Vector Word k) :=
  a.base + dot xs a.coef (List.finRange k)

private theorem unit_dot (xs : Vector Word k) (i : Fin k) (is : List (Fin k))
    (nd : is.Nodup) :
    dot xs (fun j => if j = i then 1 else 0) is = if i ∈ is then xs[i] else 0 := by
  induction is with
  | nil => simp [dot]
  | cons j js ih =>
    rw [List.nodup_cons] at nd
    rw [dot, ih nd.2]
    simp only [List.mem_cons]
    grind

private theorem scale_dot (xs : Vector Word k) (a : Word) (f : Fin k → Word)
    (is : List (Fin k)) : dot xs (fun i => a * f i) is = a * dot xs f is := by
  induction is <;> simp only [dot] <;> grind

private theorem add_dot (xs : Vector Word k) (f g : Fin k → Word)
    (is : List (Fin k)) : dot xs (fun i => f i + g i) is = dot xs f is + dot xs g is := by
  induction is with
  | nil => rfl
  | cons => simp only [dot]; grind

private abbrev Linear (t : WordTerm k) := {a : Row k // ∀ xs, a.read xs = t.eval xs}

private def plus {a b : WordTerm k} (p : Linear a) (q : Linear b) :
    Linear (.bin .add a b) :=
  ⟨⟨p.val.base + q.val.base, fun i => p.val.coef i + q.val.coef i⟩, by
    intro xs
    rw [eval, ← p.property, ← q.property]
    change _ = p.val.read xs + q.val.read xs
    simp only [Row.read, add_dot]
    grind⟩

private def scale {a : WordTerm k} (c : Word) (p : Linear a) :
    Linear (.bin .mul (.lit c) a) :=
  ⟨⟨c * p.val.base, fun i => c * p.val.coef i⟩, by
    intro xs
    rw [eval, eval, ← p.property]
    change _ = c * _
    simp only [Row.read, scale_dot]
    grind⟩

private theorem sub_word (x y : Word) : Bin.sub.evalWord x y = x - y := by
  apply Fin.ext
  rw [Fin.val_sub]
  change (x.val + radix - y.val) % radix = _
  congr 1
  omega

private def linear : (t : WordTerm k) → Option (Linear t)
  | .arg i => some ⟨⟨0, fun j => if j = i then 1 else 0⟩, by
      intro xs
      simp only [Row.read, unit_dot xs i _ (List.nodup_finRange k), List.mem_finRange, ite_true, eval]
      grind⟩
  | .lit c => some ⟨⟨c, fun _ => 0⟩, by
      intro xs
      have zero (is : List (Fin k)) : dot xs (fun _ => 0) is = 0 := by
        induction is <;> simp only [dot] <;> grind
      simp only [Row.read, zero, eval]
      grind⟩
  | .bin .add a b => return plus (← linear a) (← linear b)
  | .bin .sub a b => do
      let r := plus (← linear a) (scale (-1) (← linear b))
      return ⟨r.val, by
        intro xs
        rw [r.property, eval, eval, eval, eval, sub_word]
        change a.eval xs + (-1) * b.eval xs = _
        grind⟩
  | .bin .mul (.lit c) a => return scale c (← linear a)
  | .bin .mul a (.lit c) => do
      let r := scale c (← linear a)
      return ⟨r.val, by
        intro xs
        rw [r.property, eval, eval, eval, eval]
        change c * a.eval xs = a.eval xs * c
        grind⟩
  | _ => none

private def compareRows (a b : WordTerm k) : Option (PLift (∀ xs, a.eval xs = b.eval xs)) := do
  let p ← linear a
  let q ← linear b
  if h : p.val.base = q.val.base ∧ ∀ i, p.val.coef i = q.val.coef i then
    return ⟨by
      intro xs
      rw [← p.property, ← q.property, Row.read, Row.read, h.1, funext h.2]⟩
  else none

/-- Compare affine regions independently on both sides of a conditional.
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
