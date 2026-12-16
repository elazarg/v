import V.WordRange
import V.LinearBind
import V.WordExpr

namespace V.Linear

/-- A length projection follows only explicit pairs. A named sum has to be
    opened by a visible match before its payload can supply a length. -/
private def lengthAt (p : Port) : List String → Except String (p.El → Nat)
  | [] => match p with
    | .array => .ok fun b => b.data.size
    | _ => .error s!"len requires an array, found '{p.name}'"
  | part :: tail => match p with
    | .pair a b => do
      match part with
      | "first" =>
        let read ← lengthAt a tail
        return fun x => read x.1
      | "second" =>
        let read ← lengthAt b tail
        return fun x => read x.2
      | _ => throw s!"unknown owner component '{part}', expected first or second"
    | _ => .error s!"cannot project '{part}' from '{p.name}'"

private structure Count (k : Nat) (p : Port) where
  read : Vector Word k → p.El → Nat
  floor : Operand k
  lower : ∀ xs x, (floor.read xs).val ≤ read xs x
  ceiling : Option { cap : Operand k // ∀ xs x, read xs x ≤ (cap.read xs).val }
  rate : Option { f : Form k // ∀ xs x, read xs x ≤ f.eval 0 xs }

private def Count.operand (op : Operand k) : Count k p :=
  ⟨fun xs _ => (op.read xs).val, op, fun _ _ => Nat.le_refl _, some ⟨op, fun _ _ => Nat.le_refl _⟩, none⟩

private def Count.zero : Operand k := .lit ⟨0, by decide⟩

private theorem read_le {a b : Operand k} (h : a.endpoint.le b.endpoint)
    (xs : Vector Word k) : (a.read xs).val ≤ (b.read xs).val := by
  simpa only [Operand.eval_endpoint] using Endpoint.le_sound h (valuation xs)

/-- Keep a minimum only when both sides guarantee it. Incomparable
    parameters can still be bounded below by zero. -/
private def Count.common (l r : Count k p) :
    { op : Operand k // ∀ xs x, (op.read xs).val ≤ Nat.min (l.read xs x) (r.read xs x) } := by
  if h : l.floor.endpoint.le r.floor.endpoint then
    exact ⟨l.floor, fun xs x => Nat.le_min.mpr ⟨(l.lower xs x),
      (Nat.le_trans (read_le h xs) (r.lower xs x))⟩⟩
  else if h : r.floor.endpoint.le l.floor.endpoint then
    exact ⟨r.floor, fun xs x => Nat.le_min.mpr ⟨
      (Nat.le_trans (read_le h xs) (l.lower xs x)), (r.lower xs x)⟩⟩
  else exact ⟨zero, fun _ _ => Nat.zero_le _⟩

structure LocalWord (k : Nat) (p : Port) where
  read : Vector Word k → p.El → Word
  floor : Operand k
  cap : Operand k
  lower : ∀ xs x, (floor.read xs).val ≤ (read xs x).val
  bound : ∀ xs x, (read xs x).val ≤ (cap.read xs).val
  rate : Option { f : Form k // ∀ xs x, (read xs x).val ≤ f.eval 0 xs }

/-- A count is safe as a word operand only when it has a ceiling. This
    check happens before arithmetic, even inside a surrounding minimum. -/
private def Count.asWord (c : Count k p) (role := "word operand") :
    Except String (LocalWord k p) := do
  let some ⟨cap, bound⟩ := c.ceiling
    | throw s!"{role} needs a word bound, use min with a word parameter or literal"
  return ⟨fun xs x => ⟨c.read xs x, Nat.lt_of_le_of_lt (bound xs x) (cap.read xs).isLt⟩,
    c.floor, cap, c.lower, bound, c.rate⟩

private def Count.word (read : Vector Word k → p.El → Word) (cap : Operand k := Code.wordLimit)
    (high : ∀ xs x, (read xs x).val ≤ (cap.read xs).val := by
      intro xs x; exact Code.withinLimit _ _) : Count k p :=
  ⟨fun xs x => (read xs x).val, zero, fun _ _ => Nat.zero_le _, some ⟨cap, high⟩, none⟩

private def LocalWord.price (w : LocalWord k p) : Form k :=
  match w.rate with
  | some r => r.val
  | none => .operand w.cap

private theorem LocalWord.priced (w : LocalWord k p) (xs : Vector Word k) (x : p.El) :
    (w.read xs x).val ≤ w.price.eval 0 xs := by
  unfold price
  split
  · rename_i r _; exact r.property xs x
  · rw [Form.eval_operand]; exact w.bound xs x

private def Count.priced (read : Vector Word k → p.El → Word) (rate : Form k)
    (ok : ∀ xs x, (read xs x).val ≤ rate.eval 0 xs) : Count k p :=
  if rate.base ≥ radix - 1 then .word read
  else { Count.word read with rate := some ⟨rate, ok⟩ }

-- A whole-range ceiling on one side must not hide a smaller
-- multiplier on the other side, as in (n + 1) * 2.
private def LocalWord.factor (w : LocalWord k p) :
    Option { n : Nat // ∀ xs x, (w.read xs x).val ≤ n } :=
  match h : w.cap with
  | .lit n =>
    if n.val < radix - 1 || w.floor == w.cap then
      some ⟨n.val, fun xs x => by have le := w.bound xs x; rw [h] at le; exact le⟩
    else none
  | _ => none

private def Count.binary (op : Bin) (l r : LocalWord k p) : Count k p :=
  let apply := fun (o : Bin) xs x => o.evalWord (l.read xs x) (r.read xs x)
  match op with
  | .add =>
    .priced (apply .add) (l.price.add r.price) fun xs x => by
      rw [Form.eval_add]
      exact Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add (l.priced xs x) (r.priced xs x))
  | .mul =>
    let read := apply .mul
    if let some ⟨a, high⟩ := l.factor then
      .priced read (r.price.scale a) fun xs x => by
        rw [Form.eval_scale]
        exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul (high xs x) (r.priced xs x))
    else if let some ⟨b, high⟩ := r.factor then
      .priced read (l.price.scale b) fun xs x => by
        rw [Form.eval_scale, Nat.mul_comm]
        exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul (l.priced xs x) (high xs x))
    else .word read
  | .mod =>
    let read := apply .mod
    let fallback := Count.priced read l.price fun xs x => Bin.bounded .mod _ _ (l.priced xs x) (r.priced xs x)
    if h : r.floor = r.cap then
      match hr : r.cap with
      | .lit w =>
        if pos : 0 < w.val then
          .word read (.lit ⟨w.val - 1, by have := w.isLt; omega⟩) fun xs x => by
            have lo := r.lower xs x
            have hi := r.bound xs x
            rw [h,hr] at lo
            rw [hr] at hi
            have eq : r.read xs x = w := Fin.ext (Nat.le_antisymm hi lo)
            have := Bin.bounded_literal .mod (l.read xs x) w (Nat.le_refl _)
            simp only [Bin.withLiteral, Nat.ne_of_gt pos, ↓reduceIte] at this
            simp only [read, apply, eq, Operand.read]
            exact Nat.le_trans this (Nat.min_le_right ..)
        else fallback
      | _ => fallback
    else fallback
  | .div => .priced (apply .div) l.price fun xs x => Bin.bounded .div _ _ (l.priced xs x) (r.priced xs x)
  | .sub => .word (apply .sub)

/-- A selection can use either arm's ceiling if it also bounds the
    other arm. Incomparable parameters still fit a word. -/
private def Count.select (c y n : LocalWord k p) : Count k p :=
  let read := fun xs x => Word.select (c.read xs x) (y.read xs x) (n.read xs x)
  if h : y.cap.endpoint.le n.cap.endpoint then
    .word read n.cap (fun xs x => by
      unfold read Word.select
      split
      · exact Nat.le_trans (y.bound xs x) (read_le h xs)
      · exact n.bound xs x)
  else if h : n.cap.endpoint.le y.cap.endpoint then
    .word read y.cap (fun xs x => by
      unfold read Word.select
      split
      · exact y.bound xs x
      · exact Nat.le_trans (n.bound xs x) (read_le h xs))
  else .word read

private def ownerContext (params : List String) (p : Port)
    (fullRange : Operand params.length → Bool) :
    ScalarContext (Count params.length p) (LocalWord params.length p) where
  variableRef name := return .operand (← Operand.compile params (.var name))
  literal n := match Word.ofNat? n with
    | some w => .ok (.operand (.lit w))
    | none => .ok ⟨fun _ _ => n, Count.zero, fun _ _ => Nat.zero_le _, none, none⟩
  length path := do
    let read ← lengthAt p (if path == "self" then [] else path.splitOn ".")
    return ⟨fun _ x => read x, Count.zero, fun _ _ => Nat.zero_le _, none, none⟩
  quotient l d := do
    if d == 1 then return l
    return ⟨fun xs x => l.read xs x / d, Count.zero, fun _ _ => Nat.zero_le _, l.ceiling.map fun c =>
      ⟨c.val, fun xs x => Nat.le_trans (Nat.div_le_self _ _) (c.property xs x)⟩,
      l.rate.map fun t => ⟨t.val, fun xs x => Nat.le_trans (Nat.div_le_self _ _) (t.property xs x)⟩⟩
  asWord c := c.asWord
  binary := Count.binary
  compare op l r := .word (fun xs x => op.evalWord (l.read xs x) (r.read xs x))
    (.lit ⟨1, by decide⟩) (fun _ _ => op.evalWord_le _ _)
  select := Count.select
  invoke code args :=
    let read := fun xs x => code.read (args.map fun arg => arg.read xs x)
    -- A public word postcondition also bounds a downstream reservation.
    if h : code.resultCap.getD (radix - 1) < radix then
      .word read (.lit ⟨_, h⟩) (fun _ _ => code.within _)
    else .word read
  minimum l r :=
    let read := fun xs x => Nat.min (l.read xs x) (r.read xs x)
    -- Both candidates come with a proof. Prefer an informative ceiling
    -- over the whole word range, regardless of operand order.
    let left : Option { cap : Operand params.length // ∀ xs x, read xs x ≤ (cap.read xs).val } :=
      l.ceiling.map fun c =>
        ⟨c.val, fun xs x => Nat.le_trans (Nat.min_le_left _ _) (c.property xs x)⟩
    let right : Option { cap : Operand params.length // ∀ xs x, read xs x ≤ (cap.read xs).val } :=
      r.ceiling.map fun c =>
        ⟨c.val, fun xs x => Nat.le_trans (Nat.min_le_right _ _) (c.property xs x)⟩
    let lower := l.common r
    let ceiling := match left, right with
      | some u, some v => if fullRange u.val then some v else some u
      | _, _ => left.or right
    let rate : Option {f : Form params.length // ∀ xs x, read xs x ≤ f.eval 0 xs} :=
      if ceiling.any (fun c => fullRange c.val) then
        (l.rate.map fun t => ⟨t.val, fun xs x => Nat.le_trans (Nat.min_le_left ..) (t.property xs x)⟩).or
          (r.rate.map fun t => ⟨t.val, fun xs x => Nat.le_trans (Nat.min_le_right ..) (t.property xs x)⟩)
      else none
    ⟨read, lower.val, lower.property, ceiling, rate⟩

def LocalWord.compile (params : List String) (p : Port) (expr : Expr)
    (fullRange : Operand params.length → Bool) :
    Except String (LocalWord params.length p) := do
  (← expr.scalar (ownerContext params p fullRange)).asWord "local count"

end V.Linear
