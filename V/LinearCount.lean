import V.Linear
import V.PoolCall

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

private def Count.operand (op : Operand k) : Count k p :=
  ⟨fun xs _ => (op.read xs).val, op, fun _ _ => Nat.le_refl _, some ⟨op, fun _ _ => Nat.le_refl _⟩⟩

private def Count.zero : Operand k := .lit ⟨0, by decide⟩

/-- Keep a minimum only when both sides guarantee it. Incomparable
    parameters can still be bounded below by zero. -/
private def Count.common (l r : Count k p) :
    { op : Operand k // ∀ xs x, (op.read xs).val ≤ Nat.min (l.read xs x) (r.read xs x) } := by
  have compare {a b : Operand k} (h : a.endpoint.le b.endpoint) (xs : Vector Word k) :
      (a.read xs).val ≤ (b.read xs).val := by
    simpa only [Operand.eval_endpoint] using Endpoint.le_sound h (valuation xs)
  if h : l.floor.endpoint.le r.floor.endpoint then
    exact ⟨l.floor, fun xs x => Nat.le_min.mpr ⟨(l.lower xs x),
      (Nat.le_trans (compare h xs) (r.lower xs x))⟩⟩
  else if h : r.floor.endpoint.le l.floor.endpoint then
    exact ⟨r.floor, fun xs x => Nat.le_min.mpr ⟨
      (Nat.le_trans (compare h xs) (l.lower xs x)), (r.lower xs x)⟩⟩
  else exact ⟨zero, fun _ _ => Nat.zero_le _⟩

/-- Natural intermediates need no range check. A minimum can establish
    the missing word bound on either side of a length expression. -/
private def compileCount (params : List String) (p : Port)
    (fullRange : Operand params.length → Bool) :
    PoolExpr → Except String (Count params.length p)
  | .var name => return .operand (← Operand.compile params (.var name))
  | .lit n => match Word.ofNat? n with
    | some w => .ok (.operand (.lit w))
    | none => .ok ⟨fun _ _ => n, Count.zero, fun _ _ => Nat.zero_le _, none⟩
  | .length path => do
    let read ← lengthAt p (if path == "self" then [] else path.splitOn ".")
    return ⟨fun _ x => read x, Count.zero, fun _ _ => Nat.zero_le _, none⟩
  | .div a d => do
    if d == 0 then throw "count division requires a positive divisor"
    let l ← compileCount params p fullRange a
    if d == 1 then return l
    return ⟨fun xs x => l.read xs x / d, Count.zero, fun _ _ => Nat.zero_le _, l.ceiling.map fun c =>
      ⟨c.val, fun xs x => Nat.le_trans (Nat.div_le_self _ _) (c.property xs x)⟩⟩
  | .min a b => do
    let l ← compileCount params p fullRange a
    let r ← compileCount params p fullRange b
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
    return ⟨read, lower.val, lower.property, match left, right with
      | some u, some v => if fullRange u.val then some v else some u
      | _, _ => left.or right⟩

structure LocalWord (k : Nat) (p : Port) where
  read : Vector Word k → p.El → Word
  floor : Operand k
  cap : Operand k
  lower : ∀ xs x, (floor.read xs).val ≤ (read xs x).val
  bound : ∀ xs x, (read xs x).val ≤ (cap.read xs).val

def LocalWord.compile (params : List String) (p : Port) (expr : PoolExpr)
    (fullRange : Operand params.length → Bool) :
    Except String (LocalWord params.length p) := do
  let c ← compileCount params p fullRange expr
  let some ⟨cap, bound⟩ := c.ceiling
    | throw "local count needs a word bound, use min with a word parameter or literal"
  return ⟨fun xs x => ⟨c.read xs x, Nat.lt_of_le_of_lt (bound xs x) (cap.read xs).isLt⟩,
    c.floor, cap, c.lower, bound⟩

end V.Linear
