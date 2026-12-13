import V.StreamContract

namespace V.Borrow.Capped

/-- Facts visible to a caller checking a continuation. The step columns
    include the dispatch tick. The output length is an interval, so only
    capacity and scratch are exact here. -/
structure Receipt where
  full : Bool
  need : Nat
  give : Nat
  frames : Nat
  capacity : Nat
  scratch : Nat
  deriving DecidableEq

/-- Calculate the receipt before executing any code or reading any elements.
    Here d and m are initialized lengths and cap is the old capacity. -/
def predict (c : Capped k) (d cap m limit space : Nat) : Receipt :=
  let grant := c.bound.eval (d + m)
  let size := d + min m (limit - d)
  let copy := cap < size
  let required := if copy then size else 0
  if space < required then
    ⟨true, 1 + grant, grant - min grant c.refusal, 1 + c.depth, cap, 0⟩
  else
    ⟨false, 1 + grant, 0, 1 + c.depth, max cap size, if copy then cap else 0⟩

def observe (f : StreamFn) (b src : Buffer) (args : Vector Word f.decl.params.length)
    (space : Nat) : Receipt :=
  let out := f.run b [src] args space
  let grant := f.plan.eval b [src] args.toList
  let debit := f.debit grant out.work out.result.isFull
  ⟨out.result.isFull, 1 + grant, grant - debit, 1 + f.depth, out.after.capacity, out.scratch⟩

variable (decl : ArrayFn) (c : Capped decl.params.length)

/-- The actual implementation must produce the abstract receipt on both
    exits. It may return extra steps at settlement or write different data. -/
theorem observe_eq (spec : StreamContract) (impl : c.Implementation decl.returnsWord)
    (b src : Buffer) (args : Vector Word decl.params.length) (space : Nat) :
    observe (publish decl spec c impl) b src args space =
      c.predict b.data.size b.capacity src.data.size (args.get c.limit).val space := by
  let out := impl b [src] args space
  have ok := out.property
  have growth : Stream.growth (some c.limit) args b.data.size (0 + Stream.bill [1] [src]) =
      min src.data.size ((args.get c.limit).val - b.data.size) := by
    simp [Stream.growth, Stream.bill]
  have full := ok.full
  simp only [Stream.required, growth] at full
  have size : Stream.size [src] = src.data.size := by simp [Stream.size]
  change Receipt.mk out.val.result.isFull (1 + c.bound.eval (b.data.size + Stream.size [src]))
    (c.bound.eval (b.data.size + Stream.size [src]) -
      (if out.val.result.isFull then min (c.bound.eval (b.data.size + Stream.size [src])) c.refusal
       else c.bound.eval (b.data.size + Stream.size [src])))
    (1 + c.depth) out.val.after.capacity out.val.scratch = _
  simp only [size]
  unfold predict
  dsimp only
  cases h : out.val.result.isFull with
  | true =>
    obtain ⟨same, scratch⟩ := out.val.unchanged h
    simp only [ite_eq_left (full.mp h), ite_true, same, scratch]
  | false =>
    have fits := mt full.mpr (by simp [h])
    obtain ⟨cap, scratch⟩ := ok.success h
    simp only [growth] at cap scratch
    simp [fits, cap, scratch]

/-- A continuation proved from the first provider's receipt works for any
    other implementation checked at the same signature. -/
theorem substitute (left right : StreamContract)
    (a b : c.Implementation decl.returnsWord) (dst src : Buffer)
    (args : Vector Word decl.params.length) (space : Nat) (accept : Receipt → Prop)
    (valid : accept (observe (publish decl left c a) dst src args space)) :
    accept (observe (publish decl right c b) dst src args space) := by
  rw [observe_eq] at valid ⊢
  exact valid

end V.Borrow.Capped
