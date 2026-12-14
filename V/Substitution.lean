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

/-- A published stream with uniform pricing and a certified preflight
    produces the predicted receipt, even when obtained from a linked table. -/
theorem observe_eq_of_published (f : StreamFn) {spec : StreamContract} {cert}
    (published : f.decl.contract = some spec) (checked : f.admission = some cert)
    {limit : Fin f.decl.params.length} (capped : f.limit = some limit)
    (markers : f.markers = 0) (emits : f.emits = [1])
    (uniform : ∀ b inputs words, f.plan.eval b inputs words =
      f.bound.eval (b.data.size + Stream.size inputs))
    (b src : Buffer) (args : Vector Word f.decl.params.length) (space : Nat) :
    observe f b src args space =
      predict ⟨limit, f.bound, f.depth, cert.refusal⟩ b.data.size b.capacity
        src.data.size (args.get limit).val space := by
  have ok := cert.sound b [src] args space
  have growth : Stream.growth f.limit args b.data.size (f.markers + Stream.bill f.emits [src]) =
      min src.data.size ((args.get limit).val - b.data.size) := by
    simp [capped, markers, emits, Stream.growth, Stream.bill]
  have full := ok.full
  simp only [Stream.required, growth] at full
  have size : Stream.size [src] = src.data.size := by simp [Stream.size]
  simp only [observe, f.debit_contract published checked, uniform, size, predict]
  cases h : (f.run b [src] args space).result.isFull with
  | true =>
    obtain ⟨same, scratch⟩ := (f.run b [src] args space).unchanged h
    simp [full.mp h, same, scratch]
  | false =>
    have fits := mt full.mpr (by simp [h])
    obtain ⟨cap, scratch⟩ := ok.success h
    simp only [growth] at cap scratch
    simp [fits, cap, scratch]

variable (decl : ArrayFn) (c : Capped decl.params.length)

/-- The actual implementation must produce the abstract receipt on both
    exits. It may return extra steps at settlement or write different data. -/
theorem observe_eq (spec : StreamContract) (impl : c.Implementation decl.returnsWord)
    (b src : Buffer) (args : Vector Word decl.params.length) (space : Nat) :
    observe (publish decl spec c impl) b src args space =
      c.predict b.data.size b.capacity src.data.size (args.get c.limit).val space := by
  exact observe_eq_of_published (publish decl spec c impl) rfl rfl rfl rfl rfl
    (fun _ _ _ => rfl) b src args space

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
