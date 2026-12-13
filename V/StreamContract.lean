import V.ArrayRoutine
import V.ArrayExpr

namespace V.Borrow

/-- The variables a caller can depend on, independent of the name of a
    particular library or its private visit plan. Depth excludes the entry. -/
structure Capped (k : Nat) where
  limit : Fin k
  bound : Cost
  depth : Nat
  refusal : Nat

namespace Capped

variable {k : Nat} {r : Bool}

/-- The executable witness checked at the library boundary. The length
    guarantee is an interval, even when the capacity is known exactly. -/
def Implementation (c : Capped k) (r : Bool) :=
  (b : Buffer) → (inputs : List Buffer) → (args : Vector Word k) → (space : Nat) →
    { out : StreamOut b space (c.bound.eval (b.data.size + Stream.size inputs))
        (Stream.growth (some c.limit) args b.data.size (0 + Stream.bill [1] inputs)) c.depth r //
      Stream.Admitted out c.refusal }

private def widen {b : Buffer} {space grant added depth refusal : Nat}
    {grant' added' depth' refusal' : Nat} {r' : Bool}
    (out : StreamOut b space grant added depth r) (ok : Stream.Admitted out refusal)
    (steps : grant ≤ grant') (slots : added = added') (frames : depth ≤ depth')
    (full : refusal ≤ refusal') (ret : r = r') :
    { next : StreamOut b space grant' added' depth' r' // Stream.Admitted next refusal' } := by
  subst added' r'
  exact ⟨⟨out.result, out.after, out.work, out.scratch, Nat.le_trans out.paid steps, out.fits,
    out.length, ⟨out.peak.val, by have := out.peak.isLt; omega⟩, out.unchanged⟩,
    ok.full, fun h => Nat.le_trans (ok.work h) full, ok.success⟩

/-- Parameter names may differ. The slot controlling the cap must be
    identical by position, including when several words have the same type. -/
def check (c : Capped k) (returnsWord : Bool) (f : StreamFn) :
    Except String (c.Implementation returnsWord) := do
  unless f.decl.inputs.length == 1 do throw "expected a single read-only input"
  if arity : k = f.decl.params.length then
    if ret : f.decl.returnsWord = returnsWord then
      if shape : f.markers = 0 ∧ f.emits = [1] ∧ f.limit = some (c.limit.cast arity) then
        let some cert := f.admission | throw "no proof of single preallocation before edits"
        if full : cert.refusal ≤ c.refusal then
          if frames : f.depth ≤ c.depth then
            let some proof := f.bound.proveBound c.bound | throw (f.bound.boundFailure c.bound)
            return fun b inputs args space =>
              let words := args.cast arity
              let out := f.run b inputs words space
              widen out (cert.sound b inputs words space)
                (Nat.le_trans (f.plan.eval_le b inputs words.toList)
                  (Nat.le_trans (f.ceiling b inputs) (proof.sound _)))
                (by rw [shape.1, shape.2.1, shape.2.2]; rfl) frames full ret
          else throw s!"needs {1 + f.depth} frames, contract offers {1 + c.depth}"
        else throw s!"refusal needs up to {cert.refusal} steps, contract offers {c.refusal}"
      else throw "implementation does not have the declared capped growth"
    else throw "contract and implementation have different return types"
  else throw s!"expected {k} word parameters, implementation takes {f.decl.params.length}"

/-- The wrapper inserts no call. Only the advertised resource indices
    change. Its refusal proof remains usable by a second contract. -/
def publish (decl : ArrayFn) (spec : StreamContract) (c : Capped decl.params.length)
    (impl : c.Implementation decl.returnsWord) : StreamFn where
  decl := { decl with contract := some spec }
  bound := c.bound
  emits := [1]
  markers := 0
  limit := some c.limit
  depth := c.depth
  plan := .uniform c.bound
  ceiling _ _ := Nat.le_refl _
  run b inputs args space := (impl b inputs args space).val
  admission := some ⟨c.refusal, fun b inputs args space => (impl b inputs args space).property⟩

end Capped

def compileContract (fs : Table) (decl : ArrayFn) (spec : StreamContract) :
    Except String StreamFn := do
  unless (decl.array :: decl.inputs ++ decl.params).Nodup do
    throw "array and word parameter names must be distinct"
  unless decl.inputs.length == 1 do throw "a capped contract requires one read-only input"
  let some bound := decl.budget | throw "a contract requires an explicit step bound"
  let some f := fs.streams.find? (·.decl.name == spec.target)
    | throw s!"unknown stream implementation '{spec.target}'"
  let limit ← wordIndex decl spec.limit
  let depth + 1 := spec.frames | throw "a contract requires at least one frame"
  let c : Capped decl.params.length := ⟨limit, bound, depth, spec.refusal⟩
  return Capped.publish decl spec c (← c.check decl.returnsWord f)

/-- Direct calls keep the exact refund. A client of a contract may spend
    only the guaranteed refund, even when the linked code is cheaper. -/
def StreamFn.debit (f : StreamFn) (grant actual : Nat) (full : Bool) : Nat :=
  match f.decl.contract, f.admission with
  | some _, some cert => if full then min grant cert.refusal else grant
  | _, _ => actual

/-- Nested and pool calls have the same public price. Even a very loose
    refusal cap cannot debit more than the reserved grant. -/
theorem StreamFn.debit_contract (f : StreamFn) {spec : StreamContract}
    (published : f.decl.contract = some spec) {cert} (checked : f.admission = some cert)
    (grant actual : Nat) (full : Bool) :
    f.debit grant actual full = if full then min grant cert.refusal else grant := by
  simp [debit, published, checked]

theorem StreamFn.debit_full (f : StreamFn) {cert} (checked : f.admission = some cert)
    {grant actual : Nat} (bounded : actual ≤ cert.refusal) :
    f.debit grant actual true ≤ cert.refusal := by
  cases h : f.decl.contract with
  | none => simpa [debit, h] using bounded
  | some _ => rw [f.debit_contract h checked]; exact Nat.min_le_right ..

theorem StreamFn.debit_sound (f : StreamFn) (b : Buffer) (inputs : List Buffer)
    (args : Vector Word f.decl.params.length) (space : Nat) :
    let out := f.run b inputs args space
    let grant := f.plan.eval b inputs args.toList
    let debit := f.debit grant out.work out.result.isFull
    out.work ≤ debit ∧ debit ≤ grant := by
  intro out grant debit
  have paid : out.work ≤ grant := out.paid
  unfold debit StreamFn.debit
  split
  · rename_i _ cert _ _
    split
    · rename_i full
      exact ⟨Nat.le_min.mpr ⟨paid, (cert.sound b inputs args space).work full⟩, Nat.min_le_left ..⟩
    · exact ⟨paid, Nat.le_refl _⟩
  · exact ⟨Nat.le_refl _, paid⟩

end V.Borrow
