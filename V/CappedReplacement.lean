import V.Substitution

namespace V.Borrow.Capped

/-- Evidence about the actual stream a library publishes. Parameter and
    private implementation names do not enter the receipt. -/
structure Published (f : StreamFn) where
  spec : StreamContract
  published : f.decl.contract = some spec
  single : f.decl.inputs.length = 1
  limit : Fin f.decl.params.length
  capped : f.limit = some limit
  markers : f.markers = 0
  emits : f.emits = [1]
  cert : Stream.Admission f.decl f.plan f.limit f.markers f.emits f.depth f.run
  checked : f.admission = some cert
  uniform : ∀ b inputs words, f.plan.eval b inputs words =
    f.bound.eval (b.data.size + Stream.size inputs)

/-- The published prices agree at every length, even if the two libraries
    express their bounds in different orders. -/
structure Replacement (f g : StreamFn) where
  before : Published f
  after : Published g
  name : f.decl.name = g.decl.name
  arity : f.decl.params.length = g.decl.params.length
  result : f.decl.returnsWord = g.decl.returnsWord
  cap : before.limit.cast arity = after.limit
  frames : f.depth = g.depth
  refusal : before.cert.refusal = after.cert.refusal
  samePrice : ∀ n, f.bound.eval n = g.bound.eval n

namespace Replacement

variable {f g : StreamFn}

/-- Compare the actual calls on the same arguments, including refusal.
    Neither the resulting elements nor a returned word are in the receipt. -/
theorem sameReceipt (p : Replacement f g) (dst src : Buffer)
    (args : Vector Word f.decl.params.length) (space : Nat) :
    observe f dst src args space = observe g dst src (args.cast p.arity) space := by
  rw [observe_eq_of_published f p.before.published p.before.checked p.before.capped
        p.before.markers p.before.emits p.before.uniform,
      observe_eq_of_published g p.after.published p.after.checked p.after.capped
        p.after.markers p.after.emits p.after.uniform]
  simp only [predict, p.samePrice, p.frames, p.refusal, ← p.cap]
  rfl

theorem portable (p : Replacement f g) (dst src : Buffer)
    (args : Vector Word f.decl.params.length) (space : Nat) (accept : Receipt → Prop)
    (valid : accept (observe f dst src args space)) :
    accept (observe g dst src (args.cast p.arity) space) := by
  rw [← p.sameReceipt]
  exact valid

private def verify (p : Prop) [Decidable p] (err : String) : Except String (PLift p) :=
  if ok : p then .ok ⟨ok⟩ else .error err

private def priceEq (a b : Cost) : Option (PLift (∀ n, a.eval n = b.eval n)) :=
  if same : a.le b && b.le a then
    let ⟨ab, ba⟩ := Bool.and_eq_true_iff.mp same
    some ⟨fun n => Nat.le_antisymm (Cost.le_sound ab n) (Cost.le_sound ba n)⟩
  else none

private def provide (f : StreamFn) (side : String) : Except String (Published f) := do
  match published : f.decl.contract, checked : f.admission, capped : f.limit with
  | none, _, _ => throw s!"{side} needs a published stream contract"
  | _, none, _ => throw s!"{side} needs single preallocation"
  | _, _, none => throw s!"{side} needs capped growth"
  | some spec, some cert, some limit =>
    let ⟨single⟩ ← verify (f.decl.inputs.length = 1) s!"{side} needs a single read-only input"
    let ⟨shape⟩ ← verify (f.markers = 0 ∧ f.emits = [1]) s!"{side} needs capped growth"
    let err := s!"{side} needs a uniform plan at the published price"
    match plan : f.plan with
    | .uniform bound =>
      let some ⟨same⟩ := priceEq bound f.bound | throw err
      return ⟨spec, published, single, limit, capped, shape.1, shape.2, cert, checked,
        fun b inputs words => by rw [plan]; exact same _⟩
    | _ => throw err

/-- The public price determines both the grant and the refund. A one-way
    bound would let a replacement change the caller's receipt. -/
def check (f g : StreamFn) : Except String (Replacement f g) := do
  let ⟨name⟩ ← verify (f.decl.name = g.decl.name) "different function names"
  let a ← provide f "reference"
  let b ← provide g "candidate"
  let ⟨arity⟩ ← verify (f.decl.params.length = g.decl.params.length)
    s!"expected {f.decl.params.length} word parameters, found {g.decl.params.length}"
  let ⟨result⟩ ← verify (f.decl.returnsWord = g.decl.returnsWord)
    "different return types in the published contract"
  let ⟨cap⟩ ← verify (a.limit.cast arity = b.limit)
    "different cap parameter in the published contract"
  let ⟨frames⟩ ← verify (f.depth = g.depth) "different frames in the published contract"
  let ⟨refusal⟩ ← verify (a.cert.refusal = b.cert.refusal)
    "different refusal steps in the published contract"
  let some ⟨same⟩ := priceEq f.bound g.bound
    | throw s!"different steps in the published contract: expected {f.bound.pretty}, found {g.bound.pretty}"
  return ⟨a, b, name, arity, result, cap, frames, refusal, same⟩

end Replacement
end V.Borrow.Capped
