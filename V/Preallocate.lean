import V.Stream

namespace V.Borrow.Stream

/-- A kernel that runs after allocation cannot ask the allocator for more
    space. The caller pays for any copy and retains the old array on refusal. -/
structure Filled (b : Buffer) (added budget depth : Nat) (r : Bool) where
  result : Result r
  after : Buffer
  work : Nat
  peak : Fin (depth + 1)
  capacity : after.capacity = b.capacity
  length : b.data.size ≤ after.data.size ∧ after.data.size ≤ b.data.size + added
  paid : work ≤ budget

def copyCharge (b : Buffer) (added : Nat) :=
  if b.capacity < b.data.size + added then b.data.size else 0

/-- Carry an optional admission proof through budget and length rewrites.
    The subtype proof is erased from the executable traversal. -/
abbrev CheckedOut (b : Buffer) (space budget added depth : Nat) (r : Bool)
    (refusal : Option Nat) :=
  {out : StreamOut b space budget added depth r // ∀ n ∈ refusal, Admitted out n}

/-- Shared rule for a single preflight followed by an infallible traversal.
    The kernel receives the new capacity and evidence of sufficient room. -/
def preallocateChecked {depth : Nat} {r : Bool} (b : Buffer) (space added setup work grant : Nat)
    (covered : setup + copyCharge b added + work ≤ grant)
    (fill : (dst : Buffer) → dst.data.size = b.data.size →
      dst.data.size + added ≤ dst.capacity → Filled dst added work depth r) :
    CheckedOut b space grant added depth r (some setup) :=
  let need := b.data.size + added
  let cap := max b.capacity need
  let extra := if b.capacity < need then b.capacity else 0
  have short : ¬ cap + extra ≤ b.capacity + space ↔ space < required b added := by
    dsimp only [cap, extra, need, required]
    split <;> omega
  if fits : cap + extra ≤ b.capacity + space then
    let dst : Buffer := ⟨b.data, cap, Nat.le_trans b.fits (Nat.le_max_left ..)⟩
    let out := fill dst rfl (Nat.le_max_right ..)
    ⟨⟨.ok out.result, out.after, setup + copyCharge b added + out.work, extra,
      Nat.le_trans (Nat.add_le_add_left out.paid _) covered,
      by rw [out.capacity]; exact fits, out.length, out.peak, by simp [Completion.isFull]⟩,
      fun _ _ => by
        refine ⟨?_, by simp [Completion.isFull], fun _ => ⟨out.capacity, rfl⟩⟩
        simp [Completion.isFull, ← short, fits]⟩
  else
    ⟨⟨.full, b, setup, 0, by omega, by omega, by simp, 0, by simp⟩,
      fun n hn => by
        obtain rfl : setup = n := Option.some.inj hn
        refine ⟨?_, fun _ => Nat.le_refl _, by simp [Completion.isFull]⟩
        exact iff_of_true rfl (short.mp fits)⟩

/-- Prepare one frame, including on allocation refusal. Keep the public
    setup ceiling for preflight, then settle at the measured work plus
    the two fixed setup steps. The fill operation reuses that frame. -/
def preallocateFrame {initial depth : Nat} {r : Bool} (b : Buffer) (space added : Nat)
    (frame : Timed α initial) (work grant : Nat)
    (covered : initial + 2 + copyCharge b added + work ≤ grant)
    (fill : α → (dst : Buffer) → dst.data.size = b.data.size →
      dst.data.size + added ≤ dst.capacity → Filled dst added work depth r) :
    CheckedOut b space grant added depth r (some (initial + 2)) := by
  have paid := frame.paid
  let out := preallocateChecked b space added (frame.spent + 2) work grant (by omega)
    (fill frame.val)
  have ok := out.property _ rfl
  refine ⟨out.val, fun n hn => ?_⟩
  obtain rfl : initial + 2 = n := Option.some.inj hn
  exact ⟨ok.full, fun full => Nat.le_trans (ok.work full) (Nat.add_le_add_right paid 2), ok.success⟩

/-- Direct kernel execution uses only the output of the same preflight. -/
def preallocate {depth : Nat} {r : Bool} (b : Buffer) (space added setup work grant : Nat)
    (covered : setup + copyCharge b added + work ≤ grant)
    (fill : (dst : Buffer) → dst.data.size = b.data.size →
      dst.data.size + added ≤ dst.capacity → Filled dst added work depth r) :
    StreamOut b space grant added depth r :=
  (preallocateChecked b space added setup work grant covered fill).val

structure PublishedPlan (shape : Plan) where
  bound : Cost
  plan : Plan
  ceiling : ∀ b inputs, plan.eval b inputs ≤ bound.eval (b.data.size + size inputs)
  grant : ∀ b inputs words, shape.eval b inputs words ≤ plan.eval b inputs words

/-- Keep a precise internal quote for inferred declarations. An explicit
    contract is the published loan even when the implementation costs less. -/
def publishPlan (decl : ArrayFn) (estimate : Cost) (shape : Plan)
    (le : ∀ b inputs, shape.eval b inputs ≤ estimate.eval (b.data.size + size inputs)) :
    Except String (PublishedPlan shape) := do
  let bound := decl.budget.getD estimate.normalize
  let some proof := estimate.proveBound bound | throw (estimate.boundFailure bound)
  let plan := if decl.budget.isSome then Plan.uniform bound else shape
  have covers (b : Buffer) (inputs : List Buffer) :=
    Nat.le_trans (le b inputs) (proof.sound _)
  return {
    bound, plan
    ceiling b inputs := by
      unfold plan
      split
      · exact Nat.le_refl _
      · exact covers b inputs
    grant b inputs words := by
      unfold plan
      split
      · exact Nat.le_trans (shape.eval_le b inputs words) (covers b inputs)
      · exact Nat.le_refl _
  }

def publish (decl : ArrayFn) (estimate : Cost) (shape : Plan)
    (le : ∀ b inputs, shape.eval b inputs ≤ estimate.eval (b.data.size + size inputs))
    (emits : List Nat) (depth : Nat) (limit : Option (Fin decl.params.length))
    (refusal : Option Nat)
    (run : (b : Buffer) → (inputs : List Buffer) → (args : Vector Word decl.params.length) →
      (space grant : Nat) → shape.eval b inputs args.toList ≤ grant →
        CheckedOut b space grant (growth limit args b.data.size (bill emits inputs)) depth
          decl.returnsWord refusal) :
    Except String StreamFn := do
  let pub ← publishPlan decl estimate shape le
  let checked (b : Buffer) (inputs : List Buffer) (args : Vector Word decl.params.length)
      (space : Nat) : CheckedOut b space (pub.plan.eval b inputs args.toList)
        (growth limit args b.data.size (0 + bill emits inputs)) depth decl.returnsWord refusal := by
    rw [Nat.zero_add]
    exact run b inputs args space _ (pub.grant b inputs args.toList)
  return {
    decl, bound := pub.bound, plan := pub.plan, limit, emits, markers := 0, depth
    ceiling := pub.ceiling
    run b inputs args space := (checked b inputs args space).val
    admission := refusal.attach.map fun n =>
      ⟨n.val, fun b inputs args space => (checked b inputs args space).property _ n.property⟩
  }

end V.Borrow.Stream
