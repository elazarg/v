import V.BatchKernel

namespace V.Borrow

/-- A spare slot discharges the child's only fallible operation. The child
    may consume the slot and cannot change the allocation or need scratch. -/
def Program.prepared (p : Program k false) : Tail k true false where
  bound := p.spareBound
  depth := p.depth
  run b args hasRoom :=
    let out := p.run b args 0
    have ok := p.spare b args 0 (hasRoom rfl)
    match h : out.result with
    | .ok result => ⟨result, out.after, out.work, p.sparePaid b args 0 (hasRoom rfl), ok.2.1, out.length, out.peak⟩
    | .full => by
      have full : out.result.isFull = false := ok.1
      simp [h, Completion.isFull] at full

namespace Batch

variable {room : Bool} {k : Nat}

private theorem visits_le (visit : Cost) (growing : Bool) (m d n : Nat)
    (h : d + m ≤ n) : Stream.visits visit growing d m ≤ m * visit.eval n := by
  induction m generalizing d with
  | zero => simp [Stream.visits]
  | succ m ih =>
    have room : growing.toNat ≤ 1 := by cases growing <;> decide
    have first := Cost.eval_mono visit (show d ≤ n by omega)
    have rest := ih (d + growing.toNat) (by omega)
    rw [Stream.visits, Nat.succ_mul, Nat.add_comm (m * visit.eval n)]
    exact Nat.add_le_add first rest

private def source (inputs : List Buffer) := (inputs.headD Buffer.empty).data

private theorem source_size (inputs : List Buffer) :
    (source inputs).size ≤ Stream.size inputs := by
  cases inputs <;> simp [source, Stream.size, Buffer.empty]

private theorem source_bill (inputs : List Buffer) (rate : Nat) :
    Stream.bill [rate] inputs = rate * (source inputs).size := by
  cases inputs <;> simp [source, Stream.bill, Buffer.empty]

private def ceiling (base : Nat) (visit : Cost) :=
  Cost.add (.lit base) (.add .param (.mul .param visit))

private theorem batchCeiling (base : Nat) (room : Bool) (visit : Cost)
    (b : Buffer) (inputs : List Buffer) :
    (Stream.Plan.batch base room visit).eval b inputs ≤
      (ceiling base visit).eval (b.data.size + Stream.size inputs) := by
    let m := (source inputs).size
    let n := b.data.size + Stream.size inputs
    have small : b.data.size + m ≤ n := Nat.add_le_add_left (source_size inputs) _
    have visits := visits_le visit room m b.data.size n small
    have times := Nat.mul_le_mul_right (visit.eval n) (show m ≤ n by omega)
    change base + (if b.capacity < b.data.size + room.toNat * m then b.data.size else 0) +
      Stream.visits visit room b.data.size m ≤ base + (n + n * visit.eval n)
    split <;> omega

/-- Reserve the entire possible growth before the first write. A fixed
    helper needs no spare slots. A growing helper gets one per visit. -/
def make (decl : ArrayFn)
    (p : Tail k room false) (initial : Nat)
    (init : Vector Word decl.params.length → Timed (Vector Word m) initial)
    (dispatch cost : Nat)
    (prepare : Vector Word decl.params.length → Vector Word m → Word → Timed (Vector Word k) cost) :
    Except String StreamFn := do
  let visit := Cost.add (.lit (1 + dispatch + cost)) p.bound
  let batch := Stream.Plan.batch (initial + 2) room visit
  Stream.publish { decl with returnsWord := false } (ceiling (initial + 2) visit) batch
    (batchCeiling (initial + 2) room visit) [room.toNat] (dispatch + p.depth) none (some (initial + 2))
    fun b inputs args space grant covered => by
      rw [source_bill, Stream.growth]
      let xs := source inputs
      let work := Stream.visits visit room b.data.size xs.size
      refine Stream.preallocateFrame b space (room.toNat * xs.size) (init args) work grant
        ?_ (fun frame dst len free => ?_)
      · simpa [batch, Stream.Plan.eval, Stream.copyCharge, work, xs, source] using covered
      · let kernel := Kernel.ordinary p dispatch cost (prepare args frame)
        let out := kernel.scan dst xs free
        exact ⟨.done, out.after, out.work, out.peak, out.capacity, out.length,
          by unfold work; rw [← len]; exact out.paid⟩

/-- If neither branch can append, preserve that stronger guarantee.
    The final argument carries the length limit and is private to the test. -/
def chooseFixed (below full : Tail k false false) : Tail (k + 1) false false where
  bound := .add (.lit 1) (below.bound.common full.bound).bound
  depth := max below.depth full.depth
  run b args _ := by
    by_cases h : b.data.size < args.back.val
    · let sub := below.run b args.pop (by simp)
      exact ⟨.done, sub.after, 1 + sub.work,
        Nat.add_le_add_left (Nat.le_trans sub.paid ((below.bound.common full.bound).left _)) _,
        sub.capacity, sub.length, ⟨sub.peak.val, by have := sub.peak.isLt; omega⟩⟩
    · let sub := full.run b args.pop (by simp)
      exact ⟨.done, sub.after, 1 + sub.work,
        Nat.add_le_add_left (Nat.le_trans sub.paid ((below.bound.common full.bound).right _)) _,
        sub.capacity, sub.length, ⟨sub.peak.val, by have := sub.peak.isLt; omega⟩⟩

/-- A visit policy is independent of the traversal. It receives room for
    at most one extra word, and only below its stable limit. -/
structure Policy (n m : Nat) where
  index : Fin n
  price : Cost
  depth : Nat
  run : (args : Vector Word n) → Vector Word m → (b : Buffer) → Word →
    let added := allowance true (some (args.get index).val) b.data.size 1
    b.data.size + added ≤ b.capacity →
      Stream.Filled b added (price.eval b.data.size) depth false

def Policy.kernel (p : Policy n m) (args : Vector Word n) (frame : Vector Word m) : Kernel where
  room := true
  limit := some (args.get p.index).val
  visit := p.price
  depth := p.depth
  run := p.run args frame

def Policy.branches (index : Fin n) (below : Tail k true false) (full : Tail k false false)
    (prepare : Vector Word m → Word → Vector Word k) : Policy n m where
  index
  price := Cost.add (.lit 2) (below.bound.common full.bound).bound
  depth := max below.depth full.depth
  run args frame b x space := by
    let step := (Kernel.capped (args.get index).val below full 0 0
      (fun w => .full (prepare frame w) 0)).run b x space
    exact ⟨.done, step.after, step.work, ⟨step.peak.val, by simpa [Kernel.capped] using step.peak.isLt⟩,
      step.capacity, step.length, step.paid⟩

/-- Both local branches and separately compiled visits use the same
    preallocation, growth proof, and traversal price. -/
def makeCapped (decl : ArrayFn)
    (policy : Policy decl.params.length m) (initial : Nat)
    (init : Vector Word decl.params.length → Timed (Vector Word m) initial) : Except String StreamFn := do
  let index := policy.index
  let base := initial + 2
  let visit := policy.price
  let plan := Stream.Plan.capped base index.val visit
  have le (b : Buffer) (inputs : List Buffer) :
      plan.eval b inputs ≤ (ceiling base visit).eval (b.data.size + Stream.size inputs) := by
    simpa [plan, Stream.Plan.eval, Stream.cappedCost] using batchCeiling base true visit b inputs
  Stream.publish { decl with returnsWord := false } (ceiling base visit) plan le [1]
    policy.depth (some index) (some base)
    fun b inputs args space grant covered => by
      have key : args.toList[index.val]? = some (args.get index) := by
        rw [List.getElem?_eq_getElem (by simp)]
        simp; rfl
      let limit := (args.get index).val
      let xs := source inputs
      let added := min xs.size (limit - b.data.size)
      let work := Stream.cappedVisits visit b.data.size xs.size limit
      rw [source_bill, Nat.one_mul, Stream.growth]
      refine Stream.preallocateFrame b space added (init args) work grant ?_ (fun frame dst len free => ?_)
      · simpa only [plan, Stream.Plan.eval, key, Stream.cappedCost, Stream.copyCharge,
          added, work, limit, xs, source] using covered
      · let kernel := policy.kernel args frame
        unfold added at free ⊢
        unfold work
        rw [← len] at free ⊢
        let out := kernel.scan dst xs (by simpa [allowance, kernel, Policy.kernel, limit, index] using free)
        exact ⟨.done, out.after, out.work, out.peak, out.capacity,
          by simpa [allowance, kernel, Policy.kernel, limit, index] using out.length, out.paid⟩

end Batch
end V.Borrow
