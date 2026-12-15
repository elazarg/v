import V.Preallocate
import V.VisitBound

namespace V.Borrow.Batch

/-- An upper bound on additional words. A limit constrains new writes.
    An already longer destination can still be edited without shrinking. -/
def allowance (room : Bool) (limit : Option Nat) (d m : Nat) :=
  match limit with
  | none => room.toNat * m
  | some k => min (room.toNat * m) (k - d)

private theorem advance (room : Bool) (limit : Option Nat) {d e : Nat} (m : Nat)
    (h : e ≤ d + allowance room limit d 1) :
    e + allowance room limit e m ≤ d + allowance room limit d (m + 1) := by
  cases room <;> cases limit <;> simp [allowance] at * <;> omega

/-- A certified visit may edit existing words even if its growth allowance
    is zero. All visits run inside the same allocation. -/
structure Kernel where
  room : Bool
  limit : Option Nat
  visit : Cost
  depth : Nat
  run : (b : Buffer) → Word →
    b.data.size + allowance room limit b.data.size 1 ≤ b.capacity →
    Stream.Filled b (allowance room limit b.data.size 1) (visit.eval b.data.size) depth false

namespace Kernel

variable {room : Bool} {k : Nat}

def ordinary (p : Tail k room false) (dispatch cost : Nat)
    (pass : Word → Timed (Vector Word k) cost) : Kernel where
  room := room
  limit := none
  visit := .add (.lit (1 + dispatch + cost)) p.bound
  depth := dispatch + p.depth
  run b x space := by
    have fits : room = true → b.data.size < b.capacity := by
      intro hr
      simp [allowance, hr] at space
      omega
    let input := pass x
    let sub := p.run b input.val fits
    exact ⟨.done, sub.after, 1 + dispatch + input.spent + sub.work,
      ⟨dispatch + sub.peak.val, Nat.add_lt_add_left sub.peak.isLt _⟩, sub.capacity,
      by simpa [allowance] using sub.length, Nat.add_le_add (Nat.add_le_add_left input.paid _) sub.paid⟩

/-- Charge one decision before a visit. Below the limit a child may grow
    by one. At or above it the other child can edit but cannot append. -/
def capped (limit : Nat) (below : Tail k true false) (full : Tail k false false)
    (dispatch cost : Nat) (pass : Word → Timed (Vector Word k) cost) : Kernel where
  room := true
  limit := some limit
  visit := .add (.lit (1 + (1 + dispatch + cost))) (below.bound.common full.bound).bound
  depth := dispatch + max below.depth full.depth
  run b x space := by
    let input := pass x
    have prefixPaid := Nat.add_le_add_left (Nat.add_le_add_left input.paid (1 + dispatch)) 1
    by_cases grow : b.data.size < limit
    · have fits : b.data.size < b.capacity := by simp [allowance] at space; omega
      let sub := below.run b input.val (fun _ => fits)
      have paid := Nat.le_trans sub.paid ((below.bound.common full.bound).left _)
      have len := sub.length
      exact ⟨.done, sub.after, 1 + (1 + dispatch + input.spent) + sub.work,
        ⟨dispatch + sub.peak.val, by have := sub.peak.isLt; omega⟩, sub.capacity,
        by simp [allowance] at len ⊢; omega, Nat.add_le_add prefixPaid paid⟩
    · let sub := full.run b input.val (by simp)
      have paid := Nat.le_trans sub.paid ((below.bound.common full.bound).right _)
      have len := sub.length
      exact ⟨.done, sub.after, 1 + (1 + dispatch + input.spent) + sub.work,
        ⟨dispatch + sub.peak.val, by have := sub.peak.isLt; omega⟩, sub.capacity,
        by simp [allowance] at len ⊢; omega, Nat.add_le_add prefixPaid paid⟩

private theorem visits_mono (visit : Cost) (growing : Bool) (m : Nat)
    {d e : Nat} (h : d ≤ e) :
    Stream.visits visit growing d m ≤ Stream.visits visit growing e m := by
  induction m generalizing d e with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [Stream.visits, Stream.visits]
    exact Nat.add_le_add (Cost.eval_mono visit h) (ih (Nat.add_le_add_right h _))

def workBound (visit : Cost) (grow : Bool) (cap : Option Nat) (d m : Nat) :=
  match cap with
  | none => Stream.visits visit grow d m
  | some k => Stream.cappedVisits visit d m k

private theorem stepBound (visit : Cost) (grow : Bool) (cap : Option Nat) (d e m : Nat)
    (h : e ≤ d + allowance grow cap d 1) :
    visit.eval d + workBound visit grow cap e m ≤ workBound visit grow cap d (m+1) := by
  cases cap with
  | none =>
    simp only [allowance, Nat.mul_one] at h
    exact Nat.add_le_add_left (visits_mono visit grow m h) _
  | some k =>
    apply Stream.cappedVisits_step
    cases grow <;> simp [allowance] at h <;> omega

/-- Visit the original input in order. The unvisited suffix must still fit
    both the preallocation and the grant after every change of length. -/
def scan (p : Kernel) (start : Buffer) (xs : Array Word)
    (space : start.data.size + allowance p.room p.limit start.data.size xs.size ≤ start.capacity) :
    Stream.Filled start (allowance p.room p.limit start.data.size xs.size)
      (workBound p.visit p.room p.limit start.data.size xs.size) p.depth false :=
  go start 0 0 xs.size (Nat.le_refl _) rfl (Nat.le_refl _) (Nat.le_refl _) (by simp)
where
  go (b : Buffer) (work : Nat) (peak : Fin (p.depth + 1)) (left : Nat)
      (live : left ≤ xs.size) (cap : b.capacity = start.capacity)
      (lo : start.data.size ≤ b.data.size)
      (hi : b.data.size + allowance p.room p.limit b.data.size left ≤
        start.data.size + allowance p.room p.limit start.data.size xs.size)
      (paid : work + workBound p.visit p.room p.limit b.data.size left ≤
        workBound p.visit p.room p.limit start.data.size xs.size) :
      Stream.Filled start (allowance p.room p.limit start.data.size xs.size)
        (workBound p.visit p.room p.limit start.data.size xs.size) p.depth false :=
    match left with
    | 0 => ⟨.done, b, work, peak, cap, ⟨lo, Nat.le_trans (Nat.le_add_right ..) hi⟩,
        Nat.le_trans (Nat.le_add_right ..) paid⟩
    | m + 1 => by
      have fits : b.data.size + allowance p.room p.limit b.data.size 1 ≤ b.capacity := by
        rw [cap]
        apply Nat.le_trans _ (Nat.le_trans hi space)
        cases p.room <;> cases p.limit <;> simp [allowance] <;> omega
      let x := xs[xs.size - (m + 1)]'(by omega)
      let sub := p.run b x fits
      have enough := advance p.room p.limit m sub.length.2
      have bill := stepBound p.visit p.room p.limit b.data.size sub.after.data.size m sub.length.2
      exact go sub.after (work + sub.work) (max peak sub.peak) m (by omega)
        (sub.capacity.trans cap) (Nat.le_trans lo sub.length.1) (Nat.le_trans enough hi)
        (by have := sub.paid; omega)
  termination_by structural left

/-- Exercise the same atomic reservation used by source batches with a
    standalone two-step setup charge. Refusal precedes every edit. -/
def execute (p : Kernel) (b : Buffer) (xs : List Word) (space : Nat) :
    StreamOut b space
      (2 + Stream.copyCharge b (allowance p.room p.limit b.data.size xs.length) +
       workBound p.visit p.room p.limit b.data.size xs.length)
      (allowance p.room p.limit b.data.size xs.length) p.depth false :=
  Stream.preallocate b space _ 2 _ _ (Nat.le_refl _) fun dst len free => by
    rw [← len] at free ⊢
    simpa only [List.size_toArray] using p.scan dst xs.toArray (by simpa using free)

end Kernel
end V.Borrow.Batch
