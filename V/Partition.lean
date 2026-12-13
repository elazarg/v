import V.Borrow

namespace V.Borrow

/-- The cut describes a true prefix followed by a false suffix. -/
def IsPartition {n : Nat} (test : Fin n → Bool) (cut : Nat) : Prop :=
  ∀ i, test i = true ↔ i.val < cut

private def midpoint (lo hi : Nat) : Nat := lo + (hi - lo) / 2

private theorem midpoint_lt {lo hi : Nat} (h : lo < hi) : midpoint lo hi < hi := by
  unfold midpoint
  omega

private def search {n : Nat} (test : Fin n → Bool) :
    (fuel lo hi : Nat) → hi ≤ n → Nat × Nat
  | 0, lo, _, _ => (lo, 0)
  | fuel + 1, lo, hi, upper =>
    if nonempty : lo < hi then
      let mid := midpoint lo hi
      let i : Fin n := ⟨mid, Nat.lt_of_lt_of_le (midpoint_lt nonempty) upper⟩
      let (index, probes) :=
        if test i then search test fuel (mid + 1) hi upper
        else search test fuel lo mid (Nat.le_of_lt i.isLt)
      (index, probes + 1)
    else (lo, 0)

private theorem search_bounded {n : Nat} (test : Fin n → Bool)
    (fuel lo hi : Nat) (ordered : lo ≤ hi) (upper : hi ≤ n) :
    let out := search test fuel lo hi upper
    (lo ≤ out.1 ∧ out.1 ≤ hi) ∧ out.2 ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero => exact ⟨⟨Nat.le_refl _, ordered⟩, Nat.le_refl _⟩
  | succ fuel ih =>
    rw [search]
    split
    · rename_i nonempty
      have low : lo ≤ midpoint lo hi := by unfold midpoint; omega
      have high := midpoint_lt nonempty
      dsimp only
      split
      · obtain ⟨⟨a, b⟩, c⟩ := ih (midpoint lo hi + 1) hi (by omega) upper
        exact ⟨⟨by omega, b⟩, Nat.succ_le_succ c⟩
      · obtain ⟨⟨a, b⟩, c⟩ := ih lo (midpoint lo hi) low (by omega)
        exact ⟨⟨a, by omega⟩, Nat.succ_le_succ c⟩
    · exact ⟨⟨Nat.le_refl _, ordered⟩, Nat.zero_le _⟩

private theorem search_correct {n : Nat} (test : Fin n → Bool) (cut : Nat)
    (spec : IsPartition test cut) (fuel lo hi : Nat) (upper : hi ≤ n)
    (lowCut : lo ≤ cut) (cutHi : cut ≤ hi) (width : hi - lo < 2 ^ fuel) :
    (search test fuel lo hi upper).1 = cut := by
  induction fuel generalizing lo hi with
  | zero =>
    simp [search] at *
    omega
  | succ fuel ih =>
    rw [search]
    split
    · rename_i nonempty
      have low : lo ≤ midpoint lo hi := by unfold midpoint; omega
      have high := midpoint_lt nonempty
      have width' : hi - lo < 2 ^ fuel * 2 := by simpa only [Nat.pow_succ] using width
      dsimp only
      split
      · rename_i hit
        have below := (spec _).mp hit
        change midpoint lo hi < cut at below
        exact ih (midpoint lo hi + 1) hi upper (by omega) cutHi (by unfold midpoint; omega)
      · rename_i miss
        have above : ¬ midpoint lo hi < cut := by
          intro h
          exact miss ((spec _).mpr h)
        exact ih lo (midpoint lo hi) (by omega) lowCut (by omega) (by unfold midpoint; omega)
    · rename_i empty
      change lo = cut
      omega

structure PartitionResult {n : Nat} (test : Fin n → Bool) where
  index : Nat
  probes : Nat
  within : index ≤ n
  paid : probes ≤ n.log2 + 1
  correct : ∀ cut, cut ≤ n → IsPartition test cut → index = cut

/-- Probe the midpoint of a half-open interval and discard half each time. -/
def partitionPoint {n : Nat} (test : Fin n → Bool) : PartitionResult test :=
  let out := search test (n.log2 + 1) 0 n (Nat.le_refl _)
  have bounded := search_bounded test (n.log2 + 1) 0 n (Nat.zero_le _) (Nat.le_refl _)
  ⟨out.1, out.2, bounded.1.2, bounded.2, fun cut upper spec =>
    search_correct test cut spec (n.log2 + 1) 0 n (Nat.le_refl _) (Nat.zero_le _) upper
      (by simpa only [Nat.sub_zero] using Nat.lt_log2_self (n := n))⟩

/-- Store the first false index modulo the word radix. The search charges one
setup step, one step plus the predicate cost per probe, and one store step. -/
def Tail.partition {k : Nat} {room r : Bool} (dest : Fin k) (pred : Digit k → Word)
    (cost : Nat) (rest : Tail k room r) : Tail k room r where
  bound := .add (.add (.lit 2) (.mul (.lit (cost + 1)) (.bits 0))) rest.bound
  depth := rest.depth
  run b args spare :=
    let cut := partitionPoint fun i : Fin b.data.size => (pred ⟨b.data[i], args⟩).val != 0
    let index : Word := ⟨cut.index % radix, Nat.mod_lt _ (by decide)⟩
    let out := rest.run b (args.set dest.val index dest.isLt) spare
    have searchPaid := Nat.mul_le_mul_left (cost + 1) cut.paid
    ⟨out.result, out.after, 2 + (cost + 1) * cut.probes + out.work,
      Nat.add_le_add (Nat.add_le_add_left searchPaid 2) out.paid,
      out.capacity, out.length, out.peak⟩

end V.Borrow
