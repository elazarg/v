import V.Descent
import V.Partition

/- The recursive interpreter and its two local obligations are independent
   of array layout. Each adapter proves its own progress and price before
   comparing with the existing interpreter. -/
namespace V.Borrow.Traversal

/-- A missing transition finishes for free. A final charged step may
    enter a state of width zero, for example a break from a tree walk. -/
abbrev Step (σ : Type) := σ → Option (σ × Nat)

variable {σ : Type}

/-- The measure is proof-only. In particular, executing a tree descent
    does not require dividing the length by the current position. -/
def run (step : Step σ) (s : σ) (work : Nat) : Nat → σ × Nat
  | 0 => (s, work)
  | left + 1 =>
    match step s with
    | none => (s, work)
    | some (next, charge) => run step next (work + charge) left

def Valid (step : Step σ) (width : σ → Nat) (rate : Nat) : Prop :=
  ∀ s, match step s with
  | none => width s = 0
  | some (next, charge) => 0 < width s ∧ 2 * width next ≤ width s ∧ charge ≤ rate

theorem terminal {step : Step σ} {width : σ → Nat} {rate : Nat}
    (ok : Valid step width rate) (s : σ) : width s = 0 ↔ step s = none := by
  have h := ok s
  cases eq : step s with
  | none => simp [eq] at h; simp [h]
  | some pair =>
    obtain ⟨t, c⟩ := pair
    simp only [eq] at h
    simp [Nat.ne_of_gt h.1]

theorem complete {step : Step σ} {width : σ → Nat} {rate : Nat}
    (ok : Valid step width rate) (s : σ) (work left : Nat) (small : width s < 2 ^ left) :
    width (run step s work left).1 = 0 ∧ (run step s work left).2 ≤ work + rate * left := by
  induction left generalizing s work with
  | zero => simp [run] at *; omega
  | succ left ih =>
    have h := ok s
    rw [Nat.pow_succ] at small
    rw [run, Nat.mul_succ]
    cases eq : step s with
    | none => simp only [eq] at h; exact ⟨h, Nat.le_add_right ..⟩
    | some pair =>
      obtain ⟨next, charge⟩ := pair
      simp only [eq] at h
      obtain ⟨done, paid⟩ := ih next (work + charge) (by omega)
      exact ⟨done, by dsimp only; omega⟩

theorem preserve {step : Step σ} (inv : σ → Prop)
    (keep : ∀ s t c, inv s → step s = some (t, c) → inv t)
    (s : σ) (work left : Nat) (init : inv s) : inv (run step s work left).1 := by
  induction left generalizing s work with
  | zero => exact init
  | succ left ih =>
    rw [run]
    split
    · exact init
    · exact ih _ _ (keep _ _ _ init ‹_›)

namespace Tree
open Indexed

variable {dir : Direction} {k n : Nat}

abbrev Cursor (k n : Nat) := Option (Fin n) × State k n

/-- For descent, use the number of whole copies of the one-based index
    that fit in the length. Doubling the index at least halves that number. -/
def width (dir : Direction) : Cursor k n → Nat
  | (none, _) => 0
  | (some i, _) => match dir with
    | .up => i.val + 1
    | .down => n / (i.val + 1)

def step (body : Indexed.Walk dir k) : Step (Cursor k n)
  | (none, _) => none
  | (some i, s) =>
    let out := (body.run i s).val
    some ((out.next.map Subtype.val, out.state), out.work)

theorem halves {i : Fin n} (j : Successor dir i) (s t : State k n) :
    2 * width dir (some j.val, t) ≤ width dir (some i, s) := by
  have edge := j.property
  cases dir with
  | up => exact edge
  | down =>
    change 2 * i.val + 1 ≤ j.val.val at edge
    simp only [width]
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm 2, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (show 2 * (i.val + 1) ≤ j.val.val + 1 by omega))
      (Nat.div_mul_le_self ..)

theorem valid (body : Indexed.Walk dir k) :
    Valid (step (n := n) body) (width dir) body.cost := by
  rintro ⟨_ | i, s⟩
  · rfl
  · refine ⟨?_, ?_, (body.run i s).property⟩
    · cases dir with
      | up => exact Nat.succ_pos _
      | down => exact Nat.div_pos i.isLt (Nat.succ_pos _)
    cases (body.run i s).val.next with
    | none => simp [width]
    | some j => exact halves j _ _

def start (dir : Direction) (s : State k n) : Cursor k n :=
  (if h : 0 < n then some (dir.start h) else none, s)

def scan (body : Indexed.Walk dir k) (s : State k n) : State k n × Nat :=
  let out := run (step body) (start dir s) 2 (n.log2 + 1)
  (out.1.2, out.2)

theorem paid (body : Indexed.Walk dir k) (s : State k n) :
    (scan body s).2 ≤ 2 + body.cost * (n.log2 + 1) := by
  have w : width dir (start dir s) = n := by
    unfold start
    split
    · cases dir <;> simp [width, Direction.start] <;> omega
    · simp [width]; omega
  exact (complete (valid body) (start dir s) 2 _ (by rw [w]; exact Nat.lt_log2_self)).2

private theorem stopped (body : Indexed.Walk dir k) (s : State k n) (work left : Nat) :
    run (step body) (none, s) work left = ((none, s), work) := by
  cases left <;> rfl

private theorem same_go (body : Indexed.Walk dir k) (i : Fin n) (s : State k n)
    (work left : Nat) (h : dir.Remaining i left) :
    run (step body) (some i, s) work left =
      ((none, (body.go i s work left h).1), (body.go i s work left h).2) := by
  induction left generalizing i s work with
  | zero => exact False.elim (Direction.live h)
  | succ left ih =>
    rw [run, Indexed.Walk.go]
    simp only [step]
    split
    · simp [*, stopped]
    · simp [*]; exact ih ..

theorem same (body : Indexed.Walk dir k) (s : State k n) :
    scan body s = body.scan s := by
  unfold scan Indexed.Walk.scan start
  split
  · rename_i h
    rw [same_go _ _ _ _ _ (dir.initial h)]
  · rfl

theorem scans_eq : @scan = @Indexed.Walk.scan := by
  funext dir k n body s
  exact same body s

end Tree

namespace Search

variable {n : Nat}

/-- Both endpoints may equal n. They belong to the space of cuts,
    while the predicate accepts only initialized array indices. -/
abbrev Range (n : Nat) := Fin (n + 1) × Fin (n + 1)

def width (s : Range n) := s.2.val - s.1.val

def step (test : Fin n → Bool) : Step (Range n)
  | (lo, hi) =>
    if h : lo.val < hi.val then
      let mid := lo.val + (hi.val - lo.val) / 2
      have inside : mid < n := by unfold mid; omega
      if test ⟨mid, inside⟩ then some ((⟨mid + 1, by omega⟩, hi), 1)
      else some ((lo, ⟨mid, by omega⟩), 1)
    else none

theorem valid (test : Fin n → Bool) : Valid (step test) width 1 := by
  rintro ⟨lo, hi⟩
  by_cases h : lo.val < hi.val
  · let i : Fin n := ⟨lo.val + (hi.val - lo.val) / 2, by omega⟩
    by_cases hit : test i <;> unfold i at hit <;> simp [step, h, hit, width] <;> omega
  · simp [step, h, width]; omega

def contains (cut : Nat) (s : Range n) : Prop := s.1.val ≤ cut ∧ cut ≤ s.2.val

theorem keep {test : Fin n → Bool} {cut : Nat} (spec : IsPartition test cut) :
    ∀ s t c, contains cut s → step test s = some (t, c) → contains cut t := by
  rintro ⟨lo, hi⟩ t c h
  simp only [step, contains] at *
  split
  · split
    · rename_i hit
      have below := (spec _).mp hit
      simp only [Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩
      dsimp only at *
      omega
    · rename_i miss
      rw [spec] at miss
      simp only [Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩
      dsimp only at *
      omega
  · simp

def find (test : Fin n → Bool) : PartitionResult test :=
  let initial : Range n := (⟨0, by omega⟩, ⟨n, by omega⟩)
  let out := run (step test) initial 0 (n.log2 + 1)
  have ok := complete (valid test) initial 0 (n.log2 + 1)
    (by simpa [width, initial] using Nat.lt_log2_self (n := n))
  ⟨out.1.1.val, out.2, Nat.le_of_lt_succ out.1.1.isLt,
    by simpa using ok.2, fun cut upper spec => by
      have inv : contains cut out.1 :=
        preserve (contains cut) (keep spec) initial 0 _ ⟨Nat.zero_le _, upper⟩
      have done : width out.1 = 0 := ok.1
      unfold width at done
      unfold contains at inv
      omega⟩

/-- Compare with any reference search implementing the two equations
    below. The existing search is private, so match it at its public entry. -/
private theorem compare (test : Fin n → Bool)
    (ref : Nat → Nat → (hi : Nat) → hi ≤ n → Nat × Nat)
    (empty : ∀ lo hi h, ref 0 lo hi h = (lo, 0))
    (probe : ∀ fuel lo hi h, ref (fuel + 1) lo hi h =
      if nonempty : lo < hi then
        let mid := lo + (hi - lo) / 2
        let result :=
          if test ⟨mid, by unfold mid; omega⟩ then ref fuel (mid + 1) hi h
          else ref fuel lo mid (by unfold mid; omega)
        (result.1, result.2 + 1)
      else (lo, 0))
    (fuel : Nat) (lo hi : Fin (n + 1)) (work : Nat) :
    let out := run (step test) (lo, hi) work fuel
    (out.1.1.val, out.2) =
      ((ref fuel lo.val hi.val (Nat.le_of_lt_succ hi.isLt)).1,
        work + (ref fuel lo.val hi.val (Nat.le_of_lt_succ hi.isLt)).2) := by
  induction fuel generalizing lo hi work with
  | zero => simp [run, empty]
  | succ fuel ih =>
    rw [run, probe]
    by_cases h : lo.val < hi.val
    · let i : Fin n := ⟨lo.val + (hi.val - lo.val) / 2, by omega⟩
      by_cases hit : test i <;> unfold i at hit <;>
        simp only [step, h, hit, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
      · rw [ih]; simp [Nat.add_assoc, Nat.add_comm 1]
      · rw [ih]; simp [Nat.add_assoc, Nat.add_comm 1]
    · simp [h, step]

/-- Even on inputs without a true prefix, the two algorithms have
    identical behavior. Only the interpretation as a cut needs IsPartition. -/
theorem same (test : Fin n → Bool) :
    ((find test).index, (find test).probes) =
      ((partitionPoint test).index, (partitionPoint test).probes) := by
  rw [← Nat.zero_add (partitionPoint test).probes]
  unfold find partitionPoint
  dsimp only
  apply compare test
  · intros; rfl
  · intros; rfl

theorem finds_eq : @find = @partitionPoint := by
  funext n test
  have eq := same test
  cases h1 : find test <;> cases h2 : partitionPoint test
  simp [h1, h2] at eq
  obtain ⟨rfl, rfl⟩ := eq
  rfl

end Search

section Composition

variable {k : Nat} {room r : Bool}

def tree {dir : Indexed.Direction} (body : Indexed.Walk dir k) (rest : Tail k room r) :
    Tail k room r :=
  Tail.withIndices (.add (.lit 2) (.mul (.lit body.cost) (.bits 0)))
    (Tree.scan body) (Tree.paid body) rest

theorem descend (body : Indexed.Descent k) (rest : Tail k room r) :
    tree body rest = Tail.descend body rest := by
  unfold tree
  simp only [Tree.scans_eq]
  rfl

theorem ascend (body : Indexed.Ascent k) (rest : Tail k room r) :
    tree body rest = Tail.ascend body rest := by
  unfold tree
  simp only [Tree.scans_eq]
  rfl

/-- Partition needs no special continuation rule. Even the original search
    can be installed as an indexed pass, with the same published price. -/
def partitionUsing (find : {n : Nat} → (test : Fin n → Bool) → PartitionResult test)
    (dest : Fin k) (pred : Digit k → Word) (cost : Nat) (rest : Tail k room r) :
    Tail k room r :=
  Tail.withIndices (.add (.lit 2) (.mul (.lit (cost + 1)) (.bits 0)))
    (fun {n} s =>
      let cut := find fun i : Fin n => (pred ⟨s.data[i], s.vars⟩).val != 0
      let index : Word := ⟨cut.index % radix, Nat.mod_lt _ (by decide)⟩
      (⟨s.data, s.vars.set dest.val index dest.isLt⟩, 2 + (cost + 1) * cut.probes))
    (fun {n} s => Nat.add_le_add_left (Nat.mul_le_mul_left (cost + 1)
      (find fun i : Fin n => (pred ⟨s.data[i], s.vars⟩).val != 0).paid) 2)
    rest

/-- Snapshot of the previous continuation rule in V/Partition.lean. -/
private def previousPartition {k : Nat} {room r : Bool} (dest : Fin k) (pred : Digit k → Word)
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

theorem original_partition (dest : Fin k) (pred : Digit k → Word) (cost : Nat)
    (rest : Tail k room r) :
    previousPartition dest pred cost rest = Tail.partition dest pred cost rest := rfl

theorem partition_same (dest : Fin k) (pred : Digit k → Word) (cost : Nat)
    (rest : Tail k room r) :
    partitionUsing Search.find dest pred cost rest = Tail.partition dest pred cost rest := by
  rw [Search.finds_eq]
  rfl

end Composition

/- Controls for the two independent obligations. Advancing one slot can
   miss the logarithmic bound. Even a one-element search can cost a probe. -/
example : ¬Valid (fun i => some (i + 1, 1)) (fun i => 6 / (i + 1)) 1 := by
  intro ok
  have bad : 2 * 2 ≤ 3 := (ok 1).2.1
  omega

example : ¬Valid (Search.step (n := 1) (fun _ => false)) Search.width 0 := by
  intro ok
  have bad : 1 ≤ 0 := (ok (0, 1)).2.2
  omega

end V.Borrow.Traversal
