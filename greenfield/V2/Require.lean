import V2.Profile

/-!
# The least storage that guarantees a result

Within a row the steps, frames and outputs are constant. If those pass,
the failures form a prefix ending just before the cell peak. Otherwise
the whole row fails. The last failing size determines the answer even
if adding storage can make a previously affordable run too expensive.
-/
namespace V2.Profile
open Store Verify

private def works (g : Goal) (r : Row) :=
  decide (r.charge.steps.peak ≤ g.steps ∧ r.charge.frames.peak ≤ g.frames) &&
    g.accepts (r.outputs.map Buffer.ofList)

def Row.need (g : Goal) (r : Row) : Option Nat :=
  if r.gap == some 0 then some 0 else
  if works g r then
    let k := r.charge.cells.peak
    if k ≤ r.start then some 0 else
      some (min k ((r.gap.map (r.start + ·)).getD k))
  else r.gap.map (r.start + ·)

def required (g : Goal) : List Row → Option Nat
  | [] => some 0
  | r :: rs => do return max (← r.need g) (← required g rs)

private def meets (x : Option Nat) (n : Nat) : Prop := ∃ k, x = some k ∧ k ≤ n

private theorem row_iff (g : Goal) (r : Row) (n : Nat) :
    meets (r.need g) n ↔
      ∀ t ≥ n, r.contains t → works g r = true ∧ r.charge.cells.peak ≤ t := by
  let m := max n r.start
  have first :
      (∀ t ≥ n, r.contains t → works g r = true ∧ r.charge.cells.peak ≤ t) ↔
      (r.contains m → works g r = true ∧ r.charge.cells.peak ≤ m) := by
    refine ⟨fun h => h m (Nat.le_max_left ..), ?_⟩
    intro h t le inside
    have lt : m ≤ t := Nat.max_le.mpr ⟨le,inside.1⟩
    obtain ⟨ok,enough⟩ := h ⟨Nat.le_max_right ..,fun k eq =>
      Nat.lt_of_le_of_lt lt (inside.2 k eq)⟩
    exact ⟨ok,Nat.le_trans enough lt⟩
  rw [first]
  cases gap : r.gap <;> cases ok : works g r <;>
    simp [Row.need, meets, gap, Row.contains, m, ok] <;>
    (repeat' split) <;> (try simp) <;> try omega

private theorem required_iff (g : Goal) (rs : List Row) (n : Nat) :
    meets (required g rs) n ↔ ∀ r ∈ rs, ∀ t ≥ n, r.contains t →
      works g r = true ∧ r.charge.cells.peak ≤ t := by
  induction rs with
  | nil => simp [meets,required]
  | cons r rs ih =>
    have both : meets (required g (r :: rs)) n ↔ meets (r.need g) n ∧ meets (required g rs) n := by
      cases a : r.need g <;> cases b : required g rs <;> simp [required,meets,a,b,Nat.max_le]
    rw [both, ih, row_iff]
    simp

private theorem accepts (g : Goal) (bs : List Buffer) :
    g.accepts ((bs.map Buffer.data).map Buffer.ofList) = g.accepts bs := by
  cases g with
  | mk _ _ obs => cases obs <;> cases bs <;> simp [Goal.accepts, Function.comp_def, Buffer.ofList]

private theorem holds_iff (p : Program) (g : Goal) (r : Row) (t : Nat)
    (eq : r = row p r.start) (inside : r.contains t) :
    Holds p g t ↔ works g r = true ∧ r.charge.cells.peak ≤ t := by
  obtain ⟨cost,words⟩ := exact_row p r.start t (eq ▸ inside)
  rw [← eq] at cost words
  simp only [Holds, Prog.admit_iff Store.valid, Goal.budget, Usage.Fits, cost,
    works, Bool.and_eq_true, decide_eq_true_eq, ← words, accepts]
  exact ⟨fun h => ⟨⟨⟨h.1.2.1,h.1.2.2.2⟩,h.2⟩,h.1.2.2.1⟩,
    fun h => ⟨⟨trivial,h.1.1.1,h.2,h.1.1.2⟩,h.1.2⟩⟩

/-- A finite threshold is both sufficient and necessary. A result of
`none` rules out *every* starting size for this draw, depth and goal. -/
theorem least_storage {p : Program} {rs : List Row} {fuel : Nat}
    (ok : table p 0 fuel = some rs) (g : Goal) (n : Nat) :
    (∃ k, required g rs = some k ∧ k ≤ n) ↔ ∀ t ≥ n, Holds p g t := by
  have h := complete ok
  change meets (required g rs) n ↔ _
  rw [required_iff]
  constructor
  · intro all t le
    obtain ⟨r,m,inside⟩ := h.cover t (Nat.zero_le _)
    exact (holds_iff p g r t (h.valid _ m).2 inside).mpr (all r m t le inside)
  · intro all r m t le inside
    exact (holds_iff p g r t (h.valid _ m).2 inside).mp (all t le)

end V2.Profile
