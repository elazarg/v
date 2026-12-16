import V2.Verify

/-!
# Exact funding over every larger pool

Partition the cell counts at the next possible reservation change.
A row records the actual demand even when the proposed pool is too small.
Such a row rules out a uniform budget. No delivery is claimed before admission.
-/
namespace V2.Profile
open Store Verify

structure Row where
  start : Nat
  gap : Option Nat
  charge : Usage
  outputs : List (List Word)

def row (p : Program) (s : Nat) : Row :=
  let (r,es) := p.trace sem observe () s
  ⟨s, jump es, r.2, (es.filterMap Event.buffer?).map Buffer.data⟩

def Row.contains (r : Row) (n : Nat) : Prop :=
  r.start ≤ n ∧ ∀ g, r.gap = some g → n < r.start + g

theorem exact_row (p : Program) (s t : Nat) (mem : (row p s).contains t) :
    (p.run sem () t).2 = (row p s).charge ∧
    (drops p t).map Buffer.data = (row p s).outputs := by
  simp only [Row.contains, row, Prog.trace_eq] at mem ⊢
  have safe : SafeUntil (p.history sem observe () s) (t-s) := by
    cases eq : jump (p.history sem observe () s) with
    | none => exact (jump_none eq).safe _
    | some g =>
      have small := mem.2 g eq
      exact jump_some eq (by have := mem.1; omega)
  obtain ⟨run,words⟩ := interval p () mem.1 safe
  rw [run, drops_eq, words]
  exact ⟨rfl,rfl⟩

def table (p : Program) (s : Nat) (fuel : Nat) : Option (List Row) :=
  let r := row p s
  match r.gap with
  | none => some [r]
  | some g =>
    match fuel with
    | 0 => none
    | n+1 => (table p (s+g) n).map (r :: ·)

structure Complete (p : Program) (s : Nat) (rs : List Row) : Prop where
  valid : ∀ r ∈ rs, s ≤ r.start ∧ r = row p r.start
  cover : ∀ n ≥ s, ∃ r ∈ rs, r.contains n

variable {p q : Program} {s fuel : Nat} {rs ts : List Row}

private theorem finish (p : Program) (s : Nat) (h : (row p s).gap = none) :
    Complete p s [row p s] := by
  constructor
  · simp [row]
  · intro n le
    exact ⟨_, .head _, le, by simp [h]⟩

theorem complete (h : table p s fuel = some rs) : Complete p s rs := by
  induction fuel generalizing s rs with
  | zero =>
    rw [table] at h
    cases gap : (row p s).gap <;> simp [gap] at h
    subst rs
    exact finish _ _ gap
  | succ n ih =>
    rw [table] at h
    cases gap : (row p s).gap with
    | none =>
      simp [gap] at h
      subst rs
      exact finish _ _ gap
    | some g =>
      simp only [gap, Option.map_eq_some_iff] at h
      obtain ⟨more,yes,rfl⟩ := h
      have rest := ih yes
      constructor
      · intro r mem
        rcases List.mem_cons.mp mem with rfl | member
        · exact ⟨Nat.le_refl _,rfl⟩
        · obtain ⟨bound,eq⟩ := rest.valid _ member
          exact ⟨Nat.le_trans (Nat.le_add_right _ _) bound,eq⟩
      · intro t le
        by_cases lt : t < s+g
        · exact ⟨_, .head _, le, by simp [gap]; exact lt⟩
        · obtain ⟨r,mem,within⟩ := rest.cover t (by omega)
          exact ⟨r,.tail _ mem,within⟩

def peak (f : Row → Nat) : List Row → Nat
  | [] => 0
  | r :: more => max (f r) (peak f more)

private theorem peak_le (f : Row → Nat) (rs : List Row) (k : Nat) :
    peak f rs ≤ k ↔ ∀ r ∈ rs, f r ≤ k := by
  induction rs with
  | nil => simp [peak]
  | cons r rs ih => simp [peak, Nat.max_le, ih]

def enough (rs : List Row) := rs.all fun r => decide (r.charge.cells.peak ≤ r.start)

def steps := peak (·.charge.steps.peak)
def frames := peak (·.charge.frames.peak)

/-- The maxima are jointly sufficient and individually necessary. -/
theorem funding_iff (h : table p s fuel = some rs) (draw depth : Nat) :
    (∀ t ≥ s, p.admit sem () ⟨draw,t,depth⟩ = some (p.run sem () t)) ↔
    enough rs = true ∧ steps rs ≤ draw ∧ frames rs ≤ depth := by
  have profile := complete h
  simp only [Prog.admit_iff Store.valid, true_and, Usage.Fits, enough, List.all_eq_true,
    decide_eq_true_eq, steps, frames, peak_le]
  constructor
  · intro all
    have good : ∀ r ∈ rs, r.charge.Fits ⟨draw,r.start,depth⟩ := by
      intro r mem
      obtain ⟨le,eq⟩ := profile.valid r mem
      conv => lhs; rw [eq, row, Prog.trace_eq]
      exact all _ le
    exact ⟨fun r m => (good r m).2.1,fun r m => (good r m).1,fun r m => (good r m).2.2⟩
  · rintro ⟨cells,d,f⟩ t le
    obtain ⟨r,m,within⟩ := profile.cover t le
    have eq := (profile.valid r m).2
    have same := (exact_row p r.start t (eq ▸ within)).1
    rw [same, ← eq]
    exact ⟨d r m, Nat.le_trans (cells r m) within.1, f r m⟩

/-- The first common point of two rows is the larger start. -/
def Row.before (r : Row) (n : Nat) : Bool :=
  match r.gap with
  | none => false
  | some g => decide (r.start + g ≤ n)

def conflict (a b : Row) : Bool :=
  let n := max a.start b.start
  !(a.before n) && !(b.before n) && a.outputs != b.outputs

def conflicts (rs ts : List Row) : List (Row × Row) :=
  rs.flatMap fun a => (ts.filter (conflict a)).map (a, ·)

theorem same_outputs (a : table p s fuel = some rs) (b : table q s fuel = some ts)
    (ok : conflicts rs ts = []) (n : Nat) (le : s ≤ n) :
    (drops p n).map Buffer.data = (drops q n).map Buffer.data := by
  obtain ⟨x,xm,hx⟩ := (complete a).cover n le
  obtain ⟨y,ym,hy⟩ := (complete b).cover n le
  have xe := ((complete a).valid x xm).2
  have ye := ((complete b).valid y ym).2
  have xout := (exact_row p x.start n (xe ▸ hx)).2
  have yout := (exact_row q y.start n (ye ▸ hy)).2
  rw [xout,yout,← xe,← ye]
  apply Classical.byContradiction
  intro bad
  have bound := Nat.max_le.mpr ⟨hx.1,hy.1⟩
  have before : ∀ r : Row, r.contains n → r.before (max x.start y.start) = false := by
    intro r mem
    unfold Row.before
    cases h : r.gap with
    | none => rfl
    | some g => have := mem.2 g h; simp; omega
  have present : (x,y) ∈ conflicts rs ts := by
    refine List.mem_flatMap.mpr ⟨x,xm,List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨ym,?_⟩,rfl⟩⟩
    simp [conflict,before x hx,before y hy,bad]
  rw [ok] at present
  contradiction

theorem changed_outputs (a : table p s fuel = some rs) (b : table q s fuel = some ts)
    {x y : Row} (bad : (x,y) ∈ conflicts rs ts) :
    let n := max x.start y.start
    s ≤ n ∧ (drops p n).map Buffer.data = x.outputs ∧
      (drops q n).map Buffer.data = y.outputs ∧ x.outputs ≠ y.outputs := by
  obtain ⟨x',xm,mem⟩ := List.mem_flatMap.mp bad
  obtain ⟨y',member,eq⟩ := List.mem_map.mp mem
  cases eq
  obtain ⟨ym,wrong⟩ := List.mem_filter.mp member
  simp only [conflict, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at wrong
  obtain ⟨le,xe⟩ := (complete a).valid _ xm
  have ye := ((complete b).valid _ ym).2
  have inside (r : Row) (n : Nat) (h : r.start ≤ n) (ok : r.before n = false) :
      r.contains n := by
    refine ⟨h,fun g eq => ?_⟩
    simpa [Row.before,eq] using ok
  let n := max x.start y.start
  have hx := inside x n (Nat.le_max_left _ _) wrong.1.1
  have hy := inside y n (Nat.le_max_right _ _) wrong.1.2
  have dx := (exact_row p x.start n (xe ▸ hx)).2
  have dy := (exact_row q y.start n (ye ▸ hy)).2
  rw [← xe] at dx
  rw [← ye] at dy
  exact ⟨Nat.le_trans le hx.1,dx,dy,wrong.2⟩

end V2.Profile
