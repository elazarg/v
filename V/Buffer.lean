import Std

namespace V

def radix : Nat := 4294967296

abbrev Word := Fin radix

namespace Word

def ofNat? (n : Nat) : Option Word :=
  if h : n < radix then some ⟨n, h⟩ else none

/-- The largest product plus an incoming word still fits a double word. -/
theorem wideFits (x m c : Word) : x.val * m.val + c.val < radix * radix := by
  have hx := x.isLt
  have hm := m.isLt
  have hc := c.isLt
  have bound := Nat.mul_le_mul (show x.val ≤ radix - 1 by omega)
    (show m.val ≤ radix - 1 by omega)
  unfold radix at *
  omega

/-- One atomic multiply-add splits the full product into low word and carry. -/
def mac (x m c : Word) : Word × Word :=
  let z := x.val * m.val + c.val
  (⟨z % radix, Nat.mod_lt _ (by decide)⟩,
   ⟨z / radix, (Nat.div_lt_iff_lt_mul (by decide)).mpr (wideFits x m c)⟩)

theorem mac_exact (x m c : Word) :
    (mac x m c).1.val + radix * (mac x m c).2.val = x.val * m.val + c.val :=
  Nat.mod_add_div _ _

end Word

/-- Only the initialized prefix has values. The abstract allocator owns all
    capacity slots, including the unreadable spare ones. -/
structure Buffer where
  data : Array Word
  capacity : Nat
  fits : data.size ≤ capacity

namespace Buffer

def empty : Buffer := ⟨#[], 0, Nat.le_refl _⟩

def write (b : Buffer) (i : Nat) (x : Word) (h : i < b.data.size) : Buffer :=
  ⟨b.data.set i x h, b.capacity, by simpa using b.fits⟩

def pop (b : Buffer) (_h : 0 < b.data.size) : Buffer :=
  ⟨b.data.pop, b.capacity, by rw [Array.size_pop]; exact Nat.le_trans (Nat.sub_le _ _) b.fits⟩

/-- Scratch is storage live *in addition to* the resulting allocation. -/
structure Edit where
  after : Buffer
  work : Nat
  scratch : Nat

def push (b : Buffer) (x : Word) : Edit :=
  if h : b.data.size = b.capacity then
    let cap := max 1 (2 * b.capacity)
    ⟨⟨b.data.push x, cap, by rw [Array.size_push]; unfold cap; omega⟩,
      1 + b.data.size + 1, b.capacity⟩
  else
    ⟨⟨b.data.push x, b.capacity, by rw [Array.size_push]; have := b.fits; omega⟩, 1, 0⟩

@[simp] theorem push_data (b : Buffer) (x : Word) :
    (b.push x).after.data = b.data.push x := by unfold push; split <;> rfl

theorem push_peak (b : Buffer) (x : Word) :
    let e := b.push x
    e.after.capacity + e.scratch =
      if b.data.size = b.capacity then max 1 (2 * b.capacity) + b.capacity else b.capacity := by
  simp only [push]
  split <;> simp

/-- Mathematical interpretation for specifications only. Execution visits
    the array one word at a time and never constructs this natural number. -/
def value : List Word → Nat
  | [] => 0
  | w :: ws => w.val + radix * value ws

def toNat (b : Buffer) := value b.data.toList

private structure Pass where
  data : Array Word
  carry : Word
  visits : Nat

private def scan (m : Word) (xs : Array Word) (c : Word) (i : Nat) :
    (n : Nat) → i + n = xs.size → Pass
  | 0, _ => ⟨xs, c, i⟩
  | n+1, h =>
    have hi : i < xs.size := by omega
    let digit := Word.mac xs[i] m c
    scan m (xs.set i digit.1 hi) digit.2 (i+1) n (by rw [Array.size_set]; omega)

private theorem scan_size (m : Word) (xs : Array Word) (c : Word) (i n : Nat)
    (h : i + n = xs.size) : (scan m xs c i n h).data.size = xs.size := by
  induction n generalizing xs c i with
  | zero => rfl
  | succ n ih => rw [scan, ih, Array.size_set]

private def finish (b : Buffer) (c : Word) : Edit :=
  if c.val = 0 then ⟨b, 0, 0⟩ else b.push c

-- Prefix words have already been overwritten. The next write must leave
-- the whole unread suffix intact. The prefix appears only in the proof.
private theorem scan_exact (m : Word) (rest : List Word) (done : List Word)
    (xs : Array Word) (c : Word) (hx : xs.toList = done ++ rest)
    (h : done.length + rest.length = xs.size) :
    let p := scan m xs c done.length rest.length h
    p.visits = xs.size ∧ ∃ out, p.data.toList = done ++ out ∧
      value out + radix ^ rest.length * p.carry.val = value rest * m.val + c.val := by
  induction rest generalizing done xs c with
  | nil =>
    refine ⟨by simpa [scan] using h, [], hx, ?_⟩
    simp [scan, value]
  | cons x rest ih =>
    have hi : done.length < xs.size := by simp at h; omega
    have head : xs[done.length] = x := by
      rw [← Array.getElem_toList (by simpa using hi)]
      simp [hx, List.getElem_append_right]
    let d := Word.mac x m c
    let ys := xs.set done.length d.1 hi
    have hy : ys.toList = (done ++ [d.1]) ++ rest := by
      simp [ys, hx, List.set_append_right]
    have size : (done ++ [d.1]).length + rest.length = ys.size := by
      simp [ys] at *
      omega
    obtain ⟨steps, out, hdata, hv⟩ := ih _ ys d.2 hy size
    simp only [List.length_append, List.length_singleton, ys, Array.size_set] at steps hdata hv
    simp only [List.length_cons, scan, head]
    refine ⟨steps, d.1 :: out, ?_, ?_⟩
    · simpa [List.append_assoc] using hdata
    · rw [value, value, Nat.pow_succ]
      have digit : d.1.val + radix * d.2.val = x.val * m.val + c.val :=
        Word.mac_exact x m c
      change d.1.val + radix * value out + _ = _
      grind

private theorem value_push (xs : List Word) (w : Word) :
    value (xs ++ [w]) = value xs + radix ^ xs.length * w.val := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    rw [List.cons_append, value, ih, value, List.length_cons, Nat.pow_succ]
    grind

private theorem finish_value (b : Buffer) (c : Word) :
    (finish b c).after.toNat = b.toNat + radix ^ b.data.size * c.val := by
  unfold finish
  split
  · rename_i h; simp [h]
  · simp [toNat, value_push]

/-- Little-endian scalar multiplication with an initial addend. The loop
    overwrites each word once. Only a final carry can extend the buffer. -/
def muladd (b : Buffer) (m a : Word) : Edit :=
  let p := scan m b.data a 0 b.data.size (Nat.zero_add _)
  let words : Buffer := ⟨p.data, b.capacity, by
    unfold p
    rw [scan_size]
    exact b.fits⟩
  let e := finish words p.carry
  { e with work := 1 + p.visits + e.work }

/-- This potential is for amortized analysis only. The allocator still
    requires the full charge at the step that actually resizes the array. -/
def potential (b : Buffer) : Nat := 2 * b.data.size - b.capacity

theorem push_amortized (b : Buffer) (x : Word) :
    let e := b.push x
    e.work + e.after.potential ≤ 4 + b.potential := by
  simp only [push, potential]
  split <;> simp only [Array.size_push] <;> omega

private theorem finish_spec (b : Buffer) (c : Word) :
    let e := finish b c
    e.after.data.size = b.data.size + (if c.val = 0 then 0 else 1) ∧
    e.work ≤ b.data.size + 2 ∧ e.work + e.after.potential ≤ 4 + b.potential ∧
    e.after.capacity + e.scratch ≤ max 1 (3 * b.capacity) := by
  simp only [finish]
  split
  · simp; omega
  · have h := push_peak b c
    have hw : (b.push c).work ≤ b.data.size + 2 := by
      unfold push
      split <;> dsimp only <;> omega
    have hc : (b.push c).after.capacity + (b.push c).scratch ≤ max 1 (3 * b.capacity) := by
      rw [h]
      split <;> omega
    simp [hw, hc, push_amortized]

/-- Multiply-add on the whole number follows from the word-level split and
    the scan invariant. The same pass charges for exactly the initial length,
    plus setup and at most one append (including any required reallocation). -/
theorem muladd_spec (b : Buffer) (m a : Word) :
    let e := b.muladd m a
    e.after.toNat = b.toNat * m.val + a.val ∧
    b.data.size ≤ e.after.data.size ∧ e.after.data.size ≤ b.data.size + 1 ∧
    1 + b.data.size ≤ e.work ∧ e.work ≤ 3 + 2 * b.data.size ∧
    e.work + e.after.potential ≤ 5 + b.data.size + b.potential ∧
    e.after.capacity + e.scratch ≤ max 1 (3 * b.capacity) := by
  let p := scan m b.data a 0 b.data.size (Nat.zero_add _)
  let words : Buffer := ⟨p.data, b.capacity, by
    unfold p
    rw [scan_size]
    exact b.fits⟩
  have hsize : words.data.size = b.data.size := scan_size ..
  have hexact := scan_exact m b.data.toList [] b.data a (by simp) (by simp)
  simp only [List.length_nil, Array.length_toList, List.nil_append] at hexact
  obtain ⟨hvisits, out, hdata, hv⟩ := hexact
  have hv' : p.visits = b.data.size := hvisits
  have hdata' : words.data.toList = out := hdata
  let e := finish words p.carry
  change e.after.toNat = _ ∧ _
  refine ⟨?_, ?_⟩
  · rw [show e.after.toNat = _ from finish_value words p.carry, toNat, hdata', hsize]
    exact hv
  · have hs := finish_spec words p.carry
    have hp : words.potential = b.potential := by simp [potential, hsize, words]
    have hc : words.capacity = b.capacity := rfl
    change b.data.size ≤ e.after.data.size ∧ e.after.data.size ≤ b.data.size + 1 ∧
      1 + b.data.size ≤ 1 + p.visits + e.work ∧
      1 + p.visits + e.work ≤ 3 + 2 * b.data.size ∧
      1 + p.visits + e.work + e.after.potential ≤ 5 + b.data.size + b.potential ∧
      e.after.capacity + e.scratch ≤ max 1 (3 * b.capacity)
    unfold e
    dsimp only at hs
    split at hs <;> omega

end Buffer
end V
