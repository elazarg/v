import V.LinearReserve

namespace V.Linear.ReservationSemantics
open Owned

/-- Observable state of one owner. A pending width represents a live
    obligation, including when the width is zero. -/
structure Image where
  data : Array Word
  capacity : Nat
  pending : Option Nat

@[ext] structure Outcome where
  image : Image
  need : Nat
  give : Nat
  work : Nat
  peak : Nat
  frames : Nat
  extra : Nat

/-- Reference rules on raw data and counts. An unfunded gate is distinct
    from a funded refusal, which returns an owner and a refund. -/
def request (data : Array Word) (capacity space width : Nat)
    (gate : Nat → Except String Unit) : Except String Outcome := do
  let n := data.size
  if n + width ≤ capacity then
    gate (2 + width)
    return ⟨⟨data, capacity, some width⟩, 2 + width, 0, 1, 0, 0, 0⟩
  let need := 2 + width + n
  gate need
  let next := max (n + width) (2 * capacity)
  if next ≤ space then
    return ⟨⟨data, next, some width⟩, need, 0, 1 + n, next, 0, 0⟩
  return ⟨⟨data, capacity, none⟩, need, width + n, 2, 0, 0, 0⟩

/-- Inspect the representation for the proof without running a closing
    operation or deriving the width from the credits it holds. -/
structure Obligation where
  data : Array Word
  capacity : Nat
  width : Nat

def inspect (p : Pending) : Obligation :=
  Pending.casesOn (motive := fun _ => Obligation) p fun b n _ => ⟨b.data, b.capacity, n⟩

theorem held_adequate (p : Pending) : held p = (inspect p).width + 1 := by
  cases p
  rfl

def close (o : Obligation) (value : Option Word) : Outcome :=
  let ⟨data, capacity, width⟩ := o
  match value with
  | none => ⟨⟨data, capacity, none⟩, 0, width, 1, 0, 0, 0⟩
  | some w =>
    ⟨⟨data ++ Array.replicate width w, capacity, none⟩, 0, 0, width + 1, 0, 0, 0⟩

def project : reservation.El → Image
  | .inl p => ⟨(inspect p).data, (inspect p).capacity, some (inspect p).width⟩
  | .inr (.inl b) => ⟨b.data, b.capacity, none⟩
  | .inr (.inr v) => nomatch v

def observe {A B : Type} [Footprint A] [Footprint B] [Tagged A] [Tagged B]
    (f : Code k A B) (image : B → Image) (xs : Vector Word k) (a : A) (space : Nat)
    (gate : Nat → Except String Unit) : Except String Outcome :=
  (f.run xs a space gate).map fun r =>
    ⟨image r.val.out, r.val.need, r.val.give, r.val.work, r.val.peak, r.val.frames, r.val.extra⟩

theorem reserve_adequate (count : Operand k) (xs : Vector Word k) (b : Buffer)
    (space : Nat) (gate : Nat → Except String Unit) :
    observe (Code.reserve count) project xs b space gate =
      request b.data b.capacity space (count.read xs).val gate := by
  let width := (count.read xs).val
  by_cases spare : b.data.size + width ≤ b.capacity
  · cases h : gate (2 + width) <;> unfold width at * <;>
      simp [observe, Code.reserve, Code.seq, Owned.reserve, request,
        spare, h, Bind.bind, Except.bind, Pure.pure, Except.pure] <;>
      first | rfl | apply congrArg Except.ok <;> apply Outcome.ext <;> try rfl
    change max 0 (1 + b.capacity + 0 - (1 + b.capacity)) = 0
    omega
  by_cases room : max (b.data.size + width) (2*b.capacity) ≤ space <;>
    cases h : gate (2 + width + b.data.size) <;> unfold width at * <;>
    simp [observe, Code.reserve, Code.seq, Owned.reserve, request, spare, room, h,
      Bind.bind, Except.bind, Pure.pure, Except.pure] <;>
      first | rfl | apply congrArg Except.ok <;> apply Outcome.ext <;> try rfl

  · let cap := max (b.data.size + width) (2*b.capacity)
    change max cap (1 + cap + 0 - (1 + b.capacity)) = cap
    omega
  · change 2 + width + b.data.size + (0 - (width + b.data.size)) = _
    simp [width]
  · change 0 + (width + b.data.size - 0) = _
    simp [width]
  · change max 0 (1 + b.capacity + max 0 (1 + b.capacity + 0 - (1 + b.capacity)) -
        (1 + b.capacity)) = 0
    omega

def completed (b : Buffer) : Image := ⟨b.data, b.capacity, none⟩

theorem fill_adequate (value : Operand k) (xs : Vector Word k) (p : Pending)
    (space : Nat) (gate : Nat → Except String Unit) :
    observe (Code.fill value) completed xs p space gate =
      .ok (close (inspect p) (some (value.read xs))) := by
  cases p
  rfl

theorem cancel_adequate (xs : Vector Word k) (p : Pending)
    (space : Nat) (gate : Nat → Except String Unit) :
    observe Code.cancel completed xs p space gate =
      .ok (close (inspect p) none) := by
  cases p
  rfl

/-- A single buffer may be available, pending, or tagged with the
    outcome of a request. Each representation has the same header. -/
class View (A : Type) [Footprint A] where
  image : A → Image
  storage : ∀ a : A, cells a = 1 + (image a).capacity

instance : View Buffer := ⟨completed, fun _ => rfl⟩
instance : View Pending where
  image p := ⟨(inspect p).data, (inspect p).capacity, some (inspect p).width⟩
  storage p := by cases p; rfl

instance : View (Pending ⊕ Buffer ⊕ Empty) where
  image := project
  storage a := by
    rcases a with p | b | e
    · cases p; rfl
    · rfl
    · exact e.elim

instance : View reservation.El := inferInstanceAs (View (Pending ⊕ Buffer ⊕ Empty))

abbrev Gate := Nat → Except String Unit
abbrev Model (k : Nat) := Vector Word k → Image → Nat → Gate → Except String Outcome

/-- Run the continuation with the new free space. The prefix has to
    cover each later gate before releasing any settlement savings. -/
def Model.seq (first next : Model k) : Model k := fun xs i space gate => do
  let a ← first xs i space gate
  let free := 1 + i.capacity + space - (1 + a.image.capacity)
  let b ← next xs a.image free (fun n => gate (a.need + (n - a.give)))
  return ⟨b.image, a.need + (b.need - a.give), b.give + (a.give - b.need),
    a.work + b.work, max a.peak (1 + a.image.capacity + b.peak - (1 + i.capacity)),
    max a.frames b.frames, a.extra + b.extra⟩

def Model.charge (f : Model k) (frames : Nat) (cost := 1) : Model k := fun xs i space gate => do
  gate cost
  let r ← f xs i space (fun n => gate (cost + n))
  return { r with need := cost + r.need, work := cost + r.work, frames := frames + r.frames }

def Model.select (ready refused : Model k) : Model k := fun xs i =>
  if i.pending.isSome then ready xs i else refused xs i

variable {A B C : Type} [Footprint A] [Footprint B] [Footprint C]
  [Tagged A] [Tagged B] [Tagged C] [View A] [View B] [View C]

def Implements (f : Code k A B) (m : Model k) : Prop :=
  ∀ xs a space gate, observe f View.image xs a space gate = m xs (View.image a) space gate

theorem Implements.seq {f : Code k A B} {g : Code k B C} {m n : Model k}
    (h : Implements f m) (l : Implements g n) : Implements (f.seq g) (m.seq n) := by
  intro xs a s gate
  unfold Implements at h l
  simp only [Model.seq, ← h, observe, Code.seq, Code.runNext]
  cases e : f.run xs a s gate with
  | error msg => rfl
  | ok r =>
    simp only [Except.map, Bind.bind, Except.bind, ← View.storage, ← l, observe, Credit.request, Receipt.credit]
    cases g.run xs r.val.out (cells a + s - cells r.val.out)
      (fun x => gate (r.val.need + (x - r.val.give))) <;> rfl

theorem Implements.charge {f : Code k A B} {m : Model k} (h : Implements f m)
    (frames : Nat) (cost := 1) : Implements (f.charge frames cost) (m.charge frames cost) := by
  intro xs a s gate
  unfold Implements at h
  simp only [Model.charge, ← h, observe, Code.charge]
  cases gate cost with
  | error msg => rfl
  | ok u =>
    simp only [Bind.bind, Except.bind]
    cases f.run xs a s (fun n => gate (cost + n)) <;> rfl

theorem Implements.select {ready : Code k Pending B} {refused : Code k Buffer B}
    {m n : Model k} (h : Implements ready m) (l : Implements refused n) :
    Implements (Code.branch ready (Code.branch refused Code.absurd)) (m.select n) := by
  intro xs a s gate
  unfold Implements at h l
  rcases a with p | b | e
  · change _ = m xs (View.image p) s gate
    rw [← h]
    simp only [observe, Code.branch]
    cases ready.run xs p s gate <;> rfl
  · change _ = n xs (View.image b) s gate
    rw [← l]
    simp only [observe, Code.branch]
    cases refused.run xs b s gate <;> rfl
  · exact e.elim

def Model.skip : Model k := fun _ i _ _ => .ok ⟨i, 0, 0, 0, 0, 0, 0⟩

theorem Model.skip_seq (m : Model k) : Model.skip.seq m = m := by
  funext xs i s gate
  simp only [Model.seq, skip, Bind.bind, Except.bind, Nat.add_sub_cancel_left,
    Nat.sub_zero, Nat.zero_add]
  cases m xs i s gate <;> simp [Pure.pure, Except.pure]

def Model.reserve (count : Operand k) : Model k := fun xs i space gate =>
  request i.data i.capacity space (count.read xs).val gate

def Model.close (value : Option (Operand k)) : Model k := fun xs i _ _ => do
  let some width := i.pending | throw "no pending reservation"
  return ReservationSemantics.close ⟨i.data, i.capacity, width⟩ (value.map (·.read xs))

def Model.call (m : Model j) (pass : Vector (Operand k) j) : Model k := fun xs =>
  m.charge 1 1 (pass.map (Operand.read xs))

theorem Implements.skip : Implements (Code.skip (k := k) (A := A)) Model.skip := by
  intro xs a s gate
  rfl

theorem Implements.reserve (count : Operand k) :
    Implements (Code.reserve count) (Model.reserve count) := reserve_adequate count

theorem Implements.fill (value : Operand k) :
    Implements (Code.fill value) (Model.close (some value)) := fill_adequate value

theorem Implements.cancel : Implements (Code.cancel (k := k)) (Model.close none) :=
  cancel_adequate

theorem Implements.call {f : Code j A B} {m : Model j} (h : Implements f m)
    (pass : Vector (Operand k) j) : Implements (f.call pass) (m.call pass) := by
  let forwarded : Model k := fun xs => m (pass.map (Operand.read xs))
  have passArgs : Implements (f.withArgs pass) forwarded := by
    intro xs a s gate
    specialize h (pass.map (Operand.read xs)) a s gate
    simp only [forwarded, ← h, observe, Code.withArgs]
    cases f.run (pass.map (Operand.read xs)) a s gate <;> rfl
  exact passArgs.charge 1

/-- The ordinary reservation match has a one-tick gate before dispatch.
    Its refused continuation receives the old buffer and may use the
    guaranteed refund. The ready continuation must close the obligation. -/
theorem attempt {ready : Code k Pending Buffer} {refused : Code k Buffer Buffer}
    {m n : Model k} (count : Operand k) (h : Implements ready m) (l : Implements refused n) :
    Implements ((Code.reserve count).seq
      ((Code.skip.seq (Code.branch ready (Code.branch refused Code.absurd))).charge 0))
      ((Model.reserve count).seq ((m.select n).charge 0)) := by
  have dispatch := Implements.skip.seq (h.select l)
  rw [Model.skip_seq] at dispatch
  exact (Implements.reserve count).seq (dispatch.charge 0)

end V.Linear.ReservationSemantics
