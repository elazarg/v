import V2.Flow
import V2.Store

/-!
# Store observations

Pending widths survive a successful reservation and become lower bounds
on spare capacity after cancellation. The entire success or refusal tag
is retained until the client branches on it.
-/
namespace V2.Static
open Store Fact

section
abbrev inputSize : {α β : Type} → Op α β → Account α
  | _, _, .edit (a := a) _ => a.measure
  | _, _, .pushWord | _, _, .request _ => pair bufferSize wordSize
  | _, _, .write => pair pendingSize (free _)
  | _, _, .newBuffer | _, _, .save _ => unitSize
  | _, _, .drop | _, _, .push _ | _, _, .trim | _, _, .testLen _ | _, _, .reserve _
  | _, _, .loanGate _ | _, _, .gate _ _ => bufferSize
  | _, _, .fill _ | _, _, .cancel => pendingSize
  | _, _, .fillSaved => pair pendingSize savedSize
  | _, _, .release => savedSize

abbrev outputSize : {α β : Type} → Op α β → Account β
  | _, _, .edit (b := b) _ => b.measure
  | _, _, .pushWord | _, _, .write => bufferSize
  | _, _, .request _ => sum pendingSize bufferSize
  | _, _, .newBuffer | _, _, .push _ | _, _, .trim | _, _, .fill _ | _, _, .cancel
  | _, _, .fillSaved | _, _, .loanGate _ | _, _, .gate _ _ => bufferSize
  | _, _, .drop | _, _, .release => unitSize
  | _, _, .save _ => savedSize
  | _, _, .testLen _ => sum bufferSize bufferSize
  | _, _, .reserve _ => sum pendingSize bufferSize

end

namespace Transfer

def literal (n : Nat) : Flow := fun _ => [.atom (.lit n) true]

def lower : Mark → Term
  | .atom t _ => t
  | _ => .lit 0

def keepLower : Flow := fun m => [.atom (lower m) false]

def consume : Flow := fun m =>
  match lower m with
  | .lit n => [.atom (.lit (n-1)) false]
  | .ref _ => [.unknown]

def possible : Flow := fun m => [.inl m, .inr m]

private theorem literal_ok (x : Tree) (n : Nat) : Describes (literal n) x (.atom n) :=
  fun _ _ _ => ⟨.atom (.lit n) true, by simp [literal], Nat.le_refl _, fun _ => rfl⟩

theorem lower_ok {root : Tree} {m : Mark} {n : Nat} (h : Holds root m (.atom n)) :
    (lower m).eval root ≤ n := by
  cases m with
  | atom => exact h.1
  | _ => exact Nat.zero_le _

private theorem keep_ok {n k : Nat} (le : n ≤ k) :
    Describes keepLower (.atom n) (.atom k) :=
  fun _ m h => ⟨.atom (lower m) false, by simp [keepLower],
    Nat.le_trans (lower_ok h) le, by simp⟩

private theorem push_ok (b : Buffer) (x : Word) :
    Describes consume (.atom b.spare) (.atom (push b x).1.spare) := by
  intro root m h
  have le : b.spare - 1 ≤ (push b x).1.spare := by
    simp only [push, Buffer.spare]
    split <;> simp <;> omega
  have lo := lower_ok h
  cases e : lower m with
  | lit n =>
    rw [e] at lo
    exact ⟨.atom (.lit (n-1)) false, by simp [consume,e],
      Nat.le_trans (Nat.sub_le_sub_right lo 1) le, by simp⟩
  | ref _ => exact ⟨.unknown, by simp [consume,e], trivial⟩

/-- The right arm of a refusal returns the same buffer. A known spare
lower bound can eliminate that arm, without looking at the free pool. -/
def outcome (buffer width : Mark) (enough : Bool) : List Mark :=
  if enough then [.inl width] else [.inl width, .inr buffer]

theorem outcome_ok {root : Tree} {m w : Mark} {b : Buffer} {n : Nat} {enough : Bool}
    (buffer : Holds root m (.atom b.spare)) (width : Holds root w (.atom n))
    (ready : enough = true → n ≤ b.spare) (s : Nat) :
    ∃ o ∈ outcome m w enough, Holds root o ((sum pendingSize bufferSize).view (b.reserve n s)) := by
  cases e : b.reserve n s with
  | inl p =>
    have eq := (Buffer.ready_spec e).2.1
    refine ⟨.inl w, by cases enough <;> simp [outcome], ?_⟩
    change Holds root w (.atom p.width)
    rw [eq]
    exact width
  | inr old =>
    obtain ⟨eq,lt⟩ := (Buffer.refused_iff ..).mp e
    subst old
    have no : enough = false := by
      apply Bool.eq_false_iff.mpr
      intro ok
      have fit := b.fits
      have le := ready ok
      unfold Buffer.spare at le
      unfold Buffer.required at lt
      split at lt <;> omega
    exact ⟨.inr m, by simp [outcome, no], buffer⟩

def reserve (n : Nat) : Flow := fun m =>
  outcome m (.atom (.lit n) true) ((Term.lit n).le (lower m))

private theorem reserve_ok (n : Nat) (b : Buffer) (s : Nat) :
    Describes (reserve n) (.atom b.spare) ((sum pendingSize bufferSize).view (b.reserve n s)) := by
  intro root m h
  exact outcome_ok (b := b) (w := .atom (.lit n) true) (n := n)
    (enough := (Term.lit n).le (lower m)) h ⟨Nat.le_refl _, fun _ => rfl⟩
    (fun yes => Nat.le_trans (Term.le_sound yes root) (lower_ok h)) s

/-- A dynamic request saturates at its literal ceiling. A symbolic word
can be retained unchanged when that ceiling covers every 32-bit word. -/
def clamp (limit : Nat) (m : Mark) : Mark :=
  if limit = 0 then .atom (.lit 0) true
  else if 2^32 ≤ limit + 1 then m
  else match m with
    | .atom (.lit n) e => .atom (.lit (min n limit)) e
    | _ => .unknown

private theorem clamp_ok {root : Tree} {m : Mark} {x : Word} (h : Holds root m (.atom x.toNat))
    (limit : Nat) : Holds root (clamp limit m) (.atom (min x.toNat limit)) := by
  unfold clamp
  split
  · rename_i zero
    simp [zero,Holds,Term.eval]
  split
  · have := x.isLt
    rw [Nat.min_eq_left (by omega : x.toNat ≤ limit)]
    exact h
  split
  · simp [Holds,Term.eval] at *
    exact ⟨by omega, fun eq => by rw [h.2 eq]⟩
  · trivial

def covered (word : Mark) (spare : Term) : Bool :=
  match word with
  | .atom t true => t.le spare
  | _ => false

theorem covered_ok {root : Tree} {m : Mark} {n : Nat} {spare : Term}
    (h : Holds root m (.atom n)) (ready : covered m spare = true) : n ≤ spare.eval root := by
  unfold covered at ready
  split at ready
  · rw [h.2 rfl]
    exact Term.le_sound ready root
  · contradiction

def request (limit : Nat) : Flow := fun m =>
  let spare := lower m.fst
  outcome m.fst (clamp limit m.snd) ((Term.lit limit).le spare || covered m.snd spare)

private theorem request_ok (limit : Nat) (b : Buffer) (x : Word) (s : Nat) :
    Describes (request limit) (.pair (.atom b.spare) (.atom x.toNat))
      ((sum pendingSize bufferSize).view (b.reserve (min x.toNat limit) s)) := by
  intro root m h
  refine outcome_ok (b := b) h.fst (clamp_ok (x := x) h.snd limit) ?_ s
  intro ready
  apply Nat.le_trans _ (lower_ok h.fst)
  rcases Bool.or_eq_true_iff.mp ready with byLimit | byWord
  · exact Nat.le_trans (Nat.min_le_right ..) (Term.le_sound byLimit root)
  · exact Nat.le_trans (Nat.min_le_left ..) (covered_ok h.snd byWord)

def primitive : {α β : Type} → Op α β → Flow
  | _, _, .edit e => e.flow
  | _, _, .newBuffer | _, _, .drop | _, _, .release => literal 0
  | _, _, .save w => literal w.toNat
  | _, _, .push _ => consume
  | _, _, .pushWord => fun m => consume m.fst
  | _, _, .testLen _ => possible
  | _, _, .trim | _, _, .cancel => keepLower
  | _, _, .reserve w => reserve w
  | _, _, .request w => request w
  | _, _, .gate .. | _, _, .loanGate _ => Flow.same
  | _, _, .write | _, _, .fill _ | _, _, .fillSaved => forget

theorem primitive_ok (op : Op α β) (a : α) (s : Nat) :
    Describes (primitive op) ((inputSize op).view a) ((outputSize op).view (sem op a s).1) := by
  cases op with
  | edit e => exact e.describes a
  | newBuffer | drop | release => exact literal_ok _ 0
  | save x => exact literal_ok _ x.toNat
  | push x => exact push_ok a x
  | pushWord =>
    obtain ⟨b,x⟩ := a
    exact fun root m h => push_ok b x root m.fst h.fst
  | testLen n =>
    intro root m h
    simp only [sem]
    split
    · exact ⟨.inl m, by simp [primitive,possible], h⟩
    · exact ⟨.inr m, by simp [primitive,possible], h⟩
  | cancel => exact keep_ok a.cancel_spare
  | trim =>
    apply keep_ok
    simp [sem,trim,Buffer.spare]
    omega
  | reserve n => exact reserve_ok n a s
  | request n => exact request_ok n a.1 a.2 s
  | gate | loanGate => exact Describes.same _
  | write | fill | fillSaved => exact forget_sound _ _

end Transfer
end V2.Static
