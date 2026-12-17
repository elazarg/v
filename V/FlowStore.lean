import V.Flow
import V.Extent

/-!
# Store observations

Pending widths survive a successful reservation and become lower bounds
on spare capacity after cancellation. The entire success or refusal tag
is retained until the client branches on it.
-/
namespace V.Static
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

def literal (n : Nat) : Flow := fun _ => [.known (.lit n)]

def possible : Flow := fun m => [.inl m, .inr m]

private theorem literal_ok (x : Tree) (n : Nat) : Describes (literal n) x (.atom n) :=
  fun _ _ _ => ⟨.known (.lit n), by simp [literal], known_ok rfl⟩

private def pushOne (m : Mark) := append m (.known (.lit 1))

private theorem push_ok {root : Tree} {m : Mark} {b : Buffer} (x : Word)
    (h : Holds root m (bufferSize.view b)) :
    Holds root (pushOne m) (bufferSize.view (push b x).1) := by
  apply append_ok (w := .known (.lit 1)) (n := 1) h (known_ok rfl)
  · unfold push
    split <;> simp
  · unfold push
    split <;> simp <;> omega

/-- The right arm of a refusal returns the same buffer. A known spare
lower bound can eliminate that arm, without looking at the free pool. -/
def outcome (buffer width : Mark) (enough : Bool) : List Mark :=
  if enough then [.inl (pending buffer width)] else [.inl (pending buffer width), .inr buffer]

theorem outcome_ok {root : Tree} {m w : Mark} {b : Buffer} {n : Nat} {enough : Bool}
    (buffer : Holds root m (bufferSize.view b)) (width : Holds root w (.atom n))
    (ready : enough = true → n ≤ b.spare) (s : Nat) :
    ∃ o ∈ outcome m w enough, Holds root o ((sum pendingSize bufferSize).view (b.reserve n s)) := by
  cases e : b.reserve n s with
  | inl p =>
    exact ⟨.inl (pending m w), by cases enough <;> simp [outcome], pending_ok buffer width e⟩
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
  outcome m (.known (.lit n)) ((Amount.lit n).le (lower m.fst))

private theorem reserve_ok (n : Nat) (b : Buffer) (s : Nat) :
    Describes (reserve n) (bufferSize.view b) ((sum pendingSize bufferSize).view (b.reserve n s)) := by
  intro root m h
  change Holds root m (.pair (.atom b.spare) (.words b.data)) at h
  exact outcome_ok (b := b) (w := .known (.lit n)) (n := n)
    (enough := (Amount.lit n).le (lower m.fst)) h (known_ok rfl)
    (fun yes => Nat.le_trans (Amount.le_sound yes root) (lower_ok h.fst)) s

/-- The core request saturates at the limit. Both the argument and
the limit bound the width from above. The lower reference survives
when the limit covers the entire word range. -/
def clamp (limit : Nat) (m : Mark) : Mark :=
  if 2^32 ≤ limit + 1 then atMost m limit
  else .atom (.lit (min (lower m).floor limit)) (Upper.cap (.lit limit :: uppers m))

private theorem clamp_ok {root : Tree} {m : Mark} {x : Word} (h : Holds root m (.atom x.toNat))
    (limit : Nat) : Holds root (clamp limit m) (.atom (min x.toNat limit)) := by
  unfold clamp
  split
  · have := x.isLt
    have le : x.toNat ≤ limit := by omega
    rw [Nat.min_eq_left le]
    exact atMost_ok h le
  · refine ⟨?_, ?_⟩
    · rw [Amount.eval_lit]
      have := Nat.le_trans (Amount.floor_le root _) (lower_ok h)
      omega
    · intro u hu
      rcases List.mem_cons.mp (Upper.mem_cap hu) with rfl | mem
      · exact Nat.min_le_right ..
      · exact Nat.le_trans (Nat.min_le_left ..) (uppers_ok h _ mem)

def covered (word : Mark) (spare : Amount) : Bool :=
  (uppers word).any fun t => t.amount.le spare

theorem covered_ok {root : Tree} {m : Mark} {n : Nat} {spare : Amount}
    (h : Holds root m (.atom n)) (ready : covered m spare = true) : n ≤ spare.eval root := by
  obtain ⟨t, mem, yes⟩ := List.any_eq_true.mp ready
  have := Amount.le_sound yes root
  rw [Term.eval_amount] at this
  exact Nat.le_trans (uppers_ok h _ mem) this

def request (limit : Nat) : Flow := fun m =>
  let spare := lower m.fst.fst
  outcome m.fst (clamp limit m.snd) ((Amount.lit limit).le spare || covered m.snd spare)

private theorem request_ok (limit : Nat) (b : Buffer) (x : Word) (s : Nat) :
    Describes (request limit) (.pair (bufferSize.view b) (.atom x.toNat))
      ((sum pendingSize bufferSize).view (b.reserve (min x.toNat limit) s)) := by
  intro root m h
  refine outcome_ok (b := b) h.fst (clamp_ok (x := x) h.snd limit) ?_ s
  intro ready
  change Holds root m (.pair (.pair (.atom b.spare) (.words b.data)) (.atom x.toNat)) at h
  apply Nat.le_trans _ (lower_ok h.fst.fst)
  rcases Bool.or_eq_true_iff.mp ready with byLimit | byWord
  · exact Nat.le_trans (Nat.min_le_right ..) (Amount.le_sound byLimit root)
  · exact Nat.le_trans (Nat.min_le_left ..) (covered_ok h.snd byWord)

def primitive : {α β : Type} → Op α β → Flow
  | _, _, .edit e => e.flow
  | _, _, .newBuffer => fun _ => [.pair (.known (.lit 0)) (.words (.known (.lit 0)) none)]
  | _, _, .drop | _, _, .release => literal 0
  | _, _, .save w => literal w.toNat
  | _, _, .push _ => fun m => [pushOne m]
  | _, _, .pushWord => fun m => [pushOne m.fst]
  | _, _, .testLen _ => possible
  | _, _, .trim => fun m => [shorten m]
  | _, _, .cancel => fun m => [cancel m]
  | _, _, .reserve w => reserve w
  | _, _, .request w => request w
  | _, _, .gate .. | _, _, .loanGate _ => Flow.same
  | _, _, .write | _, _, .fillSaved => fun m => [commit m.fst]
  | _, _, .fill _ => fun m => [commit m]

theorem primitive_ok (op : Op α β) (a : α) (s : Nat) :
    Describes (primitive op) ((inputSize op).view a) ((outputSize op).view (sem op a s).1) := by
  cases op with
  | edit e => exact e.describes a
  | newBuffer =>
    exact fun _ _ _ => ⟨_, List.mem_singleton_self _, (known_ok rfl),
      known_ok rfl, untracked _ _⟩
  | drop | release => exact literal_ok _ 0
  | save x => exact literal_ok _ x.toNat
  | push x => exact fun _ _ h => ⟨_, List.mem_singleton_self _, push_ok x h⟩
  | pushWord =>
    obtain ⟨b,x⟩ := a
    exact fun _ _ h => ⟨_, List.mem_singleton_self _, push_ok (b := b) x h.fst⟩
  | testLen n =>
    intro root m h
    simp only [sem]
    split
    · exact ⟨.inl m, by simp [primitive,possible], h⟩
    · exact ⟨.inr m, by simp [primitive,possible], h⟩
  | cancel => exact fun _ _ h => ⟨_, List.mem_singleton_self _, cancel_ok (p := a) h⟩
  | trim => exact fun _ _ h => ⟨_, List.mem_singleton_self _, shorten_ok (b := a) h⟩
  | reserve n => exact reserve_ok n a s
  | request n => exact request_ok n a.1 a.2 s
  | gate | loanGate => exact Describes.same _
  | write =>
    exact fun _ _ h => ⟨_, List.mem_singleton_self _,
      commit_ok (p := a.1) (out := write a.1 a.2) h.fst (by simp [write]) rfl⟩
  | fill x =>
    exact fun _ _ h => ⟨_, List.mem_singleton_self _,
      commit_ok (p := a) (out := a.finish x) h (by simp [Pending.finish]) rfl⟩
  | fillSaved =>
    exact fun _ _ h => ⟨_, List.mem_singleton_self _,
      commit_ok (p := a.1) (out := a.1.finish a.2.value) h.fst (by simp [Pending.finish]) rfl⟩

end Transfer
end V.Static
