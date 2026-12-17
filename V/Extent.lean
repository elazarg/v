import V.Store
import V.Interval

/-!
# Bounds for storage operations

A buffer tracks spare capacity and initialized length. A reservation
adds the pending width but preserves the prefix. Growing, committing and
shortening move units between the two measures. All arithmetic is on
natural numbers, even for lengths beyond the word range.
-/
namespace V.Static.Transfer
open Fact Store

variable {root : Tree} {m w : Mark} {b out : Buffer} {p : Pending} {n : Nat}

/-- A pending owner retains the old spare as a lower bound. Its
capacity may have grown, so an equality there would be unsound. -/
private def booked (buf width : Mark) : Mark :=
  .atom ((lower buf.fst).join (lower width)) []

def pending (buf width : Mark) : Mark :=
  .pair width (.pair (booked buf width) buf.snd)

theorem pending_ok {s : Nat} (hb : Holds root m (bufferSize.view b))
    (hw : Holds root w (.atom n)) (yes : b.reserve n s = .inl p) :
    Holds root (pending m w) (pendingSize.view p) := by
  obtain ⟨data,width,cap⟩ := Buffer.ready_spec yes
  have grows : b.cap ≤ p.buf.cap := by
    rw [cap]
    split
    · exact Nat.le_refl _
    · unfold Buffer.required
      split <;> omega
  change Holds root m (.pair (.atom b.spare) (.words b.data)) at hb
  change Holds root w (.atom p.width) ∧
    Holds root (booked m w) (.atom p.buf.spare) ∧ Holds root m.snd (.words p.buf.data)
  rw [width, data]
  refine ⟨hw, ⟨?_, by simp⟩, hb.snd⟩
  rw [Amount.eval_join]
  refine Nat.max_le.mpr ⟨Nat.le_trans (lower_ok hb.fst) ?_, Nat.le_trans (lower_ok hw) ?_⟩
  · unfold Buffer.spare
    rw [data]
    omega
  · rw [← width]
    exact p.cancel_spare

/-- Subtract an upper bound on width from spare, then add the width
interval to the initialized prefix. -/
def append (buf width : Mark) : Mark :=
  let room := match ceiling width with
    | some k => available buf.fst k
    | none => .unknown
  .pair room (.words (add buf.snd.size width) none)

theorem append_ok (hb : Holds root m (bufferSize.view b)) (hw : Holds root w (.atom n))
    (len : out.data.length = b.data.length + n) (cap : b.cap ≤ out.cap) :
    Holds root (append m w) (bufferSize.view out) := by
  change Holds root m (.pair (.atom b.spare) (.words b.data)) at hb
  unfold append
  refine ⟨?_, ?_⟩
  · split
    · rename_i k yes
      have := ceiling_ok hw yes
      apply available_ok hb.fst
      unfold Buffer.spare
      omega
    · trivial
  · refine ⟨?_, untracked _ _⟩
    rw [len]
    exact add_ok hb.snd.size hw

/-- A mutable loan preserves the layout but may change every word. -/
def overwrite (buf : Mark) : Mark :=
  .pair buf.fst (.words buf.snd.size none)

theorem overwrite_ok (hb : Holds root m (bufferSize.view b))
    (len : out.data.length = b.data.length) (cap : out.cap = b.cap) :
    Holds root (overwrite m) (bufferSize.view out) := by
  change Holds root m (.pair (.atom b.spare) (.words b.data)) at hb
  refine ⟨?_, ?_, untracked _ _⟩
  · simpa only [Buffer.spare, cap, len] using hb.fst
  · rw [len]; exact hb.snd.size

def commit (ticket : Mark) := append ticket.snd ticket.fst

theorem commit_ok (h : Holds root m (pendingSize.view p))
    (len : out.data.length = p.buf.data.length + p.width) (cap : out.cap = p.buf.cap) :
    Holds root (commit m) (bufferSize.view out) := by
  change Holds root m (.pair (.atom p.width) (bufferSize.view p.buf)) at h
  exact append_ok h.snd h.fst len (Nat.le_of_eq cap.symm)

/-- Cancellation exposes at least the booked width and never shrinks
the original allocation. Preserve both lower bounds. -/
def cancel (ticket : Mark) : Mark :=
  .pair (.atom ((lower ticket.fst).join (lower ticket.snd.fst)) (uppers ticket.snd.fst)) ticket.snd.snd

theorem cancel_ok (h : Holds root m (pendingSize.view p)) :
    Holds root (cancel m) (bufferSize.view p.cancel) := by
  change Holds root m (.pair (.atom p.width) (.pair (.atom p.buf.spare) (.words p.buf.data))) at h
  refine ⟨⟨?_, uppers_ok h.snd.fst⟩, h.snd.snd⟩
  rw [Amount.eval_join]
  exact Nat.max_le.mpr ⟨Nat.le_trans (lower_ok h.fst) p.cancel_spare, lower_ok h.snd.fst⟩

def nonempty (buf : Mark) := (Amount.lit 1).le (lower buf.snd.size)

theorem nonempty_ok (h : Holds root m (bufferSize.view b)) (yes : nonempty m = true) :
    1 ≤ b.data.length := by
  change Holds root m (.pair (.atom b.spare) (.words b.data)) at h
  exact Nat.le_trans (Amount.le_sound yes root) (lower_ok h.snd.size)

def shorten (buf : Mark) : Mark :=
  .pair (changeBy buf.fst 0 (if nonempty buf then 1 else 0) 1) (.words (changeBy buf.snd.size 1 0 0) none)

theorem shorten_ok (h : Holds root m (bufferSize.view b)) :
    Holds root (shorten m) (bufferSize.view (trim b)) := by
  have yes := nonempty_ok h
  change Holds root m (.pair (.atom b.spare) (.words b.data)) at h
  refine ⟨changeBy_ok h.fst _ _ _ ?_ ?_, changeBy_ok h.snd.size _ _ _ ?_ ?_, untracked _ _⟩
  · have := b.fits
    simp only [Buffer.spare, trim, List.length_dropLast]
    split
    · rename_i ok
      have := yes ok
      omega
    · omega
  · simp only [Buffer.spare, trim, List.length_dropLast]
    omega
  all_goals simp [trim]

end V.Static.Transfer
