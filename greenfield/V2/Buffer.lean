import V2.Resource

/-!
# Buffer ownership and reservation

Storage is measured in cells. A buffer owns a header and its entire backing block.
A pending request has exclusive access to a suffix which has yet to be initialized.
Closing the request either writes the suffix or returns its storage as spare capacity.
-/
namespace V2

structure Buffer where
  data : List (BitVec 32)
  cap : Nat
  fits : data.length ≤ cap
  deriving Repr, DecidableEq

structure Pending where
  buf : Buffer
  width : Nat
  room : buf.data.length + width ≤ buf.cap
  deriving Repr, DecidableEq

namespace Buffer

def ofList (xs : List (BitVec 32)) : Buffer := ⟨xs, xs.length, Nat.le_refl _⟩
def empty : Buffer := ofList []
instance : Inhabited Buffer := ⟨empty⟩

def cells (b : Buffer) : Nat := 1 + b.cap
def spare (b : Buffer) : Nat := b.cap - b.data.length

/-- A resize must fit the entire new block before releasing the old one. -/
def required (b : Buffer) (width : Nat) : Nat :=
  if b.data.length + width ≤ b.cap then 0 else max (b.data.length + width) (2 * b.cap)

/-- Success returns one exclusive ticket. Refusal returns the original buffer. -/
def reserve (b : Buffer) (width space : Nat) : Sum Pending Buffer :=
  if fits : b.data.length + width ≤ b.cap then
    .inl ⟨b, width, fits⟩
  else
    let cap := max (b.data.length + width) (2 * b.cap)
    if cap ≤ space then
      .inl ⟨⟨b.data, cap, Nat.le_trans (Nat.le_add_right ..) (Nat.le_max_left ..)⟩,
        width, Nat.le_max_left ..⟩
    else .inr b

end Buffer

namespace Pending

/-- Each ticket holds the cost of the writes and one credit for closing. -/
def held (p : Pending) : Nat := p.width + 1

def finish (p : Pending) (x : BitVec 32) : Buffer :=
  ⟨p.buf.data ++ List.replicate p.width x, p.buf.cap, by simpa using p.room⟩

def cancel (p : Pending) : Buffer := p.buf

theorem cancel_spare (p : Pending) : p.width ≤ p.cancel.spare := by
  have := p.room
  unfold cancel Buffer.spare
  omega

theorem finish_data (p : Pending) (x : BitVec 32) :
    (p.finish x).data = p.buf.data ++ List.replicate p.width x := rfl

end Pending

namespace Buffer

theorem ready_iff (b : Buffer) (w s : Nat) :
    (∃ p, b.reserve w s = .inl p) ↔ b.required w ≤ s := by
  unfold reserve required
  split <;> simp
  split <;> simp_all

theorem refused_iff (b : Buffer) (w s : Nat) (out : Buffer) :
    b.reserve w s = .inr out ↔ out = b ∧ s < b.required w := by
  unfold reserve required
  split <;> simp
  split
  · simp_all [Nat.not_lt.mpr]
  · rename_i small
    simp [Nat.lt_of_not_ge small, eq_comm]

theorem ready_spec {b : Buffer} {w s : Nat} {p : Pending}
    (ok : b.reserve w s = .inl p) :
    p.buf.data = b.data ∧ p.width = w ∧
      p.buf.cap = if b.data.length + w ≤ b.cap then b.cap else b.required w := by
  simp only [reserve] at ok
  split at ok
  · cases ok
    simp_all
  · split at ok <;> cases ok
    simp_all [required]; omega

theorem finish_spec {b : Buffer} {w s : Nat} {p : Pending}
    (ok : b.reserve w s = .inl p) (x : BitVec 32) :
    (p.finish x).data = b.data ++ List.replicate w x := by
  rw [Pending.finish_data, (ready_spec ok).1, (ready_spec ok).2.1]

theorem cancel_spec {b : Buffer} {w s : Nat} {p : Pending}
    (ok : b.reserve w s = .inl p) :
    p.cancel.data = b.data ∧ w ≤ p.cancel.spare := by
  obtain ⟨same, rfl, _⟩ := ready_spec ok
  exact ⟨same, p.cancel_spare⟩

end Buffer

namespace Pending

/-- A ticket prepays the writes. Closing by cancellation refunds their cost. -/
def finishUsage (_ : Pending) : Usage := .zero
def cancelUsage (p : Pending) : Usage := ⟨.ofGate 0 p.width, .zero, .zero⟩

theorem finish_balance (p : Pending) :
    (p.held : Int) + p.finishUsage.steps.net = (p.width : Int) + 1 := by
  simp [held, finishUsage, Usage.zero, Demand.zero]

theorem cancel_balance (p : Pending) :
    (p.held : Int) + p.cancelUsage.steps.net = 1 := by
  simp only [held, cancelUsage, Demand.ofGate]
  omega

end Pending

namespace Buffer

/-- The caller must cover the copying gate before discovering a refusal.
On successful resize the new block coexists briefly with the old one. -/
def reserveUsage (b : Buffer) (width space : Nat) : Usage :=
  if b.data.length + width ≤ b.cap then
    .tick (2 + width)
  else
    let cap := max (b.data.length + width) (2 * b.cap)
    let copyGate := 2 + width + b.data.length
    if cap ≤ space then
      ⟨.ofGate copyGate 0, .ofGate cap b.cap, .zero⟩
    else
      ⟨.ofGate copyGate (width + b.data.length), .zero, .zero⟩

/-- Work performed inside the reservation, excluding credits held for closing. -/
def reserveWork (b : Buffer) (width space : Nat) : Nat :=
  if b.data.length + width ≤ b.cap then 1
  else if b.required width ≤ space then 1 + b.data.length else 2

theorem reserve_valid (b : Buffer) (w s : Nat) : (b.reserveUsage w s).Valid := by
  simp only [reserveUsage]
  split <;> (try split) <;> simp [Usage.Valid, Usage.tick]

theorem reserve_balance (b : Buffer) (w s : Nat) :
    let out := b.reserve w s
    let u := b.reserveUsage w s
    u.steps.net = (b.reserveWork w s : Int) + (out.elim Pending.held (fun _ => 0) : Nat) ∧
    (b.cells : Int) + u.cells.net = (out.elim (fun p => p.buf.cells) Buffer.cells : Nat) ∧
    u.cells.peak ≤ s := by
  simp only [reserve, reserveUsage, reserveWork, required]
  split <;> (try split) <;>
    simp [Usage.tick, Demand.ofGate, Demand.zero, Pending.held, cells] <;> omega

end Buffer
end V2
