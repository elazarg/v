import V.Buffer
import V.Credit

/- A library experiment. Ports describe the whole linear context. The
   combinators have no projections, contraction or weakening. -/
namespace V.Owned

class Footprint (α : Type) where
  cells : α → Nat
  held : α → Nat

export Footprint (cells held)

instance : Footprint Buffer := ⟨fun b => 1 + b.capacity, fun _ => 0⟩

variable {A B C : Type} [Footprint A] [Footprint B] [Footprint C]

instance : Footprint (A × B) where
  cells p := cells p.1 + cells p.2
  held p := held p.1 + held p.2

instance : Footprint (A ⊕ B) where
  cells := Sum.elim cells cells
  held := Sum.elim held held

/-- Peak is additional to the incoming context. Credit needed at entry
    can exceed final spending because an output may retain cleanup fuel. -/
structure Receipt (input : A) (B : Type) [Footprint B] (space : Nat) where
  out : B
  need : Nat
  give : Nat
  work : Nat
  peak : Nat
  frames : Nat
  balance : held input + need = held out + work + give
  fits : cells out ≤ cells input + peak
  capacity : peak ≤ space
  /-- Savings beyond the promised refund. Only settlement may release these. -/
  extra : Nat
  bounded : extra ≤ work

namespace Receipt
variable {a : A} {space : Nat}

/-- Only this part of a receipt is available to the next gate. -/
def credit (r : Receipt a B space) : Credit := ⟨r.need, r.give⟩

theorem credit_balance (r : Receipt a B space) :
    held a + r.credit.need = held r.out + r.work + r.credit.give := r.balance

def spent (r : Receipt a B space) := r.work - r.extra
def returned (r : Receipt a B space) := r.give + r.extra

theorem accounted (r : Receipt a B space) : r.spent + r.extra = r.work :=
  Nat.sub_add_cancel r.bounded

theorem settled (r : Receipt a B space) :
    held a + r.need = held r.out + r.spent + r.returned := by
  have := r.accounted
  have := r.balance
  unfold returned
  omega

/-- At admission the output retains its own credits and the whole work
    bound is reserved. At settlement the unused part returns to the caller. -/
theorem funded (r : Receipt a B space) {fuel : Nat} (pay : r.need ≤ fuel) :
    held a + fuel = held r.out + r.work + r.credit.remaining fuel ∧
    held a + fuel = held r.out + r.spent + (r.credit.remaining fuel + r.extra) := by
  have := r.credit.remaining_balance pay
  have := r.credit_balance
  have := r.accounted
  omega

end Receipt

/-- An action can return a live obligation. Only a closed action can be
    settled at the boundary. Construction of primitive actions is trusted. -/
structure Action (A B : Type) [Footprint A] [Footprint B] where
  private mk ::
  run : (a : A) → (space : Nat) → Receipt a B space

/-- Compose realized receipts. The second grant may reuse the first refund. -/
def Receipt.seq {a : A} {space : Nat} (u : Receipt a B space)
    (v : Receipt u.out C (cells a + space - cells u.out)) : Receipt a C space :=
  let credit := u.credit.seq v.credit
  ⟨v.out, credit.need, credit.give, u.work + v.work,
    max u.peak (cells u.out + v.peak - cells a), max u.frames v.frames,
    by have := u.credit_balance
       have := v.credit_balance
       have := u.credit.seq_balance v.credit
       unfold credit
       omega,
    by have := v.fits; omega,
    by have := u.fits; have := u.capacity; have := v.capacity; omega,
    u.extra + v.extra, Nat.add_le_add u.bounded v.bounded⟩

def Receipt.charge {a : A} {space : Nat} (r : Receipt a B space) (frames : Nat) (cost : Nat := 1) :
    Receipt a B space :=
  ⟨r.out, cost + r.need, r.give, cost + r.work, r.peak, frames + r.frames,
    by have := r.balance; omega, r.fits, r.capacity,
    r.extra, Nat.le_trans r.bounded (Nat.le_add_left _ _)⟩

/-- No private saving reduces the next gate. At settlement the spending
    of the composite is the sum of the two realized costs. -/
theorem Receipt.seq_accounted {a : A} {space : Nat} (u : Receipt a B space)
    (v : Receipt u.out C (cells a + space - cells u.out)) :
    (u.seq v).need = u.need + (v.need - u.give) ∧
    (u.seq v).spent = u.spent + v.spent ∧
    (u.seq v).returned = v.give + (u.give - v.need) + (u.extra + v.extra) := by
  refine ⟨rfl, ?_, rfl⟩
  have := u.bounded
  have := v.bounded
  simp only [Receipt.seq, Receipt.spent]
  omega

namespace Action

def skip : Action A A :=
  ⟨fun a _ => ⟨a, 0, 0, 0, 0, 0, by simp, by simp, Nat.zero_le _, 0, Nat.zero_le _⟩⟩

def seq (f : Action A B) (g : Action B C) : Action A C := ⟨fun a space =>
  let u := f.run a space
  let v := g.run u.out (cells a + space - cells u.out)
  u.seq v⟩

/-- The untouched owner continues to occupy its cells. Its held credits
    cannot be used as the active owner's grant. -/
def first (f : Action A B) : Action (A × C) (B × C) := ⟨fun pair space =>
  let r := f.run pair.1 space
  ⟨(r.out, pair.2), r.need, r.give, r.work, r.peak, r.frames,
    by change held pair.1 + held pair.2 + _ = held r.out + held pair.2 + _ + _
       have := r.balance; omega,
    by change cells r.out + cells pair.2 ≤ cells pair.1 + cells pair.2 + _
       have := r.fits; omega, r.capacity, r.extra, r.bounded⟩⟩

def swap : Action (A × B) (B × A) := ⟨fun p _ =>
  ⟨(p.2, p.1), 0, 0, 0, 0, 0, by simp [held, Nat.add_comm],
    by simp [cells, Nat.add_comm], Nat.zero_le _, 0, Nat.zero_le _⟩⟩

def second (f : Action A B) : Action (C × A) (C × B) :=
  swap.seq (f.first.seq swap)

def branch (f : Action A C) (g : Action B C) : Action (A ⊕ B) C :=
  ⟨fun input space => match input with
    | .inl a =>
      let r := f.run a space
      ⟨r.out, r.need, r.give, r.work, r.peak, r.frames, r.balance, r.fits, r.capacity, r.extra, r.bounded⟩
    | .inr b =>
      let r := g.run b space
      ⟨r.out, r.need, r.give, r.work, r.peak, r.frames, r.balance, r.fits, r.capacity, r.extra, r.bounded⟩⟩

/-- A separate call pays for dispatch and a frame. The returned port
    may still own private data and credits. -/
def call (f : Action A B) : Action A B := ⟨fun a space =>
  (f.run a space).charge 1⟩

theorem call_effect (f : Action A B) (a : A) (space : Nat) :
    let u := f.run a space
    let v := f.call.run a space
    v.out = u.out ∧ v.give = u.give ∧ v.peak = u.peak ∧
      v.need = 1 + u.need ∧ v.work = 1 + u.work ∧ v.frames = 1 + u.frames :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem first_preserves (f : Action A B) (a : A) (c : C) (space : Nat) :
    let r := f.first.run (a,c) space
    r.out.2 = c ∧ held r.out = held (f.run a space).out + held c ∧
      r.need = (f.run a space).need := ⟨rfl, rfl, rfl⟩

theorem second_preserves (f : Action A B) (a : A) (c : C) (space : Nat) :
    let r := f.second.run (c,a) space
    r.out.1 = c ∧ held r.out = held c + held (f.run a space).out ∧
      r.need = (f.run a space).need := by
  have gap : cells c + cells a + space - (cells a + cells c) = space := by omega
  simp [second, seq, Receipt.seq, Receipt.credit, Credit.seq, Credit.request,
    swap, first, cells, held, Nat.add_comm]
  rw [gap]
  exact ⟨rfl, rfl⟩

end Action

/-- A closed port is free of outstanding credit obligations for every
    inhabitant. In particular a port with a pending alternative is open. -/
class Closed (A : Type) [Footprint A] : Prop where
  clear : ∀ a : A, held a = 0

instance : Closed Buffer := ⟨fun _ => rfl⟩

instance [Closed A] [Closed B] : Closed (A × B) :=
  ⟨fun p => by change held p.1 + held p.2 = 0; rw [Closed.clear, Closed.clear]⟩

/-- Public settlement accepts a complete program, including all cleanup.
    As with closed pools, this is concrete admission, not a static estimate. -/
def Action.settle [Closed A] [Closed B] (f : Action A B) (a : A)
    (fuel space frames : Nat) :
    Except String {r : Receipt a B space // r.need ≤ fuel ∧ r.frames ≤ frames ∧
      r.credit.remaining fuel + r.work = fuel} := do
  let r := f.run a space
  if pay : r.need ≤ fuel then
    if stack : r.frames ≤ frames then
      return ⟨r, pay, stack, by
        have h := (r.funded pay).1
        rw [Closed.clear, Closed.clear] at h
        omega⟩
    else throw "insufficient frames"
  else throw "insufficient fuel"

/-- A library-private buffer and its unfilled prefix of spare slots. -/
structure Pending where
  private mk ::
  private buf : Buffer
  private count : Nat
  private room : buf.data.size + count ≤ buf.capacity

instance : Footprint Pending where
  cells p := cells p.buf
  held p := p.count + 1

abbrev Reservation := Pending ⊕ Buffer

/-- Reserve a run. The extra step prepays the obligation to close it.
    Refusal returns the exact owner and all but two steps of the grant. -/
def reserve (count : Nat) : Action Buffer Reservation := ⟨fun b space =>
  let len := b.data.size
  let required := len + count
  if spare : required ≤ b.capacity then
    ⟨.inl ⟨b, count, spare⟩, 2 + count, 0, 1, 0, 0,
      by change 0 + _ = count + 1 + 1 + 0; omega, Nat.le_refl _, Nat.zero_le _, 0, Nat.zero_le _⟩
  else
    let cap := max required (2 * b.capacity)
    if fits : cap ≤ space then
      let grown : Buffer := ⟨b.data, cap, by unfold cap required len; omega⟩
      ⟨.inl ⟨grown, count, Nat.le_max_left ..⟩, 2 + count + len, 0, 1 + len, cap, 0,
        by change 0 + _ = count + 1 + _ + 0; omega,
        by change 1 + cap ≤ 1 + b.capacity + cap; omega, fits, 0, Nat.zero_le _⟩
    else
      ⟨.inr b, 2 + count + len, count + len, 2, 0, 0,
        by change 0 + _ = 0 + 2 + _; omega, Nat.le_refl _, Nat.zero_le _, 0, Nat.zero_le _⟩⟩

def finish (value : Word) : Action Pending Buffer := ⟨fun p _ =>
  let data := p.buf.data ++ Array.replicate p.count value
  let out : Buffer := ⟨data, p.buf.capacity, by simpa [data] using p.room⟩
  ⟨out, 0, 0, p.count + 1, 0, 0, by simp [held], Nat.le_refl _, Nat.zero_le _, 0, Nat.zero_le _⟩⟩

/-- Cancellation preserves capacity, returns the original contents and
    releases the unspent write credits. -/
def cancel : Action Pending Buffer := ⟨fun p _ =>
  ⟨p.buf, 0, p.count, 1, 0, 0, by change p.count + 1 + 0 = 0 + 1 + p.count; omega,
    Nat.le_refl _, Nat.zero_le _, 0, Nat.zero_le _⟩⟩

/-- All the reserved slots are available again after cancellation. -/
theorem cancel_spare (p : Pending) (space : Nat) :
    let b := (cancel.run p space).out
    held p - 1 ≤ b.capacity - b.data.size := by
  simp [cancel, held]
  have := p.room
  omega

/-- The two closing operations spend no liquid credits and need no new cells.
    Finishing fills exactly the reserved run. Cancelling keeps its capacity. -/
theorem close_spec (p : Pending) (value : Word) (space : Nat) :
    let done := (finish value).run p space
    let undo := cancel.run p space
    done.need = 0 ∧ undo.need = 0 ∧ done.peak = 0 ∧ undo.peak = 0 ∧
    done.out.capacity = undo.out.capacity ∧
    done.out.data = undo.out.data ++ Array.replicate undo.give value ∧
    done.work = held p ∧ undo.work = 1 ∧ undo.give + 1 = held p := by
  simp [finish, cancel, held]

/-- The public contract states exactly which exit is taken and which
    owner, storage and cleanup obligations that exit transfers. -/
theorem reserve_spec (b : Buffer) (n space : Nat) :
    let r := (reserve n).run b space
    let required := b.data.size + n
    let grow := max required (2*b.capacity)
    match r.out with
    | .inl p =>
      let undo := cancel.run p 0
      held p = n + 1 ∧ undo.out.data = b.data ∧ undo.give = n ∧
      undo.out.capacity = (if required ≤ b.capacity then b.capacity else grow) ∧
      r.work = (if required ≤ b.capacity then 1 else 1 + b.data.size) ∧
      r.peak = (if required ≤ b.capacity then 0 else grow)
    | .inr original =>
      b.capacity < required ∧ space < grow ∧ original = b ∧
      r.work = 2 ∧ r.peak = 0 ∧ r.give = n + b.data.size := by
  by_cases spare : b.data.size + n ≤ b.capacity
  · simp [reserve, spare, cancel, held]
  · by_cases fits : max (b.data.size + n) (2*b.capacity) ≤ space <;>
      simp [reserve, spare, fits, cancel, held] <;> omega

/-- A single ready reservation can cross a separately charged call.
    Return the entire sum so a caller must still cover refusal. -/
def acquire (n : Nat) : Action Buffer Reservation := (reserve n).call

def resolve (x : Word) : Action Reservation Buffer :=
  (finish x).branch .skip

def release : Action Reservation Buffer := cancel.branch .skip

end V.Owned
