import V.Fact
import V.Loan.Bound
import V.Core
import V.Potential

/-!
# Operations on owned storage

A pending run and a saved scalar have different types. Each must be consumed
before the caller can close its context. A mandatory allocation records its
full peak. A fallible reservation instead returns a charged refusal when the
replacement block cannot coexist with the old one.
-/
namespace V.Store

abbrev Word := BitVec 32
structure Saved where
  value : Word
  deriving Repr, DecidableEq

end V.Store

namespace V.Static
open Store
/-- Logical length drives static inference. Physical cells and held credits
are tracked separately for the conservation theorem. -/
structure Account (α : Type) where
  size : α → Nat
  cells : α → Nat
  held : α → Nat
  phi : α → Nat
  view : α → Fact.Tree

def unitSize : Account Unit :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => .atom 0⟩
def wordSize : Account Word :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun w => .atom w.toNat⟩
def savedSize : Account Saved :=
  ⟨fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun w => .atom w.value.toNat⟩
/-- Observe both sides of a buffer's capacity. A pending write adds
its width without changing the initialized prefix. The pair layout is
private to the checker. Source contracts use the named projections. -/
def bufferSize : Account Buffer :=
  ⟨fun b => b.data.length, Buffer.cells, fun _ => 0, fun b => b.stock.phi, fun b => .pair (.atom b.spare) (.atom b.data.length)⟩
def pendingSize : Account Pending :=
  ⟨fun p => p.buf.data.length + p.width, fun p => p.buf.cells, Pending.held, fun p => p.stock.phi,
    fun p => .pair (.atom p.width) (bufferSize.view p.buf)⟩

section
variable {α β : Type}

def pair (i : Account α) (j : Account β) : Account (α × β) :=
  ⟨fun x => i.size x.1 + j.size x.2, fun x => i.cells x.1 + j.cells x.2,
    fun x => i.held x.1 + j.held x.2, fun x => i.phi x.1 + j.phi x.2,
    fun x => .pair (i.view x.1) (j.view x.2)⟩

def sum (i : Account α) (j : Account β) : Account (Sum α β) :=
  ⟨Sum.elim i.size j.size, Sum.elim i.cells j.cells, Sum.elim i.held j.held, Sum.elim i.phi j.phi,
    Sum.elim (fun x => .inl (i.view x)) (fun y => .inr (j.view y))⟩

end

def free (α : Type) : Account α :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => .atom 0⟩

/-- A closed universe of ownership shapes. Words in a frame are duplicable.
A payload carries the result of a planning pass until the reservation. -/
inductive Kind where
  | unit | word | buffer | pending | saved | writer
  | pair (a b : Kind)
  | sum (a b : Kind)
  | sealed (name : String) (repr : Kind)
  deriving DecidableEq, Repr

def Kind.denote : Kind → Type
  | .unit => Unit
  | .word => Word
  | .buffer => Buffer
  | .pending => Pending
  | .saved => Saved
  | .writer => Nat → Word
  | .pair a b => a.denote × b.denote
  | .sum a b => Sum a.denote b.denote
  | .sealed _ k => k.denote

def Kind.measure : (k : Kind) → Account k.denote
  | .unit => unitSize
  | .word => wordSize
  | .buffer => bufferSize
  | .pending => pendingSize
  | .saved => savedSize
  | .writer => free _
  | .pair a b => Static.pair a.measure b.measure
  | .sum a b => Static.sum a.measure b.measure
  | .sealed _ k => k.measure

def Account.totals (i : Account α) (x : α) : Nat × Nat × Nat × Nat :=
  (i.size x, i.cells x, i.held x, i.phi x)

/-- A pure, nonallocating edit. Even an external primitive must prove that
every output has the same logical size, storage, credits and potential. -/
structure Edit (a b : Kind) where
  apply : a.denote → b.denote
  same : ∀ x, b.measure.totals (apply x) = a.measure.totals x
  price : Nat → Nat
  mono : ∀ {n m}, n ≤ m → price n ≤ price m
  actual : a.denote → Nat
  paid : ∀ x, actual x ≤ price (a.measure.size x)
  formula : Loan.Bound
  agrees : ∀ n, formula.eval n = price n
  /-- Optional short-circuiting evaluator for a tighter concrete step allowance.
  Its only authority is to stop the checker before evaluating an edit. -/
  preflight : Option (a.denote → Nat → Bool) := none
  /-- A metered decision must agree with the reference charge in both
  directions, even for hand-written edits. -/
  preflight_ok : ∀ test, preflight = some test → ∀ x n, test x n = true ↔ actual x ≤ n :=
    by simp
  flow : Fact.Flow := Fact.forget
  describes : ∀ x, Fact.Describes flow (a.measure.view x) (b.measure.view (apply x)) :=
    by intro x; exact Fact.forget_sound _ _

end V.Static

namespace V.Store
open Static

inductive Op : Type → Type → Type where
  | edit {a b : Kind} (e : Edit a b) : Op a.denote b.denote
  | pushWord : Op (Buffer × Word) Buffer
  | request (limit : Nat) : Op (Buffer × Word) (Sum Pending Buffer)
  | write : Op (Pending × (Nat → Word)) Buffer
  | newBuffer : Op Unit Buffer
  | drop : Op Buffer Unit
  | push (x : Word) : Op Buffer Buffer
  | trim : Op Buffer Buffer
  | testLen (n : Nat) : Op Buffer (Sum Buffer Buffer)
  | reserve (width : Nat) : Op Buffer (Sum Pending Buffer)
  | fill (x : Word) : Op Pending Buffer
  | cancel : Op Pending Buffer
  | save (x : Word) : Op Unit Saved
  | fillSaved : Op (Pending × Saved) Buffer
  | release : Op Saved Unit
  | gate (need give : Nat) : Op Buffer Buffer
  | loanGate (base : Nat) : Op Buffer Buffer

def push (b : Buffer) (x : Word) : Buffer × Usage :=
  if h : b.data.length < b.cap then
    (⟨b.data ++ [x], b.cap, by simp; omega⟩, .tick 1)
  else
    let c := max 1 (2*b.cap)
    have := b.fits
    (⟨b.data ++ [x], c, by simp [c]; omega⟩,
      ⟨.ofGate (2 + b.data.length) 0, .ofGate c b.cap, .zero⟩)

def trim (b : Buffer) : Buffer :=
  ⟨b.data.dropLast, b.cap, by have := b.fits; simp; omega⟩

def allocate : Usage := ⟨.ofGate 1 0, .ofGate 1 0, .zero⟩
def release (n : Nat) : Usage := ⟨.ofGate 1 0, .ofGate 0 n, .zero⟩

def write (p : Pending) (f : Nat → Word) : Buffer :=
  ⟨p.buf.data ++ (List.range p.width).map f, p.buf.cap, by simpa using p.room⟩

def sem : Sem Op
  | _, _, .edit e, x, _ => (e.apply x, .tick (e.actual x))
  | _, _, .pushWord, (b,x), _ => push b x
  | _, _, .request limit, (b,x), s =>
    let w := min x.toNat limit
    (b.reserve w s, b.reserveUsage w s)
  | _, _, .write, (p, f), _ => (write p f, .zero)
  | _, _, .newBuffer, (), _ => (.empty, allocate)
  | _, _, .drop, b, _ => ((), release b.cells)
  | _, _, .push x, b, _ => push b x
  | _, _, .trim, b, _ => (trim b, .tick 3)
  | _, _, .testLen n, b, _ => (if b.data.length = n then .inl b else .inr b, .tick 2)
  | _, _, .reserve w, b, s => (b.reserve w s, b.reserveUsage w s)
  | _, _, .fill x, p, _ => (p.finish x, p.finishUsage)
  | _, _, .cancel, p, _ => (p.cancel, p.cancelUsage)
  | _, _, .save x, (), _ => (⟨x⟩, allocate)
  | _, _, .fillSaved, (p, x), _ => (p.finish x.value, release 1)
  | _, _, .release, _, _ => ((), release 1)
  | _, _, .loanGate base, b, _ =>
    let n := base + (if b.spare == 0 then b.data.length else 0)
    (b, ⟨.ofGate n n, .zero, .zero⟩)
  | _, _, .gate need give, b, _ =>
    (b, ⟨.ofGate need (min need give), .zero, .zero⟩)

theorem valid {α β} (op : Op α β) (a : α) (s : Nat) : (sem op a s).2.Valid := by
  cases op
  case request => exact Buffer.reserve_valid ..
  case pushWord => simp only [sem, push]; split <;> simp [Usage.Valid, Usage.tick]
  case reserve => exact Buffer.reserve_valid ..
  case push => simp only [sem, push]; split <;> simp [Usage.Valid, Usage.tick]
  all_goals simp [sem, allocate, release, Pending.cancelUsage, Pending.finishUsage, Usage.Valid,
    Usage.zero, Usage.tick]

end V.Store
