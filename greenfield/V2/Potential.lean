import V2.Buffer
import V2.Core

/-!
# Amortized bounds for a sequence of reservations

The logical length includes pending slots. Their eventual fill has no effect on
potential, and cancellation may only decrease it. Mathematical potential exists
only in this proof. The executable reservation gate reads no potential and the
credits held by a ticket remain unavailable until it closes.
-/
namespace V2

structure Stock where
  len : Nat
  phi : Nat
  bounded : phi ≤ len
  deriving Repr, DecidableEq

def Stock.ofSize (len cap : Nat) (fits : len ≤ cap) : Stock :=
  ⟨len, 2 * len - cap, by omega⟩

def Buffer.stock (b : Buffer) : Stock := .ofSize b.data.length b.cap b.fits

def Pending.stock (p : Pending) : Stock :=
  .ofSize (p.buf.data.length + p.width) p.buf.cap p.room

/-- A certificate priced by amortized work and slots requested. Accounting for
both the peak and net demand is essential when a gate can return a refund.
The cell peak includes the overlap during copying. -/
structure Amortized (a b : Stock) (u : Usage) (paid width : Nat) : Prop where
  grant : u.steps.peak ≤ a.phi + paid
  debit : u.steps.net + b.phi ≤ (a.phi : Int) + paid
  growth : u.cells.net + b.phi ≤ (a.phi : Int) + 2 * width
  length : b.len ≤ a.len + width
  peak : u.cells.peak ≤ a.phi + a.len + 3 * width

namespace Amortized
variable {a b c : Stock} {u v : Usage} {p q w z : Nat}

/-- The intermediate owner's potential cancels. No estimate is evaluated at
an independently inflated bound for the intermediate capacity. -/
theorem seq (x : Amortized a b u p w) (y : Amortized b c v q z) :
    Amortized a c (u.seq v) (p + q) (w + z) := by
  cases x
  cases y
  constructor <;> (try simp only [Usage.seq, Demand.seq]) <;> omega

theorem weaken (h : Amortized a b u p w) (pay : p ≤ q) (slots : w ≤ z) :
    Amortized a b u q z := by
  cases h
  constructor <;> omega

theorem tick (a : Stock) (n : Nat) : Amortized a a (.tick n) n 0 := by
  constructor <;> (try simp only [Usage.tick, Demand.ofGate, Demand.zero]) <;> omega

theorem zero (a : Stock) : Amortized a a .zero 0 0 := tick a 0

theorem invoke (h : Amortized a b u p w) : Amortized a b u.invoke (1+p) w := by
  cases h
  constructor <;> (try simp only [Usage.invoke, Demand.seq, Demand.ofGate]) <;> omega

/-- A caller who knows only the initial length still has an ordinary bound
on liquid steps, overlap, and growth. Frame depth is priced independently. -/
theorem project (h : Amortized a b u p w) :
    u.Le ⟨.ofGate (a.len + p) 0, ⟨2 * a.len + 3 * w, ↑(a.len + 2 * w)⟩, u.frames⟩ := by
  have := a.bounded
  cases h
  simp only [Usage.Le, Demand.Le, Demand.ofGate]
  omega

end Amortized

/-- When copying is necessary, the initialized prefix is no longer than the
sum of the input potential and the requested width. This also funds the
copy gate when the allocation ultimately fails. -/
theorem Buffer.reserve_amortized (b : Buffer) (w s : Nat) :
    Amortized b.stock ((b.reserve w s).elim Pending.stock Buffer.stock)
      (b.reserveUsage w s) (2 + 3 * w) w := by
  have := b.fits
  simp only [reserve, reserveUsage]
  split <;> (try split) <;> constructor <;>
    simp [stock, Pending.stock, Stock.ofSize, Usage.tick, Demand.ofGate, Demand.zero] <;> omega

theorem Pending.finish_amortized (p : Pending) (x : BitVec 32) :
    Amortized p.stock (p.finish x).stock p.finishUsage 0 0 := by
  constructor <;> simp [stock, Buffer.stock, Stock.ofSize, finish, finishUsage,
    Usage.zero, Demand.zero]

theorem Pending.cancel_amortized (p : Pending) :
    Amortized p.stock p.cancel.stock p.cancelUsage 0 0 := by
  constructor <;> simp [stock, Buffer.stock, Stock.ofSize, cancel, cancelUsage,
    Demand.ofGate, Demand.zero] <;> omega

end V2
