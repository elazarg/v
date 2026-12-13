import V.Syntax

namespace V

/-- Resolved calls carry their already checked body. No runtime name lookup. -/
inductive Code where
  | skip
  | inc
  | dec
  | seq (a b : Code)
  | call (body : Code)
  | repeatN (body : Code)
  | ifZero (z p : Code)

/-- A computation receives a register and all remaining credits. -/
abbrev Action := Nat → Nat → Option (Nat × Nat)

namespace Action

def nop : Action := fun x fuel => some (x, fuel)

def tick (f : Nat → Nat) : Action
  | _, 0 => none
  | x, fuel + 1 => some (f x, fuel)

def seq (a b : Action) : Action := fun x fuel => do
  let (y, rest) ← a x fuel
  b y rest

def branch (a b : Action) : Action := fun x fuel =>
  if x = 0 then a x fuel else b x fuel

def loop (a : Action) : Nat → Action
  | 0 => nop
  | i + 1 => seq a (loop a i)

/-- Both the result and the bill can now depend on the entering register. -/
def Exact (a : Action) (k f : Nat → Nat) : Prop :=
  ∀ x fuel, a x fuel = if k x ≤ fuel then some (f x, fuel - k x) else none

theorem nop_exact : Exact nop (fun _ => 0) id := by simp [Exact, nop]

theorem tick_exact (f : Nat → Nat) : Exact (tick f) (fun _ => 1) f := by
  intro x fuel
  cases fuel <;> simp [tick]

theorem Exact.seq {a b : Action} {p q f g : Nat → Nat}
    (ha : Exact a p f) (hb : Exact b q g) :
    Exact (Action.seq a b) (fun x => p x + q (f x)) (g ∘ f) := by
  intro x fuel
  by_cases hp : p x ≤ fuel
  · simp only [Action.seq, ha x fuel, hp, ↓reduceIte, Function.comp_apply]
    change b (f x) (fuel - p x) = _
    simp only [hb (f x) (fuel - p x), Nat.sub_sub,
      show (q (f x) ≤ fuel - p x) ↔ (p x + q (f x) ≤ fuel) by omega]
  · have h : ¬p x + q (f x) ≤ fuel := by omega
    simp [Action.seq, ha x fuel, hp, h]

theorem Exact.branch {a b : Action} {p q f g : Nat → Nat}
    (ha : Exact a p f) (hb : Exact b q g) :
    Exact (Action.branch a b) (fun x => if x = 0 then p x else q x)
      (fun x => if x = 0 then f x else g x) := by
  intro x fuel
  by_cases h : x = 0
  · simpa only [Action.branch, h, ↓reduceIte] using ha x fuel
  · simpa only [Action.branch, h, ↓reduceIte] using hb x fuel

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0 => id
  | i + 1 => iter f i ∘ f

/-- Sum along the trajectory, re-evaluating the cost at each new state. -/
def total (p f : Nat → Nat) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | i + 1 => fun x => p x + total p f i (f x)

theorem Exact.loop {a : Action} {p f : Nat → Nat}
    (ha : Exact a p f) (i : Nat) :
    Exact (Action.loop a i) (total p f i) (iter f i) := by
  induction i with
  | zero => exact nop_exact
  | succ i ih => exact ha.seq ih

end Action

namespace Code

/-- Each primitive pays locally. No cost expression is consulted during execution. -/
def run : Code → Nat → Action
  | .skip, _ => .nop
  | .inc, _ => .tick Nat.succ
  | .dec, _ => .tick Nat.pred
  | .seq a b, n => .seq (a.run n) (b.run n)
  | .call body, n => .seq (.tick id) (body.run n)
  | .repeatN body, n => .seq (.tick id) (.loop (.seq (.tick id) (body.run n)) n)
  | .ifZero z p, n => .seq (.tick id) (.branch (z.run n) (p.run n))

/-- Register semantics without accounting. -/
def effect : Code → Nat → Nat → Nat
  | .skip, _ => id
  | .inc, _ => Nat.succ
  | .dec, _ => Nat.pred
  | .seq a b, n => b.effect n ∘ a.effect n
  | .call body, n => body.effect n
  | .repeatN body, n => Action.iter (body.effect n) n
  | .ifZero z p, n => fun x => if x = 0 then z.effect n x else p.effect n x

def work : Code → Nat → Nat → Nat
  | .skip, _ => fun _ => 0
  | .inc, _ | .dec, _ => fun _ => 1
  | .seq a b, n => fun x => a.work n x + b.work n (a.effect n x)
  | .call body, n => fun x => 1 + body.work n x
  | .repeatN body, n => fun x =>
      1 + Action.total (fun y => 1 + body.work n y) (body.effect n) n x
  | .ifZero z p, n => fun x => 1 + (if x = 0 then z.work n x else p.work n x)

theorem run_exact (c : Code) (n : Nat) :
    Action.Exact (c.run n) (c.work n) (c.effect n) := by
  induction c with
  | skip => exact Action.nop_exact
  | inc => exact Action.tick_exact _
  | dec => exact Action.tick_exact _
  | seq _ _ ha hb => exact ha.seq hb
  | call _ h => exact (Action.tick_exact id).seq h
  | repeatN _ h => exact (Action.tick_exact id).seq (((Action.tick_exact id).seq h).loop n)
  | ifZero _ _ hz hp => exact (Action.tick_exact id).seq (hz.branch hp)

end Code
end V
