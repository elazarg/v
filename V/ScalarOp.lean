import V.ScalarBound
import V.ScalarTerm
import V.ScalarMeter

/-!
Pure word helpers lower to the common typed commands. An edit threads a private
frame. A return consumes it and produces a word with a certified upper bound.
-/
namespace V.Scalar.WordCode

inductive Signal where
  | normal | next | stop
  deriving DecidableEq

structure Frame where
  params : Env
  locals : Std.HashMap String Word := {}
  signal : Signal := .normal

/-- Updating a local replaces its slot, so long loops keep a fixed frame. -/
def Frame.env (f : Frame) (key : String) : Word :=
  match f.locals[key]? with
  | some w => w
  | none => f.params key

abbrev Limited (n : Nat) := { x : Word // x.toNat ≤ n }

/-- A suffix can be used by both arms. Cache its checked price once at the join. -/
structure Answer where
  upper : Nat
  cost : Usage
  exec : Frame → Limited upper × Usage
  paid : ∀ f, (exec f).2.Le cost
  straight : ∀ f, Meter.Straight (exec f).2
  within : Frame → Nat → Option (Limited upper × Usage)
  spec : ∀ f n, within f n = Meter.cap n (exec f)
  formula : Check { t : Term String //
    ∀ f : Frame, f.signal = .normal → (exec f).1.val = t.eval f.env }

inductive Op : Type → Type → Type where
  | write (dst : String) (e : Expr) : Op Frame Frame
  | test (e : Expr) : Op Frame (Sum Frame Frame)
  | active : Op Frame (Sum Frame Frame)
  | mark (flag : Signal) : Op Frame Frame
  | step : Op Frame Frame
  | ret (e : Expr) : Op Frame (Limited e.upper)
  | widen {n m : Nat} (le : n ≤ m) : Op (Limited n) (Limited m)
  | repeats (r : Meter.Runner Frame) : Op Frame Frame
  | suffix (a : Answer) : Op Frame (Limited a.upper)

/-- Single-instruction guards can inspect a slot and an immediate constant. -/
def immediate : Expr → Bool
  | .bin .eq (.var _) (.lit _) | .bin .ne (.var _) (.lit _)
  | .bin .eq (.lit _) (.var _) | .bin .ne (.lit _) (.var _) => true
  | _ => false

def guardCost (e : Expr) (work : Nat) := if immediate e then 1 else work + 1

def choose (c : Bool) (f : Frame) : Sum Frame Frame := if c then .inl f else .inr f

def sem : Sem Op := fun op a s =>
  match op with
  | .write dst e =>
    let r := e.run a.env
    ({a with locals := a.locals.insert dst r.1}, .tick (r.2 + 1))
  | .test e =>
    let r := e.run a.env
    (choose (r.1 != 0) a, .tick (guardCost e r.2))
  | .active => (choose (a.signal == .normal) a, .zero)
  | .mark flag => ({a with signal := flag}, .zero)
  | .step =>
    (if a.signal == .next then {a with signal := .normal} else a, .tick 1)
  | .ret e =>
    let r := e.run a.env
    (⟨r.1, e.bounded a.env⟩, .tick (r.2 + 1))
  | .widen le => (⟨a.val, Nat.le_trans a.property le⟩, .zero)
  | .repeats r => r.exec a s
  | .suffix tail => tail.exec a

def price : Price Op := fun op =>
  match op with
  | .write _ e => .tick (e.cost + 1)
  | .test e => .tick (guardCost e e.cost)
  | .active | .mark _ => .zero
  | .step => .tick 1
  | .ret e => .tick (e.cost + 1)
  | .widen _ => .zero
  | .repeats r => r.cost
  | .suffix tail => tail.cost

private theorem tick_le {n m : Nat} (h : n ≤ m) : (Usage.tick n).Le (.tick m) :=
  ⟨⟨h, by simp [Usage.tick, Demand.ofGate, h]⟩, .refl _, .refl _⟩

theorem priced : Prog.Priced sem price := by
  intro α β op a s
  cases op with
  | write _ e | ret e => exact tick_le (Nat.add_le_add_right (e.paid a.env) 1)
  | test e =>
    apply tick_le
    simp only [guardCost]
    split
    · exact Nat.le_refl _
    · exact Nat.add_le_add_right (e.paid a.env) 1
  | repeats r => exact r.paid a s
  | suffix tail => exact tail.paid a
  | _ => exact .refl _


theorem straight (p : Prog Op α β) (a : α) (s : Nat) :
    Meter.Straight (p.run sem a s).2 := by
  induction p generalizing s with
  | prim o =>
    cases o with
    | repeats r => exact r.straight a s
    | suffix tail => exact tail.straight a
    | _ => first | exact Meter.tick _ | rfl
  | seq p q hp hq => exact (hp a s).seq (hq _ _)
  | first _ ih => exact ih _ _
  | branch _ _ hl hr =>
    cases a with
    | inl a => exact hl a s
    | inr a => exact hr a s
  | loop n p ih => exact Meter.straight_iter _ ih n a s
  | call p ih =>
    have h := ih a s
    simp only [Meter.Straight] at h
    simp only [Meter.Straight, Prog.run, Usage.invoke, Demand.ofGate, Demand.seq]
    omega
  | _ => first | exact Meter.tick _ | rfl

private def bounded (x : Word) (n : Nat) : Limited n :=
  if h : x.toNat ≤ n then ⟨x,h⟩ else ⟨0, Nat.zero_le _⟩

/-- Immediate tests can inspect only a slot and a literal. Every operation
which can call a helper runs its operands under the remaining budget. -/
def probe : {α β : Type} → Op α β → α → Nat → Nat → Option (β × Usage)
  | _, _, .write dst e, a, _, n => do
    let (x,w) ← e.runWithin a.env n
    Meter.cap n ({a with locals := a.locals.insert dst x}, .tick (w+1))
  | _, _, .test e, a, s, n =>
    if immediate e then Meter.cap n (sem (.test e) a s)
    else do
      let (x,w) ← e.runWithin a.env n
      Meter.cap n (choose (x != 0) a, .tick (w+1))
  | _, _, .ret e, a, _, n => do
    let (x,w) ← e.runWithin a.env n
    Meter.cap n (bounded x e.upper, .tick (w+1))
  | _, _, .repeats r, a, s, n => r.within a s n
  | _, _, .suffix tail, a, _, n => tail.within a n
  | _, _, op, a, s, n => Meter.cap n (sem op a s)

theorem probe_spec (op : Op α β) (a : α) (s n : Nat) :
    probe op a s n = Meter.cap n (sem op a s) := by
  cases op with
  | repeats r => exact r.spec a s n
  | suffix tail => exact tail.spec a n
  | write dst e =>
    simp only [probe, Expr.runWithin_spec, limit, sem]
    by_cases h : (e.run a.env).2 ≤ n
    · simp [h]
    · simp [h, Meter.cap, Usage.tick, Demand.ofGate]; omega
  | test e =>
    by_cases i : immediate e = true
    · simp [probe, i]
    simp only [probe, i, Expr.runWithin_spec, limit, sem, guardCost]
    by_cases h : (e.run a.env).2 ≤ n
    · simp [h]
    · simp [h, Meter.cap, Usage.tick, Demand.ofGate]; omega
  | ret e =>
    have z := e.bounded a.env
    simp only [probe, Expr.runWithin_spec, limit, sem]
    by_cases h : (e.run a.env).2 ≤ n
    · unfold Expr.eval at z
      simp [h, bounded, z]
    · simp [h, Meter.cap, Usage.tick, Demand.ofGate]; omega
  | _ => rfl

/-- The scalar compiler uses primitive, sequence and branch commands.
Every generated loop is a separately certified `repeats` primitive. -/
def runWithin {α β : Type} : Prog Op α β → α → Nat → Nat → Option (β × Usage)
  | .prim op, a, s, n => probe op a s n
  | .seq p q, a, s, n => Meter.seq (runWithin p a s n) (runWithin q) s n
  | .branch p q, c, s, n => c.elim (fun a => runWithin p a s n) (fun a => runWithin q a s n)
  | p, a, s, n => Meter.cap n (p.run sem a s)

theorem runWithin_spec (p : Prog Op α β) (a : α) (s n : Nat) :
    runWithin p a s n = Meter.cap n (p.run sem a s) := by
  induction p generalizing s n with
  | prim op => exact probe_spec op a s n
  | seq p q hp hq =>
    have eq : runWithin q = fun a t m => Meter.cap m (q.run sem a t) :=
      funext fun b => funext fun t => funext (hq b t)
    simp only [runWithin, hp, eq, Prog.run]
    exact Meter.seq_spec _ _ _ _ (straight ..)
  | branch _ _ hl hr =>
    cases a with
    | inl a => exact hl a s n
    | inr a => exact hr a s n
  | _ => rfl

def answer (n : Nat) (p : Prog Op Frame (Limited n))
    (formula : Check { t : Term String // ∀ f : Frame,
      f.signal = .normal → (p.run sem f 0).1.val = t.eval f.env } := failure) : Answer :=
  ⟨n, p.quote price, fun f => p.run sem f 0, fun f => Prog.quote_sound priced p f 0,
    fun f => straight p f 0, fun f => runWithin p f 0, fun f => runWithin_spec p f 0, formula⟩

def Answer.helper (a : Answer) (name : String) (params : List String) : Helper where
  name := name
  params := params
  inferred := a.cost.steps.peak
  run xs :=
    let r := a.exec {params := bind params xs}
    (r.1.val, r.2.steps.peak)
  metered xs := (a.paid {params := bind params xs}).1.1
  within xs n :=
    (a.within {params := bind params xs} n).map fun r => (r.1.val, r.2.steps.peak)
  within_spec xs n := by simp only [a.spec, Meter.cap, limit]; split <;> rfl
  upper := a.upper
  bounded xs := (a.exec {params := bind params xs}).1.property

end V.Scalar.WordCode
