import V2.Stable

/-!
# Metered evaluation of storage terms

A receipt is evidence about the reference interpreter and its history.
Exhausting the checker's own allowance never establishes a V-level result.
Scalar, loan and stream meters can check the remaining draw before execution.
-/
namespace V2.Evaluate
open Store

abbrev Code := Prog Op

structure Receipt (p : Code α β) (a : α) (s : Nat) where
  out : β × Usage
  log : List Event
  left : Nat
  exactRun : p.run sem a s = out
  exactLog : p.history sem observe a s = log

def allowance := 6000000
def editLimit := 250000

private def spend (fuel n : Nat) : Except String Nat :=
  if n ≤ fuel then .ok (fuel - n)
  else .error "inconclusive: checker work limit reached"

/-- Buffer contents are lists. A push, trim or append revisits the
existing prefix even when V's abstract allocation is unchanged. Charge
one checker unit per pair of old words and one per new suffix word. -/
private def copyCost (b : Buffer) (width : Nat := 0) :=
  (b.data.length + 1) / 2 + width

private def before : {α β : Type} → Op α β → α → Option Nat → Nat → Except String Nat
  | _, _, .edit (a := k) e, x, steps, fuel => do
    -- Constant prices need no traversal of the live owners.
    let price := match e.formula with
      | .lit n => n
      | _ => e.price (k.measure.size x)
    let cap := min editLimit fuel
    if let some test := e.preflight then
      let limit := min cap (steps.getD cap)
      if price > limit && !test x limit then
        if steps.any (· ≤ cap) then throw s!"word evaluation exceeds {limit} available steps"
        throw s!"inconclusive: word evaluation exceeds checker limit of {limit} steps"
      return fuel
    else
      if price > cap then
        throw s!"inconclusive: edit ceiling {price} exceeds checker limit of {cap} steps"
      return fuel
  | _, _, .push _, b, _, fuel | _, _, .pushWord, (b,_), _, fuel
  | _, _, .trim, b, _, fuel => spend fuel (copyCost b)
  | _, _, .write, (p,_), _, fuel | _, _, .fill _, p, _, fuel
  | _, _, .fillSaved, (p,_), _, fuel => spend fuel (copyCost p.buf p.width)
  | _, _, _, _, _, fuel => .ok fuel

/-- Preflight bounds an edit before execution. Debit the actual receipt
afterwards, so repeated cold branches cannot exhaust the work allowance
on the strength of their static ceilings alone. -/
private def debitEdit : {α β : Type} → Op α β → Usage → Nat → Except String Nat
  | _, _, .edit _, u, fuel => spend fuel u.steps.peak
  | _, _, _, _, fuel => .ok fuel

private def after (u : Usage) (steps : Option Nat) := steps.map u.steps.remaining

private def chain {x : Code α β} {y : Code β γ} {a : α} {s : Nat}
    (first : Receipt x a s)
    (second : Receipt y first.out.1 (first.out.2.cells.remaining s)) :
    Receipt (.seq x y) a s :=
  ⟨(second.out.1, first.out.2.seq second.out.2), first.log ++ second.log, second.left,
    by simp only [Prog.run,Prog.thenRun,first.exactRun,second.exactRun],
    by simp only [Prog.history,first.exactRun,first.exactLog,second.exactLog]⟩

abbrev Execute (p : Code α β) :=
  (a : α) → (s : Nat) → Option Nat → Nat → Except String (Receipt p a s)

private def many (p : Code α α) (step : Execute p) : (n : Nat) → Execute (.loop n p)
  | 0, a, _, _, fuel => .ok ⟨(a,.zero),[],fuel,rfl,rfl⟩
  | n+1, a, s, steps, fuel => do
    let x ← step a s steps fuel
    let y ← many p step n x.out.1 (x.out.2.cells.remaining s) (after x.out.2 steps) x.left
    let r := chain x y
    return ⟨r.out,r.log,r.left,r.exactRun,r.exactLog⟩

def run {α β} : (p : Code α β) → Execute p
  | .prim op, a, s, steps, fuel => do
    let left ← before op a steps (← spend fuel 1)
    let r := sem op a s
    return ⟨r,(observe op a s r).toList,← debitEdit op r.2 left,rfl,rfl⟩
  | .seq x y, a, s, steps, fuel => do
    let r ← run x a s steps fuel
    let t ← run y r.out.1 (r.out.2.cells.remaining s) (after r.out.2 steps) r.left
    return chain r t
  | .first p, (a,b), s, steps, fuel => do
    let r ← run p a s steps fuel
    return ⟨((r.out.1,b),r.out.2), r.log,r.left,by simp [Prog.run,r.exactRun],r.exactLog⟩
  | .branch x _, .inl a, s, steps, fuel => do
    let r ← run x a s steps fuel
    return ⟨r.out,r.log,r.left,r.exactRun,r.exactLog⟩
  | .branch _ y, .inr b, s, steps, fuel => do
    let r ← run y b s steps fuel
    return ⟨r.out,r.log,r.left,r.exactRun,r.exactLog⟩
  | .loop n p, a, s, steps, fuel => many p (run p) n a s steps fuel
  | .call p, a, s, steps, fuel => do
    let r ← run p a s (steps.map (· - 1)) fuel
    return ⟨(r.out.1,r.out.2.invoke),r.log,r.left,by simp [Prog.run,r.exactRun],r.exactLog⟩
  | .tick n, a, _, _, fuel => do
    -- An explicit charge takes constant work, independent of its value.
    return ⟨(a,.tick n),[],← spend fuel 1,rfl,rfl⟩
  | p, a, s, _, fuel => do
    let t := p.trace sem observe a s
    return ⟨t.1,t.2,← spend fuel 1,by simp [t,Prog.trace_eq],by simp [t,Prog.trace_eq]⟩

/-- Reuse the longest refusal-free prefix on the sequence spine. The saved
state and event log are valid at every larger size by the stability lemma. -/
structure Plan (p : Code α β) (a : α) (s : Nat) where
  first : Receipt p a s
  again : (t : Nat) → s ≤ t → Nat → Except String (Receipt p a t)

private def cache {p : Code α β} {a : α} {s : Nat} (r : Receipt p a s)
    (retry : (t : Nat) → s ≤ t → Nat → Except String (Receipt p a t)) : Plan p a s :=
  if h : Clear r.log then
    ⟨r,fun _ le fuel =>
      have same := stable p a le (r.exactLog.symm ▸ h)
      .ok ⟨r.out,r.log,fuel,same.1.trans r.exactRun,same.2.trans r.exactLog⟩⟩
  else ⟨r,retry⟩

def prepare {α β} : (p : Code α β) → (a : α) → (s : Nat) → Option Nat → Nat →
    Except String (Plan p a s)
  | .seq x y, a, s, steps, fuel => do
    let prior ← prepare x a s steps fuel
    let finish {t} (r : Receipt x a t) : Except String (Receipt (.seq x y) a t) := do
      let next ← run y r.out.1 (r.out.2.cells.remaining t) (after r.out.2 steps) r.left
      pure (chain r next)
    let first ← finish prior.first
    return cache first (fun t le more => (prior.again t le more).bind finish)
  | p, a, s, steps, fuel => do
    let r ← run p a s steps fuel
    return cache r (fun t _ more => run p a t steps more)

end V2.Evaluate
