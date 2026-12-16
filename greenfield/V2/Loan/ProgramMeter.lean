import V2.ScalarMeter

/-!
# Metering programs with fixed primitive charges

Loans and streams select a path at run time, but the step price of each
primitive on that path is known before any of its expressions run.
Check that price first and pass only the remaining steps to the next
command. Both compilers begin every loop iteration with a charged probe
or cursor advance.
-/

namespace V2.ProgramMeter
open Scalar.Meter

abbrev Rate (Op : Type → Type → Type) := ∀ {α β}, Op α β → Nat

variable {Op : Type → Type → Type} {α β : Type}

/-- The price of a single primitive is exact, even if the primitive
itself executes a helper with an upper bound on internal work. -/
def Exact (sem : Sem Op) (rate : Rate Op) : Prop :=
  ∀ {A B : Type} (op : Op A B) a s, (sem op a s).2 = Usage.tick (rate op)

variable {sem : Sem Op} {rate : Rate Op}

private theorem straight (ok : Exact sem rate) (p : Prog Op α β) (a : α) (s : Nat) :
    Straight (p.run sem a s).2 := by
  induction p generalizing s with
  | prim op => rw [Prog.run, ok]; exact tick _
  | seq p q hp hq => exact (hp a s).seq (hq _ _)
  | first _ ih => exact ih _ _
  | branch _ _ left right => cases a with
    | inl a => exact left a s
    | inr a => exact right a s
  | loop n p ih => exact straight_iter _ ih n a s
  | call p ih =>
    have h := ih a s
    simp only [Straight, Prog.run, Usage.invoke, Demand.ofGate, Demand.seq] at *
    omega
  | _ => first | exact tick _ | rfl

def run (sem : Sem Op) (rate : Rate Op) {α β} :
    Prog Op α β → α → Nat → Nat → Option (β × Usage)
  | .prim op, a, s, fuel =>
    if rate op ≤ fuel then some (sem op a s) else none
  | .seq p q, a, s, fuel =>
    seq (run sem rate p a s fuel) (run sem rate q) s fuel
  | .first p, (a,b), s, fuel =>
    (run sem rate p a s fuel).map fun r => ((r.1,b), r.2)
  | .branch p q, choice, s, fuel =>
    choice.elim (fun a => run sem rate p a s fuel) (fun a => run sem rate q a s fuel)
  | .loop n p, a, s, fuel =>
    iterWithin (fun _ => true) (run sem rate p) n a s fuel .zero
  | .call p, a, s, fuel =>
    if fuel = 0 then none
    else (run sem rate p a s (fuel-1)).map fun r => (r.1, r.2.invoke)
  -- Only wire rearrangements, skip and explicit ticks remain.
  | p, a, s, fuel => cap fuel (p.run sem a s)

private theorem invoke_peak (u : Usage) : u.invoke.steps.peak = u.steps.peak + 1 := by
  simp [Usage.invoke, Demand.seq, Demand.ofGate]
  omega

theorem run_spec (ok : Exact sem rate) (p : Prog Op α β) (a : α) (s fuel : Nat) :
    run sem rate p a s fuel = cap fuel (p.run sem a s) := by
  induction p generalizing s fuel with
  | prim op =>
    rw [run, Prog.run, cap, ok op a s]
    rfl
  | seq p q hp hq =>
    have eq : run sem rate q = fun a t n => cap n (q.run sem a t) :=
      funext fun b => funext fun t => funext (hq b t)
    simp only [run, hp, eq, Prog.run]
    exact seq_spec _ _ _ _ (straight ok ..)
  | first p ih =>
    obtain ⟨a,b⟩ := a
    by_cases h : (p.run sem a s).2.steps.peak ≤ fuel <;> simp [run, ih, Prog.run, cap, h]
  | branch p q hp hq => cases a with
    | inl x => exact hp x s fuel
    | inr y => exact hq y s fuel
  | loop n p ih =>
    rw [run, Prog.run, iterWithin_spec _ _ _ (straight ok p) (by simp) ih]
    simp
  | call p ih =>
    cases fuel with
    | zero => simp [run, Prog.run, cap, invoke_peak]
    | succ n =>
      by_cases h : (p.run sem a s).2.steps.peak ≤ n <;>
        simp [run, ih, Prog.run, cap, invoke_peak, h]
  | _ => rfl

theorem fits (ok : Exact sem rate) (p : Prog Op α β) (a : α) (s fuel : Nat) :
    (run sem rate p a s fuel).isSome = true ↔ (p.run sem a s).2.steps.peak ≤ fuel := by
  simp [run_spec ok, cap]

end V2.ProgramMeter
