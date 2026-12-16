import V2.Admission
import V2.Store

/-!
# Observing a run

An observer sees one primitive's input, free-cell allowance and receipt.
It can record a single event or remain silent. The specification lists
events in execution order. The executable threads an accumulator through
the chosen path, evaluates each primitive once and reverses the log once.
Tracing is for replay after admission and has no effect on V charges.
-/

namespace V2

abbrev Observer (Op : Type → Type → Type) (E : Type) :=
  ∀ {α β : Type}, Op α β → α → Nat → β × Usage → Option E

namespace Prog

variable {Op : Type → Type → Type} {E α β γ : Type}

def historyLoop (step : α → Nat → α × Usage) (record : α → Nat → List E) :
    Nat → α → Nat → List E
  | 0, _, _ => []
  | n+1, a, s =>
    let r := step a s
    record a s ++ historyLoop step record n r.1 (r.2.cells.remaining s)

/-- In a sequence the suffix sees the exact output and remaining storage
of the prefix. Only the chosen arm contributes events. -/
def history (sem : Sem Op) (watch : Observer Op E) {α β : Type} :
    Prog Op α β → α → Nat → List E
  | .skip, _, _ | .tick _, _, _ | .swap, _, _ | .unit, _, _ | .ununit, _, _
  | .dist, _, _ | .assoc, _, _ | .inl, _, _ | .inr, _, _ => []
  | .prim op, a, s => (watch op a s (sem op a s)).toList
  | .seq x y, a, s =>
    let r := x.run sem a s
    x.history sem watch a s ++ y.history sem watch r.1 (r.2.cells.remaining s)
  | .first x, (a,_), s => x.history sem watch a s
  | .branch x y, choice, s =>
    choice.elim (fun a => x.history sem watch a s) (fun b => y.history sem watch b s)
  | .loop n body, a, s => historyLoop (body.run sem) (body.history sem watch) n a s
  | .call body, a, s => body.history sem watch a s

private abbrev Log (α E : Type) := (α × Usage) × List E

private def nextLog (x : Log β E) (k : β → Nat → List E → Log γ E) (s : Nat) : Log γ E :=
  let t := k x.1.1 (x.1.2.cells.remaining s) x.2
  ((t.1.1, x.1.2.seq t.1.2), t.2)

private def loopLog (step : α → Nat → List E → Log α E) : Nat → α → Nat → List E → Log α E
  | 0, a, _, acc => ((a, .zero), acc)
  | n+1, a, s, acc => nextLog (step a s acc) (loopLog step n) s

private def record (sem : Sem Op) (watch : Observer Op E) {α β : Type} :
    Prog Op α β → α → Nat → List E → Log β E
  | .prim op, a, s, acc =>
    let r := sem op a s
    (r, match watch op a s r with | some e => e :: acc | none => acc)
  | .seq x y, a, s, acc => nextLog (record sem watch x a s acc) (record sem watch y) s
  | .first x, (a,c), s, acc =>
    let t := record sem watch x a s acc
    (((t.1.1, c), t.1.2), t.2)
  | .branch x y, choice, s, acc =>
    choice.elim (fun a => record sem watch x a s acc) (fun b => record sem watch y b s acc)
  | .loop n body, a, s, acc => loopLog (record sem watch body) n a s acc
  | .call body, a, s, acc =>
    let t := record sem watch body a s acc
    ((t.1.1, t.1.2.invoke), t.2)
  | p, a, s, acc => (p.run sem a s, acc)

private theorem record_eq (sem : Sem Op) (watch : Observer Op E) (p : Prog Op α β)
    (a : α) (s : Nat) (acc : List E) :
    record sem watch p a s acc = (p.run sem a s, (p.history sem watch a s).reverse ++ acc) := by
  induction p generalizing s acc with
  | skip | tick | swap | unit | ununit | dist | assoc | inl | inr => rfl
  | prim op =>
    simp only [record, history, run]
    cases watch op a s (sem op a s) <;> rfl
  | seq x y ih ik =>
    simp only [record, history, run, ih, ik, nextLog, thenRun, List.reverse_append, List.append_assoc]
  | first x ih =>
    obtain ⟨a, c⟩ := a
    simp only [record, history, run, ih]
  | branch x y ih ik =>
    cases a with
    | inl a => exact ih a s acc
    | inr b => exact ik b s acc
  | loop n body ih =>
    rw [record, run, history]
    induction n generalizing a s acc with
    | zero => rfl
    | succ n hk =>
      simp only [loopLog, historyLoop, iter, nextLog, thenRun, ih, hk,
        List.reverse_append, List.append_assoc]
  | call body ih => simp only [record, history, run, ih]

def trace (sem : Sem Op) (watch : Observer Op E) (p : Prog Op α β) (a : α) (s : Nat) :
    (β × Usage) × List E :=
  let t := record sem watch p a s []
  (t.1, t.2.reverse)

theorem trace_eq (sem : Sem Op) (watch : Observer Op E) (p : Prog Op α β) (a : α) (s : Nat) :
    p.trace sem watch a s = (p.run sem a s, p.history sem watch a s) := by
  simp [trace, record_eq]

theorem trace_admitted {sem : Sem Op} (h : Valid sem) (watch : Observer Op E)
    (p : Prog Op α β) (a : α) (b : Budget) {out : β × Usage}
    (ok : p.admit sem a b = some out) :
    p.trace sem watch a b.cells = (out, p.history sem watch a b.cells) := by
  rw [trace_eq, ((admit_iff h _ _ _ _).mp ok).1]

end Prog

namespace Store

inductive Event where
  | drop (b : Buffer)
  | ready (width : Nat)
  /-- Extra cells needed to turn this refusal into a successful reservation
  for this input while holding all earlier choices fixed. -/
  | refused (width shortfall : Nat)
  deriving Repr, DecidableEq

def observe : Observer Op Event
  | _, _, .drop, b, _, _ => some (.drop b)
  | _, _, .request limit, (b,x), s, r =>
    let width := min x.toNat limit
    some (r.1.elim (fun _ => .ready width) (fun _ => .refused width (b.required width - s)))
  | _, _, .reserve width, b, s, r =>
    some (r.1.elim (fun _ => .ready width) (fun _ => .refused width (b.required width - s)))
  | _, _, _, _, _, _ => none

def events (p : Prog Op Unit Unit) (cells : Nat) : List Event :=
  (p.trace sem observe () cells).2

def Event.buffer? : Event → Option Buffer
  | .drop b => some b
  | _ => none

def drops (p : Prog Op Unit Unit) (cells : Nat) : List Buffer :=
  (events p cells).filterMap Event.buffer?

theorem events_eq (p : Prog Op Unit Unit) (cells : Nat) :
    events p cells = p.history sem observe () cells := by rw [events, Prog.trace_eq]

theorem drops_eq (p : Prog Op Unit Unit) (cells : Nat) :
    drops p cells = (p.history sem observe () cells).filterMap Event.buffer? := by
  rw [drops, events_eq]

end Store
end V2
