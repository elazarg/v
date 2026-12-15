import V.LinearComposition
import V.PipeRecovery
import V.SourceBinding

namespace V.Linear
open Owned

/-- Follow only the active variant. Keep duplicate keys so a missing
    capability cannot be paid for by another with the same footprint. -/
def Port.sinkKeys : (a : Port) → a.El → List Nat
  | .array, _ | .pending, _ | .walk, _ | .cell, _ => []
  | .sink, x => [x.key]
  | .pair l r, x => l.sinkKeys x.1 ++ r.sinkKeys x.2
  | .choice _ _ p rest, x => Sum.elim p.sinkKeys rest.sinkKeys x
  | .void, x => Empty.elim x

namespace Code
variable {k j : Nat} {a b c d : Port}

/-- Every returned receipt, including a handled refusal, accounts for
    exactly the input keys. Runs returning `.error` are outside this property. -/
def KeepsSinks (f : Body k a b) : Prop :=
  ∀ xs x space gate r, f.run xs x space gate = .ok r →
    (b.sinkKeys r.val.out).Perm (a.sinkKeys x)

namespace KeepsSinks
variable {f : Body k a b} {g : Body k b c}

theorem skip : (Code.skip : Body k a a).KeepsSinks := by
  intro xs x s gate r run
  cases run
  exact .refl _

theorem absurd : KeepsSinks (k := k) (a := .void) (b := a) Code.absurd :=
  fun _ x => x.elim

theorem swap : (Code.swap : Body k (.pair a b) (.pair b a)).KeepsSinks := by
  intro xs x s gate r run
  cases run
  exact List.perm_append_comm

theorem left : KeepsSinks (k := k) (a := a) (b := .choice name tag a b) Code.left := by
  intro xs x s gate r run
  cases run
  exact .refl _

theorem right : KeepsSinks (k := k) (a := b) (b := .choice name tag a b) Code.right := by
  intro xs x s gate r run
  cases run
  exact .refl _

theorem seq (hf : f.KeepsSinks) (hg : g.KeepsSinks) : (f.seq g).KeepsSinks := by
  intro xs x s gate r run
  cases h : f.run xs x s gate with
  | error => simp [Code.seq, h, bind, Except.bind] at run
  | ok u =>
    let after := fun n => gate (u.val.credit.request n)
    cases h' : g.run xs u.val.out (cells x + s - cells u.val.out) after with
    | error =>
      unfold after at h'
      simp [Code.seq, runNext, h, bind, Except.bind, h'] at run
    | ok v =>
      unfold after at h'
      simp only [Code.seq, runNext, h, h', bind, Except.bind, pure, Except.pure] at run
      cases run
      exact (hg _ _ _ _ _ h').trans (hf _ _ _ _ _ h)

theorem charge (hf : f.KeepsSinks) (frames : Nat) (cost : Nat := 1) :
    (f.charge frames cost).KeepsSinks := by
  intro xs x s gate r run
  cases h : gate cost with
  | error => simp [Code.charge, h, bind, Except.bind] at run
  | ok =>
    cases h' : f.run xs x s (fun n => gate (cost + n)) with
    | error => simp [Code.charge, h, h', bind, Except.bind] at run
    | ok v =>
      simp only [Code.charge, h, h', bind, Except.bind, pure, Except.pure] at run
      cases run
      exact hf _ _ _ _ _ h'

theorem branch {p : Body k a c} (hp : p.KeepsSinks) (hg : g.KeepsSinks) :
    KeepsSinks (a := .choice name tag a b) (b := c) (Code.branch p g) := by
  intro xs x s gate r run
  cases x with
  | inl x =>
    cases h : p.run xs x s gate <;>
      simp only [Code.branch, h, bind, Except.bind, pure, Except.pure] at run <;> cases run
    exact hp _ _ _ _ _ h
  | inr x =>
    cases h : g.run xs x s gate <;>
      simp only [Code.branch, h, bind, Except.bind, pure, Except.pure] at run <;> cases run
    exact hg _ _ _ _ _ h

theorem first (hf : f.KeepsSinks) : (Code.first (c := c) f).KeepsSinks := by
  intro xs x s gate r run
  cases h : f.run xs x.1 s gate <;>
    simp only [Code.first, WithResult.discard, WithResult.first, WithResult.ofBody, h,
      bind, Except.bind, pure, Except.pure, Except.map] at run <;> cases run
  exact (hf _ _ _ _ _ h).append_right _

theorem second (hf : f.KeepsSinks) : (Code.second (c := c) f).KeepsSinks := by
  intro xs x s gate r run
  cases h : f.run xs x.2 s gate <;>
    simp only [Code.second, WithResult.discard, WithResult.second, WithResult.ofBody, h,
      bind, Except.bind, pure, Except.pure, Except.map] at run <;> cases run
  exact (hf _ _ _ _ _ h).append_left _

/-- A different static flow does not affect the identity proof if it
    describes the exact same receipts at every gate. -/
private theorem transfer {p : Body j a b} (hf : f.KeepsSinks)
    (args : Vector Word j → Vector Word k)
    (same : ∀ xs x s gate, (p.run xs x s gate).map Subtype.val =
      (f.run (args xs) x s gate).map Subtype.val) : p.KeepsSinks := by
  intro xs x s gate r run
  have eq := same xs x s gate
  rw [run] at eq
  cases h : f.run (args xs) x s gate with
  | error => rw [h] at eq; contradiction
  | ok u =>
    rw [h] at eq
    have out : r.val = u.val := Except.ok.inj eq
    rw [out]
    exact hf _ _ _ _ _ h

theorem together {p : Body k a c} {q : Body k b d} (hp : p.KeepsSinks) (hq : q.KeepsSinks) :
    (Code.together p q).KeepsSinks :=
  ((hp.first (c := b)).seq (hq.second (c := c))).transfer id (run_together p q)

/-- Contracts allow the parties to change effects and costs within the
    public bounds. The linked provider must still account for its keys. -/
theorem link (hf : f.KeepsSinks) (spec : Interface k) (ok : spec.Accepts a b f.flow)
    (args : Vector (Operand j) k) : (spec.link f ok args).KeepsSinks :=
  hf.transfer (fun xs => args.map (Operand.read xs)) (spec.run_link f ok args)

theorem call (hf : f.KeepsSinks) (args : Vector (Operand j) k) :
    (f.call args).KeepsSinks := by
  apply charge
  apply hf.transfer (fun xs => args.map (Operand.read xs))
  intro xs x s gate
  simp only [Code.withArgs]
  cases f.run (args.map (Operand.read xs)) x s gate <;> rfl

end KeepsSinks
end Code
end V.Linear

namespace V.Pipe
open Linear Owned

/-- A handwritten Lean body that spends nothing and satisfies the
    identity flow, but returns the first capability twice. -/
private def duplicate : Body 0 sinks sinks :=
  ⟨.one (e := { facts.stable := true }), fun _ x _ _ =>
    .ok ⟨⟨(x.1,x.1), 0, 0, 0, 0, 0,
      by change 0 + 0 + 0 = 0 + 0 + 0 + 0; rfl,
      by change 1 + 1 ≤ 1 + 1 + _; omega, Nat.zero_le _, 0, Nat.zero_le _⟩,
      _, _, List.mem_cons_self, Path.same_rel, by simp [Effect.Covers]; exact Nat.le_refl _,
      by simp [Facts.Holds]; rfl⟩⟩

theorem duplicate_control :
    Code.Portable (Linear.Code.skip (k := 0) (A := sinks.El)) duplicate ∧ ¬duplicate.KeepsSinks := by
  constructor
  · exact ⟨rfl, .ofResponsive Code.Responsive.skip, fun _ _ _ _ => ⟨_, fun _ _ => rfl⟩⟩
  intro bad
  have keys := bad #v[] Routes.start.pair 0 (fun _ => .ok ()) _ rfl
  change List.Perm [0, 0] [0, 1] at keys
  have absent := keys.mem_iff.mpr (show 1 ∈ [0, 1] by decide)
  simp at absent

/-- On the host's original pair the multiset invariant implies precisely
    the two allowed orders checked by Routes.receive. -/
theorem Routes.valid_of_perm (routes : Routes) (out : Sink × Sink)
    (kept : (sinks.sinkKeys out).Perm (sinks.sinkKeys routes.pair)) :
    out = (⟨0⟩, ⟨1⟩) ∨ out = (⟨1⟩, ⟨0⟩) := by
  obtain ⟨⟨a⟩,⟨b⟩⟩ := out
  have ha : 0 ∈ sinks.sinkKeys routes.pair := by
    rcases routes.valid with h | h <;> rw [h] <;> decide
  have hb : 1 ∈ sinks.sinkKeys routes.pair := by
    rcases routes.valid with h | h <;> rw [h] <;> decide
  have zero : 0 ∈ [a, b] := kept.mem_iff.mpr ha
  have one : 1 ∈ [a, b] := kept.mem_iff.mpr hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at zero one
  rcases zero with h|h <;> rcases one with h'|h' <;> first | omega | simp [← h, ← h']

namespace Redirect

/-- The public row and first policy from examples/io/redirect.vlib.
    Only these two declarations participate in this linking proof. -/
def recovery : LinearType := {
  name := "Recovery", publicCases := true
  cases := [("Retry", .pair "sink" "sink"), ("Stop", .pair "sink" "sink")] }

def reroute : OwnFn := {
  name := "reroute", input := .pair "sink" "sink", output := "Recovery"
  params := ["sent", "remaining"]
  hints := [{grant := some (.lit 8), extra := some (.lit 0),
             growth := some (.lit 0), frames := some 1}]
  progress := some (.lit 0)
  body := [.reorder (.pair "active" "spare") (.pair "spare" "active"),
           .wrap "Recovery" "Retry"] }

def source : Pool := {
  steps := 8, cells := 2, slots := 0, frames := 1, body := []
  types := [recovery], owners := [reroute] }

abbrev stop := Port.choice "Recovery" "Stop" sinks .void
abbrev row := Port.choice "Recovery" "Retry" sinks stop

set_option maxRecDepth 4000
set_option maxHeartbeats 600000
set_option smartUnfolding false

def table : Borrow.Table :=
  (Borrow.link source).toOption.get (by decide +kernel)

theorem linked : Borrow.link source = .ok table := Pool.ok_get _ (by decide +kernel)

def policy : Pool.OwnerAt table "reroute" 2 sinks row := by
  with_unfolding_all exact .found table.owners[0] (by rfl)

private def exchange : Body 2 sinks sinks :=
  let r := (Linear.Code.reorder 2 sinks (.pair "active" "spare") (.pair "spare" "active")).toOption.get
    (by decide +kernel)
  show Body 2 sinks sinks from r.2.val

private theorem exchange_keys : exchange.KeepsSinks := by
  intro xs x s gate r run
  have swapped : ∃ q, exchange.run xs x s gate = .ok q ∧ q.val.out = (x.2, x.1) := by
    with_unfolding_all exact ⟨_, rfl, rfl⟩
  obtain ⟨q, h, out⟩ := swapped
  rw [run] at h
  cases h
  rw [out]
  exact List.perm_append_comm

private def wrap : Body 2 sinks row := Linear.Code.left (k := 2) (A := sinks.El) (B := stop.El)

theorem preserves : policy.compiled.code.KeepsSinks := by
  have eq : policy.compiled.code = (exchange.charge 0).seq
      ((wrap.charge 0).seq Linear.Code.skip) := by with_unfolding_all rfl
  rw [eq]
  have inject : wrap.KeepsSinks :=
    Linear.Code.KeepsSinks.left (k := 2) (a := sinks) (b := stop) (name := "Recovery") (tag := "Retry")
  exact (exchange_keys.charge 0).seq ((inject.charge 0).seq .skip)

/-- Both Retry and Stop hand the pair back to the driver. -/
def returned : row.El → Sink × Sink := Sum.elim id (Sum.elim id Empty.elim)

/-- A successful dispatch of this compiled policy satisfies the exact
    identity check on the host, for every argument vector and gate. -/
theorem valid_after (xs : Vector Word 2) (routes : Routes) (s : Nat)
    (gate : Nat → Except String Unit) (r)
    (run : (policy.compiled.code.charge 1).run xs routes.pair s gate = .ok r) :
    returned r.val.out = (⟨0⟩, ⟨1⟩) ∨ returned r.val.out = (⟨1⟩, ⟨0⟩) := by
  apply routes.valid_of_perm
  have keys (out : row.El) : sinks.sinkKeys (returned out) = row.sinkKeys out := by
    rcases out with value | value | impossible
    · rfl
    · rfl
    · exact impossible.elim
  rw [keys]
  exact preserves.charge 1 1 xs _ s gate r run

end Redirect
end V.Pipe
