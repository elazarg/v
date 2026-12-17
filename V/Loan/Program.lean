import V.Loan.Compare
import V.Loan.Address

/-!
# Lowering fixed-length loans to the core

A source branch becomes a sum elimination. Every visit uses the core loop,
including heap walks. A resolved earlier function is expanded under a fresh
scope. The quoted symbolic formula is proved equal to the core quote for
every length, before the enclosing pool pays its dispatch.
-/

namespace V.Loan
open Scalar

inductive Block where
  | skip
  | act (a : Action)
  | seq (x y : Block)
  | branch (t : Test) (yes no : Block)
  | loop (kind : Loop) (body : Block)
  | partition (query : Query)
  | inlineCall (call : Call) (body : Block)
  deriving Repr

namespace Block

/-- Every explicit access needs independent positional evidence. The
continuation of a branch or loop cannot retain a temporary binding. -/
def indexOK (g : Bounds) : Block → Bool
  | .skip => true
  | .act a => a.valid g
  | .seq a b => a.indexOK g && b.indexOK g
  | .branch t a b => t.allowed g && a.indexOK (t.bindings g) && b.indexOK g
  | .loop l x => l.allowed g && x.indexOK (l.bindings g)
  | .partition q => free g q.result
  | .inlineCall c x => c.allowed g && x.indexOK []

/-- The executable quote follows the expanded body. The interface quote
stops at each inlined call and uses the callee's published price. -/
def compute (useBills : Bool) : Block → Bound
  | .skip => .lit 0
  | .act a => .lit a.cost
  | .seq x y => (compute useBills x).plus (compute useBills y)
  | .branch t yes no => (Bound.lit t.cost).plus
      ((compute useBills yes).choice (compute useBills no))
  | .loop l body => .add (.mul ((Bound.lit 1).plus (compute useBills body)) l.limit) (.lit l.setup)
  | .partition q => .add (.mul (.lit q.cost) .depth) (.lit 2)
  | .inlineCall c body => (Bound.lit (c.args.cost + 1)).plus
      (if useBills then c.bill else compute useBills body)

def bound (b : Block) := b.compute false

abbrev Program (len : Nat) := Prog (Op len) (State len) (State len)

def compile (len n : Nat) : Block → Program len
  | .skip => .skip
  | .act a => .prim (.act a)
  | .seq x y => .seq (x.compile len n) (.seq (.prim .active) (.branch (y.compile len n) .skip))
  | .branch t yes no => .seq (.prim (.test t)) (.branch (yes.compile len n) (no.compile len n))
  | .loop l body =>
    let visit : Program len := .seq (.prim (.visit l))
      (.branch (.seq (body.compile len n) (.prim (.advance l))) .skip)
    .seq (.prim (.startLoop l))
      (.seq (.first (.loop (l.limit.eval n) visit)) (.prim .endLoop))
  | .inlineCall c body =>
    .seq (.prim (.enter c)) (.seq (.first (body.compile len n)) (.prim (.leave c.result)))
  | .partition q =>
    .seq (.prim (.beginSearch q))
      (.seq (.loop (bits n) (.prim (.probe q))) (.prim (.finishSearch q)))

theorem partition_run (q : Query) {len : Nat} (n : Nat) (s : State len) (space : Nat) :
    (((partition q).compile len n).run sem s space).1 =
      s.report q (Window.seek (s.accepts q) (bits n) ⟨0,s.size q.src⟩).lo := by
  have step (m : Nat) (w : Window) (k : Nat) :
      (Prog.iter ((Prog.prim (.probe (len := len) q)).run sem) m (s,w) k).1 =
        (s, Window.seek (s.accepts q) m w) := by
    induction m generalizing w k with
    | zero => rfl
    | succ m ih =>
      rw [Prog.iter, Prog.thenRun, Window.seek]
      exact ih _ _
  simp only [Prog.run, sem] at step
  simp only [compile, Prog.run, Prog.thenRun, sem, step]

/-- The query returns the first position at which a prefix predicate
fails. The word result saturates at the largest representable position. -/
theorem partition_spec (q : Query) {len n cut : Nat} (s : State len) (space : Nat)
    (shape : ∀ i, i < s.size q.src → (s.accepts q i = true ↔ i < cut))
    (valid : cut ≤ s.size q.src) (bound : s.size q.src ≤ n) :
    (((partition q).compile len n).run sem s space).1 = s.report q cut := by
  rw [partition_run, Window.seek_spec shape valid bound]

private theorem tick_join (a b : Nat) :
    (Usage.tick a).join (.tick b) = .tick (max a b) := by
  simp [Usage.join, Usage.tick, Demand.join, Demand.ofGate, Demand.zero,
    Nat.max_def, Int.max_def]
  split <;> rfl

theorem quote (p : Block) (len n : Nat) :
    (p.compile len n).quote price = Usage.tick (p.bound.eval n) := by
  unfold bound
  have zero : Usage.zero = Usage.tick 0 := rfl
  induction p with
  | skip | act => rfl
  | seq x y hx hy =>
    simp only [compile, Prog.quote, price, hx, hy, zero, tick_join, Nat.max_zero,
      Usage.tick_seq, Nat.zero_add, compute, Bound.eval_plus]
  | branch t yes no hy hn =>
    simp only [compile, Prog.quote, price, hy, hn, tick_join, Usage.tick_seq, compute,
      Bound.eval_plus, Bound.eval_choice, Bound.eval]
  | loop l body ih =>
    simp only [compile, Prog.quote, price, ih, zero, tick_join, Nat.max_zero,
      Usage.tick_seq, Usage.times_tick, Nat.add_zero, compute, Bound.eval, Bound.eval_plus]
    rw [Nat.add_comm l.setup]
  | inlineCall c body ih =>
    simp only [compile, Prog.quote, price, ih, Usage.tick_seq, Nat.add_zero, compute,
      Bound.eval_plus, Bound.eval, Bool.false_eq_true, ite_false]
  | partition q =>
    simp only [compile, Prog.quote, price, Usage.times_tick, Usage.tick_seq, compute, Bound.eval]
    rw [Nat.add_comm 1, Nat.add_assoc]

theorem sound (p : Block) {len : Nat} (n : Nat) (s : State len) (space : Nat) :
    ((p.compile len n).run sem s space).2.Le (Usage.tick (p.bound.eval n)) := by
  rw [← p.quote len n]
  exact Prog.quote_sound priced _ _ _

end Block

structure Func where
  name : String
  target : String
  readers : List String
  params : List String
  returnsWord : Bool
  body : Block
  checked : body.indexOK [] = true
  quote : Quote body.bound
  deriving Repr

def limit (buf : List Word) (readers : List (List Word)) : Nat :=
  readers.foldl (fun n xs => max n xs.length) buf.length

namespace Func

def cost (f : Func) (n : Nat) : Nat := f.quote.bill.eval n

def formula (f : Func) : String := toString f.quote.bill

theorem mono (f : Func) {n m : Nat} (h : n ≤ m) : f.cost n ≤ f.cost m := f.quote.bill.mono h

def initial (f : Func) (buf : List Word) (readers : List (List Word)) (args : List Word) :
    State buf.length :=
  let inputs := f.readers.zip (readers.map List.toArray)
  let scope := Scope.start f.target buf.length inputs f.params args
  ⟨scope, ⟨buf.toArray, List.size_toArray⟩⟩

def execute (f : Func) (buf : List Word) (readers : List (List Word)) (args : List Word) :
    State buf.length × Usage :=
  (f.body.compile buf.length (limit buf readers)).run sem (f.initial buf readers args) 0

def run (f : Func) (buf : List Word) (readers : List (List Word)) (args : List Word) :
    List Word × Word :=
  let s := (f.execute buf readers args).1
  (s.data.toList, s.result)

theorem length (f : Func) (buf readers args) :
    (f.run buf readers args).1.length = buf.length := Vector.length_toList

theorem sound (f : Func) (buf readers args) :
    (f.execute buf readers args).2.Le (Usage.tick (f.cost (limit buf readers))) :=
  (f.body.sound _ _ _).trans (Usage.tick_mono (f.quote.valid _))

end Func

def fits (f : Func) (b : Bound) : Bool := f.quote.bill.fits b

theorem fits_sound {f : Func} {b : Bound} (h : fits f b = true) (n : Nat) :
    f.cost n ≤ b.eval n := Bound.fits_sound h n

end V.Loan
