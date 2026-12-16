import V2.Core
import V2.Scalar

/-! A stream is a pure, bounded visit over immutable readers. The same program
computes the planned output and the words written after admission. -/
namespace V2.Stream
open Scalar

abbrev Readers := List (List Word)

private def readAt (rs : Readers) (i : Nat) : List Word := rs[i]?.getD []

private theorem length_readAt (rs : Readers) (i n : Nat)
    (h : ∀ xs ∈ rs, xs.length ≤ n) : (readAt rs i).length ≤ n := by
  unfold readAt
  cases he : rs[i]? with
  | none => exact Nat.zero_le _
  | some xs => exact h xs (List.mem_of_getElem? he)

/-- A separate cursor for each lexical scan. The output stack is reversed. -/
structure Frame where
  vars : List (String × Word)
  output : List Word := []
  cursors : List (List Word × List Word) := []

def Frame.env (f : Frame) : Env := fun name => (f.vars.lookup name).getD 0

def Frame.write (f : Frame) (name : String) (x : Word) : Frame :=
  { f with vars := (name,x) :: f.vars.filter (·.1 != name) }

inductive Scan where
  | each (i : Nat) (x : String)
  | zip (i j : Nat) (x y : String)
  | merge (i j : Nat) (x y : String) (prefer : Expr) (item : String)

def Scan.inputs (rs : Readers) : Scan → List Word × List Word
  | .each i _ => (readAt rs i, [])
  | .zip i j .. | .merge i j .. => (readAt rs i, readAt rs j)

/-- Zip stops on the shorter input. Merge always consumes exactly one head. -/
def Scan.visits (rs : Readers) : Scan → Nat
  | .each i _ => (readAt rs i).length
  | .zip i j .. => min (readAt rs i).length (readAt rs j).length
  | .merge i j .. => (readAt rs i).length + (readAt rs j).length

def Scan.factor : Scan → Nat
  | .merge .. => 2
  | _ => 1

theorem Scan.visits_le (scan : Scan) (rs : Readers) (n : Nat)
    (h : ∀ xs ∈ rs, xs.length ≤ n) : scan.visits rs ≤ scan.factor * n := by
  have bounded := fun i => length_readAt rs i n h
  cases scan with
  | each i _ => simpa [visits, factor] using bounded i
  | zip i j _ _ =>
    simpa [visits, factor] using
      Nat.le_trans (Nat.min_le_left (readAt rs i).length (readAt rs j).length) (bounded i)
  | merge i j _ _ _ _ => simpa [visits, factor, Nat.two_mul] using Nat.add_le_add (bounded i) (bounded j)

def Scan.advance (scan : Scan) (f : Frame) : Frame := Id.run do
  let (l,r) :: rest := f.cursors | return f
  let next := fun a b => { f with cursors := (a,b) :: rest }
  match scan with
  | .each _ x => return (next l.tail []).write x (l.headD 0)
  | .zip _ _ x y => return ((next l.tail r.tail).write x (l.headD 0)).write y (r.headD 0)
  | .merge _ _ x y prefer item =>
    let compare := ((f.write x (l.headD 0)).write y (r.headD 0)).env
    if r.isEmpty || (!l.isEmpty && prefer.eval compare != 0) then
      return (next l.tail r).write item (l.headD 0)
    else
      return (next l r.tail).write item (r.headD 0)

def Scan.stepCost : Scan → Nat
  | .each .. => 1
  | .zip .. => 2
  | .merge _ _ _ _ prefer _ => 2 + prefer.cost

inductive Act where
  | assign (key : String) (e : Expr)
  | emit (e : Expr)
  | enter (inputs : List Word × List Word)
  | advance (scan : Scan)
  | leave

def Act.apply (f : Frame) : Act → Frame
  | .assign key e => f.write key (e.eval f.env)
  | .emit e => { f with output := e.eval f.env :: f.output }
  | .enter inputs => { f with cursors := inputs :: f.cursors }
  | .advance scan => scan.advance f
  | .leave => { f with cursors := f.cursors.tail }

def Act.cost : Act → Nat
  | .assign _ e | .emit e => e.cost + 1
  | .enter .. => 1
  | .advance scan => scan.stepCost
  | .leave => 0

def Act.count : Act → Nat
  | .emit _ => 1
  | _ => 0

inductive Test where
  | cond (e : Expr)
  | probe (i : Nat) (e : Expr) (key : String)

def Test.choose (rs : Readers) (f : Frame) : Test → Sum Frame Frame
  | .cond e => if e.eval f.env != 0 then .inl f else .inr f
  | .probe i e key =>
    match (readAt rs i)[(e.eval f.env).toNat]? with
    | some x => .inl (f.write key x)
    | none => .inr f

def Test.cost : Test → Nat
  | .cond e => WordCode.guardCost e e.cost
  | .probe _ e _ => e.cost + 2

inductive Op : Type → Type → Type where
  | step (a : Act) : Op Frame Frame
  | test (rs : Readers) (g : Test) : Op Frame (Sum Frame Frame)

def sem : Sem Op
  | _, _, .step a, f, _ => (a.apply f, .tick a.cost)
  | _, _, .test rs g, f, _ => (g.choose rs f, .tick g.cost)

/-- One symbolic expression serves both numerical evaluation and printing. -/
inductive Formula where
  | affine (slope base : Nat)
  | add (a b : Formula)
  | worst (a b : Formula)
  | visits (factor : Nat) (each : Formula)

def Formula.lit (k : Nat) : Formula := .affine 0 k

def Formula.eval (n : Nat) : Formula → Nat
  | .affine k c => k * n + c
  | .add a b => eval n a + eval n b
  | .worst a b => max (eval n a) (eval n b)
  | .visits k a => k * n * eval n a

theorem Formula.mono (f : Formula) {n m : Nat} (h : n ≤ m) : f.eval n ≤ f.eval m := by
  induction f with
  | affine k c => exact Nat.add_le_add_right (Nat.mul_le_mul_left k h) c
  | add _ _ ih ik => exact Nat.add_le_add ih ik
  | worst _ _ ih ik => simp only [eval]; omega
  | visits k _ ih => exact Nat.mul_le_mul (Nat.mul_le_mul_left k h) ih

inductive Block where
  | skip
  | step (a : Act)
  | seq (a b : Block)
  | branch (g : Test) (yes no : Block)
  | scan (source : Scan) (body : Block)

def Block.code (rs : Readers) : Block → Prog Op Frame Frame
  | .skip => .skip
  | .step a => .prim (.step a)
  | .seq a b => .seq (code rs a) (code rs b)
  | .branch g yes no => .seq (.prim (.test rs g)) (.branch (code rs yes) (code rs no))
  | .scan s body =>
    .seq (.prim (.step (.enter (s.inputs rs))))
      (.seq (.loop (s.visits rs) (.seq (.prim (.step (.advance s))) (code rs body)))
        (.prim (.step .leave)))

def Block.bound (work : Bool) : Block → Formula
  | .skip => .lit 0
  | .step a => .lit (if work then a.cost else a.count)
  | .seq a b => .add (bound work a) (bound work b)
  | .branch g yes no => .add (.lit (if work then g.cost else 0))
      (.worst (bound work yes) (bound work no))
  | .scan s body => .add (.lit (if work then 1 else 0))
      (.visits s.factor (.add (.lit (if work then s.stepCost else 0)) (bound work body)))

structure Func where
  name : String
  target : String
  readers : List String
  params : List String
  returnsWord : Bool
  body : Block

def Func.start (f : Func) (rs : Readers) (args : List Word) : Frame :=
  let sizes := (f.readers.zip rs).map fun (key,xs) => ("len(" ++ key ++ ")", BitVec.ofNat 32 xs.length)
  { vars := f.params.zip args ++ sizes }

def Func.pass (f : Func) (rs : Readers) (args : List Word) : Frame × Usage :=
  (f.body.code rs).run sem (f.start rs args) 0

def Func.run (f : Func) (rs : Readers) (args : List Word) : List Word × Word :=
  let result := (f.pass rs args).1
  (result.output.reverse, result.env "$result")

def Func.cost (f : Func) (n : Nat) := (f.body.bound true).eval n

def Func.width (f : Func) (n : Nat) := (f.body.bound false).eval n

theorem Func.mono (f : Func) {n m : Nat} (h : n ≤ m) : f.cost n ≤ f.cost m :=
  Formula.mono _ h

theorem Func.width_mono (f : Func) {n m : Nat} (h : n ≤ m) : f.width n ≤ f.width m :=
  Formula.mono _ h

end V2.Stream
