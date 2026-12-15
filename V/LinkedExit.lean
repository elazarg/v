import V.SourceBinding

namespace V.Pool.LinkedExit
open Linear

/-! The provider consumes a saved cell and asks for one or two slots.
The client may inspect the public reservation, fill all the slots on
success and keep the original array on refusal. -/

def provider (wide : Bool) : OwnFn := {
  name := "prepare", input := .pair "cell" "array", output := "reservation", params := []
  hints := [{ grant := some (.bin .add (.var "capacity") (.lit 8)),
              extra := some (.bin .add (.bin .mul (.lit 2) (.var "capacity")) (.lit 2)),
              frames := some 1 }]
  progress := some (.lit 0)
  body := [.take "unused", .reserve (.lit (if wide then 2 else 1))] }

def client : OwnFn := {
  name := "submit", input := "array", output := "array", params := ["sample"]
  body := [.save (.var "sample"), .call .contract "prepare" [],
    .cases none [("ready", [.fill (.var "sample")]), ("refused", [])]] }

def source (wide : Bool) : Pool := {
  steps := 16, cells := 2, slots := 0, frames := 2,
  owners := [provider wide, client]
  body := [] }

set_option maxRecDepth 4000
set_option maxHeartbeats 600000
set_option smartUnfolding false

def table (b : Bool) : Borrow.Table :=
  (Borrow.link (source b)).toOption.get (by cases b <;> decide +kernel)

theorem linked (b : Bool) : Borrow.link (source b) = .ok (table b) :=
  ok_get _ (by cases b <;> decide +kernel)

def prepare (b : Bool) := (table b).owners[0]'(by cases b <;> decide +kernel)

def submit (b : Bool) : OwnerAt (table b) "submit" 1 .array .array := by
  cases b
  · with_unfolding_all exact .found ((table false).owners[1]'(by decide +kernel)) (by rfl)
  · with_unfolding_all exact .found ((table true).owners[1]'(by decide +kernel)) (by rfl)

theorem checked :
    ∃ result, Replacement.check (prepare false) (prepare true) [] [] = .ok result :=
  ⟨_, ok_get _ (by decide +kernel)⟩

def before : Elaborated 1 .array (.pair .cell .array) := .save (.param 0)

def site (b : Bool) : ContractCall 1 (.pair .cell .array) reservation := by
  refine ⟨prepare b, [], ?_, ?_, ?_, ?_⟩
  · cases b <;> with_unfolding_all rfl
  · cases b <;> with_unfolding_all rfl
  · cases b <;> with_unfolding_all exact #v[]
  · cases b <;> decide +kernel

open Code (Responsive)

/-- Matching the row charges one tick. Only the ready arm consumes
    a pending reservation, while the refused arm keeps its array. -/
def after : Elaborated 1 reservation .array :=
  let done : Elaborated 1 .array .array := .proved Responsive.skip
  let fill : Elaborated 1 .pending .array := .proved (Responsive.fill (.param 0))
  let arms : Elaborated 1 reservation .array :=
    (fill.seq done).branch (done.branch (.proved Responsive.absurd))
  let enter : Elaborated 1 reservation reservation := .proved Responsive.skip
  ((enter.seq arms).charge 0).seq done

/-- The source linker produces this code and its progress allowance. -/
theorem compiled (b : Bool) : (submit b).compiled = before.seq ((site b).elaborate.seq after) := by
  cases b <;> with_unfolding_all rfl

theorem refines : (submit false).compiled.Refines (submit true).compiled := by
  obtain ⟨_, ok⟩ := checked
  exact (site false).refines_between (site true) before after
    (compiled false) (compiled true) ok
    (ContractCall.same_empty _ _ (by with_unfolding_all rfl) (by with_unfolding_all rfl))

/-- The saved cell raises the provider's capacity argument by one.
    The match and the outer dispatch each add one tick. -/
theorem allowance (b : Bool) (w : Word) (x : Buffer) :
    let a := (submit b).allowance #v[w] x
    a.freeCells = 1 ∧ a.grant = x.capacity + 14 ∧ a.frames = 2 := by
  cases b <;> with_unfolding_all
    refine ⟨Form.eval_const 1 (Owned.cells x - 1) #v[w], ?_, rfl⟩
    let price : Upper 1 := .single (.ofForm ((Form.const 14).add .capacity))
    let quote : Upper 1 := price.pass #v[.lit w]
    change (quote.join (quote.join (.single (.const 0)))).eval
      (Owned.cells x - 1) #v[w] = x.capacity + 14
    simp [quote, price, Owned.cells, Nat.add_comm]

/-- The reference quote suffices for every word and every starting
    array in a valid binding, even when the other exit is taken. -/
theorem settled {p : Pool} (plan : Plan p) (env : List Entry)
    (c : OwnerBinding plan.state.store .array .array) (w : Word)
    (fn : c.fn = "submit") (args : c.values = [w.val])
    (space : 1 ≤ p.cells - plan.state.store.cells)
    (steps : c.reads + (Buffer.capacity c.taken.value + 14) ≤ plan.state.free)
    (frames : 2 ≤ p.frames) :
    c.Admitted {plan with functions := table false} env #v[w] (submit false).compiled.code ∧
    c.Admitted {plan with functions := table true} env #v[w] (submit true).compiled.code := by
  obtain ⟨cells, grant, depth⟩ := allowance false w c.taken.value
  rw [← cells] at space
  rw [← grant] at steps
  rw [← depth] at frames
  exact plan.settle_links env c #v[w] (submit false) (submit true) refines fn args
    space steps frames

def sample : Word := ⟨7, by decide⟩

/-- Observe the public tag just before the match. The released cell
    suffices to reserve one slot but the two-slot request is refused. -/
def refused (b : Bool) : Except String Bool := do
  let r ← (before.seq (site b).elaborate).code.run #v[sample] Buffer.empty 1 (fun _ => .ok ())
  return Sum.isRight r.val.out

theorem different_exits : refused false = .ok false ∧ refused true = .ok true := by
  constructor <;> with_unfolding_all rfl

structure Observation where
  words : List Nat
  need : Nat
  spent : Nat
  returned : Nat

/-- Read back the installed owner and the binding's own audit event. -/
def result (b : Bool) : Except String Observation := do
  let plan ← (start (source b) (table b)).append [] (.draw 16)
  let plan ← plan.append [] (.array "a")
  let next ← plan.append [] (.bindOwner "a" "submit" "a" [.lit sample.val])
  let .buffer buf := (← next.state.store.take "a").asset | throw "expected array"
  let event :: _ := (next.execute ()).events | throw "missing call receipt"
  return ⟨buf.data.toList.map Fin.val, event.need, event.spent, event.returned⟩

theorem different_results :
    result false = .ok ⟨[7], 9, 9, 0⟩ ∧ result true = .ok ⟨[], 9, 8, 1⟩ := by
  constructor <;> with_unfolding_all rfl

end V.Pool.LinkedExit
