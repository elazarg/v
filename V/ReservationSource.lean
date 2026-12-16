import V.LinearChecker

namespace V.Linear.ReservationSemantics.Source
open Owned

/-- Both versions list the refusal arm first. The source dispatcher must
    bind each payload by its tag, independently of declaration order. -/
def provider (fill : Bool) : OwnFn := {
  name := "request", input := "array", output := "array", params := ["width", "value"]
  body := [.reserve (.var "width"), .cases none
    [("refused", []), ("ready", [if fill then .fill (.var "value") else .cancel])]] }

set_option smartUnfolding false
set_option maxRecDepth 4000
set_option maxHeartbeats 380000

def table (fill : Bool) :=
  (Linear.compile [] [provider fill]).toOption.get (by cases fill <;> decide +kernel)

theorem compiled (fill : Bool) : Linear.compile [] [provider fill] = .ok (table fill) := by
  have ok (r : Except String (List Function)) (h : r.toOption.isSome) : r = .ok (r.toOption.get h) := by
    cases r <;> first | rfl | contradiction
  exact ok _ (by cases fill <;> decide +kernel)

def checked (fill : Bool) := (table fill)[0]'(by cases fill <;> decide +kernel)

/-- The source has two arguments, an array input and an array output.
    Include the dispatch step and its frame in the observation. -/
def entry (fill : Bool) : Code 2 Buffer Buffer := by
  cases fill
  · with_unfolding_all exact (checked false).body.charge 1
  · with_unfolding_all exact (checked true).body.charge 1

private def width : Operand 2 := .param 0
private def sample : Operand 2 := .param 1

def expected (fill : Bool) : Model 2 :=
  let finish := (Model.close (if fill then some sample else none)).seq Model.skip
  let handle := ((finish.select Model.skip).charge 0).seq Model.skip
  let request := (Model.reserve width).seq handle
  request.charge 1

private def closeCode (fill : Bool) : Code 2 Pending Buffer :=
  if fill then Code.fill sample else Code.cancel

private theorem close_ok (fill : Bool) :
    Implements (closeCode fill) (Model.close (if fill then some sample else none)) := by
  cases fill
  · exact Implements.cancel
  · exact Implements.fill sample

private def implementation (fill : Bool) : Code 2 Buffer Buffer :=
  let ready := (closeCode fill).seq Code.skip
  let branches := Code.branch ready (Code.branch (Code.skip (A := Buffer)) Code.absurd)
  let handle := ((Code.skip.seq branches).charge 0).seq Code.skip
  let request := (Code.reserve width).seq handle
  request.charge 1

private theorem implementation_ok (fill : Bool) :
    Implements (implementation fill) (expected fill) := by
  have ready := (close_ok fill).seq Implements.skip
  have branches := ready.select (Implements.skip (A := Buffer))
  have dispatch := Implements.skip.seq branches
  rw [Model.skip_seq] at dispatch
  have handle := (dispatch.charge 0).seq Implements.skip
  have request := (Implements.reserve width).seq handle
  exact request.charge 1

/-- For these two source programs, every input buffer, argument vector,
    free-space allowance and gate has the modelled result or gate error. -/
theorem compile_adequate (fill : Bool) :
    Linear.compile [] [provider fill] = .ok (table fill) ∧
    Implements (entry fill) (expected fill) := by
  refine ⟨compiled fill, ?_⟩
  cases fill
  · with_unfolding_all exact implementation_ok false
  · with_unfolding_all exact implementation_ok true

end V.Linear.ReservationSemantics.Source
