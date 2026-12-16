import V.FundedCleanup

namespace V.Pool.SampleLog
open Linear

/-! Funding the retrying client from examples/library/sample-log-pair.v.
    Both providers must satisfy one interface. Each exports a
    named exit type. The second call is guarded by the first one's Full.
    TestSuite.SampleLog compares these declarations to the loaded files.

    Start after the six setup steps with an arbitrary pair occupying four
    cells. The two arrays may contain different words and have different
    lengths. The bound covers both drops, regardless of either exit. -/

def resultType : LinearType := {
  name := "SampleAppend", publicCases := true, origin := "provider"
  cases := [("Appended", "array"), ("Full", "array")] }

def provider (buffered : Bool) : OwnFn := {
  name := "appendSamples", input := "array", output := "SampleAppend"
  origin := "provider", params := ["count", "sample"]
  hints := [{
    grant := some (.bin .add (.bin .add (.var "capacity") (.var "count")) (.lit 10))
    extra := some (.bin .add (.bin .add (.bin .mul (.lit 2) (.var "capacity")) (.var "count")) (.lit 3))
    frames := some 1 }]
  exitBudgets := [("Full", { extra := some (.lit 1), debit := some (.lit 9), growth := some (.lit 1) })]
  progress := some (.lit 1)
  body := if buffered then
    [.save (.var "sample"), .owners 0 (.pair (.name "saved") (.name "log")),
     .focus true [.reserve (.var "count")], .cases (some true)
      [("ready", [.take "reading", .fill (.var "reading"), .wrap "SampleAppend" "Appended"]),
       ("refused", [.take "unused", .wrap "SampleAppend" "Full"])]]
    else
    [.reserve (.var "count"), .cases none
      [("ready", [.fill (.var "sample"), .wrap "SampleAppend" "Appended"]),
       ("refused", [.wrap "SampleAppend" "Full"])]] }

def client : OwnFn := {
  name := "submitSamples", input := .pair "array" "array", output := .pair "array" "array"
  params := []
  body := [.focus false [.call .contract "appendSamples" [.lit 4, .lit 52]],
    .cases (some false)
      [("Appended", [.focus true [.trim (.lit 1) .back, .cases none [("ok", []), ("short", [])]]]),
       ("Full", [.focus false [.call .contract "appendSamples" [.lit 1, .lit 52],
          .cases none [("Appended", []), ("Full", [])]]])]] }

def source (buffered : Bool) : Pool := {
  steps := 200, cells := 12, slots := 0, frames := 2, body := []
  types := [resultType], owners := [provider buffered, client] }

set_option maxRecDepth 4000
set_option maxHeartbeats 600000
set_option smartUnfolding false

def table (b : Bool) : Borrow.Table :=
  (Borrow.link (source b)).toOption.get (by cases b <;> decide +kernel)

theorem linked (b : Bool) : Borrow.link (source b) = .ok (table b) :=
  ok_get _ (by cases b <;> decide +kernel)

abbrev pair := Port.pair .array .array

def submit (b : Bool) : OwnerAt (table b) "submitSamples" 0 pair pair := by
  cases b
  · with_unfolding_all exact .found ((table false).owners[1]'(by decide +kernel)) (by rfl)
  · with_unfolding_all exact .found ((table true).owners[1]'(by decide +kernel)) (by rfl)

abbrev row := Port.choice "SampleAppend" "Appended" .array (.choice "SampleAppend" "Full" .array .void)

/-- The terms in the public interface, with coefficients for count and
    sample in that order. The Full exit is the second tag in the row. -/
def common : Interface 2 where
  grant := .ofForm ⟨10, 1, #v[1, 0]⟩
  extra := ⟨3, 2, #v[1, 0]⟩
  frames := 1
  debit := none
  growth := none
  visible := true
  measures := []
  conditions := []
  budgets := [{
    exitName := "Full", prefixTags := [true, false],
    grant := none, frames := none, extra := some (.const 1),
    debit := some (.const 9), growth := some (.const 1)}]
  progress := some (.const 1)

abbrev Provider := { p : Body 2 .array row // common.Conforms p }

/-- Recover the proof from the linked declaration. Compare the public
    terms once here, before either of the client's calls is constructed. -/
private def provider? (b : Bool) : Except String Provider := do
  let some f := (table b).owners[0]? | throw "missing sample provider"
  let d ← Replacement.provide f [resultType]
  if arity : f.decl.params.length = 2 then
    if input : f.input = .array then
      if output : f.output = row then
        let actual : Replacement.Provider 2 .array row := arity ▸ input ▸ output ▸ d
        if same : actual.spec = common then
          return ⟨actual.body, same ▸ actual.ok⟩
  throw "provider does not publish the expected contract"

def checked (b : Bool) : Provider :=
  (provider? b).toOption.get (by cases b <;> decide +kernel)

private def step (f : Provider) (count : Word) : Elaborated 0 .array row :=
  let args : Vector (Operand 0) 2 := #v[.lit count, .lit ⟨52, by decide⟩]
  ⟨common.link f.val f.property.accepts args, (Form.const 1).pass args,
    (f.property.ready (.const 1) rfl).link f.property.accepts args, none⟩

private theorem step_refines (f g : Provider) (count : Word) : (step f count).Refines (step g count) :=
  ⟨rfl, Form.dominated_refl _, rfl⟩

open Code (Responsive)
noncomputable section

private def done {p : Port} : Elaborated 0 p p := .proved Responsive.skip

private def focusLog {p : Port} (f : Elaborated 0 .array p) :
    Elaborated 0 pair (.pair p .array) :=
  (f.first .array).charge 0

private def discardTag {name first second : String} :
    Elaborated 0 (.choice name first .array (.choice name second .array .void)) .array :=
  let branches := done.branch (name := name) (label := first)
    (done.branch (name := name) (label := second) (.proved Responsive.absurd))
  ((done.seq branches).charge 0).seq done

private def success : Elaborated 0 pair pair :=
  let trim : Elaborated 0 .array patchResult :=
    .proved (Responsive.trim (.lit ⟨1, by decide⟩) .back .width)
  let f := trim.seq (discardTag (name := "patch") (first := "ok") (second := "short"))
  ((f.second .array).charge 0).seq done

private def distribute : Elaborated 0 (.pair row .array) (row.distribute .array false) :=
  .ofTotal ((Code.distributeFirst row .array).toOption.get (by decide +kernel))

abbrev Request := Elaborated 0 .array row

/-- Focus on the log, distribute the sibling into the selected arm,
    then trim on Appended or retry once on Full. -/
private def wrapper (initial retry : Request) : Elaborated 0 pair pair :=
  let refused := (focusLog (retry.seq discardTag)).seq done
  let arms : Elaborated 0 (row.distribute .array false) pair :=
    success.branch (refused.branch (.proved Responsive.absurd))
  (focusLog (initial.seq done)).seq (((distribute.seq arms).charge 0).seq done)

private theorem wrapper_refines {initial retry initial' retry' : Request}
    (first : initial.Refines initial') (again : retry.Refines retry') :
    (wrapper initial retry).Refines (wrapper initial' retry') := by
  have one := (((first.seq (.refl done)).first .array).charge 0)
  have two := ((((again.seq (.refl discardTag)).first .array).charge 0).seq (.refl done))
  have arms := (Elaborated.Refines.refl success).branch
    (two.branch (.refl (.proved Responsive.absurd : Elaborated 0 .void pair)) "SampleAppend" "Full") "SampleAppend" "Appended"
  exact one.seq ((((Elaborated.Refines.refl distribute).seq arms).charge 0).seq (.refl done))

def requests (p : Provider) :=
  wrapper (step p ⟨4, by decide⟩) (step p ⟨1, by decide⟩)

/-- The same funding argument works for any two conforming bodies.
    Actual return values, exits and refunds need not coincide. -/
theorem transfer (p q : Provider) : (requests p).Refines (requests q) :=
  wrapper_refines (step_refines p q _) (step_refines p q _)

private theorem direct_compiled :
    (submit false).compiled = requests (checked false) := by with_unfolding_all rfl

private theorem buffered_compiled :
    (submit true).compiled = requests (checked true) := by with_unfolding_all rfl

/-- Connect the two abstract call sites to each concrete source link. -/
theorem compiled (b : Bool) : (submit b).compiled = requests (checked b) := by
  cases b
  · exact direct_compiled
  · exact buffered_compiled

theorem refines : (submit false).compiled.Refines (submit true).compiled := by
  rw [compiled, compiled]
  exact transfer _ _

end

/-- Only the direct link supplies the numerical allowance. -/
theorem allowance (x : pair.El) (size : Owned.cells x = 4) :
    (submit false).allowance #v[] x = ⟨29, 14, 2⟩ := by
  rw [OwnerAt.allowance_eq, size]
  with_unfolding_all rfl

/-- With no argument reads, 29 steps pay for the call and two more
    suffice for the drops. The initial pool prefix is a premise. -/
theorem cleanup {p : Pool} (plan : Plan p) (env : List Entry)
    (c : OwnerBinding plan.state.store pair pair)
    (fn : c.fn = "submitSamples") (args : c.args = [])
    (dest : c.dest = .pair "log" "scratch")
    (size : Owned.cells c.taken.value = 4)
    (space : 14 ≤ p.cells - plan.state.store.cells)
    (steps : 31 ≤ plan.state.free) (frames : 2 ≤ p.frames) :
    Plan.Cleans {plan with functions := table false} env c 29 ∧
    Plan.Cleans {plan with functions := table true} env c 29 := by
  have outputs : c.outputs = .pair (.leaf "log") (.leaf "scratch") := by
    have ok := c.output
    rw [dest] at ok
    exact (Except.ok.inj ok).symm
  have arrays : ArrayOutputs c.outputs := by rw [outputs]; exact .pair .array .array
  have empty : c.values = [] := by
    suffices ∀ (es : List Expr) (w : Timed (List Nat) (es.map Expr.readCost).sum),
        es = [] → Expr.readArgs plan.state.store es = .ok w → w.val = [] from this _ _ args c.read
    rintro _ w rfl h
    cases h
    rfl
  have funded := plan.settle_links_cleanup env c #v[] (submit false) (submit true)
    refines fn empty arrays
  simp only [CallAllowance.withReads, allowance c.taken.value size, OwnerBinding.reads, args, outputs] at funded
  exact funded space steps frames

end V.Pool.SampleLog
