import Workloads.Report
import V

/- Compare the typed proof case with the client as elaborated from source.
   This differential test checks individual translations and receipts. -/
namespace Workloads.ReportCheck
open V V.Linear V.Linear.Code

deriving instance DecidableEq for Form, Time, Caps, ExitBudget, Interface
local instance : NeZero radix := ⟨by decide⟩

private abbrev owners := Port.pair .array .array
private abbrev Client := Body 3 owners owners

/-- A failing executor can copy the entire client flow. Coverage of
    successful receipts alone would allow this replacement. -/
private def broken (f : Client) : Client :=
  ⟨f.flow, fun _ _ _ _ => .error "stopped before checking credit"⟩

example (f : Client) : f.flow = (broken f).flow ∧ ¬ Portable f (broken f) := by
  refine ⟨rfl, fun h => ?_⟩
  obtain ⟨_, run⟩ := h.right #v[0, 0, 0] (Buffer.empty, Buffer.empty) 0
  have bad := run (fun _ => .ok ()) (fun _ _ => rfl)
  contradiction

private structure Provider where
  body : Body 1 .array arrayLoanResult
  spec : Interface 1
  valid : spec.Accepts .array arrayLoanResult body.flow
  responsive : body.Responsive

/-- Rebuild the adapter from the real checked array program. The
    certificates come from the provider's public clauses. -/
private def adapter (p : Borrow.Program 1 true) (decl : OwnFn) : Except String Provider := do
  let ⟨cost, covers⟩ ← loanPrice 1 p.bound
  let args : Vector (Operand 1) 1 := #v[.param 0]
  let body := ((borrowGrowing p args cost covers).seq skip).charge 1
  let names := ["sample"]
  let [cert] ← Certificate.checkAll names body.flow decl.hints | throw "expected one grant"
  let [("full", full)] := decl.exitBudgets | throw "expected full budget"
  let refusal ← CheckedBudget.check names body.flow "full" [true, false] full
  if ha : cert.guard = .always then
    match hg : cert.grant, he : cert.extra, hd : cert.frames with
    | some _, some _, some _ =>
      return ⟨body, _, Interface.accepts_of_checks cert ha hg he hd true [] [] [refusal],
        (((Responsive.borrowGrowing p args cost covers).seq Responsive.skip).charge 1)⟩
    | _, _, _ => throw "incomplete grant"
  else throw "expected unconditional grant"

private def typed (p : Provider) : Client :=
  Report.recordReport p.body p.valid #v[.param 0] #v[.param 1] #v[.param 2]

private theorem replace {p q : Provider} (same : p.spec = q.spec) : Portable (typed p) (typed q) := by
  rcases p with ⟨p, spec, hp, rp⟩
  rcases q with ⟨q, other, hq, rq⟩
  change spec = other at same
  subst other
  exact Report.recordReport_portable rp rq hp hq _ _ _

/-- The two typed clients are returned only with the proof that they
    admit the same funded contexts. No comparison of printed summaries. -/
private def models (p q : Provider) :
    Except String {pair : Client × Client // Portable pair.1 pair.2} :=
  if same : p.spec = q.spec then .ok ⟨(typed p, typed q), replace same⟩
  else .error "report providers no longer have the same interface"

private def link (pool : Pool) : Except String (Provider × Client) := do
  let table ← Borrow.link pool
  let some helper := table.functions.find? (·.decl.name == "appendReading") | throw "missing append"
  let some owner := pool.owners.find? (·.name == "tryReading") | throw "missing adapter"
  let some report := table.owners.find? (·.decl.name == "recordReport") | throw "missing client"
  let .growing p := helper.impl | throw "expected a growing helper"
  if size : helper.decl.params.length = 1 then
    if ret : helper.decl.returnsWord = true then
      let source : Borrow.Program 1 true := ret ▸ size ▸ p
      let provider ← adapter source owner
      if a : report.input = owners then
        if b : report.output = owners then
          if k : report.decl.params.length = 3 then
            let eq : Body report.decl.params.length report.input report.output = Client := by rw [a, b, k]
            let client := cast eq (report.body.charge 1)
            return (provider, client)
  throw "trial signatures changed"

private def load (provider : String) : IO (Provider × Client) := do
  let root : System.FilePath := "trials/08-reports"
  let (_, .pool pool) ← Library.load (root / "tool" / (provider ++ ".vlib"))
    | throw (IO.userError "missing trial provider")
  let .ok (_, [], [client], []) := parseModule (← IO.FS.readFile (root / "attempt/client.vlib"))
    | throw (IO.userError "expected one client")
  match link { pool with owners := pool.owners ++ [client] } with
  | .ok pair => return pair
  | .error msg => throw (IO.userError msg)

private def observe (f : Client) (xs : Vector Word 3) (x : owners.El) (space : Nat) :
    Except String (List Nat × List Nat × List Nat) := do
  let e := f.estimate xs x
  let c := Owned.cells x - 1
  let grant := e.grant.eval c xs
  let ⟨r, _⟩ ← f.runChecked xs x space fun n d =>
    if n ≤ grant && d ≤ e.depth then .ok () else .error "preflight exceeded estimate"
  let (a, b) := r.out
  return (a.data.toList.map Fin.val, b.data.toList.map Fin.val,
    [a.capacity, b.capacity, r.need, r.give, r.work, r.extra, r.peak, r.frames,
     grant, e.debit.eval c xs, e.peak.eval c xs, e.growth.eval c xs, e.depth])


def run : IO Unit := do
  let (p, first) ← load "direct"
  let (q, second) ← load "copy"
  let pair ← match models p q with
    | .ok pair => pure pair.val
    | .error msg => throw (IO.userError msg)
  let full : Buffer := ⟨#[7], 1, by decide⟩
  let spare : Buffer := ⟨#[9], 2, by decide⟩
  for history in [Buffer.empty, full, spare] do
    for audit in [Buffer.empty, full, spare] do
      for words in [#v[8, 41, 42], #v[0, 41, 42], #v[8, 0, 0]] do
        for space in [0:7] do
          for (model, actual) in [(pair.1, first), (pair.2, second)] do
            let .ok expected := observe model words (history, audit) space
              | throw (IO.userError "proof case failed admission")
            let .ok result := observe actual words (history, audit) space
              | throw (IO.userError "compiled report failed admission")
            unless expected == result do
              throw (IO.userError s!"report mismatch {expected} vs {result}")
  IO.println "Compiled audited reports matched the typed proof case."

end Workloads.ReportCheck
