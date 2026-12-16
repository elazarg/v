import V.LinearAdmission
import V.TransferCore
import V.OwnerPattern
import V.LinearChecker

namespace V.Pool

open Linear Owned

/-- Use the same input tags, argument values and footprint as the admission
    theorem. The pool prefixes argument evaluation separately. -/
def callAllowance (f : Linear.Function) (xs : Vector Word f.decl.params.length)
    (x : f.input.El) : CallAllowance :=
  let cap := Owned.cells x - 1
  let estimate := (f.body.charge 1).estimate xs x
  ⟨estimate.grant.eval cap xs, f.requiredSpace.eval cap xs, estimate.depth⟩

/-- Only the extracted leaves are replaced. Storage held by all other
    owners stays live during both the call and the return. The pool may
    reuse only the promised refund before settlement. -/
def replaceOwners {s : Store} {input output : Port} {source : Pattern input}
    (t : Pattern.Taken s source) (dest : Pattern output) {space : Nat}
    (r : Owned.Receipt t.value output.El space)
    (next : Store) (installed : next.live = dest.bindings r.out ++ t.rest.live)
    (message : Unit → String) :
    {u : Transfer s // u.after.live = dest.bindings r.out ++ t.rest.live ∧
      u.need = r.need ∧ u.give = r.give ∧ u.work = r.work ∧
      (u.settle ()).spent = r.spent ∧ u.give + (u.settle ()).extra = r.returned ∧
      u.after.cells + u.scratch = s.cells + r.peak} := by
  obtain ⟨inHeld, inCells⟩ := Pattern.footprint t.split
  obtain ⟨outHeld, outCells⟩ := Pattern.footprint (List.Perm.of_eq installed)
  exact ⟨{ after := next
           need := r.need
           give := r.give
           work := r.work
           frames := r.frames
           scratch := Owned.cells t.value + r.peak - Owned.cells r.out
           settle := fun _ => ⟨message (), r.extra, r.spent, r.accounted, none⟩
           balance := by have := r.balance; omega },
         installed, rfl, rfl, rfl, rfl, rfl, by
           change next.cells + (Owned.cells t.value + r.peak - Owned.cells r.out) = _
           have := r.fits; omega⟩

def bindOwner (fs : List Linear.Function) (s : Store) (space : Nat)
    (dest : OwnShape) (fn : String) (source : OwnShape) (args : List Nat)
    (preflight : Nat → Nat → Except String Unit) : Except String (Transfer s) := do
  let ⟨f, words⟩ ← Linear.resolve fs fn args
  let inputs ← Pattern.check f.input source
  let outputs ← Pattern.check f.output dest
  let t ← inputs.take s
  if f.decl.traceIndex then
    dbg_trace "call {fn}"
  let ⟨r, _⟩ ← (f.body.charge 1).runChecked words t.value space preflight
  let ⟨next, installed⟩ ← outputs.put t.rest r.out
  let message := fun _ : Unit =>
    let params := String.intercalate ", " (source.pretty :: args.map toString)
    s!"call {fn}({params}) -> {dest} {f.output.name} need={r.need} spent={r.spent} returned={r.returned} held={held r.out}"
  -- Pool peaks report the reservation checked at dispatch. The receipt
  -- records only the depth reached on this particular return path.
  let quoted := (replaceOwners t outputs r next installed message).val
  let allowance := callAllowance f words t.value
  return { quoted with frames := allowance.frames, allowance := some allowance }

end V.Pool
