import V.ReservationAdmission
import V.FundedBinding

namespace V.Pool
open Linear Linear.ReservationSemantics Linear.ReservationSemantics.Source

variable {p : Pool} {f : Linear.Function} {m : Model f.decl.params.length}
  (plan : Plan p) (env : List Entry)
  (c : OwnerBinding plan.state.store f.input f.output) (xs : Vector Word f.decl.params.length)

/-- The array model is independent of the pool. At its boundary include
    the argument reservation and the depth selected by pool preflight. -/
def OwnerBinding.predict (i : Single f.input) (model : Model f.decl.params.length) :
    Except String Outcome :=
  let depth := ((f.body.charge 1).estimate xs c.taken.value).depth
  model.charge 1 1 xs (i.view.image c.taken.value) (p.cells - plan.state.store.cells)
    (fun n => plan.state.preflightCall (c.reads + n) depth)

/-- Observable consequences after installing the modeled owner in the
    actual store. Argument reads settle separately from the function. -/
def OwnerBinding.Installed (o : Single f.output) (result : Outcome) : Prop :=
  ∃ value next, plan.append env (.bindOwner c.dest c.fn c.source c.args) = .ok next ∧
    o.view.image value = result.image ∧
    next.state.store.live = c.outputs.bindings value ++ c.taken.rest.live ∧
    next.state.free + c.reads + result.need = plan.state.free + result.give ∧
    next.state.peakFrames = max plan.state.peakFrames
      ((f.body.charge 1).estimate xs c.taken.value).depth ∧
    (next.execute ()).spent = (plan.execute ()).spent + c.arguments.spent + (result.work - result.extra) ∧
    next.state.free + (next.execute ()).extra + c.arguments.spent + result.need =
      plan.state.free + (plan.execute ()).extra + (result.give + result.extra)

/-- Include failed gates in the comparison. Success characterizes the
    existing admission judgment and additionally predicts the installed
    data and the balances on either side of settlement. -/
def OwnerBinding.Agrees (m : Model f.decl.params.length) : Prop :=
  ∃ (i : Single f.input) (o : Single f.output),
    let predicted := c.predict plan xs i m
    let actual := (f.body.charge 1).runChecked xs c.taken.value (p.cells - plan.state.store.cells)
      (fun need depth => plan.state.preflightCall (c.reads + need) depth)
    actual.map (fun r => Outcome.mk (o.view.image r.val.out) r.val.need r.val.give
      r.val.work r.val.peak r.val.frames r.val.extra) = predicted ∧
    ((∃ result, predicted = .ok result) ↔ c.Admitted plan env xs f.body) ∧
    (∀ result, predicted = .ok result → c.Installed plan env xs o result)

private theorem binding {arrays : Borrow.Table} {decls : List OwnFn}
    (source : Meaning arrays decls f.decl.params f.decl.body m)
    (model : Models (a := f.input) (b := f.output) (f.body.charge 1) (m.charge 1))
    (lookup : Linear.resolve plan.functions.owners c.fn c.values = .ok ⟨f, xs⟩) :
    c.Agrees plan env xs m := by
  obtain ⟨i,o,h⟩ := model
  refine ⟨i, o, ?_⟩
  let depth := ((f.body.charge 1).estimate xs c.taken.value).depth
  let gate := fun n => plan.state.preflightCall (c.reads + n) depth
  let space := p.cells - plan.state.store.cells
  let actual := (f.body.charge 1).runChecked xs c.taken.value space
    (fun n d => plan.state.preflightCall (c.reads + n) d)
  have same : actual.map (fun r => Outcome.mk (o.view.image r.val.out) r.val.need r.val.give
        r.val.work r.val.peak r.val.frames r.val.extra) = c.predict plan xs i m := by
    change _ = m.charge 1 1 xs (i.view.image c.taken.value) space gate
    rw [← h]
    simp only [actual, Code.runChecked, observe, gate, depth]
    cases (f.body.charge 1).run xs c.taken.value space
      (fun n => plan.state.preflightCall (c.reads + n) ((f.body.charge 1).estimate xs c.taken.value).depth)
      <;> rfl
  have admit (result : Outcome) (predicted : c.predict plan xs i m = .ok result) :
      c.Admitted plan env xs f.body := by
    have pay : gate result.need = .ok () := source.gated.entry predicted
    obtain ⟨steps, frames⟩ := plan.state.preflight_ok pay
    rw [← same] at predicted
    cases run : actual <;> rw [run] at predicted <;> try contradiction
    cases predicted
    exact c.of_receipt plan env (.resolved f xs lookup) frames run steps
  refine ⟨same, ⟨fun ⟨result, ok⟩ => admit result ok, ?_⟩, ?_⟩
  · rintro ⟨r,_,run,_⟩
    rw [← same]
    change actual = .ok r at run
    rw [run]
    exact ⟨_,rfl⟩
  · intro result predicted
    obtain ⟨r,next,run,append,live,free,peak,spent,refund⟩ := admit result predicted
    change actual = .ok r at run
    rw [← same, run] at predicted
    cases predicted
    exact ⟨r.val.out, next, append, rfl, live, free, peak, spent, refund⟩

/-- From accepted owner declarations to one pool binding. No premise
    requires the published grant or assumes that the request will fit.
    The input and destination patterns and argument reads are checked
    separately by the supplied OwnerBinding. -/
theorem Plan.reservation_binding {types : List LinearType} {ts : TypeEnv}
    {decls : List OwnFn} {arrays : Borrow.Table}
    (resolve : TypeEnv.build types = .ok ts)
    (supported : ∀ fn ∈ decls, Supported arrays ts fn)
    (compiled : Linear.compile types decls arrays = .ok plan.functions.owners)
    (found : plan.functions.owners.find? (·.decl.name == c.fn) = some f)
    (args : c.values = xs.toList.map Fin.val) :
    ∃ model, Meaning arrays decls f.decl.params f.decl.body model ∧
      (∀ other, Meaning arrays decls f.decl.params f.decl.body other → model = other) ∧
      c.Agrees plan env xs model := by
  obtain ⟨_, all⟩ := library_adequate resolve supported compiled
  obtain ⟨model, source, unique, proof⟩ := all f (List.mem_of_find?_eq_some found)
  have lookup := resolve_of_find f found xs
  rw [← args] at lookup
  exact ⟨model, source, unique, binding plan env c xs source proof lookup⟩

end V.Pool
