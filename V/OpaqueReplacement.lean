import V.OpaqueContract

namespace V.Linear.Opaque

/-- Follow public constructor payloads, stopping at each opaque type.
    The declarations are topologically ordered. Visit each name once even
    in a signature with an exponentially large unfolded tree. -/
private def vocabulary (types other : List LinearType) (roots : List String) :
    Except String Unit := do
  let mut needed := Std.HashSet.ofList roots
  let index := Std.HashMap.ofList (other.map fun d => (d.name, d))
  for d in types.reverse do
    if needed.contains d.name then
      let some e := index[d.name]? | throw s!"missing type '{d.name}'"
      unless d.publicCases == e.publicCases do
        throw s!"changed constructor visibility for '{d.name}'"
      if d.publicCases then
        unless d.cases == e.cases do
          throw s!"changed public constructors or payloads for '{d.name}'"
        for (_, shape) in d.cases do
          for name in shape.names do needed := needed.insert name
      else
        for m in d.measures do
          unless e.measures.any (·.name == m.name) do
            throw s!"missing public measure '{d.name}.{m.name}'"

variable {k j : Nat} {a b : Port} {p : Body k a b}

/-- Gather the certificates of the selected body before identifying the
    word arities. Only the arity is transported between providers. -/
private structure Evidence {k : Nat} {a b : Port} (p : Body k a b) where
  spec : Interface k
  ok : spec.Conforms p
  certs : List (Certificate p.flow)
  measures : List (MeasureProof p.flow)

private def evidence (f : Function) (ts : TypeEnv) :
    Except String (Evidence (a := f.input) (b := f.output) (f.body.charge 1)) := do
  let ⟨spec, ok⟩ ← f.interface (ts.publicExits f.output)
  return ⟨spec, ok, f.certificates, f.measures⟩

private def Evidence.align (e : Evidence p) (h : k = j) :
    Evidence (a := a) (b := b) (h ▸ p : Body j a b) := by
  subst j
  exact e

private def resolvePort (ts : TypeEnv) (shape : OwnShape) (port : Port) :
    Except String (PLift (ts.resolveShape shape = .ok port)) := do
  match h : ts.resolveShape shape with
  | .error msg => throw msg
  | .ok actual =>
    letI : DecidableEq Port := Replacement.samePort
    if eq : actual = port then return ⟨by rw [h, eq]⟩
    else throw s!"expected '{shape}', found '{port.name}'"

/-- Reinterpret all reference claims in this provider, including both
    ends of input-relative claims. A common name alone gives no bound. -/
private def verify (s : Signature) (ts : TypeEnv) {p : Body s.params.length a b}
    (e : Evidence p) : Except String (Implements s ts p) := do
  let ⟨input⟩ ← resolvePort ts s.input a
  let ⟨output⟩ ← resolvePort ts s.output b
  match resolved : s.claims.mapM (s.resolve ts a b) with
  | .error msg => throw msg
  | .ok ms =>
    let ⟨conforms⟩ ← (s.specialize ms).admitReplacement e.spec e.ok
      (r := s.allowance) rfl s.params
    if paths : ms = e.measures.map MeasureProof.toPublicMeasure then
      for cert in e.certs do
        if exactCaps : cert.guard = .always ∧ cert.toCaps = s.caps then
          return ⟨input, output, e.measures, by rw [resolved, paths], paths ▸ conforms, by
            intro xs x space r h
            rw [← exactCaps.2]
            exact cert.sound h (by rw [exactCaps.1]; rfl)⟩
      throw "missing unconditional price certificate"
    else throw "unresolved measure certificate"

def signature (f : Function) (terms : Interface f.decl.params.length)
    (allowance : Form f.decl.params.length) : Signature :=
  ⟨f.decl.params, f.decl.input, f.decl.output, f.decl.measures,
    { terms with measures := [] }, allowance⟩

/-- Two independently compiled bodies, each with the same named contract.
    No equality of the input or output representations is assumed. -/
structure Comparison (ts us : TypeEnv) (f g : Function) where
  arity : g.decl.params.length = f.decl.params.length
  terms : Interface f.decl.params.length
  allowance : Form f.decl.params.length
  left : Implements (signature f terms allowance) ts (a := f.input) (b := f.output) (f.body.charge 1)
  right : Implements (signature f terms allowance) us (a := g.input) (b := g.output)
    (arity ▸ g.body.charge 1 : Body f.decl.params.length g.input g.output)

def check (ts us : TypeEnv) (f g : Function) : Except String (Comparison ts us f g) := do
  unless f.decl.name == g.decl.name do throw "different function names"
  unless f.decl.input == g.decl.input do throw s!"expected input '{f.decl.input}'"
  unless f.decl.output == g.decl.output do throw s!"expected output '{f.decl.output}'"
  let ref ← evidence f ts
  let alt ← evidence g us
  let some r := ref.spec.progress | throw "reference needs an explicit progress allowance"
  if arity : g.decl.params.length = f.decl.params.length then
    let s := signature f ref.spec r
    let left ← verify s ts ref
    let right ← verify s us (alt.align arity)
    return ⟨arity, ref.spec, r, left, right⟩
  else throw s!"expected {f.decl.params.length} word parameters, found {g.decl.params.length}"

/-- All selected operations use a single interpretation of each nominal
    type per library. Report success only after checking the entire list. -/
def compareLibraries (reference candidate : Borrow.Table) (names : List String) :
    Except String (List String) := do
  if names.isEmpty then throw "select at least one owning function after --opaque"
  unless names.Nodup do throw "duplicate function in opaque replacement check"
  let ts ← TypeEnv.build reference.types
  let us ← TypeEnv.build candidate.types
  let selected ← names.mapM fun name => do
    if ModuleName.isPrivate name then throw "opaque replacement requires a public owning function"
    let some f := reference.owners.find? (·.decl.name == name)
      | throw s!"reference has no public owning function '{name}'"
    let some g := candidate.owners.find? (·.decl.name == name)
      | throw s!"candidate has no public owning function '{name}'"
    return (f, g)
  vocabulary reference.types candidate.types (selected.flatMap fun (f, _) =>
    f.decl.input.names ++ f.decl.output.names)
  selected.mapM fun (f, g) => do
    let c ← (check ts us f g).mapError fun err =>
      g.decl.source.addContext s!"in {f.decl.name}: {err}"
    return s!"verified {f.decl.name} against opaque resource contract, progress with {c.allowance.pretty f.decl.params} free_cells"

end V.Linear.Opaque
