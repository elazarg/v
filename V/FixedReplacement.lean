import V.ArrayRoutine

namespace V.Borrow.Fixed

/-- Both kinds of fixed loan have one writable destination, a row of
    shared readers and a fixed tuple of word arguments. The size variable
    is the sum of all initialized lengths, including the destination. -/
structure Profile where
  readers : Nat
  words : Nat
  result : Bool
  depth : Nat
  bound : Cost

def single (p : Tail k false r) : Profile :=
  ⟨0, k, r, p.depth, p.bound⟩

def shared (f : StreamFn) : Profile :=
  ⟨f.decl.inputs.length, f.decl.params.length, f.decl.returnsWord, f.depth, f.bound⟩

structure Fits (reference candidate : Profile) : Prop where
  readers : candidate.readers = reference.readers
  words : candidate.words = reference.words
  result : candidate.result = reference.result
  depth : candidate.depth ≤ reference.depth
  work : ∀ n, candidate.bound.eval n ≤ reference.bound.eval n

def check (a b : Profile) : Except String (PLift (Fits a b)) := do
  if readers : b.readers = a.readers then
    if words : b.words = a.words then
      if result : b.result = a.result then
        if depth : b.depth ≤ a.depth then
          let some proof := b.bound.proveBound a.bound | throw (b.bound.boundFailure a.bound)
          return ⟨⟨readers, words, result, depth, proof.sound⟩⟩
        else throw s!"needs {1+b.depth} frames, reference allows {1+a.depth}"
      else throw "different return types"
    else throw s!"expected {a.words} word parameters, found {b.words}"
  else throw s!"expected {a.readers} shared readers, found {b.readers}"

/-- The replacement may change every data word, including the return
    value. It must preserve the storage and success guarantees and fit
    the original work and depth bounds for every input. -/
theorem Fits.single_receipt {cap : Profile} {p : Tail k false r} (h : Fits cap (single p))
    (b : Buffer) (args : Vector Word k) (space : Nat) :
    let out := (Routine.fixed p).code.run b args space
    out.work ≤ cap.bound.eval b.data.size ∧ p.depth ≤ cap.depth ∧
      out.full = false ∧ out.scratch = 0 ∧ out.after.data.size = b.data.size ∧
      out.after.capacity = b.capacity :=
  ⟨Nat.le_trans ((Routine.fixed p).code.run b args space).paid (h.work _),
    h.depth, Routine.fixed_receipt p b args space⟩

theorem Fits.shared_receipt {cap : Profile} {f : StreamFn} (h : Fits cap (shared f))
    (cert : Stream.Fixed f.decl f.plan f.limit f.markers f.emits f.depth f.run)
    (b : Buffer) (inputs : List Buffer) (args : Vector Word f.decl.params.length) (space : Nat) :
    let out := f.run b inputs args space
    out.work ≤ cap.bound.eval (b.data.size + Stream.size inputs) ∧ f.depth ≤ cap.depth ∧
      out.result.isFull = false ∧ out.after.capacity = b.capacity ∧
      out.after.data.size = b.data.size ∧ out.scratch = 0 :=
  ⟨Nat.le_trans (f.run b inputs args space).paid
      (Nat.le_trans (f.plan.eval_le ..) (Nat.le_trans (f.ceiling ..) (h.work _))),
    h.depth, cert.sound ..⟩

def checkSingle (f g : Function) : Except String Unit := do
  let .fixed p := f.impl | throw "reference may grow or refuse, use an owning contract to compare providers"
  let .fixed q := g.impl | throw "candidate may grow or refuse, expected a fixed edit"
  if p.wordBound.isSome then
    throw "reference exports a word-dependent price, publish a uniform 'steps at_most' bound to compare"
  if f.visit.isSome then throw "reference exposes a capped visit, compare the capped stream contract"
  discard <| check (single p) (single q)

def checkShared (f g : StreamFn) : Except String Unit := do
  let some _ := f.fixed | throw "reference needs a fixed edit"
  let some _ := g.fixed | throw "candidate needs a fixed edit with unchanged storage"
  discard <| check (shared f) (shared g)

end V.Borrow.Fixed
