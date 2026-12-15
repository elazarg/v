import V.ArrayChecker
import V.LinearAdmission

/- The transport sees a public exit and the two buffers used to write.
   Only V code can inspect or consume a private continuation. -/
namespace V.Pipe
open Linear Owned

structure Limits where
  width : Nat
  steps : Nat
  frames : Nat

def Limits.gate (l : Limits) (need depth : Nat) : Except String Unit := do
  if need > l.steps then throw s!"pipe needs {need} steps per event, limit {l.steps}"
  if depth > l.frames then throw s!"pipe needs {depth} frames, limit {l.frames}"

/-- The caller supplies a bound on the input footprint and on the arguments.
    Use the full flow summary so one quote covers even private input tags. -/
structure Entry (k : Nat) where
  input : Port
  output : Port
  body : Body k input output
  space : Form k
  ready : body.Ready space

namespace Entry

def price (f : Entry k) (cap : Nat) (xs : Vector Word k) : Nat :=
  f.body.flow.summary.grant.eval cap xs

def depth (f : Entry k) := f.body.flow.summary.depth

/-- One admission rule for an input event, a resume or a cancellation.
    No enumeration of byte values or private variants is needed. -/
theorem funded (f : Entry k) (l : Limits) (x : f.input.El) (xs top : Vector Word k)
    (cap free : Nat) (size : cells x - 1 ≤ cap) (args : WordsLE xs top)
    (space : f.space.eval cap top ≤ free)
    (grant : f.price cap top ≤ l.steps) (frames : f.depth ≤ l.frames) :
    ∃ r, f.body.run xs x free (fun n => l.gate n f.depth) = .ok r ∧ r.val.need ≤ l.steps := by
  have enough := Nat.le_trans (f.space.mono xs size) (Nat.le_trans (f.space.monoWords cap args) space)
  obtain ⟨r, ok⟩ := f.ready xs x free enough
  let g := f.body.flow.summary.grant
  have le := Nat.le_trans r.property.summary.1 (Nat.le_trans (g.mono xs size)
    (Nat.le_trans (g.monoWords cap args) grant))
  refine ⟨r, ok _ ?_, le⟩
  intro n h
  simp [Limits.gate, Nat.not_lt.mpr (Nat.le_trans h le), Nat.not_lt.mpr frames]
  rfl

private def checked (k : Nat) (fs : List Linear.Function) (name : String) :
    Except String (Entry k) := do
  let some f := fs.find? (·.decl.name == name)
    | throw s!"unknown owning function '{name}'"
  if ModuleName.isPrivate name then throw "pipe requires a public function"
  if h : f.decl.params.length = k then
    let e : Entry f.decl.params.length :=
      ⟨f.input, f.output, f.body.charge 1, f.requiredSpace, f.ready.charge 1⟩
    return h ▸ e
  throw s!"'{name}' must take {k} word arguments"

end Entry

/-- Existential packaging at the host boundary. Unpacking requires the
    exact linked port, including its nominal identity. -/
structure Owner where
  port : Port
  value : port.El

def Owner.cells (v : Owner) : Nat := Owned.cells v.value
def Owner.held (v : Owner) : Nat := Owned.held v.value

structure Transfer where
  result : Owner
  before : Nat
  need : Nat
  spent : Nat
  returned : Nat
  balance : before + need = result.held + spent + returned

/-- Between host turns the pool has settled the real refund, including any
    extra savings. Only liquid credits can pay for the next dispatch. -/
def Transfer.credit (t : Transfer) : Credit := ⟨t.need, t.returned⟩

def Entry.call (f : Entry k) (l : Limits) (x : Owner) (args : Vector Word k)
    (budget : Nat) : Except String Transfer := do
  if h : x.port = f.input then
    let v : f.input.El := h ▸ x.value
    if cells v > budget then throw "owner exceeds pipe storage"
    let ⟨r, _⟩ ← f.body.run args v (budget - cells v) (fun n => l.gate n f.depth)
    return ⟨⟨f.output, r.out⟩, held v, r.need, r.spent, r.returned, r.settled⟩
  else throw s!"expected pipe owner {f.input.name}, got {x.port.name}"

structure Continuation where
  resume : Entry 0
  cancel : Entry 0

structure Handler where
  input : Entry 1
  continuation : Option Continuation
  recovery : Option (Entry 2)

abbrev sinks := Port.pair .sink .sink

private def hasOutput : Port → Bool
  | .pair .array .array | .pair .array (.pair .array _) => true
  | _ => false

private def casesOf : Port → List (String × Port)
  | .choice _ label payload rest => (label, payload) :: casesOf rest
  | _ => []

private def followup (fs : List Linear.Function) (name : String) (a b : Port) :
    Except String (Entry 0) := do
  let f ← Entry.checked 0 fs name
  unless f.input == a && f.output == b do
    throw s!"'{name}' must take {a.name} and return {b.name}"
  unless f.space.dominated (.const 0) do
    throw s!"'{name}' must make progress with zero free cells"
  return f

/-- A recovery callback runs with both sinks and no access to the buffered
    payload, the suspended owner or its cleanup credit. -/
private def recoveryPolicy (fs : List Linear.Function) (types : List LinearType) (name : String) :
    Except String (Entry 2) := do
  let f ← Entry.checked 2 fs name
  unless f.input == sinks do throw "recovery requires two sinks"
  let row := casesOf f.output
  if ModuleName.isPrivate f.output.name || !f.output.publicExits types || row.isEmpty then
    throw "recovery requires public exits"
  for (tag, payload) in row do
    unless (tag == "Retry" || tag == "Stop") && payload == sinks do
      throw "recovery exits must be Retry(sink, sink) or Stop(sink, sink)"
  unless f.space.dominated (.const 0) do throw "recovery requires progress with zero free cells"
  return f

/-- Reuse the checked table when a client also needs the individual kernels. -/
def linkTable (table : Borrow.Table) (name : String) (resume cancel : Option String)
    (recover : Option String := none) : Except String Handler := do
  let fs := table.owners
  let f ← Entry.checked 1 fs name
  let recovery ← recover.mapM (recoveryPolicy fs table.types)
  unless hasOutput f.input do throw "pipe needs a state array and an output array"
  if ModuleName.isPrivate f.output.name || !f.output.publicExits table.types then
    throw "pipe requires a public function and public exits"
  let row := casesOf f.output
  if row.isEmpty then throw "pipe handler must return public exits"
  let mut more := none
  for (tag, payload) in row do
    if tag == "More" then
      unless hasOutput payload do throw "More must expose state and output arrays"
      more := some payload
    else
      unless ["Read", "Write", "End", "Reject"].contains tag && payload == f.input do
        throw s!"unexpected pipe exit '{tag}' or payload, expected the input owner"
  match more, resume, cancel with
  | none, none, none => return ⟨f, none, recovery⟩
  | none, _, _ => throw "continuation options require a More exit"
  | some a, some r, some c =>
    return ⟨f, some ⟨← followup fs r a f.output, ← followup fs c a f.input⟩, recovery⟩
  | _, _, _ => throw "More requires --resume NAME and --cancel NAME"

def link (p : Pool) (name : String) (resume cancel : Option String)
    (recover : Option String := none) : Except String Handler := do
  linkTable (← Borrow.link p) name resume cancel recover

private def blank (n : Nat) : Buffer :=
  ⟨Array.replicate n ⟨0, by decide⟩, n, by simp⟩

/-- Only the state and output buffers have a transport role. Additional
    array products are initialized for the library and otherwise untouched. -/
private def allocate (width : Nat) : (p : Port) → Except String p.El
  | .array => .ok (blank width)
  | .pair a b => return (← allocate width a, ← allocate width b)
  | _ => .error "pipe entry state must be a product of arrays"

private def initial (width : Nat) : (p : Port) → Except String Owner
  | .pair .array b => return ⟨.pair .array b, (blank 4, ← allocate width b)⟩
  | _ => .error "expected pipe state array"

private def full (n : Nat) (b : Buffer) := b.data.size == n && b.capacity == n

private def fixed (width : Nat) : (p : Port) → p.El → Bool
  | .array, b => full width b
  | .pair a b, x => fixed width a x.1 && fixed width b x.2
  | _, _ => false

def valid (width : Nat) : Owner → Bool
  | ⟨.pair .array b, x⟩ => full 4 x.1 && fixed width b x.2
  | _ => false

def argument (event : Fin 257) : Vector Word 1 :=
  #v[⟨event.val, by have := event.isLt; unfold radix; omega⟩]

theorem byte_bound (event : Fin 257) : WordsLE (argument event) (argument 256) := by
  intro i
  have : i = 0 := Subsingleton.elim _ _
  subst i
  change event.val ≤ 256
  omega

structure Plan where
  handler : Handler
  start : Owner
  cells : Nat
  grant : Nat
  frames : Nat

/-- The two live handles are disjoint from the handler allocation. -/
def Plan.totalCells (p : Plan) := p.cells + if p.handler.recovery.isSome then 2 else 0

def recoveryArgs (sent remaining : Nat) : Except String (Vector Word 2) := do
  let some a := Word.ofNat? sent | throw "pipe cursor exceeds a word"
  let some b := Word.ofNat? remaining | throw "pipe suffix exceeds a word"
  return #v[a, b]

def estimate (h : Handler) (width : Nat) : Except String Plan := do
  let x ← initial width h.input.input
  let cap := x.cells - 1
  let top := argument 256
  let cells := x.cells + h.input.space.eval cap top
  let grant := h.input.price cap top
  let depth := h.input.depth
  let (grant, depth) ← match h.recovery with
    | none => pure (grant, depth)
    | some policy => do
      -- Both counters are at most the output width. Two one-cell handles
      -- give capacity index one, independently of the suspended value.
      let bound := policy.price 1 (← recoveryArgs width width)
      pure (max grant bound, max depth policy.depth)
  match h.continuation with
  | none => return ⟨h, x, cells, grant, depth⟩
  | some c =>
    let price := fun (f : Entry 0) => f.price (cells - 1) #v[]
    return ⟨h, x, cells, max grant (max (price c.resume) (price c.cancel)),
      max depth (max c.resume.depth c.cancel.depth)⟩

private def expose : (p : Port) → p.El → Except String (String × Owner)
  | .choice _ tag a _, .inl x => .ok (tag, ⟨a, x⟩)
  | .choice _ _ _ rest, .inr x => expose rest x
  | _, _ => .error "missing pipe exit"

def Transfer.exit (t : Transfer) := expose t.result.port t.result.value

private def buffers : Owner → Except String (Buffer × Buffer)
  | ⟨.pair .array .array, x⟩ => .ok (x.1, x.2)
  | ⟨.pair .array (.pair .array _), x⟩ => .ok (x.1, x.2.1)
  | _ => .error "missing pipe output buffers"

def output (width : Nat) (state : Owner) : Except String ByteArray := do
  let (control, data) ← buffers state
  unless full 4 control && full width data do throw "pipe handler changed buffer shape"
  let some size := control.data[0]? | throw "missing output length"
  if hx : size.val ≤ data.data.size then
    let mut bytes := ByteArray.empty
    for h : i in [:size.val] do
      let b := data.data[i]' (by have : i < size.val := h.upper; omega)
      if b.val > 255 then throw s!"output word {i} is not a byte"
      bytes := bytes.push b.val.toUInt8
    return bytes
  else throw "output length exceeds pipe width"

end V.Pipe
