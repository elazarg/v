import V.ArrayChecker
import V.LinearAdmission

/- A host calls one ordinary owning function per input event. The only
   capabilities of a handler are its three buffers and its return tag. -/
namespace V.Pipe
open Linear

abbrev buffers : Port := .pair .array (.pair .array .array)

def actions (name : String) : Port :=
  .choice name "Read" buffers (.choice name "Write" buffers
    (.choice name "Reject" buffers (.choice name "End" buffers .void)))

structure Handler where
  name : String
  body : Body 1 buffers (actions name)
  ready : body.Responsive

private def adapt {k : Nat} {a b : Port} (body : Body k a b) (ready : body.Responsive)
    (name : String) : Except String Handler := do
  if hk : k = 1 then
    if ha : a = buffers then
      if hb : b = actions name then
        return by subst k a b; exact ⟨name, body, ready⟩
      throw "pipe requires public exits Read, Write, Reject, End in order, each returning the three arrays"
    throw "pipe input must be (array, (array, array))"
  throw "pipe requires one word argument (byte or EOF)"

def link (p : Pool) (name : String) : Except String Handler := do
  let table ← Borrow.link p
  let some f := table.owners.find? (·.decl.name == name)
    | throw s!"unknown owning function '{name}'"
  if ModuleName.isPrivate name || ModuleName.isPrivate f.output.name ||
      !f.output.publicExits p.types then
    throw "pipe requires a public function and public exits"
  if h : f.mayRequireSpace = false then
    adapt (f.body.charge 1) ((f.responsive h).charge 1) f.output.name
  else throw "pipe handler must make progress with zero free cells"

structure Limits where
  width : Nat
  steps : Nat
  frames : Nat

def Limits.gate (l : Limits) (need depth : Nat) : Except String Unit := do
  if need > l.steps then throw s!"pipe needs {need} steps per event, limit {l.steps}"
  if depth > l.frames then throw s!"pipe needs {depth} frames, limit {l.frames}"

private def blank (n : Nat) : Buffer :=
  ⟨Array.replicate n ⟨0, by decide⟩, n, by simp⟩

def initial (width : Nat) : buffers.El := (blank 4, blank width, blank width)

def fixed (width : Nat) (x : buffers.El) : Bool :=
  let full := fun (b : Buffer) (n : Nat) => b.data.size == n && b.capacity == n
  full x.1 4 && full x.2.1 width && full x.2.2 width

theorem initial_fixed (n : Nat) : fixed n (initial n) := by
  simp [fixed, initial, blank]

private def shape (x : buffers.El) : Tags × Nat :=
  (tags x, Owned.cells x)

private theorem shape_eq (n : Nat) (x : buffers.El) (h : fixed n x) :
    shape x = shape (initial n) := by
  let footprint := fun (b : Buffer) => Tags.leaf (1 + b.capacity) (b.capacity - b.data.size)
  let view := fun (a b c : Buffer) =>
    (Tags.pair (footprint a) (.pair (footprint b) (footprint c)),
      (1 + a.capacity) + ((1 + b.capacity) + (1 + c.capacity)))
  change view x.1 x.2.1 x.2.2 = view (blank 4) (blank n) (blank n)
  simp [fixed] at h
  rcases h with ⟨⟨⟨a,b⟩,c,d⟩,e,f⟩
  simp [view, footprint, blank, a, b, c, d, e, f]

def argument (event : Fin 257) : Vector Word 1 :=
  #v[⟨event.val, by have := event.isLt; unfold radix; omega⟩]

private def price (handler : Handler) (x : buffers.El) (event : Fin 257) : Nat × Nat :=
  let xs := argument event
  let e := handler.body.estimate xs x
  (e.grant.eval (Owned.cells x - 1) xs, e.depth)

private def maxima (cost : Fin 257 → Nat × Nat) (events : List (Fin 257)) :=
  events.foldr (fun i acc =>
    let p := cost i
    (max p.1 acc.1, max p.2 acc.2)) (0, 0)

private theorem bounded (cost : Fin 257 → Nat × Nat) (events : List (Fin 257))
    (i : Fin 257) (h : i ∈ events) :
    (cost i).1 ≤ (maxima cost events).1 ∧ (cost i).2 ≤ (maxima cost events).2 := by
  induction events with
  | nil => simp at h
  | cons j rest ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩
    · obtain ⟨a,b⟩ := ih h
      exact ⟨Nat.le_trans a (Nat.le_max_right _ _), Nat.le_trans b (Nat.le_max_right _ _)⟩

/-- Preflight every byte and EOF before the first read. -/
def estimate (handler : Handler) (width : Nat) : Nat × Nat :=
  maxima (price handler (initial width)) (List.finRange 257)

inductive Action where
  | read | write (bytes : ByteArray) | reject | «end»

structure Turn (width : Nat) where
  state : buffers.El
  valid : fixed width state
  action : Action
  need : Nat
  spent : Nat
  returned : Nat
  balance : need = spent + returned

private def output (state : buffers.El) : Except String ByteArray := do
  let some size := state.1.data[0]? | throw "missing output length"
  let data := state.2.1.data
  if hx : size.val ≤ data.size then
    let mut bytes := ByteArray.empty
    for h : i in [:size.val] do
      let b := data[i]' (by have : i < size.val := h.upper; omega)
      if b.val > 255 then throw s!"output word {i} is not a byte"
      bytes := bytes.push b.val.toUInt8
    return bytes
  else throw "output length exceeds pipe width"

/-- Admission against the estimate guarantees a receipt for this event.
    Protocol checks on the returned tag, shape and bytes are separate. -/
theorem funded (handler : Handler) (l : Limits) (x : buffers.El) (event : Fin 257)
    (valid : fixed l.width x)
    (grant : (estimate handler l.width).1 ≤ l.steps)
    (frames : (estimate handler l.width).2 ≤ l.frames) :
    ∃ r, handler.body.runChecked (argument event) x 0 l.gate = .ok r ∧ r.val.need ≤ l.steps := by
  have shapes := shape_eq _ _ valid
  have tagsEq := congrArg Prod.fst shapes
  have cellsEq := congrArg Prod.snd shapes
  simp only [shape] at tagsEq cellsEq
  have same : price handler x event = price handler (initial l.width) event := by
    simp only [price, Code.estimate, tagsEq, cellsEq]
  have bounds := bounded (price handler (initial l.width)) _ event (List.mem_finRange event)
  rw [← same] at bounds
  have depth := Nat.le_trans bounds.2 frames
  obtain ⟨r, ok⟩ := handler.ready.funded (argument event) x 0
  have le := Nat.le_trans r.property.2.1 (Nat.le_trans bounds.1 grant)
  refine ⟨r, ok _ ?_, le⟩
  intro n h
  change (handler.body.estimate (argument event) x).depth ≤ l.frames at depth
  simp [Limits.gate, Nat.not_lt.mpr (Nat.le_trans h le), Nat.not_lt.mpr depth]
  rfl

def step (handler : Handler) (l : Limits) (x : buffers.El) (event : Fin 257) :
    Except String (Turn l.width) := do
  let xs := argument event
  let ⟨r, _⟩ ← handler.body.runChecked xs x 0 l.gate
  let make := fun (s : buffers.El) (action : Action) => do
    if valid : fixed l.width s then
      return Turn.mk s valid action r.need r.spent r.returned (by
        have h := r.settled
        have hi : Owned.held x = 0 := rfl
        have ho : Owned.held r.out = 0 := by
          generalize r.out = y
          rcases y with _ | _ | _ | _ | y
          all_goals first | rfl | exact Empty.elim y
        rw [hi, ho] at h
        omega)
    else throw "pipe handler changed buffer shape"
  match r.out with
  | .inl s =>
    if event.val == 256 then throw "Read after EOF"
    make s .read
  | .inr (.inl s) => make s (.write (← output s))
  | .inr (.inr (.inl s)) => make s .reject
  | .inr (.inr (.inr (.inl s))) => make s .end
  | .inr (.inr (.inr (.inr e))) => nomatch e

end V.Pipe
