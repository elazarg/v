import V.Pool

namespace V.Pool

/-- Values reachable at a pool boundary. A choice records only the path
    actually taken through the row. A job exposes its entry name and
    arguments, while the result of executing its code appears at dispatch. -/
inductive Value where
  | word (x : Word)
  | queue (front back : List Nat)
  | job (entry : String) (n x fuel : Nat)
  | array (data : Array Word) (capacity : Nat)
  | pending (data : Array Word) (capacity count : Nat)
  | walk (data : Array Word) (capacity pos : Nat)
  | saved (x : Word)
  | sink (key : Nat)
  | pair (a b : Value)
  | chosen (name tag : String) (value : Value)
  | rest (value : Value)
  deriving DecidableEq

def ownerValue : (p : Linear.Port) → p.El → Value
  | .array, b => .array b.data b.capacity
  | .pending, p =>
    let r := Owned.cancel.run p 0
    .pending r.out.data r.out.capacity r.give
  | .walk, w => .walk w.buf.data w.buf.capacity w.pos
  | .cell, x => .saved x.value
  | .sink, x => .sink x.key
  | .pair a b, v => .pair (ownerValue a v.1) (ownerValue b v.2)
  | .choice name tag a b, v =>
    match v with
    | .inl x => .chosen name tag (ownerValue a x)
    | .inr y => .rest (ownerValue b y)
  | .void, v => Empty.elim v

/-- For two values of one port the audit loses no ownership data.
    This includes the contents behind a pending reservation. -/
theorem ownerValue_injective (p : Linear.Port) (x y : p.El)
    (h : ownerValue p x = ownerValue p y) : x = y := by
  induction p with
  | void => exact Empty.elim x
  | cell | sink =>
    cases x; cases y
    simp [ownerValue] at h
    cases h; rfl
  | array =>
    cases x; cases y
    simp [ownerValue] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | pending =>
    obtain ⟨⟨_, _, _⟩, _, _⟩ := x
    obtain ⟨⟨_, _, _⟩, _, _⟩ := y
    simp [ownerValue, Owned.cancel] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  | walk =>
    obtain ⟨⟨_, _, _⟩, _, _⟩ := x
    obtain ⟨⟨_, _, _⟩, _, _⟩ := y
    simp [ownerValue] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  | pair a b l r =>
    cases x; cases y
    simp only [ownerValue, Value.pair.injEq] at h
    exact Prod.ext (l _ _ h.1) (r _ _ h.2)
  | choice name tag a b l r =>
    cases x <;> cases y <;> simp [ownerValue] at h
    · exact congrArg Sum.inl (l _ _ h)
    · exact congrArg Sum.inr (r _ _ h)

def assetValue : Asset → Value
  | .word w => .word w
  | .queue q => .queue q.front q.back
  | .job j => .job j.entry.name j.n j.x j.fuel
  | .buffer b => .array b.data b.capacity
  | .linear p v => ownerValue p v

/-- Compare actions and handles independently of expression syntax,
    ledger charges, diagnostic text and source locations. -/
inductive Action where
  | delivery | branch | draw | release | burn
  | word (name : String) | assign (name : String)
  | apply (fn array : String) (inputs : List String)
  | owner (fn : String) (source dest : List String)
  | queue (name : String) | array (name : String)
  | push (name : String) | pop (name : String)
  | read (name : String) (index : Nat) | write (name : String) (index : Nat)
  | muladd (name : String) | move (name dest : String) | drop (name : String)
  | spawn (name fn : String) (source : Option String)
  | grant (name : String) | dispatch (name : String) | cancel (name : String)
  deriving DecidableEq

private def Action.describe : Action → String
  | .delivery => "result delivery"
  | .branch => "if"
  | .draw => "draw"
  | .release => "release"
  | .burn => "burn"
  | .word n => s!"word {n}"
  | .assign n => s!"set {n}"
  | .apply f a inputs => s!"call {f}({String.intercalate ", " (a :: inputs)})"
  | .owner f src dst => s!"let {String.intercalate ", " dst} = call {f}({String.intercalate ", " src})"
  | .queue n => s!"queue {n}"
  | .array n => s!"array {n}"
  | .push n => s!"push {n}"
  | .pop n => s!"pop {n}"
  | .read n i => s!"read {n} {i}"
  | .write n i => s!"write {n} {i}"
  | .muladd n => s!"muladd {n}"
  | .move n m => s!"move {n} {m}"
  | .drop n => s!"drop {n}"
  | .spawn n f src => s!"spawn {n} {f}" ++ src.elim "" (fun q => s!" from {q}")
  | .grant n => s!"grant {n}"
  | .dispatch n => s!"dispatch {n}"
  | .cancel n => s!"cancel {n}"

def action : Option Op → Action
  | none => .delivery
  | some op => match op with
    | .word n _ => .word n
    | .assign n _ => .assign n
    | .branch .. => .branch
    | .apply f a inputs .. => .apply f a inputs
    | .bindOwner dst fn src _ => .owner fn src.names dst.names
    | .draw _ => .draw
    | .release _ => .release
    | .burn _ => .burn
    | .queue n => .queue n
    | .array n => .array n
    | .push n _ => .push n
    | .pop n => .pop n
    | .read n i => .read n i
    | .write n i _ => .write n i
    | .muladd n .. => .muladd n
    | .move n m => .move n m
    | .drop n => .drop n
    | .spawn n fn .. => .spawn n fn none
    | .spawnFrom n fn _ q => .spawn n fn (some q)
    | .grant n _ => .grant n
    | .dispatch n => .dispatch n
    | .cancel n => .cancel n

structure Observation where
  action : Action
  refusal : Option Refusal
  result : Option Word
  scalar : Option Nat
  live : List (String × Value)
  deriving DecidableEq

def AuditEvent.observe (e : AuditEvent) : Observation :=
  ⟨action e.op, e.refusal, e.result, e.scalar, e.after.live.map fun (n, v) => (n, assetValue v)⟩

private def firstWord (a b : Array Word) : String := Id.run do
  for h : i in [:min a.size b.size] do
    have lt : i < min a.size b.size := h.upper
    let x := a[i]'(Nat.lt_min.mp lt).1
    let y := b[i]'(Nat.lt_min.mp lt).2
    if x != y then return s!"word[{i}] {x.val} vs {y.val}"
  return s!"length {a.size} vs {b.size}"

private def arrayDiff (xs ys : Array Word) (c d : Nat) : String :=
  if c != d then s!"capacity {c} vs {d}" else firstWord xs ys

private def difference : Value → Value → String
  | .word x, .word y | .saved x, .saved y => s!"word {x.val} vs {y.val}"
  | .array xs c, .array ys d => arrayDiff xs ys c d
  | .pending xs c i, .pending ys d j =>
    if i != j then s!"reserved count {i} vs {j}" else arrayDiff xs ys c d
  | .walk xs c i, .walk ys d j =>
    if i != j then s!"walk position {i} vs {j}" else arrayDiff xs ys c d
  | .pair a b, .pair x y =>
    if a = x then "second " ++ difference b y else "first " ++ difference a x
  | .chosen n t x, .chosen m u y =>
    if n == m && t == u then s!"{n}.{t} " ++ difference x y else s!"exit {n}.{t} vs {m}.{u}"
  | .chosen n t _, .rest _ | .rest _, .chosen n t _ => s!"different exit at {n}.{t}"
  | .rest a, .rest b => difference a b
  | .queue .., .queue .. => "queue contents differ"
  | .job .., .job .. => "job or funding differs"
  | .sink .., .sink .. => "sink identity differs"
  | _, _ => "value kinds differ"

private def describeDiff (a b : Observation) : String := Id.run do
  if a.action ≠ b.action then return s!"action {a.action.describe} vs {b.action.describe}"
  if a.refusal ≠ b.refusal then return s!"exit {a.refusal.elim "ok" toString} vs {b.refusal.elim "ok" toString}"
  if a.result != b.result then return s!"result {a.result.map Fin.val} vs {b.result.map Fin.val}"
  if a.scalar != b.scalar then return s!"scalar {a.scalar} vs {b.scalar}"
  for (n, x) in a.live, (m, y) in b.live do
    if n != m then return s!"handle '{n}' vs '{m}'"
    if x ≠ y then return s!"handle '{n}' {difference x y}"
  return s!"live handles {a.live.length} vs {b.live.length}"

/-- Compare in execution order. Construct at most one pair of projections
    at a time. The proof about the entire list is erased by Lean. -/
private def checkRows (i : Nat) : (a b : List AuditEvent) →
    Except String (PLift (a.map AuditEvent.observe = b.map AuditEvent.observe))
  | [], [] => .ok ⟨rfl⟩
  | [], _ :: _ => .error s!"event {i}: left pool already ended"
  | _ :: _, [] => .error s!"event {i}: right pool already ended"
  | x :: xs, y :: ys => do
    if h : x.observe = y.observe then
      let ⟨tail⟩ ← checkRows (i + 1) xs ys
      return ⟨by simp only [List.map_cons, h, tail]⟩
    else
      let op := x.op.map Op.label |>.getD "delivery"
      throw s!"event {i} ({op}): {describeDiff x.observe y.observe}"

variable {p q : Pool} {env env' : List Entry}

/-- Tie the two audits to the admitted source programs. A closed store
    on its own would make every pair of successful programs look equal. -/
structure Comparison (env env' : List Entry) (p q : Pool) where
  left : {a : Plan p // Linked env a ∧ a.state.store.live = []}
  right : {b : Plan q // Linked env' b ∧ b.state.store.live = []}
  a : Audit left.val.state
  b : Audit right.val.state
  ranLeft : a = left.val.execute ()
  ranRight : b = right.val.execute ()
  same : a.events.reverse.map AuditEvent.observe = b.events.reverse.map AuditEvent.observe

def compareClosed (env : List Entry) (p : Pool) (env' : List Entry) (q : Pool) :
    Except String (Comparison env env' p q) := do
  let left ← (prepare env p).mapError ("left pool: " ++ ·)
  let right ← (prepare env' q).mapError ("right pool: " ++ ·)
  let a := left.val.execute ()
  let b := right.val.execute ()
  let ⟨h⟩ ← checkRows 1 a.events.reverse b.events.reverse
  return ⟨left, right, a, b, rfl, rfl, h⟩

theorem Comparison.sound (c : Comparison env env' p q) :
    let l := c.left.val
    let r := c.right.val
    (l.execute ()).events.reverse.map AuditEvent.observe =
      (r.execute ()).events.reverse.map AuditEvent.observe ∧
    c.a.spent ≤ l.state.work ∧ c.b.spent ≤ r.state.work ∧
    l.state.host + (l.state.free + c.a.extra) + c.a.spent + l.state.burned = p.steps ∧
    r.state.host + (r.state.free + c.b.extra) + c.b.spent + r.state.burned = q.steps := by
  obtain ⟨ha, ea⟩ := closed_balance c.left.val c.left.property.2
  obtain ⟨hb, eb⟩ := closed_balance c.right.val c.right.property.2
  rw [← c.ranLeft] at ha ea
  rw [← c.ranRight] at hb eb
  exact ⟨by rw [← c.ranLeft, ← c.ranRight]; exact c.same, ha, hb, ea, eb⟩

def Comparison.report (c : Comparison env env' p q) : String :=
  String.intercalate "\n" [
    s!"same data in {c.a.events.length} events for these two closed executions",
    s!"left spent={c.a.spent} {c.left.val.state.summary}",
    s!"right spent={c.b.spent} {c.right.val.state.summary}"]

end V.Pool
