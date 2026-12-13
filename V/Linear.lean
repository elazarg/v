import V.Walk
import V.PoolSyntax
import V.LinearHint

namespace V.Linear
open Owned

/-- Detached word storage carries one credit for its eventual release. -/
structure SavedWord where
  value : Word

instance : Footprint SavedWord := ⟨fun _ => 1, fun _ => 1⟩

/-- A name and an ordered row of constructors. The row ends with an
    uninhabited alternative. Names survive elaboration even for newtypes. -/
inductive Port where
  | array
  | pending
  | walk
  | cell
  | pair (left right : Port)
  | choice (name tag : String) (payload rest : Port)
  | void
  deriving DecidableEq, Inhabited

-- A type can have several fields referring to the same earlier declaration.
-- The checker shares those rows. Avoid rewalking their entire expansion.
attribute [-instance] instDecidableEqPort

instance Port.same : DecidableEq Port := fun a b =>
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b (fun _ => instDecidableEqPort a b)

def Port.name : Port → String
  | .array => "array"
  | .pending => "pending"
  | .walk => "walk"
  | .cell => "cell"
  | .pair a b => s!"({a.name}, {b.name})"
  | .choice n .. => n
  | .void => "<empty>"

/-- The built-in exits use the same terminated sum rows as declarations. -/
private def twoCases (name first : String) (a : Port) (second : String) (b : Port) :=
  Port.choice name first a (.choice name second b .void)

def reservation := twoCases "reservation" "ready" .pending "refused" .array
def opening := twoCases "opening" "ready" .walk "refused" .array
def progress := twoCases "progress" "yielded" .walk "done" .array

def loanResult := twoCases "loan" "ok" (.pair .array .array) "full" (.pair .array .array)
def reportInput := Port.pair .array (.pair .array .array)
def commitResult := twoCases "commit" "ok" reportInput "short" reportInput
def patchResult := twoCases "patch" "ok" .array "short" .array

def primitives : List Port :=
  [.array, .pending, .walk, .cell, reservation, opening, progress, loanResult, commitResult, patchResult]

def Port.El : Port → Type
  | .array => Buffer
  | .pending => Pending
  | .walk => Walk
  | .cell => SavedWord
  | .pair a b => a.El × b.El
  | .choice _ _ a b => a.El ⊕ b.El
  | .void => Empty

instance : Footprint Empty := ⟨Empty.elim, Empty.elim⟩

/-- Visit only the active path. Building both child dictionaries eagerly
    would expand a shared type graph into a potentially exponential tree. -/
private def Port.measure (buf : Buffer → Nat) (wait : Pending → Nat) (walk : Walk → Nat)
    (word : SavedWord → Nat) :
    (p : Port) → p.El → Nat
  | .array, v => buf v
  | .pending, v => wait v
  | .walk, v => walk v
  | .cell, v => word v
  | .pair a b, v => measure buf wait walk word a v.1 + measure buf wait walk word b v.2
  | .choice _ _ a b, v =>
    Sum.elim (fun x => measure buf wait walk word a x) (fun y => measure buf wait walk word b y) v
  | .void, v => Empty.elim v

instance Port.meter (p : Port) : Footprint p.El :=
  ⟨p.measure cells cells cells cells, p.measure held held held held⟩

private def Port.path : (p : Port) → p.El → Tags
  | .array, b => @tags Buffer _ b
  | .pending, _ | .walk, _ | .cell, _ => .hole
  | .pair a b, v => .pair (path a v.1) (path b v.2)
  | .choice _ _ a b, v =>
    Sum.elim (fun x => .tag false (path a x)) (fun y => .tag true (path b y)) v
  | .void, v => Empty.elim v

private def Port.roomAt : (p : Port) → p.El → Nat → Nat
  | .array, b => available b
  | .pending, _ | .walk, _ | .cell, _ | .pair .., _ => fun _ => 0
  | .choice _ _ a b, v => Sum.elim (fun x => roomAt a x) (fun y => roomAt b y) v
  | .void, v => Empty.elim v

instance Port.tagged (p : Port) : Tagged p.El := ⟨p.path, p.roomAt⟩

/-- Every successful run witnesses an edge in the inferred relation. The
    gate still checks the actual grant at each prefix before continuing. -/
structure Code (k : Nat) (A B : Type) [Footprint A] [Footprint B] [Tagged A] [Tagged B] where
  flow : Flow k
  run : (args : Vector Word k) → (a : A) → (space : Nat) → (Nat → Except String Unit) →
    Except String {r : Receipt a B space // flow.Covers args r}

namespace Code
variable {A B C : Type} [Footprint A] [Footprint B] [Footprint C]
  [Tagged A] [Tagged B] [Tagged C] {k : Nat}

def skip : Code k A A :=
  ⟨.one (e := { facts.stable := true }), fun _ a s _ => .ok ⟨Action.skip.run a s,
    ⟨_, _, List.mem_cons_self, Path.same_rel, by simp [Effect.Covers, Action.skip], by simp [Facts.Holds, Action.skip]⟩⟩⟩

/-- Continue after a checked receipt. The continuation may have been
    instantiated with a scalar result of the first operation. The same
    storage and credit rules apply in either case. -/
@[inline] def runNext {flow : Flow k} {args : Vector Word k} {a : A} {space : Nat}
    (u : {r : Receipt a B space // flow.Covers args r}) (g : Code k B C)
    (gate : Nat → Except String Unit) :
    Except String {r : Receipt a C space // (flow.seq g.flow).Covers args r} := do
  let ⟨v, hv⟩ ← g.run args u.val.out (cells a + space - cells u.val.out)
    (fun n => gate (u.val.credit.request n))
  return ⟨u.val.seq v, u.property.seq hv⟩

def seq (f : Code k A B) (g : Code k B C) : Code k A C :=
  ⟨f.flow.seq g.flow, fun args a space gate => do
    runNext (← f.run args a space gate) g gate⟩

/-- Check the full fixed prefix before running the body. Dispatch adds
    a frame. Tag operations and local computations occupy no new frame. -/
def charge (frames : Nat) (f : Code k A B) (cost : Nat := 1) : Code k A B :=
  ⟨f.flow.charge frames cost, fun args a space gate => do
    gate cost
    let ⟨r, h⟩ ← f.run args a space (fun n => gate (cost + n))
    return ⟨r.charge frames cost, h.charge frames cost⟩⟩

def call (f : Code j A B) (pass : Vector (Operand k) j) : Code k A B :=
  charge 1 ⟨f.flow.pass pass, fun args a s gate => do
    let ⟨u, h⟩ ← f.run (pass.map (Operand.read args)) a s gate
    return ⟨u, h.pass⟩⟩

def branch (f : Code k A C) (g : Code k B C) : Code k (A ⊕ B) C :=
  ⟨f.flow.branch g.flow, fun args a s gate =>
    match a with
    | .inl x => do
      let ⟨u, h⟩ ← f.run args x s gate
      return ⟨⟨u.out, u.need, u.give, u.work, u.peak, u.frames, u.balance, u.fits,
        u.capacity, u.extra, u.bounded⟩, h.left g.flow⟩
    | .inr y => do
      let ⟨v, h⟩ ← g.run args y s gate
      return ⟨⟨v.out, v.need, v.give, v.work, v.peak, v.frames, v.balance, v.fits,
        v.capacity, v.extra, v.bounded⟩, h.right f.flow⟩⟩

def absurd : Code k Empty A := ⟨⟨[]⟩, fun _ a => a.elim⟩

/-- Repack the one live payload without allocating another buffer. -/
private def pack (tag : Bool) (f : A → B) (hc : ∀ a, cells (f a) = cells a)
    (hh : ∀ a, held (f a) = held a) (ht : ∀ a, tags (f a) = .tag tag (tags a))
    (hr : ∀ a, room (f a) = room a) : Code k A B :=
  ⟨.one (.push tag) { facts.stable := true }, fun _ a _ _ => .ok ⟨⟨f a, 0, 0, 0, 0, 0, by simp [hh], by simp [hc],
    Nat.zero_le _, 0, Nat.zero_le _⟩, ⟨_, _, List.mem_cons_self, by rw [ht]; exact Path.push_rel tag,
      by simp [Effect.Covers, hc], by simp [Facts.Holds, hr]⟩⟩⟩

def left : Code k A (A ⊕ B) := pack false .inl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
def right : Code k B (A ⊕ B) := pack true .inr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Refusal returns the original capacity and all but two credits. Success
    retains the grant and at most max(capacity, count) extra slots. Use two
    affine alternatives for the two possible growth policies. -/
private def reservationFlow (count : Operand k) : Flow k :=
  let c := Form.capacity
  let n := Form.operand count
  let ask := Time.ofForm ((Form.const 2).add (c.add n))
  let empty : Effect k := { grant := .single (.const 2), debit := .const 2, facts.zero := [count] }
  let ready := fun growth => (Path.emit [false],
    { grant := .single ask, debit := ask, peak := .single (.ofForm (c.add growth)), growth,
      facts := { positive := [count], fits := [count] } : Effect k })
  let refused : Effect k := {
    grant := .single ask, debit := .const 2,
    facts := { positive := [count], refused := [count], stable := true } }
  ⟨[ready c, ready n, (.emit [true], refused), (.emit [false], empty)]⟩

private theorem reserve_covers (count : Operand k) (args : Vector Word k) (b : Buffer) (s : Nat) :
    (reservationFlow count).Covers args ((Owned.reserve (count.read args).val).run b s) := by
  have := b.fits
  have total : 1 + b.capacity + s - (1 + b.capacity) = s := by omega
  simp only [Owned.reserve]
  split
  · by_cases hz : (count.read args).val = 0
    · refine ⟨_, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)), Path.emit_rel [false] .hole, ?_, ?_⟩
      · simp [Effect.Covers, cells, hz]
      · simp [Facts.Holds, hz]
    · refine ⟨_, _, List.mem_cons_self, Path.emit_rel [false] .hole, ?_, ?_⟩
      · simp [Effect.Covers, cells] <;> omega
      · simp [Facts.Holds, room, available, cells, total] <;> omega
  · split
    · by_cases h : (count.read args).val ≤ b.capacity
      · refine ⟨_, _, List.mem_cons_self, Path.emit_rel [false] .hole, ?_, ?_⟩
        · simp [Effect.Covers, cells] <;> omega
        · simp [Facts.Holds, room, available, cells, total]; split <;> omega
      · refine ⟨_, _, List.mem_cons_of_mem _ List.mem_cons_self, Path.emit_rel [false] .hole, ?_, ?_⟩
        · simp [Effect.Covers, cells] <;> omega
        · simp [Facts.Holds, room, available, cells, total]; split <;> omega
    · refine ⟨_, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        Path.emit_rel [true] (tags b), ?_, ?_⟩
      · simp [Effect.Covers, cells] <;> omega
      · simp [Facts.Holds, room, available, cells, total]; split <;> omega

def reserve (count : Operand k) : Code k Buffer reservation.El :=
  let acquire : Code k Buffer Reservation :=
    ⟨reservationFlow count, fun args b space gate => do
      let u := (Owned.reserve (count.read args).val).run b space
      gate u.need
      return ⟨u, reserve_covers count args b space⟩⟩
  acquire.seq (branch left (left.seq right))

def fill (value : Operand k) : Code k Pending Buffer :=
  ⟨.one .any, fun args p s _ => .ok ⟨(Owned.finish (value.read args)).run p s,
    ⟨_, _, List.mem_cons_self, Path.any_rel, by simp [Effect.Covers, Owned.finish, cells], by simp [Facts.Holds]⟩⟩⟩

def cancel : Code k Pending Buffer :=
  ⟨.one .any, fun _ p s _ => .ok ⟨Owned.cancel.run p s,
    ⟨_, _, List.mem_cons_self, Path.any_rel, by simp [Effect.Covers, Owned.cancel, cells], by simp [Facts.Holds]⟩⟩⟩

end Code

abbrev Body (k : Nat) (a b : Port) := Code k a.El b.El

structure Function where
  decl : OwnFn
  input : Port
  output : Port
  body : Body decl.params.length input output
  certificates : List (Certificate (body.flow.charge 1))

/-- A function's public price includes its dispatch. -/
def Function.flow (f : Function) := f.body.flow.charge 1

def Function.forWords (f : Function) (args : Vector Word f.decl.params.length) :=
  f.flow.concrete args

private def Effect.pretty (e : Effect k) (names : List String) : String :=
  s!"grant at_most {e.grant.pretty names} extra_cells at_most {e.peak.pretty names} frames {e.depth}"

private def Port.alternatives : Port → List (String × List Bool)
  | .choice _ tag _ rest =>
    (tag, [false]) :: rest.alternatives.map fun (name, path) => (name, true :: path)
  | _ => []

private def publicRows (types : List LinearType) (p : Port) (label : String)
    (choose : List Bool → Flow k) (names : List String) : List String :=
  if primitives.contains p || types.any (fun d => d.name == p.name && d.publicCases) then
    p.alternatives.filterMap fun (tag, path) =>
      let filtered := choose path
      if filtered.edges.isEmpty then none else
        let e := filtered.summary
        some s!"  {label} {p.name}.{tag} {e.pretty names} net_debit at_most {e.debit.pretty names} growth at_most {e.growth.pretty names}"
  else []

private def proofRow (names : List String) {flow : Flow names.length}
    (cert : Certificate flow) : String :=
  let bounds := [
    cert.grant.map fun cap => s!"grant <= {cap.pretty names}",
    cert.extra.map fun cap => s!"extra_cells <= {cap.pretty names}",
    cert.frames.map fun cap => s!"frames <= {cap}"].filterMap id
  let status := if bounds.isEmpty then "" else " verified " ++ String.intercalate ", " bounds
  let price := (flow.under cert.guard).summary
  s!"  {cert.guard.pretty names} {price.pretty names}{status}"

def Function.summary (f : Function) (types : List LinearType := []) : String :=
  let names := f.decl.params
  let params := f.input.name :: names.map ("word " ++ ·)
  let flow := f.flow
  let head := s!"own {f.decl.name}({String.intercalate ", " params}) returns {f.output.name} {flow.summary.pretty names}"
  String.intercalate "\n" (head :: publicRows types f.input "from" flow.fromTag names ++
    publicRows types f.output "on" flow.toTag names ++ f.certificates.map (proofRow names))

end V.Linear
