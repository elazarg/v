import V.ModuleName
import V.LinearMeasure
import V.Walk
import V.PoolSyntax
import V.LinearExitFacts

namespace V.Linear
open Owned

/-- Detached word storage carries one credit for its eventual release. -/
structure SavedWord where
  value : Word

instance : Footprint SavedWord := ⟨fun _ => 1, fun _ => 1⟩

/-- An opaque output capability. Only the host introduces these identities.
    Its one cell is live independently of buffered data and saved credits. -/
structure Sink where
  key : Nat
  deriving DecidableEq

instance : Footprint Sink := ⟨fun _ => 1, fun _ => 0⟩

/-- A name and an ordered row of constructors. The row ends with an
    uninhabited alternative. Names survive elaboration even for newtypes. -/
inductive Port where
  | array
  | pending
  | walk
  | cell
  | sink
  | pair (left right : Port)
  | choice (name tag : String) (payload rest : Port)
  | void
  deriving DecidableEq, Inhabited

-- A type can have several fields referring to the same earlier declaration.
-- The checker shares those rows. Avoid rewalking their entire expansion.
attribute [-instance] instDecidableEqPort

private def Port.decEqShared (a b : Port) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a, b with
    | .pair l r, .pair u v =>
      match l.decEqShared u with
      | .isFalse h => .isFalse (by simp [h])
      | .isTrue h =>
        match r.decEqShared v with
        | .isFalse g => .isFalse (by simp [g])
        | .isTrue g => .isTrue (by rw [h, g])
    | .choice n t l r, .choice m s u v =>
      if e : n = m ∧ t = s then
        match l.decEqShared u with
        | .isFalse h => .isFalse (by simp [h])
        | .isTrue h =>
          match r.decEqShared v with
          | .isFalse g => .isFalse (by simp [g])
          | .isTrue g => .isTrue (by rw [e.1, e.2, h, g])
      else .isFalse (by simp; grind)
    | x, y => instDecidableEqPort x y

instance Port.same : DecidableEq Port := Port.decEqShared

def Port.name : Port → String
  | .array => "array"
  | .pending => "pending"
  | .walk => "walk"
  | .cell => "cell"
  | .sink => "sink"
  | .pair a b => s!"({a.name}, {b.name})"
  | .choice n .. => n
  | .void => "<empty>"

/-- The built-in exits use the same terminated sum rows as declarations. -/
private def twoCases (name first : String) (a : Port) (second : String) (b : Port) :=
  Port.choice name first a (.choice name second b .void)

def reservation := twoCases "reservation" "ready" .pending "refused" .array
def opening := twoCases "opening" "ready" .walk "refused" .array
def progress := twoCases "progress" "yielded" .walk "done" .array

def loanRow (name : String) (payload : Port) := twoCases name "ok" payload "full" payload
def arrayLoanResult := loanRow "loan(array)" .array
def loanResult := loanRow "loan" (.pair .array .array)
def reportInput := Port.pair .array (.pair .array .array)
def commitResult := twoCases "commit" "ok" reportInput "short" reportInput
def patchResult := twoCases "patch" "ok" .array "short" .array

def primitives : List Port :=
  [.array, .pending, .walk, .cell, .sink, reservation, opening, progress,
   arrayLoanResult, loanResult, commitResult, patchResult]

def Port.El : Port → Type
  | .array => Buffer
  | .pending => Pending
  | .walk => Walk
  | .cell => SavedWord
  | .sink => Sink
  | .pair a b => a.El × b.El
  | .choice _ _ a b => a.El ⊕ b.El
  | .void => Empty

instance : Footprint Empty := ⟨Empty.elim, Empty.elim⟩

/-- Visit only the active path. Building both child dictionaries eagerly
    would expand a shared type graph into a potentially exponential tree. -/
private def Port.measure (stock : {A : Type} → [Footprint A] → A → Nat) :
    (p : Port) → p.El → Nat
  | .array, v => stock (A := Buffer) v
  | .pending, v => stock (A := Pending) v
  | .walk, v => stock (A := Walk) v
  | .cell, v => stock (A := SavedWord) v
  | .sink, v => stock (A := Sink) v
  | .pair a b, v => measure stock a v.1 + measure stock b v.2
  | .choice _ _ a b, v =>
    Sum.elim (fun x => measure stock a x) (fun y => measure stock b y) v
  | .void, v => Empty.elim v

instance Port.meter (p : Port) : Footprint p.El :=
  ⟨p.measure (@cells), p.measure (@held)⟩

private def Port.path : (p : Port) → p.El → Tags
  | .array, b => @tags Buffer _ b
  | .pending, p => @tags Pending _ p
  | .walk, _ | .cell, _ | .sink, _ => .hole
  | .pair a b, v => .pair (path a v.1) (path b v.2)
  | .choice _ _ a b, v =>
    Sum.elim (fun x => .tag false (path a x)) (fun y => .tag true (path b y)) v
  | .void, v => Empty.elim v

private def Port.roomAt : (p : Port) → p.El → Nat → Nat
  | .array, b => available b
  | .pending, _ | .walk, _ | .cell, _ | .sink, _ | .pair .., _ => fun _ => 0
  | .choice _ _ a b, v => Sum.elim (fun x => roomAt a x) (fun y => roomAt b y) v
  | .void, v => Empty.elim v

instance Port.tagged (p : Port) : Tagged p.El := ⟨p.path, p.roomAt⟩

/-- Every successful run witnesses an edge in the inferred relation. The
    gate still checks the actual grant at each prefix before continuing. -/
structure Code (k : Nat) (A B : Type) [Footprint A] [Footprint B] [Tagged A] [Tagged B] where
  flow : Flow k
  run : (args : Vector Word k) → (a : A) → (space : Nat) → (Nat → Except String Unit) →
    Except String {r : Receipt a B space // flow.Covers args r}

/-- A visit or removal bounded both by a word and by the allocation
    has two valid symbolic prices. Only the selected proof changes. -/
inductive Code.ExtentBound where
  | width | capacity

/-- Only a continuation with a mandatory request needs growth headroom.
    Its capacity argument must also cover the possible larger owner. -/
def Form.thenSpace (first : Form k) (getGrowth : Unit → Form k) (next : Form k) : Form k :=
  if next.dominated (.const 0) then first
  else
    let growth := getGrowth ()
    first.join (growth.add (next.after growth))

@[simp] theorem Form.thenSpace_zero (first : Form k) (growth : Unit → Form k) :
    first.thenSpace growth (.const 0) = first := by
  simp [Form.thenSpace, Form.dominated, Form.const]

namespace Code
variable {A B C : Type} [Footprint A] [Footprint B] [Footprint C]
  [Tagged A] [Tagged B] [Tagged C] {k : Nat}

/-- The receipt depends on the arguments, owner and available storage.
    Any gate admitting all requests up to its grant produces that receipt. -/
def RespondsAt (f : Code k A B) (xs : Vector Word k) (x : A) (s : Nat) : Prop :=
  ∃ r : {r : Receipt x B s // f.flow.Covers xs r},
      ∀ gate : Nat → Except String Unit,
        (∀ n, n ≤ r.val.need → gate n = .ok ()) → f.run xs x s gate = .ok r

def Responsive (f : Code k A B) : Prop :=
  ∀ xs x s, f.RespondsAt xs x s

/-- A sufficient entry allowance. Smaller pools may still make progress. -/
def Ready (f : Code k A B) (req : Form k) : Prop :=
  ∀ xs x s, req.eval (cells x - 1) xs ≤ s → f.RespondsAt xs x s

theorem Ready.ofResponsive {f : Code k A B} (h : f.Responsive) : f.Ready (.const 0) :=
  fun xs x s _ => h xs x s

theorem Ready.responsive {f : Code k A B} {req : Form k} (h : f.Ready req)
    (zero : req.dominated (.const 0) = true) : f.Responsive := by
  intro xs x s
  apply h
  exact Nat.le_trans (Form.eval_le_of_dominated zero _ _) (by simp)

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

def withArgs (f : Code j A B) (pass : Vector (Operand k) j) : Code k A B :=
  ⟨f.flow.pass pass, fun args a s gate => do
    let ⟨u, h⟩ ← f.run (pass.map (Operand.read args)) a s gate
    return ⟨u, h.pass⟩⟩

def call (f : Code j A B) (pass : Vector (Operand k) j) : Code k A B :=
  charge 1 (f.withArgs pass)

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

end Code

abbrev Body (k : Nat) (a b : Port) := Code k a.El b.El

abbrev TotalBody (k : Nat) (a b : Port) := {f : Body k a b // f.Responsive}

namespace Potential

/-- Count a promised run as occupied as soon as it is reserved. Neither
    this logical length nor the potential is a source of liquid credit. -/
structure Stock where
  len : Nat
  phi : Nat

def Stock.ofSize (n c : Nat) : Stock := ⟨n, 2*n - c⟩

def Stock.add (u v : Stock) : Stock := ⟨u.len + v.len, u.phi + v.phi⟩

def stock : (a : Port) → a.El → Stock
  | .array, b => .ofSize b.data.size b.capacity
  | .pending, p =>
    Pending.casesOn (motive := fun _ => Stock) p fun b w _ =>
      .ofSize (b.data.size + w) b.capacity
  | .choice _ _ a b, x => Sum.elim (stock a) (stock b) x
  | .pair a b, x => (stock a x.1).add (stock b x.2)
  | .void, x => Empty.elim x
  | _, _ => ⟨0, 0⟩

/-- The first inequality funds the current gate. The second leaves enough
    potential for the next gate. The last three do the same for storage,
    including the overlap of the old and new allocations. -/
def Bound (p w : Nat) (u v : Stock) (before after need give peak : Nat) : Prop :=
  need ≤ p + u.phi ∧
  need + v.phi ≤ give + p + u.phi ∧
  after + v.phi ≤ before + u.phi + 2*w ∧
  v.len ≤ u.len + w ∧
  peak ≤ u.phi + u.len + 3*w

def Valid (f : Body k a b) (paid width : Form k) : Prop :=
  ∀ xs x s gate r, f.run xs x s gate = .ok r →
    Bound (paid.eval 0 xs) (width.eval 0 xs) (stock a x) (stock b r.val.out)
      (cells x) (cells r.val.out) r.val.need r.val.give r.val.peak

/-- A public amortized budget applies to the dispatch-inclusive call.
    Both quantities are functions of the word arguments alone. -/
structure Budget (k : Nat) where
  paid : Form k
  width : Form k

def Budget.pass (u : Budget k) (args : Vector (Operand j) k) : Budget j :=
  ⟨u.paid.pass args, u.width.pass args⟩

def Budget.pretty (u : Budget k) (names : List String) : String :=
  s!"amortized steps <= {u.paid.pretty names}, slots <= {u.width.pretty names}"

end Potential

structure Function where
  decl : OwnFn
  input : Port
  output : Port
  body : Body decl.params.length input output
  requiredSpace : Form decl.params.length
  ready : body.Ready requiredSpace
  /-- A published allowance is independent of the private estimate.
      Like a receipt certificate, it covers the dispatch-inclusive body. -/
  progress : Option (Form decl.params.length)
  progress_ok : ∀ r ∈ progress, (body.charge 1).Ready r
  certificates : List (Certificate (body.flow.charge 1))
  measures : List (MeasureProof (body.flow.charge 1))
  conditions : List (ExitFact (body.flow.charge 1))
  budgets : List (CheckedBudget (body.flow.charge 1))
  amortized : Option (Potential.Budget decl.params.length)
  amortized_ok : ∀ u ∈ amortized, Potential.Valid (a := input) (b := output)
    (body.charge 1) u.paid u.width

  /-- A second bound on this implementation. Importing a contract
      never imports this private estimate. -/
  alternativeGrant : Option (Form decl.params.length)
  alternative_ok : ∀ u ∈ alternativeGrant, ∀ xs owner s gate r,
    (body.charge 1).run xs owner s gate = .ok r →
      r.val.need ≤ u.eval (cells owner - 1) xs

def Function.mayRequireSpace (f : Function) : Bool :=
  !f.requiredSpace.dominated (.const 0)

theorem Function.responsive (f : Function) (ok : f.mayRequireSpace = false) :
    f.body.Responsive :=
  f.ready.responsive (by simpa [mayRequireSpace] using ok)

/-- A function's public price includes its dispatch. -/
def Function.flow (f : Function) := f.body.flow.charge 1

def Function.forWords (f : Function) (args : Vector Word f.decl.params.length) :=
  f.flow.concrete args

private def Effect.pretty (e : Effect k) (names : List String) : String :=
  s!"grant at_most {e.grant.pretty names} extra_cells at_most {e.peak.pretty names} frames {e.depth}"

def Port.alternatives : Port → List (String × List Bool)
  | .choice _ tag _ rest =>
    (tag, [false]) :: rest.alternatives.map fun (name, path) => (name, true :: path)
  | _ => []

def Port.publicExits (p : Port) (types : List LinearType) : Bool :=
  primitives.contains p || types.any (fun d => d.name == p.name && d.publicCases)

private def publicRows (types : List LinearType) (p : Port) (label : String)
    (choose : List Bool → Flow k) (names : List String) : List String :=
  if p.publicExits types then
    p.alternatives.filterMap fun (tag, path) =>
      let filtered := choose path
      if filtered.edges.isEmpty then none else
        let e := filtered.summary
        some s!"  {label} {p.name}.{tag} {e.pretty names} net_debit at_most {e.debit.pretty names} growth at_most {e.growth.pretty names}"
  else []

private def verified (names : List String) (caps : Caps names.length) : String :=
  let bounds := [
    caps.grant.map fun cap => s!"grant <= {cap.pretty names}",
    caps.extra.map fun cap => s!"extra_cells <= {cap.pretty names}",
    caps.frames.map fun cap => s!"frames <= {cap}",
    caps.debit.map fun cap => s!"net_debit <= {cap.pretty names}",
    caps.growth.map fun cap => s!"growth <= {cap.pretty names}"].filterMap id
  if bounds.isEmpty then "" else " verified " ++ String.intercalate ", " bounds

private def proofRow (names : List String) {flow : Flow names.length}
    (cert : Certificate flow) : String :=
  let status := verified names cert.toCaps
  let price := (flow.under cert.guard).summary
  s!"  {cert.guard.pretty names} {price.pretty names}{status}"

private def budgetRow (names : List String) (out : String)
    {flow : Flow names.length} (b : CheckedBudget flow) : String :=
  s!"  on {out}.{b.exitName}{verified names b.toCaps}"

private def conditionRow (names : List String) (out : String)
    {flow : Flow names.length} (claim : ExitFact flow) : String :=
  let param := match claim.value with
    | .param i => names[i.val]?.getD "?"
    | .lit w => toString w.val
  let comparison := if claim.positive then "> 0" else "== 0"
  s!"  on {out}.{claim.exitName} verified implies {param} {comparison}"

/-- Show the boundary on each direct dependency, even inside nested arms.
    Linked-only functions keep their original compact summary. -/
private def dependencies (f : OwnFn) (linkedProgress aliases : Std.HashSet String) : List String :=
  let calls := f.body.flatMap (OwnStmt.calls aliases)
  if calls.any (·.1 == .contract) then
    calls.eraseDups.flatMap fun (mode, name) => match mode with
      | .contract =>
        let label := if ModuleName.isPrivate name then "<private>" else name
        let receipt := s!"  uses contract {label}"
        if linkedProgress.contains name then [receipt, s!"    progress from linked implementation of {label}"]
        else [receipt]
      | .linked => [if ModuleName.isPrivate name then "  uses linked <private>" else s!"  uses linked {name}"]
  else []

def Function.summary (f : Function) (types : List LinearType := [])
    (linkedProgress : Std.HashSet String := {}) (aliases : Std.HashSet String := {}) : String :=
  let names := f.decl.params
  let params := f.input.name :: names.map ("word " ++ ·)
  let flow := f.flow
  let head := s!"own {f.decl.name}({String.intercalate ", " params}) returns {f.output.name} {flow.summary.pretty names}"
  let alternatives := f.alternativeGrant.toList.map fun cap =>
    s!"  also grant at_most {cap.pretty names}"
  let published := f.progress.toList.map fun r => s!"  verified progress with {r.pretty names} free_cells"
  let amortized := f.amortized.toList.map fun u => s!"  verified {u.pretty names}"
  let storage := if f.mayRequireSpace then [s!"  progress sufficient free cells {f.requiredSpace.pretty names}"] else []
  String.intercalate "\n" (head :: alternatives ++ publicRows types f.input "from" flow.fromTag names ++
    publicRows types f.output "on" flow.toTag names ++ f.certificates.map (proofRow names) ++
    f.measures.map (·.pretty f.output.name) ++
    f.conditions.map (conditionRow names f.output.name) ++
    f.budgets.map (budgetRow names f.output.name) ++ published ++ amortized ++
    dependencies f.decl linkedProgress aliases ++ storage)

end V.Linear
