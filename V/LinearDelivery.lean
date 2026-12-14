import V.LinearScopeProgress
import V.LinearDistribute

namespace V.Linear.Code
open Owned

/-- Resolve a dotted path to the complete input of a loan. Each lift
    preserves the untouched sibling and charges a projection step.
    Only fallible calls need to distribute that sibling over exits. -/
def focusLoan {F : Port → Type} (input : Port) (leaf : F input)
    (left : ∀ x y, F x → F (.pair x y)) (right : ∀ x y, F y → F (.pair x y)) :
    List Bool → (a : Port) → Except String (F a)
  | [], p =>
    if h : input = p then .ok (h ▸ leaf)
    else .error s!"expected '{input.name}', found '{p.name}'"
  | false :: path, .pair x y => left x y <$> focusLoan input leaf left right path x
  | true :: path, .pair x y => right x y <$> focusLoan input leaf left right path y
  | _ :: _, _ => .error "first and second require a pair of owners"

/-- A frame-local value beside an owner. It has no independent footprint
    and cannot escape into the public ownership language. -/
structure Delivered (A R : Type) where
  owner : A
  value : R

variable {A R : Type} [Footprint A] [Tagged A]
variable {k : Nat} {a b : Port}

instance : Footprint (Delivered A R) := ⟨fun x => cells x.owner, fun x => held x.owner⟩
instance : Tagged (Delivered A R) := ⟨fun x => tags x.owner, fun x => room x.owner⟩

/-- A refusal has no result slot, even temporarily. -/
abbrev Delivery (A R : Type) := Delivered A R ⊕ (A ⊕ Empty)

/-- A fixed loan already returns its value beside the receipt. Place it
    inside the success payload to use the same binder as a growing loan. -/
def WithResult.deliver (f : WithResult k a b R) : Code k a.El (Delivered b.El R) :=
  ⟨f.flow, fun xs x s gate => do
    let (v, ⟨r, h⟩) ← f.run xs x s gate
    return ⟨⟨⟨r.out, v⟩, r.need, r.give, r.work, r.peak, r.frames, r.balance, r.fits,
      r.capacity, r.extra, r.bounded⟩, h⟩⟩

theorem WithResult.Responsive.deliver {f : WithResult k a b R} (h : f.Responsive) :
    f.deliver.Responsive := by
  intro xs x s
  obtain ⟨v, ⟨r, hr⟩, run⟩ := h xs x s
  refine ⟨⟨⟨⟨r.out, v⟩, r.need, r.give, r.work, r.peak, r.frames, r.balance, r.fits,
    r.capacity, r.extra, r.bounded⟩, hr⟩, fun gate allow => ?_⟩
  simp only [WithResult.deliver, run gate allow]
  rfl

/-- Use one local binding step only in the arm that receives a word. -/
def receive (body : Body (k+1) a b) :
    Code k (Delivered a.El (Borrow.Result true)) b.El :=
  ⟨(body.flow.closeWord wordLimit).charge 0, fun xs x s gate => do
    let .word w := x.value
    let next := bindWord (fun _ _ => w) wordLimit (fun ys _ => withinLimit w ys) 1 body
    let ⟨r, h⟩ ← next.run xs x.owner s gate
    return ⟨⟨r.out, r.need, r.give, r.work, r.peak, r.frames, r.balance, r.fits,
      r.capacity, r.extra, r.bounded⟩, h⟩⟩

theorem Ready.receive {body : Body (k+1) a b} {req : Form (k+1)} (h : body.Ready req) :
    (Code.receive body).Ready (req.pass (prices wordLimit)) := by
  intro xs x s space
  obtain ⟨owner, val⟩ := x
  cases val with
  | word w =>
    have bound := Ready.bindWord (read := fun _ _ => w) (cap := wordLimit)
      (bound := fun env _ => withinLimit w env) (cost := 1) h
    obtain ⟨⟨r, hr⟩, run⟩ := bound xs owner s space
    refine ⟨⟨⟨r.out, r.need, r.give, r.work, r.peak, r.frames, r.balance, r.fits, r.capacity,
      r.extra, r.bounded⟩, hr⟩, fun gate openGate => ?_⟩
    simp only [Code.receive, run gate openGate]
    rfl

/-- The two branches rejoin with the same output port. Only success
    receives a word, and the choice itself costs one step. -/
def handleWord (yes : Body (k+1) a b) (no : Body k a b) :
    Code k (Delivery a.El (Borrow.Result true)) b.El :=
  ((receive yes).branch (no.branch absurd)).charge 0

def handlerSpace (r : Form (k+1)) (s : Form k) : Form k :=
  (r.pass (prices wordLimit)).join (s.join (.const 0))

theorem Ready.handleWord {yes : Body (k+1) a b} {no : Body k a b}
    {r : Form (k+1)} {s : Form k} (hy : yes.Ready r) (hn : no.Ready s) :
    (Code.handleWord yes no).Ready (handlerSpace r s) :=
  (hy.receive.branch (hn.branch (.ofResponsive Responsive.absurd))).charge 0

/-- Substitution may change the word and the branch taken by its consumer.
    Closing its scope covers all values in either implementation. -/
theorem PortableAt.handleWord {yes yes' : Body (k+1) a b} {no no' : Body k a b}
    {r : Form (k+1)} {s : Form k} (hy : PortableAt yes yes' r) (hn : PortableAt no no' s) :
    PortableAt (Code.handleWord yes no) (Code.handleWord yes' no') (handlerSpace r s) :=
  ⟨by simp only [Code.handleWord, Code.charge, Code.branch, receive, hy.same, hn.same],
    hy.left.handleWord hn.left, hy.right.handleWord hn.right⟩

variable {j : Nat} (p : Borrow.Program j true) (args : Vector (Operand k) j)
  (price : Time k) (sound : ∀ n xs, p.bound.eval n ≤ price.eval n xs)

def OnSuccess.keepWord {input : Port} {r : Bool} (returns : r = true) :
    OnSuccess input r (Delivered input.El (Borrow.Result true)) :=
  ⟨fun owner value => ⟨owner, returns ▸ value⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def deliverWord : Code k Buffer (Delivery Buffer (Borrow.Result true)) :=
  growingLoan p args price sound (.keepWord rfl)

theorem deliverWord_responsive : (deliverWord p args price sound).Responsive :=
  growingLoan_responsive p args price sound (.keepWord rfl)

/-- The result is from the same run as the returned owner. In particular
    successful zero and refusal are different injections. -/
theorem deliverWord_receipt (xs : Vector Word k) (b : Buffer) (space : Nat)
    (gate : Nat → Except String Unit)
    (allowed : gate (1 + j + p.entryCost b.data.size b.capacity) = .ok ()) :
    let out := p.run b (args.map (Operand.read xs)) space
    ∃ receipt, (deliverWord p args price sound).run xs b space gate = .ok receipt ∧
      receipt.val.work = 1 + j + out.work ∧
      receipt.val.out = match out.result with
        | .ok v => Sum.inl ⟨out.after, v⟩
        | .full => Sum.inr (Sum.inl b) := by
  intro out
  simp only [deliverWord, growingLoan, allowed, arrayPolicy]
  refine ⟨_, rfl, rfl, ?_⟩
  change (OnSuccess.keepWord (input := .array) rfl).exit out.after out.result = _
  cases h : out.result with
  | ok => rfl
  | full =>
    have unchanged := out.unchanged (by rw [h]; rfl)
    rw [unchanged.1]
    rfl

end V.Linear.Code
