import V.ArrayRoutine
import V.LinearBind
import V.LinearPair

namespace V.Linear.Code
open Owned

variable {k j : Nat} {r : Bool} (p : Borrow.Tail j false r)

/-- A fixed tail cannot refuse. Return its typed result with the receipt
    from the same execution, before choosing whether to keep the word. -/
private def loanReceipt (b : Buffer) (words : Vector Word j) (space : Nat) :
    Borrow.Result r × Receipt b Buffer space :=
  let limit := p.quote b.data.size words
  let out := p.run b words (by simp)
  (out.result, ⟨out.after, 1 + j + limit, limit - out.work, 1 + j + out.work, 0, 1 + p.depth,
    by have paid : out.work ≤ limit := p.quotePaid b words (by simp); simp [held, Nat.add_assoc, Nat.add_sub_of_le paid],
    by simp [cells, out.capacity], Nat.zero_le _, 0, Nat.zero_le _⟩)

private def loanFlow (price : Time k) : Flow k :=
  let cost := (Time.const (1 + j)).add price
  .one (e := { grant := .single cost, debit := cost, depth := 1 + p.depth, facts.stable := true })

variable (args : Vector (Operand k) j) (price : Time k)
  (sound : ∀ n xs, p.quote n (args.map (Operand.read xs)) ≤ price.eval n xs)

include sound in
private theorem loan_covers (xs : Vector Word k) (b : Buffer) (space : Nat) :
    (loanFlow p price).Covers xs (loanReceipt p b (args.map (Operand.read xs)) space).2 := by
  let words := args.map (Operand.read xs)
  have bound := Nat.le_trans (sound _ xs) (price.mono xs b.fits)
  obtain ⟨len, cap⟩ := (Borrow.Routine.fixed_receipt p b words space).2.2
  simp only [Borrow.Routine.code, Borrow.Program.plain, words] at len cap
  refine ⟨_, _, List.mem_cons_self, Path.same_capacity cap len, ?_, ?_⟩
  · simp [Effect.Covers, loanReceipt, cells, cap] <;> omega
  · simp [Facts.Holds, loanReceipt, room, available, cap, len]

variable (xs : Vector Word k) (b : Buffer) (space : Nat) (gate : Nat → Except String Unit)

/-- Both loan forms check the full published price at the actual length
    before entering the helper. -/
private def runLoan : Except String (Borrow.Result r ×
    {u : Receipt b Buffer space // (loanFlow p price).Covers xs u}) := do
  let words := args.map (Operand.read xs)
  gate (1 + j + p.quote b.data.size words)
  let receipt := loanReceipt p b words space
  return (receipt.1, ⟨receipt.2, loan_covers p args price sound xs b space⟩)

private def fixedLoan : WithResult k .array .array (Borrow.Result r) :=
  ⟨loanFlow p price, runLoan p args price sound⟩

def borrowFixed : Body k .array .array :=
  (fixedLoan p args price sound).discard

/-- Bind one immutable word only after every sibling has been restored.
    No second scan or owner copy. The symbolic continuation admits every
    possible word. -/
private def bindLoan {a dest : Port} (loan : WithResult k a a (Borrow.Result true))
    (body : Body (k+1) a dest) : Body k a dest :=
  ⟨loan.flow.seq ((body.flow.closeWord wordLimit).charge 0), fun env owner free check => do
    let (result, receipt) ← loan.run env owner free check
    let .word w := result
    runNext receipt (bindWord (fun _ _ => w) wordLimit (fun ys _ => withinLimit w ys) 1 body) check⟩

def borrowFixedInto {dest : Port} (helper : Borrow.Tail j false true)
    (operands : Vector (Operand k) j) (cost : Time k)
    (covers : ∀ n env, helper.quote n (operands.map (Operand.read env)) ≤ cost.eval n env)
    (body : Body (k+1) .array dest) : Body k .array dest :=
  bindLoan (fixedLoan helper operands cost covers) body

/-- Compile the projections once. Each step has the same gate and
    framing as an explicit first or second block. -/
private def focusLoan (loan : WithResult k .array .array (Borrow.Result true)) :
    List Bool → (a : Port) → Except String (WithResult k a a (Borrow.Result true))
  | [], .array => .ok loan
  | [], a => .error s!"expected 'array', found '{a.name}'"
  | false :: path, .pair x _ => return (← focusLoan loan path x).first.step
  | true :: path, .pair _ y => return (← focusLoan loan path y).second.step
  | _ :: _, _ => .error "first and second require a pair of owners"

def borrowFocusedInto {a dest : Port} (path : List Bool) (helper : Borrow.Tail j false true)
    (operands : Vector (Operand k) j) (cost : Time k)
    (covers : ∀ n env, helper.quote n (operands.map (Operand.read env)) ≤ cost.eval n env)
    (body : Body (k+1) a dest) : Except String (Body k a dest) := do
  let loan ← focusLoan (fixedLoan helper operands cost covers) path a
  return bindLoan loan body

@[simp] theorem borrowFocusedInto_nil {dest : Port} (helper : Borrow.Tail j false true)
    (covers : ∀ n env, helper.quote n (args.map (Operand.read env)) ≤ price.eval n env)
    (body : Body (k+1) .array dest) :
    borrowFocusedInto [] helper args price covers body =
      .ok (borrowFixedInto helper args price covers body) := rfl

theorem borrowFixed_denied {msg : String}
    (denied : gate (1 + j + p.quote b.data.size (args.map (Operand.read xs))) = .error msg) :
    (borrowFixed p args price sound).run xs b space gate = .error msg := by
  simp only [borrowFixed, WithResult.discard, fixedLoan, runLoan, denied]; rfl

/-- A successful loan returns exactly the helper's buffer and unused work.
    Length and capacity suffice to preserve room at every total allowance. -/
theorem borrowFixed_receipt
    (allowed : gate (1 + j + p.quote b.data.size (args.map (Operand.read xs))) = .ok ()) :
    let out := (Borrow.Routine.fixed p).code.run b (args.map (Operand.read xs)) space
    ∃ receipt, (borrowFixed p args price sound).run xs b space gate = .ok receipt ∧
      let u : Receipt b Buffer space := receipt.val
      u.out = out.after ∧ u.need = 1 + j + p.quote b.data.size (args.map (Operand.read xs)) ∧
      u.work = 1 + j + out.work ∧ u.give = p.quote b.data.size (args.map (Operand.read xs)) - out.work ∧
      u.frames = 1 + p.depth ∧ u.peak = 0 ∧ u.out.data.size = b.data.size ∧
      u.out.capacity = b.capacity ∧ room u.out = room b := by
  obtain ⟨len, cap⟩ := (Borrow.Routine.fixed_receipt p b (args.map (Operand.read xs)) space).2.2
  simp only [borrowFixed, WithResult.discard, fixedLoan, runLoan, allowed]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, len, cap, ?_⟩
  funext total
  simp only [Borrow.Routine.code, Borrow.Program.plain] at len cap
  simp [loanReceipt, room, available, len, cap]

/-- Keeping the result has exactly the gates and effects of the ordinary
    loan followed by a one-step binding of the returned word. This is
    a specification. The implementation evaluates the helper once. -/
theorem borrowFixedInto_run {dest : Port} (helper : Borrow.Tail j false true)
    (covers : ∀ n env, helper.quote n (args.map (Operand.read env)) ≤ price.eval n env)
    (body : Body (k+1) .array dest) :
    (borrowFixedInto helper args price covers body).run xs b space gate = (do
      let u ← (borrowFixed helper args price covers).run xs b space gate
      let .word w := (helper.run b (args.map (Operand.read xs)) (by simp)).result
      runNext u (bindWord (fun _ _ => w) wordLimit (fun ys _ => withinLimit w ys) 1 body) gate) := by
  cases entry : gate (1 + j + helper.quote b.data.size (args.map (Operand.read xs))) <;>
    simp only [borrowFixedInto, bindLoan, borrowFixed, WithResult.discard, fixedLoan, runLoan, entry] <;> rfl

private theorem fixedLoan_responsive :
    (fixedLoan p args price sound).Responsive := by
  intro env x s
  let out := loanReceipt p x (args.map (Operand.read env)) s
  refine ⟨out.1, ⟨out.2, loan_covers p args price sound env x s⟩, ?_⟩
  intro check allow
  have entry := allow _ (Nat.le_refl _)
  simp only [fixedLoan, runLoan]
  erw [entry]
  rfl

theorem Responsive.borrowFixed : (Code.borrowFixed p args price sound).Responsive :=
  (fixedLoan_responsive p args price sound).discard

/-- Framing a sibling and charging a projection both preserve zero growth. -/
private theorem focusLoan_responsive {loan : WithResult k .array .array (Borrow.Result true)}
    (h : loan.Responsive) (growth : ∀ edge ∈ loan.flow.edges, edge.2.growth = .const 0)
    (path : List Bool) {a : Port}
    {f : WithResult k a a (Borrow.Result true)} (ok : focusLoan loan path a = .ok f) :
    f.Responsive ∧ (∀ edge ∈ f.flow.edges, edge.2.growth = .const 0) := by
  induction path generalizing a with
  | nil =>
    cases a <;> simp [focusLoan] at ok
    exact ok ▸ And.intro h growth
  | cons side path ih =>
    cases side <;> cases a <;> simp only [focusLoan] at ok <;> try contradiction
    · rename_i x y
      cases sub : focusLoan loan path x <;> simp [sub, bind, Except.bind, pure, Except.pure] at ok
      subst f
      refine ⟨(ih sub).1.first.step, fun edge mem => ?_⟩
      obtain ⟨_, inner, rfl⟩ := List.mem_map.mp mem
      obtain ⟨src, srcMem, rfl⟩ := List.mem_map.mp inner
      exact (ih sub).2 src srcMem
    · rename_i x y
      cases sub : focusLoan loan path y <;> simp [sub, bind, Except.bind, pure, Except.pure] at ok
      subst f
      refine ⟨(ih sub).1.second.step, fun edge mem => ?_⟩
      obtain ⟨_, inner, rfl⟩ := List.mem_map.mp mem
      obtain ⟨src, srcMem, rfl⟩ := List.mem_map.mp inner
      exact (ih sub).2 src srcMem

/-- A fixed loan cannot increase the owner's footprint, so the continuation
    keeps its full storage allowance. It sees the same word for every gate
    admitting the combined request. -/
theorem borrowFocusedInto_responsive {a dest : Port} (path : List Bool)
    (helper : Borrow.Tail j false true) (operands : Vector (Operand k) j) (cost : Time k)
    (covers : ∀ n env, helper.quote n (operands.map (Operand.read env)) ≤ cost.eval n env)
    {body : Body (k+1) a dest} {code : Body k a dest}
    {req : Form k}
    (hb : ∀ w, (bindWord (fun _ _ => w) wordLimit (fun ys _ => withinLimit w ys) 1 body).Ready req)
    (ok : borrowFocusedInto path helper operands cost covers body = .ok code) :
    code.Ready req := by
  unfold borrowFocusedInto at ok
  cases focus : focusLoan (fixedLoan helper operands cost covers) path a with
  | error msg => simp [focus, bind, Except.bind] at ok
  | ok loan =>
    simp [focus, bind, Except.bind, pure, Except.pure] at ok
    subst code
    intro env x s enough
    obtain ⟨responsive, growth⟩ := focusLoan_responsive
      (fixedLoan_responsive helper operands cost covers)
      (by simp [fixedLoan, loanFlow, Flow.one]) path focus
    obtain ⟨w, u, hu⟩ := responsive env x s
    have fits : cells u.val.out ≤ cells x := by
      obtain ⟨p, e, mem, _, ⟨_, _, _, bound, _⟩, _⟩ := u.property
      have zero : e.growth = .const 0 := growth (p,e) mem
      simpa only [zero, Form.eval_const, Nat.add_zero] using bound
    have space : req.eval (cells u.val.out - 1) env ≤ cells x + s - cells u.val.out :=
      Nat.le_trans (req.mono env (Nat.sub_le_sub_right fits 1)) (by omega)
    cases w with
    | word w =>
      obtain ⟨v, hv⟩ := hb w env u.val.out _ space
      refine ⟨⟨u.val.seq v.val, u.property.seq v.property⟩, fun check allow => ?_⟩
      change ∀ n, n ≤ u.val.credit.request v.val.need → check n = .ok () at allow
      obtain ⟨before, after⟩ := u.val.credit.split_gate allow
      have left := hu check before
      have right := hv _ after
      simp only [bindLoan, runNext, left, bind, pure, Except.bind, Except.pure, right]
      rfl

end V.Linear.Code
