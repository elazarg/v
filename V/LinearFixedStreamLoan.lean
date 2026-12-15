import V.LinearDelivery
import V.StreamContract

namespace V.Linear.Code.FixedStream
open Owned

/-- A nonempty row of readers, in declaration order. The index counts
    readers after the first. The destination is always outside this row. -/
def readers : Nat → Port
  | 0 => .array
  | n+1 => .pair .array (readers n)

abbrev input (n : Nat) := Port.pair .array (readers n)

def unpack : (n : Nat) → (readers n).El → List Buffer
  | 0, b => [b]
  | n+1, pair => pair.1 :: unpack n pair.2

theorem unpack_length (n : Nat) (bs : (readers n).El) : (unpack n bs).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih bs.2)

private theorem unpack_size (n : Nat) (bs : (readers n).El) :
    Borrow.Stream.size (unpack n bs) ≤ cells bs := by
  induction n with
  | zero =>
    change (bs : Buffer).data.size + 0 ≤ 1 + (bs : Buffer).capacity
    have := (bs : Buffer).fits
    omega
  | succ n ih =>
    change (bs.1 : Buffer).data.size + Borrow.Stream.size (unpack n bs.2) ≤
      1 + (bs.1 : Buffer).capacity + cells bs.2
    have := (bs.1 : Buffer).fits
    exact Nat.add_le_add (by omega) (ih bs.2)

/-- Existing preallocated batches can expose a fallible loan even when
    their output rate is zero. A fixed stream has no allocation setup. -/
structure Checked (f : Borrow.StreamFn) where
  tail : Nat
  arity : f.decl.inputs.length = tail + 1
  cert : Borrow.Stream.Fixed f.decl f.plan f.limit f.markers f.emits f.depth f.run

def check (f : Borrow.StreamFn) : Option (Checked f) := do
  let some cert := f.fixed | none
  match h : f.decl.inputs.length with
  | 0 => none
  | n + 1 => return ⟨n, h, cert⟩

variable {f : Borrow.StreamFn} (c : Checked f) {k : Nat}

private def value {r : Bool} (result : Borrow.Completion r) (ok : result.isFull = false) :
    {v : Borrow.Result r // result = .ok v} :=
  match result with
  | .ok v => ⟨v, rfl⟩
  | .full => by contradiction

private def flow (fee depth : Nat) (price : Time k) : Flow k :=
  let cost := (Time.const fee).add price
  .one (e := {grant := .single cost, debit := cost, depth := 1 + depth, facts.stable := true})

variable (args : Vector (Operand k) f.decl.params.length) (price : Time k)
  (sound : ∀ n xs, f.bound.eval n ≤ price.eval n xs)

/-- Gate the concrete quote once, before running the edit. Both the ordinary
    loan and the binding form use the same execution and receipt. -/
def loan : WithResult k (input c.tail) (input c.tail) (Borrow.Result f.decl.returnsWord) :=
  let fee := 1 + f.decl.params.length
  ⟨flow fee f.depth price, fun xs pair space gate => do
    let b : Buffer := pair.1
    let bs := unpack c.tail pair.2
    let words := args.map (Operand.read xs)
    let grant := f.plan.eval b bs words.toList
    gate (fee + grant)
    let out := f.run b bs words space
    have valid := c.cert.sound b bs words space
    have cap : out.after.capacity = b.capacity := valid.2.1
    have bound : grant ≤ price.eval (cells pair - 1) xs := by
      refine Nat.le_trans (f.plan.eval_le b bs words.toList)
        (Nat.le_trans (f.ceiling _ _) (Nat.le_trans (sound _ xs) (price.mono xs ?_)))
      change b.data.size + Borrow.Stream.size bs ≤ 1 + b.capacity + cells pair.2 - 1
      have : Borrow.Stream.size bs ≤ cells pair.2 := unpack_size c.tail pair.2
      have := b.fits
      omega
    let after : (input c.tail).El := (out.after, pair.2)
    have same : cells after = cells pair := by
      change 1 + out.after.capacity + cells pair.2 = 1 + b.capacity + cells pair.2
      rw [cap]
    let receipt : Receipt pair (input c.tail).El space :=
      ⟨after, fee + grant, grant - out.work, fee + out.work, 0, 1 + f.depth,
       by
         have eq : held after = held pair := rfl
         have paid : out.work ≤ grant := out.paid
         rw [eq]; omega,
       Nat.le_of_eq same, Nat.zero_le _, 0, Nat.zero_le _⟩
    return ((value out.result valid.1).val, ⟨receipt, by
      refine ⟨_, _, List.mem_cons_self, ?_, ?_, ?_⟩
      · change Path.same.Rel xs (.pair (tags b) (tags pair.2)) (.pair (tags out.after) (tags pair.2))
        have len : out.after.data.size = b.data.size := valid.2.2.1
        rw [show tags out.after = tags b by simp only [tags, cap, len]]
        exact @Path.same_rel _ _ _
      · simp [Effect.Covers, receipt, same] <;> omega
      · simp [Facts.Holds, receipt]; rfl⟩)⟩

variable (xs : Vector Word k) (b : Buffer) (rs : (readers c.tail).El) (s : Nat)
  (gate : Nat → Except String Unit)

theorem denied {msg : String}
    (stop : gate (1 + f.decl.params.length +
      f.plan.eval b (unpack c.tail rs) (args.map (Operand.read xs)).toList) = .error msg) :
    (loan c args price sound).run xs (b, rs) s gate = .error msg := by
  simp only [loan, stop]; rfl

/-- The result is produced by the execution that pays this receipt. Each
    reader is returned unchanged, even when the destination was edited. -/
theorem receipt
    (allowed : gate (1 + f.decl.params.length +
      f.plan.eval b (unpack c.tail rs) (args.map (Operand.read xs)).toList) = .ok ()) :
    let bs := unpack c.tail rs
    let words := args.map (Operand.read xs)
    let grant := f.plan.eval b bs words.toList
    let fee := 1 + f.decl.params.length
    let out := f.run b bs words s
    ∃ v u, (loan c args price sound).run xs (b, rs) s gate = .ok (v, u) ∧
      out.result = .ok v ∧ u.val.out = (out.after, rs) ∧ bs.length = f.decl.inputs.length ∧
      f.debit grant out.work out.result.isFull = out.work ∧
      u.val.need = fee + grant ∧ u.val.work = fee + out.work ∧ u.val.give = grant - out.work ∧
      u.val.extra = 0 ∧ u.val.frames = 1 + f.depth ∧ u.val.peak = 0 ∧ out.scratch = 0 ∧
      out.after.capacity = b.capacity ∧ out.after.data.size = b.data.size := by
  intro bs words grant fee out
  have h := c.cert.sound b bs words s
  simp only [loan, allowed]
  exact ⟨_, _, rfl, (value out.result h.1).property, rfl,
    (unpack_length c.tail rs).trans c.arity.symm, by simp [Borrow.StreamFn.debit, c.cert.direct],
    rfl, rfl, rfl, rfl, rfl, rfl, h.2.2.2, h.2.1, h.2.2.1⟩

theorem responsive : (loan c args price sound).Responsive := by
  intro xs pair s
  obtain ⟨v, u, run, _, _, _, _, need, _⟩ := receipt c args price sound xs pair.1 pair.2 s
    (fun _ => .ok ()) rfl
  refine ⟨v, u, fun gate allow => Eq.trans ?_ run⟩
  have pass := allow _ (Nat.le_of_eq need.symm)
  simp only [loan]
  erw [pass]
  rfl

end V.Linear.Code.FixedStream
