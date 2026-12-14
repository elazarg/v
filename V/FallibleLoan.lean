import V.Linear
import V.Borrow

namespace V.Linear.Code
open Owned

variable {k : Nat} {payload : Port} {r : Bool}

/-- A scalar can travel with a successful exit without changing any
    resource observation. Refusal still carries only the owner. -/
structure OnSuccess (payload : Port) (r : Bool) (A : Type) [Footprint A] [Tagged A] where
  pack : payload.El → Borrow.Result r → A
  cells_eq : ∀ b v, cells (pack b v) = cells b
  held_eq : ∀ b v, held (pack b v) = held b
  tags_eq : ∀ b v, tags (pack b v) = tags b
  room_eq : ∀ b v, room (pack b v) = room b

variable {A : Type} [Footprint A] [Tagged A]

def OnSuccess.exit (f : OnSuccess payload r A) (b : payload.El) : Borrow.Completion r → A ⊕ (payload.El ⊕ Empty)
  | .ok value => .inl (f.pack b value)
  | .full => .inr (.inl b)

@[simp] theorem OnSuccess.exit_cells (f : OnSuccess payload r A) (b : payload.El)
    (v : Borrow.Completion r) : cells (f.exit b v) = cells b := by
  cases v with
  | full => rfl
  | ok w => exact f.cells_eq b w

def OnSuccess.discard : OnSuccess payload r payload.El :=
  ⟨fun b _ => b, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

namespace Loan

/-- The caller funds the whole loan before the outcome is known. A
    refusal returns every owner unchanged. Only the success path can grow
    the destination or change the facts known about the payload. -/
structure Policy (k : Nat) where
  fee : Nat
  depth : Nat
  price : Time k
  refusal : Time k
  storage : Form k
  success : Path

def Policy.flow (p : Policy k) : Flow k :=
  let cost := (Time.const p.fee).add p.price
  let ok : Effect k := {
    grant := .single cost, debit := cost, depth := 1 + p.depth,
    peak := .single (.ofForm p.storage), growth := p.storage }
  let full : Effect k := {
    grant := .single cost, debit := (Time.const p.fee).add p.refusal,
    depth := 1 + p.depth, facts.stable := true }
  Flow.binaryWith ok full true p.success .same

variable {before : payload.El} {space : Nat} (p : Policy k)
  (f : OnSuccess payload r A) (out : Borrow.Completion r)
  (after : payload.El) (grant debit work peak : Nat)
  (paid : work ≤ debit ∧ debit ≤ grant)
  (balance : held before = held after)
  (fits : cells after ≤ cells before + peak) (capacity : peak ≤ space)

/-- A linked call can debit its exact work. An abstract implementation
    may instead release the excess only at settlement. The same receipt
    supports both without making the latter savings available early. -/
@[inline] def receipt : Receipt before (A ⊕ (payload.El ⊕ Empty)) space :=
  ⟨f.exit after out, p.fee + grant, grant - debit, p.fee + debit, peak, 1 + p.depth,
    by
      have eq : held (f.exit after out) = held after := by
        cases out with
        | full => rfl
        | ok v => exact f.held_eq after v
      rw [eq]
      omega,
    by rw [OnSuccess.exit_cells]; exact fits,
    capacity, debit - work, by omega⟩

theorem covers (xs : Vector Word k)
    (funded : grant ≤ p.price.eval (cells before - 1) xs)
    (bounded : peak ≤ p.storage.eval (cells before - 1) xs)
    (ok : out.isFull = false → p.success.Rel xs (tags before) (tags after))
    (unchanged : out.isFull = true → after = before ∧ peak = 0 ∧
      debit ≤ p.refusal.eval (cells before - 1) xs) :
    p.flow.Covers xs (receipt p f out after grant debit work peak paid balance fits capacity) := by
  cases out with
  | ok v =>
    have rel : p.success.Rel xs (tags before) (tags after) := ok rfl
    rw [← f.tags_eq after v] at rel
    refine ⟨_, _, List.mem_cons_self, Path.Rel.wrap rel [false], ?_, by simp [Facts.Holds]⟩
    simp [Effect.Covers, receipt] <;> omega
  | full =>
    obtain ⟨same, zero, refused⟩ := unchanged rfl
    subst after
    refine ⟨_, _, List.mem_cons_of_mem _ List.mem_cons_self,
      Path.same_rel.wrap [true, false], ?_, ?_⟩
    · simp [Effect.Covers, receipt] <;> omega
    · simp [Facts.Holds, receipt, OnSuccess.exit]
      rfl

end Loan
end V.Linear.Code
