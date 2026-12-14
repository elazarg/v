import V.Linear

namespace V.Linear.Code.Loan
open Owned

variable {k : Nat} {payload : Port}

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

def result (name : String) (full : Bool) (after : payload.El) : (loanRow name payload).El :=
  if full then Sum.inr (Sum.inl after) else Sum.inl after

private theorem result_cells (name : String) (full : Bool) (after : payload.El) :
    cells (result name full after) = cells after := by
  cases full <;> rfl

variable {before : payload.El} {space : Nat} (p : Policy k) (name : String)
  (full : Bool) (after : payload.El) (grant debit work peak : Nat)
  (paid : work ≤ debit ∧ debit ≤ grant)
  (balance : held before = held after)
  (fits : cells after ≤ cells before + peak) (capacity : peak ≤ space)

/-- A linked call can debit its exact work. An abstract implementation
    may instead release the excess only at settlement. The same receipt
    supports both without making the latter savings available early. -/
@[inline] def receipt : Receipt before (loanRow name payload).El space :=
  ⟨result name full after, p.fee + grant, grant - debit, p.fee + debit, peak, 1 + p.depth,
    by
      have eq : held (result name full after) = held after := by cases full <;> rfl
      rw [eq]
      omega,
    by rw [result_cells]; exact fits,
    capacity, debit - work, by omega⟩

theorem covers (xs : Vector Word k)
    (funded : grant ≤ p.price.eval (cells before - 1) xs)
    (bounded : peak ≤ p.storage.eval (cells before - 1) xs)
    (ok : full = false → p.success.Rel xs (tags before) (tags after))
    (unchanged : full = true → after = before ∧ peak = 0 ∧
      debit ≤ p.refusal.eval (cells before - 1) xs) :
    p.flow.Covers xs (receipt p name full after grant debit work peak paid balance fits capacity) := by
  cases full with
  | false =>
    refine ⟨_, _, List.mem_cons_self, Path.Rel.wrap (ok rfl) [false], ?_, by simp [Facts.Holds]⟩
    simp [Effect.Covers, receipt, result_cells] <;> omega
  | true =>
    obtain ⟨same, zero, refused⟩ := unchanged rfl
    subst after
    refine ⟨_, _, List.mem_cons_of_mem _ List.mem_cons_self,
      Path.same_rel.wrap [true, false], ?_, ?_⟩
    · simp [Effect.Covers, receipt, result_cells] <;> omega
    · simp [Facts.Holds, receipt]
      rfl

end V.Linear.Code.Loan
