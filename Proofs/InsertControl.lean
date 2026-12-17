import Proofs.InsertProof

/-! A provider can satisfy the published V clauses, including sequence
preservation on refusal, while failing the stronger insertion law. -/
namespace V.Library.Insert.Control
open Named Store

def source := include_str "../examples/lib/append-only.vlib"

def appendOnly : Procedure :=
  (embedded source "insort_right").get (by decide +kernel)

theorem accepted : api.accepts appendOnly = true := by decide +kernel

def input : api.Input := (Buffer.ofList [1,6],(4 : Word),())

/-- Four free cells suffice to grow this full two-word buffer. -/
theorem witness :
    ((api.bind appendOnly accepted).code.run sem input 4).1.1 =
      Sum.inl (⟨[1,6,4],4,by decide⟩ : Buffer) := by kernel_rfl

theorem rejects (p : Procedure) (ok : api.accepts p = true)
    (run : ((api.bind p ok).code.run sem input 4).1.1 =
      Sum.inl (⟨[1,6,4],4,by decide⟩ : Buffer)) : ¬api.certifies law p := by
  rw [Signature.certifies_iff ok]
  intro satisfies
  have result := satisfies input 4
  change outcome input.1 input.2.1 4 ((api.bind p ok).code.run sem input 4).1.1 at result
  erw [run] at result
  have sorted : Sorted [1,6] := by decide
  have wrong : ([1,6,4] : List Word) = insertRight 4 [1,6] := (result.2.2 sorted).1
  exact (by decide : ([1,6,4] : List Word) ≠ insertRight 4 [1,6]) wrong

theorem rejected : ¬api.certifies law appendOnly := rejects appendOnly accepted witness

/-- A later correct provider cannot certify a different, earlier binding. -/
theorem rejected_first (rest : List Procedure) :
    ¬ Import.Certified (Import.singleLaw law) (appendOnly :: rest) := by
  intro proof
  apply rejected
  exact proof.correct api (List.mem_singleton_self _) appendOnly (by simp [accepted])

end V.Library.Insert.Control
