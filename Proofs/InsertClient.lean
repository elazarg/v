import Proofs.InsertProof

/-! A client can discard the exit tag when it brings enough space. Its
proof depends only on the strengthened public contract. -/
namespace V.Library.Insert.Client
open Named Store

def rules := Import.singleLaw law

def program : Prog (Import [api]) api.Input Buffer :=
  .seq (.prim (.invoke api (List.mem_singleton_self _))) (.seq .ununit (.branch .skip .skip))

def promise : Contract api.Input Buffer where
  requires x free := Sorted x.1.data ∧ x.1.required 1 ≤ free
  ensures x _ r :=
    r.1.data = insertRight x.2.1 x.1.data ∧ Sorted r.1.data ∧
    r.2.Fits (api.bill.budget x.1.data.length)

theorem verified : program.Verified (Import.withLaws rules) promise := by
  intro x s pre
  obtain ⟨sorted, enough⟩ := pre
  refine ⟨trivial, ?_⟩
  rintro ⟨⟨choice, _⟩, usage⟩ facts
  have fits : usage.Fits (api.bill.budget x.1.data.length) := facts.1.1
  have valid : usage.Valid := facts.1.2.2.2.1
  have post : outcome x.1 x.2.1 s choice := facts.2
  cases choice with
  | inr old => exact False.elim (Nat.not_lt.mpr enough post.2)
  | inl out =>
    obtain ⟨exactData, order⟩ := post.2.2 sorted
    refine ⟨exactData, order, ?_⟩
    change (usage.seq (Usage.zero.seq .zero)).Fits _
    rw [Usage.zero_seq, Usage.seq_zero valid]
    exact fits

theorem link {providers : List Procedure} (h : Import.Certified rules providers) :
    promise.Models ((program.link (Import.table h.bindings)).run sem) :=
  Import.substituteWith verified h

theorem supplied : Import.Certified rules [provider] := Import.single_iff.mpr certified

end V.Library.Insert.Client
