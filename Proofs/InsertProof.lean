import V.Proof
import V.Library.Insert

/-! Exact insertion for the exported procedure, for all lengths and allowances. -/
namespace V.Library.Insert
open Named Store

def source := include_str "../lib/insert.vlib"
def insert := vproc "insort_right" from source
abbrev api := insert.api
abbrev provider := insert.provider

/-- Insertion is total at the advertised storage threshold. On refusal
the original allocation and its contents return intact. -/
def outcome (b : Buffer) (v : Word) (free : Nat) : Sum Buffer Buffer → Prop
  | .inl out =>
    b.required 1 ≤ free ∧ out.data.Perm (v :: b.data) ∧
    (Sorted b.data → out.data = insertRight v b.data ∧ Sorted out.data)
  | .inr old => old = b ∧ free < b.required 1

def law : api.Law := fun (xs, value, _) free (out, _) =>
  outcome xs value free out

namespace CodeProof

/-- Identify the helper before export filtering. The case equation below
independently checks its use in the exported call. -/
private def localLoan? (src key : String) : Option Loan.Func := do
  let .ok tokens := Scalar.lex src | none
  let .ok (_, rest) := Modules.exports.run tokens | none
  let .ok (lib, _) := Modules.parse {} rest | none
  lib.loans.find? (·.name == key)

def resolved : Loan.Func := (localLoan? source "place").get (by decide +kernel)

theorem resolved_eq : resolved = place := by kernel_rfl

def result (f : Loan.Func) (p : Pending) (v : Word) : Buffer :=
  (editBuffer f (write p (fun _ => sentinel)) [] [v]).2

theorem cases_eq : insert.casesOf = fun x s Q =>
    (x.1.reserve 1 s).elim (fun p => Q (.inl (result resolved p x.2.1), ()))
                           (fun b => Q (.inr b, ())) := by kernel_rfl

theorem data {b : Buffer} {p : Pending} {s : Nat} (x : Word)
    (h : b.reserve 1 s = .inl p) :
    (result place p x).data = Loan.Each.scan carry x (b.data ++ [sentinel]) := by
  change (place.run (write p (fun _ => sentinel)).data [] [x]).1 = _
  obtain ⟨same, width, _⟩ := Buffer.ready_spec h
  rw [place_run]
  simp [write, same, width]

end CodeProof

open CodeProof in
theorem certified : api.certifies law provider := by
  apply insert.certify
  rintro ⟨(b : Buffer),v,_⟩ s
  rw [cases_eq, resolved_eq]
  apply b.reserve_cases 1 s
  · intro p enough h
    change outcome b v s (.inl (result place p v))
    refine ⟨enough, ?_, ?_⟩
    · rw [data v h]
      exact scan_perm _ _
    · intro sorted
      rw [data v h, scan_insert v sorted]
      exact ⟨rfl, insert_sorted v sorted⟩
  · exact fun small => ⟨rfl, small⟩

end V.Library.Insert
