import Proofs.Source
import V.Library.Insert

/-!
# Exact insertion for the exported procedure

The kernel checks the complete typed program obtained from the library
against a decomposition into reservation, the two arms and cleanup.
The decomposition is used only to prove the law. No insertion-specific
operation or postcondition is required in the compiler.
-/
namespace V.Library.Insert
open Named Static Store

def source := include_str "../lib/insert.vlib"

def provider : Procedure :=
  (embedded source "insort_right").get (by decide +kernel)

abbrev tagged := Kind.sum .buffer .buffer

def api : Signature :=
  ⟨"insort_right", [("xs", .buffer), ("value", .word)], [("xs", tagged)],
    provider.bill, provider.clauses⟩

theorem accepted : api.accepts provider = true := by decide +kernel

namespace CodeProof

abbrev rest : Fields := [("value", .word)]
abbrev locals : Fields := ("xs.spare", .word)::rest
abbrev W := layout rest

def pushMax : Code (.pair .pending W) (.pair .buffer W) :=
  let p := checked (closeTicket "xs" (("xs", .pending)::rest) (some (.lit sentinel))) (by decide +kernel)
  p.code

/-- Read the helper before export filtering. Comparing it separately
keeps a changed loop from forcing reduction of an entire edit function.
`bound_code` checks that the exported code really uses this helper. -/
private def localLoan? (src key : String) : Option Loan.Func := do
  let .ok tokens := Scalar.lex src | none
  let .ok (_, rest) := Modules.exports.run tokens | none
  let .ok (lib, _) := Modules.parse {} rest | none
  lib.loans.find? (·.name == key)

def resolved : Loan.Func := (localLoan? source "place").get (by decide +kernel)

theorem resolved_eq : resolved = place := by kernel_rfl

def callPlace (f : Loan.Func) : Code (.pair .buffer W) (.pair .buffer W) :=
  let p := checked (pickLoan "xs" (("xs", .buffer)::rest)) (by decide +kernel)
  .seq p.take (.seq (loan f locals "xs" [] (.cons (.var "value") .nil))
    (.seq (.second p.put) (eraseWord _)))

def commit (f : Loan.Func) : Code (.pair .pending W) (.pair tagged W) :=
  .seq (.seq (.seq .skip pushMax) (callPlace f)) (.seq .skip (.first .inl))

def refuse : Code (.pair .buffer W) (.pair tagged W) :=
  .seq .skip (.seq .skip (.first .inr))

def finish : Code (.pair tagged W) (.pair tagged .unit) :=
  let p := checked (discard [("xs",tagged),("value",.word)] "value") (by decide +kernel)
  p.2

def program (f : Loan.Func) : Code (.pair .buffer W) (.pair tagged .unit) :=
  .seq (.seq (.seq .skip (.seq .skip (.first (.prim (.reserve 1)))))
    (.seq (.seq .skip .dist) (.branch (commit f) refuse))) finish

def body := program place

/-- Identify the call arguments, reservation and branches in the binding. -/
theorem bound_code : (api.bind provider accepted).code = .call (program resolved).code := by
  kernel_rfl

theorem code_eq : (api.bind provider accepted).code = .call body.code := by
  rw [bound_code, resolved_eq]
  rfl

def result (p : Pending) (x : Word) : Buffer :=
  (editBuffer place (write p (fun _ => sentinel)) [] [x]).2

theorem run (b : Buffer) (x : Word) (s : Nat) :
    (body.code.run sem (b,x,()) s).1 =
    ((b.reserve 1 s).elim (fun p => Sum.inl (result p x)) Sum.inr, ()) := by
  simp only [body, program, Block.seq, Block.skip, Block.first, Block.prim, Block.dist, Block.branch,
    Block.leaf, Prog.run, Prog.thenRun, sem, Usage.zero_seq]
  simp only [show ∀ n, Usage.zero.cells.remaining n = n from fun n => by simp [Usage.zero, Demand.remaining, Demand.zero]]
  cases b.reserve 1 s <;> rfl

theorem data {b : Buffer} {p : Pending} {s : Nat} (x : Word)
    (h : b.reserve 1 s = .inl p) :
    (result p x).data = Loan.Each.scan carry x (b.data ++ [sentinel]) := by
  change (place.run (write p (fun _ => sentinel)).data [] [x]).1 = _
  obtain ⟨same, width, _⟩ := Buffer.ready_spec h
  rw [place_run]
  simp [write, same, width]

end CodeProof

/-- Insertion is total at the advertised storage threshold. On refusal
the original allocation and its contents return intact. -/
def outcome (b : Buffer) (v : Word) (s : Nat) : Sum Buffer Buffer → Prop
  | .inl out =>
    b.required 1 ≤ s ∧ out.data.Perm (v :: b.data) ∧
    (Sorted b.data → out.data = insertRight v b.data ∧ Sorted out.data)
  | .inr old => old = b ∧ s < b.required 1

def law : api.Law := fun x s y => outcome x.1 x.2.1 s y.1

/-- A proof about the procedure bound from the checked source, including
its existing price, linear accounting and public clauses. -/
theorem certified : api.certifies law provider := by
  rw [Signature.certifies_iff accepted]
  rintro ⟨b,v,_⟩ s
  rw [CodeProof.code_eq]
  change outcome b v s (CodeProof.body.code.run sem (b,v,()) s).1.1
  erw [CodeProof.run b v s]
  cases h : b.reserve 1 s with
  | inr old => exact (Buffer.refused_iff ..).mp h
  | inl p =>
    change outcome b v s (.inl (CodeProof.result p v))
    refine ⟨(Buffer.ready_iff ..).mp ⟨p, h⟩, ?_, ?_⟩
    · rw [CodeProof.data v h]
      exact scan_perm _ _
    · intro sorted
      rw [CodeProof.data v h, scan_insert v sorted]
      exact ⟨rfl, insert_sorted v sorted⟩

end V.Library.Insert
