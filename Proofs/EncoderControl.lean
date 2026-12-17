import Proofs.Encoder

/-! The ordinary V contract permits a provider which returns the
unchanged handle, including when the cursor has work to do. -/
namespace V.Library.Encoder.Control
open Named Store

def source := include_str "../examples/lib/stalled-encoder.vlib"
def stalled := vproc "advance" from source

theorem accepted : advance.api.accepts stalled.provider = true := by decide +kernel

def stationary : advance.api.Law := fun input _ out => out.1 = input.1

theorem unchanged : ∀ (input : advance.api.Input) (free : Nat),
    ((advance.api.bind stalled.provider accepted).code.run sem input free).1.1 = input.1 := by
  kernel_rfl

theorem stalled_certified : advance.api.certifies stationary stalled.provider :=
  (Signature.certifies_iff accepted stationary).mpr unchanged

/-- For every finite sequence of fully funded turns, all the dispatches
succeed and the final handle is exactly the original one. -/
theorem stuck (job : Job) (inputs : List resume.Words) :
    resume.dispatchAll rfl (advance.api.bind stalled.provider accepted) job inputs = some job := by
  obtain ⟨last, done, eq⟩ := resume.dispatchAll_induct rfl accepted stalled_certified
    (fun _ h => h = job) (by
      intro _ h ws r eq _ same
      exact (show r.1.1 = h from same).trans eq) job rfl inputs
  exact done.trans (congrArg some eq)

theorem rejects_stall {p : Procedure} (ok : advance.api.accepts p = true)
    (same : ∀ (input : advance.api.Input) (free : Nat),
      ((advance.api.bind p ok).code.run sem input free).1.1 = input.1) :
    ¬advance.api.certifies progress p := by
  rw [Signature.certifies_iff ok]
  intro claim
  let job := initial (Buffer.ofList [7])
  have one := claim (job, 0#32, ()) 0
  change Step job ((advance.api.bind p ok).code.run sem (job, 0#32, ()) 0).1.1 at one
  erw [same] at one
  exact (by decide : (1 : Nat) ≠ 1 - 1) one.2

theorem rejected : ¬advance.api.certifies progress stalled.provider :=
  rejects_stall accepted unchanged

end V.Library.Encoder.Control
