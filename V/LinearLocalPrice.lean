import V.LinearCount
import V.LinearElaboration

namespace V.Linear
open Owned

variable {k : Nat} {a b : Port}

/-- Bound a local in natural arithmetic while keeping its exact word
    for execution. The interval used for tests remains unchanged. -/
def Code.bindPrice (v : LocalWord k a) (rate : Form k)
    (le : ∀ xs y, (v.read xs y).val ≤ rate.eval 0 xs)
    (cost : Nat) (body : Body (k+1) a b) : Body k a b :=
  charge 0 ⟨body.flow.closePrice v.floor v.cap rate, fun args x s gate => do
    let ⟨r, h⟩ ← body.run (extend (v.read args x) args) x s gate
    return ⟨r, h.closePrice (v.lower args x) (v.bound args x) (le args x)⟩⟩ cost

theorem Code.Ready.bindPrice {v : LocalWord k a} {rate : Form k}
    {le : ∀ xs y, (v.read xs y).val ≤ rate.eval 0 xs} {cost : Nat}
    {body : Body (k+1) a b} {req : Form (k+1)} (h : body.Ready req) :
    (Code.bindPrice v rate le cost body).Ready (req.price (localRates rate)) := by
  unfold Code.bindPrice
  apply charge
  intro xs x s space
  obtain ⟨r, run⟩ := h (extend (v.read xs x) xs) x s
    (Nat.le_trans (req.le_price (localRates_cover (le xs x)) _) space)
  apply Exists.intro; intro gate allow
  dsimp only
  rw [run gate]
  · rfl
  · exact allow

def Potential.Estimate.bindPrice {body : Body (k+1) a b} (x : Estimate body)
    (v : LocalWord k a) (rate : Form k) (le : ∀ xs y, (v.read xs y).val ≤ rate.eval 0 xs)
    (cost : Nat) : Estimate (Code.bindPrice v rate le cost body) :=
  ⟨(Form.const cost).add (x.paid.price (localRates rate)), x.width.price (localRates rate), by
    intro xs y s gate r h
    cases e : gate cost <;>
      simp only [Code.bindPrice, Code.charge, e, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    · contradiction
    cases t : body.run (extend (v.read xs y) xs) y s (fun m => gate (cost+m)) <;> simp only [t] at h
    · contradiction
    cases h
    have cover := localRates_cover (le xs y)
    rw [Form.eval_add, Form.eval_const]
    exact ((x.valid _ _ _ _ _ t).weaken (x.paid.le_price cover 0)
      (x.width.le_price cover 0)).charge cost⟩

def LocalWord.bind (v : LocalWord k a) (mode : Code.ExtentBound) (cost : Nat) (u : Elaborated (k+1) a b) :
    Elaborated k a b :=
  match mode, v.rate with
  | .capacity, _ | _, none => u.bindRange v.read v.cap v.bound cost v.floor v.lower
  | .width, some ⟨rate, le⟩ =>
    u.map (Code.bindPrice v rate le cost u.code) Code.Ready.bindPrice
      (u.estimate.map (·.bindPrice v rate le cost))

end V.Linear
