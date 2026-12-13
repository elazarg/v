import V.Hoare

namespace V

/-- A choice of implementations for the primitive instructions and call policy.
    Each replacement must preserve the register effect for every n and input.
    Costs belong to the chosen implementation. -/
structure Backend where
  inc : Summary
  dec : Summary
  inc_ok : ∀ n, inc.code.effect n = Nat.succ
  dec_ok : ∀ n, dec.code.effect n = Nat.pred
  inlineCalls : Bool

namespace Backend

def direct : Backend where
  inc := .inc
  dec := .dec
  inc_ok _ := rfl
  dec_ok _ := rfl
  inlineCalls := false

/-- Prototype whole-program pass on resolved code. Bottom-up synthesis uses the
    selected implementation's interface, independently of source annotations. -/
def lower (b : Backend) (src : Code) :
    {s : Summary // ∀ n, s.code.effect n = src.effect n} :=
  match src with
  | .skip => ⟨.skip, fun _ => rfl⟩
  | .inc => ⟨b.inc, b.inc_ok⟩
  | .dec => ⟨b.dec, b.dec_ok⟩
  | .seq a c =>
    let x := b.lower a
    let y := b.lower c
    ⟨x.val.seq y.val, fun n => by
      change y.val.code.effect n ∘ x.val.code.effect n = c.effect n ∘ a.effect n
      rw [x.property, y.property]⟩
  | .repeatN a =>
    let x := b.lower a
    ⟨x.val.repeatN, fun n => congrArg (fun f => Action.iter f n) (x.property n)⟩
  | .ifZero a c =>
    let x := b.lower a
    let y := b.lower c
    ⟨x.val.ifZero y.val, fun n => by
      simp only [Summary.ifZero, Code.effect]
      rw [x.property n, y.property n]⟩
  | .call a =>
    let x := b.lower a
    if b.inlineCalls then ⟨x.val, x.property⟩ else ⟨x.val.call, x.property⟩

/-- A separate target budget. Passing source checks never silently changes it. -/
def compile (b : Backend) (src : Code) (target : Contract) :
    Except String {s : Summary // (∀ n, s.code.effect n = src.effect n) ∧
      target.matchesSummary s} := do
  let x := b.lower src
  let y ← certify x.val target
  return ⟨y.val, fun n => by rw [y.property.1, x.property n], y.property.2⟩

theorem compile_sound {b : Backend} {src : Code} {target : Contract} {out}
    (_h : b.compile src target = .ok out) (n x reserve : Nat) :
    ∃ slack, out.val.code.run n x (out.val.bound.eval n x + reserve) =
      some (src.effect n x, slack + reserve) ∧
      slack + out.val.code.work n x = out.val.bound.eval n x ∧
      (out.val.precise = true → slack = 0) := by
  rw [← out.property.1 n]
  exact out.val.guarantee n x reserve

end Backend
end V
