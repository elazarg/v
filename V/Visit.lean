import V.Scope

/-! A counted read-only loan across owning calls. A hidden buffer and counter
remain live throughout the loop. Each selected visit passes a copied word to
the body. All visits return every owner, including the siblings. -/
namespace V.Named
open Static Store

abbrev Walk (k : Kind) := Kind.pair .word (.pair .buffer k)

-- The hidden counter and copied words are unconstrained. The buffer
-- and its siblings keep their entry observations across every read.
private def start (k : Kind) : Code (.pair .buffer k) (Walk k) :=
  observedEdit (a := .pair .buffer k) (b := Walk k)
    (fun v => ((0 : Word),v)) (by intro v; simp [Walk, Kind.measure, Account.totals, pair, wordSize])
    (fun m => [.pair .unknown m])
    (fun _ _ _ h => ⟨_, List.mem_singleton_self _, trivial, h⟩)

private def probe (k : Kind) : Code (Walk k) (.sum (.pair .word (Walk k)) (Walk k)) :=
  observedEdit (a := Walk k) (b := .sum (.pair .word (Walk k)) (Walk k))
    (fun v =>
      match (v.2.1 : Buffer).data[BitVec.toNat v.1]? with
      | some w => .inl (w, BitVec.add v.1 (1 : Word),v.2)
      | none => .inr v)
    (by
      intro v
      cases (v.2.1 : Buffer).data[BitVec.toNat v.1]? <;>
        simp [Walk, Kind.measure, Account.totals, pair, wordSize, sum] <;>
        exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun m => [.inl (.pair .unknown (.pair .unknown m.snd)), .inr m])
    (by
      intro v root m h
      change Fact.Holds root m (.pair _ _) at h
      cases (v.2.1 : Buffer).data[BitVec.toNat v.1]? with
      | none => exact ⟨.inr m, by simp, h⟩
      | some => exact ⟨_, List.mem_cons_self, trivial, trivial, h.snd⟩)

private def focus (k : Kind) (body : Code (.pair .word k) (.pair .word k)) :
    Code (.pair .word (Walk k)) (.pair .word (Walk k)) :=
  let enter : Code (Walk k) (.pair k (.pair .word .buffer)) :=
    .seq (.second .swap) (rotate .word k .buffer)
  let leave : Code (.pair k (.pair .word .buffer)) (Walk k) :=
    .seq (rotate k .word .buffer) (.second .swap)
  .seq (.second enter) (.seq (unassoc .word k (.pair .word .buffer))
    (.seq (.first body) (.seq .assoc (.second leave))))

def visit (k : Kind) (n : Nat)
    (body : Code (.pair .word k) (.pair .word k)) :
    Code (.pair .buffer k) (.pair .buffer k) :=
  .seq (start k) (.seq (.loop n (.seq (.tick 1) (.seq (probe k)
    (.branch (.seq (focus k body) (eraseWord (Walk k))) .skip)))) (eraseWord (.pair .buffer k)))

def fetch (xs : Fields) (r : Reader xs) :
    Code (.pair .word (layout xs)) (.sum (.pair .word (layout xs)) (layout xs)) :=
  .seq (.tick 1) (observedEdit (a := .pair .word (layout xs))
    (b := .sum (.pair .word (layout xs)) (layout xs))
    (fun v =>
      match (r.read v.2)[BitVec.toNat v.1]? with
      | some w => .inl (w, v.2)
      | none => .inr v.2)
    (by
      intro v
      cases (r.read v.2)[BitVec.toNat v.1]? <;>
        simp [Kind.measure, Account.totals, pair, wordSize, sum] <;>
        exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun m => [.inl (.pair .unknown m.snd), .inr m.snd])
    (by
      intro v root m h
      change Fact.Holds root m (.pair _ _) at h
      cases (r.read v.2)[BitVec.toNat v.1]? with
      | none => exact ⟨.inr m.snd, by simp, h.snd⟩
      | some => exact ⟨_, List.mem_cons_self, trivial, h.snd⟩))

end V.Named
