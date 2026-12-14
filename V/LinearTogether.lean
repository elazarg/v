import V.LinearPair
import V.PairPrice

namespace V.Linear.Code
open Owned

variable {k : Nat} {a b c d : Port}

/-- The second component cannot access the first component's stored
    credit or allocation. It can reuse released cells and refunded work. -/
def combine {x : a.El} {y : b.El} {s : Nat} (u : Receipt x c.El s)
    (v : Receipt y d.El (cells x + s - cells u.out)) :
    Receipt (A := (Port.pair a b).El) (x, y) (Port.pair c d).El s :=
  let credit := u.credit.seq v.credit
  ⟨(u.out, v.out), credit.need, credit.give, u.work + v.work,
    max u.peak (cells u.out + v.peak - cells x), max u.frames v.frames,
    by change held x + held y + _ = held u.out + held v.out + _ + _
       have := u.credit_balance
       have := v.credit_balance
       have := u.credit.seq_balance v.credit
       unfold credit
       omega,
    by change cells u.out + cells v.out ≤ cells x + cells y + _
       have := u.fits; have := v.fits; omega,
    by have := u.fits; have := u.capacity; have := v.capacity; omega,
    u.extra + v.extra, Nat.add_le_add u.bounded v.bounded⟩

/-- Pair prices per compatible combination of exits. Each component has
    its own available room, while the word parameters are shared. -/
private def pairedFlow (f g : Flow k) : Flow k :=
  let edges := f.edges.flatMap fun (p,e) => g.edges.map fun (q,d) =>
    (p.pair q, { e.together d with facts := (wordFacts e.facts).seq (wordFacts d.facts) })
  Flow.compact (Flow.prune ⟨edges⟩)

/-- Analyze independent component work against a single capacity budget.
    The runtime still executes the two gated calls in source order. -/
def paired (f : Body k a c) (g : Body k b d) : Body k (.pair a b) (.pair c d) :=
  ⟨pairedFlow f.flow g.flow, fun xs pair s gate => do
    let ⟨u, left⟩ ← f.run xs pair.1 s gate
    let ⟨v, right⟩ ← g.run xs pair.2 (cells pair.1 + s - cells u.out)
      (fun n => gate (u.credit.request n))
    let r := combine u v
    return ⟨r, by
      obtain ⟨p,e,mp,hp,he,fe⟩ := left
      obtain ⟨q,d,mq,hq,hd,fd⟩ := right
      apply Flow.Covers.compact
      apply Flow.Covers.prune
      refine ⟨p.pair q, { e.together d with facts := (wordFacts e.facts).seq (wordFacts d.facts) },
        List.mem_flatMap.mpr ⟨(p,e), mp, List.mem_map.mpr ⟨(q,d), mq, rfl⟩⟩,
        hp.pair hq, ?_, (wordFacts_hold (n := 0) fe).seq (wordFacts_hold fd)⟩
      exact he.together (r := r) hd
        (by simp only [r, combine, Credit.seq, Credit.request, Receipt.credit]; omega)
        (by simp only [r, combine, Credit.seq, Credit.request, Receipt.credit]; omega)
        (by have := u.fits; simp only [r, combine]; omega)
        rfl (Nat.le_refl _) rfl⟩⟩

private def noLarger (candidate prior : Upper k) : Bool :=
  (prior.head :: prior.tail).any fun f => (candidate.check f).isSome

/-- A collapsed estimate can lose a maximum or a tight refund. Only use
    the split price when its terms are dominated by the sequential price. -/
private def preferPaired (candidate previous : Flow k) : Bool :=
  let old := previous.summary
  let new := candidate.summary
  noLarger new.grant old.grant && noLarger new.peak old.peak &&
      ((Upper.single new.debit).check old.debit).isSome &&
      ((Upper.single (.ofForm new.growth)).check (.ofForm old.growth)).isSome

def together (f : Body k a c) (g : Body k b d) : Body k (.pair a b) (.pair c d) :=
  let previous := (first (c := b) f).seq (second (c := c) g)
  let candidate := paired f g
  if preferPaired candidate.flow previous.flow then candidate
  else previous

/-- Exchange the roles of the two components during elaboration. -/
def swap : Body k (.pair a b) (.pair b a) :=
  ⟨.one ⟨fun _ t => some (.pair (t.side true) (t.side false)), 1⟩ { facts.stable := true }, fun _ pair _ _ =>
    let swapped : (Port.pair b a).El := (pair.2, pair.1)
    have hc : cells swapped = cells pair := Nat.add_comm _ _
    have hh : held swapped = held pair := Nat.add_comm _ _
    .ok ⟨⟨swapped, 0, 0, 0, 0, 0, by simp [hh], by simp [hc], Nat.zero_le _, 0, Nat.zero_le _⟩,
      _, _, List.mem_cons_self, (fun {_ _} _ {t} h => ⟨_, rfl, (h.side true).pair (h.side false), by
        change (t.side true).kept (tags pair.2) + (t.side false).kept (tags pair.1) ≤
          t.kept (.pair (tags pair.1) (tags pair.2))
        exact Nat.le_of_eq ((Nat.add_comm _ _).trans
          (Tags.kept_pair t (tags pair.1) (tags pair.2) h).symm)⟩),
      by simp [Effect.Covers, hc], by simp [Facts.Holds]; rfl⟩⟩

end V.Linear.Code
