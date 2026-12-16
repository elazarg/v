import V.LinearRouting
import V.LinearPair

namespace V.Linear
open Owned

/-- Move the sibling inside each constructor of the selected row. Nested
    choices in a payload stay inside the new pair. -/
def Port.distribute (side sibling : Port) (right : Bool) : Port :=
  match side with
  | .choice name tag payload rest =>
    .choice name tag (if right then .pair sibling payload else .pair payload sibling)
      (rest.distribute sibling right)
  | _ => .void

namespace Code

private def width : Port → Nat
  | .choice _ _ _ rest => width rest + 1
  | _ => 0

private def injection (i : Nat) := List.replicate i true ++ [false]

private def beside (right : Bool) (t sibling : Tags) :=
  if right then Tags.pair sibling t else Tags.pair t sibling

/-- Strip the selected component's constructor and put it around the
    product. Both nested payloads retain all their known tags. -/
def distributePath (right : Bool) (i : Nat) : Path :=
  ⟨fun _ t => do
    let payload ← (t.side right).strip (injection i)
    return (beside right payload (t.side (!right))).prepend (injection i), 1⟩

theorem distribute_rel {xs : Vector Word k} (right : Bool) (i : Nat)
    (payload sibling : Tags) :
    (distributePath right i).Rel xs (beside right (payload.prepend (injection i)) sibling)
      ((beside right payload sibling).prepend (injection i)) := by
  intro _ v _ a h
  have selected : (a.side right).Fits v (payload.prepend (injection i)) := by
    cases right <;> exact h.side _
  have other : (a.side (!right)).Fits v sibling := by cases right <;> exact h.side _
  obtain ⟨b, hb, fit, eq⟩ := selected.strip_kept (injection i)
  refine ⟨(beside right b (a.side (!right))).prepend (injection i), by simp [distributePath, hb],
    Tags.Fits.prepend _ ?_, ?_⟩
  · cases right
    · exact .pair fit other
    · exact .pair other fit
  · rw [Tags.kept_prepend]
    cases right <;> simp [beside] at h ⊢ <;> simp [Tags.kept_pair _ _ _ h, Tags.kept, eq]

private def rowFlow {k : Nat} (count : Nat) (right : Bool) : Flow k :=
  if count > Flow.limit then .one .any
  else ⟨(List.range count).map fun i => (distributePath right i, {})⟩

/-- Validate the row once and follow only the active constructor at run time. -/
private def regroup (side sibling : Port) (right : Bool) :
    Except String ((x : side.El) → (y : sibling.El) →
      {v : (side.distribute sibling right).El //
        cells v = cells x + cells y ∧ held v = held x + held y ∧
        Potential.stock _ v = (Potential.stock side x).add (Potential.stock sibling y) ∧
        ∃ i < width side, ∃ t : Tags, tags x = t.prepend (injection i) ∧
          tags v = (beside right t (tags y)).prepend (injection i)}) :=
  match side with
  | .void => .ok fun x => Empty.elim x
  | .choice name tag payload rest => do
    let tail ← regroup rest sibling right
    return fun x y => match x with
      | .inl a => by
        cases right
        · exact ⟨.inl (a, y), rfl, rfl, rfl, 0, Nat.zero_lt_succ _, tags a, rfl, rfl⟩
        · exact ⟨.inl (y, a), Nat.add_comm _ _, Nat.add_comm _ _,
            Potential.Stock.add_comm _ _, 0, Nat.zero_lt_succ _, tags a, rfl, rfl⟩
      | .inr b => by
        let ⟨v, hc, hh, hs, seen⟩ := tail b y
        refine ⟨.inr v, hc, hh, hs, ?_⟩
        obtain ⟨i, hi, t, hx, hv⟩ := seen
        exact ⟨i+1, Nat.succ_lt_succ hi, t, congrArg (Tags.tag true) hx,
          congrArg (Tags.tag true) hv⟩
  | _ => .error "expected a sum type"

def rearrange {k : Nat} {A B : Type} [Footprint A] [Tagged A] [Footprint B] [Tagged B]
    (count : Nat) (right : Bool)
    (pack : (a : A) → {b : B //
      cells b = cells a ∧ held b = held a ∧
      ∃ i < count, ∀ xs : Vector Word k, (distributePath right i).Rel xs (tags a) (tags b)}) :
    {f : Code k A B // f.Responsive} :=
  ⟨⟨rowFlow count right, fun xs a _ _ =>
    let ⟨b, hc, hh, seen⟩ := pack a
    .ok ⟨⟨b, 0, 0, 0, 0, 0, by simp [hh], by simp [hc], Nat.zero_le _, 0, Nat.zero_le _⟩, by
      obtain ⟨i, hi, rel⟩ := seen
      unfold rowFlow
      split
      · exact ⟨_, _, List.mem_cons_self, Path.any_rel, by simp [Effect.Covers, hc], by simp [Facts.Holds]⟩
      · exact ⟨_, {}, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, rel xs,
          by simp [Effect.Covers, hc], by simp [Facts.Holds]⟩⟩⟩,
    fun _ _ _ => ⟨_, fun _ _ => rfl⟩⟩

private def route {k : Nat} {a b : Port} (count : Nat) (right : Bool)
    (pack : (x : a.El) → {y : b.El //
      cells y = cells x ∧ held y = held x ∧ Potential.stock b y = Potential.stock a x ∧
      ∃ i < count, ∀ xs : Vector Word k, (distributePath right i).Rel xs (tags x) (tags y)}) :
    Routing k a b :=
  ⟨rearrange count right (fun x => ⟨(pack x).val, (pack x).property.1,
    (pack x).property.2.1, (pack x).property.2.2.2⟩), by
      intro xs owner s gate r h
      cases h
      change Potential.Bound _ _ _ (Potential.stock b (pack owner).val) _ (cells (pack owner).val) 0 0 0
      rw [(pack owner).property.2.2.1, (pack owner).property.1]
      simp [Potential.Bound]⟩

def routeFirst {k : Nat} (side sibling : Port) :
    Except String (Routing k (.pair side sibling) (side.distribute sibling false)) := do
  let pack ← regroup side sibling false
  return route (width side) false fun pair => by
    let ⟨v, hc, hh, hs, seen⟩ := pack pair.1 pair.2
    refine ⟨v, hc, hh, hs, ?_⟩
    obtain ⟨i, hi, t, hx, hv⟩ := seen
    refine ⟨i, hi, fun xs => ?_⟩
    change Path.Rel _ xs (.pair (tags pair.1) (tags pair.2)) _
    rw [hx, hv]
    exact distribute_rel false i t (tags pair.2)

def routeSecond {k : Nat} (side sibling : Port) :
    Except String (Routing k (.pair sibling side) (side.distribute sibling true)) := do
  let pack ← regroup side sibling true
  return route (width side) true fun pair => by
    let ⟨v, hc, hh, hs, seen⟩ := pack pair.2 pair.1
    refine ⟨v, hc.trans (Nat.add_comm _ _), hh.trans (Nat.add_comm _ _), hs.trans (Potential.Stock.add_comm _ _), ?_⟩
    obtain ⟨i, hi, t, hx, hv⟩ := seen
    refine ⟨i, hi, fun xs => ?_⟩
    change Path.Rel _ xs (.pair (tags pair.1) (tags pair.2)) _
    rw [hx, hv]
    exact distribute_rel true i t (tags pair.1)

def distributeFirst {k : Nat} (side sibling : Port) :
    Except String (TotalBody k (.pair side sibling) (side.distribute sibling false)) :=
  (routeFirst side sibling).map Subtype.val

def distributeSecond {k : Nat} (side sibling : Port) :
    Except String (TotalBody k (.pair sibling side) (side.distribute sibling true)) :=
  (routeSecond side sibling).map Subtype.val

end Code
end V.Linear
