import V.Credit

namespace V.Pool
open Owned

/-- The composed gate and the first transfer to reach its maximum.
    Transfer numbers start at one. Zero denotes an empty demand. -/
structure Demand where
  total : Credit := ⟨0, 0⟩
  count : Nat := 0
  limit : Nat := 0
  gate : Nat := 0

namespace Demand

def push (d : Demand) (c : Credit) : Demand :=
  let total := d.total.seq c
  if d.total.need < total.need then
    ⟨total, d.count + 1, d.count + 1, c.need⟩
  else
    ⟨total, d.count + 1, d.limit, d.gate⟩

@[simp] theorem push_total (d : Demand) (c : Credit) :
    (d.push c).total = d.total.seq c := by simp only [push]; split <;> rfl

@[simp] theorem push_count (d : Demand) (c : Credit) :
    (d.push c).count = d.count + 1 := by simp only [push]; split <;> rfl

/-- Histories are newest first. They occur only in proofs, so the checker
    need not retain transfers, previous stores or a deferred trace. -/
def summarize : List Credit → Demand
  | [] => {}
  | c :: xs => (summarize xs).push c

def Replay : List Credit → Nat → Nat → Prop
  | [], initial, final => initial = final
  | c :: xs, initial, final =>
    ∃ before, Replay xs initial before ∧ c.need ≤ before ∧ c.remaining before = final

/-- The reported minimum is necessary and sufficient for the same ordered
    gates. The checker uses the guaranteed refund at each step. -/
theorem replay_iff (xs : List Credit) (initial final : Nat) :
    Replay xs initial final ↔ (summarize xs).total.need ≤ initial ∧
      (summarize xs).total.remaining initial = final := by
  induction xs generalizing final with
  | nil => simp [Replay, summarize, Credit.remaining]
  | cons c xs ih =>
    simp only [Replay, ih, summarize, push_total]
    let a := (summarize xs).total
    constructor
    · rintro ⟨before, ⟨h, rfl⟩, paid, rfl⟩
      have ok := a.request_le.mpr ⟨h, paid⟩
      exact ⟨ok, a.remaining_seq c ok⟩
    · rintro ⟨ok, rfl⟩
      obtain ⟨paid, next⟩ := a.request_le.mp ok
      exact ⟨_, ⟨paid, rfl⟩, next, (a.remaining_seq c ok).symm⟩

/-- At one less than a positive minimum, all earlier gates pass. The
    reported gate is then exactly one credit short, before its own refund. -/
theorem limiting (xs : List Credit) (positive : 0 < (summarize xs).total.need) :
    ∃ later c prior, xs = later ++ c :: prior ∧
      (summarize xs).limit = prior.length + 1 ∧ (summarize xs).gate = c.need ∧
      ∃ free, Replay prior ((summarize xs).total.need - 1) free ∧ free + 1 = c.need := by
  have count (ys : List Credit) : (summarize ys).count = ys.length := by
    induction ys <;> simp_all only [summarize, push_count, List.length_cons, List.length_nil]
  induction xs with
  | nil => exact absurd positive (Nat.not_lt_zero _)
  | cons c xs ih =>
    let a := (summarize xs).total
    simp only [summarize, push_total] at positive ⊢
    by_cases grow : a.need < (a.seq c).need
    · refine ⟨[], c, xs, rfl, ?_, ?_, a.remaining ((a.seq c).need - 1), ?_, ?_⟩
      · unfold a at grow
        simp [push, grow, count]
      · unfold a at grow
        simp [push, grow]
      · exact (replay_iff ..).mpr ⟨Nat.le_sub_one_of_lt grow, rfl⟩
      · simp only [Credit.seq, Credit.request, Credit.remaining] at grow ⊢
        omega
    · have eq : (a.seq c).need = a.need := by
        simp only [Credit.seq, Credit.request] at grow ⊢
        omega
      rw [eq] at positive ⊢
      obtain ⟨later, x, prior, split, index, gate, short⟩ := ih positive
      refine ⟨c :: later, x, prior, by simp [split], ?_, ?_, short⟩
      · unfold a at grow
        simp [push, grow, index]
      · unfold a at grow
        simp [push, grow, gate]

def Funded (d : Demand) (initial final : Nat) : Prop :=
  ∃ xs, summarize xs = d ∧ Replay xs initial final

theorem empty_funded (n : Nat) : Funded {} n n := ⟨[], rfl, rfl⟩

theorem Funded.push {d : Demand} {initial free : Nat} (h : d.Funded initial free)
    (c : Credit) (ok : c.need ≤ free) :
    (d.push c).Funded initial (c.remaining free) := by
  obtain ⟨xs, rfl, hx⟩ := h
  exact ⟨c :: xs, rfl, free, hx, ok, rfl⟩

end Demand

/-- Vary only the opening draw. All later draws and releases stay at their
    original positions. The host column prices the written schedule. -/
structure Funding where
  initial : Nat := 0
  laterDraws : Nat := 0
  releases : Nat := 0
  liquid : Demand := {}
  host : Demand := {}

namespace Funding

/-- An opening draw becomes the liquid input instead of a refund. Keep its
    zero gate in the history so both columns use the same transfer numbers. -/
def push (f : Funding) (c : Credit) (draw release : Nat) : Funding :=
  let host := f.host.push ⟨draw, release⟩
  if f.liquid.count = 0 ∧ c.need = 0 ∧ c.give = draw then
    ⟨draw, 0, release, ({} : Demand).push ⟨0, 0⟩, host⟩
  else
    ⟨f.initial, f.laterDraws + draw, f.releases + release, f.liquid.push c, host⟩

structure Valid (f : Funding) (steps host free : Nat) : Prop where
  start : f.liquid.count = 0 → free = 0
  liquid : f.liquid.Funded f.initial free
  supply : f.host.Funded steps host

theorem valid_empty (steps : Nat) : Valid {} steps steps 0 :=
  ⟨fun _ => rfl, Demand.empty_funded 0, Demand.empty_funded steps⟩

theorem Valid.push {f : Funding} {steps host free : Nat} (h : f.Valid steps host free)
    (c : Credit) (draw release : Nat) (hd : draw ≤ host) (hn : c.need ≤ free) :
    (f.push c draw release).Valid steps (host - draw + release) (c.remaining free) := by
  have supply := h.supply.push ⟨draw, release⟩ hd
  simp only [Funding.push]
  split
  · rename_i first
    rw [Credit.remaining, first.2.1, first.2.2, h.start first.1, Nat.zero_sub, Nat.zero_add]
    exact ⟨by simp, (Demand.empty_funded draw).push ⟨0, 0⟩ (Nat.zero_le _), supply⟩
  · exact ⟨by simp, h.liquid.push c hn, supply⟩

def summary (f : Funding) (work : Nat) : String :=
  let minimum := f.liquid.total.need
  let gate := if minimum == 0 then "" else
    s!" limiting-transfer={f.liquid.limit} gate={f.liquid.gate}"
  let demand := if f.laterDraws == 0 && f.releases == 0 then
    s!"minimum-initial={minimum}"
  else
    s!"minimum-first-draw={minimum} later-draws={f.laterDraws} releases={f.releases} minimum-host={f.host.total.need}"
  s!"pool work<={work} {demand}{gate}"

end Funding
end V.Pool
