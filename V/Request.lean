import V.Scope

/-!
# Checked request

The named request rejects widths above its ceiling before reserving a
buffer. A success therefore carries the supplied word unchanged. A
refusal, whether from the ceiling or the allocator, retains the owner.
-/
namespace V.Named
open Static Store

def group (k b : Kind) : Code (.pair .word (.pair b k)) (.pair (.pair b .word) k) :=
  .seq .swap (.seq (.first .swap) (.seq .assoc .swap))

private def requestCode (k : Kind) (limit : Nat) :
    Code (.pair .word (.pair .buffer k)) (.sum (.pair .pending k) (.pair .buffer k)) :=
  let check := pureEdit (a := .pair .word (.pair .buffer k))
    (b := .sum (.pair .word (.pair .buffer k)) (.pair .buffer k))
    (fun x => if BitVec.toNat x.1 ≤ limit then .inl x else .inr x.2)
    (by
      intro x
      by_cases h : BitVec.toNat x.1 ≤ limit <;> simp [h, Kind.measure, Account.totals, pair, wordSize, sum] <;> exact ⟨rfl, rfl, rfl, rfl⟩)
  .seq check (.branch (.seq (group k .buffer) (.seq (.first (.prim (.request limit))) .dist)) .inr)

private theorem request_run (k : Kind) (limit : Nat) (x : Word) (b : Buffer) (rest : k.denote)
    (s : Nat) :
    ((requestCode k limit).code.run sem (x,b,rest) s).1 =
      if x.toNat ≤ limit then
        (b.reserve x.toNat s).elim (fun p => .inl (p,rest)) (fun a => .inr (a,rest))
      else .inr (b,rest) := by
  by_cases h : x.toNat ≤ limit <;>
    simp only [requestCode, pureEdit, observedEdit, liftEdit, group, Block.seq, Block.branch, Block.prim,
      Block.first, Block.swap, Block.assoc, Block.dist, Block.inr, Block.leaf,
      Prog.run, Prog.thenRun, sem]
  · erw [ite_eq_left h, ite_eq_left h]
    change (b.reserve (min x.toNat limit) (Demand.zero.remaining (Demand.zero.remaining s))).elim
      (fun p => Sum.inl (p,rest)) (fun a => Sum.inr (a,rest)) = _
    simp [Demand.remaining, Demand.zero, Nat.min_eq_left h]
    rfl
  · erw [ite_eq_right h, ite_eq_right h]
    rfl

open Fact

private def over (limit : Nat) (word : Mark) : Bool :=
  decide (limit < (Transfer.lower word).floor)

private theorem over_sound {root : Tree} {m : Mark} {limit n : Nat}
    (h : Holds root m (.atom n)) (yes : over limit m = true) : limit < n :=
  Nat.lt_of_lt_of_le (of_decide_eq_true yes)
    (Nat.le_trans (Amount.floor_le root _) (Transfer.lower_ok h))

private def certain (limit : Nat) (word spare : Mark) : Bool :=
  (decide (2^32 ≤ limit+1) || Transfer.covered word (.lit limit)) &&
    (Transfer.covered word (Transfer.lower spare) || (Amount.lit limit).le (Transfer.lower spare))

private theorem certain_sound {root : Tree} {m spare : Mark} {x : Word} {limit n : Nat}
    (h : Holds root m (.atom x.toNat)) (hb : Holds root spare (.atom n))
    (yes : certain limit m spare = true) : x.toNat ≤ limit ∧ x.toNat ≤ n := by
  simp only [certain, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at yes
  have le : x.toNat ≤ limit := by
    rcases yes.1 with large | covered
    · have := x.isLt
      omega
    · exact Transfer.covered_ok h covered
  refine ⟨le, Nat.le_trans ?_ (Transfer.lower_ok hb)⟩
  rcases yes.2 with exactWidth | maximum
  · exact Transfer.covered_ok h exactWidth
  · exact Nat.le_trans le (Amount.le_sound maximum root)

def requestFlow (limit : Nat) : Flow := fun m =>
  let success := Mark.inl (.pair (Transfer.pending m.snd.fst (Transfer.atMost m.fst limit)) m.snd.snd)
  let refusal := Mark.inr m.snd
  if over limit m.fst then [refusal]
  else if certain limit m.fst m.snd.fst.fst then [success]
  else [success,refusal]

private theorem request_sound (k : Kind) (limit : Nat)
    (a : Word × Buffer × k.denote) (s : Nat) :
    Describes (requestFlow limit) ((Kind.pair .word (.pair .buffer k)).measure.view a)
      ((Kind.sum (.pair .pending k) (.pair .buffer k)).measure.view
        ((requestCode k limit).code.run sem a s).1) := by
  obtain ⟨x,b,rest⟩ := a
  erw [request_run k limit x b rest s]
  intro root m h
  change Holds root m (.pair (.atom x.toNat) (.pair (.pair (.atom b.spare) (.atom b.data.length)) (k.measure.view rest))) at h
  have refuse (no : certain limit m.fst m.snd.fst.fst = false) :
      .inr m.snd ∈ requestFlow limit m := by
    unfold requestFlow
    split <;> simp [no]
  have fits := certain_sound (x := x) (limit := limit) h.fst h.snd.fst.fst
  by_cases le : x.toNat ≤ limit
  · erw [ite_eq_left le]
    cases e : b.reserve x.toNat s with
    | inl p =>
      have valid : over limit m.fst = false :=
        Bool.eq_false_iff.mpr fun bad => Nat.not_lt_of_ge le (over_sound h.fst bad)
      refine ⟨.inl (.pair (Transfer.pending m.snd.fst (Transfer.atMost m.fst limit)) m.snd.snd), ?_, ?_⟩
      · simp only [requestFlow,valid,Bool.false_eq_true,ite_false]
        split <;> simp
      · exact ⟨Transfer.pending_ok h.snd.fst (Transfer.atMost_ok h.fst le) e, h.snd.snd⟩
    | inr old =>
      obtain ⟨eq,lt⟩ := (Buffer.refused_iff ..).mp e
      subst old
      have no : certain limit m.fst m.snd.fst.fst = false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        have spare := (fits yes).2
        have := b.fits
        unfold Buffer.spare at spare
        unfold Buffer.required at lt
        split at lt <;> omega
      exact ⟨.inr m.snd, refuse no, h.snd⟩
  · erw [ite_eq_right le]
    exact ⟨.inr m.snd, refuse (Bool.eq_false_iff.mpr (fun yes => le (fits yes).1)), h.snd⟩

def request (k : Kind) (limit : Nat) :
    Code (.pair .word (.pair .buffer k)) (.sum (.pair .pending k) (.pair .buffer k)) :=
  (requestCode k limit).withFlow (requestFlow limit) (request_sound k limit)

end V.Named
