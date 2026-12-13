import V.LinearPair

namespace V.Linear.Code
open Owned

variable {k : Nat} {a b : Port}

/-- The header shifts the body's capacity baseline and raises its peak.
    It does not add to growth, since *any* returned array frees at least
    one cell. Array room tests belong to the inner context only. -/
private def scratchEffect (e : Effect k) : Effect k where
  grant := e.grant.follow (.const 0) (.const 1)
  debit := e.debit.after (.const 1)
  peak := e.peak.follow (.const 1) (.const 1)
  growth := e.growth.after (.const 1)
  depth := e.depth
  facts := wordFacts e.facts

private def scratchFlow (body refused : Flow k) : Flow k :=
  let edges := body.edges.filterMap fun (p,e) => do
    let q ← prependUnmarked.seq p
    let r ← q.seq keepSecond
    return (r, scratchEffect e)
  Flow.compact ⟨edges ++ refused.edges⟩

private def release {x : a.El} {s : Nat} {xs : Vector Word k} {f : Flow k}
    (r : Receipt (A := (Port.pair .array a).El) (Buffer.empty, x)
      (Port.pair .array b).El s) (h : f.Covers xs r) (g : Flow k) :
    {v : Receipt x b.El (s + 1) // (scratchFlow f g).Covers xs v} := by
  refine ⟨⟨r.out.2, r.need, r.give, r.work, 1 + r.peak, r.frames, ?_, ?_, ?_,
    r.extra, r.bounded⟩, ?_⟩
  · have bal : 0 + held x + r.need = 0 + held r.out.2 + r.work + r.give := r.balance
    omega
  · have fits : 1 + r.out.1.capacity + cells r.out.2 ≤ 1 + cells x + r.peak := r.fits
    omega
  · have := r.capacity; omega
  · obtain ⟨p, e, mem, rel, bound, facts⟩ := h
    have pre : prependUnmarked.Rel (tags x) (.pair (tags Buffer.empty) (tags x)) :=
      fun h => ⟨_, rfl, .pair .hole h, by simp [Tags.kept]⟩
    have post : keepSecond.Rel (tags r.out) (tags r.out.2) :=
      fun h => ⟨_, rfl, h.side true, Tags.kept_side_le _ _ true h⟩
    obtain ⟨q, hq, rq⟩ := pre.seq rel
    obtain ⟨u, hu, ru⟩ := rq.seq post
    apply Flow.Covers.compact
    refine ⟨u, scratchEffect e, List.mem_append_left _ (List.mem_filterMap.mpr
      ⟨(p,e), mem, by simp [hq, hu]⟩), ru, ?_, wordFacts_hold facts⟩
    have cap : 1 + cells x - 1 ≤ cells x - 1 + 1 := by omega
    have := e.grant.mono xs cap
    have := e.debit.mono xs cap
    have := e.peak.mono xs cap
    have := e.growth.mono xs cap
    have ci : cells (α := (Port.pair .array a).El) (Buffer.empty, x) = 1 + cells x := rfl
    have co : cells r.out = 1 + r.out.1.capacity + cells r.out.2 := rfl
    simp only [Effect.Covers, scratchEffect, Upper.eval_follow, Time.eval_after,
      Time.eval_const, Form.eval_after, Form.eval_const, ci, co] at bound ⊢
    omega

/-- Try to allocate a one-cell array header. Only lack of space selects
    the refusal arm. On success the body must return a leading array for
    cleanup. Sequencing the cleanup step uses the body's liquid refund. -/
def scratch (body : Body k (.pair .array a) (.pair .array b)) (refused : Body k a b) :
    Body k a b :=
  let ready := body.seq (charge 0 skip)
  charge 0 ⟨scratchFlow ready.flow refused.flow, fun xs x space gate =>
    match space with
    | 0 => do
      let ⟨v, h⟩ ← refused.run xs x 0 gate
      return ⟨v, by
        obtain ⟨p, e, mem, rest⟩ := h
        apply Flow.Covers.compact
        exact ⟨p, e, List.mem_append_right _ mem, rest⟩⟩
    | s + 1 => do
      let ⟨r, h⟩ ← ready.run xs (Buffer.empty, x) s gate
      return release (a := a) (b := b) r h refused.flow⟩

variable {xs : Vector Word k} {x : a.El} {s : Nat} {gate : Nat → Except String Unit}
  (body : Body k (.pair .array a) (.pair .array b)) (refused : Body k a b)

/-- The cleanup gate sees the guaranteed return, never private savings.
    Releasing the array leaves all credits held by the surviving output. -/
theorem scratch_ready (entry : gate 1 = .ok ()) {r}
    (run : body.run xs (Buffer.empty, x) s (fun n => gate (1 + n)) = .ok r)
    (cleanup : gate (1 + r.val.credit.request 1) = .ok ()) :
    ∃ v, (scratch body refused).run xs x (s + 1) gate = .ok v ∧
      v.val.out = r.val.out.2 ∧ v.val.need = 1 + r.val.credit.request 1 ∧
      v.val.give = r.val.give - 1 ∧ v.val.work = 1 + (r.val.work + 1) ∧
      v.val.extra = r.val.extra ∧ v.val.peak = 1 + r.val.peak ∧
      v.val.frames = r.val.frames := by
  obtain ⟨r, h⟩ := r
  simp only [scratch, charge, seq, runNext, entry, run, bind, Except.bind, cleanup]
  refine ⟨_, rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_⟩
  · exact Nat.zero_add _
  · have := r.fits
    simp only [Receipt.charge, release, Receipt.seq, skip, Action.skip]
    omega
  · simp only [Receipt.charge, release, Receipt.seq, skip, Action.skip]
    omega

/-- No space for a header leaves the original input and the whole
    remaining grant available to the refusal arm. -/
theorem scratch_refused (entry : gate 1 = .ok ()) {r}
    (run : refused.run xs x 0 (fun n => gate (1 + n)) = .ok r) :
    ∃ v, (scratch body refused).run xs x 0 gate = .ok v ∧ v.val = r.val.charge 0 := by
  simp only [scratch, charge, entry, run]
  exact ⟨_, rfl, rfl⟩

/-- Fuel failures propagate even when the refusal arm could succeed. -/
theorem scratch_entry_error {msg : String} (entry : gate 1 = .error msg) :
    (scratch body refused).run xs x s gate = .error msg := by
  simp only [scratch, charge, entry]
  rfl

theorem scratch_cleanup_error (entry : gate 1 = .ok ()) {r}
    (run : body.run xs (Buffer.empty, x) s (fun n => gate (1 + n)) = .ok r)
    {msg : String} (cleanup : gate (1 + r.val.credit.request 1) = .error msg) :
    (scratch body refused).run xs x (s + 1) gate = .error msg := by
  obtain ⟨r, h⟩ := r
  simp only [scratch, charge, seq, runNext, entry, run, bind, Except.bind, cleanup]

end V.Linear.Code
