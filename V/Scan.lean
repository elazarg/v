namespace V.Scan

/-- Offsets count visits from zero. Reverse uses the full region length,
    including when the caller requested a shorter scan. -/
def cursor (reverse : Bool) (n offset : Nat) (h : offset < n) : Fin n :=
  if reverse then ⟨n - (offset + 1), by omega⟩ else ⟨offset, h⟩

/-- A bounded scan gives each visit a live index. Unlike a traversal with
    arbitrary successors, the next address is independent of the payload. -/
def walk (reverse : Bool) (stop : σ → Bool) (step : σ → Fin n → σ)
    (s : σ) (offset : Nat) : (left : Nat) → offset + left ≤ n → σ
  | 0, _ => s
  | left + 1, h =>
    if stop s then s
    else walk reverse stop step (step s (cursor reverse n offset (by omega)))
      (offset + 1) left (by omega)

def run (reverse : Bool) (stop : σ → Bool) (step : σ → Fin n → σ)
    (s : σ) (limit : Nat) :=
  walk reverse stop step s 0 (min n limit) (by omega)

/-- Track any assertion indexed by the number of positions consumed.
    Stopping skips the unvisited suffix, including its charges. -/
theorem walk_invariant {n : Nat} (reverse : Bool) (stop : σ → Bool) (step : σ → Fin n → σ)
    (P : Nat → σ → Prop)
    (advance : ∀ i (hi : i < n) s, P i s → stop s = false →
      P (i+1) (step s (cursor reverse n i hi)))
    (s : σ) (offset left : Nat) (h : offset + left ≤ n) (start : P offset s) :
    let out := walk reverse stop step s offset left h
    ∃ i, i ≤ offset + left ∧ P i out ∧ (i = offset + left ∨ stop out = true) := by
  induction left generalizing s offset with
  | zero => exact ⟨offset, Nat.le_refl _, start, .inl rfl⟩
  | succ left ih =>
    rw [walk]
    split
    · exact ⟨offset, Nat.le_add_right .., start, .inr ‹_›⟩
    · have next := advance offset (by omega) s start (by simp_all)
      simpa only [Nat.add_right_comm offset 1, Nat.add_assoc] using ih _ _ (by omega) next

theorem work_le (reverse : Bool) (stop : σ → Bool) (step : σ → Fin n → σ)
    (work : σ → Nat) (price : Nat) (paid : ∀ s, stop s = false → ∀ i, work (step s i) ≤ work s + price)
    (s : σ) (limit : Nat) :
    work (run reverse stop step s limit) ≤ work s + min n limit * price := by
  let P := fun i t => work t ≤ work s + i * price
  have next : ∀ i (hi : i < n) t, P i t → stop t = false →
      P (i+1) (step t (cursor reverse n i hi)) := by
    intro i hi t ht live
    simpa [P, Nat.succ_mul, Nat.add_assoc] using
      Nat.le_trans (paid t live (cursor reverse n i hi)) (Nat.add_le_add_right ht price)
  obtain ⟨i, le, bound, _⟩ := walk_invariant reverse stop step P next s 0 (min n limit)
    (by omega) (by simp [P])
  exact Nat.le_trans bound (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)

/-- Stop after the first visit, retaining that visit's effects. -/
theorem first {stop : σ → Bool} {step : σ → Fin n → σ} {s : σ}
    (reverse : Bool) (pos : 0 < n) (live : stop s = false)
    (done : stop (step s (cursor reverse n 0 pos)) = true) :
    run reverse stop step s n = step s (cursor reverse n 0 pos) := by
  cases n with
  | zero => contradiction
  | succ m =>
    simp only [run, Nat.min_self, walk, live, Bool.false_eq_true, ↓reduceIte]
    cases m <;> simp [walk, done]

/-- An unbroken forward scan visits every position. -/
theorem invariant (step : σ → Fin n → σ) (P : Nat → σ → Prop)
    (advance : ∀ i s, P i.val s → P (i.val + 1) (step s i))
    (s : σ) (start : P 0 s) :
    P n (run false (fun _ => false) step s n) := by
  unfold run
  simp only [Nat.min_self]
  obtain ⟨i, _, keep, done⟩ := walk_invariant false (fun _ => false) step P
    (fun i hi t h _ => advance ⟨i, hi⟩ t h) s 0 n (by omega) start
  simp at done
  exact done ▸ keep

/-- The reference schedule reverses the entire region before taking a
    prefix. This matters for short reverse scans. -/
def schedule (reverse : Bool) (n limit : Nat) : List (Fin n) :=
  let all := List.finRange n
  (if reverse then all.reverse else all).take limit

@[simp] theorem length_schedule (reverse : Bool) (n limit : Nat) :
    (schedule reverse n limit).length = min n limit := by
  cases reverse <;> simp [schedule, Nat.min_comm]

private theorem get_schedule {i : Nat} (reverse : Bool) (n limit : Nat)
    (h : i < (schedule reverse n limit).length) (live : i < n) :
    (schedule reverse n limit)[i] = cursor reverse n i live := by
  cases reverse <;> simp [schedule, List.getElem_reverse, cursor, Nat.sub_add_eq] <;> omega

theorem frozen {stop : σ → Bool} {s : σ} (done : stop s = true) (step : σ → α → σ)
    (xs : List α) : xs.foldl (fun t i => if stop t then t else step t i) s = s := by
  induction xs <;> simp_all

/-- Compare the executable cursor loop with a list interpreter. Once a
    visit exits, the remaining positions have no effects or charges. -/
theorem run_fold (reverse : Bool) (stop : σ → Bool) (step : σ → Fin n → σ)
    (s : σ) (limit : Nat) :
    run reverse stop step s limit = (schedule reverse n limit).foldl
      (fun t i => if stop t then t else step t i) s := by
  let xs := schedule reverse n limit
  let update := fun t i => if stop t then t else step t i
  let P := fun i t => i ≤ xs.length → (xs.drop i).foldl update t = xs.foldl update s
  have next : ∀ i (hi : i < n) t, P i t → stop t = false →
      P (i+1) (step t (cursor reverse n i hi)) := by
    intro i hi t ih live le
    have h := ih (by omega)
    rw [List.drop_eq_getElem_cons (show i < xs.length from le), List.foldl_cons,
      get_schedule reverse n limit le hi] at h
    simpa only [update, live, Bool.false_eq_true, ↓reduceIte] using h
  obtain ⟨i, le, keep, done⟩ := walk_invariant reverse stop step P next s 0 (min n limit)
    (by omega) (by simp [P])
  have len : xs.length = 0 + min n limit := by simp [xs, length_schedule]
  have eq := keep (by omega)
  rcases done with last | exit
  · rwa [List.drop_of_length_le (show xs.length ≤ i by omega), List.foldl_nil] at eq
  · rwa [frozen exit step] at eq

theorem foldl (step : σ → Fin n → σ) (s : σ) :
    run false (fun _ => false) step s n = (List.finRange n).foldl step s := by
  simp [run_fold, schedule, List.take_of_length_le (show (List.finRange n).length ≤ n by simp)]

/-- An implementation may change the representation of the loop state.
    Local agreement at a live visit suffices, even with an early return. -/
theorem simulation {σ : Type u} {τ : Type v} (reverse : Bool) {stop : σ → Bool} {halt : τ → Bool}
    {step : σ → Fin n → σ} {visit : τ → Fin n → τ} (rel : σ → τ → Prop)
    (exits : ∀ s t, rel s t → stop s = halt t)
    (advance : ∀ s t, rel s t → stop s = false → ∀ i, rel (step s i) (visit t i))
    {s t} (start : rel s t) (limit : Nat) :
    rel (run reverse stop step s limit) (run reverse halt visit t limit) := by
  rw [run_fold, run_fold]
  induction schedule reverse n limit generalizing s t with
  | nil => exact start
  | cons i _ ih =>
    simp only [List.foldl_cons, ← exits s t start]
    apply ih
    cases live : stop s
    · exact advance s t start live i
    · exact start

end V.Scan
