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

/-- An implementation may change the representation of the loop state.
    Local agreement at a live visit suffices, even with an early return. -/
theorem simulation (reverse : Bool) {stop : σ → Bool} {halt : τ → Bool}
    {step : σ → Fin n → σ} {visit : τ → Fin n → τ} (rel : σ → τ → Prop)
    (exits : ∀ s t, rel s t → stop s = halt t)
    (advance : ∀ s t, rel s t → stop s = false → ∀ i, rel (step s i) (visit t i))
    {s t} (start : rel s t) (limit : Nat) :
    rel (run reverse stop step s limit) (run reverse halt visit t limit) := by
  suffices ∀ (offset left : Nat) (h : offset + left ≤ n),
      rel (walk reverse stop step s offset left h) (walk reverse halt visit t offset left h)
    from this _ _ _
  intro offset left
  induction left generalizing s t offset with
  | zero => intro; exact start
  | succ left ih =>
    intro h
    rw [walk, walk, ← exits s t start]
    cases hit : stop s
    · exact ih (advance s t start hit _) _ _
    · exact start

end V.Scan
