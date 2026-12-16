import V.Diagnostics

namespace V

/-- Collecting diagnostics can never admit a partial table. On success
    each declaration ran once in order against the preceding scope. -/
theorem checkDeclarations.fold {initial final : σ} {decls : List α} {name : α → String}
    {depends : α → List String → Bool} {check : σ → α → Except String σ}
    {onFailure : σ → List String → List String}
    (ok : checkDeclarations initial decls name depends check onFailure = .ok final) :
    decls.foldlM check initial = .ok final := by
  unfold checkDeclarations at ok
  dsimp only at ok
  generalize herrs : (#[] : Array String) = errors at ok
  generalize hbad : ([] : List String) = blocked at ok
  suffices errors = #[] ∧ (blocked = [] → decls.foldlM check initial = .ok final) from
    this.2 hbad.symm
  clear herrs hbad
  induction decls generalizing initial errors blocked with
  | nil =>
    simp only [List.forIn_nil, pure_bind] at ok
    split at ok
    · rename_i empty
      simp_all [Pure.pure, Except.pure]
    · contradiction
  | cons d ds ih =>
    rw [List.forIn_cons] at ok
    simp only at ok
    split at ok
    · rename_i skip
      simp only [pure_bind] at ok
      exact ⟨(ih _ _ ok).1, fun hb => by simp [hb] at skip⟩
    · cases run : check initial d with
      | ok next =>
        simp only [run, pure_bind] at ok
        have step := ih _ _ ok
        exact ⟨step.1, fun hb => by rw [List.foldlM_cons, run]; exact step.2 hb⟩
      | error msg =>
        simp only [run] at ok
        split at ok
        · simp [Array.isEmpty] at ok
          contradiction
        · simp only [pure_bind] at ok
          exact False.elim (Array.push_ne_empty (ih _ _ ok).1)

end V
