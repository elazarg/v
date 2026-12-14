import V.Linear

namespace V.Linear
open Owned

namespace PublicMeasure

/-- Compare after word substitution and input projection. Keep the
    earlier certified bound when endpoints are incomparable. -/
def lower (ctx : Context) (input : Tags) (bs : List Bool) (path : MeasurePath)
    (claims : List (PublicMeasure k)) (initial : Endpoint := .lit 0) : Endpoint :=
  claims.foldl (fun n c =>
    let w := c.floor.lower ctx input
    if c.prefixTags == bs && c.path == path && n.le w then w else n) initial

private theorem concrete (p : Port) (y : p.El) (path : MeasurePath) (u v : Valuation) :
    (path.read (tags y)).eval u = (path.read (tags y)).eval v := by
  induction p generalizing path with
  | pair a b l r =>
    cases path with
    | nil => rfl
    | cons step tail =>
      cases step with
      | field side => cases side; exact l y.1 tail; exact r y.2 tail
      | unwrap => rfl
  | choice name tag a b l r =>
    cases y with
    | inl x =>
      cases path with
      | nil => rfl
      | cons step tail =>
        cases step with
        | field side => cases side <;> rfl
        | unwrap => exact l x tail
    | inr x =>
      cases path with
      | nil => rfl
      | cons step tail => cases step with
        | field side => cases side <;> rfl
        | unwrap => rfl
  | void => exact Empty.elim y
  | _ =>
    cases path with
    | nil => rfl
    | cons step tail => cases step with
      | field side => cases side <;> rfl
      | unwrap => rfl

private theorem lower_le {flow : Flow k} {a out : Port} {x : a.El} {s : Nat}
    {xs : Vector Word k} {r : Receipt x out.El s} (h : flow.Covers xs r)
    {bs : List Bool} (p : Port) (y : p.El) (ret : tags r.out = (tags y).prepend bs)
    (claims : List (MeasureProof flow)) {ctx : Context} {v : Valuation}
    (valid : Context.Valid ctx v xs) {input : Tags} (fit : input.Fits v (tags x))
    (path : MeasurePath) {initial : Endpoint}
    (start : initial.eval v ≤ (path.read (tags y)).eval v) :
    (lower ctx input bs path (claims.map MeasureProof.toPublicMeasure) initial).eval v ≤
      (path.read (tags y)).eval v := by
  induction claims generalizing initial with
  | nil => exact start
  | cons c cs ih =>
    simp only [lower, List.map_cons, List.foldl_cons]
    apply ih
    split
    · rename_i ok
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      rw [← ok.1.1] at ret
      rw [← ok.1.2]
      exact c.sound h ret valid fit (fun w => concrete p y _ w v)
    · exact start

/-- Only a declared projection opens a private singleton. Sums with
    several constructors never reveal a private branch. -/
private def shape (ctx : Context) (input : Tags) (bs : List Bool)
    (claims : List (PublicMeasure k)) : Port → MeasurePath → Tags
  | .array, path | .pending, path => .stock (lower ctx input bs path claims)
  | .pair a b, path =>
    .pair (shape ctx input bs claims a (path ++ [.field false]))
      (shape ctx input bs claims b (path ++ [.field true]))
  | .choice _ _ a .void, path =>
    if claims.any (fun c => c.prefixTags == bs && (path ++ [MeasureStep.unwrap]).isPrefixOf c.path) then
      .tag false (shape ctx input bs claims a (path ++ [MeasureStep.unwrap]))
    else .hole
  | _, _ => .hole

private theorem shape_fits {ctx : Context} {v : Valuation} {bs : List Bool} {input : Tags}
    {claims : List (PublicMeasure k)} (p : Port) (y : p.El) (fields : MeasurePath)
    (le : ∀ path, (lower ctx input bs (fields ++ path) claims).eval v ≤
      (path.read (tags y)).eval v) :
    (shape ctx input bs claims p fields).Fits v (tags y) ∧
    (shape ctx input bs claims p fields).kept (tags y) = 0 := by
  induction p generalizing fields with
  | array =>
    have h := le []
    rw [List.append_nil] at h
    exact ⟨.spare h, rfl⟩
  | pending =>
    have h := le []
    rw [List.append_nil] at h
    exact ⟨.stock h, rfl⟩
  | pair a b l r =>
    obtain ⟨lf, lk⟩ := l y.1 (fields ++ [.field false]) (fun path => by
      rw [List.append_assoc]; exact le (.field false :: path))
    obtain ⟨rf, rk⟩ := r y.2 (fields ++ [.field true]) (fun path => by
      rw [List.append_assoc]; exact le (.field true :: path))
    refine ⟨.pair lf rf, ?_⟩
    exact (congrArg (· + _) lk).trans (congrArg (0 + ·) rk)
  | choice name label a b l r =>
    cases b <;> try exact ⟨.hole, rfl⟩
    cases y with
    | inr x => exact Empty.elim x
    | inl x =>
      simp only [shape]
      split
      · obtain ⟨fit, kept⟩ := l x (fields ++ [MeasureStep.unwrap]) (fun path => by
          rw [List.append_assoc]; exact le (.unwrap :: path))
        exact ⟨.tag fit, kept⟩
      · exact ⟨.hole, rfl⟩
  | _ => exact ⟨.hole, rfl⟩

/-- The same unary exit codes as Port.alternatives, retaining the payload
    types. Include any inhabited tail even for a non-terminated sum. -/
private def exits : Port → List (List Bool × Port)
  | .choice _ _ a b => ([false], a) :: (exits b).map fun (bs, p) => (true :: bs, p)
  | .void => []
  | p => [([], p)]

private theorem exits_cover (out : Port) (y : out.El) :
    ∃ e ∈ exits out, ∃ z : e.2.El, tags y = (tags z).prepend e.1 := by
  induction out with
  | void => exact Empty.elim y
  | choice name tag a b _ ih =>
    cases y with
    | inl x => exact ⟨([false], a), List.mem_cons_self, x, rfl⟩
    | inr x =>
      obtain ⟨⟨bs,p⟩, mem, z, eq⟩ := ih x
      exact ⟨(true :: bs, p), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, mem, rfl⟩),
        z, congrArg (Tags.tag true) eq⟩
  | _ => exact ⟨_, List.mem_cons_self, y, rfl⟩

end PublicMeasure

open PublicMeasure

/-- Each visible case gets an independent path. Only declared measures
    can convey an incoming amount. No retention marks are exported. -/
def publicPathsOf (out : Port) (visible : Bool) (claims : List (PublicMeasure k)) :
    List (List Bool × Path) :=
  (if visible then exits out else [([], out)]).map fun (bs, p) =>
    (bs, ⟨fun ctx input => some ((shape ctx input bs claims p []).prepend bs), 1⟩)

def publicPaths (out : Port) (visible : Bool) {flow : Flow k} (claims : List (MeasureProof flow)) :=
  publicPathsOf out visible (claims.map MeasureProof.toPublicMeasure)

theorem publicPaths_cover {flow : Flow k} {a out : Port} {x : a.El} {s : Nat}
    {xs : Vector Word k} {r : Receipt x out.El s} (visible : Bool)
    (claims : List (MeasureProof flow)) (h : flow.Covers xs r) :
    ∃ row ∈ publicPaths out visible claims, row.2.Rel xs (tags x) (tags r.out) ∧
      ∃ payload, tags r.out = Tags.prepend row.1 payload := by
  have covered : ∃ e ∈ (if visible then exits out else [([], out)]),
      ∃ z : e.2.El, tags r.out = (tags z).prepend e.1 := by
    split
    · exact exits_cover out r.out
    · exact ⟨([], out), List.mem_cons_self, r.out, rfl⟩
  obtain ⟨⟨bs,p⟩, mem, y, ret⟩ := covered
  refine ⟨_, List.mem_map.mpr ⟨(bs,p), mem, rfl⟩, ?_, tags y, ret⟩
  intro ctx v valid t incoming
  obtain ⟨fit, zero⟩ := shape_fits (ctx := ctx) (v := v) (bs := bs)
    (claims := claims.map MeasureProof.toPublicMeasure) (input := t) p y []
    (fun path => lower_le h p y ret claims valid incoming path (Nat.zero_le _))
  rw [ret]
  exact ⟨_, rfl, fit.prepend bs, by rw [Tags.kept_prepend, zero]; exact Nat.zero_le _⟩

end V.Linear
