import V.Linear

namespace V.Linear
open Owned

/-- The public fields of a spare declaration, independent of its proof. -/
structure PublicSpare (k : Nat) where
  prefixTags : List Bool
  path : List Bool
  width : Operand k
  deriving DecidableEq

def SpareProof.publicData {flow : Flow k} (c : SpareProof flow) : PublicSpare k :=
  ⟨c.prefixTags, c.path, c.width⟩

namespace PublicSpare

/-- Compare widths after substitution. As in ordinary spare export, keep
    the first bound if two endpoints are incomparable. -/
def lower (ctx : Context) (bs path : List Bool) (spares : List (PublicSpare k))
    (initial : Endpoint := .lit 0) : Endpoint :=
  spares.foldl (fun n c =>
    let w := (c.width.range ctx).lower
    if c.prefixTags == bs && c.path == path && n.le w then w else n) initial

private theorem lower_le {flow : Flow k} {a out : Port} {x : a.El} {s : Nat}
    {xs : Vector Word k} {r : Receipt x out.El s} (h : flow.Covers xs r)
    {bs : List Bool} {payload : Tags} (ret : tags r.out = payload.prepend bs)
    (spares : List (SpareProof flow)) {ctx : Context} {v : Valuation}
    (valid : Context.Valid ctx v xs) (path : List Bool) {initial : Endpoint}
    (start : initial.eval v ≤ (payload.component path).freeSlots.eval (valuation xs)) :
    (lower ctx bs path (spares.map SpareProof.publicData) initial).eval v ≤
      (payload.component path).freeSlots.eval (valuation xs) := by
  induction spares generalizing initial with
  | nil => exact start
  | cons c cs ih =>
    simp only [lower, List.map_cons, List.foldl_cons]
    apply ih
    split
    · rename_i ok
      simp only [Bool.and_eq_true, beq_iff_eq, SpareProof.publicData] at ok
      obtain ⟨p, e, mem, rel, _⟩ := h
      obtain ⟨t, ht, fit, _⟩ := rel.identity .hole
      rw [ret, ← ok.1.1] at fit
      obtain ⟨u, hu, trueOut⟩ := fit.strip c.prefixTags
      have bound := Endpoint.le_sound (c.valid (p,e) mem u (by simp [ht, hu])) (valuation xs)
      rw [Operand.eval_endpoint, ok.1.2] at bound
      exact Nat.le_trans (c.width.range_valid valid).1
        (Nat.le_trans bound (trueOut.component path).freeSlots)
    · exact start

/-- Only arrays and product projections expose spare slots. A nested
    choice is opaque, so there is no traversal of its alternatives. -/
private def shape (ctx : Context) (bs : List Bool) (spares : List (PublicSpare k)) :
    Port → List Bool → Tags
  | .array, path => .stock (lower ctx bs path spares)
  | .pair a b, path =>
    .pair (shape ctx bs spares a (path ++ [false])) (shape ctx bs spares b (path ++ [true]))
  | _, _ => .hole

private theorem shape_fits {ctx : Context} {v : Valuation} {bs : List Bool}
    {spares : List (PublicSpare k)} (p : Port) (y : p.El) (fields : List Bool)
    (le : ∀ path, (lower ctx bs (fields ++ path) spares).eval v ≤
      ((tags y).component path).freeSlots.eval env) :
    (shape ctx bs spares p fields).Fits v (tags y) ∧
    (shape ctx bs spares p fields).kept (tags y) = 0 := by
  induction p generalizing fields with
  | array =>
    have h := le []
    rw [List.append_nil] at h
    exact ⟨.spare h, rfl⟩
  | pair a b l r =>
    obtain ⟨lf, lk⟩ := l y.1 (fields ++ [false]) (fun path => by
      rw [List.append_assoc]; exact le (false :: path))
    obtain ⟨rf, rk⟩ := r y.2 (fields ++ [true]) (fun path => by
      rw [List.append_assoc]; exact le (true :: path))
    refine ⟨.pair lf rf, ?_⟩
    exact (congrArg (· + _) lk).trans (congrArg (0 + ·) rk)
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

end PublicSpare

open PublicSpare

/-- Each visible case gets an independent path. The incoming observation
    contributes neither retention marks nor spare information. -/
def publicPathsOf (out : Port) (visible : Bool) (spares : List (PublicSpare k)) :
    List (List Bool × Path) :=
  (if visible then exits out else [([], out)]).map fun (bs, p) =>
    (bs, ⟨fun ctx _ => some ((shape ctx bs spares p []).prepend bs), 1⟩)

def publicPaths (out : Port) (visible : Bool) {flow : Flow k} (spares : List (SpareProof flow)) :=
  publicPathsOf out visible (spares.map SpareProof.publicData)

theorem publicPaths_cover {flow : Flow k} {a out : Port} {x : a.El} {s : Nat}
    {xs : Vector Word k} {r : Receipt x out.El s} (visible : Bool)
    (spares : List (SpareProof flow)) (h : flow.Covers xs r) :
    ∃ row ∈ publicPaths out visible spares, row.2.Rel xs (tags x) (tags r.out) ∧
      ∃ payload, tags r.out = Tags.prepend row.1 payload := by
  have covered : ∃ e ∈ (if visible then exits out else [([], out)]),
      ∃ z : e.2.El, tags r.out = (tags z).prepend e.1 := by
    split
    · exact exits_cover out r.out
    · exact ⟨([], out), List.mem_cons_self, r.out, rfl⟩
  obtain ⟨⟨bs,p⟩, mem, y, ret⟩ := covered
  refine ⟨_, List.mem_map.mpr ⟨(bs,p), mem, rfl⟩, ?_, tags y, ret⟩
  intro ctx v valid t _
  obtain ⟨fit, zero⟩ := shape_fits (ctx := ctx) (v := v) (bs := bs)
    (spares := spares.map SpareProof.publicData) (env := valuation xs) p y []
    (fun path => lower_le h ret spares valid path (Nat.zero_le _))
  rw [ret]
  exact ⟨_, rfl, fit.prepend bs, by rw [Tags.kept_prepend, zero]; exact Nat.zero_le _⟩

end V.Linear
