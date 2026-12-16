import V.LinearInterfaceShape

namespace V.Linear

/- A published measure hides stronger inferred stock at the same position.
   Keep the independent retention marks and the ordinary exit prices.
   Follow tags and fields in order, accumulating the path in reverse. -/
private inductive Position where
  | tag (side : Bool)
  | field (side : Bool)
  deriving DecidableEq

private abbrev Allowance := List Position → Endpoint

private def Endpoint.constantPart : Endpoint → Nat
  | .lit n => n
  | .param _ => 0

private def Tags.expose (allow : Allowance) (path : List Position) : Tags → Tags
  | .hole => .hole
  | .stock n => .stock (n.meet (allow path))
  | .leaf c n => .leaf c (min n (allow path).constantPart)
  | .tag b t => .tag b (t.expose allow (.tag b :: path))
  | .pair l r => .pair (l.expose allow (.field false :: path)) (r.expose allow (.field true :: path))

private theorem Tags.Fits.expose (allow : Allowance) (path : List Position)
    {u v : Tags} (h : u.Fits env v) :
    (u.expose allow path).Fits env v ∧
    (u.expose allow path).kept v = u.kept v := by
  induction h generalizing path with
  | hole => exact ⟨.hole, rfl⟩
  | leaf h => exact ⟨.leaf (Nat.le_trans (Nat.min_le_left ..) h), rfl⟩
  | stock h => exact ⟨.stock (Nat.le_trans (Endpoint.meet_le _ _ env) h), rfl⟩
  | spare h => exact ⟨.spare (Nat.le_trans (Endpoint.meet_le _ _ env) h), rfl⟩
  | @tag _ _ b _ ih =>
    obtain ⟨fit, eq⟩ := ih (.tag b :: path)
    exact ⟨.tag fit, by simp [Tags.expose, Tags.kept, eq]⟩
  | pair _ _ l r =>
    obtain ⟨lf, le⟩ := l (.field false :: path)
    obtain ⟨rf, re⟩ := r (.field true :: path)
    exact ⟨.pair lf rf, by simp [Tags.expose, Tags.kept, le, re]⟩

private def Path.expose (allow : Context → Tags → Allowance) (p : Path) : Path :=
  ⟨fun ctx t => (p.runWith ctx t).map (Tags.expose (allow ctx t) []), p.size + 1⟩

private theorem Path.Rel.expose {p : Path} {xs : Vector Word k}
    (h : p.Rel xs x y) (allow : Context → Tags → Allowance) :
    (p.expose allow).Rel xs x y := by
  intro ctx v hv t fit
  obtain ⟨u, hu, ok, le⟩ := h hv fit
  obtain ⟨weaker, eq⟩ := ok.expose (allow ctx t) []
  exact ⟨_, by simp [Path.expose, hu], weaker, eq ▸ le⟩

private def allowance {flow : Flow k} (certs : List (MeasureProof flow)) :
    Context → Tags → Allowance :=
  let published := certs.map fun c =>
    let fields := c.path.map fun
      | .unwrap => Position.tag false
      | .field b => Position.field b
    ((c.prefixTags.map Position.tag ++ fields).reverse, c.floor)
  fun ctx input path => published.foldl (fun n (atPath, floor) =>
    let w := floor.lower ctx input
    if atPath == path && n.le w then w else n) (.lit 0)

/-- Calls to a function with an explicit spare contract observe at most
    the published widths. Functions without clauses retain inferred flow. -/
def Function.exportBody (f : Function) : Body f.decl.params.length f.input f.output :=
  if f.measures.isEmpty then f.body else
  let allow := allowance f.measures
  ⟨⟨f.body.flow.edges.map fun (p,e) => (p.expose allow, e)⟩, fun xs x s gate => do
    let ⟨r, h⟩ ← f.body.run xs x s gate
    return ⟨r, by
      obtain ⟨p, e, mem, rel, bound, facts⟩ := h
      exact ⟨p.expose allow, e, List.mem_map.mpr ⟨_, mem, rfl⟩, rel.expose allow, bound, facts⟩⟩⟩

/-- Hiding unpromised measure facts changes no gated receipt. -/
theorem Function.run_export (fn : Function) (xs : Vector Word fn.decl.params.length)
    (a : fn.input.El) (s : Nat) (gate : Nat → Except String Unit) :
    (fn.exportBody.run xs a s gate).map Subtype.val =
      (fn.body.run xs a s gate).map Subtype.val := by
  unfold Function.exportBody
  by_cases hm : fn.measures.isEmpty = true
  · rw [ite_eq_left hm]
  rw [ite_eq_right hm]
  simp only
  cases fn.body.run xs a s gate <;> rfl

end V.Linear
