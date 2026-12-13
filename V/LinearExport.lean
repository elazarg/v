import V.Linear

namespace V.Linear

/- A published spare contract hides any stronger inferred spare facts.
   Keep the independent retention marks and the ordinary exit prices.
   The two paths are stored in reverse to avoid repeated appends. -/
private abbrev Allowance := List Bool → List Bool → Endpoint

private def Endpoint.constantPart : Endpoint → Nat
  | .lit n => n
  | .param _ => 0

private def Tags.expose (allow : Allowance) (exits fields : List Bool) : Tags → Tags
  | .hole => .hole
  | .stock n => .stock (n.meet (allow exits fields))
  | .leaf c n => .leaf c (min n (allow exits fields).constantPart)
  | .tag b t => .tag b (t.expose allow (b :: exits) fields)
  | .pair l r => .pair (l.expose allow exits (false :: fields)) (r.expose allow exits (true :: fields))

private theorem Tags.Fits.expose (allow : Allowance) (exits fields : List Bool)
    {u v : Tags} (h : u.Fits env v) :
    (u.expose allow exits fields).Fits env v ∧
    (u.expose allow exits fields).kept v = u.kept v := by
  induction h generalizing exits fields with
  | hole => exact ⟨.hole, rfl⟩
  | leaf h => exact ⟨.leaf (Nat.le_trans (Nat.min_le_left ..) h), rfl⟩
  | stock h => exact ⟨.stock (Nat.le_trans (Endpoint.meet_le _ _ env) h), rfl⟩
  | spare h => exact ⟨.spare (Nat.le_trans (Endpoint.meet_le _ _ env) h), rfl⟩
  | @tag _ _ b _ ih =>
    obtain ⟨fit, eq⟩ := ih (b :: exits) fields
    exact ⟨.tag fit, by simp [Tags.expose, Tags.kept, eq]⟩
  | pair _ _ l r =>
    obtain ⟨lf, le⟩ := l exits (false :: fields)
    obtain ⟨rf, re⟩ := r exits (true :: fields)
    exact ⟨.pair lf rf, by simp [Tags.expose, Tags.kept, le, re]⟩

private def Path.expose (allow : Context → Allowance) (p : Path) : Path :=
  ⟨fun ctx t => (p.runWith ctx t).map (Tags.expose (allow ctx) [] []), p.size + 1⟩

private theorem Path.Rel.expose {p : Path} {xs : Vector Word k}
    (h : p.Rel xs x y) (allow : Context → Allowance) :
    (p.expose allow).Rel xs x y := by
  intro ctx v hv t fit
  obtain ⟨u, hu, ok, le⟩ := h hv fit
  obtain ⟨weaker, eq⟩ := ok.expose (allow ctx) [] []
  exact ⟨_, by simp [Path.expose, hu], weaker, eq ▸ le⟩

private def allowance {flow : Flow k} (certs : List (SpareProof flow)) (ctx : Context) : Allowance :=
  fun exits fields => certs.foldl (fun n c =>
    let w := (c.width.range ctx).lower
    if c.prefixTags == exits.reverse && c.path == fields.reverse && n.le w then w else n) (.lit 0)

/-- Calls to a function with an explicit spare contract observe at most
    the published widths. Functions without clauses retain inferred flow. -/
def Function.exportBody (f : Function) : Body f.decl.params.length f.input f.output :=
  if f.spares.isEmpty then f.body else
  let allow := allowance f.spares
  ⟨⟨f.body.flow.edges.map fun (p,e) => (p.expose allow, e)⟩, fun xs x s gate => do
    let ⟨r, h⟩ ← f.body.run xs x s gate
    return ⟨r, by
      obtain ⟨p, e, mem, rel, bound, facts⟩ := h
      exact ⟨p.expose allow, e, List.mem_map.mpr ⟨_, mem, rfl⟩, rel.expose allow, bound, facts⟩⟩⟩

end V.Linear
