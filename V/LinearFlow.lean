import V.LinearPath
import V.LinearEffect

namespace V.Linear
open Owned

/-- A finite relation between input and output paths. Each edge carries
    its own proof obligations for resource use. -/
structure Flow (k : Nat) where
  edges : List (Path × Effect k)

namespace Flow

variable {A B C : Type} [Footprint A] [Footprint B] [Footprint C]
  [Tagged A] [Tagged B] [Tagged C]
  {a : A} {space : Nat} {xs : Vector Word k} {f g : Flow k}

def Covers (f : Flow k) (xs : Vector Word k) (r : Receipt a B space) : Prop :=
  ∃ p e, (p,e) ∈ f.edges ∧ p.Rel xs (tags a) (tags r.out) ∧ e.Covers xs r ∧
    e.facts.Holds xs (room a (cells a + space)) (room r.out (cells a + space))

def one (p : Path := .same) (e : Effect k := {}) : Flow k := ⟨[(p,e)]⟩

/-- Binary alternatives can be plain sums or rows whose last payload
    is injected into the final nonempty constructor. -/
def binary (left right : Effect k) (terminated : Bool := false) : Flow k :=
  ⟨[(.emit [false], left), (.emit (if terminated then [true, false] else [true]), right)]⟩

/-- Preserve whichever input components each primitive can account for.
    A plain binary exit above forgets its payload. -/
def binaryWith (left right : Effect k) (terminated : Bool) (ok fail : Path) : Flow k :=
  ⟨[(ok.wrap [false], left), (fail.wrap (if terminated then [true, false] else [true]), right)]⟩

private def collect (wide : Bool) (edges : List (Path × Effect k)) : Effect k :=
  edges.foldr (fun edge acc =>
    let both := edge.2.join acc
    if wide then both.collapse else both) {}

omit [Tagged A] [Tagged B] in
private theorem collect_covers {r : Receipt a B space} {e : Effect k} {p : Path}
    {edges : List (Path × Effect k)} (wide : Bool)
    (mem : (p,e) ∈ edges) (bound : e.Covers xs r) : (collect wide edges).Covers xs r := by
  induction edges with
  | nil => contradiction
  | cons first rest ih =>
    have h : (first.2.join (collect wide rest)).Covers xs r := by
      apply Effect.covers_join
      rcases List.mem_cons.mp mem with eq | h
      · subst first; exact .inl bound
      · exact .inr (ih h)
    cases wide
    · exact h
    · exact h.collapse

def summary (f : Flow k) := collect false f.edges

theorem Covers.summary {r : Receipt a B space} (h : f.Covers xs r) :
    f.summary.Covers xs r := by
  obtain ⟨_, _, mem, _, bound, _⟩ := h
  exact collect_covers false mem bound

/-- Cap both the number of paths and the number of incomparable terms
    carried per path. Widening forgets the tags and joins all costs. -/
def limit : Nat := 16

def compact (f : Flow k) : Flow k :=
  if f.edges.length > limit || f.edges.any (fun (_, e) =>
      e.grant.width > limit || e.peak.width > limit) then
    one .any { collect true f.edges with facts := {} }
  else f

theorem Covers.compact {r : Receipt a B space} (h : f.Covers xs r) :
    f.compact.Covers xs r := by
  unfold Flow.compact
  split
  · obtain ⟨_, _, mem, _, bound, _⟩ := h
    exact ⟨.any, _, List.mem_cons_self, Path.any_rel, collect_covers true mem bound, by simp [Facts.Holds]⟩
  · exact h

/-- Keep all paths for which the available facts fail to establish a
    contradiction. In particular, substitution can expose a literal zero. -/
def prune (f : Flow k) : Flow k := ⟨f.edges.filter (fun (_,e) => e.facts.possible)⟩

theorem Covers.prune {r : Receipt a B space} (h : f.Covers xs r) :
    f.prune.Covers xs r := by
  obtain ⟨p, e, mem, rel, he, tests⟩ := h
  exact ⟨p, e, List.mem_filter.mpr ⟨mem, tests.possible⟩, rel, he, tests⟩

private def chain (f g : Flow k) : Flow k := ⟨f.edges.flatMap fun (p,e) =>
  g.edges.filterMap fun (q,d) => (p.seq q).map fun path => (path, e.seq d)⟩

def seq (f g : Flow k) : Flow k := (chain f g).prune.compact

theorem Covers.seq {u : Receipt a B space} {v : Receipt u.out C (cells a + space - cells u.out)}
    (hu : f.Covers xs u) (hv : g.Covers xs v) : (f.seq g).Covers xs (u.seq v) := by
  obtain ⟨p, e, mp, hp, he, fe⟩ := hu
  obtain ⟨q, d, mq, hq, hd, fd⟩ := hv
  obtain ⟨path, eq, rel⟩ := hp.seq hq
  apply Covers.compact
  apply Covers.prune
  have total : cells u.out + (cells a + space - cells u.out) = cells a + space := by
    have := u.fits; have := u.capacity; omega
  rw [total] at fd
  refine ⟨path, e.seq d, ?_, rel, he.seq hd, fe.seq fd⟩
  exact List.mem_flatMap.mpr ⟨(p,e), mp, List.mem_filterMap.mpr
    ⟨(q,d), mq, by simp [eq]⟩⟩

def charge (frames : Nat) (f : Flow k) (cost : Nat := 1) : Flow k :=
  ⟨f.edges.map fun (p,e) => (p, e.charge frames cost)⟩

theorem Covers.charge {r : Receipt a B space} (h : f.Covers xs r) (frames : Nat) (cost : Nat := 1) :
    (f.charge frames cost).Covers xs (r.charge frames cost) := by
  obtain ⟨p, e, mem, rel, he, tests⟩ := h
  exact ⟨p, e.charge frames cost, List.mem_map.mpr ⟨_, mem, rfl⟩, rel, he.charge frames cost, tests⟩

def pass (f : Flow j) (args : Vector (Operand k) j) : Flow k :=
  prune ⟨f.edges.map fun (p,e) => (p.rebind (·.pass args), e.pass args)⟩

theorem Covers.pass {r : Receipt a B space} {flow : Flow j} {args : Vector (Operand k) j}
    (h : flow.Covers (args.map (Operand.read xs)) r) : (flow.pass args).Covers xs r := by
  obtain ⟨p, e, mem, rel, he, tests⟩ := h
  apply Covers.prune
  exact ⟨p.rebind (·.pass args), e.pass args, List.mem_map.mpr ⟨_, mem, rfl⟩,
    rel.rebind (fun valid => valid.pass args), he.pass, tests.pass⟩

private def arm (b : Bool) (f : Flow k) :=
  f.edges.map fun (p,e) => (p.enter b, e)

def branch (f g : Flow k) : Flow k := compact ⟨arm false f ++ arm true g⟩

theorem Covers.left {r : Receipt a C space} (h : f.Covers xs r) (g : Flow k) :
    (f.branch g).Covers xs (show Receipt (Sum.inl (β := B) a) C space from
      ⟨r.out, r.need, r.give, r.work, r.peak, r.frames, r.balance, r.fits, r.capacity, r.extra, r.bounded⟩) := by
  obtain ⟨p, e, mem, rel, he, tests⟩ := h
  apply Covers.compact
  exact ⟨p.enter false, e, List.mem_append_left _ (List.mem_map.mpr ⟨_, mem, rfl⟩),
    rel.enter false, he, tests⟩

theorem Covers.right {b : B} {r : Receipt b C space} (h : g.Covers xs r) (f : Flow k) :
    (f.branch g).Covers xs (show Receipt (Sum.inr (α := A) b) C space from
      ⟨r.out, r.need, r.give, r.work, r.peak, r.frames, r.balance, r.fits, r.capacity, r.extra, r.bounded⟩) := by
  obtain ⟨p, e, mem, rel, he, tests⟩ := h
  apply Covers.compact
  exact ⟨p.enter true, e, List.mem_append_right _ (List.mem_map.mpr ⟨_, mem, rfl⟩),
    rel.enter true, he, tests⟩

/-- Pool entry knows the actual live constructors, including nested pairs.
    A public row instead supplies only its exported prefix. -/
def fromInput (f : Flow k) (input : Tags) : Flow k :=
  ⟨f.edges.filter fun (p,_) => (p.run input).isSome⟩

def fromTag (f : Flow k) (pre : List Bool) : Flow k :=
  f.fromInput (.prepend pre .hole)

def toTag (f : Flow k) (post : List Bool) : Flow k :=
  ⟨f.edges.filter fun (p,_) => ((p.run .hole).bind (Tags.strip post)).isSome⟩

theorem Covers.fromInput {r : Receipt a B space} (h : f.Covers xs r)
    {t : Tags} (input : t.Fits (valuation xs) (tags a)) : (f.fromInput t).Covers xs r := by
  obtain ⟨p,e,mem,rel,he,tests⟩ := h
  obtain ⟨_, ok, _⟩ := rel.identity input
  exact ⟨p,e,List.mem_filter.mpr ⟨mem, by simp [ok]⟩,rel,he,tests⟩

theorem Covers.fromTag {r : Receipt a B space} (h : f.Covers xs r)
    (eq : tags a = Tags.prepend pre tail) : (f.fromTag pre).Covers xs r := by
  apply h.fromInput
  rw [eq]
  exact Tags.Fits.hole.prepend pre

theorem Covers.toTag {r : Receipt a B space} (h : f.Covers xs r)
    (eq : tags r.out = Tags.prepend post tail) : (f.toTag post).Covers xs r := by
  obtain ⟨p,e,mem,rel,he,tests⟩ := h
  obtain ⟨_, ok, fit, _⟩ := rel.identity .hole
  rw [eq] at fit
  obtain ⟨_, yes, _⟩ := fit.strip post
  exact ⟨p,e,List.mem_filter.mpr ⟨mem, by simp [ok, yes]⟩,rel,he,tests⟩

end Flow
end V.Linear
