import V.ReservationChecking
import V.DeclarationSoundness

namespace V.Linear.ReservationSemantics.Source
open Checker

variable {decls : List OwnFn} {arrays : Borrow.Table} {ts : TypeEnv} {fs : List Derivations}
  {f : OwnFn} {bound : Code.ExtentBound}

/-- A restriction on source and the linked loan kind. In particular there is no output shape
    hypothesis. The checker must derive one from the actual body. -/
def Supported (arrays : Borrow.Table) (ts : TypeEnv) (f : OwnFn) : Prop :=
  (∀ a, ts.resolveShape f.input = .ok a → Single a) ∧ Fragment arrays f.body

private theorem elaborate_ok {impl : Checker.Checked} (code : Supported arrays ts f) (mem : f ∈ decls)
    (linked : Linked arrays decls fs) (ok : elaborate arrays ts fs f bound = .ok impl) :
    impl.fn.decl = f ∧ Represents arrays decls impl.fn := by
  unfold elaborate at ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨a, input, ok⟩ := fromBind ok
  obtain ⟨b, _, ok⟩ := fromBind ok
  obtain ⟨⟨dest, stages⟩, body, ok⟩ := fromBind ok
  obtain ⟨⟨eq⟩, _, ok⟩ := fromBind ok
  subst b
  obtain ⟨term, finish, ok⟩ := fromBind ok
  obtain ⟨u, m, shape, source, model⟩ := block_adequate code.2 linked (code.1 a input) body
  dsimp only at shape
  rw [shape] at finish
  obtain ⟨_,_,done⟩ := fromBind finish
  have equal := Except.ok.inj done
  subst term
  obtain ⟨⟨_,_⟩, _, ok⟩ := fromBind ok
  obtain ⟨⟨_,_⟩, _, ok⟩ := fromBind ok
  obtain ⟨_, _, ok⟩ := fromBind ok
  obtain ⟨_, _, ok⟩ := fromBind ok
  obtain ⟨_, _, ok⟩ := fromBind ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨_, _, ok⟩ := fromBind ok
  rw [← Except.ok.inj ok]
  exact ⟨rfl, mem, m, source, model⟩

/-- Each price selection has a real checked body. This includes the
    capacity retry and the fallback to the original derivation. -/
private theorem selected {build : Code.ExtentBound → Except String Checker.Checked} {d : Derivations}
    (ok : choose f build = .ok d) (mode : CallMode) (price : Code.ExtentBound) :
    ∃ bound, build bound = .ok (d.select mode price) := by
  unfold choose at ok
  cases w : build .width with
  | ok primary =>
    rw [w] at ok
    cases ok
    cases mode <;> cases price <;> first | exact ⟨.width,w⟩ | skip
    change ∃ b, build b = .ok ((build .capacity).toOption.getD primary)
    cases c : build .capacity with
    | ok other => exact ⟨.capacity,c⟩
    | error => exact ⟨.width,w⟩
  | error err =>
    rw [w] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    cases c : build .capacity <;> rw [c] at ok <;> try contradiction
    cases ok
    cases mode <;> cases price <;> exact ⟨.capacity,c⟩

private theorem insert {next : List Derivations} (mem : f ∈ decls) (code : Supported arrays ts f)
    (linked : Linked arrays decls fs) (ok : checkNext arrays ts fs f = .ok next) :
    Linked arrays decls next ∧ next.map (·.primary.fn.decl) = f :: fs.map (·.primary.fn.decl) := by
  obtain ⟨d, checked, ok⟩ := fromBind ok
  rw [← Except.ok.inj ok]
  have built : choose f (elaborate arrays ts fs f) = .ok d := by
    cases e : choose f (elaborate arrays ts fs f) <;> rw [e] at checked
    · contradiction
    · exact checked
  have all (mode : CallMode) (price : Code.ExtentBound) :
      (d.select mode price).fn.decl = f ∧ Represents arrays decls (d.select mode price).fn := by
    obtain ⟨_, run⟩ := selected built mode price
    exact elaborate_ok code mem linked run
  have same : d.primary.fn.decl = f := (all .linked .width).1
  refine ⟨?_, by simp only [List.map_cons, same]⟩
  intro x hx mode price
  rcases List.mem_cons.mp hx with rfl | old
  · exact ⟨(all mode price).1.trans same.symm, (all mode price).2⟩
  · exact linked x old mode price

private theorem fold {pending : List OwnFn} {final : List Derivations}
    (supported : ∀ f ∈ decls, Supported arrays ts f) (inside : ∀ f ∈ pending, f ∈ decls)
    (linked : Linked arrays decls fs) (ok : pending.foldlM (checkNext arrays ts) fs = .ok final) :
    Linked arrays decls final ∧ final.map (·.primary.fn.decl) =
      pending.reverse ++ fs.map (·.primary.fn.decl) := by
  induction pending generalizing fs with
  | nil => cases ok; exact ⟨linked, rfl⟩
  | cons f rest ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨next, step, ok⟩ := fromBind ok
    have mem := inside f List.mem_cons_self
    obtain ⟨good, head⟩ := insert mem (supported _ mem) linked step
    obtain ⟨all, same⟩ := ih (fun g hg => inside g (List.mem_cons_of_mem _ hg)) good ok
    exact ⟨all, by simp [same, head]⟩

private theorem lookup {f g : OwnFn} (unique : (decls.map OwnFn.name).Nodup)
    (hf : f ∈ decls) (hg : g ∈ decls) (same : f.name = g.name) : f = g := by
  induction decls with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp hf with rfl | l <;> rcases List.mem_cons.mp hg with rfl | r
    · rfl
    · exact False.elim (fresh (List.mem_map.mpr ⟨_,r,same.symm⟩))
    · exact False.elim (fresh (List.mem_map.mpr ⟨_,l,same⟩))
    · exact ih tail l r

private theorem arms_inj {i j : Bool} {u v w z : List OwnStmt}
    (h : arms i u v = arms j w z) : u = w ∧ v = z := by
  cases i <;> cases j <;> simp [arms] at h <;> simp_all

theorem Test.unique {expr : Expr} {a b : OwnArg} {z w : Bool}
    (p : Test expr a z) (q : Test expr b w) : a = b ∧ z = w := by
  cases p <;> rename_i left <;> cases left <;> cases q <;>
    rename_i right <;> cases right <;> exact ⟨rfl, rfl⟩

/-- A declaration name identifies just one source body. Even a different
    derivation of the same program must predict the same gate outcome. -/
theorem Meaning.unique {names : List String} {body : List OwnStmt} {m n : Model names.length}
    (distinct : (decls.map OwnFn.name).Nodup) (hm : Meaning arrays decls names body m)
    (hn : Meaning arrays decls names body n) : m = n := by
  induction hm with
  | done => cases hn; rfl
  | reserve op _ ih =>
    cases hn with
    | reserve op' rest =>
      rw [op] at op'
      cases op'
      rw [ih rest]
  | fill op _ ih =>
    cases hn with
    | fill op' rest =>
      rw [op] at op'
      cases op'
      rw [ih rest]
  | cancel _ ih =>
    cases hn with
    | cancel rest => rw [ih rest]
  | @select yes no rest order names m p n _ _ _ iy ino ir =>
    generalize h : OwnStmt.cases none (arms order yes no) :: rest = body at hn
    cases hn <;> try solve | simp at h
    case select l r t =>
      obtain ⟨hy,hn⟩ := arms_inj (OwnStmt.cases.inj (List.cons.inj h).1).2
      cases hy
      cases hn
      cases (List.cons.inj h).2
      rw [iy l,ino r,ir t]
  | branch test read _ _ _ iy ino ir =>
    cases hn with
    | branch test' read' l r t =>
      obtain ⟨rfl,rfl⟩ := test.unique test'
      rw [read] at read'
      cases read'
      rw [iy l,ino r,ir t]
  | word _ _ ih =>
    cases hn with
    | word _ next => rw [ih next]
  | borrow loan _ ih =>
    cases hn with
    | borrow other next => rw [loan.unique other, ih next]
  | call mem name args pass _ _ ip ir =>
    cases hn with
    | call mem' name' args' pass' body rest =>
      cases lookup distinct mem mem' (name.trans name'.symm)
      rw [args] at args'
      cases args'
      rw [pass] at pass'
      cases pass'
      rw [ip body, ir rest]

/-- For all declarations in the fragment, recover their reference
    meanings from a successful run of the ordinary library compiler.
    Each dispatch includes its own frame and its entry gate. -/
theorem library_adequate {types : List LinearType} {table : List Function}
    (resolve : TypeEnv.build types = .ok ts)
    (supported : ∀ f ∈ decls, Supported arrays ts f)
    (accepted : Linear.compile types decls arrays = .ok table) :
    table.map Function.decl = decls ∧
      ∀ g ∈ table, ∃ m, Meaning arrays decls g.decl.params g.decl.body m ∧
        (∀ other, Meaning arrays decls g.decl.params g.decl.body other → m = other) ∧
        Models (a := g.input) (b := g.output) (g.body.charge 1) (m.charge 1) := by
  unfold Linear.compile at accepted
  rw [resolve] at accepted
  change (if _ then _ else _) = _ at accepted
  split at accepted <;> try contradiction
  rename_i distinct
  obtain ⟨fs, pass, done⟩ := fromBind accepted
  have checked : decls.foldlM (checkNext arrays ts) [] = .ok fs := checkDeclarations.fold pass
  obtain ⟨linked, same⟩ := fold supported (fun _ h => h) (by simp [Linked]) checked
  rw [← Except.ok.inj done]
  constructor
  · simpa [List.map_reverse, Function.comp_def] using congrArg List.reverse same
  · intro g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hg
    obtain ⟨_, _, m, source, run⟩ := linked d (List.mem_reverse.mp hd) .linked .width
    exact ⟨m, source, fun _ => Meaning.unique distinct source, run.charge 1⟩

end V.Linear.ReservationSemantics.Source
