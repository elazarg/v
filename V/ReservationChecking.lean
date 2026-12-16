import V.ReservationBlocks
import V.LinearChecker

namespace V.Linear.ReservationSemantics.Source
open Checker

theorem fromBind {x : Except String α} {f : α → Except String β} {r : β}
    (ok : (x >>= f) = .ok r) : ∃ v, x = .ok v ∧ f v = .ok r := by
  cases x with
  | error => contradiction
  | ok v => exact ⟨v,rfl,ok⟩

def Represents (arrays : Borrow.Table) (decls : List OwnFn) (f : Function) : Prop :=
  f.decl ∈ decls ∧ ∃ m, Meaning arrays decls f.decl.params f.decl.body m ∧ Models f.body m

def Linked (arrays : Borrow.Table) (decls : List OwnFn) (fs : List Derivations) : Prop :=
  ∀ d ∈ fs, ∀ mode bound,
    (d.select mode bound).fn.decl = d.primary.fn.decl ∧ Represents arrays decls (d.select mode bound).fn

variable {decls : List OwnFn} {arrays : Borrow.Table} {ts : TypeEnv} {fs : List Derivations}
  {scope : Scope} {a b : Port} {rest : List OwnStmt}

/-- There are no checkpoints in this fragment. The complete block is a
    single stage, with its inferred or improved price and its own proof. -/
def Correct (arrays : Borrow.Table) (decls : List OwnFn) (scope : Scope) (body : List OwnStmt)
    (out : Stages.Result scope.params.length a) : Prop :=
  ∃ u : Elaborated scope.params.length a out.1, ∃ m, out.2 = .last u ∧
    Meaning arrays decls scope.params body m ∧ Models u.code m

def ValidBlock (decls : List OwnFn) (arrays : Borrow.Table) (ts : TypeEnv)
    (fs : List Derivations) (scope : Scope) (body : List OwnStmt) : Prop :=
  ∀ {a : Port}, Single a → ∀ {out sites},
    compileBlock arrays ts fs scope a body sites = .ok out → Correct arrays decls scope body out

-- No location or shape invariant on the site tree is needed for success.
private theorem unlocated {check : Except String α} {site : String → String} {result : α}
    (ok : check.mapError site = .ok result) : check = .ok result := by
  cases check <;> first | contradiction | exact ok

private theorem cons {sites : List OwnSite} {stmt : OwnStmt} {m : Model scope.params.length}
    (ih : ValidBlock decls arrays ts fs scope rest)
    {step : Elaborated scope.params.length a b} (model : Models step.code m)
    (meaning : ∀ {n}, Meaning arrays decls scope.params rest n →
      Meaning arrays decls scope.params (stmt :: rest) (m.seq n))
    {out : Stages.Result scope.params.length a}
    (ok : (do
      let ⟨c, tail⟩ ← compileBlock arrays ts fs scope b rest sites
      let result := (Stages.last step).seq tail
      result.checkHead
      return ⟨c, result⟩) = (.ok out : Except String _)) :
    Correct arrays decls scope (stmt :: rest) out := by
  obtain ⟨⟨c,tail⟩,run,ok⟩ := fromBind ok
  obtain ⟨v,n,eq,source,proof⟩ := ih model.output run
  dsimp only at eq ok
  rw [eq] at ok
  obtain ⟨_,_,result⟩ := fromBind ok
  rw [← Except.ok.inj result]
  exact ⟨step.pricedSeq v, m.seq n, rfl, meaning source, model.pricedSeq proof⟩

private theorem reserve_ok {count : OwnArg} (ih : ValidBlock decls arrays ts fs scope rest) :
    ValidBlock decls arrays ts fs scope (.reserve count :: rest) := by
  intro a _ out sites ok
  rw [compileBlock] at ok
  replace ok := unlocated ok
  obtain ⟨⟨rfl⟩, _, ok⟩ := fromBind ok
  obtain ⟨op, resolved, ok⟩ := fromBind ok
  exact cons ih (step := .proved (Code.Responsive.reserve op) (some (.reserve op)))
    (Models.reserve op) (fun h => .reserve resolved h) ok

private theorem fill_ok {value : OwnArg} (ih : ValidBlock decls arrays ts fs scope rest) :
    ValidBlock decls arrays ts fs scope (.fill value :: rest) := by
  intro a _ out sites ok
  rw [compileBlock] at ok
  replace ok := unlocated ok
  obtain ⟨⟨rfl⟩, _, ok⟩ := fromBind ok
  obtain ⟨op, resolved, ok⟩ := fromBind ok
  exact cons ih (step := .proved (Code.Responsive.fill op) (some (.fill op)))
    (Models.fill op) (fun h => .fill resolved h) ok

private theorem cancel_ok (ih : ValidBlock decls arrays ts fs scope rest) :
    ValidBlock decls arrays ts fs scope (.cancel :: rest) := by
  intro a single out sites ok
  rw [compileBlock] at ok
  replace ok := unlocated ok
  have nw : a ≠ .walk := by cases single <;> decide
  simp only [nw, ↓reduceDIte] at ok
  obtain ⟨⟨rfl⟩, _, ok⟩ := fromBind ok
  exact cons ih (step := .proved Code.Responsive.cancel (some .cancel))
    Models.cancel (fun h => .cancel h) ok

private theorem ok_bind {x : α} {f : α → Except String β} :
    ((Except.ok x : Except String α) >>= f) = f x := rfl

private theorem prepare (ts : TypeEnv) (origin : String) (k : Nat) (a : Port) :
    prepareMatch ts origin k a none = (do
      ts.checkMatch origin a.name
      return ⟨a, .proved Code.Responsive.skip (some .skip)⟩) := by
  rfl

private def combine {k : Nat} {p q : Port} (l : Stages k .pending p) (r : Stages k .array q)
    (out : Port) : Except String (Stages k reservation out) := do
  let ⟨hp⟩ ← Elaborated.expect p out
  let left : Stages k .pending out := hp ▸ l
  let ⟨hq⟩ ← Elaborated.expect q out
  let right : Stages k .array out := hq ▸ r
  let dead : Stages k .void out := .last (.proved Code.Responsive.absurd (some .absurd))
  return Stages.branch left (Stages.branch right dead)

private theorem assemble {k : Nat} {p q : Port} (order : Bool)
    (l : Stages k .pending p) (r : Stages k .array q) (out : Port) :
    dispatch (if order then [⟨"ready",.pending,p,l⟩,⟨"refused",.array,q,r⟩]
      else [⟨"refused",.array,q,r⟩,⟨"ready",.pending,p,l⟩]) out reservation =
      combine l r out := by
  change dispatch _ out (.choice "reservation" "ready" .pending
    (.choice "reservation" "refused" .array .void)) = _
  cases order <;> simp only [dispatch, List.find?_cons, String.reduceBEq,
    show Elaborated.expect .array .array = .ok ⟨rfl⟩ from rfl,
    show Elaborated.expect .pending .pending = .ok ⟨rfl⟩ from rfl,
    ok_bind, combine, bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem routed {sites ls rs : List OwnSite} {yes no : List OwnStmt} {order : Bool} {p q dest : Port}
    {l : Stages scope.params.length .pending p} {r : Stages scope.params.length .array q}
    {step : Stages scope.params.length reservation dest}
    (iy : ValidBlock decls arrays ts fs scope yes) (ino : ValidBlock decls arrays ts fs scope no)
    (ih : ValidBlock decls arrays ts fs scope rest)
    (left : compileBlock arrays ts fs scope .pending yes ls = .ok ⟨p,l⟩)
    (right : compileBlock arrays ts fs scope .array no rs = .ok ⟨q,r⟩)
    (route : combine l r dest = .ok step)
    {out : Stages.Result scope.params.length reservation}
    (ok : (do
      let ⟨c, tail⟩ ← compileBlock arrays ts fs scope dest rest sites
      let result := (step.prepend (.proved Code.Responsive.skip (some .skip))).charge.seq tail
      result.checkHead
      return ⟨c, result⟩) = (.ok out : Except String _)) :
    Correct arrays decls scope (.cases none (arms order yes no) :: rest) out := by
  obtain ⟨⟨eq⟩,_,route⟩ := fromBind route
  subst p
  obtain ⟨⟨eq⟩,_,route⟩ := fromBind route
  subst q
  obtain ⟨u,m,el,sy,hy⟩ := iy .pending left
  obtain ⟨v,n,er,sn,hn⟩ := ino .array right
  dsimp only at u v el er
  rw [el,er] at route
  have e := Except.ok.inj route
  simp only [Stages.branch] at e
  rw [← e] at ok
  let dead : Elaborated scope.params.length .void dest := .proved Code.Responsive.absurd (some .absurd)
  let branches : Elaborated scope.params.length reservation dest := u.branch (v.branch dead)
  let prep : Elaborated scope.params.length reservation reservation := .proved Code.Responsive.skip (some .skip)
  have dispatch := Models.pricedSeq (u := prep) (v := branches) (Models.skip .result) (Models.select hy hn)
  rw [Model.skip_seq] at dispatch
  exact cons ih (step := (prep.pricedSeq branches).charge 0)
    (dispatch.charge 0) (fun h => .select sy sn h) ok

private theorem select_ok {yes no : List OwnStmt} {order : Bool}
    (iy : ValidBlock decls arrays ts fs scope yes) (ino : ValidBlock decls arrays ts fs scope no)
    (ih : ValidBlock decls arrays ts fs scope rest) :
    ValidBlock decls arrays ts fs scope (.cases none (arms order yes no) :: rest) := by
  intro a single out sites ok
  rw [compileBlock] at ok
  replace ok := unlocated ok
  simp only [prepare, bind_assoc, pure_bind] at ok
  obtain ⟨_,_,ok⟩ := fromBind ok
  cases order <;> simp only [arms, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
      List.mem_cons, List.not_mem_nil, or_false, and_true, not_false_eq_true,
      List.forIn'_cons, List.forIn'_nil, bind_assoc, pure_bind] at ok
  all_goals
    rw [ite_eq_left (by decide)] at ok
    cases single <;> try contradiction
    simp only [show payload "ready" reservation = .ok .pending from rfl,
      show payload "refused" reservation = .ok .array from rfl, ok_bind] at ok
  · obtain ⟨⟨p,l⟩,left,ok⟩ := fromBind ok
    obtain ⟨⟨q,r⟩,right,ok⟩ := fromBind ok
    obtain ⟨body,route,ok⟩ := fromBind ok
    exact routed iy ino ih left right ((assemble false l r q).symm.trans route) ok
  · obtain ⟨⟨q,r⟩,right,ok⟩ := fromBind ok
    obtain ⟨⟨p,l⟩,left,ok⟩ := fromBind ok
    obtain ⟨body,route,ok⟩ := fromBind ok
    exact routed iy ino ih left right ((assemble true l r p).symm.trans route) ok

private theorem call_ok {mode : CallMode} {name : String} {args : List OwnArg}
    (linked : Linked arrays decls fs) (ih : ValidBlock decls arrays ts fs scope rest) :
    ValidBlock decls arrays ts fs scope (.call mode name args :: rest) := by
  intro a _ out sites ok
  rw [compileBlock] at ok
  replace ok := unlocated ok
  dsimp only at ok
  cases found : fs.find? (·.primary.fn.decl.name == name) with
  | none => rw [found] at ok; contradiction
  | some d =>
    rw [found] at ok
    obtain ⟨⟨eq⟩,_,ok⟩ := fromBind ok
    subst a
    obtain ⟨actual,read,ok⟩ := fromBind ok
    obtain ⟨pass,arity,ok⟩ := fromBind ok
    obtain ⟨same,mem,m,fn,h⟩ := linked d (List.mem_of_find?_eq_some found) mode scope.extentBound
    have named : d.primary.fn.decl.name = name := by
      have test := List.find?_some found
      exact eq_of_beq test
    have target : (d.select mode scope.extentBound).fn.decl.name = name := by rw [same, named]
    cases mode with
    | linked =>
      let g := d.select .linked scope.extentBound
      exact cons ih (step := Elaborated.linked g.fn pass g.estimate)
        (Models.linked h pass _) (fun rest => .call mem target read arity fn rest) ok
    | contract =>
      obtain ⟨⟨spec,valid⟩,_,ok⟩ := fromBind ok
      let g := d.select .contract scope.extentBound
      exact cons ih (step := Elaborated.contract g.fn spec valid pass)
        (Models.contract h pass spec valid) (fun rest => .call mem target read arity fn rest) ok

private theorem direct {expr : Expr} {arg : OwnArg} {zero : Bool} (t : Test expr arg zero)
    (scope : Scope) (a : Port) :
    condition scope a expr = (do
      let op ← Operand.compile scope.params arg
      return (testWord a op, zero)) := by
  cases t <;> rename_i atom <;> cases atom <;> first | rfl | (rename_i n; cases n <;> rfl)

private theorem test_ok {expr : Expr} {arg : OwnArg} {zero : Bool} {yes no : List OwnStmt}
    (test : Test expr arg zero)
    (iy : ValidBlock decls arrays ts fs scope yes) (ino : ValidBlock decls arrays ts fs scope no)
    (ih : ValidBlock decls arrays ts fs scope rest) :
    ValidBlock decls arrays ts fs scope (.branch expr yes no :: rest) := by
  intro a single out sites ok
  rw [compileBlock] at ok
  replace ok := unlocated ok
  simp only [direct test, bind_assoc, pure_bind] at ok
  obtain ⟨op, read, ok⟩ := fromBind ok
  obtain ⟨⟨p,l⟩, left, ok⟩ := fromBind ok
  obtain ⟨⟨q,r⟩, right, ok⟩ := fromBind ok
  obtain ⟨⟨eq⟩,_,ok⟩ := fromBind ok
  dsimp only at eq
  subst q
  obtain ⟨u,m,el,sy,hy⟩ := iy single left
  obtain ⟨v,n,er,sn,hn⟩ := ino single right
  dsimp only at u v el er ok
  rw [el,er] at ok
  let choose (x y : Elaborated scope.params.length a p) :
      Elaborated scope.params.length (TestResult a) p := x.branch y
  let predicate := testWord a op
  cases zero <;> simp only [Bool.false_eq_true, ↓reduceIte, Stages.branch] at ok
  · have run := Models.of_seq (u := predicate) (v := choose v u) (Models.test op hn hy)
    exact cons ih (step := (predicate.pricedSeq (choose v u)).charge 0) (run.charge 0)
      (fun h => .branch test read sy sn h) ok
  · have run := Models.of_seq (u := predicate) (v := choose u v) (Models.test op hy hn)
    exact cons ih (step := (predicate.pricedSeq (choose u v)).charge 0) (run.charge 0)
      (fun h => .branch test read sy sn h) ok

private theorem word_ok {expr : Expr} {name : String} (scalar : Scalar expr)
    (ih : ∀ s, ValidBlock decls arrays ts fs s rest) :
    ValidBlock decls arrays ts fs scope (.word name expr :: rest) := by
  intro a single out sites ok
  rw [compileBlock] at ok
  replace ok := unlocated ok
  obtain ⟨_,_,ok⟩ := fromBind ok
  simp only [scalar.fixed, Bool.false_eq_true, ↓reduceIte] at ok
  obtain ⟨value,compiled,ok⟩ := fromBind ok
  obtain ⟨⟨b,code⟩,tail,ok⟩ := fromBind ok
  obtain ⟨u,m,eq,source,model⟩ := ih _ single tail
  dsimp only at eq ok
  rw [eq] at ok
  obtain ⟨v,finish,ok⟩ := fromBind ok
  obtain ⟨_,_,done⟩ := fromBind finish
  rw [← Except.ok.inj done] at ok
  rw [← Except.ok.inj ok]
  exact ⟨_,_,rfl,.word scalar source,Models.localWord scalar compiled model scope.extentBound⟩

private theorem borrow_ok {name : String} {args : List OwnArg} (loan : Fixed arrays name)
    (ih : ValidBlock decls arrays ts fs scope rest) :
    ValidBlock decls arrays ts fs scope (.borrow name args :: rest) := by
  intro a _ out sites ok
  rw [compileBlock] at ok
  replace ok := unlocated ok
  obtain ⟨g,found,p,fixed⟩ := loan
  obtain ⟨step,checked,ok⟩ := fromBind ok
  simp only [Elaborated.loan, found] at checked
  obtain ⟨⟨rfl⟩,_,checked⟩ := fromBind checked
  obtain ⟨pass,arity,checked⟩ := fromBind checked
  simp only [fixed] at checked
  obtain ⟨⟨price,sound⟩,_,checked⟩ := fromBind checked
  rw [← Except.ok.inj checked] at ok
  let u := Elaborated.proved (Code.Responsive.borrowFixed p pass price sound)
    (Elaborated.fixedEstimate p pass price sound)
  exact cons ih (step := u) ⟨.array, .array, edit_adequate p pass price sound⟩
    (fun h => .borrow (.fixed found fixed arity) h) ok

theorem block_adequate {body : List OwnStmt} (source : Fragment arrays body) (linked : Linked arrays decls fs) :
    ValidBlock decls arrays ts fs scope body := by
  induction source generalizing scope with
  | done =>
    intro a single out sites ok
    rw [compileBlock.eq_def] at ok
    replace ok := unlocated ok
    dsimp only at ok
    rw [← Except.ok.inj ok]
    exact ⟨_, _, rfl, .done, Models.skip single⟩
  | reserve _ ih => exact reserve_ok ih
  | fill _ ih => exact fill_ok ih
  | cancel _ ih => exact cancel_ok ih
  | select _ _ _ iy ino ih => exact select_ok iy ino ih
  | branch t _ _ _ iy ino ih => exact test_ok t iy ino ih
  | word expr _ ih => exact word_ok expr (@ih)
  | borrow loan _ ih => exact borrow_ok loan ih
  | call _ ih => exact call_ok linked ih

end V.Linear.ReservationSemantics.Source
