import V.LinearLocalPrice
import V.ReservationInputs

namespace V.Linear.ReservationSemantics.Source

/-- The three single-buffer states that the reference rules can observe. -/
inductive Single : Port → Prop where
  | array : Single .array
  | pending : Single .pending
  | result : Single reservation

@[instance_reducible] def Single.view {a : Port} (s : Single a) : View a.El :=
  if ha : a = .array then ha.symm ▸ (inferInstanceAs (View Buffer) : View Port.array.El)
  else if hp : a = .pending then hp.symm ▸ (inferInstanceAs (View Owned.Pending) : View Port.pending.El)
  else
    have eq : a = reservation := by cases s <;> first | rfl | contradiction
    eq.symm ▸ (inferInstance : View reservation.El)

/-- The tag determines which block receives the live obligation. -/
def arms (reversed : Bool) (ready refused : List OwnStmt) : List (String × List OwnStmt) :=
  if reversed then [("refused", refused), ("ready", ready)]
  else [("ready", ready), ("refused", refused)]

/-- Single-tick tests. The source may put zero on either side of an
    equality or disequality. A bare operand takes its true arm on nonzero. -/
inductive Atom : Expr → OwnArg → Prop where
  | var : Atom (.var name) (.var name)
  | lit : Atom (.lit n) (.lit n)

inductive Test : Expr → OwnArg → Bool → Prop where
  | plain : Atom e arg → Test e arg false
  | zero : Atom e arg → Test (.compare .eq e (.lit 0)) arg true
  | zeroLeft : Atom e arg → Test (.compare .eq (.lit 0) e) arg true
  | nonzero : Atom e arg → Test (.compare .ne e (.lit 0)) arg false
  | nonzeroLeft : Atom e arg → Test (.compare .ne (.lit 0) e) arg false

def pick (test : Operand k) (zero nonzero : Model k) : Model k := fun xs =>
  if (test.read xs).val = 0 then zero xs else nonzero xs

def decideArm (test : Operand k) (onZero : Bool) (yes no : Model k) : Model k :=
  if onZero then pick test yes no else pick test no yes

/-- Restrict the syntax and loan kind. The ordinary compiler checks
    ownership, argument resolution and the two arms of each match. -/
inductive Fragment (arrays : Borrow.Table) : List OwnStmt → Prop where
  | done : Fragment arrays []
  | reserve : Fragment arrays rest → Fragment arrays (.reserve count :: rest)
  | fill : Fragment arrays rest → Fragment arrays (.fill value :: rest)
  | cancel : Fragment arrays rest → Fragment arrays (.cancel :: rest)
  | select : Fragment arrays yes → Fragment arrays no → Fragment arrays rest →
      Fragment arrays (.cases none (arms order yes no) :: rest)
  | branch : Test expr arg zero → Fragment arrays yes → Fragment arrays no → Fragment arrays rest →
      Fragment arrays (.branch expr yes no :: rest)
  | word : Scalar expr → Fragment arrays rest → Fragment arrays (.word name expr :: rest)
  | borrow : Fixed arrays name → Fragment arrays rest → Fragment arrays (.borrow name args :: rest)
  | call : Fragment arrays rest → Fragment arrays (.call mode name args :: rest)

/-- The source judgment uses the shared operand resolver. It describes
    calls by the callee's source, never its code, grant or inferred flow. -/
inductive Meaning (arrays : Borrow.Table) (decls : List OwnFn) : (names : List String) → List OwnStmt → Model names.length → Prop where
  | done {names : List String} : Meaning arrays decls names [] Model.skip
  | reserve {names : List String} {op : Operand names.length} {n : Model names.length} :
      Operand.compile names count = .ok op → Meaning arrays decls names rest n →
      Meaning arrays decls names (.reserve count :: rest) ((Model.reserve op).seq n)
  | fill {names : List String} {op : Operand names.length} {n : Model names.length} :
      Operand.compile names value = .ok op → Meaning arrays decls names rest n →
      Meaning arrays decls names (.fill value :: rest) ((Model.close (some op)).seq n)
  | cancel {names : List String} {n : Model names.length} : Meaning arrays decls names rest n →
      Meaning arrays decls names (.cancel :: rest) ((Model.close none).seq n)
  | select {names : List String} {m p n : Model names.length} :
      Meaning arrays decls names yes m → Meaning arrays decls names no p → Meaning arrays decls names rest n →
      Meaning arrays decls names (.cases none (arms order yes no) :: rest) (((m.select p).charge 0).seq n)
  | branch {names : List String} {op : Operand names.length} {m p n : Model names.length} :
      Test expr arg zero → Operand.compile names arg = .ok op →
      Meaning arrays decls names yes m → Meaning arrays decls names no p → Meaning arrays decls names rest n →
      Meaning arrays decls names (.branch expr yes no :: rest) (((decideArm op zero m p).charge 0).seq n)
  | word {names : List String} {m : Model (names.length+1)} :
      Scalar expr → Meaning arrays decls (name :: names) rest m →
      Meaning arrays decls names (.word name expr :: rest) (localValue names expr m)
  | borrow {names : List String} {m n : Model names.length} :
      Loan arrays names name args m → Meaning arrays decls names rest n →
      Meaning arrays decls names (.borrow name args :: rest) (m.seq n)
  | call {names : List String} {f : OwnFn} {args : List OwnArg} {actual : List (Operand names.length)}
      {pass : Vector (Operand names.length) f.params.length} {m : Model f.params.length} {n : Model names.length} :
      f ∈ decls → f.name = name → args.mapM (Operand.compile names) = .ok actual →
      Elaborated.arguments name f.params.length actual = .ok pass →
      Meaning arrays decls f.params f.body m → Meaning arrays decls names rest n →
      Meaning arrays decls names (.call mode name args :: rest) ((m.call pass).seq n)

variable {k : Nat} {a b c : Port} {m n : Model k}

def Models (f : Body k a b) (m : Model k) : Prop :=
  ∃ i : Single a, ∃ o : Single b, letI := i.view; letI := o.view; Implements f m

namespace Models

theorem output {f : Body k a b} (h : Models f m) : Single b := by
  obtain ⟨_,o,_⟩ := h
  exact o

theorem skip (s : Single a) : Models (a := a) (b := a) (Code.skip (k := k)) Model.skip :=
  ⟨s, s, by letI := s.view; exact Implements.skip⟩

theorem reserve (op : Operand k) :
    Models (a := .array) (b := reservation) (Code.reserve op) (Model.reserve op) :=
  ⟨.array, .result, Implements.reserve op⟩

theorem fill (op : Operand k) :
    Models (a := .pending) (b := .array) (Code.fill op) (Model.close (some op)) :=
  ⟨.pending, .array, Implements.fill op⟩

theorem cancel : Models (a := .pending) (b := .array) (Code.cancel (k := k)) (Model.close none) :=
  ⟨.pending, .array, Implements.cancel⟩

theorem transfer {f g : Body k a b} (h : Models f m)
    (same : ∀ xs x s gate, (g.run xs x s gate).map Subtype.val =
      (f.run xs x s gate).map Subtype.val) : Models g m := by
  obtain ⟨i,o,h⟩ := h
  refine ⟨i,o,?_⟩
  intro xs x s gate
  specialize h xs x s gate
  specialize same xs x s gate
  unfold observe at *
  rw [← h]
  cases ef : f.run xs x s gate <;> cases eg : g.run xs x s gate <;>
    simp only [ef, eg, Except.map] at same ⊢ <;> simp_all only [Except.ok.injEq, Except.error.injEq, reduceCtorEq]

theorem seq {f : Body k a b} {g : Body k b c} (h : Models f m) (l : Models g n) :
    Models (a := a) (b := c) (f.seq g) (m.seq n) := by
  obtain ⟨i,p,h⟩ := h
  obtain ⟨_,o,l⟩ := l
  letI := i.view
  letI := p.view
  letI := o.view
  exact ⟨i, o, Implements.seq h l⟩

theorem reprice {u : Elaborated k a b} (h : Models u.code m) : Models u.reprice.code m := by
  unfold Elaborated.reprice
  split
  · exact h.transfer (Potential.Estimate.same_run _)
  · exact h

theorem of_seq {u : Elaborated k a b} {v : Elaborated k b c}
    (joined : Models (u.seq v).code m) : Models (u.pricedSeq v).code m := by
  unfold Elaborated.pricedSeq
  split
  · exact reprice (u := u.seq v) joined
  · exact joined

theorem pricedSeq {u : Elaborated k a b} {v : Elaborated k b c}
    (h : Models u.code m) (l : Models v.code n) : Models (u.pricedSeq v).code (m.seq n) :=
  of_seq (u := u) (v := v) (h.seq l)

theorem charge {f : Body k a b} (h : Models f m) (frames : Nat) :
    Models (a := a) (b := b) (f.charge frames) (m.charge frames) := by
  obtain ⟨i,o,h⟩ := h
  letI := i.view
  letI := o.view
  exact ⟨i, o, Implements.charge h frames⟩

theorem select {f : Body k .pending b} {g : Body k .array b} (h : Models f m) (l : Models g n) :
    Models (a := reservation) (b := b) (Code.branch f (Code.branch g Code.absurd)) (m.select n) := by
  obtain ⟨_,o,h⟩ := h
  obtain ⟨_,_,l⟩ := l
  letI := o.view
  exact ⟨.result, o, Implements.select (B := b.El) h l⟩

theorem test {f g : Body k a b} (op : Operand k) (h : Models f m) (l : Models g n) :
    Models (a := a) (b := b) ((Code.testZero op).seq (Code.branch f g)) (pick op m n) := by
  obtain ⟨i,o,h⟩ := h
  obtain ⟨_,_,l⟩ := l
  refine ⟨i,o,?_⟩
  intro xs x s gate
  specialize h xs x s gate
  specialize l xs x s gate
  have left : Owned.cells (Sum.inl x : a.El ⊕ a.El) = Owned.cells x := rfl
  have right : Owned.cells (Sum.inr x : a.El ⊕ a.El) = Owned.cells x := rfl
  have space (p : Body k a b) {t : Nat} (same : t = s) :
      observe p o.view.image xs x s gate = observe p o.view.image xs x t gate :=
    congrArg (fun q => observe p o.view.image xs x q gate) same.symm
  unfold pick
  split
  · have free : (Owned.cells x + s - Owned.cells (Sum.inl x : a.El ⊕ a.El)) = s := by simp [left]
    rw [← h, space f free]
    rename_i zero
    simp only [observe, Code.seq, Code.testZero, zero, ↓reduceDIte, Code.runNext, Code.branch,
      Bind.bind, Except.bind, Owned.Credit.request, Owned.Receipt.credit,
      Nat.sub_zero, Nat.zero_add]
    cases f.run xs x (Owned.cells x + s - Owned.cells (Sum.inl x : a.El ⊕ a.El)) gate <;>
      simp [Except.map, Owned.Receipt.seq, Owned.Receipt.credit, Owned.Credit.seq,
        Owned.Credit.request, Pure.pure, Except.pure, left]
  · have free : (Owned.cells x + s - Owned.cells (Sum.inr x : a.El ⊕ a.El)) = s := by simp [right]
    rw [← l, space g free]
    rename_i positive
    simp only [observe, Code.seq, Code.testZero, positive, ↓reduceDIte, Code.runNext, Code.branch,
      Bind.bind, Except.bind, Owned.Credit.request, Owned.Receipt.credit,
      Nat.sub_zero, Nat.zero_add]
    cases g.run xs x (Owned.cells x + s - Owned.cells (Sum.inr x : a.El ⊕ a.El)) gate <;>
      simp [Except.map, Owned.Receipt.seq, Owned.Receipt.credit, Owned.Credit.seq,
        Owned.Credit.request, Pure.pure, Except.pure, right]

theorem linked {g : Function} {model : Model g.decl.params.length} (h : Models g.body model)
    (args : Vector (Operand k) g.decl.params.length) (est : Option (Potential.Estimate g.body)) :
    Models (Elaborated.linked g args est).code (model.call args) := by
  have exposed : Models g.exportBody model := h.transfer g.run_export
  obtain ⟨i,o,ok⟩ := exposed
  letI := i.view
  letI := o.view
  exact ⟨i, o, Implements.call ok args⟩

theorem contract {g : Function} {model : Model g.decl.params.length} (h : Models g.body model)
    (args : Vector (Operand k) g.decl.params.length) (spec : Interface g.decl.params.length)
    (ok : spec.Conforms (a := g.input) (out := g.output) (g.body.charge 1)) :
    Models (Elaborated.contract g spec ok args).code (model.call args) := by
  let provider := g.body.charge 1
  have regular : Models (a := g.input) (b := g.output) (provider.withArgs args) (model.call args) := by
    obtain ⟨i,o,run⟩ := h.charge 1
    refine ⟨i,o,?_⟩
    intro xs x s gate
    specialize run (args.map (Operand.read xs)) x s gate
    simp only [observe, Model.call, ← run, Code.withArgs, provider]
    cases (g.body.charge 1).run (args.map (Operand.read xs)) x s gate <;> rfl
  apply regular.transfer
  intro xs x s gate
  have body : (Elaborated.contract g spec ok args).code =
      spec.link (g.body.charge 1) ok.accepts args := by unfold Elaborated.contract; split <;> rfl
  rw [body, spec.run_link]
  simp only [provider, Code.withArgs]
  cases (g.body.charge 1).run (args.map (Operand.read xs)) x s gate <;> rfl

theorem localWord {ns : List String} {v : LocalWord ns.length a} {e : Expr}
    {wide : Operand ns.length → Bool} (scalar : Scalar e)
    (built : LocalWord.compile ns a e wide = .ok v)
    {u : Elaborated (ns.length+1) a b} {model : Model (ns.length+1)}
    (h : Models u.code model) (mode : Code.ExtentBound) :
    Models (v.bind mode (e.cost + 1) u).code (localValue ns e model) := by
  obtain ⟨i,o,run⟩ := h
  refine ⟨i,o,?_⟩
  intro xs x space gate
  have length : ∀ reader, lengthAt a [] = .ok reader → reader x = (i.view.image x).data.size := by
    cases i <;> intro reader ok <;> cases ok
    rfl
  have val := Scalar.adequate (xs := xs) scalar length built
  specialize run (extend (v.read xs x) xs) x space (fun n => gate (e.cost + 1 + n))
  simp only [localValue, Model.charge, val, ← run, observe]
  unfold LocalWord.bind
  cases mode <;> cases rate : v.rate <;> simp only [Elaborated.bindRange, Elaborated.map, Code.bindPrice, Code.bindRange,
    Code.charge] <;>
    cases gate (e.cost + 1) <;> simp only [Bind.bind, Except.bind] <;>
    cases u.code.run (extend (v.read xs x) xs) x space (fun n => gate (e.cost + 1 + n)) <;> rfl

end Models
end V.Linear.ReservationSemantics.Source
