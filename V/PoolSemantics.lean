import V.Pool

namespace V.Pool.Scenario

/-- Extensional holdings ignore the order of the implementation's list. -/
abbrev Holdings := String → Asset → Prop

def holdings (s : Store) : Holdings := fun n a => (n,a) ∈ s.live

def install (m : Holdings) (name : String) (asset : Asset) : Holdings :=
  fun n a => (n = name ∧ a = asset) ∨ m n a

def remove (m : Holdings) (name : String) : Holdings :=
  fun n a => n ≠ name ∧ m n a

/-- A request before admission. Storage totals are absolute, so a move
    does not have to know the representation of the asset being moved. -/
structure Request where
  live : Holdings
  cells : Nat
  slots : Nat
  draw : Nat := 0
  release : Nat := 0
  burn : Nat := 0
  need : Nat := 0
  give : Nat := 0
  work : Nat := 0
  scratch : Nat := 0
  frames : Nat := 0

def Request.allowed (r : Request) (host free cells slots frames : Nat) : Prop :=
  r.draw ≤ host ∧ r.need ≤ free ∧ r.cells + r.scratch ≤ cells ∧
    r.slots ≤ slots ∧ r.frames ≤ frames

def appendCost (b : Buffer) := if b.data.size = b.capacity then 1 + b.data.size + 1 else 1

/-- Direct rules on source operations. No reference to quote, admission,
    store removal, private credits or proof-carrying transfers. -/
inductive Requests (m : Holdings) (c j : Nat) : Op → Request → Prop where
  | draw : Requests m c j (.draw n) {live := m, cells := c, slots := j, draw := n, give := n}
  | release : Requests m c j (.release n) {live := m, cells := c, slots := j, release := n, need := n}
  | burn : Requests m c j (.burn n) {live := m, cells := c, slots := j, burn := n, need := n}
  | array (fresh : ∀ a, ¬m name a) :
      Requests m c j (.array name)
        { live := install m name (.buffer .empty), cells := 1 + c, slots := j, need := 1, work := 1 }
  | drop (owns : m name (.buffer b)) :
      Requests m c j (.drop name)
        { live := remove m name, cells := c - (1 + b.capacity), slots := j, need := 1, work := 1 }
  | push (owns : m name (.buffer b)) (w : Word) (out : Buffer)
      (contents : out.data = b.data.push w)
      (allocation : out.capacity = if b.data.size = b.capacity then max 1 (2*b.capacity) else b.capacity) :
      Requests m c j (.push name (.lit w.val)) {
        live := install (remove m name) name (.buffer out)
        cells := 1 + out.capacity + (c - (1 + b.capacity)), slots := j, need := appendCost b, work := appendCost b
        scratch := if b.data.size = b.capacity then b.capacity else 0 }
  | move (owns : m src x) (fresh : ∀ a, ¬m dst a) :
      Requests m c j (.move src dst)
        { live := install (remove m src) dst x, cells := c, slots := j, need := 1, work := 1 }

def project {s : Store} (t : Transfer s) : Request :=
  ⟨holdings t.after, t.after.cells, t.after.slots, t.draw, t.release, t.burn,
    t.need, t.give, t.work, t.scratch, t.frames⟩

theorem admission {p : Pool} (s : State p) (t : Transfer s.store) :
    (∃ next, s.admit t = .ok next) ↔
      (project t).allowed s.host s.free p.cells p.slots p.frames := by
  rw [State.admit_iff]
  simp only [project, Request.allowed]
  have := s.conserved
  omega

private theorem absent {s : Store} {name : String} (h : s.Fresh name) :
    ∀ a, ¬holdings s name a :=
  fun a mem => h (List.mem_map.mpr ⟨(name,a), mem, rfl⟩)

private theorem put (s : Store) (name : String) (a : Asset) (h : s.Fresh name) :
    holdings (s.put name a h) = install (holdings s) name a := by
  funext n x
  simp [holdings, Store.put, install]

private theorem taken {s : Store} {src : String} (t : Store.Taken s src) :
    holdings s = install (holdings t.rest) src t.asset := by
  funext n x
  simp [holdings, t.split.mem_iff, install]

private theorem rest {s : Store} {src : String} (t : Store.Taken s src) :
    holdings t.rest = remove (holdings s) src := by
  rw [taken t]
  funext n x
  by_cases h : n = src
  · subst n
    simp [remove, absent t.gone x]
  · simp [remove, install, h]

private theorem payload {s : Store} {name : String} {x : Asset} (t : Store.Taken s name)
    (h : holdings s name x) : t.asset = x := by
  rw [taken t] at h
  exact ((h.resolve_right (absent t.gone x)).2).symm

private theorem sizes {s : Store} {name : String} {b : Buffer} (t : Store.Taken s name)
    (h : t.asset = .buffer b) :
    s.cells - (1 + b.capacity) = t.rest.cells ∧ s.slots = t.rest.slots := by
  simp [Store.cells, Store.slots, t.total_eq, h, Asset.cells, Asset.slots]

/-- Successful resolution of a basic pool operation implements the
    source rule. Admission can then be checked on the model request. -/
theorem quote_adequate (env : List Entry) (s : Store) (op : Op)
    (table : Borrow.Table) (space : Nat) (gate : Nat → Nat → Except String Unit)
    {t : Transfer s} (q : quote env s op table space gate = .ok t)
    (basic : match op with
      | .draw _ | .release _ | .burn _ | .array _ | .move .. => True
      | .drop n => ∃ b, holdings s n (.buffer b)
      | .push n e => ∃ (b : Buffer) (w : Word), holdings s n (.buffer b) ∧ e = .lit w.val
      | _ => False) :
    Requests (holdings s) s.cells s.slots op (project t) := by
  cases op <;> try contradiction
  case draw => cases q; exact .draw
  case release => cases q; exact .release
  case burn n =>
    cases q
    change Requests _ _ _ _ { live := holdings s, cells := s.cells, slots := s.slots, burn := n, need := 0+n }
    rw [Nat.zero_add]
    exact .burn
  case array name =>
    simp only [quote] at q
    split at q
    · rename_i h
      cases q
      change Requests _ _ _ _ {
        live := holdings (s.put name (.buffer .empty) h),
        cells := 1 + s.cells, slots := 0 + s.slots, need := 1, work := 1}
      rw [put, Nat.zero_add]
      exact .array (absent h)
    · contradiction
  case drop name =>
    obtain ⟨b, hb⟩ := basic
    cases ht : s.take name with
    | error => simp [quote, ht, Bind.bind, Except.bind] at q
    | ok u =>
      have hu := payload u hb
      simp only [quote, ht, Bind.bind, Except.bind] at q
      obtain ⟨a, r, fresh, perm⟩ := u
      change a = _ at hu
      subst a
      cases q
      have h := Requests.drop (c := s.cells) (j := s.slots) hb
      let u : Store.Taken s name := ⟨.buffer b, r, fresh, perm⟩
      rw [← rest u, (sizes u rfl).1, (sizes u rfl).2] at h
      rw [(sizes u rfl).2]
      exact h
  case push name e =>
    obtain ⟨b, w, hb, rfl⟩ := basic
    have read : Expr.readOperand s (.lit w.val) false = .ok (.full w.val 0) := rfl
    have lit : Borrow.wordLiteral w.val = .ok w := by
      simp [Borrow.wordLiteral, Word.ofNat?, w.isLt]
    cases hg : gate 0 0 with
    | error => simp [quote, Expr.readCost, hg, Bind.bind, Except.bind] at q
    | ok =>
      cases ht : s.take name with
      | error => simp [quote, Expr.readCost, hg, read, ht, Bind.bind, Except.bind] at q
      | ok u =>
        have hu := payload u hb
        obtain ⟨a, r, fresh, perm⟩ := u
        change a = _ at hu
        subst a
        let u : Store.Taken s name := ⟨.buffer b, r, fresh, perm⟩
        simp only [quote, Expr.readCost, hg, read, ht, Bind.bind, Except.bind, Timed.full, lit] at q
        cases q
        have h := Requests.push (c := s.cells) (j := s.slots) hb w (b.push w).after
          (Buffer.push_data ..) (by unfold Buffer.push; split <;> simp)
        rw [← rest u, (sizes u rfl).1, (sizes u rfl).2, ← put r name _ fresh] at h
        change Requests _ _ _ _ {
          live := holdings (r.put name (.buffer (b.push w).after) fresh)
          cells := 1 + (b.push w).after.capacity + r.cells, slots := 0 + r.slots
          need := 0 + (b.push w).work, work := 0 + (b.push w).work, scratch := (b.push w).scratch }
        have cost : (b.push w).work = appendCost b := by
          unfold Buffer.push appendCost
          split <;> simp_all only [↓reduceIte]
        have scratch : (b.push w).scratch = if b.data.size = b.capacity then b.capacity else 0 := by
          unfold Buffer.push
          split <;> simp_all only [↓reduceIte]
        rw [(sizes u rfl).2, Nat.zero_add, Nat.zero_add, cost, scratch]
        exact h
  case move src dst =>
    cases ht : s.take src with
    | error => simp [quote, ht, Bind.bind, Except.bind] at q
    | ok u =>
      simp only [quote, ht, Bind.bind, Except.bind] at q
      split at q
      · rename_i fresh
        split at q
        · contradiction
        · rename_i ne
          cases q
          change Requests _ _ _ _ {
            live := holdings (u.rest.put dst u.asset fresh),
            cells := u.asset.cells + u.rest.cells, slots := u.asset.slots + u.rest.slots,
            need := 1, work := 1}
          rw [put, rest, Store.cells, Store.slots, u.total_eq, u.total_eq]
          apply Requests.move
          · rw [taken u]
            exact .inl ⟨rfl, rfl⟩
          · rw [taken u]
            intro a
            simp [install, Ne.symm ne, absent fresh a]
      · contradiction

/-- A source ledger has no transfer objects, evaluator or audit log. -/
structure Ledger where
  live : Holdings
  cells : Nat
  slots : Nat
  host : Nat
  free : Nat
  work : Nat
  burned : Nat

def Ledger.settle (l : Ledger) (r : Request) : Ledger :=
  ⟨r.live, r.cells, r.slots, l.host - r.draw + r.release,
    l.free - r.need + r.give, l.work + r.work, l.burned + r.burn⟩

inductive Runs (cells slots frames : Nat) : Ledger → List Op → Ledger → Prop where
  | done : Runs cells slots frames l [] l
  | step {l : Ledger} (rule : Requests l.live l.cells l.slots op r)
      (funded : r.allowed l.host l.free cells slots frames)
      (rest : Runs cells slots frames (l.settle r) ops last) :
      Runs cells slots frames l (op :: ops) last

private def Buffers (m : Holdings) := ∀ name a, m name a → ∃ b, a = .buffer b

private theorem buffers_preserved {m : Holdings} {c j op r} (h : Buffers m)
    (rule : Requests m c j op r) : Buffers r.live := by
  cases rule <;> try exact h
  all_goals
    simp only [Buffers, install, remove] at *
    grind

variable {p : Pool}

private def ledger (s : State p) : Ledger :=
  ⟨holdings s.store, s.store.cells, s.store.slots, s.host, s.free, s.work, s.burned⟩

private theorem request {plan : Plan p} {env : List Entry} {op : Op}
    {t : Transfer plan.state.store} (basic : Basic op) (h : Buffers (holdings plan.state.store))
    (q : quote env plan.state.store op plan.functions
      (p.cells - plan.state.store.cells) plan.state.preflightCall = .ok t) :
    Requests (ledger plan.state).live (ledger plan.state).cells (ledger plan.state).slots
      op (project t) := by
  apply quote_adequate _ _ _ _ _ _ q
  have fromTake (name : String) (u : Store.Taken plan.state.store name) :
      ∃ b, holdings plan.state.store name (.buffer b) := by
    have ha : holdings plan.state.store name u.asset := by
      rw [taken u]; exact .inl ⟨rfl,rfl⟩
    obtain ⟨b,hb⟩ := h _ _ ha
    exact ⟨b, hb ▸ ha⟩
  cases basic <;> try trivial
  case drop name =>
    cases ht : plan.state.store.take name with
    | ok u => exact fromTake name u
    | error => simp [quote, ht, Bind.bind, Except.bind] at q
  case push name w =>
    cases ht : plan.state.store.take name with
    | ok u =>
      obtain ⟨b,hb⟩ := fromTake name u
      exact ⟨b,w,hb,rfl⟩
    | error =>
      have read : Expr.readOperand plan.state.store (.lit w.val) false = .ok (.full w.val 0) := rfl
      cases hg : plan.state.preflightCall 0 0 <;>
        simp [quote, Expr.readCost, hg, read, ht, Bind.bind, Except.bind] at q

private theorem run {env : List Entry} {plan last : Plan p} {ops : List Op}
    (ok : Admitted env plan ops last) (basic : ∀ op ∈ ops, Basic op)
    (h : Buffers (holdings plan.state.store)) :
    Runs p.cells p.slots p.frames (ledger plan.state) ops (ledger last.state) := by
  induction ok with
  | done => exact .done
  | @step next ops last plan op ok _ ih =>
    have hb := basic op List.mem_cons_self
    obtain ⟨t,q,a,admit,eq,store,host,burn⟩ := Plan.append_basic hb ok
    have rule := request (plan := plan) hb h q
    have funded := (admission plan.state t).mp ⟨a,admit⟩
    have stage : (ledger plan.state).settle (project t) = ledger next.state := by
      have free : plan.state.free - t.need + t.give = next.state.free := by
        rw [eq]
        have := a.property.2.2.1
        have := a.property.2.2.2.1
        omega
      simp only [Ledger.settle, ledger, project, store, host, burn, free]
      rw [eq, a.property.1]
    refine .step rule funded ?_
    rw [stage]
    apply ih (fun u hu => basic u (List.mem_cons_of_mem _ hu))
    rw [store]
    exact buffers_preserved h rule

/-- From the actual source check, recover a funded model derivation for
    every operation, with the same final ledger and an empty live set.
    Only the syntax is restricted. No successful quotes, intermediate
    stores, ownership witnesses or allocation decisions are assumed. -/
theorem check_adequate {env : List Entry} {report : String}
    (checked : check env p = .ok report) (basic : ∀ op ∈ p.body, Basic op) :
    ∃ last, Runs p.cells p.slots p.frames ⟨fun _ _ => False, 0, 0, p.steps, 0, 0, 0⟩ p.body last ∧
      (∀ n a, ¬last.live n a) ∧ last.cells = 0 ∧ last.slots = 0 ∧
      last.host + last.free + last.work + last.burned = p.steps := by
  obtain ⟨plan, ⟨table, _, admitted⟩, closed, _⟩ := check_sound checked
  have deriv := run admitted basic (by simp [start, initial, Buffers, holdings, Store.empty])
  have empty : ledger (start p table).state =
      ⟨fun _ _ => False, 0, 0, p.steps, 0, 0, 0⟩ := by
    simp [ledger, start, initial, Store.empty, Store.cells, Store.slots, Store.total]
    funext n a
    simp [holdings]
  rw [empty] at deriv
  refine ⟨_, deriv, ?_⟩
  have total := plan.state.conserved
  simp [ledger, holdings, Store.cells, Store.slots, Store.held, Store.total, closed] at total ⊢
  exact total

end V.Pool.Scenario
