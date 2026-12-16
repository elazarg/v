import V.Preallocate
import V.ArrayExpr

namespace V.Borrow.Cursor
open V.Borrow.Stream

/-- Only the predicate sees both heads. Once a cursor advances the loop
    body receives the chosen word and the current local frame. -/
structure Heads (k : Nat) where
  left : Word
  right : Word
  vars : Vector Word k

variable {k test : Nat}

private structure Advance (n m test : Nat) where
  item : Word
  left : Nat
  right : Nat
  cost : Nat
  left_le : left ≤ n
  right_le : right ≤ m
  progress : left + right + 1 = n + m
  paid : cost + test * probes left right ≤ test * probes n m

/-- A live comparison spends its actual charge. One probe at the full
    price covers that charge, whichever cursor advances. -/
private theorem probePaid {n m l r : Nat} (liveL : n ≠ 0) (liveR : m ≠ 0)
    (progress : l + r + 1 = n + m) (decision : Timed Bool test) :
    decision.spent + test * probes l r ≤ test * probes n m := by
  apply Nat.le_trans (Nat.add_le_add_right decision.paid _)
  rw [Nat.add_comm, ← Nat.mul_succ]
  apply Nat.mul_le_mul_left
  simp only [probes]; split <;> split <;> omega

private def takeHead (xs ys : Array Word) (prefer : Word → Word → Timed Bool test) (n m : Nat)
    (hn : n ≤ xs.size) (hm : m ≤ ys.size) (live : 0 < n + m) : Advance n m test :=
  if a : n = 0 then
    ⟨ys[ys.size-m]'(by omega), 0, m-1, 0, by omega, by omega, by omega, by simp [probes, a]⟩
  else if b : m = 0 then
    ⟨xs[xs.size-n]'(by omega), n-1, 0, 0, by omega, by omega, by omega, by simp [probes, b]⟩
  else
    let x := xs[xs.size-n]'(by omega)
    let y := ys[ys.size-m]'(by omega)
    let decision := prefer x y
    if decision.val then
      ⟨x, n-1, m, decision.spent, by omega, by omega, by omega, probePaid a b (by omega) decision⟩
    else
      ⟨y, n, m-1, decision.spent, by omega, by omega, by omega, probePaid a b (by omega) decision⟩

/-- Remaining lengths are the cursor positions measured from the end.
    Their sum decreases by one. No intermediate list or merged array is built. -/
private def walk (xs ys : Array Word) (prefer : Heads k → Timed Bool test)
    (body : Stream.Step k) (fuel n m : Nat) (hn : n ≤ xs.size) (hm : m ≤ ys.size)
    (count : n + m = fuel) (s : State k) : State k :=
  match fuel with
  | 0 => s
  | fuel+1 =>
    let a := takeHead xs ys (fun x y => prefer ⟨x, y, s.vars⟩) n m hn hm (by omega)
    walk xs ys prefer body fuel a.left a.right
      (Nat.le_trans a.left_le hn) (Nat.le_trans a.right_le hm)
      (by have := a.progress; omega)
      (body.run a.item (s.tick (1 + a.cost)))
termination_by structural fuel

private theorem safe (xs ys : Array Word) (prefer : Heads k → Timed Bool test)
    (body : Stream.Step k) (fuel n m : Nat) (hn : n ≤ xs.size) (hm : m ≤ ys.size)
    (count : n + m = fuel) (s : State k)
    (space : s.dst.data.size + body.emits * fuel ≤ s.dst.capacity) :
    let out := walk xs ys prefer body fuel n m hn hm count s
    out.dst.capacity = s.dst.capacity ∧ out.peak ≤ max s.peak s.dst.capacity ∧
    s.dst.data.size ≤ out.dst.data.size ∧
    out.dst.data.size ≤ s.dst.data.size + body.emits * fuel ∧
    out.write ≤ s.write + (1 + body.price) * fuel + test * probes n m := by
  induction fuel generalizing n m s with
  | zero =>
    rw [walk]
    exact ⟨rfl, Nat.le_max_left .., Nat.le_refl _, Nat.le_add_right .., by omega⟩
  | succ fuel ih =>
    let a := takeHead xs ys (fun x y => prefer ⟨x, y, s.vars⟩) n m hn hm (by omega)
    let mid := body.run a.item (s.tick (1 + a.cost))
    rw [Nat.mul_succ] at space
    have h := body.prepared a.item (s.tick (1 + a.cost)) (by simp only [State.tick]; omega)
    have growth := body.growth a.item (s.tick (1 + a.cost))
    change mid.dst.capacity = s.dst.capacity ∧ mid.peak ≤ max s.peak s.dst.capacity ∧
      mid.write ≤ s.write + (1 + a.cost) + body.price at h
    change s.dst.data.size ≤ mid.dst.data.size ∧ mid.dst.data.size ≤ s.dst.data.size + body.emits at growth
    have cnt : a.left + a.right = fuel := by have := a.progress; omega
    have next := ih a.left a.right (Nat.le_trans a.left_le hn) (Nat.le_trans a.right_le hm)
      cnt mid (by omega)
    have := a.paid
    rw [walk]
    dsimp only
    rw [Nat.mul_succ, Nat.mul_succ]
    obtain ⟨cap, peak, lo, hi, cost⟩ := next
    refine ⟨cap.trans h.1, Nat.le_trans peak (Nat.max_le.mpr ⟨h.2.1, ?_⟩), Nat.le_trans growth.1 lo,
      Nat.le_trans hi ?_, Nat.le_trans cost ?_⟩
    · rw [h.1]; exact Nat.le_max_right ..
    · omega
    · omega

private def left (bs : List Buffer) := (bs.headD Buffer.empty).data
private def right (bs : List Buffer) := (bs.tail.headD Buffer.empty).data

private theorem total (bs : List Buffer) :
    (left bs).size + (right bs).size ≤ Stream.size bs := by
  cases bs with
  | nil => simp [left, right, Stream.size, Buffer.empty]
  | cons b bs => cases bs <;> simp [left, right, Stream.size, Buffer.empty]

private theorem output (bs : List Buffer) (e : Nat) :
    bill [e,e] bs = e * ((left bs).size + (right bs).size) := by
  cases bs with
  | nil => simp [left, right, bill, Buffer.empty]
  | cons b bs => cases bs <;> simp [left, right, bill, Buffer.empty, Nat.mul_add]

private def estimate (base rate test : Nat) :=
  Cost.add (.lit base) (.mul (.lit (rate + test)) .param)

private theorem ceiling (base emits rate test : Nat) (positive : 1 ≤ rate)
    (b : Buffer) (inputs : List Buffer) :
    (Plan.drain base emits rate test).eval b inputs ≤
      (estimate base rate test).eval (b.data.size + Stream.size inputs) := by
    let n := (left inputs).size
    let m := (right inputs).size
    have count : n + m ≤ Stream.size inputs := total inputs
    have bound : probes n m ≤ Stream.size inputs := by unfold probes; split <;> omega
    have h := Nat.mul_le_mul_left rate count
    have j := Nat.mul_le_mul_left test bound
    have d := Nat.mul_le_mul_right b.data.size (show 1 ≤ rate + test by omega)
    change drainCost base emits rate test b.data.size b.capacity n m ≤
      base + (rate + test) * (b.data.size + Stream.size inputs)
    rw [Nat.mul_add, Nat.add_mul rate test (Stream.size inputs)]
    unfold drainCost
    split <;> omega

def make (decl : ArrayFn) (initial : Nat)
    (init : Vector Word decl.params.length → Timed (Vector Word k) initial)
    (prefer : Heads k → Timed Bool test) (body : Stream.Step k)
    (ret : Exit (Vector Word k) decl.returnsWord) : Except String StreamFn :=
  let base := initial + 2 + ret.cost
  let rate := 1 + body.price
  let shape := Plan.drain base body.emits rate test
  Stream.publish decl (estimate base rate test) shape
    (ceiling base body.emits rate test (Nat.le_add_right ..))
    [body.emits,body.emits] 0 none (some (initial + 2))
    fun b inputs args space grant covered => by
      rw [output]
      let xs := left inputs
      let ys := right inputs
      let count := xs.size + ys.size
      let budget := rate * count + test * probes xs.size ys.size + ret.cost
      refine preallocateFrame b space (body.emits * count) (init args) budget grant ?_
        (fun vars dst _ room => ?_)
      · change base + copyCharge b (body.emits * count) + rate * count +
          test * probes xs.size ys.size ≤ grant at covered
        unfold budget base at *
        omega
      · let s : State k := ⟨vars, dst, dst.capacity, 0, 0⟩
        let out := walk xs ys prefer body count xs.size ys.size
          (Nat.le_refl _) (Nat.le_refl _) rfl s
        obtain ⟨cap, _, lo, hi, work⟩ := safe xs ys prefer body count xs.size ys.size
          (Nat.le_refl _) (Nat.le_refl _) rfl s room
        let result := ret.run out.vars
        exact ⟨result.val, out.dst, out.write + result.spent, 0, cap, ⟨lo, hi⟩,
          Nat.add_le_add (by simpa only [s, Nat.zero_add] using work) result.paid⟩

/-- The frame stays fixed during the writes. Only the destination and
    offset change, so no field can observe the value of an earlier store. -/
def writeFields (vars : Vector Word k) (b : Buffer) (i : Nat) :
    (fields : List (Formula (Vector Word k))) → i + fields.length ≤ b.data.size → Buffer
  | [], _ => b
  | field :: rest, h =>
    let next := b.write i (field.read vars) (by simp at h; omega)
    writeFields vars next (i+1) rest (by simp at h; simp [next, Buffer.write]; omega)

/-- Only the indicated range changes. The lists describe the result in
    the proof, while execution uses a single indexed store per field. -/
theorem writeFields_spec (vars : Vector Word k) (b : Buffer) (i : Nat)
    (fields : List (Formula (Vector Word k))) (h : i + fields.length ≤ b.data.size) :
    let out := writeFields vars b i fields h
    out.capacity = b.capacity ∧ out.data.size = b.data.size ∧
      out.data.toList = b.data.toList.take i ++ fields.map (·.read vars) ++
        b.data.toList.drop (i + fields.length) := by
  induction fields generalizing i b with
  | nil => simp [writeFields]
  | cons field rest ih =>
    rw [writeFields]
    obtain ⟨cap, len, data⟩ := ih (b.write i (field.read vars) (by simp at h; omega))
      (i+1) (by simp at h; simp [Buffer.write]; omega)
    refine ⟨cap, by simpa [Buffer.write] using len, data.trans ?_⟩
    simp only [Buffer.write, Array.toList_set, List.map_cons, List.length_cons]
    rw [List.take_succ_eq_append_getElem (by simp at h; simp; omega), List.getElem_set_self,
        List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (by omega),
        show i+1+rest.length = i+(rest.length+1) by omega]
    simp [List.append_assoc]

/-- Check the initialized length before starting either cursor. A read-only
    walk needs no destination storage. Only the final frame is published. -/
def commit (decl : ArrayFn) (void : decl.returnsWord = false) (initial : Nat)
    (init : Vector Word decl.params.length → Timed (Vector Word k) initial)
    (prefer : Heads k → Timed Bool test) (body : Stream.Step k)
    (fields : List (Formula (Vector Word k))) : Except String StreamFn := do
  if empty : fields.isEmpty then throw "commit requires at least one field"
  else if silent : body.emits = 0 then
    let stores := (fields.map (fun f => f.cost + 1)).sum
    let base := initial + 2 + stores
    let rate := 1 + body.price
    let shape := Plan.requireLength fields.length 2 (.drain base 0 rate test)
    have bound (b : Buffer) (inputs : List Buffer) :
        shape.eval b inputs ≤ (estimate base rate test).eval (b.data.size + Stream.size inputs) := by
      by_cases room : fields.length ≤ b.data.size
      · simp only [shape, Plan.eval, Nat.not_lt.mpr room, ↓reduceIte]
        exact ceiling base 0 rate test (Nat.le_add_right ..) b inputs
      · simp only [shape, Plan.eval, Nat.lt_of_not_ge room, ↓reduceIte]
        change 2 ≤ initial + 2 + stores + _
        omega
    let pub ← publishPlan decl (estimate base rate test) shape bound
    let checked (b : Buffer) (inputs : List Buffer) (args : Vector Word decl.params.length)
        (space : Nat) : {out : StreamOut b space (pub.plan.eval b inputs args.toList) 0 0
          decl.returnsWord // CommitEffect out fields.length} := by
      let grant := pub.plan.eval b inputs args.toList
      have covered : shape.eval b inputs args.toList ≤ grant := pub.grant b inputs args.toList
      let xs := left inputs
      let ys := right inputs
      let count := xs.size + ys.size
      by_cases room : fields.length ≤ b.data.size
      · simp only [shape, Plan.eval, Nat.not_lt.mpr room, ↓reduceIte] at covered
        change drainCost base 0 rate test b.data.size b.capacity xs.size ys.size ≤ grant at covered
        simp only [drainCost, Nat.zero_mul, Nat.add_zero, Nat.not_lt.mpr b.fits, ↓reduceIte] at covered
        let frame := init args
        let s : State k := ⟨frame.val, Buffer.empty, 0, 0, 0⟩
        let out := walk xs ys prefer body count xs.size ys.size
          (Nat.le_refl _) (Nat.le_refl _) rfl s
        obtain ⟨_, _, _, _, work⟩ := safe xs ys prefer body count xs.size ys.size
          (Nat.le_refl _) (Nat.le_refl _) rfl s (by simp [silent, s, Buffer.empty])
        let after := writeFields out.vars b 0 fields (by simpa using room)
        obtain ⟨cap, len, data⟩ := writeFields_spec out.vars b 0 fields (by simpa using room)
        have suffix : after.data.toList.drop fields.length = b.data.toList.drop fields.length := by
          rw [data]
          simp only [List.take_zero, List.nil_append, Nat.zero_add]
          simpa only [List.length_map] using
            (List.drop_left (l₁ := fields.map (·.read out.vars)) (l₂ := b.data.toList.drop fields.length))
        exact ⟨⟨.ok (void.symm ▸ Result.done), after, frame.spent + 2 + stores + out.write, 0,
          by change out.write ≤ 0 + rate * (xs.size + ys.size) + test * probes xs.size ys.size at work
             have paid := frame.paid
             unfold base at covered
             omega,
          by rw [cap]; omega, by rw [len]; simp, 0, by simp [Completion.isFull]⟩,
          ⟨by simp [Completion.isFull, room], by simp [Completion.isFull], cap, len, rfl, suffix⟩⟩
      · exact ⟨⟨.full, b, 2, 0,
          by simpa only [shape, Plan.eval, Nat.lt_of_not_ge room, ↓reduceIte] using covered, by omega, by simp, 0,
          by simp⟩, ⟨iff_of_true rfl (Nat.lt_of_not_ge room), fun _ => rfl, rfl, rfl, rfl, rfl⟩⟩
    return {
      decl, bound := pub.bound, plan := pub.plan, emits := [], markers := 0, limit := none, depth := 0
      ceiling := pub.ceiling
      run b inputs args space := (checked b inputs args space).val
      refusal := .short
      commit := some ⟨fields.length, by simpa [List.length_pos_iff] using empty,
        fun b inputs args space => (checked b inputs args space).property⟩
    }
  else throw "a cursor with commit cannot emit"

end V.Borrow.Cursor
