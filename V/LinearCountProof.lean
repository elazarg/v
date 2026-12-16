import V.LinearCount
import V.WordTime

namespace V.Linear

/-- Count expressions whose only owner read is the current buffer length. -/
inductive Scalar : Expr → Prop where
  | lit : Scalar (.lit n)
  | var : Scalar (.var name)
  | length : Scalar (.length "self")
  | bin : Scalar l → Scalar r → Scalar (.bin op l r)
  | min : Scalar l → Scalar r → Scalar (.min l r)
  | compare : Scalar l → Scalar r → Scalar (.compare op l r)
  | select : Scalar c → Scalar a → Scalar b → Scalar (.select c a b)

namespace Scalar

theorem fixed (h : Scalar e) : e.variableCost = false := by
  induction h <;> simp [Expr.variableCost, *]

def word (n : Nat) : Word := ⟨n % radix, Nat.mod_lt _ (by decide)⟩

theorem word_val (w : Word) : word w.val = w := Fin.ext (Nat.mod_eq_of_lt w.isLt)

/-- Natural counts survive through minima and positive literal division.
    Word operations narrow only at the places where a word is required. -/
def value (ns : List String) (xs : Vector Word ns.length) (len : Nat) : Expr → Nat
  | .lit n => n
  | .var name => (xs[ns.idxOf name]?.getD (word 0)).val
  | .length _ => len
  | .min a b => Nat.min (value ns xs len a) (value ns xs len b)
  | .bin .div a (.lit (d+1)) => value ns xs len a / (d+1)
  | .bin op a b => (op.evalWord (word (value ns xs len a)) (word (value ns xs len b))).val
  | .compare op a b => (op.evalWord (word (value ns xs len a)) (word (value ns xs len b))).val
  | .select t a b => if value ns xs len t != 0 then value ns xs len a else value ns xs len b
  | .invoke .. => 0

private theorem priced_read {a : Port} (read : Vector Word k → a.El → Word) (rate : Form k)
    (h : ∀ xs x, (read xs x).val ≤ rate.eval 0 xs) (xs : Vector Word k) (x : a.El) :
    (Count.priced read rate h).read xs x = (read xs x).val := by
  unfold Count.priced
  split <;> rfl

private theorem binary_read (op : Bin) (l r : LocalWord k a) (xs : Vector Word k) (x : a.El) :
    (Count.binary op l r).read xs x = (op.evalWord (l.read xs x) (r.read xs x)).val := by
  cases op <;> simp only [Count.binary] <;>
    repeat' first | apply priced_read | split | rfl

private theorem select_read (c l r : LocalWord k a) (xs : Vector Word k) (x : a.El) :
    (Count.select c l r).read xs x =
      if (c.read xs x).val != 0 then (l.read xs x).val else (r.read xs x).val := by
  simp only [Count.select]
  have h : (Word.select (c.read xs x) (l.read xs x) (r.read xs x)).val =
      if (c.read xs x).val != 0 then (l.read xs x).val else (r.read xs x).val := by
    unfold Word.select
    split <;> rfl
  split
  · exact h
  · split <;> exact h

variable {ns : List String} {a : Port} {wide : Operand ns.length → Bool}
  {xs : Vector Word ns.length} {x : a.El} {len : Nat}

private theorem step {v : Except String α} {f : α → Except String β} {b : β}
    (ok : (v >>= f) = .ok b) : ∃ t, v = .ok t ∧ f t = .ok b := by
  cases v with
  | error => contradiction
  | ok t => exact ⟨t,rfl,ok⟩

private theorem narrow {c : Count k a} {v : LocalWord k a} {role : String}
    (h : c.asWord role = .ok v) (args : Vector Word k) (y : a.El) :
    c.read args y = (v.read args y).val := by
  unfold Count.asWord at h
  split at h <;> cases h
  rfl

private abbrev Correct (ns : List String) (wide : Operand ns.length → Bool)
    (xs : Vector Word ns.length) (a : Port) (x : a.El) (len : Nat) (e : Expr) :=
  ∀ {c}, e.scalar (ownerContext ns a wide) = .ok c → c.read xs x = value ns xs len e

private theorem readWord {e : Expr} {c : Count ns.length a} {v : LocalWord ns.length a}
    (valid : Correct ns wide xs a x len e)
    (run : e.scalar (ownerContext ns a wide) = .ok c)
    (ok : c.asWord = .ok v) : word (value ns xs len e) = v.read xs x := by
  rw [← valid run, narrow ok, word_val]

private theorem binary_ok {op : Bin} {l r : Expr}
    (hl : Correct ns wide xs a x len l) (hr : Correct ns wide xs a x len r)
    (ordinary : ∀ d, op = .div → r ≠ .lit (d+1)) :
    Correct ns wide xs a x len (.bin op l r) := by
  intro c ok
  rw [Expr.scalar.eq_6 _ _ _ _ ordinary] at ok
  obtain ⟨a',read,ok⟩ := step ok
  obtain ⟨u,first,ok⟩ := step ok
  obtain ⟨b',read',ok⟩ := step ok
  obtain ⟨v,second,ok⟩ := step ok
  have left : a'.asWord = .ok u := by
    cases eq : (ownerContext ns a wide).asWord a' <;> rw [eq] at first
    · contradiction
    · exact eq.trans first
  rw [← Except.ok.inj ok]
  change (Count.binary op u v).read _ _ = _
  rw [binary_read, value.eq_6 _ _ _ _ _ _ ordinary, readWord hl read left, readWord hr read' second]

private theorem correct (h : Scalar e)
    (length : ∀ reader, lengthAt a [] = .ok reader → reader x = len) :
    Correct ns wide xs a x len e := by
  induction h with
  | @lit n =>
    intro c ok
    rw [Expr.scalar] at ok
    simp only [ownerContext, Word.ofNat?] at ok
    by_cases hn : n < radix <;> simp only [hn, ↓reduceDIte] at ok <;> cases ok <;> rfl
  | @var name =>
    intro c ok
    rw [Expr.scalar] at ok
    simp only [ownerContext, Operand.compile] at ok
    split at ok
    · rename_i valid
      cases ok
      simp [value, getElem?_pos, valid, Count.operand, Operand.read]
    · contradiction
  | length =>
    intro c ok
    rw [Expr.scalar] at ok
    simp only [ownerContext, beq_self_eq_true, ↓reduceIte] at ok
    obtain ⟨r,found,ok⟩ := step ok
    cases ok
    exact length r found
  | min _ _ il ir =>
    intro c ok
    rw [Expr.scalar] at ok
    obtain ⟨l,left,ok⟩ := step ok
    obtain ⟨r,right,ok⟩ := step ok
    cases ok
    rw [value, ← il left, ← ir right]; rfl
  | @bin l r op _ _ il ir =>
    intro c ok
    by_cases special : ∃ d, op = .div ∧ r = .lit (d+1)
    ·
      obtain ⟨d,rfl,rfl⟩ := special
      rw [Expr.scalar] at ok
      obtain ⟨left,run,ok⟩ := step ok
      simp only [ownerContext] at ok
      rw [value, ← il run]
      split at ok
      · rename_i one
        cases ok
        rw [eq_of_beq one, Nat.div_one]
      · cases ok; rfl
    · exact binary_ok il ir (fun d hop hr => special ⟨d,hop,hr⟩) ok
  | compare _ _ il ir =>
    intro c ok
    rw [Expr.scalar] at ok
    obtain ⟨l,left,ok⟩ := step ok
    obtain ⟨u,hu,ok⟩ := step ok
    obtain ⟨r,right,ok⟩ := step ok
    obtain ⟨v,hv,ok⟩ := step ok
    cases ok
    rw [value, readWord il left hu, readWord ir right hv]
    rfl
  | select _ _ _ ic il ir =>
    intro c ok
    rw [Expr.scalar] at ok
    obtain ⟨t,test,ok⟩ := step ok
    obtain ⟨w,hw,ok⟩ := step ok
    obtain ⟨l,left,ok⟩ := step ok
    obtain ⟨u,hu,ok⟩ := step ok
    obtain ⟨r,right,ok⟩ := step ok
    obtain ⟨v,hv,ok⟩ := step ok
    cases ok
    change (Count.select w u v).read _ _ = _
    rw [select_read, value, ← ic test, ← il left, ← ir right, narrow hw, narrow hu, narrow hv]

theorem adequate {v : LocalWord ns.length a} (h : Scalar e)
    (length : ∀ reader, lengthAt a [] = .ok reader → reader x = len)
    (compiled : LocalWord.compile ns a e wide = .ok v) :
    word (value ns xs len e) = v.read xs x := by
  obtain ⟨c,run,ok⟩ := step compiled
  rw [← correct h length run, narrow ok, word_val]

end Scalar
end V.Linear
