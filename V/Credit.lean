import Std

namespace V.Owned

/-- The liquid credits crossing a computation's boundary. The caller must
    supply `need` before seeing `give`. A refund can exceed the grant when
    the computation releases credit held by an input owner. Held credit and
    private savings cannot fund a continuation through this interface. -/
structure Credit where
  need : Nat
  give : Nat

namespace Credit

def step : Credit := ⟨1, 0⟩

/-- Pull a continuation's gate back through a completed computation. -/
def request (x : Credit) (next : Nat) : Nat := x.need + (next - x.give)

/-- A gate admitting the combined request admits every prefix and
    every continuation request after the immediate refund. -/
theorem split_gate (x : Credit) {next : Nat} {gate : Nat → Except String Unit}
    (h : ∀ n, n ≤ x.request next → gate n = .ok ()) :
    (∀ n, n ≤ x.need → gate n = .ok ()) ∧
    (∀ n, n ≤ next → gate (x.request n) = .ok ()) :=
  ⟨fun n le => h n (Nat.le_trans le (Nat.le_add_right _ _)),
    fun _ le => h _ (Nat.add_le_add_left (Nat.sub_le_sub_right le _) _)⟩

/-- The guaranteed liquid balance after a funded computation. -/
def remaining (x : Credit) (fuel : Nat) : Nat := fuel - x.need + x.give

/-- The intermediate refund is either reused or passed back to the caller. -/
def seq (x y : Credit) : Credit :=
  ⟨x.request y.need, y.give + (x.give - y.need)⟩

theorem remaining_balance (x : Credit) {fuel : Nat} (h : x.need ≤ fuel) :
    x.remaining fuel + x.need = fuel + x.give := by
  unfold remaining
  omega

/-- Checking the combined gate is equivalent to funding the first grant,
    then checking the next one against the actual remaining balance. -/
theorem request_le (x : Credit) {next fuel : Nat} :
    x.request next ≤ fuel ↔ x.need ≤ fuel ∧ next ≤ x.remaining fuel := by
  unfold request remaining
  omega

theorem seq_balance (x y : Credit) :
    (x.seq y).need + x.give + y.give = x.need + y.need + (x.seq y).give := by
  simp only [seq, request]
  omega

theorem remaining_seq (x y : Credit) {fuel : Nat} (h : (x.seq y).need ≤ fuel) :
    (x.seq y).remaining fuel = y.remaining (x.remaining fuel) := by
  have ⟨hx, hy⟩ := x.request_le.mp h
  have := x.remaining_balance hx
  have := y.remaining_balance hy
  have := (x.seq y).remaining_balance h
  have := x.seq_balance y
  omega

/-- Regrouping a sequence leaves both its up-front requirement and its
    guaranteed refund unchanged. This includes transfers that release
    more credit than they take. -/
theorem seq_assoc (x y z : Credit) : (x.seq y).seq z = x.seq (y.seq z) := by
  have need : ((x.seq y).seq z).need = (x.seq (y.seq z)).need := by
    refine Nat.le_antisymm ?_ ?_
    · obtain ⟨hx, hyz⟩ := x.request_le.mp (Nat.le_refl (x.seq (y.seq z)).need)
      obtain ⟨hy, hz⟩ := y.request_le.mp hyz
      have hxy := x.request_le.mpr ⟨hx, hy⟩
      exact (x.seq y).request_le.mpr ⟨hxy, by rwa [x.remaining_seq y hxy]⟩
    · obtain ⟨hxy, hz⟩ := (x.seq y).request_le.mp (Nat.le_refl ((x.seq y).seq z).need)
      obtain ⟨hx, hy⟩ := x.request_le.mp hxy
      rw [x.remaining_seq y hxy] at hz
      exact x.request_le.mpr ⟨hx, y.request_le.mpr ⟨hy, hz⟩⟩
  have give : ((x.seq y).seq z).give = (x.seq (y.seq z)).give := by
    have := x.seq_balance y
    have := y.seq_balance z
    have := (x.seq y).seq_balance z
    have := x.seq_balance (y.seq z)
    omega
  exact Credit.mk.injEq .. |>.mpr ⟨need, give⟩

/-- An abstract grant bounds entry demand. A debit bounds the portion of
    that grant still unavailable at return, so it shifts the next grant. -/
theorem seq_bounds (x y : Credit) {g d h e : Nat}
    (gx : x.need ≤ g) (dx : x.need ≤ x.give + d)
    (gy : y.need ≤ h) (dy : y.need ≤ y.give + e) :
    (x.seq y).need ≤ max g (d + h) ∧ (x.seq y).need ≤ (x.seq y).give + (d + e) := by
  constructor
  · apply x.request_le.mpr
    unfold remaining
    omega
  · have := x.seq_balance y
    omega

end Credit
end V.Owned
