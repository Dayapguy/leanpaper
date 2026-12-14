namespace Examples

/-- The sum `0 + 1 + ... + n`. -/
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

/-- Gauss: twice the sum of the first `n` numbers is `n * (n + 1)`. -/
theorem two_mul_sumTo (n : Nat) : 2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo]
    rw [Nat.mul_add, ih]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

/-- A square has the same parity as the number. -/
theorem sq_mod_two (n : Nat) : n * n % 2 = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · simp [Nat.mul_mod, h]
  · simp [Nat.mul_mod, h]

/-- Above every even number there is a larger even number. -/
theorem exists_larger_even (n : Nat) (h : n % 2 = 0) : ∃ m, m % 2 = 0 ∧ n < m := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  refine ⟨2 * (k + 1), ?_, ?_⟩
  · omega
  · omega

/-- If `a² < b²` then `a < b`. -/
theorem lt_of_mul_self_lt (a b : Nat) (h : a * a < b * b) : a < b := by
  apply Nat.lt_of_not_le
  intro hba
  have hb : 0 < b * b := by omega
  have hsq : b * b ≤ a * a := Nat.mul_le_mul hba hba
  omega

end Examples

/-- An unused hypothesis. -/
theorem Examples.extra (n : Nat) (h : 0 < n) (h2 : n < 100) : n * 1 = n := by
  omega
