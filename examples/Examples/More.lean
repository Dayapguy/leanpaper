import Examples.Basic

namespace Examples

/-- Doubling preserves `≤`, as a chain of (in)equalities. -/
theorem calc_example (a b : Nat) (h : a ≤ b) : a + a ≤ 2 * b := by
  calc a + a = 2 * a := by omega
    _ ≤ 2 * b := Nat.mul_le_mul_left 2 h

/-- Rewriting only one side of the goal. -/
theorem conv_example (a b : Nat) : a + b + 0 = b + a := by
  conv =>
    lhs
    rw [Nat.add_zero]
  exact Nat.add_comm a b

/-- A term-mode proof whose two side conditions are proved by tactics. -/
theorem exists_gt_even (n : Nat) : ∃ m, n < m ∧ m % 2 = 0 :=
  ⟨2 * n + 2, by omega, by omega⟩

/-- A term-mode proof that applies one lemma. -/
theorem le_double (n : Nat) : n ≤ n + n := Nat.le_add_right n n

/-- Pattern matching with a recursive call: an induction in disguise. -/
theorem sumTo_le : ∀ n : Nat, sumTo n ≤ n * n
  | 0 => Nat.le_refl 0
  | k + 1 => by
      have ih := sumTo_le k
      simp only [sumTo]
      have hsq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
      omega

/-- A square is 0 or 1 modulo 3: three cases with the same argument. -/
theorem sq_mod_three (n : Nat) : n * n % 3 = 0 ∨ n * n % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [Nat.mul_mod, h]

/-- Substituting each allowed value. -/
theorem small_cases (n : Nat) (h : n = 1 ∨ n = 2 ∨ n = 3) : n * n < 10 := by
  rcases h with rfl | rfl | rfl
  · decide
  · decide
  · decide

/-- Subtracting and adding back never goes below the start. In ℕ, `a - b`
is `0` when `b > a`, so this is not the identity `a - b + b = a`. -/
theorem sub_add_ge (a b : Nat) : a - b + b ≥ a := by
  omega

end Examples
