/-! A package `trust` depends on, standing for a library that is not Mathlib. -/

theorem Other.below (n : Nat) : n < n + 1 := Nat.lt_succ_self n
/-- Sound, by way of a lemma of its own. -/
theorem Other.fine (n : Nat) : n < n + 1 := Other.below n
theorem Other.deepGap (n : Nat) : n < n + 1 := by sorry
/-- Rests on a gap inside its own package. -/
theorem Other.gap (n : Nat) : n < n + 1 := Other.deepGap n
