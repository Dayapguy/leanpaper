/-- An unproved lemma in another file. -/
theorem Lib.gap (n : Nat) : n < n + 1 := by sorry

theorem Lib.fine (n : Nat) : n < n + 1 := Nat.lt_succ_self n

axiom Lib.magic : ∀ n : Nat, n = n + 0
