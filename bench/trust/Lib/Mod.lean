module

/-! A file of the module system: importers see the statements but not the proofs. -/

theorem Lib.innerGap (n : Nat) : n < n + 2 := by sorry
public theorem Lib.modGap (n : Nat) : n < n + 2 := by exact Lib.innerGap n
theorem Lib.innerFine (n : Nat) : n < n + 2 := by omega
public theorem Lib.modFine (n : Nat) : n < n + 2 := by exact Lib.innerFine n
