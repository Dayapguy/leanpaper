import Other

theorem Lib.ownExt (n : Nat) : n < n + 1 := Other.fine n
theorem Lib.viaPackage (n : Nat) : n < n + 1 := by exact Lib.ownExt n
theorem Lib.viaPackageGap (n : Nat) : n < n + 1 := by exact Other.gap n
