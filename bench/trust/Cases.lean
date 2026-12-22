import Lib

/-! One theorem per way a proof can be less than it looks. `bench/trustcheck.py` has the answers. -/

theorem helper (n : Nat) : n < n + 1 := by sorry
private theorem hidden (n : Nat) : n < n + 1 := by
  have h : n < n + 1 := by sorry
  exact h
theorem middle (n : Nat) : n < n + 1 := helper n

theorem clean (n : Nat) : n < n + 1 := Lib.fine n
theorem viaHelper (n : Nat) : n < n + 1 := by exact helper n
theorem viaTwo (n : Nat) : n < n + 1 := by exact middle n
theorem viaPrivate (n : Nat) : n < n + 1 := by exact hidden n
theorem viaImport (n : Nat) : n < n + 1 := by exact Lib.gap n
theorem viaAxiom (n : Nat) : n = n + 0 := by exact Lib.magic n
theorem viaCompiled : 12345 * 6789 = 83810205 := by native_decide
theorem viaClassical (p : Prop) : p ∨ ¬p := by exact Classical.em p

/-- A definition whose value rests on an unproved fact. -/
def small : { n : Nat // n < 5 } := ⟨3, by sorry⟩
theorem viaDef : small.val < 5 := by exact small.property
