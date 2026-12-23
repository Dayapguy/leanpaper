theorem mainTheorem_epsilon :
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∀ A : Set ℕ, PrimitiveSet A → A ⊆ Set.Ici x → ∀ S : Finset ℕ, (S : Set ℕ) ⊆ A →
        ∑ a ∈ S, 1 / ((a : ℝ) * Real.log (a : ℝ)) ≤ 1 + ε := by
  intro ε hε
  obtain ⟨C, x₀, h⟩ := mainTheorem
  refine ⟨max x₀ (Nat.ceil (Real.exp (|C| / ε)) + 1), ?_⟩
  intro x hx A hA hAx S hS
  obtain ⟨hs, hb⟩ := h (le_trans (le_max_left _ _) hx) hA hAx
  have hx1 : Real.exp (|C| / ε) < (x : ℝ) := by
    have h1 : Nat.ceil (Real.exp (|C| / ε)) + 1 ≤ x := le_trans (le_max_right _ _) hx
    have h2 : ((Nat.ceil (Real.exp (|C| / ε)) + 1 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h1
    have h3 := Nat.le_ceil (Real.exp (|C| / ε))
    push_cast at h2
    linarith
  have hlog : |C| / ε < Real.log (x : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hx1
    rwa [Real.log_exp] at this
  have hlog0 : 0 < Real.log (x : ℝ) := lt_of_le_of_lt (by positivity) hlog
  have hC : C / Real.log (x : ℝ) ≤ ε := by
    rw [div_le_iff₀ hlog0]
    rw [div_lt_iff₀ hε] at hlog
    have := le_abs_self C
    linarith
  have hsum : ∑ a ∈ S, 1 / ((a : ℝ) * Real.log (a : ℝ)) =
      ∑ a ∈ S, A.indicator (fun k : ℕ => 1 / ((k : ℝ) * Real.log (k : ℝ))) a := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Set.indicator_of_mem (hS (Finset.mem_coe.mpr ha))]
  have hle := hs.sum_le_tsum S (fun a _ => Set.indicator_nonneg
    (fun k _ => div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg k) (Real.log_natCast_nonneg k))) a)
  rw [hsum]
  linarith
