theorem erdos_unit_distance_factor :
    ∀ C : ℝ, 0 < C → ∀ K : ℝ, 0 < K → ∀ N : ℕ,
      ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
        K * (n : ℝ) ^ (1 + C / Real.log (Real.log n)) < (unitDist P : ℝ) := by
  intro C hC K hK N
  obtain ⟨n, P, hn, hP, h⟩ := erdos_unit_distance_uniform_constant_false (C + max (Real.log K) 0)
    (by positivity) (max N 16)
  refine ⟨n, P, le_trans (le_max_left _ _) hn, hP, lt_of_le_of_lt ?_ h⟩
  have h16 : (16 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hn0 : (0 : ℝ) < n := by linarith
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hL : 1 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt hn0]; linarith
  have hLL : 0 < Real.log (Real.log n) := Real.log_pos hL
  have hle : Real.log (Real.log n) ≤ Real.log n := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.log n by linarith)
    linarith
  have hK' : K ≤ (n : ℝ) ^ (max (Real.log K) 0 / Real.log (Real.log n)) := by
    rw [Real.rpow_def_of_pos hn0]
    rw [← Real.log_le_iff_le_exp hK]
    have h1 : max (Real.log K) 0 * 1 ≤ max (Real.log K) 0 * (Real.log n / Real.log (Real.log n)) := by
      apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
      rwa [one_le_div hLL]
    have h2 : Real.log n * (max (Real.log K) 0 / Real.log (Real.log n)) =
        max (Real.log K) 0 * (Real.log n / Real.log (Real.log n)) := by ring
    rw [h2]
    linarith [le_max_left (Real.log K) 0]
  calc K * (n : ℝ) ^ (1 + C / Real.log (Real.log n))
      ≤ (n : ℝ) ^ (max (Real.log K) 0 / Real.log (Real.log n)) * (n : ℝ) ^ (1 + C / Real.log (Real.log n)) := by
        gcongr
    _ = (n : ℝ) ^ (1 + (C + max (Real.log K) 0) / Real.log (Real.log n)) := by
        rw [← Real.rpow_add hn0]; congr 1; ring
