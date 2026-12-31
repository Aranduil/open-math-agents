import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Filter Real in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro A hA
  obtain ⟨x0, hx0⟩ := eventually_atTop.1 ((Chebyshev.eventually_primeCounting_le (ε := 1)
    one_pos).and ((tendsto_log_atTop.eventually_ge_atTop (A * (log 4 + 1))).and
      (eventually_ge_atTop (2 : ℝ))))
  refine ⟨⌈x0⌉₊, fun X hX => ?_⟩
  obtain ⟨hpi, hlog, h2⟩ := hx0 X ((Nat.le_ceil x0).trans (by exact_mod_cast hX))
  have hl : 0 < log X := log_pos (by linarith)
  rw [Nat.floor_natCast, le_div_iff₀ hl] at hpi
  have hc : (((Finset.range X).filter Nat.Prime).card : ℝ) ≤ Nat.primeCounting X := by
    rw [← Nat.count_eq_card_filter_range]
    exact_mod_cast Nat.count_monotone _ X.le_succ
  have hA0 : (0 : ℝ) ≤ A := A.cast_nonneg
  have : (A * ((Finset.range X).filter Nat.Prime).card : ℝ) ≤ X := le_of_mul_le_mul_right (by
    linarith [mul_le_mul_of_nonneg_left hpi hA0, mul_le_mul_of_nonneg_right hlog X.cast_nonneg,
      mul_le_mul_of_nonneg_left hc (mul_nonneg hA0 hl.le)]) hl
  exact_mod_cast this
