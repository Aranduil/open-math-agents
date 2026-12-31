import OMAStatements.S_mse_4655227

-- Problem: mse-4655227: regular tetrahedra cannot fill an edge by whole dihedral angles)
-- Verified locally (Lean 4.19.0 + Mathlib v4.19.0) in ExperimentEML
-- experiments/lefttosolve/LTSLocal.lean; the LTS checker is the arbiter.

theorem OMA.solution : type_of% @OMA.S_mse_4655227.main := by
  have hpi := Real.pi_pos
  have h1 : Real.pi/3 < Real.arccos (1/3) := by
    have e : Real.arccos (1/2) = Real.pi/3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith)]
    rw [← e]
    exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  have h2 : Real.arccos (1/3) < 2*Real.pi/5 := by
    have h5 : Real.sqrt 5 < 7/3 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h5' : 2 < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hc : Real.cos (2*Real.pi/5) = (Real.sqrt 5 - 1)/4 := by
      have : 2*Real.pi/5 = 2*(Real.pi/5) := by ring
      rw [this, Real.cos_two_mul, Real.cos_pi_div_five]
      have := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
      nlinarith [this]
    have e : Real.arccos ((Real.sqrt 5 - 1)/4) = 2*Real.pi/5 := by
      rw [← hc, Real.arccos_cos (by positivity) (by linarith)]
    rw [← e]
    exact Real.strictAntiOn_arccos ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩
      (by linarith)
  refine ⟨h1, h2, fun n hn => ?_⟩
  have hθ : 0 < Real.arccos (1/3) := by linarith
  by_cases h : n ≤ 5
  · have : (n:ℝ) ≤ 5 := by exact_mod_cast h
    nlinarith
  · have h6 : 6 ≤ n := by omega
    have : (6:ℝ) ≤ n := by exact_mod_cast h6
    nlinarith
