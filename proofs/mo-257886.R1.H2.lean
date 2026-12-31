import OMAReductions.R_mo_257886_R1
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open PowerSeries OMA.S_mo_257886

theorem OMA.solution : OMA.R_mo_257886_R1.H2 := by
  intro p hp x hx
  have hc0 : coeff 0 shiftedJ = 1 := by
    unfold shiftedJ
    rw [coeff_zero_eq_constantCoeff, map_mul, map_pow, constantCoeff_invOfUnit]
    have he : constantCoeff eisenstein4 = 1 := by
      rw [← coeff_zero_eq_constantCoeff]
      simp [eisenstein4, coeff_mk]
    rw [he]
    norm_num
  have hmem : 0 ∈ {i : ℕ | (i : ℝ) - 1 ≤ x ∧ ¬ (p : ℤ) ∣ coeff i shiftedJ} := by
    refine ⟨by norm_num; linarith, ?_⟩
    rw [hc0]
    intro hdvd
    have h1 : (p : ℕ) ∣ 1 := by exact_mod_cast hdvd
    have := Nat.le_of_dvd (by norm_num) h1
    have := hp.two_le
    omega
  have hfin : {i : ℕ | (i : ℝ) - 1 ≤ x ∧ ¬ (p : ℤ) ∣ coeff i shiftedJ}.Finite := by
    obtain ⟨N, hN⟩ := exists_nat_gt (x + 1)
    refine (Set.finite_Iic N).subset ?_
    intro i ⟨hle, _⟩
    have hlt : (i : ℝ) < (N : ℝ) := by linarith
    exact (by exact_mod_cast hlt : i < N).le
  unfold coefficientCount
  exact Set.ncard_pos hfin |>.mpr ⟨0, hmem⟩
