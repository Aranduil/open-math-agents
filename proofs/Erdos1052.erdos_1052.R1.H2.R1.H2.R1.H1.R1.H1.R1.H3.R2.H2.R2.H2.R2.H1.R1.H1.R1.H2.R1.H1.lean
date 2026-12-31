import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1

/-! Contradiction proof for Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R2.H2.R2.H1.R1.H1.R1.H2.R1.H1: r ∈ S and r ≤ 600 force the single factor (r+1)/(r-2-|S|) > 2101/2097. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro r _ hhi _ _ _
  refine ⟨0, ?_⟩
  intro _ _ _ S _ hz hprod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr
  exfalso
  have hpos : ∀ z ∈ S, (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by
    intro z hzS
    have h := (hz z hzS).2
    have hq : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast h
    linarith
  have hge1 : ∀ z ∈ S, (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z hzS
    rw [le_div_iff₀ (hpos z hzS)]
    have h := (hz z hzS).2
    have hq : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast h
    linarith
  have hfac' : ((r : ℚ) + 1) / ((r : ℚ) - 2 - (S.card : ℚ)) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    rw [← Finset.mul_prod_erase S _ hr]
    have hrest : (1 : ℚ) ≤ ∏ z ∈ S.erase r, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
      Finset.one_le_prod fun z hzS => hge1 z (Finset.mem_of_mem_erase hzS)
    have hrnonneg : (0 : ℚ) ≤ ((r : ℚ) + 1) / ((r : ℚ) - 2 - (S.card : ℚ)) :=
      le_trans zero_le_one (hge1 r hr)
    nlinarith
  have hle : ((r : ℚ) + 1) / ((r : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 :=
    le_trans hfac' hprod
  rw [div_le_iff₀ (hpos r hr)] at hle
  have hrq : (r : ℚ) ≤ 600 := by exact_mod_cast hhi
  have hcard0 : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
  linarith
