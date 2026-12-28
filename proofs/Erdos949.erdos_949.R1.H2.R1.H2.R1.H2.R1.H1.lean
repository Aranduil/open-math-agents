import OMAReductions.R_Erdos949_erdos_949_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Genbox

theorem OMA.solution : OMA.R_Erdos949_erdos_949_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro S h₀ hmax
  have hsum : (0 : ℝ) + 0 ∉ S := hmax.1 0 h₀ 0 h₀
  exact False.elim (hsum (by simpa using h₀))
