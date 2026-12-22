import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a m ha ham hm3 _ hodd _ _ _
  exfalso
  have ha3 : a = 3 := by omega
  have hm_eq : m = 3 := by omega
  subst ha3; subst hm_eq
  exact hodd 1 rfl
