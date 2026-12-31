import OMAReductions.R_arxiv_2511_19744_R2_H2_R1_H2_R3_H2_R1

-- Step arxiv-2511.19744.R2.H2.R1.H2.R3.H2.R1.H1: hypothesis H1 of reduction arxiv-2511.19744.R2.H2.R1.H2.R3.H2.R1
-- Credit: @huurou

private theorem not_big_le_300 : ¬ (133794789959698959 ≤ 300) := by
  omega

theorem OMA.solution : OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R3_H2_R1.H1 := by
  intro n hle _ hodd _ hdvd
  have hpos : 0 < n := by
    rcases hodd with ⟨k, rfl⟩
    exact Nat.succ_pos _
  exact False.elim (not_big_le_300 (Nat.le_trans (Nat.le_of_dvd hpos hdvd) hle))
