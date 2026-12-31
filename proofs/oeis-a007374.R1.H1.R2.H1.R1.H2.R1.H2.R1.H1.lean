import OMAReductions.R_oeis_a007374_R1_H1_R2_H1_R1_H2_R1_H2_R1

-- Credit: @cubeysoft
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e91a9ed0739496d37523b3c9be21a2cb743ee7d0/proofs/oeis-a007374.R1.H1.R2.H1.R1.H2.R1.H1.lean
-- Credit: @yidakra
-- The same divisor bound applies on 301 through 600.
theorem OMA.solution : OMA.R_oeis_a007374_R1_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro x hlo hhi hd
  have hx : 0 < x := Nat.lt_trans (by decide : 0 < 300) hlo
  exact False.elim ((by decide : ¬ (1806 : ℕ) ^ 2 ≤ 600)
    (Nat.le_trans (Nat.le_of_dvd hx hd) hhi))
