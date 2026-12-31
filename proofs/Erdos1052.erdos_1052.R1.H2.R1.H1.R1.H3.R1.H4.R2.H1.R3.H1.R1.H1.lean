import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R3_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R2.H1.R3.H1.R1.H1
-- Credit: @walterreade for the split at 300.

-- Even without the divisor-sum hypotheses, 2^9 already exceeds the bound.
private lemma small_valuation {n : ℕ} (hn : 0 < n) (h : n ≤ 300) :
    padicValNat 2 n ≤ 8 := by
  by_contra hbad
  have hd : 2 ^ 9 ∣ n :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) hn.ne').2 (by omega)
  have := Nat.le_of_dvd hn hd
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R3_H1_R1.H1 := by
  intro n h hn _ S _
  exact Or.inl ((small_valuation hn.2 h).trans (by decide))
