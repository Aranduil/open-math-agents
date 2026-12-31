import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R2

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R2
-- Credit: @huurou
-- Credit: @dogaozden (corresponding H3 in another reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/57c4097dfa7ae579d0bf0ce206541873b3bda2e8/proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R3.H3.lean
-- H3 := ∀ a p r : ℕ, 1 ≤ a → p.Prime → r.Prime → p ≠ r → p * r ∣ 2 ^ a + 1 → 3 ≤ min p r ∧ (min p r) ^ 2 < 2 ^ a + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R2.H3 := by
  intro a p r ha hp hr hne hd
  have htwo : ¬ 2 ∣ p * r := by
    intro h
    have hpow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have hone : 2 ∣ 1 := (Nat.dvd_add_right hpow).mp (dvd_trans h hd)
    omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact htwo (dvd_mul_right 2 r)
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact htwo (dvd_mul_left 2 p)
  constructor
  · have hp' := hp.two_le
    have hr' := hr.two_le
    omega
  · refine lt_of_lt_of_le ?_ (Nat.le_of_dvd (by positivity) hd)
    rw [sq]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le]
      exact Nat.mul_lt_mul_of_pos_left h hp.pos
    · rw [min_eq_right h.le]
      exact Nat.mul_lt_mul_of_pos_right h hr.pos
