import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R2.H1.R1.H2.R1
-- Credit: @huurou

private lemma dvd_of_sq_dvd {r n : ℕ} (h : r ^ 2 ∣ n) : r ∣ n :=
  dvd_trans ⟨r, pow_two r⟩ h

private lemma lt_1899_of_le_600 {r : ℕ} (h600 : r ≤ 600) : r < 1899 :=
  Nat.lt_of_le_of_lt h600 (by decide)

private lemma not_small_prime_in_range {r : ℕ} (h300 : 300 < r) (h600 : r ≤ 600)
    (h : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 991 ∨ r = 1783) :
    False := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H1_R1_H2_R1.H1 :=
  fun r h300 h600 _ =>
    ⟨0, fun n _ _ S hS _ _ _ _ _ _ _ _ _ _ _ hsmall _ _ _ _ _ _ hrS =>
      let hr := (hS r).mp hrS
      False.elim (not_small_prime_in_range h300 h600
        (hsmall r hr.1 (dvd_of_sq_dvd hr.2.2) (lt_1899_of_le_600 h600)))⟩
