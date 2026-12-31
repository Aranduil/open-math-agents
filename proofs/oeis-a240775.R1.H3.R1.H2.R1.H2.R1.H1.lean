import OMAReductions.R_oeis_a240775_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a240775.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a240775.R1.H3.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime →     (p % 840 = 1 ∨ p % 840 = 121 ∨ p % 840 = 169 ∨ p % 840 = 289 ∨ p % 840 = 361 ∨       p % 840 = 529) →     ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧       (4 : ℚ) / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)

theorem OMA.solution : OMA.R_oeis_a240775_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp hres
  have cases : p = 841 ∨ p = 961 ∨ p = 1009 ∨ p = 1129 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact (Nat.not_prime_of_dvd_of_lt (show 29 ∣ 841 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 31 ∣ 961 by decide) (by decide) (by decide) hp).elim
  · refine ⟨253, 85096, 1974822872, ?_⟩
    norm_num
  · refine ⟨285, 29260, 99103620, ?_⟩
    norm_num
