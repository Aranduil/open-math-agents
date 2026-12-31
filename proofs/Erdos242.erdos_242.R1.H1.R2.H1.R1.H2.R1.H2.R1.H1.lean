import OMAReductions.R_Erdos242_erdos_242_R1_H1_R2_H1_R1_H2_R1_H2_R1

-- Step Erdos242.erdos_242.R1.H1.R2.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos242.erdos_242.R1.H1.R2.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → p % 24 = 1 → p % 5 = 1 →     (∀ q : ℕ, q % 4 = 3 → ¬ q ∣ p + 1 ∧ ¬ q ∣ p + 4) →     (∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ 4 * a * c * d - 1 ∣ c * p + a) ∨     (∃ c d k s : ℕ, 0 < c ∧ 0 < d ∧ k * s = 4 * c * c * d + 1 ∧ 4 * c * d ∣ p + s)

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R1_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp h24 h5 hdiv
  have h120 : p % 120 = 1 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (a := p) (b := 1)
      (show Nat.Coprime 24 5 by decide)).mp ⟨h24, h5⟩
  have cases_p : p = 601 ∨ p = 721 ∨ p = 841 ∨ p = 961 ∨ p = 1081 := by omega
  exfalso
  rcases cases_p with rfl | rfl | rfl | rfl | rfl
  · exact (hdiv 11 (by decide)).2 (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 29) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 31) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 23) (by decide) (by decide) (by decide) hp
