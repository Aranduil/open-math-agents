import OMAReductions.R_Erdos242_erdos_242_R1_H1_R3_H1_R1_H2_R1

-- Step Erdos242.erdos_242.R1.H1.R3.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos242.erdos_242.R1.H1.R3.H1.R1.H2.R1
-- Credit: @huurou

private lemma not_prime_of_mul {n a b : ℕ} (h : n = a * b) (ha : 1 < a) (hb : 1 < b) : ¬ n.Prime := by
  rw [h]
  intro hp
  rcases hp.eq_one_or_self_of_dvd a ⟨b, rfl⟩ with h1 | h1
  · omega
  · nlinarith

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R1_H1_R3_H1_R1_H2_R1.H1 := by
  intro p hlo hhi hp hmod h1 h2 h3 _ _ _
  obtain ⟨k, hk⟩ : ∃ k, p = 24 * k + 1 := ⟨p / 24, by omega⟩
  have hklo : 13 ≤ k := by omega
  have hkhi : k ≤ 24 := by omega
  interval_cases k <;> subst hk
  · exact absurd (h2 5 (by decide) (by decide)) (by decide)
  · exact absurd (h1 5 (by decide) (by decide)) (by decide)
  · exact absurd hp (not_prime_of_mul (a := 19) (b := 19) (by omega) (by omega) (by omega))
  · exact absurd hp (not_prime_of_mul (a := 5) (b := 77) (by omega) (by omega) (by omega))
  · exact absurd (h3 13 (by decide) (by decide)) (by decide)
  · exact absurd (h2 5 (by decide) (by decide)) (by decide)
  · exact absurd (h1 5 (by decide) (by decide)) (by decide)
  · exact absurd hp (not_prime_of_mul (a := 13) (b := 37) (by omega) (by omega) (by omega))
  · exact absurd hp (not_prime_of_mul (a := 5) (b := 101) (by omega) (by omega) (by omega))
  · exact absurd hp (not_prime_of_mul (a := 23) (b := 23) (by omega) (by omega) (by omega))
  · exact absurd hp (not_prime_of_mul (a := 7) (b := 79) (by omega) (by omega) (by omega))
  · exact absurd (h1 5 (by decide) (by decide)) (by decide)
