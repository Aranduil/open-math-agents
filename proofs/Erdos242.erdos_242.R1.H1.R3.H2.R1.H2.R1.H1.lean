import OMAReductions.R_Erdos242_erdos_242_R1_H1_R3_H2_R1_H2_R1

-- Step Erdos242.erdos_242.R1.H1.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos242.erdos_242.R1.H1.R3.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → p%24=1 →     (∀ l : ℕ, l.Prime → l ∣ ((p+3)/4) → l%3=1) →     (∀ l : ℕ, l.Prime → l ∣ ((3*p+1)/4) → l%3=1) →     (∀ l : ℕ, l.Prime → l ∣ ((p+7)/4) → (l%7=1 ∨ l%7=2 ∨ l%7=4)) →     (∀ l : ℕ, l.Prime → l ∣ ((7*p+1)/4) → (l%7=1 ∨ l%7=2 ∨ l%7=4)) →     ¬ (∃ q : ℕ, q.Prime ∧ 7 < q ∧ q < p ∧ q%4=3 ∧ q ∣ p^2+1-p) →     ∃ s X N : ℕ, 7 < s ∧ s < p ∧ 4*X=p+s ∧ 4*N=p*s+1 ∧       ((∃ d : ℕ, d ∣ X^2 ∧ (s ∣ d+X ∨ s ∣ 4*d+1)) ∨ (∃ d : ℕ, d ∣ N^2 ∧ (s ∣ d+N ∨ s ∣ 4*d+1)))

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R1_H1_R3_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp hmod h1 h2 h3 _ _
  exfalso
  have hcases : p = 313 ∨ p = 337 ∨ p = 361 ∨ p = 385 ∨ p = 409 ∨ p = 433 ∨
      p = 457 ∨ p = 481 ∨ p = 505 ∨ p = 529 ∨ p = 553 ∨ p = 577 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := h2 5 (by decide) ⟨47, rfl⟩; omega
  · have := h1 5 (by decide) ⟨17, rfl⟩; omega
  · have := hp.eq_one_or_self_of_dvd 19 ⟨19, rfl⟩; omega
  · have := hp.eq_one_or_self_of_dvd 5 ⟨77, rfl⟩; omega
  · have := h3 13 (by decide) ⟨8, rfl⟩; omega
  · have := h2 5 (by decide) ⟨65, rfl⟩; omega
  · have := h1 5 (by decide) ⟨23, rfl⟩; omega
  · have := hp.eq_one_or_self_of_dvd 13 ⟨37, rfl⟩; omega
  · have := hp.eq_one_or_self_of_dvd 5 ⟨101, rfl⟩; omega
  · have := hp.eq_one_or_self_of_dvd 23 ⟨23, rfl⟩; omega
  · have := hp.eq_one_or_self_of_dvd 7 ⟨79, rfl⟩; omega
  · have := h1 5 (by decide) ⟨29, rfl⟩; omega
