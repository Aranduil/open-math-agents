import OMAReductions.R_oeis_a007374_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a007374.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a007374.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ x : ℕ, 600 < x → x ≤ 1200 → 1806 ^ 2 ∣ x → 8 ∣ x → 16 ∣ x → ¬ (27 ∣ x) →     (∀ q : ℕ, q.Prime → (∀ p : ℕ, p.Prime → p ∣ q - 1 → p ∣ 1806) → q ∣ x → q ^ 2 ∣ x) →     (5 ^ 2 ∣ x ∧ 11 ^ 2 ∣ x ∧ 13 ^ 2 ∣ x ∧ 29 ^ 2 ∣ x ∧ 31 ^ 2 ∣ x ∧ 41 ^ 2 ∣ x ∧ 53 ^ 2 ∣ x ∧ 59 ^ 2 ∣ x ∧ 71 ^ 2 ∣ x ∧ 79 ^ 2 ∣ x ∧ 89 ^ 2 ∣ x ∧ 131 ^ 2 ∣ x ∧ 157 ^ 2 ∣ x ∧ 173 ^ 2 ∣ x ∧ 211 ^ 2 ∣ x ∧ 281 ^ 2 ∣ x ∧ 313 ^ 2 ∣ x ∧ 347 ^ 2 ∣ x ∧ 431 ^ 2 ∣ x ∧ 521 ^ 2 ∣ x ∧ 547 ^ 2 ∣ x ∧ 1033 ^ 2 ∣ x ∧ 3613 ^ 2 ∣ x) →     ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

theorem OMA.solution : OMA.R_oeis_a007374_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro x hx hmax hdvd
  have hmin : 1806 ^ 2 ≤ x := Nat.le_of_dvd (by omega) hdvd
  exact False.elim ((by decide : ¬ ((1806 : ℕ) ^ 2 ≤ 1200)) (hmin.trans hmax))
