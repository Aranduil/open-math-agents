import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → p % 180 = 1 → 18001 < p → ¬ ((p + 4) / 5).Prime →     (∀ q : ℕ, q ∣ (p + 4) / 5 → q % 4 ≠ 3) →     (¬ ∃ d : ℕ, d ∣ (p * ((p + 9) / 5)) ^ 2 ∧ d % 9 = 7) →     (¬ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∣ p + a ∧ 5 * a ∣ d + 1) →     ¬ ((5 * p + 1) / 6).Prime →     (∀ q : ℕ, q.Prime → q ∣ (5 * p + 1) / 6 → q % 5 = 1) →     p % 7 = 1 → p % 13 = 1 → HasSierpinskiDecomposition p

theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro p _ hmax _ _ hmin
  exact False.elim ((by decide : ¬ (18001 < (600 : ℕ))) (lt_of_lt_of_le hmin hmax))

