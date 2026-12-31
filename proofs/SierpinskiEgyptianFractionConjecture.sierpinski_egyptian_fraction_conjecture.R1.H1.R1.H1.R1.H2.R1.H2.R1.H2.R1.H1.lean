import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → p % 1260 = 1 → 18001 < p → ((p + 4) / 5).Prime →     (∀ d : ℕ, d ∣ p + 5 → d % 5 ≠ 4) →     (∀ d : ℕ, d ∣ p ^ 2 + 5 → d % 5 ≠ 4) →     (∀ d : ℕ, d ∣ p + 1 → d % 5 ≠ 4) →     ((p + 5) / 6).Prime →     (∀ r : ℕ, r ∣ (p + 9) / 10 → r % 9 = 1) →     ¬ ((p + 9) / 10).Prime →     (∀ r : ℕ, r ∣ (p + 14) / 15 → r % 7 = 1) →     ¬ ((p + 14) / 15).Prime → HasSierpinskiDecomposition p

theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p _ hmax _ _ hmin
  omega
