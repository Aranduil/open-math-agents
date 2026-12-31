import OMAReductions.R_oeis_a066435_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a066435.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a066435.R1.H1.R1.H2.R1.H2.R1
-- Credit: @koganei
-- H1 := ∀ e o : ℕ, 300 < e → e ≤ 600 → 3000<e → 3000<o → 2∣e → o%2=1 → e%3=1 →     3/2 < (sigma 1 o : ℚ)/(o : ℚ) → 3≤o.primeFactors.card →     (∀ a : ℕ, e=2^a → o=2^a+9 ∧ a%2=0) →     ((∃ x : ℕ, e=x^2) ∨ (∃ x : ℕ, o=x^2)) →     ¬ ((e=o+9 ∧ sigma 1 e=sigma 1 o+sigma 1 9) ∨        (o=e+9 ∧ sigma 1 o=sigma 1 e+sigma 1 9))

theorem OMA.solution : OMA.R_oeis_a066435_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro e o _ h2 h3
  exact absurd h3 (by omega)

