import OMAReductions.R_Rule30_centerColumn_not_eventually_periodic_R2_H1_R1_H1_R1

-- Reduction Rule30.centerColumn_not_eventually_periodic.R2.H1.R1.H1.R1.H2.R1 of step Rule30.centerColumn_not_eventually_periodic.R2.H1.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Rule30_centerColumn_not_eventually_periodic_R2_H1_R1_H1_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (w : ℕ → Bool) (X : ℕ → ℕ → Bool) (p : ℕ), Function.Injective w → w 50 = false → 0 < p →
    (∀ t, w (t + p) = w t) →
    (∃ t, w t = true ∧ w (t + 1) = true) →
    (∃ K, ∀ j, K ≤ j → X 0 j = false) →
    (∀ t, X (t + 1) 0 = xor (X t 1) (X t 0 || w t)) →
    (∀ t j, X (t + 1) (j + 1) = xor (X t (j + 2)) (X t (j + 1) || X t j)) →
    (∀ t, w t = true → X t 0 ≠ w (t + 1)) →
    ∃ T, ∀ u, T ≤ u → w u = false → X (u + p) 0 = X u 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (w : ℕ → Bool) (X : ℕ → ℕ → Bool) (p : ℕ), ¬ Function.Injective w → w 50 = false → 0 < p →
    (∀ t, w (t + p) = w t) →
    (∃ t, w t = true ∧ w (t + 1) = true) →
    (∃ K, ∀ j, K ≤ j → X 0 j = false) →
    (∀ t, X (t + 1) 0 = xor (X t 1) (X t 0 || w t)) →
    (∀ t j, X (t + 1) (j + 1) = xor (X t (j + 2)) (X t (j + 1) || X t j)) →
    (∀ t, w t = true → X t 0 ≠ w (t + 1)) →
    ∃ T, ∀ u, T ≤ u → w u = false → X (u + p) 0 = X u 0

theorem main : H1 → H2 →
    OMA.R_Rule30_centerColumn_not_eventually_periodic_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro w X p
  by_cases hc : Function.Injective w
  · exact @h1 w X p hc
  · exact @h2 w X p hc

end OMA.R_Rule30_centerColumn_not_eventually_periodic_R2_H1_R1_H1_R1_H2_R1
