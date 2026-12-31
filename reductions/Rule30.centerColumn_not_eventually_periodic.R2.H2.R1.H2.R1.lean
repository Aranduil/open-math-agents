import OMAReductions.R_Rule30_centerColumn_not_eventually_periodic_R2_H2_R1

-- Reduction Rule30.centerColumn_not_eventually_periodic.R2.H2.R1.H2.R1 of step Rule30.centerColumn_not_eventually_periodic.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Rule30_centerColumn_not_eventually_periodic_R2_H2_R1_H2_R1

open OMA.R_Rule30_centerColumn_not_eventually_periodic_R2_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (X : ℕ → ℕ → Bool), Function.Injective X → (∃ K, ∀ j, K ≤ j → X 0 j = false) →
  (∀ t, X (t+1) 0 = xor (X t 1) (X t 0)) →
  (∀ t j, X (t+1) (j+1) = xor (X t (j+2)) (X t (j+1) || X t j)) →
  ∀ p : ℕ, 0 < p → ∀ a b, X a 0 = false → X b 0 = false →
    ∃ c, X c 0 = false ∧ (a+c) % p = (b+b) % p

/-- Second half. -/
def H2 : Prop :=
  ∀ (X : ℕ → ℕ → Bool), ¬ Function.Injective X → (∃ K, ∀ j, K ≤ j → X 0 j = false) →
  (∀ t, X (t+1) 0 = xor (X t 1) (X t 0)) →
  (∀ t j, X (t+1) (j+1) = xor (X t (j+2)) (X t (j+1) || X t j)) →
  ∀ p : ℕ, 0 < p → ∀ a b, X a 0 = false → X b 0 = false →
    ∃ c, X c 0 = false ∧ (a+c) % p = (b+b) % p

theorem main : H1 → H2 →
    OMA.R_Rule30_centerColumn_not_eventually_periodic_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro X
  by_cases hc : Function.Injective X
  · exact @h1 X hc
  · exact @h2 X hc

end OMA.R_Rule30_centerColumn_not_eventually_periodic_R2_H2_R1_H2_R1
