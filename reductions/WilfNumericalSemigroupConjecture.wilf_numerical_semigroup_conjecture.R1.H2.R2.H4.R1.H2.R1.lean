import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1

-- Reduction WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture.R1.H2.R2.H4.R1.H2.R1 of step WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture.R1.H2.R2.H4.R1.H2
-- Credit: @adavidzh


namespace OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1_H2_R1

open AddSubmonoid WilfNumericalSemigroupConjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (S : AddSubmonoid ℕ), Nonempty (AddSubmonoid ℕ) → S.IsNumericalSemigroup →
    3 * sInf {x : ℕ | 0 < x ∧ x ∈ S} < S.conductor →
    3 * S.embeddingDim < sInf {x : ℕ | 0 < x ∧ x ∈ S} →
    4 ≤ S.embeddingDim →
    S.conductor <
      (1 + 256 * (S.embeddingDim - 1) ^ 2 * S.embeddingDim ^ 2 *
        (32768 * (S.embeddingDim - 1) ^ 2 * S.embeddingDim ^ 2) ^ (S.embeddingDim - 1)) ^ S.embeddingDim →
    S.conductor ≤ S.embeddingDim * sporadicCount S

/-- Second half. -/
def H2 : Prop :=
  ∀ (S : AddSubmonoid ℕ), ¬ Nonempty (AddSubmonoid ℕ) → S.IsNumericalSemigroup →
    3 * sInf {x : ℕ | 0 < x ∧ x ∈ S} < S.conductor →
    3 * S.embeddingDim < sInf {x : ℕ | 0 < x ∧ x ∈ S} →
    4 ≤ S.embeddingDim →
    S.conductor <
      (1 + 256 * (S.embeddingDim - 1) ^ 2 * S.embeddingDim ^ 2 *
        (32768 * (S.embeddingDim - 1) ^ 2 * S.embeddingDim ^ 2) ^ (S.embeddingDim - 1)) ^ S.embeddingDim →
    S.conductor ≤ S.embeddingDim * sporadicCount S

theorem main : H1 → H2 →
    OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro S
  by_cases hc : Nonempty (AddSubmonoid ℕ)
  · exact @h1 S hc
  · exact @h2 S hc

end OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1_H2_R1
