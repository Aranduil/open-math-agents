import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R2_H2_R1_H2_R1

/-!
Bisect H1 band (303, 606] at j = 454.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ j : ℕ, 303 < j → j ≤ 454 → ∀ η : ℝ, 0 < η → ∃ β : ℝ, 0 < β ∧ ∃ M : ℕ,
    ∀ m ≥ max M 1, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 ^ m) →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 (2 ^ (m - 1)) →
        (1 / 2 : ℝ) * (2 : ℝ) ^ m * Real.exp (-(m : ℝ) ^ β) ≤ (D.card : ℝ) →
        (∀ d ∈ D, (2 : ℝ) ^ m * Real.exp (-(m : ℝ) ^ β) ≤
          ((S.filter fun a => ∀ i ∈ Finset.range j, a + i * d ∈ S).card : ℝ)) →
        (2 : ℝ) ^ (2 * m) * Real.exp (-(m : ℝ) ^ η) ≤
          ((∑ d ∈ D, (S.filter fun a => ∀ i ∈ Finset.range (j + 1), a + i * d ∈ S).card : ℕ) : ℝ)

def H2 : Prop :=
  ∀ j : ℕ, 454 < j → j ≤ 606 → ∀ η : ℝ, 0 < η → ∃ β : ℝ, 0 < β ∧ ∃ M : ℕ,
    ∀ m ≥ max M 1, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 ^ m) →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 (2 ^ (m - 1)) →
        (1 / 2 : ℝ) * (2 : ℝ) ^ m * Real.exp (-(m : ℝ) ^ β) ≤ (D.card : ℝ) →
        (∀ d ∈ D, (2 : ℝ) ^ m * Real.exp (-(m : ℝ) ^ β) ≤
          ((S.filter fun a => ∀ i ∈ Finset.range j, a + i * d ∈ S).card : ℝ)) →
        (2 : ℝ) ^ (2 * m) * Real.exp (-(m : ℝ) ^ η) ≤
          ((∑ d ∈ D, (S.filter fun a => ∀ i ∈ Finset.range (j + 1), a + i * d ∈ S).card : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 j hlo hhi
  by_cases h : j ≤ 454
  · exact h1 j hlo h
  · exact h2 j (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1
