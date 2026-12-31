import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at L = 450.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1_H1_R1

open Filter Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R3

def H1 : Prop :=
  ∀ L : ℕ, 300 < L → L ≤ 450 → ∃ T B : ℝ, 0 ≤ T ∧ 0 < B ∧
    ∀ (N : ℕ) (P : Fin L → Polynomial ℝ) (u v : Fin L → ℝ) (D : Finset ℕ),
      4 ≤ N → T ≤ Real.log (Real.log (N : ℝ)) →
      (∀ j, (P j).natDegree ≤ L) →
      (∀ x : ℕ, x ∈ D ↔ x ∈ Finset.Icc 1 N ∧
        ∀ j, Int.fract ((P j).eval (x : ℝ)) ∈ Set.Icc (u j) (v j)) →
      (N : ℝ) * Real.exp (-(Real.log (Real.log (N : ℝ))) ^ 2) ≤ (D.card : ℝ) →
      ∀ U : Finset ℕ, U ⊆ D →
        ∃ (a d M : ℕ) (R : Finset ℕ), 0 < d ∧ 4 ≤ M ∧
          Real.log (Real.log (N : ℝ)) - B ≤ Real.log (Real.log (M : ℝ)) ∧
          R ⊆ Finset.Icc 1 M ∧ (∀ i ∈ R, a + i * d ∈ U) ∧
          (U.card : ℝ) * (M : ℝ) ≤ 2 * (D.card : ℝ) * (R.card : ℝ)

def H2 : Prop :=
  ∀ L : ℕ, 450 < L → L ≤ 600 → ∃ T B : ℝ, 0 ≤ T ∧ 0 < B ∧
    ∀ (N : ℕ) (P : Fin L → Polynomial ℝ) (u v : Fin L → ℝ) (D : Finset ℕ),
      4 ≤ N → T ≤ Real.log (Real.log (N : ℝ)) →
      (∀ j, (P j).natDegree ≤ L) →
      (∀ x : ℕ, x ∈ D ↔ x ∈ Finset.Icc 1 N ∧
        ∀ j, Int.fract ((P j).eval (x : ℝ)) ∈ Set.Icc (u j) (v j)) →
      (N : ℝ) * Real.exp (-(Real.log (Real.log (N : ℝ))) ^ 2) ≤ (D.card : ℝ) →
      ∀ U : Finset ℕ, U ⊆ D →
        ∃ (a d M : ℕ) (R : Finset ℕ), 0 < d ∧ 4 ≤ M ∧
          Real.log (Real.log (N : ℝ)) - B ≤ Real.log (Real.log (M : ℝ)) ∧
          R ⊆ Finset.Icc 1 M ∧ (∀ i ∈ R, a + i * d ∈ U) ∧
          (U.card : ℝ) * (M : ℝ) ≤ 2 * (D.card : ℝ) * (R.card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 L hlo hhi
  by_cases h : L ≤ 450
  · exact h1 L hlo h
  · exact h2 L (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1_H1_R1
