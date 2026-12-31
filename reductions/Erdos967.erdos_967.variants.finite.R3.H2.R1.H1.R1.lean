import OMAReductions.R_Erdos967_erdos_967_variants_finite_R3_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_Erdos967_erdos_967_variants_finite_R3_H2_R1_H1_R1

open Filter Finset IntermediateField
open scoped Topology
open MvPolynomial

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → 3 ≤ k → ∀ (p : Fin k → ℕ), (∀ i, (p i).Prime) → Function.Injective p →
    2 < (∏ i, (1 - 1 / (p i : ℝ))⁻¹) - (∏ i, (1 + 1 / (p i : ℝ))⁻¹) →
    ∀ (t : ℝ), t ≠ 0 → ∀ (I : Finset (Fin k)), I.card + 2 ≤ k →
      ∃ l : Fin k, ¬ IsAlgebraic
        (IntermediateField.adjoin ℚ
          ((fun i => (p i : ℂ) ^ ((t : ℂ) * Complex.I)) '' (I : Set (Fin k))))
        ((p l : ℂ) ^ ((t : ℂ) * Complex.I))

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → 3 ≤ k → ∀ (p : Fin k → ℕ), (∀ i, (p i).Prime) → Function.Injective p →
    2 < (∏ i, (1 - 1 / (p i : ℝ))⁻¹) - (∏ i, (1 + 1 / (p i : ℝ))⁻¹) →
    ∀ (t : ℝ), t ≠ 0 → ∀ (I : Finset (Fin k)), I.card + 2 ≤ k →
      ∃ l : Fin k, ¬ IsAlgebraic
        (IntermediateField.adjoin ℚ
          ((fun i => (p i : ℂ) ^ ((t : ℂ) * Complex.I)) '' (I : Set (Fin k))))
        ((p l : ℂ) ^ ((t : ℂ) * Complex.I))

theorem main : H1 → H2 → OMA.R_Erdos967_erdos_967_variants_finite_R3_H2_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos967_erdos_967_variants_finite_R3_H2_R1_H1_R1
