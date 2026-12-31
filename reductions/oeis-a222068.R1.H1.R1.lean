import OMAReductions.R_oeis_a222068_R1

namespace OMA.R_oeis_a222068_R1_H1_R1

def H1 : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ F : Finset (EuclideanSpace ℝ (Fin 4)),
    F.card ≤ 2 →
    (∀ x ∈ F, ∀ y ∈ F, ∀ k : Fin 4 → ℤ, (x ≠ y ∨ k ≠ 0) →
      2 ≤ dist x (y + WithLp.toLp 2 (fun i => T * (k i : ℝ)))) →
    8 * (F.card : ℝ) ≤ T ^ 4

def H2 : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ F : Finset (EuclideanSpace ℝ (Fin 4)),
    3 ≤ F.card →
    (∀ x ∈ F, ∀ y ∈ F, ∀ k : Fin 4 → ℤ, (x ≠ y ∨ k ≠ 0) →
      2 ≤ dist x (y + WithLp.toLp 2 (fun i => T * (k i : ℝ)))) →
    8 * (F.card : ℝ) ≤ T ^ 4

theorem main : H1 → H2 → OMA.R_oeis_a222068_R1.H1 := by
  intro h1 h2 T hT F hsep
  by_cases hle : F.card ≤ 2
  · exact h1 T hT F hle hsep
  · exact h2 T hT F (by omega) hsep

end OMA.R_oeis_a222068_R1_H1_R1
