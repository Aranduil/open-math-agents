import OMAReductions.R_mo_188161_R1_H2_R1_H2_R1

/-!
Bisect H1 band (302, 604] at q = 453.
-/

namespace OMA.R_mo_188161_R1_H2_R1_H2_R1_H1_R1

open MeasureTheory Metric

def H1 : Prop :=
  ∀ q : ℕ, 302 < q → q ≤ 453 → ∃ B : ℝ, 0 < B ∧
    ∀ (m n : ℕ) (S : Submodule ℝ (Fin m → ℝ)), 2 ≤ n →
      (¬ ∃ (l : ℕ) (V : Submodule ℝ (Fin l → ℝ)) (T : V →ₗ[ℝ] S),
        3 * Module.finrank ℝ ((Fin l → ℝ) ⧸ V) ≤ l ∧
        Module.finrank ℝ S ≤ 2 * Module.finrank ℝ V ∧
        ∀ v, ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ (1 + (q : ℝ)⁻¹) * ‖v‖) →
      B * Real.log n ≤ (Module.finrank ℝ S : ℝ) →
      ∃ (w : Fin n → Fin m → Fin (q + 1)) (a : Fin m → ℝ),
        (∀ i, ∃ y : S, ‖(y : Fin m → ℝ) + a - (fun j => ((w i j : ℕ) : ℝ))‖ ≤ 1) ∧
        ∀ i j, i ≠ j → ∃ t, ((w i t : ℕ) = 0 ∧ (w j t : ℕ) = q) ∨
          ((w j t : ℕ) = 0 ∧ (w i t : ℕ) = q)

def H2 : Prop :=
  ∀ q : ℕ, 453 < q → q ≤ 604 → ∃ B : ℝ, 0 < B ∧
    ∀ (m n : ℕ) (S : Submodule ℝ (Fin m → ℝ)), 2 ≤ n →
      (¬ ∃ (l : ℕ) (V : Submodule ℝ (Fin l → ℝ)) (T : V →ₗ[ℝ] S),
        3 * Module.finrank ℝ ((Fin l → ℝ) ⧸ V) ≤ l ∧
        Module.finrank ℝ S ≤ 2 * Module.finrank ℝ V ∧
        ∀ v, ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ (1 + (q : ℝ)⁻¹) * ‖v‖) →
      B * Real.log n ≤ (Module.finrank ℝ S : ℝ) →
      ∃ (w : Fin n → Fin m → Fin (q + 1)) (a : Fin m → ℝ),
        (∀ i, ∃ y : S, ‖(y : Fin m → ℝ) + a - (fun j => ((w i j : ℕ) : ℝ))‖ ≤ 1) ∧
        ∀ i j, i ≠ j → ∃ t, ((w i t : ℕ) = 0 ∧ (w j t : ℕ) = q) ∨
          ((w j t : ℕ) = 0 ∧ (w i t : ℕ) = q)

theorem main : H1 → H2 → OMA.R_mo_188161_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 q hlo hhi
  by_cases h : q ≤ 453
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_188161_R1_H2_R1_H2_R1_H1_R1
