import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R3

/-!
Split of the centred case by the mass of the sixth body: μ ≠ 1/4 and μ = 1/4.
The split proves nothing by itself.
-/

namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R3_H1_R1

open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047

/-- For every μ > 0 with μ ≠ 1/4, the centred configurations are, up to linear maps of the plane, among finitely many. -/
def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → μ ≠ 1 / 4 → ∃ S : Set (Fin 6 → Vec2), S.Finite ∧
    ∀ q, IsCentralConfig μ q → q 5 = 0 →
      ∃ x ∈ S, ∃ A : Vec2 ≃ₗ[ℝ] Vec2, ∀ i, A (x i) = q i

/-- For μ = 1/4, the centred configurations are, up to linear maps of the plane, among finitely many. -/
def H2 : Prop :=
  ∃ S : Set (Fin 6 → Vec2), S.Finite ∧
    ∀ q, IsCentralConfig (1 / 4) q → q 5 = 0 →
      ∃ x ∈ S, ∃ A : Vec2 ≃ₗ[ℝ] Vec2, ∀ i, A (x i) = q i

theorem main : H1 → H2 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R3.H1 := by
  intro h₁ h₂ μ hμ
  by_cases h : μ = 1 / 4
  · rw [h]
    exact h₂
  · exact h₁ μ hμ h

end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R3_H1_R1
