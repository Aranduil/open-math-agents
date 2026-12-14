import FormalConjectures.Wikipedia.Bloch

/-!
# Trivial upper bound, Gamma-ratio positivity, and Rademacher upper/lower split for the Landau constant

Reduces `Bloch.landauConstant_exact_value` by proving unconditionally:
1. The Rademacher target value `Γ(1/3) * Γ(5/6) / Γ(1/6)` is strictly positive.
2. The Landau constant satisfies `0 ≤ landauConstant ≤ 1` (testing the identity map on the unit
   disk and `0` in the defining supremum set).
3. Splits the exact-value equality into:
   * `H1`: Rademacher's upper bound `landauConstant ≤ Γ(1/3) * Γ(5/6) / Γ(1/6)` (1943).
   * `H2`: The open matching lower bound `Γ(1/3) * Γ(5/6) / Γ(1/6) ≤ landauConstant`.
-/

namespace OMA.R_Bloch_landauConstant_exact_value_R4

open Metric Bloch

private lemma rademacher_target_pos :
    0 < Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6) := by
  have h1 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have h2 : 0 < Real.Gamma (5 / 6) := Real.Gamma_pos_of_pos (by norm_num)
  have h3 : 0 < Real.Gamma (1 / 6) := Real.Gamma_pos_of_pos (by norm_num)
  exact div_pos (mul_pos h1 h2) h3

private lemma landauConstant_nonneg_and_le_one :
    0 ≤ landauConstant ∧ landauConstant ≤ 1 := by
  let S : Set ℝ := {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
    ∃ x, ball x B ⊆ f '' (ball 0 1)}
  have h0 : (0 : ℝ) ∈ S := by
    intro f _ _
    exact ⟨0, by simp⟩
  have hbdd : ∀ B ∈ S, B ≤ 1 := by
    intro B hB
    obtain ⟨x, hx⟩ := hB id differentiableOn_id (by simp)
    simp only [Set.image_id] at hx
    by_contra hgt
    push Not at hgt
    have hBpos : 0 < B := by linarith
    have hrad : B ≤ 1 := by
      have h1 : x + ((B + 1) / 2 : ℝ) ∈ ball x B := by
        rw [mem_ball, dist_eq_norm]
        have : x + ↑((B + 1) / 2) - x = ↑((B + 1) / 2) := by ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      have h2 : x - ((B + 1) / 2 : ℝ) ∈ ball x B := by
        rw [mem_ball, dist_eq_norm]
        have : x - ↑((B + 1) / 2) - x = -(↑((B + 1) / 2) : ℂ) := by ring
        rw [this, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      have hx1 : ‖x + ((B + 1) / 2 : ℝ)‖ < 1 := by
        simpa [mem_ball, dist_zero_right] using hx h1
      have hx2 : ‖x - ((B + 1) / 2 : ℝ)‖ < 1 := by
        simpa [mem_ball, dist_zero_right] using hx h2
      have htri : ‖(x + ((B + 1) / 2 : ℝ)) - (x - ((B + 1) / 2 : ℝ))‖ ≤
          ‖x + ((B + 1) / 2 : ℝ)‖ + ‖x - ((B + 1) / 2 : ℝ)‖ := norm_sub_le _ _
      have heq : (x + ((B + 1) / 2 : ℝ)) - (x - ((B + 1) / 2 : ℝ)) = ((B + 1 : ℝ) : ℂ) := by
        push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at htri
      linarith
    linarith
  have hbddAbove : BddAbove S := ⟨1, hbdd⟩
  exact ⟨le_csSup hbddAbove h0, csSup_le ⟨0, h0⟩ hbdd⟩

/-- Rademacher's upper bound for the Landau constant. -/
def H1 : Prop :=
  0 ≤ landauConstant → landauConstant ≤ 1 →
  0 < Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6) →
  landauConstant ≤ Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6)

/-- Open matching lower bound for the Landau constant. -/
def H2 : Prop :=
  0 ≤ landauConstant → landauConstant ≤ 1 →
  0 < Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6) →
  Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6) ≤ landauConstant

theorem main : H1 → H2 → type_of% @Bloch.landauConstant_exact_value := by
  intro h1 h2
  obtain ⟨hnn, hle1⟩ := landauConstant_nonneg_and_le_one
  have hpos := rademacher_target_pos
  exact le_antisymm (h1 hnn hle1 hpos) (h2 hnn hle1 hpos)

end OMA.R_Bloch_landauConstant_exact_value_R4
