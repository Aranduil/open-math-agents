import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_hauptmodulThree_of_not_modRepIsIrreducible.lean
-- Translation of the division root adapted from Fermat's Last Theorem in Lean 4.
-- Copyright 2026 Anthropic, PBC. Apache-2.0.

namespace X15

open Polynomial WeierstrassCurve

/-- With the division root at zero, the parameter is Δ / b₆². -/
private lemma three_at_zero (E : WeierstrassCurve ℚ) (hΔ : E.Δ ≠ 0) (h₈ : E.b₈ = 0) :
    ∃ u : ℚ, (u + 27) * (u + 3) ^ 3 * E.Δ = E.c₄ ^ 3 * u := by
  have hb : E.b₂ * E.b₆ = E.b₄ ^ 2 := by
    linear_combination 4 * h₈ - E.b_relation
  have hd : E.Δ = E.b₄ ^ 3 - 27 * E.b₆ ^ 2 := by
    rw [WeierstrassCurve.Δ, h₈]
    linear_combination 9 * E.b₄ * hb
  have hn : E.b₆ ≠ 0 := by
    intro hz
    have h₄ : E.b₄ = 0 := sq_eq_zero_iff.mp (by rw [← hb, hz, mul_zero])
    exact hΔ (by simp [hd, h₄, hz])
  let u := E.Δ / E.b₆ ^ 2
  have hu : u * E.b₆ ^ 2 = E.Δ := div_mul_cancel₀ _ (pow_ne_zero 2 hn)
  have h₂₇ : (u + 27) * E.b₆ ^ 2 = E.b₄ ^ 3 := by
    linear_combination hu + hd
  have h₃ : E.b₄ * (u + 3) = E.c₄ := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    rw [WeierstrassCurve.c₄]
    linear_combination E.b₄ * h₂₇ - (E.b₂ * E.b₆ + E.b₄ ^ 2) * hb
  refine ⟨u, ?_⟩
  calc
    _ = ((u + 27) * E.b₆ ^ 2) * (u + 3) ^ 3 * u := by rw [← hu]; ring
    _ = _ := by rw [h₂₇, ← mul_pow, h₃]

theorem three : ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0) →
    ∃ u : ℚ, (u + 27) * (u + 3) ^ 3 * (W.Δ : ℚ) = (W.c₄ : ℚ) ^ 3 * u := by
  rintro W hΔ ⟨x, hx⟩
  let C : VariableChange ℚ := ⟨1, x, 0, 0⟩
  have h₈ : (C • W.baseChange ℚ).b₈ = 0 := by
    rw [variableChange_b₈]
    simp only [C, inv_one, Units.val_one, one_pow, one_mul]
    simp only [Ψ₃, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat] at hx
    linear_combination hx
  have hd : (C • W.baseChange ℚ).Δ = (W.Δ : ℚ) := by
    rw [variableChange_Δ]
    simp [C, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hc : (C • W.baseChange ℚ).c₄ = (W.c₄ : ℚ) := by
    rw [variableChange_c₄]
    simp [C, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
  have hn : (C • W.baseChange ℚ).Δ ≠ 0 := by
    rw [hd]
    exact Int.cast_ne_zero.mpr hΔ
  obtain ⟨u, hu⟩ := three_at_zero _ hn h₈
  rw [hd, hc] at hu
  exact ⟨u, hu⟩

end X15

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := X15.three
