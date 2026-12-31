import OMAReductions.R_wp_danzer_set_R2_H1_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.DanzerH1Step

open MeasureTheory Set
open scoped Pointwise

private lemma danzer_localize :
    ∀ d : ℕ, d % 2 = 0 → 2 ≤ d → ∃ ε : ℝ, 0 < ε ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K → IsCompact K → volume K = 1 →
        ∃ (j : ℕ) (L : Set (EuclideanSpace ℝ (Fin d))),
          L ⊆ K ∧ Convex ℝ L ∧ IsCompact L ∧ ENNReal.ofReal ε ≤ volume L ∧
          L ⊆ Metric.closedBall 0 (4 * 2 ^ j) ∧
          ∀ x ∈ L, j = 0 ∨ x ∉ Metric.ball 0 (2 ^ j) := by
  intro d _ _
  refine ⟨(1 / 4 : ℝ) ^ d, by positivity, ?_⟩
  intro K hK_conv hK_comp hK_vol
  have hK_ne : K.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty] at hK_vol
    exact zero_ne_one hK_vol
  obtain ⟨x₀, hx₀, hmax⟩ := hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
  by_cases hR : ‖x₀‖ ≤ 4
  · refine ⟨0, K, Subset.rfl, hK_conv, hK_comp, ?_, ?_, fun _ _ => Or.inl rfl⟩
    · rw [hK_vol, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (by positivity) (by norm_num))
    · intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      have hy_le : ‖y‖ ≤ ‖x₀‖ := hmax hy
      linarith [show (4 : ℝ) * 2 ^ (0 : ℕ) = 4 by norm_num]
  · push Not at hR
    have hR4 : (1 : ℝ) ≤ ‖x₀‖ / 4 := by linarith
    obtain ⟨n, hn_lo, hn_hi⟩ := exists_nat_pow_near hR4 (show (1 : ℝ) < 2 by norm_num)
    let j : ℕ := n + 1
    have hj_lo : 2 * (2 : ℝ) ^ j ≤ ‖x₀‖ := by
      dsimp only [j]
      rw [pow_succ]
      linarith
    have hj_hi : ‖x₀‖ ≤ 4 * (2 : ℝ) ^ j := by
      dsimp only [j]
      linarith
    let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y => (3 / 4 : ℝ) • x₀ + (1 / 4 : ℝ) • y
    let L : Set (EuclideanSpace ℝ (Fin d)) := f '' K
    have hL_sub : L ⊆ K := by
      rintro _ ⟨y, hy, rfl⟩
      exact hK_conv hx₀ hy (by norm_num) (by norm_num) (by norm_num)
    have hL_conv : Convex ℝ L := by
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
      refine ⟨a • y₁ + b • y₂, hK_conv hy₁ hy₂ ha hb hab, ?_⟩
      dsimp only [f]
      rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        smul_smul, smul_smul]
      have h1 : (a * (3 / 4 : ℝ)) • x₀ + (b * (3 / 4 : ℝ)) • x₀ = (3 / 4 : ℝ) • x₀ := by
        rw [← add_smul, ← add_mul, hab, one_mul]
      have h2 : a * (1 / 4 : ℝ) = (1 / 4 : ℝ) * a := mul_comm a (1 / 4)
      have h3 : b * (1 / 4 : ℝ) = (1 / 4 : ℝ) * b := mul_comm b (1 / 4)
      rw [h2, h3]
      abel_nf
      rw [← h1]
      abel
    have hL_comp : IsCompact L := hK_comp.image (by fun_prop)
    have hL_vol : ENNReal.ofReal ((1 / 4 : ℝ) ^ d) ≤ volume L := by
      have hL_eq : L = (fun z => (3 / 4 : ℝ) • x₀ + z) '' ((fun y => (1 / 4 : ℝ) • y) '' K) := by
        ext z
        simp only [L, f, mem_image]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨(1 / 4 : ℝ) • y, ⟨y, hy, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨y, hy, rfl⟩
      rw [hL_eq]
      have htrans : volume ((fun z => (3 / 4 : ℝ) • x₀ + z) '' ((fun y => (1 / 4 : ℝ) • y) '' K)) =
          volume ((fun y => (1 / 4 : ℝ) • y) '' K) := by
        have hpre : (fun z => (3 / 4 : ℝ) • x₀ + z) '' ((fun y => (1 / 4 : ℝ) • y) '' K) =
            (fun z => -((3 / 4 : ℝ) • x₀) + z) ⁻¹' ((fun y => (1 / 4 : ℝ) • y) '' K) := by
          ext z
          simp only [mem_image, mem_preimage]
          constructor
          · rintro ⟨w, hw, rfl⟩
            simpa using hw
          · intro hz
            exact ⟨-((3 / 4 : ℝ) • x₀) + z, hz, by abel⟩
        rw [hpre, measure_preimage_add]
      rw [htrans]
      have hsmul := MeasureTheory.Measure.addHaar_smul_of_nonneg
        (volume : Measure (EuclideanSpace ℝ (Fin d))) (by norm_num : (0 : ℝ) ≤ 1 / 4) K
      have himg : ((fun y : EuclideanSpace ℝ (Fin d) => (1 / 4 : ℝ) • y) '' K) = (1 / 4 : ℝ) • K := rfl
      rw [himg, hsmul, hK_vol, mul_one, finrank_euclideanSpace_fin]
    have hL_ball : L ⊆ Metric.closedBall 0 (4 * 2 ^ j) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hy_le : ‖y‖ ≤ ‖x₀‖ := hmax hy
      have htri : ‖f y‖ ≤ ‖(3 / 4 : ℝ) • x₀‖ + ‖(1 / 4 : ℝ) • y‖ := norm_add_le _ _
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)] at htri
      linarith
    have hL_out : ∀ x ∈ L, j = 0 ∨ x ∉ Metric.ball 0 (2 ^ j) := by
      rintro _ ⟨y, hy, rfl⟩
      right
      rw [Metric.mem_ball, dist_zero_right, not_lt]
      have hy_le : ‖y‖ ≤ ‖x₀‖ := hmax hy
      have hsplit : (3 / 4 : ℝ) • x₀ = f y + (-((1 / 4 : ℝ) • y)) := by
        dsimp only [f]; abel
      have htri : ‖(3 / 4 : ℝ) • x₀‖ ≤ ‖f y‖ + ‖-((1 / 4 : ℝ) • y)‖ := by
        rw [hsplit]; exact norm_add_le _ _
      rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
        Real.norm_of_nonneg (by norm_num)] at htri
      linarith
    exact ⟨j, L, hL_sub, hL_conv, hL_comp, hL_vol, hL_ball, hL_out⟩

end OMA.DanzerH1Step

theorem OMA.solution : OMA.R_wp_danzer_set_R2_H1_R1.H1 :=
  OMA.DanzerH1Step.danzer_localize
