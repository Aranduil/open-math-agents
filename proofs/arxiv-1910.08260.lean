import OMAStatements.S_arxiv_1910_08260
import Mathlib
open OMA.S_arxiv_1910_08260

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_08260.main := by
  intro x y dx dy t₀ t₁ a b ht ha hb hx₀ hy₀ hx₁ hy₁ hx hy hxneg hypos
  dsimp only
  have hanti : StrictAntiOn x (Set.Icc t₀ t₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc t₀ t₁)
      (fun t hm => (hx t hm).continuousAt.continuousWithinAt) ?_
    intro t hm
    have hmem : t ∈ Set.Icc t₀ t₁ := interior_subset hm
    rw [(hx t hmem).deriv]
    exact hxneg t hmem
  have hinc : StrictMonoOn y (Set.Icc t₀ t₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t₀ t₁)
      (fun t hm => (hy t hm).continuousAt.continuousWithinAt) ?_
    intro t hm
    have hmem : t ∈ Set.Icc t₀ t₁ := interior_subset hm
    rw [(hy t hmem).deriv]
    exact hypos t hmem
  let f : ℝ → ℝ := fun t => y t - x t
  have hf : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt f (dy t - dx t) t := by
    rw [Set.uIcc_of_le ht.le]
    intro t hm
    exact (hy t hm).sub (hx t hm)
  have hmono : MonotoneOn f (Set.uIcc t₀ t₁) := by
    rw [Set.uIcc_of_le ht.le]
    intro s hs t hm hst
    exact sub_le_sub (hinc.monotoneOn hs hm hst) (hanti.antitoneOn hs hm hst)
  trans ∫ t in t₀..t₁, deriv f t
  · apply intervalIntegral.integral_congr
    intro t hm
    rw [(hf t hm).deriv]
    have hmem : t ∈ Set.Icc t₀ t₁ := Set.uIcc_of_le ht.le ▸ hm
    have hleft : t₀ ∈ Set.Icc t₀ t₁ := ⟨le_rfl, ht.le⟩
    have hright : t₁ ∈ Set.Icc t₀ t₁ := ⟨ht.le, le_rfl⟩
    have hdx := hxneg t hmem
    have hdy := hypos t hmem
    have hy_nonneg : 0 ≤ y t := by
      rw [← hy₀]
      exact hinc.monotoneOn hleft hmem hmem.1
    have hΔ : 0 < x t * dy t - dx t * y t := by
      by_cases hlt : t < t₁
      · have hx_pos : 0 < x t := by
          rw [← hx₁]
          exact hanti hmem hright hlt
        exact sub_pos.mpr
          ((mul_nonpos_of_nonpos_of_nonneg hdx.le hy_nonneg).trans_lt (mul_pos hx_pos hdy))
      · have heq : t = t₁ := le_antisymm hmem.2 (le_of_not_gt hlt)
        rw [heq, hx₁, hy₁, zero_mul, zero_sub]
        exact neg_pos.mpr (mul_neg_of_neg_of_pos (hxneg t₁ hright) hb)
    field_simp [ne_of_gt hΔ, ne_of_gt hdy, ne_of_lt hdx]
    ring
  · rw [intervalIntegral.integral_deriv_eq_sub
      (fun t hm => (hf t hm).differentiableAt) hmono.intervalIntegrable_deriv]
    dsimp [f]
    rw [hx₀, hx₁, hy₀, hy₁]
    ring
