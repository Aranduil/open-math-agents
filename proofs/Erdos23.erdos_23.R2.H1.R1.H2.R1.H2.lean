import OMAReductions.R_Erdos23_erdos_23_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @iKzN
-- Finite alternative for the weighted cut reduction of @para1lel and @aptimass.
-- This is a form of Gordan's alternative, via Mathlib's geometric Hahn-Banach theorem.
-- Work with all ordered differences on the support. No positivity of w is needed.
open Finset

namespace E23Differences

lemma mixture {T U : Type} [Fintype T] (s : Finset T) (D : T → U → ℝ)
    (h : (0 : U → ℝ) ∈ convexHull ℝ (D '' (s : Set T))) :
    ∃ p : T → ℝ, (∀ t, 0 ≤ p t) ∧ ∑ t, p t = 1 ∧
      (∀ t, p t ≠ 0 → t ∈ s) ∧ ∑ t, p t • D t = 0 := by
  classical
  let C : Set (U → ℝ) := {x | ∃ p : T → ℝ, (∀ t, 0 ≤ p t) ∧ ∑ t, p t = 1 ∧
    (∀ t, p t ≠ 0 → t ∈ s) ∧ ∑ t, p t • D t = x}
  have sub : D '' (s : Set T) ⊆ C := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨fun i => if i = t then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split <;> simp
    · simp
    · intro i hi
      by_cases e : i = t
      · exact e.symm ▸ (show t ∈ s from ht)
      · simp [e] at hi
    · simp [ite_smul]
  have cv : Convex ℝ C := by
    rintro x ⟨p, hp, sp, tp, rfl⟩ y ⟨q, hq, sq, tq, rfl⟩ a b ha hb hab
    refine ⟨fun t => a * p t + b * q t, ?_, ?_, ?_, ?_⟩
    · exact fun t => add_nonneg (mul_nonneg ha (hp t)) (mul_nonneg hb (hq t))
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, sp, sq, mul_one, mul_one, hab]
    · intro t hne
      by_contra ht
      have ep : p t = 0 := Classical.byContradiction fun hp' => ht (tp t hp')
      have eq : q t = 0 := Classical.byContradiction fun hq' => ht (tq t hq')
      simp [ep, eq] at hne
    · simp only [add_smul, mul_smul, sum_add_distrib, smul_sum]
  exact (convexHull_min sub cv) h

end E23Differences

theorem OMA.solution : OMA.R_Erdos23_erdos_23_R2_H1_R1_H2_R1.H2 := by
  classical
  intro V T _ _ w b s h
  let U := {i : V // w i ≠ 0}
  let col : V → U × U → ℝ := fun i a =>
    (if i = a.1.val then 1 else 0) - (if i = a.2.val then 1 else 0)
  let D : T → U × U → ℝ := fun t => ∑ i, b t i • col i
  have hc : ∑ i, col i = 0 := by
    funext a
    simp [Finset.sum_apply, col, sum_sub_distrib]
  have hD (t : T) (a : U × U) : D t a = b t a.1.val - b t a.2.val := by
    simp [D, Finset.sum_apply, col, mul_sub, sum_sub_distrib]
  have hzero : (0 : U × U → ℝ) ∈ convexHull ℝ (D '' (s : Set T)) := by
    by_contra hn
    obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ _) ((s.finite_toSet.image D).isClosed_convexHull ℝ) hn
    rw [map_zero] at hu
    let z := fun i => f (col i)
    have hz : ∑ i, z i = 0 := by
      unfold z
      rw [← map_sum, hc, map_zero]
    have hs (i) (hi : w i = 0) : z i = 0 := by
      have e : col i = 0 := by
        funext a
        have h₁ : i ≠ a.1.val := fun e => a.1.property (e ▸ hi)
        have h₂ : i ≠ a.2.val := fun e => a.2.property (e ▸ hi)
        simp [col, h₁, h₂]
      exact (congrArg f e).trans (map_zero f)
    obtain ⟨t, ht, hle⟩ := h z hz hs
    have pos := hu.trans (hf (D t) (subset_convexHull ℝ _ ⟨t, ht, rfl⟩))
    apply (not_lt.mpr hle)
    simpa only [D, z, map_sum, map_smul, smul_eq_mul, mul_comm] using pos
  obtain ⟨p, hp, sp, tp, ep⟩ := E23Differences.mixture s D hzero
  by_cases hw : ∃ i, w i ≠ 0
  · obtain ⟨j, hj⟩ := hw
    refine ⟨p, ∑ t, p t * b t j, hp, sp, tp, ?_⟩
    intro i hi
    have he := congrFun ep (⟨i, hi⟩, ⟨j, hj⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hD, mul_sub, sum_sub_distrib,
      Pi.zero_apply] at he
    exact sub_eq_zero.mp he
  · exact ⟨p, 0, hp, sp, tp, fun i hi => (hw ⟨i, hi⟩).elim⟩
