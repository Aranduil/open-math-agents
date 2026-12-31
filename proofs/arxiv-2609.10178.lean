import OMAStatements.S_arxiv_2609_10178
import Mathlib

open MeasureTheory

open OMA.S_arxiv_2609_10178 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_10178.main := by
  intro X _ μ _ R c B hc0 hc1 hR hbd hrow hcol f hf hfi hf2 hf0
  have hRu : ∀ u, Measurable (R u) := fun u => hR.comp measurable_prodMk_left
  have hRv : ∀ v, Measurable (fun u => R u v) := fun v => hR.comp measurable_prodMk_right
  have bi : ∀ h : X → ℝ, Measurable h → (∀ v, |h v| ≤ B) → Integrable h μ := fun h hm hb =>
    (integrable_const B).mono' hm.aestronglyMeasurable (.of_forall hb)
  have hB : ∀ u v, |R u v| ≤ B := fun u v =>
    (abs_of_nonneg (by linarith [(hbd u v).1])).le.trans (hbd u v).2
  have hS : ∀ u v, |R u v - c| ≤ B := fun u v =>
    abs_le.2 ⟨by linarith [(hbd u v).1, (hbd u v).2], by linarith [(hbd u v).1, (hbd u v).2]⟩
  have hrowS : ∀ u, ∫ v, (R u v - c) ∂μ = 1 - c := fun u => by
    rw [integral_sub (bi _ (hRu u) (hB u)) (integrable_const c), hrow u]; simp
  have hcolS : ∀ v, ∫ u, (R u v - c) ∂μ = 1 - c := fun v => by
    rw [integral_sub (bi _ (hRv v) fun u => hB u v) (integrable_const c), hcol v]; simp
  have hpt : ∀ u, (∫ v, R u v * f v ∂μ) ^ 2 ≤ (1 - c) * ∫ v, (R u v - c) * f v ^ 2 ∂μ := by
    intro u
    have bm : ∀ h : X → ℝ, Integrable h μ → Integrable (fun v => (R u v - c) * h v) μ :=
      fun h hh => hh.bdd_mul ((hRu u).sub_const c).aestronglyMeasurable (.of_forall (hS u))
    have iS := bi _ ((hRu u).sub_const c) (hS u)
    have i1 : Integrable (fun v => (R u v - c) * f v) μ := bm _ hfi
    have i2 : Integrable (fun v => (R u v - c) * f v ^ 2) μ := bm _ hf2
    have hI : ∫ v, R u v * f v ∂μ = ∫ v, (R u v - c) * f v ∂μ := by
      simpa [← add_mul, integral_const_mul, hf0] using integral_add i1 (hfi.const_mul c)
    have hs : (0 : ℝ) < 1 - c := by linarith
    set I := ∫ v, (R u v - c) * f v ∂μ
    set J := ∫ v, (R u v - c) * f v ^ 2 ∂μ
    set t := I / (1 - c)
    have ht : t * (1 - c) = I := div_mul_cancel₀ _ hs.ne'
    have h1 : 0 ≤ ∫ v, (R u v - c) * (f v - t) ^ 2 ∂μ :=
      integral_nonneg fun v => mul_nonneg (by linarith [(hbd u v).1]) (sq_nonneg _)
    have h2 : ∫ v, (R u v - c) * (f v - t) ^ 2 ∂μ = J - 2 * t * I + t ^ 2 * (1 - c) := by
      have e : ∀ v, (R u v - c) * (f v - t) ^ 2 =
          (R u v - c) * f v ^ 2 - (2 * t) * ((R u v - c) * f v) + t ^ 2 * (R u v - c) := fun v => by ring
      simp only [e]
      have j : Integrable (fun v => (R u v - c) * f v ^ 2 - 2 * t * ((R u v - c) * f v)) μ :=
        i2.sub (i1.const_mul _)
      rw [integral_add j (iS.const_mul _), integral_sub i2 (i1.const_mul _),
        integral_const_mul, integral_const_mul, hrowS u]
    have e2 : t ^ 2 * (1 - c) = t * I := by rw [← ht]; ring
    rw [hI]
    have e3 : (1 - c) * (t * I) = I ^ 2 := by rw [← ht]; ring
    linarith [mul_le_mul_of_nonneg_left (show t * I ≤ J by linarith) hs.le]
  have hH : Integrable (Function.uncurry fun u v => (R u v - c) * f v ^ 2) (μ.prod μ) :=
    (hf2.comp_snd μ).bdd_mul (hR.sub_const c).aestronglyMeasurable (.of_forall fun p => hS p.1 p.2)
  have hswap : ∫ u, ∫ v, (R u v - c) * f v ^ 2 ∂μ ∂μ = (1 - c) * ∫ v, f v ^ 2 ∂μ := by
    rw [integral_integral_swap hH, ← integral_const_mul]
    congr 1
    funext v
    rw [integral_mul_const, hcolS v]
  calc ∫ u, (∫ v, R u v * f v ∂μ) ^ 2 ∂μ
      ≤ ∫ u, (1 - c) * ∫ v, (R u v - c) * f v ^ 2 ∂μ ∂μ :=
        integral_mono_of_nonneg (.of_forall fun u => sq_nonneg _)
          (hH.integral_prod_left.const_mul _) (.of_forall hpt)
    _ = (1 - c) ^ 2 * ∫ v, f v ^ 2 ∂μ := by rw [integral_const_mul, hswap]; ring
