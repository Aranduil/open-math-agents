import OMAReductions.R_mo_257697_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_257697_R1_H2_R1_H1

open OMA.S_mo_257697 Filter Topology
open scoped ContDiff

-- Section 0: Dimension 1 contradiction with MaximalAt
private lemma curvatureComponent_fin1 (g : Coefficients 1) (x : Point 1) (l i j k : Fin 1) :
    curvatureComponent g x l i j k = 0 := by
  have hij : i = j := Subsingleton.elim i j
  subst hij
  simp [curvatureComponent]

private lemma case_dim1 (X : Type) [TopologicalSpace X]
    (A : Atlas 1 X) (T : ℝ) (g : ℝ → X → Coefficients 1)
    (hT : 0 < T) (hmax : MaximalAt A T g) : False := by
  obtain ⟨⟨hsm, hcd, hflow⟩, hnoext⟩ := hmax
  have hconst : ∀ t ∈ Set.Ico 0 T, ∀ a u, u ∈ (A a).target → g t a u = g 0 a u := by
    intro t ht a u hu
    ext j k
    have hderiv0 : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt (fun r => g r a u j k) 0 (Set.Ico 0 T) s := by
      intro s hs
      have h := hflow s hs a u hu j k
      simpa [curvatureComponent_fin1] using h
    have hcont : ContinuousOn (fun r => g r a u j k) (Set.Ico 0 T) := fun s hs =>
      (hderiv0 s hs).continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun r => g r a u j k) (interior (Set.Ico 0 T)) := by
      intro s hs
      have hs' : s ∈ Set.Ico 0 T := interior_subset hs
      exact (hderiv0 s hs').differentiableWithinAt.mono interior_subset
    have hdle : ∀ s ∈ interior (Set.Ico 0 T), deriv (fun r => g r a u j k) s ≤ 0 := by
      intro s hs
      have hs' : s ∈ Set.Ico 0 T := interior_subset hs
      have hmem : Set.Ico 0 T ∈ 𝓝 s := mem_interior_iff_mem_nhds.mp hs
      rw [((hderiv0 s hs').hasDerivAt hmem).deriv]
    have hdge : ∀ s ∈ interior (Set.Ico 0 T), 0 ≤ deriv (fun r => g r a u j k) s := by
      intro s hs
      have hs' : s ∈ Set.Ico 0 T := interior_subset hs
      have hmem : Set.Ico 0 T ∈ 𝓝 s := mem_interior_iff_mem_nhds.mp hs
      rw [((hderiv0 s hs').hasDerivAt hmem).deriv]
    have hle := (convex_Ico 0 T).image_sub_le_mul_sub_of_deriv_le hcont hdiff hdle
      0 ⟨le_rfl, hT⟩ t ht ht.1
    have hge := (convex_Ico 0 T).mul_sub_le_image_sub_of_le_deriv hcont hdiff hdge
      0 ⟨le_rfl, hT⟩ t ht ht.1
    linarith
  apply hnoext
  refine ⟨T + 1, fun _ => g 0, by linarith, ?_, ?_⟩
  · refine ⟨fun t _ => hsm 0 ⟨le_rfl, hT⟩, ?_, ?_⟩
    · intro a i j
      have h0 : ContDiffOn ℝ ∞ (fun u => g 0 a u i j) (A a).target :=
        (hsm 0 ⟨le_rfl, hT⟩).1 a i j
      exact h0.comp contDiffOn_snd (fun w hw => hw.2)
    · intro t _ a u _ j k
      simpa [curvatureComponent_fin1] using
        hasDerivWithinAt_const t (Set.Ico 0 (T + 1)) (g 0 a u j k)
  · intro t ht a u hu
    exact (hconst t ht a u hu).symm

-- Section 1: Basic calculus helpers for partialAt on Point 2
private lemma partialAt_eq_of_hasFDerivAt {f : Point 2 → ℝ} {L : Point 2 →L[ℝ] ℝ} {x : Point 2}
    (hf : HasFDerivAt f L x) (i : Fin 2) :
    partialAt f x i = L (Pi.single i 1) := by
  simp [partialAt, hf.fderiv]

private lemma partialAt_congr_of_eventuallyEq {f₁ f₂ : Point 2 → ℝ} {x : Point 2}
    (h : f₁ =ᶠ[𝓝 x] f₂) (i : Fin 2) :
    partialAt f₁ x i = partialAt f₂ x i := by
  simp only [partialAt, h.fderiv_eq]

private lemma partialAt_add {f₁ f₂ : Point 2 → ℝ} {x : Point 2}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) (i : Fin 2) :
    partialAt (fun y => f₁ y + f₂ y) x i = partialAt f₁ x i + partialAt f₂ x i := by
  have h := (h₁.hasFDerivAt.fun_add h₂.hasFDerivAt).fderiv
  simp [partialAt, h]

private lemma partialAt_sub {f₁ f₂ : Point 2 → ℝ} {x : Point 2}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) (i : Fin 2) :
    partialAt (fun y => f₁ y - f₂ y) x i = partialAt f₁ x i - partialAt f₂ x i := by
  have h := (h₁.hasFDerivAt.fun_sub h₂.hasFDerivAt).fderiv
  simp [partialAt, h]

private lemma partialAt_neg {f : Point 2 → ℝ} {x : Point 2}
    (h : DifferentiableAt ℝ f x) (i : Fin 2) :
    partialAt (fun y => -f y) x i = -partialAt f x i := by
  have h' := h.hasFDerivAt.fun_neg.fderiv
  simp [partialAt, h']

private lemma partialAt_const (c : ℝ) (x : Point 2) (i : Fin 2) :
    partialAt (fun _ => c) x i = 0 := by
  simp [partialAt]

private lemma partialAt_mul {f₁ f₂ : Point 2 → ℝ} {x : Point 2}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) (i : Fin 2) :
    partialAt (fun y => f₁ y * f₂ y) x i =
      partialAt f₁ x i * f₂ x + f₁ x * partialAt f₂ x i := by
  have h := (h₁.hasFDerivAt.fun_mul h₂.hasFDerivAt).fderiv
  simp [partialAt, h]; ring

private lemma partialAt_const_mul (c : ℝ) {f : Point 2 → ℝ} {x : Point 2}
    (h : DifferentiableAt ℝ f x) (i : Fin 2) :
    partialAt (fun y => c * f y) x i = c * partialAt f x i := by
  have h' := (h.hasFDerivAt.const_mul c).fderiv
  simp [partialAt, h']

private lemma partialAt_div_const {f : Point 2 → ℝ} {x : Point 2} (c : ℝ)
    (h : DifferentiableAt ℝ f x) (i : Fin 2) :
    partialAt (fun y => f y / c) x i = partialAt f x i / c := by
  have h' := (h.hasFDerivAt.mul_const c⁻¹).fderiv
  simp only [div_eq_mul_inv, partialAt]
  rw [h']
  simp [mul_comm]

private lemma partialAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → Point 2 → ℝ} {x : Point 2}
    (h : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (i : Fin 2) :
    partialAt (fun y => ∑ a ∈ s, f a y) x i = ∑ a ∈ s, partialAt (f a) x i := by
  have h' := (HasFDerivAt.fun_sum (u := s) (fun a ha => (h a ha).hasFDerivAt)).fderiv
  simp [partialAt, h']

private lemma partialAt_exp {f : Point 2 → ℝ} {x : Point 2}
    (h : DifferentiableAt ℝ f x) (i : Fin 2) :
    partialAt (fun y => Real.exp (f y)) x i = Real.exp (f x) * partialAt f x i := by
  have h' := (h.hasFDerivAt.exp).fderiv
  simp [partialAt, h']

private lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

private lemma partialAt_comm {f : Point 2 → ℝ} {x : Point 2}
    (hf : ContDiffAt ℝ ∞ f x) (i j : Fin 2) :
    partialAt (fun y => partialAt f y j) x i = partialAt (fun y => partialAt f y i) x j := by
  have hsymm := hf.isSymmSndFDerivAt (by simp; exact two_le_infty)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
  have h1 : partialAt (fun y => partialAt f y j) x i =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
    let ev : (Point 2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)
    have ha : HasFDerivAt (fun y => fderiv ℝ f y (Pi.single j 1))
        (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      ev.hasFDerivAt.comp x hdiff.hasFDerivAt
    exact partialAt_eq_of_hasFDerivAt ha i
  have h2 : partialAt (fun y => partialAt f y i) x j =
      fderiv ℝ (fderiv ℝ f) x (Pi.single j 1) (Pi.single i 1) := by
    let ev : (Point 2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
    have ha : HasFDerivAt (fun y => fderiv ℝ f y (Pi.single i 1))
        (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      ev.hasFDerivAt.comp x hdiff.hasFDerivAt
    exact partialAt_eq_of_hasFDerivAt ha j
  rw [h1, h2]
  exact hsymm (Pi.single i 1) (Pi.single j 1)

private lemma contDiffOn_partialAt {U : Set (Point 2)} (hU : IsOpen U) {f : Point 2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun y => partialAt f y i) U := by
  have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ f U) U :=
    hf.fderivWithin hU.uniqueDiffOn (by simp)
  let ev : (Point 2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
  have h2 : ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ f U y (Pi.single i 1)) U :=
    ev.contDiff.comp_contDiffOn h1
  refine h2.congr fun y hy => ?_
  simp [partialAt, fderivWithin_of_isOpen hU hy]

private lemma contDiffOn_spatial_partial {U : Set (Point 2)} (hU : IsOpen U) {T : ℝ} (_hT : 0 < T)
    {f : ℝ × Point 2 → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ico 0 T ×ˢ U)) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun w : ℝ × Point 2 => partialAt (fun y => f (w.1, y)) w.2 i)
      (Set.Ico 0 T ×ˢ U) := by
  let S := Set.Ico 0 T ×ˢ U
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Ico 0 T).prod hU.uniqueDiffOn
  have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ f S) S := hf.fderivWithin hS (by simp)
  let ev : (ℝ × Point 2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single i 1)
  have h2 : ContDiffOn ℝ ∞ (fun w => fderivWithin ℝ f S w (0, Pi.single i 1)) S :=
    ev.contDiff.comp_contDiffOn h1
  refine h2.congr fun w hw => ?_
  have hfw : HasFDerivWithinAt f (fderivWithin ℝ f S w) S w :=
    (hf.differentiableOn (by simp) w hw).hasFDerivWithinAt
  have hι : HasFDerivWithinAt (fun y : Point 2 => (w.1, y))
      (ContinuousLinearMap.inr ℝ ℝ (Point 2)) U w.2 :=
    ((hasFDerivAt_const w.1 w.2).prodMk (hasFDerivAt_id w.2)).hasFDerivWithinAt
  have hmaps : Set.MapsTo (fun y : Point 2 => (w.1, y)) U S := fun _ hy => ⟨hw.1, hy⟩
  have hcomp : HasFDerivWithinAt (fun y => f (w.1, y))
      ((fderivWithin ℝ f S w).comp (ContinuousLinearMap.inr ℝ ℝ (Point 2))) U w.2 :=
    hfw.comp w.2 hι hmaps
  have hcomp' : HasFDerivAt (fun y => f (w.1, y))
      ((fderivWithin ℝ f S w).comp (ContinuousLinearMap.inr ℝ ℝ (Point 2))) w.2 :=
    hcomp.hasFDerivAt (hU.mem_nhds hw.2)
  rw [partialAt_eq_of_hasFDerivAt hcomp' i]
  rfl

-- Commuting time derivative and spatial coordinate derivatives on open interior
private lemma hasDerivAt_spatial_partial_comm {f : ℝ × Point 2 → ℝ} {t : ℝ} {x : Point 2}
    (hf : ContDiffAt ℝ ∞ f (t, x)) (i : Fin 2) :
    HasDerivAt (fun s => partialAt (fun y => f (s, y)) x i)
      (partialAt (fun y => deriv (fun s => f (s, y)) t) x i) t := by
  have hsymm := hf.isSymmSndFDerivAt (by simp; exact two_le_infty)
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) (t, x) := hf.fderiv_right (m := ∞) (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) (t, x) := hfd.differentiableAt (by simp)
  have hev : ∀ᶠ w : ℝ × Point 2 in 𝓝 (t, x), DifferentiableAt ℝ f w := by
    have hf1 : ContDiffAt ℝ 1 f (t, x) := hf.of_le (WithTop.coe_le_coe.mpr le_top)
    filter_upwards [hf1.eventually (by simp)] with w hw
    exact hw.differentiableAt one_ne_zero
  have hpart_eq : ∀ᶠ s in 𝓝 t,
      partialAt (fun y => f (s, y)) x i = fderiv ℝ f (s, x) (0, Pi.single i 1) := by
    have hcont : ContinuousAt (fun s : ℝ => (s, x)) t := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.preimage_mem_nhds hev] with s hs
    have hι : HasFDerivAt (fun y : Point 2 => (s, y)) (ContinuousLinearMap.inr ℝ ℝ (Point 2)) x :=
      (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
    exact partialAt_eq_of_hasFDerivAt (hs.hasFDerivAt.comp x hι) i
  have hderiv_eq : ∀ᶠ y in 𝓝 x,
      deriv (fun s => f (s, y)) t = fderiv ℝ f (t, y) (1, 0) := by
    have hcont : ContinuousAt (fun y : Point 2 => (t, y)) x := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.preimage_mem_nhds hev] with y hy
    have hι : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : Point 2)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    exact (hy.hasFDerivAt.comp_hasDerivAt t hι).deriv
  have hLHS : HasDerivAt (fun s => fderiv ℝ f (s, x) (0, Pi.single i 1))
      (fderiv ℝ (fderiv ℝ f) (t, x) (1, 0) (0, Pi.single i 1)) t := by
    let ev : (ℝ × Point 2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single i 1)
    have h1 : HasFDerivAt (fun w => fderiv ℝ f w (0, Pi.single i 1))
        (ev.comp (fderiv ℝ (fderiv ℝ f) (t, x))) (t, x) :=
      ev.hasFDerivAt.comp (t, x) hdiff.hasFDerivAt
    have hι : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : Point 2)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact h1.comp_hasDerivAt t hι
  have hRHS : partialAt (fun y => fderiv ℝ f (t, y) (1, 0)) x i =
      fderiv ℝ (fderiv ℝ f) (t, x) (0, Pi.single i 1) (1, 0) := by
    let ev : (ℝ × Point 2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Point 2))
    have h1 : HasFDerivAt (fun w => fderiv ℝ f w (1, 0))
        (ev.comp (fderiv ℝ (fderiv ℝ f) (t, x))) (t, x) :=
      ev.hasFDerivAt.comp (t, x) hdiff.hasFDerivAt
    have hι : HasFDerivAt (fun y : Point 2 => (t, y)) (ContinuousLinearMap.inr ℝ ℝ (Point 2)) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    exact partialAt_eq_of_hasFDerivAt (h1.comp x hι) i
  have hval : partialAt (fun y => deriv (fun s => f (s, y)) t) x i =
      fderiv ℝ (fderiv ℝ f) (t, x) (1, 0) (0, Pi.single i 1) := by
    rw [partialAt_congr_of_eventuallyEq hderiv_eq i, hRHS]
    exact hsymm (0, Pi.single i 1) (1, 0)
  rw [hval]
  exact hLHS.congr_of_eventuallyEq hpart_eq

-- Section 2: 2x2 Matrix PosDef & inverse helpers
private lemma posDef_symm {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) (i j : Fin 2) :
    M i j = M j i := by
  have := congr_fun (congr_fun hM.isHermitian.eq j) i
  simpa using this

private lemma posDef_diag_pos {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) (i : Fin 2) :
    0 < M i i := by
  have hne : (Pi.single i (1 : ℝ) : Fin 2 → ℝ) ≠ 0 := by
    intro heq
    have := congr_fun heq i
    simp at this
  have h := hM.re_dotProduct_pos hne
  fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h

private lemma posDef_det_pos {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    0 < M.det := hM.det_pos

private lemma posDef_inv_symm {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) (i j : Fin 2) :
    M⁻¹ i j = M⁻¹ j i := posDef_symm hM.inv i j

private lemma posDef_mul_inv {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr (ne_of_gt hM.det_pos))

private lemma posDef_inv_mul {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr (ne_of_gt hM.det_pos))

private lemma posDef_inv_mul_apply {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) (i j : Fin 2) :
    ∑ k : Fin 2, M⁻¹ i k * M k j = if i = j then 1 else 0 := by
  have h := congr_fun (congr_fun (posDef_inv_mul hM) i) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

private lemma posDef_mul_inv_apply {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) (i j : Fin 2) :
    ∑ k : Fin 2, M i k * M⁻¹ k j = if i = j then 1 else 0 := by
  have h := congr_fun (congr_fun (posDef_mul_inv hM) i) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

private lemma inv_fin2_apply {M : Matrix (Fin 2) (Fin 2) ℝ} (_hM : M.PosDef) :
    M⁻¹ 0 0 = M 1 1 / (M 0 0 * M 1 1 - M 0 1 * M 1 0) ∧
    M⁻¹ 0 1 = -M 0 1 / (M 0 0 * M 1 1 - M 0 1 * M 1 0) ∧
    M⁻¹ 1 0 = -M 1 0 / (M 0 0 * M 1 1 - M 0 1 * M 1 0) ∧
    M⁻¹ 1 1 = M 0 0 / (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  have hdet : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
  have hinv : M⁻¹ = (M.det)⁻¹ • M.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv, hdet]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.adjugate_fin_two, div_eq_inv_mul]

private lemma contDiffOn_inv_entry {U : Set (Point 2)} {g : Coefficients 2}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun u => g u i j) U)
    (hpos : ∀ u ∈ U, (g u).PosDef) (j k : Fin 2) :
    ContDiffOn ℝ ∞ (fun u => (g u)⁻¹ j k) U := by
  have hdet_cd : ContDiffOn ℝ ∞ (fun u => g u 0 0 * g u 1 1 - g u 0 1 * g u 1 0) U :=
    ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  have hdet_ne : ∀ u ∈ U, g u 0 0 * g u 1 1 - g u 0 1 * g u 1 0 ≠ 0 := fun u hu => by
    have := (hpos u hu).det_pos
    rw [Matrix.det_fin_two] at this
    exact ne_of_gt this
  fin_cases j <;> fin_cases k
  · exact ((hg 1 1).div hdet_cd hdet_ne).congr fun u hu => (inv_fin2_apply (hpos u hu)).1
  · exact ((hg 0 1).neg.div hdet_cd hdet_ne).congr fun u hu => (inv_fin2_apply (hpos u hu)).2.1
  · exact ((hg 1 0).neg.div hdet_cd hdet_ne).congr fun u hu => (inv_fin2_apply (hpos u hu)).2.2.1
  · exact ((hg 0 0).div hdet_cd hdet_ne).congr fun u hu => (inv_fin2_apply (hpos u hu)).2.2.2

private lemma contDiffOn_inv_entry_prod {T : ℝ} {U : Set (Point 2)} {g : ℝ → Coefficients 2}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun w : ℝ × Point 2 => g w.1 w.2 i j) (Set.Ico 0 T ×ˢ U))
    (hpos : ∀ w ∈ Set.Ico 0 T ×ˢ U, (g w.1 w.2).PosDef) (j k : Fin 2) :
    ContDiffOn ℝ ∞ (fun w : ℝ × Point 2 => (g w.1 w.2)⁻¹ j k) (Set.Ico 0 T ×ˢ U) := by
  have hdet_cd : ContDiffOn ℝ ∞
      (fun w : ℝ × Point 2 => g w.1 w.2 0 0 * g w.1 w.2 1 1 - g w.1 w.2 0 1 * g w.1 w.2 1 0)
      (Set.Ico 0 T ×ˢ U) :=
    ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  have hdet_ne : ∀ w ∈ Set.Ico 0 T ×ˢ U,
      g w.1 w.2 0 0 * g w.1 w.2 1 1 - g w.1 w.2 0 1 * g w.1 w.2 1 0 ≠ 0 := fun w hw => by
    have := (hpos w hw).det_pos
    rw [Matrix.det_fin_two] at this
    exact ne_of_gt this
  fin_cases j <;> fin_cases k
  · exact ((hg 1 1).div hdet_cd hdet_ne).congr fun w hw => (inv_fin2_apply (hpos w hw)).1
  · exact ((hg 0 1).neg.div hdet_cd hdet_ne).congr fun w hw => (inv_fin2_apply (hpos w hw)).2.1
  · exact ((hg 1 0).neg.div hdet_cd hdet_ne).congr fun w hw => (inv_fin2_apply (hpos w hw)).2.2.1
  · exact ((hg 0 0).div hdet_cd hdet_ne).congr fun w hw => (inv_fin2_apply (hpos w hw)).2.2.2

private lemma contDiffOn_christoffel {U : Set (Point 2)} (hU : IsOpen U) {g : Coefficients 2}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun u => g u i j) U)
    (hpos : ∀ u ∈ U, (g u).PosDef) (l i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun u => christoffel g u l i j) U := by
  unfold christoffel
  refine (ContDiffOn.sum fun k _ => ?_).div_const 2
  exact (contDiffOn_inv_entry hg hpos l k).mul
    (((contDiffOn_partialAt hU (hg j k) i).add (contDiffOn_partialAt hU (hg i k) j)).sub
      (contDiffOn_partialAt hU (hg i j) k))

private lemma partialAt_inv_matrix {U : Set (Point 2)} (hU : IsOpen U) {g : Coefficients 2}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun u => g u i j) U)
    (hpos : ∀ u ∈ U, (g u).PosDef) {x : Point 2} (hx : x ∈ U) (i j k : Fin 2) :
    partialAt (fun y => (g y)⁻¹ j k) x i =
      -∑ r : Fin 2, ∑ s : Fin 2, (g x)⁻¹ j r * partialAt (fun y => g y r s) x i * (g x)⁻¹ s k := by
  have hdiff_g : ∀ r s, DifferentiableAt ℝ (fun y => g y r s) x := fun r s =>
    ((hg r s).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdiff_inv : ∀ r s, DifferentiableAt ℝ (fun y => (g y)⁻¹ r s) x := fun r s =>
    ((contDiffOn_inv_entry hg hpos r s).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  -- Differentiate sum_r (g y)⁻¹ j r * g y r s = delta j s
  have hstep : ∀ s : Fin 2,
      ∑ r : Fin 2, partialAt (fun y => (g y)⁻¹ j r) x i * g x r s +
      ∑ r : Fin 2, (g x)⁻¹ j r * partialAt (fun y => g y r s) x i = 0 := by
    intro s
    have heq : (fun y => ∑ r : Fin 2, (g y)⁻¹ j r * g y r s) =ᶠ[𝓝 x]
        (fun _ => if j = s then (1 : ℝ) else 0) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact posDef_inv_mul_apply (hpos y hy) j s
    have h0 := partialAt_congr_of_eventuallyEq heq i
    rw [partialAt_const] at h0
    rw [partialAt_finset_sum _ (fun r _ => (hdiff_inv j r).fun_mul (hdiff_g r s)) i] at h0
    simp_rw [partialAt_mul (hdiff_inv j _) (hdiff_g _ s) i, Finset.sum_add_distrib] at h0
    exact h0
  have hsum : ∑ s : Fin 2, (∑ r : Fin 2, partialAt (fun y => (g y)⁻¹ j r) x i * g x r s +
      ∑ r : Fin 2, (g x)⁻¹ j r * partialAt (fun y => g y r s) x i) * (g x)⁻¹ s k = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [hstep s, zero_mul]
  have hleft : ∑ s : Fin 2, (∑ r : Fin 2, partialAt (fun y => (g y)⁻¹ j r) x i * g x r s) * (g x)⁻¹ s k =
      partialAt (fun y => (g y)⁻¹ j k) x i := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, posDef_mul_inv_apply (hpos x hx)]
    simp
  have hright : ∑ s : Fin 2, (∑ r : Fin 2, (g x)⁻¹ j r * partialAt (fun y => g y r s) x i) * (g x)⁻¹ s k =
      ∑ r : Fin 2, ∑ s : Fin 2, (g x)⁻¹ j r * partialAt (fun y => g y r s) x i * (g x)⁻¹ s k := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  simp_rw [add_mul, Finset.sum_add_distrib] at hsum
  rw [hleft, hright] at hsum
  linarith

-- Section 3: 2D Ricci & Scalar Curvature Definitions and Algebraic Identities
private noncomputable def ricciComp (g : Coefficients 2) (x : Point 2) (j k : Fin 2) : ℝ :=
  ∑ i : Fin 2, curvatureComponent g x i i j k

private noncomputable def scalarCurv (g : Coefficients 2) (x : Point 2) : ℝ :=
  ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * ricciComp g x j k

private noncomputable def laplacian (g : Coefficients 2) (f : Point 2 → ℝ) (x : Point 2) : ℝ :=
  ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k *
    (partialAt (fun y => partialAt f y k) x j - ∑ a : Fin 2, christoffel g x a j k * partialAt f x a)

private noncomputable def christoffelLow (g : Coefficients 2) (x : Point 2) (k i j : Fin 2) : ℝ :=
  (partialAt (fun y => g y j k) x i + partialAt (fun y => g y i k) x j -
    partialAt (fun y => g y i j) x k) / 2

private lemma christoffel_eq_sum_low (g : Coefficients 2) (x : Point 2) (l i j : Fin 2) :
    christoffel g x l i j = ∑ k : Fin 2, (g x)⁻¹ l k * christoffelLow g x k i j := by
  simp only [christoffel, christoffelLow, Finset.sum_div, mul_div_assoc]

private lemma sum_g_mul_christoffel {g : Coefficients 2} {x : Point 2} (hpos : (g x).PosDef)
    (m i j : Fin 2) :
    ∑ l : Fin 2, g x m l * christoffel g x l i j = christoffelLow g x m i j := by
  simp_rw [christoffel_eq_sum_low, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, posDef_mul_inv_apply hpos]
  simp

private lemma christoffelLow_add_swap {g : Coefficients 2} {U : Set (Point 2)} (hU : IsOpen U)
    (hpos : ∀ u ∈ U, (g u).PosDef) {x : Point 2} (hx : x ∈ U) (i m l : Fin 2) :
    christoffelLow g x l i m + christoffelLow g x m i l = partialAt (fun y => g y m l) x i := by
  have hsym : ∀ a b, partialAt (fun y => g y a b) x = partialAt (fun y => g y b a) x := fun a b => by
    ext r
    refine partialAt_congr_of_eventuallyEq ?_ r
    filter_upwards [hU.mem_nhds hx] with y hy
    exact posDef_symm (hpos y hy) a b
  have h1 := congr_fun (hsym m l) i
  have h2 := congr_fun (hsym i l) m
  have h3 := congr_fun (hsym i m) l
  unfold christoffelLow
  linarith

private lemma partialAt_inv_eq_christoffel {U : Set (Point 2)} (hU : IsOpen U) {g : Coefficients 2}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun u => g u i j) U)
    (hpos : ∀ u ∈ U, (g u).PosDef) {x : Point 2} (hx : x ∈ U) (i j k : Fin 2) :
    partialAt (fun y => (g y)⁻¹ j k) x i =
      -∑ a : Fin 2, ((g x)⁻¹ j a * christoffel g x k i a + (g x)⁻¹ k a * christoffel g x j i a) := by
  rw [partialAt_inv_matrix hU hg hpos hx i j k]
  congr 1
  have h1 : ∀ r s, partialAt (fun y => g y r s) x i =
      christoffelLow g x s i r + christoffelLow g x r i s := fun r s =>
    (christoffelLow_add_swap hU hpos hx i r s).symm
  simp_rw [h1, mul_add, add_mul, Finset.sum_add_distrib]
  have ha : ∑ r : Fin 2, ∑ s : Fin 2, (g x)⁻¹ j r * christoffelLow g x s i r * (g x)⁻¹ s k =
      ∑ a : Fin 2, (g x)⁻¹ j a * christoffel g x k i a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [christoffel_eq_sum_low, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [posDef_inv_symm (hpos x hx) s k]; ring
  have hb : ∑ r : Fin 2, ∑ s : Fin 2, (g x)⁻¹ j r * christoffelLow g x r i s * (g x)⁻¹ s k =
      ∑ a : Fin 2, (g x)⁻¹ k a * christoffel g x j i a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [christoffel_eq_sum_low, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [posDef_inv_symm (hpos x hx) a k]; ring
  rw [ha, hb, ← Finset.sum_add_distrib]

-- Lowered Riemann tensor R_{mijk} = sum_l g_{ml} R^l_{ijk}
private noncomputable def curvLow (g : Coefficients 2) (x : Point 2) (m i j k : Fin 2) : ℝ :=
  ∑ l : Fin 2, g x m l * curvatureComponent g x l i j k

private lemma curvLow_antisymm_ij (g : Coefficients 2) (x : Point 2) (m i j k : Fin 2) :
    curvLow g x m i j k = -curvLow g x m j i k := by
  unfold curvLow curvatureComponent
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hsum : ∑ a : Fin 2, (christoffel g x l i a * christoffel g x a j k -
      christoffel g x l j a * christoffel g x a i k) =
      -∑ a : Fin 2, (christoffel g x l j a * christoffel g x a i k -
        christoffel g x l i a * christoffel g x a j k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsum]; ring

private lemma curvLow_antisymm_mk {U : Set (Point 2)} (hU : IsOpen U) {g : Coefficients 2}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun u => g u i j) U)
    (hpos : ∀ u ∈ U, (g u).PosDef) {x : Point 2} (hx : x ∈ U) (m i j k : Fin 2) :
    curvLow g x m i j k = -curvLow g x k i j m := by
  have hdiff_g : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x := fun a b =>
    ((hg a b).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdiff_G : ∀ l a b, DifferentiableAt ℝ (fun y => christoffel g y l a b) x := fun l a b =>
    ((contDiffOn_christoffel hU hg hpos l a b).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  -- Express sum_l g_{ml} d_i Gamma^l_{jk} = d_i Gamma_{m,j,k} - sum_l (d_i g_{ml}) Gamma^l_{jk}
  have hstep : ∀ (a b c d : Fin 2),
      ∑ l : Fin 2, g x a l * partialAt (fun y => christoffel g y l c d) x b =
      partialAt (fun y => christoffelLow g y a c d) x b -
      ∑ l : Fin 2, (christoffelLow g x l b a + christoffelLow g x a b l) * christoffel g x l c d := by
    intro a b c d
    have heq : (fun y => ∑ l : Fin 2, g y a l * christoffel g y l c d) =ᶠ[𝓝 x]
        (fun y => christoffelLow g y a c d) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact sum_g_mul_christoffel (hpos y hy) a c d
    have h0 := partialAt_congr_of_eventuallyEq heq b
    rw [partialAt_finset_sum _ (fun l _ => (hdiff_g a l).fun_mul (hdiff_G l c d)) b] at h0
    simp_rw [partialAt_mul (hdiff_g a _) (hdiff_G _ c d) b, Finset.sum_add_distrib] at h0
    have hsub : ∑ l : Fin 2, partialAt (fun y => g y a l) x b * christoffel g x l c d =
        ∑ l : Fin 2, (christoffelLow g x l b a + christoffelLow g x a b l) * christoffel g x l c d := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [christoffelLow_add_swap hU hpos hx b a l]
    linarith
  have hform : ∀ (m' k' : Fin 2),
      curvLow g x m' i j k' =
      (partialAt (fun y => christoffelLow g y m' j k') x i -
       partialAt (fun y => christoffelLow g y m' i k') x j) -
      ∑ l : Fin 2, ∑ r : Fin 2, (g x)⁻¹ l r *
        (christoffelLow g x l i m' * christoffelLow g x r j k' -
         christoffelLow g x l j m' * christoffelLow g x r i k') := by
    intro m' k'
    unfold curvLow curvatureComponent
    have hsplit_l : ∀ l : Fin 2, g x m' l *
        (partialAt (fun y => christoffel g y l j k') x i -
         partialAt (fun y => christoffel g y l i k') x j +
         ∑ a : Fin 2, (christoffel g x l i a * christoffel g x a j k' -
           christoffel g x l j a * christoffel g x a i k')) =
        g x m' l * partialAt (fun y => christoffel g y l j k') x i -
        g x m' l * partialAt (fun y => christoffel g y l i k') x j +
        g x m' l * ∑ a : Fin 2, (christoffel g x l i a * christoffel g x a j k' -
           christoffel g x l j a * christoffel g x a i k') := fun l => by ring
    simp_rw [hsplit_l]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hstep m' i j k', hstep m' j i k']
    have hq1 : ∑ l : Fin 2, g x m' l * ∑ a : Fin 2,
        (christoffel g x l i a * christoffel g x a j k' -
         christoffel g x l j a * christoffel g x a i k') =
        ∑ a : Fin 2, (christoffelLow g x m' i a * christoffel g x a j k' -
         christoffelLow g x m' j a * christoffel g x a i k') := by
      simp_rw [Finset.mul_sum, mul_sub, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_g_mul_christoffel (hpos x hx)]
    rw [hq1]
    have hcancel :
        (∑ l : Fin 2, (christoffelLow g x l i m' + christoffelLow g x m' i l) * christoffel g x l j k' -
         ∑ l : Fin 2, (christoffelLow g x l j m' + christoffelLow g x m' j l) * christoffel g x l i k') -
        ∑ a : Fin 2, (christoffelLow g x m' i a * christoffel g x a j k' -
         christoffelLow g x m' j a * christoffel g x a i k') =
        ∑ l : Fin 2, ∑ r : Fin 2, (g x)⁻¹ l r *
          (christoffelLow g x l i m' * christoffelLow g x r j k' -
           christoffelLow g x l j m' * christoffelLow g x r i k') := by
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hsub1 : (∑ l : Fin 2, christoffelLow g x l i m' * christoffel g x l j k' +
          ∑ l : Fin 2, christoffelLow g x m' i l * christoffel g x l j k' -
          (∑ l : Fin 2, christoffelLow g x l j m' * christoffel g x l i k' +
           ∑ l : Fin 2, christoffelLow g x m' j l * christoffel g x l i k')) -
          (∑ a : Fin 2, christoffelLow g x m' i a * christoffel g x a j k' -
           ∑ a : Fin 2, christoffelLow g x m' j a * christoffel g x a i k') =
          ∑ l : Fin 2, (christoffelLow g x l i m' * christoffel g x l j k' -
            christoffelLow g x l j m' * christoffel g x l i k') := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hsub1]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp_rw [christoffel_eq_sum_low, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    linarith
  rw [hform m k, hform k m]
  -- Check the second-derivative part is antisymmetric in (m, k)
  have hdiff_p : ∀ a b c, DifferentiableAt ℝ (fun y => partialAt (fun z => g z a b) y c) x :=
    fun a b c =>
      ((contDiffOn_partialAt hU (hg a b) c).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdd_symm : ∀ a b c d,
      partialAt (fun y => partialAt (fun z => g z a b) y c) x d =
      partialAt (fun y => partialAt (fun z => g z a b) y d) x c := fun a b c d =>
    partialAt_comm ((hg a b).contDiffAt (hU.mem_nhds hx)) d c
  have hgsym : ∀ a b c d,
      partialAt (fun y => partialAt (fun z => g z a b) y c) x d =
      partialAt (fun y => partialAt (fun z => g z b a) y c) x d := fun a b c d => by
    refine partialAt_congr_of_eventuallyEq ?_ d
    filter_upwards [hU.mem_nhds hx] with y hy
    refine partialAt_congr_of_eventuallyEq ?_ c
    filter_upwards [hU.mem_nhds hy] with z hz
    exact posDef_symm (hpos z hz) a b
  have hexpand : ∀ a b c d,
      partialAt (fun y => christoffelLow g y a c d) x b =
      (partialAt (fun y => partialAt (fun z => g z d a) y c) x b +
       partialAt (fun y => partialAt (fun z => g z c a) y d) x b -
       partialAt (fun y => partialAt (fun z => g z c d) y a) x b) / 2 := by
    intro a b c d
    unfold christoffelLow
    rw [partialAt_div_const 2 (((hdiff_p d a c).fun_add (hdiff_p c a d)).fun_sub (hdiff_p c d a)) b,
      partialAt_sub ((hdiff_p d a c).fun_add (hdiff_p c a d)) (hdiff_p c d a) b,
      partialAt_add (hdiff_p d a c) (hdiff_p c a d) b]
  have hlin : (partialAt (fun y => christoffelLow g y m j k) x i -
      partialAt (fun y => christoffelLow g y m i k) x j) =
      -(partialAt (fun y => christoffelLow g y k j m) x i -
        partialAt (fun y => christoffelLow g y k i m) x j) := by
    rw [hexpand m i j k, hexpand m j i k, hexpand k i j m, hexpand k j i m]
    have e1 := hdd_symm k m j i
    have e2 := hgsym m k j i
    have e3 := hdd_symm j m k i
    have e4 := hgsym j m k i
    have e5 := hgsym i m k j
    have e6 := hgsym j k m i
    have e7 := hgsym i k m j
    have e8 := hgsym m k i j
    have e9 := hdd_symm m k i j
    linarith
  have hquad : ∑ l : Fin 2, ∑ r : Fin 2, (g x)⁻¹ l r *
        (christoffelLow g x l i m * christoffelLow g x r j k -
         christoffelLow g x l j m * christoffelLow g x r i k) =
      -∑ l : Fin 2, ∑ r : Fin 2, (g x)⁻¹ l r *
        (christoffelLow g x l i k * christoffelLow g x r j m -
         christoffelLow g x l j k * christoffelLow g x r i m) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [posDef_inv_symm (hpos x hx) l r]; ring
  linarith

private lemma ricciComp_eq_half_scalarCurv {U : Set (Point 2)} (hU : IsOpen U) {g : Coefficients 2}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun u => g u i j) U)
    (hpos : ∀ u ∈ U, (g u).PosDef) {x : Point 2} (hx : x ∈ U) (j k : Fin 2) :
    ricciComp g x j k = (scalarCurv g x / 2) * g x j k := by
  have hR_ij : ∀ m i j k, curvLow g x m i j k = -curvLow g x m j i k := curvLow_antisymm_ij g x
  have hR_mk : ∀ m i j k, curvLow g x m i j k = -curvLow g x k i j m :=
    curvLow_antisymm_mk hU hg hpos hx
  have hR_diag_ij : ∀ m i k, curvLow g x m i i k = 0 := fun m i k => by
    have := hR_ij m i i k; linarith
  have hR_diag_mk : ∀ m i j, curvLow g x m i j m = 0 := fun m i j => by
    have := hR_mk m i j m; linarith
  -- Express ricciComp in terms of curvLow
  have hric : ∀ j' k', ricciComp g x j' k' = ∑ i : Fin 2, ∑ m : Fin 2, (g x)⁻¹ i m * curvLow g x m i j' k' := by
    intro j' k'
    unfold ricciComp curvLow
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, posDef_inv_mul_apply (hpos x hx)]
    simp
  set α := curvLow g x 1 1 0 0
  have h00 : curvLow g x 1 1 0 0 = α := rfl
  have h01 : curvLow g x 0 1 0 1 = -α := by
    have := hR_mk 0 1 0 1; linarith
  have h10 : curvLow g x 1 0 1 0 = -α := by
    have := hR_ij 1 0 1 0; linarith
  have h11 : curvLow g x 0 0 1 1 = α := by
    have h1 := hR_mk 0 0 1 1
    have h2 := hR_ij 1 0 1 0
    linarith
  obtain ⟨hi00, hi01, hi10, hi11⟩ := inv_fin2_apply (hpos x hx)
  set D := g x 0 0 * g x 1 1 - g x 0 1 * g x 1 0
  have hD : D ≠ 0 := by
    have := (hpos x hx).det_pos
    rw [Matrix.det_fin_two] at this
    exact ne_of_gt this
  have hsym : g x 0 1 = g x 1 0 := posDef_symm (hpos x hx) 0 1
  have hric_val : ∀ j' k', ricciComp g x j' k' = (α / D) * g x j' k' := by
    intro j' k'
    rw [hric j' k']
    fin_cases j' <;> fin_cases k' <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two, hR_diag_ij, hR_diag_mk, h00, h01, h10, h11,
        hi00, hi01, hi10, hi11, mul_zero, add_zero, zero_add] <;>
      (dsimp only [D] at hD ⊢; simp only [hsym] at hD ⊢; field_simp [hD])
  have hscal : scalarCurv g x = 2 * (α / D) := by
    unfold scalarCurv
    simp_rw [hric_val]
    have htr : ∑ j' : Fin 2, ∑ k' : Fin 2, (g x)⁻¹ j' k' * ((α / D) * g x j' k') =
        (α / D) * ∑ j' : Fin 2, ∑ k' : Fin 2, (g x)⁻¹ j' k' * g x k' j' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [posDef_symm (hpos x hx) k' j']; ring
    rw [htr]
    simp_rw [posDef_inv_mul_apply (hpos x hx)]
    simp; ring
  rw [hric_val j k, hscal]; ring

-- Section 4: Conformal change formula for 2D scalar curvature
private lemma scalarCurv_conformal {U : Set (Point 2)} (hU : IsOpen U) {g : Coefficients 2}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun u => g u i j) U)
    (hpos : ∀ u ∈ U, (g u).PosDef) {u : Point 2 → ℝ} (hu : ContDiffOn ℝ ∞ u U)
    {x : Point 2} (hx : x ∈ U) :
    scalarCurv (fun y => Real.exp (u y) • g y) x =
      Real.exp (-u x) * (scalarCurv g x - laplacian g u x) := by
  let g2 : Coefficients 2 := fun y => Real.exp (u y) • g y
  have hg2_inv : ∀ y ∈ U, (g2 y)⁻¹ = Real.exp (-u y) • (g y)⁻¹ := fun y hy => by
    have hne : Real.exp (u y) ≠ 0 := Real.exp_ne_zero _
    have hdet : (g y).det ≠ 0 := ne_of_gt (hpos y hy).det_pos
    have hmul : (Real.exp (-u y) • (g y)⁻¹) * (Real.exp (u y) • g y) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        one_smul, posDef_inv_mul (hpos y hy)]
    exact Matrix.inv_eq_left_inv hmul
  -- T^l_{ij} = (1/2) (delta^l_j u_i + delta^l_i u_j - g_{ij} sum_r g^{lr} u_r)
  let T : Point 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun y l i j =>
    ((if l = j then partialAt u y i else 0) + (if l = i then partialAt u y j else 0) -
      g y i j * ∑ r : Fin 2, (g y)⁻¹ l r * partialAt u y r) / 2
  have hG2 : ∀ y ∈ U, ∀ l i j, christoffel g2 y l i j = christoffel g y l i j + T y l i j := by
    intro y hy l i j
    have hdu : DifferentiableAt ℝ u y := (hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hdg : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) y := fun a b =>
      ((hg a b).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hdp : ∀ a b c, partialAt (fun z => g2 z a b) y c =
        Real.exp (u y) * (partialAt u y c * g y a b + partialAt (fun z => g z a b) y c) := by
      intro a b c
      change partialAt (fun z => Real.exp (u z) * g z a b) y c = _
      rw [partialAt_mul hdu.exp (hdg a b) c, partialAt_exp hdu c]; ring
    unfold christoffel
    rw [hg2_inv y hy]
    simp_rw [Matrix.smul_apply, smul_eq_mul, hdp]
    have hcancel : ∀ k, Real.exp (-u y) * (g y)⁻¹ l k *
        (Real.exp (u y) * (partialAt u y i * g y j k + partialAt (fun z => g z j k) y i) +
         Real.exp (u y) * (partialAt u y j * g y i k + partialAt (fun z => g z i k) y j) -
         Real.exp (u y) * (partialAt u y k * g y i j + partialAt (fun z => g z i j) y k)) =
        (g y)⁻¹ l k * (partialAt (fun z => g z j k) y i + partialAt (fun z => g z i k) y j -
          partialAt (fun z => g z i j) y k) +
        (g y)⁻¹ l k * (partialAt u y i * g y j k + partialAt u y j * g y i k -
          partialAt u y k * g y i j) := fun k => by
      have hexp : Real.exp (-u y) * Real.exp (u y) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc _ = (Real.exp (-u y) * Real.exp (u y)) * ((g y)⁻¹ l k *
          ((partialAt (fun z => g z j k) y i + partialAt (fun z => g z i k) y j -
            partialAt (fun z => g z i j) y k) +
           (partialAt u y i * g y j k + partialAt u y j * g y i k -
            partialAt u y k * g y i j))) := by ring
        _ = _ := by rw [hexp, one_mul]; ring
    simp_rw [hcancel, Finset.sum_add_distrib, add_div]
    congr 1
    -- Simplify the T sum
    have hs1 : ∑ k : Fin 2, (g y)⁻¹ l k * (partialAt u y i * g y j k) =
        if l = j then partialAt u y i else 0 := by
      have : ∑ k : Fin 2, (g y)⁻¹ l k * (partialAt u y i * g y j k) =
          partialAt u y i * ∑ k : Fin 2, (g y)⁻¹ l k * g y k j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [posDef_symm (hpos y hy) k j]; ring
      rw [this, posDef_inv_mul_apply (hpos y hy) l j]; split_ifs <;> ring
    have hs2 : ∑ k : Fin 2, (g y)⁻¹ l k * (partialAt u y j * g y i k) =
        if l = i then partialAt u y j else 0 := by
      have : ∑ k : Fin 2, (g y)⁻¹ l k * (partialAt u y j * g y i k) =
          partialAt u y j * ∑ k : Fin 2, (g y)⁻¹ l k * g y k i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [posDef_symm (hpos y hy) k i]; ring
      rw [this, posDef_inv_mul_apply (hpos y hy) l i]; split_ifs <;> ring
    have hs3 : ∑ k : Fin 2, (g y)⁻¹ l k * (partialAt u y k * g y i j) =
        g y i j * ∑ r : Fin 2, (g y)⁻¹ l r * partialAt u y r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hs1, hs2, hs3]
  -- Smoothness of T
  have hT_cd : ∀ l i j, ContDiffOn ℝ ∞ (fun y => T y l i j) U := fun l i j => by
    refine ((ContDiffOn.add ?_ ?_).sub ?_).div_const 2
    · split_ifs
      · exact contDiffOn_partialAt hU hu i
      · exact contDiffOn_const
    · split_ifs
      · exact contDiffOn_partialAt hU hu j
      · exact contDiffOn_const
    · exact (hg i j).mul (ContDiffOn.sum fun r _ =>
        (contDiffOn_inv_entry hg hpos l r).mul (contDiffOn_partialAt hU hu r))
  -- Key identities for T in dimension 2:
  have hT_trace : ∀ y ∈ U, ∀ l : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, (g y)⁻¹ j k * T y l j k = 0 := by
    intro y hy l
    have h1 : ∑ j : Fin 2, ∑ k : Fin 2, (g y)⁻¹ j k * (if l = k then partialAt u y j else 0) =
        ∑ r : Fin 2, (g y)⁻¹ l r * partialAt u y r := by
      simp_rw [mul_ite, mul_zero]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [posDef_inv_symm (hpos y hy) r l]
    have h2 : ∑ j : Fin 2, ∑ k : Fin 2, (g y)⁻¹ j k * (if l = j then partialAt u y k else 0) =
        ∑ r : Fin 2, (g y)⁻¹ l r * partialAt u y r := by
      rw [Finset.sum_comm]
      simp_rw [mul_ite, mul_zero]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h3 : ∑ j : Fin 2, ∑ k : Fin 2, (g y)⁻¹ j k * (g y j k * ∑ r : Fin 2, (g y)⁻¹ l r * partialAt u y r) =
        2 * ∑ r : Fin 2, (g y)⁻¹ l r * partialAt u y r := by
      have : ∀ j k, (g y)⁻¹ j k * (g y j k * ∑ r : Fin 2, (g y)⁻¹ l r * partialAt u y r) =
          ((g y)⁻¹ j k * g y k j) * ∑ r : Fin 2, (g y)⁻¹ l r * partialAt u y r := fun j k => by
        rw [posDef_symm (hpos y hy) k j]; ring
      simp_rw [this, ← Finset.sum_mul, posDef_inv_mul_apply (hpos y hy)]
      simp [Fin.sum_univ_two]
    have hstep : ∀ j k, (g y)⁻¹ j k * T y l j k =
        ((g y)⁻¹ j k * (if l = k then partialAt u y j else 0) +
         (g y)⁻¹ j k * (if l = j then partialAt u y k else 0) -
         (g y)⁻¹ j k * (g y j k * ∑ r : Fin 2, (g y)⁻¹ l r * partialAt u y r)) / 2 := fun j k => by
      simp only [T]; ring
    simp_rw [hstep, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1, h2, h3]; ring
  have hT_contr : ∀ y ∈ U, ∀ k : Fin 2, ∑ i : Fin 2, T y i i k = partialAt u y k := by
    intro y hy k
    have h1 : ∑ i : Fin 2, (if i = k then partialAt u y i else 0) = partialAt u y k := by simp
    have h2 : ∑ _i : Fin 2, partialAt u y k = 2 * partialAt u y k := by simp
    have h3 : ∑ i : Fin 2, g y i k * ∑ r : Fin 2, (g y)⁻¹ i r * partialAt u y r = partialAt u y k := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ r, ∑ i : Fin 2, g y i k * ((g y)⁻¹ i r * partialAt u y r) =
          (∑ i : Fin 2, (g y)⁻¹ r i * g y i k) * partialAt u y r := fun r => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [posDef_inv_symm (hpos y hy) r i]; ring
      simp_rw [this, posDef_inv_mul_apply (hpos y hy)]
      simp
    have hstep : ∀ i : Fin 2, T y i i k =
        ((if i = k then partialAt u y i else 0) + partialAt u y k -
          g y i k * ∑ r : Fin 2, (g y)⁻¹ i r * partialAt u y r) / 2 := fun i => by
      simp only [T, ↓reduceIte]
    simp_rw [hstep, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1, h2, h3]; ring
  have hT_symm' : ∀ l i j, T x l i j = T x l j i := fun l i j => by
    simp only [T, posDef_symm (hpos x hx) i j]; ring
  -- Quadratic T term trace = 0 in dimension 2
  have hT_quad : ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k *
      ∑ i : Fin 2, ∑ a : Fin 2, (T x i i a * T x a j k - T x i j a * T x a i k) = 0 := by
    have hfirst : ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k *
        ∑ i : Fin 2, ∑ a : Fin 2, T x i i a * T x a j k = 0 := by
      have hrearr : ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k *
          ∑ i : Fin 2, ∑ a : Fin 2, T x i i a * T x a j k =
          ∑ a : Fin 2, (∑ i : Fin 2, T x i i a) *
            (∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * T x a j k) := by
        simp only [Fin.sum_univ_two]; ring
      rw [hrearr]
      simp_rw [hT_trace x hx, mul_zero, Finset.sum_const_zero]
    have hsecond : ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k *
        ∑ i : Fin 2, ∑ a : Fin 2, T x i j a * T x a i k = 0 := by
      obtain ⟨hi00, hi01, hi10, hi11⟩ := inv_fin2_apply (hpos x hx)
      have hsym : g x 0 1 = g x 1 0 := posDef_symm (hpos x hx) 0 1
      set E := g x 0 0
      set F := g x 1 0
      set G := g x 1 1
      set D := E * G - F * F
      have hD : D ≠ 0 := by
        have := (hpos x hx).det_pos
        rw [Matrix.det_fin_two, hsym] at this
        exact ne_of_gt this
      have hi00' : (g x)⁻¹ 0 0 = G / D := by rw [hi00, hsym]
      have hi01' : (g x)⁻¹ 0 1 = -F / D := by rw [hi01, hsym]
      have hi10' : (g x)⁻¹ 1 0 = -F / D := by rw [hi10, hsym]
      have hi11' : (g x)⁻¹ 1 1 = E / D := by rw [hi11, hsym]
      simp only [T, Fin.sum_univ_two, ↓reduceIte,
        Fin.isValue, Fin.reduceEq, hi00', hi01', hi10', hi11', hsym]
      field_simp [hD]
      dsimp only [D, E, F, G]
      ring
    simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    rw [hfirst, hsecond, sub_self]
  -- Derivative term: sum_{j,k} g^{jk} sum_i d_i T^i_{jk} = sum_{j,k,i,a} g^{jk} (Gamma^i_{ja} T^a_{ik} + T^i_{ja} Gamma^a_{ik})
  have hdiff_inv : ∀ r s, DifferentiableAt ℝ (fun y => (g y)⁻¹ r s) x := fun r s =>
    ((contDiffOn_inv_entry hg hpos r s).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdiff_T : ∀ l r s, DifferentiableAt ℝ (fun y => T y l r s) x := fun l r s =>
    ((hT_cd l r s).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdiff_G : ∀ l r s, DifferentiableAt ℝ (fun y => christoffel g y l r s) x := fun l r s =>
    ((contDiffOn_christoffel hU hg hpos l r s).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdT_term : ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * ∑ i : Fin 2, partialAt (fun y => T y i j k) x i =
      ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k *
        ∑ i : Fin 2, ∑ a : Fin 2, (christoffel g x i j a * T x a i k + T x i j a * christoffel g x a i k) := by
    have hstep_i : ∀ i : Fin 2,
        ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * partialAt (fun y => T y i j k) x i =
        -∑ j : Fin 2, ∑ k : Fin 2, partialAt (fun y => (g y)⁻¹ j k) x i * T x i j k := by
      intro i
      have heq : (fun y => ∑ j : Fin 2, ∑ k : Fin 2, (g y)⁻¹ j k * T y i j k) =ᶠ[𝓝 x]
          (fun _ => (0 : ℝ)) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact hT_trace y hy i
      have h0 := partialAt_congr_of_eventuallyEq heq i
      rw [partialAt_const] at h0
      rw [partialAt_finset_sum _ (fun j _ => DifferentiableAt.fun_sum fun k _ =>
        (hdiff_inv j k).fun_mul (hdiff_T i j k)) i] at h0
      have hinner : ∀ j, partialAt (fun y => ∑ k : Fin 2, (g y)⁻¹ j k * T y i j k) x i =
          ∑ k : Fin 2, partialAt (fun y => (g y)⁻¹ j k) x i * T x i j k +
          ∑ k : Fin 2, (g x)⁻¹ j k * partialAt (fun y => T y i j k) x i := fun j => by
        rw [partialAt_finset_sum _ (fun k _ => (hdiff_inv j k).fun_mul (hdiff_T i j k)) i]
        simp_rw [partialAt_mul (hdiff_inv j _) (hdiff_T i j _) i, Finset.sum_add_distrib]
      simp_rw [hinner, Finset.sum_add_distrib] at h0
      linarith
    have hL : ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * ∑ i : Fin 2, partialAt (fun y => T y i j k) x i =
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * partialAt (fun y => T y i j k) x i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2, (g x)⁻¹ j k * partialAt (fun y => T y i j k) x i
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hL]
    simp_rw [hstep_i, partialAt_inv_eq_christoffel hU hg hpos hx, neg_mul, Finset.sum_neg_distrib,
      neg_neg]
    -- Now both sides are finite sums over Fin 2; expand and match by index symmetry
    have hGsym : ∀ l a b, christoffel g x l a b = christoffel g x l b a := fun l a b => by
      unfold christoffel
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      have hsym_ab : partialAt (fun y => g y a b) x k = partialAt (fun y => g y b a) x k := by
        refine partialAt_congr_of_eventuallyEq ?_ k
        filter_upwards [hU.mem_nhds hx] with y hy
        exact posDef_symm (hpos y hy) a b
      rw [hsym_ab]; ring
    have hinv_sym := posDef_inv_symm (hpos x hx)
    simp only [Fin.sum_univ_two, hinv_sym 1 0, hT_symm' 0 1 0, hT_symm' 1 1 0,
      hGsym 0 1 0, hGsym 1 1 0]
    ring
  -- Put everything together for scalarCurv g2 x!
  unfold scalarCurv
  rw [hg2_inv x hx]
  simp_rw [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  congr 1
  -- Show sum_{j,k} g^{jk} (Ric(g2)_{jk} - Ric(g)_{jk}) = -laplacian g u x
  have hdiff_Ric : ∀ j k, ricciComp g2 x j k - ricciComp g x j k =
      ∑ i : Fin 2, (partialAt (fun y => T y i j k) x i - partialAt (fun y => T y i i k) x j) +
      ∑ i : Fin 2, ∑ a : Fin 2,
        (christoffel g x i i a * T x a j k + T x i i a * christoffel g x a j k -
         christoffel g x i j a * T x a i k - T x i j a * christoffel g x a i k) +
      ∑ i : Fin 2, ∑ a : Fin 2, (T x i i a * T x a j k - T x i j a * T x a i k) := by
    intro j k
    unfold ricciComp curvatureComponent
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin 2,
        (partialAt (fun y => christoffel g2 y i j k) x i -
         partialAt (fun y => christoffel g2 y i i k) x j +
         ∑ a : Fin 2, (christoffel g2 x i i a * christoffel g2 x a j k -
           christoffel g2 x i j a * christoffel g2 x a i k)) -
        (partialAt (fun y => christoffel g y i j k) x i -
         partialAt (fun y => christoffel g y i i k) x j +
         ∑ a : Fin 2, (christoffel g x i i a * christoffel g x a j k -
           christoffel g x i j a * christoffel g x a i k)) =
        (partialAt (fun y => T y i j k) x i - partialAt (fun y => T y i i k) x j) +
        (∑ a : Fin 2, (christoffel g x i i a * T x a j k + T x i i a * christoffel g x a j k -
          christoffel g x i j a * T x a i k - T x i j a * christoffel g x a i k)) +
        (∑ a : Fin 2, (T x i i a * T x a j k - T x i j a * T x a i k)) := by
      intro i
      have hp1 : partialAt (fun y => christoffel g2 y i j k) x i =
          partialAt (fun y => christoffel g y i j k) x i + partialAt (fun y => T y i j k) x i := by
        rw [partialAt_congr_of_eventuallyEq (by
          filter_upwards [hU.mem_nhds hx] with y hy; exact hG2 y hy i j k) i]
        exact partialAt_add (hdiff_G i j k) (hdiff_T i j k) i
      have hp2 : partialAt (fun y => christoffel g2 y i i k) x j =
          partialAt (fun y => christoffel g y i i k) x j + partialAt (fun y => T y i i k) x j := by
        rw [partialAt_congr_of_eventuallyEq (by
          filter_upwards [hU.mem_nhds hx] with y hy; exact hG2 y hy i i k) j]
        exact partialAt_add (hdiff_G i i k) (hdiff_T i i k) j
      rw [hp1, hp2]
      have hq : ∀ a, christoffel g2 x i i a * christoffel g2 x a j k -
          christoffel g2 x i j a * christoffel g2 x a i k -
          (christoffel g x i i a * christoffel g x a j k -
           christoffel g x i j a * christoffel g x a i k) =
          (christoffel g x i i a * T x a j k + T x i i a * christoffel g x a j k -
           christoffel g x i j a * T x a i k - T x i j a * christoffel g x a i k) +
          (T x i i a * T x a j k - T x i j a * T x a i k) := fun a => by
        rw [hG2 x hx i i a, hG2 x hx a j k, hG2 x hx i j a, hG2 x hx a i k]; ring
      have hqsum : ∑ a : Fin 2, (christoffel g2 x i i a * christoffel g2 x a j k -
          christoffel g2 x i j a * christoffel g2 x a i k) -
          ∑ a : Fin 2, (christoffel g x i i a * christoffel g x a j k -
           christoffel g x i j a * christoffel g x a i k) =
          ∑ a : Fin 2, (christoffel g x i i a * T x a j k + T x i i a * christoffel g x a j k -
           christoffel g x i j a * T x a i k - T x i j a * christoffel g x a i k) +
          ∑ a : Fin 2, (T x i i a * T x a j k - T x i j a * T x a i k) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => hq a
      linarith
    simp_rw [hterm, Finset.sum_add_distrib]
  have hd2 : ∀ j k, ∑ i : Fin 2, partialAt (fun y => T y i i k) x j =
      partialAt (fun y => partialAt u y k) x j := fun j k => by
    rw [← partialAt_finset_sum _ (fun i _ => hdiff_T i i k) j]
    refine partialAt_congr_of_eventuallyEq ?_ j
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hT_contr y hy k
  have hGT_zero : ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k *
      ∑ i : Fin 2, ∑ a : Fin 2, christoffel g x i i a * T x a j k = 0 := by
    have hrearr : ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k *
        ∑ i : Fin 2, ∑ a : Fin 2, christoffel g x i i a * T x a j k =
        ∑ a : Fin 2, (∑ i : Fin 2, christoffel g x i i a) *
          (∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * T x a j k) := by
      simp only [Fin.sum_univ_two]; ring
    rw [hrearr]
    simp_rw [hT_trace x hx, mul_zero, Finset.sum_const_zero]
  have hTG_lap : ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k *
      ∑ i : Fin 2, ∑ a : Fin 2, T x i i a * christoffel g x a j k =
      ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k *
        ∑ a : Fin 2, christoffel g x a j k * partialAt u x a := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul, hT_contr x hx a, mul_comm]
  -- Combine all terms!
  have htotal : ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * ricciComp g2 x j k -
      ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * ricciComp g x j k =
      -laplacian g u x := by
    have hsub : ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * ricciComp g2 x j k -
        ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * ricciComp g x j k =
        ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * (ricciComp g2 x j k - ricciComp g x j k) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub]
    have hpt : ∀ j k, (g x)⁻¹ j k * (ricciComp g2 x j k - ricciComp g x j k) =
        (g x)⁻¹ j k * ∑ i : Fin 2, partialAt (fun y => T y i j k) x i -
        (g x)⁻¹ j k * partialAt (fun y => partialAt u y k) x j +
        (g x)⁻¹ j k * ∑ i : Fin 2, ∑ a : Fin 2, christoffel g x i i a * T x a j k +
        (g x)⁻¹ j k * ∑ i : Fin 2, ∑ a : Fin 2, T x i i a * christoffel g x a j k -
        (g x)⁻¹ j k * ∑ i : Fin 2, ∑ a : Fin 2,
          (christoffel g x i j a * T x a i k + T x i j a * christoffel g x a i k) +
        (g x)⁻¹ j k * ∑ i : Fin 2, ∑ a : Fin 2,
          (T x i i a * T x a j k - T x i j a * T x a i k) := by
      intro j k
      rw [hdiff_Ric j k, Finset.sum_sub_distrib, hd2 j k]
      simp only [Fin.sum_univ_two]; ring
    have heq2 : ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * (ricciComp g2 x j k - ricciComp g x j k) =
        (∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * ∑ i : Fin 2, partialAt (fun y => T y i j k) x i) -
        (∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * partialAt (fun y => partialAt u y k) x j) +
        (∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * ∑ i : Fin 2, ∑ a : Fin 2, christoffel g x i i a * T x a j k) +
        (∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * ∑ i : Fin 2, ∑ a : Fin 2, T x i i a * christoffel g x a j k) -
        (∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * ∑ i : Fin 2, ∑ a : Fin 2,
          (christoffel g x i j a * T x a i k + T x i j a * christoffel g x a i k)) +
        (∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * ∑ i : Fin 2, ∑ a : Fin 2,
          (T x i i a * T x a j k - T x i j a * T x a i k)) := by
      simp only [hpt, Fin.sum_univ_two]; ring
    have hlap : laplacian g u x =
        ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * partialAt (fun y => partialAt u y k) x j -
        ∑ j : Fin 2, ∑ k : Fin 2, (g x)⁻¹ j k * ∑ a : Fin 2, christoffel g x a j k * partialAt u x a := by
      unfold laplacian; simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith [heq2, hdT_term, hGT_zero, hTG_lap, hT_quad, hlap]
  linarith

-- Section 5: Second derivative test at local minimum & PSD trace
private lemma deriv2_nonneg_of_isLocalMin {γ : ℝ → ℝ}
    (hγ : ContDiffAt ℝ ∞ γ 0) (hmin : IsLocalMin γ 0) :
    0 ≤ deriv (deriv γ) 0 := by
  by_contra hlt
  push Not at hlt
  have h1 : ContDiffAt ℝ ∞ (deriv γ) 0 := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ γ) 0 := hγ.fderiv_right (m := ∞) (by simp)
    let ev : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
    exact ev.contDiff.contDiffAt.comp 0 hfd
  have h0 : deriv γ 0 = 0 := hmin.deriv_eq_zero
  have hd : HasDerivAt (deriv γ) (deriv (deriv γ) 0) 0 :=
    (h1.differentiableAt (by simp)).hasDerivAt
  have hneg : ∀ᶠ s in 𝓝[>] (0 : ℝ), deriv γ s < 0 := by
    have hlim := hd.tendsto_slope_zero_right
    have hlt' : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ • (deriv γ (0 + s) - deriv γ 0) < 0 :=
      (tendsto_order.1 hlim).2 0 hlt
    filter_upwards [hlt', self_mem_nhdsWithin] with s hs hpos
    rw [zero_add, h0, sub_zero, smul_eq_mul] at hs
    have hinv : 0 < s⁻¹ := inv_pos.mpr hpos
    nlinarith
  have hcd : ContDiffAt ℝ 1 γ 0 := hγ.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨U, hU_mem, hγU⟩ := hcd.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp hU_mem
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.mem_nhdsWithin_iff.mp hneg
  obtain ⟨δ₃, hδ₃, hsub₃⟩ := Metric.mem_nhds_iff.mp hmin
  let δ := min (min δ₁ δ₂) δ₃ / 2
  have hδ_eq : δ = min (min δ₁ δ₂) δ₃ / 2 := rfl
  have hδ : 0 < δ := by positivity
  have hδ_lt₁ : δ < δ₁ := by
    have : min (min δ₁ δ₂) δ₃ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδ_lt₂ : δ < δ₂ := by
    have : min (min δ₁ δ₂) δ₃ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδ_lt₃ : δ < δ₃ := by
    have : min (min δ₁ δ₂) δ₃ ≤ δ₃ := min_le_right _ _
    linarith
  have hsub_ball : Set.Icc 0 δ ⊆ Metric.ball 0 δ₁ := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2]
  have hcont : ContinuousOn γ (Set.Icc 0 δ) :=
    (hγU.continuousOn).mono (hsub_ball.trans hball₁)
  have hdiff : DifferentiableOn ℝ γ (Set.Ioo 0 δ) := fun s hs => by
    have hsB : s ∈ Metric.ball 0 δ₁ := hsub_ball ⟨hs.1.le, hs.2.le⟩
    have hda : DifferentiableAt ℝ γ s :=
      ((hγU s (hball₁ hsB)).differentiableWithinAt one_ne_zero).differentiableAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hsB) hball₁)
    exact hda.differentiableWithinAt
  obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_slope γ hδ hcont hdiff
  have hc_neg : deriv γ c < 0 := hsub₂ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hc.1.le]; linarith [hc.2], hc.1⟩
  have hγδ_ge : γ 0 ≤ γ δ := hsub₃ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hδ.le]; exact hδ_lt₃)
  have hslope_ge : 0 ≤ (γ δ - γ 0) / (δ - 0) := div_nonneg (sub_nonneg.mpr hγδ_ge) (by linarith)
  linarith

private lemma hessian_psd_of_isLocalMin {f : Point 2 → ℝ} {x₀ : Point 2}
    (hf : ContDiffAt ℝ ∞ f x₀) (hmin : IsLocalMin f x₀) (v : Point 2) :
    0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, partialAt (fun y => partialAt f y j) x₀ i * v i * v j := by
  let γ : ℝ → ℝ := fun s => f (x₀ + s • v)
  have hline : ContDiff ℝ ∞ (fun s : ℝ => x₀ + s • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ : ContDiffAt ℝ ∞ γ 0 :=
    (by simpa using hf : ContDiffAt ℝ ∞ f (x₀ + (0 : ℝ) • v)).comp 0 hline.contDiffAt
  have hcont0 : ContinuousAt (fun s : ℝ => x₀ + s • v) 0 := hline.continuous.continuousAt
  have hminγ : IsLocalMin γ 0 := by
    have hmin' : ∀ᶠ y in 𝓝 (x₀ + (0 : ℝ) • v), f x₀ ≤ f y := by
      rw [zero_smul, add_zero]; exact hmin
    filter_upwards [hcont0.preimage_mem_nhds hmin'] with s hs
    simpa [γ] using hs
  have h2 := deriv2_nonneg_of_isLocalMin hγ hminγ
  have hev_diff : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 1 f y :=
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)).eventually (by simp)
  have hev_diff' : ∀ᶠ y in 𝓝 (x₀ + (0 : ℝ) • v), ContDiffAt ℝ 1 f y := by
    rw [zero_smul, add_zero]; exact hev_diff
  have hfl_any : ∀ s : ℝ, HasDerivAt (fun r : ℝ => x₀ + r • v) v s := fun s => by
    have h1 : HasDerivAt (fun _ : ℝ => x₀) (0 : Point 2) s := hasDerivAt_const s x₀
    have h2 : HasDerivAt (fun r : ℝ => r • v) ((1 : ℝ) • v) s := (hasDerivAt_id s).smul_const v
    have h3 := h1.fun_add h2
    simpa using h3
  have hv_exp : v = ∑ j : Fin 2, v j • (Pi.single j (1 : ℝ) : Point 2) := by
    ext k; simp [Fin.sum_univ_two]; fin_cases k <;> simp
  have hderiv1 : ∀ᶠ s in 𝓝 (0 : ℝ),
      deriv γ s = ∑ j : Fin 2, partialAt f (x₀ + s • v) j * v j := by
    filter_upwards [hcont0.preimage_mem_nhds hev_diff'] with s hs
    have hhs : ContDiffAt ℝ 1 f (x₀ + s • v) := hs
    have hcomp := (hhs.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s (hfl_any s)
    change deriv (f ∘ fun r => x₀ + r • v) s = _
    rw [hcomp.deriv]
    have hrew : fderiv ℝ f (x₀ + s • v) v =
        fderiv ℝ f (x₀ + s • v) (∑ j : Fin 2, v j • (Pi.single j (1 : ℝ) : Point 2)) :=
      congrArg (fderiv ℝ f (x₀ + s • v)) hv_exp
    rw [hrew]
    simp only [map_sum, map_smul, smul_eq_mul, partialAt]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hderiv2 : HasDerivAt (fun s : ℝ => ∑ j : Fin 2, partialAt f (x₀ + s • v) j * v j)
      (∑ i : Fin 2, ∑ j : Fin 2, partialAt (fun y => partialAt f y j) x₀ i * v i * v j) (0 : ℝ) := by
    have hterm : ∀ j : Fin 2,
        HasDerivAt (fun s : ℝ => partialAt f (x₀ + s • v) j * v j)
          ((∑ i : Fin 2, partialAt (fun y => partialAt f y j) x₀ i * v i) * v j) (0 : ℝ) := by
      intro j
      let ev : (Point 2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))
      have hp_cd : ContDiffAt ℝ ∞ (fun y => partialAt f y j) x₀ :=
        ev.contDiff.contDiffAt.comp x₀ (hf.fderiv_right (m := ∞) (by simp))
      have hp_cd0 : ContDiffAt ℝ ∞ (fun y => partialAt f y j) (x₀ + (0 : ℝ) • v) := by
        simpa using hp_cd
      have hcomp := (hp_cd0.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hfl_any 0)
      have heval : fderiv ℝ (fun y => partialAt f y j) (x₀ + (0 : ℝ) • v) v =
          ∑ i : Fin 2, partialAt (fun y => partialAt f y j) x₀ i * v i := by
        rw [zero_smul, add_zero]
        conv_lhs => rw [hv_exp]
        simp only [map_sum, map_smul, smul_eq_mul, partialAt]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [heval] at hcomp
      exact hcomp.mul_const (v j)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
    have heq_sum : (∑ j : Fin 2, (∑ i : Fin 2, partialAt (fun y => partialAt f y j) x₀ i * v i) * v j) =
        ∑ i : Fin 2, ∑ j : Fin 2, partialAt (fun y => partialAt f y j) x₀ i * v i * v j := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [← heq_sum]
    exact hsum
  have heq_d2 : deriv (deriv γ) 0 =
      ∑ i : Fin 2, ∑ j : Fin 2, partialAt (fun y => partialAt f y j) x₀ i * v i * v j := by
    rw [Filter.EventuallyEq.deriv_eq hderiv1, hderiv2.deriv]
  linarith

private lemma laplacian_nonneg_of_isLocalMin {g : Coefficients 2} {f : Point 2 → ℝ} {x₀ : Point 2}
    (hpos : (g x₀).PosDef) (hf : ContDiffAt ℝ ∞ f x₀) (hmin : IsLocalMin f x₀) :
    0 ≤ laplacian g f x₀ := by
  have hp0 : ∀ a : Fin 2, partialAt f x₀ a = 0 := fun a => by
    simp [partialAt, hmin.fderiv_eq_zero]
  unfold laplacian
  simp_rw [hp0, mul_zero, Finset.sum_const_zero, sub_zero]
  have hpsd := hessian_psd_of_isLocalMin hf hmin
  have hsym_H : partialAt (fun y => partialAt f y 1) x₀ 0 =
      partialAt (fun y => partialAt f y 0) x₀ 1 := partialAt_comm hf 0 1
  set E := g x₀ 0 0
  set F := g x₀ 0 1
  set G := g x₀ 1 1
  have hFsym : g x₀ 1 0 = F := posDef_symm hpos 1 0
  have hE : 0 < E := posDef_diag_pos hpos 0
  have hD : 0 < E * G - F * F := by
    have := hpos.det_pos; rw [Matrix.det_fin_two, hFsym] at this; exact this
  obtain ⟨hi00, hi01, hi10, hi11⟩ := inv_fin2_apply hpos
  have h1 := hpsd ![1, 0]
  have h2 := hpsd ![-F, E]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 ⊢
  rw [hi00, hi01, hi10, hi11, hFsym]
  set h00 := partialAt (fun y => partialAt f y 0) x₀ 0
  set h01 := partialAt (fun y => partialAt f y 1) x₀ 0
  set h11 := partialAt (fun y => partialAt f y 1) x₀ 1
  rw [← hsym_H] at h1 h2 ⊢
  have hcomb : 0 ≤ (E * G - F * F) * h00 + (h00 * (-F) * (-F) + h01 * (-F) * E + h01 * E * (-F) + h11 * E * E) := by
    have : 0 ≤ h00 := by linarith
    have : 0 ≤ (E * G - F * F) * h00 := mul_nonneg hD.le this
    linarith
  have hnum : 0 ≤ G * h00 - 2 * F * h01 + E * h11 := by
    have hid : E * (G * h00 - 2 * F * h01 + E * h11) =
        (E * G - F * F) * h00 + (h00 * (-F) * (-F) + h01 * (-F) * E + h01 * E * (-F) + h11 * E * E) := by
      ring
    nlinarith
  have hgoal : G / (E * G - F * F) * h00 + -F / (E * G - F * F) * h01 +
      (-F / (E * G - F * F) * h01 + E / (E * G - F * F) * h11) =
      (G * h00 - 2 * F * h01 + E * h11) / (E * G - F * F) := by
    field_simp [ne_of_gt hD]; ring
  rw [hgoal]
  exact div_nonneg hnum hD.le

-- Section 6: Midpoint extension & distance monotonicity & GH limit
private lemma midpoint_extend {V W : Type} [MetricSpace V] [MetricSpace W]
    (f : V → W) (C δ : ℝ) (hδ : 0 < δ)
    (hm : ∀ x y : V, ∃ z : V, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2)
    (hl : ∀ x y : V, dist x y < δ → dist (f x) (f y) ≤ C * dist x y) :
    ∀ x y : V, dist (f x) (f y) ≤ C * dist x y := by
  have step : ∀ k : ℕ, ∀ x y : V, dist x y < δ * 2 ^ k →
      dist (f x) (f y) ≤ C * dist x y := by
    intro k
    induction k with
    | zero => simpa using hl
    | succ k ih =>
      intro x y hxy
      obtain ⟨z, hxz, hzy⟩ := hm x y
      have hh : dist x y / 2 < δ * 2 ^ k := by
        rw [pow_succ, ← mul_assoc] at hxy
        linarith
      calc
        dist (f x) (f y) ≤ dist (f x) (f z) + dist (f z) (f y) := dist_triangle ..
        _ ≤ C * dist x z + C * dist z y := add_le_add
          (ih x z (hxz ▸ hh)) (ih z y (hzy ▸ hh))
        _ = C * dist x y := by rw [hxz, hzy]; ring
  intro x y
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (dist x y / δ) (by norm_num : (1 : ℝ) < 2)
  exact step k x y (by simpa [mul_comm] using (div_lt_iff₀ hδ).mp hk)

private structure XLimit (X : Type) where
  val : X

-- Section 7: Modular 2D Ricci Flow Lemmas
private noncomputable def confFactor {X : Type} (g : ℝ → X → Coefficients 2)
    (a : X) (t : ℝ) (x : Point 2) : ℝ :=
  Real.log (g t a x 0 0 / g 0 a x 0 0)

private lemma dim2_g00_pos {X : Type} [TopologicalSpace X] {A : Atlas 2 X} {T : ℝ}
    {g : ℝ → X → Coefficients 2} (hrf : RicciFlow A T g)
    {a : X} {t : ℝ} (ht : t ∈ Set.Ico 0 T) {x : Point 2} (hx : x ∈ (A a).target) :
    0 < g t a x 0 0 :=
  posDef_diag_pos ((hrf.1 t ht).2.1 a x hx) 0

private lemma dim2_confFactor_contDiffOn {X : Type} [TopologicalSpace X] {A : Atlas 2 X} {T : ℝ}
    {g : ℝ → X → Coefficients 2} (hT : 0 < T) (hrf : RicciFlow A T g) (a : X) :
    ContDiffOn ℝ ∞ (fun w : ℝ × Point 2 => confFactor g a w.1 w.2)
      (Set.Ico 0 T ×ˢ (A a).target) := by
  have hnum := hrf.2.1 a 0 0
  have hden : ContDiffOn ℝ ∞ (fun w : ℝ × Point 2 => g 0 a w.2 0 0)
      (Set.Ico 0 T ×ˢ (A a).target) :=
    ((hrf.1 0 ⟨le_rfl, hT⟩).1 a 0 0).comp contDiffOn_snd (fun _ hw => hw.2)
  have hden_ne : ∀ w ∈ Set.Ico 0 T ×ˢ (A a).target, g 0 a w.2 0 0 ≠ 0 := fun w hw =>
    ne_of_gt (dim2_g00_pos hrf ⟨le_rfl, hT⟩ hw.2)
  have hdiv := hnum.div hden hden_ne
  have hdiv_ne : ∀ w ∈ Set.Ico 0 T ×ˢ (A a).target, g w.1 a w.2 0 0 / g 0 a w.2 0 0 ≠ 0 :=
    fun w hw => div_ne_zero (ne_of_gt (dim2_g00_pos hrf hw.1 hw.2)) (hden_ne w hw)
  exact hdiv.log hdiv_ne

private lemma dim2_dg_dt {X : Type} [TopologicalSpace X] {A : Atlas 2 X} {T : ℝ}
    {g : ℝ → X → Coefficients 2} (hrf : RicciFlow A T g)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (a : X) {x : Point 2} (hx : x ∈ (A a).target) (j k : Fin 2) :
    HasDerivWithinAt (fun s => g s a x j k)
      (-scalarCurv (g t a) x * g t a x j k) (Set.Ico 0 T) t := by
  have h1 := hrf.2.2 t ht a x hx j k
  have h2 := ricciComp_eq_half_scalarCurv (A a).open_target
    ((hrf.1 t ht).1 a) ((hrf.1 t ht).2.1 a) hx j k
  have heq : -2 * ∑ i : Fin 2, curvatureComponent (g t a) x i i j k =
      -scalarCurv (g t a) x * g t a x j k := by
    change -2 * ricciComp (g t a) x j k = _
    rw [h2]; ring
  rwa [heq] at h1

private lemma dim2_du_dt {X : Type} [TopologicalSpace X] {A : Atlas 2 X} {T : ℝ}
    {g : ℝ → X → Coefficients 2} (hT : 0 < T) (hrf : RicciFlow A T g)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (a : X) {x : Point 2} (hx : x ∈ (A a).target) :
    HasDerivWithinAt (fun s => confFactor g a s x)
      (-scalarCurv (g t a) x) (Set.Ico 0 T) t := by
  have h1 := (dim2_dg_dt hrf ht a hx 0 0).div_const (g 0 a x 0 0)
  have h00_ne : g t a x 0 0 ≠ 0 := ne_of_gt (dim2_g00_pos hrf ht hx)
  have h0_ne : g 0 a x 0 0 ≠ 0 := ne_of_gt (dim2_g00_pos hrf ⟨le_rfl, hT⟩ hx)
  have h2 := h1.log (div_ne_zero h00_ne h0_ne)
  have hval : (-scalarCurv (g t a) x * g t a x 0 0 / g 0 a x 0 0) / (g t a x 0 0 / g 0 a x 0 0) =
      -scalarCurv (g t a) x := by
    field_simp [h00_ne, h0_ne]
  rw [hval] at h2
  exact h2

private lemma dim2_g_conformal {X : Type} [TopologicalSpace X] {A : Atlas 2 X} {T : ℝ}
    {g : ℝ → X → Coefficients 2} (hT : 0 < T) (hrf : RicciFlow A T g)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (a : X) {x : Point 2} (hx : x ∈ (A a).target) :
    g t a x = Real.exp (confFactor g a t x) • g 0 a x := by
  ext j k
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hzero : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt (fun r => Real.exp (-confFactor g a r x) * g r a x j k) 0 (Set.Ico 0 T) s := by
    intro s hs
    have h1 := (dim2_du_dt hT hrf hs a hx).fun_neg.exp
    have h2 := dim2_dg_dt hrf hs a hx j k
    have h3 := h1.fun_mul h2
    have hval : Real.exp (-confFactor g a s x) * - -scalarCurv (g s a) x * g s a x j k +
        Real.exp (-confFactor g a s x) * (-scalarCurv (g s a) x * g s a x j k) = 0 := by ring
    rw [hval] at h3
    exact h3
  have hcont : ContinuousOn (fun r => Real.exp (-confFactor g a r x) * g r a x j k) (Set.Ico 0 T) :=
    fun s hs => (hzero s hs).continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun r => Real.exp (-confFactor g a r x) * g r a x j k)
      (interior (Set.Ico 0 T)) := fun s hs =>
    ((hzero s (interior_subset hs)).differentiableWithinAt).mono interior_subset
  have hd0 : ∀ s ∈ interior (Set.Ico 0 T),
      deriv (fun r => Real.exp (-confFactor g a r x) * g r a x j k) s = 0 := fun s hs =>
    ((hzero s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv
  have hle := (convex_Ico 0 T).image_sub_le_mul_sub_of_deriv_le hcont hdiff
    (fun s hs => (hd0 s hs).le) 0 ⟨le_rfl, hT⟩ t ht ht.1
  have hge := (convex_Ico 0 T).mul_sub_le_image_sub_of_le_deriv hcont hdiff
    (fun s hs => (hd0 s hs).ge) 0 ⟨le_rfl, hT⟩ t ht ht.1
  have hu0 : confFactor g a 0 x = 0 := by simp [confFactor]
  have heq : Real.exp (-confFactor g a t x) * g t a x j k = g 0 a x j k := by
    have : Real.exp (-confFactor g a 0 x) * g 0 a x j k = g 0 a x j k := by simp [hu0]
    linarith
  calc g t a x j k = Real.exp (confFactor g a t x) * (Real.exp (-confFactor g a t x) * g t a x j k) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (confFactor g a t x) * g 0 a x j k := by rw [heq]

private lemma dim2_scalarCurv_chart {X : Type} [TopologicalSpace X] {A : Atlas 2 X} {T : ℝ}
    {g : ℝ → X → Coefficients 2} (hrf : RicciFlow A T g)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (a b x : X) (hxa : x ∈ (A a).source) (hxb : x ∈ (A b).source) :
    scalarCurv (g t a) (A a x) = scalarCurv (g t b) (A b x) := by
  let F := fun y => A b ((A a).symm y)
  have htr : ∀ s ∈ Set.Ico 0 T,
      g s a (A a x) 0 0 = ∑ k : Fin 2, ∑ l : Fin 2, g s b (A b x) k l *
        partialAt (fun y => F y k) (A a x) 0 * partialAt (fun y => F y l) (A a x) 0 :=
    fun s hs => (hrf.1 s hs).2.2 a b x hxa hxb 0 0
  have hd_lhs := dim2_dg_dt hrf ht a ((A a).map_source hxa) 0 0
  have hd_rhs : HasDerivWithinAt
      (fun s => ∑ k : Fin 2, ∑ l : Fin 2, g s b (A b x) k l *
        partialAt (fun y => F y k) (A a x) 0 * partialAt (fun y => F y l) (A a x) 0)
      (-scalarCurv (g t b) (A b x) * g t a (A a x) 0 0) (Set.Ico 0 T) t := by
    have hsum : HasDerivWithinAt
        (fun s => ∑ k : Fin 2, ∑ l : Fin 2, g s b (A b x) k l *
          partialAt (fun y => F y k) (A a x) 0 * partialAt (fun y => F y l) (A a x) 0)
        (∑ k : Fin 2, ∑ l : Fin 2, (-scalarCurv (g t b) (A b x) * g t b (A b x) k l) *
          partialAt (fun y => F y k) (A a x) 0 * partialAt (fun y => F y l) (A a x) 0)
        (Set.Ico 0 T) t :=
      HasDerivWithinAt.fun_sum fun k _ => HasDerivWithinAt.fun_sum fun l _ =>
        ((dim2_dg_dt hrf ht b ((A b).map_source hxb) k l).mul_const _).mul_const _
    convert hsum using 1
    rw [htr t ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hd_rhs' : HasDerivWithinAt (fun s => g s a (A a x) 0 0)
      (-scalarCurv (g t b) (A b x) * g t a (A a x) 0 0) (Set.Ico 0 T) t :=
    hd_rhs.congr htr (htr t ht)
  have huniq : -scalarCurv (g t a) (A a x) * g t a (A a x) 0 0 =
      -scalarCurv (g t b) (A b x) * g t a (A a x) 0 0 :=
    (hd_lhs.derivWithin ((uniqueDiffOn_Ico 0 T) t ht)).symm.trans
      (hd_rhs'.derivWithin ((uniqueDiffOn_Ico 0 T) t ht))
  have hpos00 : g t a (A a x) 0 0 ≠ 0 := ne_of_gt (dim2_g00_pos hrf ht ((A a).map_source hxa))
  nlinarith [mul_right_cancel₀ hpos00 huniq]

private lemma dim2_scalarCurv_contDiffOn {X : Type} [TopologicalSpace X] {A : Atlas 2 X} {T : ℝ}
    {g : ℝ → X → Coefficients 2} (hT : 0 < T) (hrf : RicciFlow A T g) (a : X) :
    ContDiffOn ℝ ∞ (fun w : ℝ × Point 2 => scalarCurv (g w.1 a) w.2)
      (Set.Ico 0 T ×ˢ (A a).target) := by
  let S := Set.Ico 0 T ×ˢ (A a).target
  have hinv := contDiffOn_inv_entry_prod (g := fun s => g s a) (hrf.2.1 a)
    (fun w hw => (hrf.1 w.1 hw.1).2.1 a w.2 hw.2)
  have hG_cd : ∀ l i j, ContDiffOn ℝ ∞ (fun w : ℝ × Point 2 => christoffel (g w.1 a) w.2 l i j) S :=
    fun l i j => by
      unfold christoffel
      refine (ContDiffOn.sum fun k _ => ?_).div_const 2
      exact (hinv l k).mul
        (((contDiffOn_spatial_partial (A a).open_target hT (hrf.2.1 a j k) i).add
          (contDiffOn_spatial_partial (A a).open_target hT (hrf.2.1 a i k) j)).sub
          (contDiffOn_spatial_partial (A a).open_target hT (hrf.2.1 a i j) k))
  have hcurv_cd : ∀ l i j k,
      ContDiffOn ℝ ∞ (fun w : ℝ × Point 2 => curvatureComponent (g w.1 a) w.2 l i j k) S :=
    fun l i j k => by
      unfold curvatureComponent
      exact ((contDiffOn_spatial_partial (A a).open_target hT (hG_cd l j k) i).sub
        (contDiffOn_spatial_partial (A a).open_target hT (hG_cd l i k) j)).add
        (ContDiffOn.sum fun r _ => ((hG_cd l i r).mul (hG_cd r j k)).sub ((hG_cd l j r).mul (hG_cd r i k)))
  unfold scalarCurv ricciComp
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
    (hinv j k).mul (ContDiffOn.sum fun i _ => hcurv_cd i i j k)

private lemma dim2_scalarCurv_eq_conformal {X : Type} [TopologicalSpace X] {A : Atlas 2 X} {T : ℝ}
    {g : ℝ → X → Coefficients 2} (hT : 0 < T) (hrf : RicciFlow A T g)
    {s : ℝ} (hs : s ∈ Set.Ico 0 T) (a : X) {x : Point 2} (hx : x ∈ (A a).target) :
    scalarCurv (g s a) x =
      Real.exp (-confFactor g a s x) * (scalarCurv (g 0 a) x - laplacian (g 0 a) (confFactor g a s) x) := by
  have heq_g : ∀ y ∈ (A a).target, g s a y = Real.exp (confFactor g a s y) • g 0 a y :=
    fun _ hy => dim2_g_conformal hT hrf hs a hy
  have heq_G : ∀ y ∈ (A a).target, ∀ l i j,
      christoffel (g s a) y l i j =
        christoffel (fun z => Real.exp (confFactor g a s z) • g 0 a z) y l i j := by
    intro y hy l i j
    unfold christoffel
    rw [heq_g y hy]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have hp : ∀ p q r, partialAt (fun z => g s a z p q) y r =
        partialAt (fun z => (Real.exp (confFactor g a s z) • g 0 a z) p q) y r := fun p q r =>
      partialAt_congr_of_eventuallyEq (by
        filter_upwards [(A a).open_target.mem_nhds hy] with z hz
        rw [heq_g z hz]) r
    rw [hp j k i, hp i k j, hp i j k]
  have hcon : scalarCurv (g s a) x =
      scalarCurv (fun y => Real.exp (confFactor g a s y) • g 0 a y) x := by
    unfold scalarCurv ricciComp curvatureComponent
    rw [heq_g x hx]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have hpG : ∀ p q r, partialAt (fun y => christoffel (g s a) y i p q) x r =
        partialAt (fun y => christoffel (fun z => Real.exp (confFactor g a s z) • g 0 a z) y i p q) x r :=
      fun p q r => partialAt_congr_of_eventuallyEq (by
        filter_upwards [(A a).open_target.mem_nhds hx] with y hy
        exact heq_G y hy i p q) r
    rw [hpG j k i, hpG i k j]
    congr 1; refine Finset.sum_congr rfl fun r _ => ?_
    rw [heq_G x hx i i r, heq_G x hx r j k, heq_G x hx i j r, heq_G x hx r i k]
  rw [hcon]
  have hu_s : ContDiffOn ℝ ∞ (confFactor g a s) (A a).target :=
    (dim2_confFactor_contDiffOn hT hrf a).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hy => ⟨hs, hy⟩)
  exact scalarCurv_conformal (A a).open_target ((hrf.1 0 ⟨le_rfl, hT⟩).1 a)
    ((hrf.1 0 ⟨le_rfl, hT⟩).2.1 a) hu_s hx

private lemma contDiffOn_slice {U : Set (Point 2)} {T : ℝ} {f : ℝ × Point 2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Ico 0 T ×ˢ U)) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    ContDiffOn ℝ ∞ (fun z => f (t, z)) U :=
  hf.comp ((contDiffOn_const (c := t)).prodMk contDiffOn_id) (fun _ hz => ⟨ht, hz⟩)

private lemma hasDerivAt_partialAt_of_timeDeriv {U : Set (Point 2)} (hU : IsOpen U)
    {T : ℝ} {f : ℝ × Point 2 → ℝ} {gt : Point 2 → ℝ} {t : ℝ} {x : Point 2}
    (ht : t ∈ Set.Ioo 0 T) (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f (Set.Ico 0 T ×ˢ U))
    (hg_diff : DifferentiableAt ℝ gt x)
    (hdt : ∀ y ∈ U, deriv (fun s => f (s, y)) t = -gt y) (k : Fin 2) :
    HasDerivAt (fun s => partialAt (fun y => f (s, y)) x k) (-partialAt gt x k) t := by
  have hopen : IsOpen (Set.Ioo 0 T ×ˢ U) := isOpen_Ioo.prod hU
  have hsub : Set.Ioo 0 T ×ˢ U ⊆ Set.Ico 0 T ×ˢ U :=
    Set.prod_mono Set.Ioo_subset_Ico_self Set.Subset.rfl
  have hf_at : ContDiffAt ℝ ∞ f (t, x) := (hf.mono hsub).contDiffAt (hopen.mem_nhds ⟨ht, hx⟩)
  have h1 := hasDerivAt_spatial_partial_comm hf_at k
  have heq : partialAt (fun y => deriv (fun s => f (s, y)) t) x k = -partialAt gt x k := by
    rw [partialAt_congr_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds hx] with y hy; exact hdt y hy) k]
    exact partialAt_neg hg_diff k
  rwa [heq] at h1

private lemma dim2_hasDerivAt_p1_confFactor {X : Type} [TopologicalSpace X] {A : Atlas 2 X} {T : ℝ}
    {g : ℝ → X → Coefficients 2} (hT : 0 < T) (hrf : RicciFlow A T g)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (a : X) {x : Point 2} (hx : x ∈ (A a).target) (k : Fin 2) :
    HasDerivAt (fun s => partialAt (confFactor g a s) x k)
      (-partialAt (fun y => scalarCurv (g t a) y) x k) t := by
  have hR_cd_t := contDiffOn_slice (dim2_scalarCurv_contDiffOn hT hrf a) ⟨ht.1.le, ht.2⟩
  exact hasDerivAt_partialAt_of_timeDeriv (A a).open_target ht hx
    (dim2_confFactor_contDiffOn hT hrf a)
    ((hR_cd_t.contDiffAt ((A a).open_target.mem_nhds hx)).differentiableAt (by simp))
    (fun y hy => ((dim2_du_dt hT hrf ⟨ht.1.le, ht.2⟩ a hy).hasDerivAt (Ico_mem_nhds ht.1 ht.2)).deriv)
    k

private lemma dim2_hasDerivAt_p2_confFactor {X : Type} [TopologicalSpace X] {A : Atlas 2 X} {T : ℝ}
    {g : ℝ → X → Coefficients 2} (hT : 0 < T) (hrf : RicciFlow A T g)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (a : X) {x : Point 2} (hx : x ∈ (A a).target) (j k : Fin 2) :
    HasDerivAt (fun s => partialAt (fun y => partialAt (confFactor g a s) y k) x j)
      (-partialAt (fun y => partialAt (fun z => scalarCurv (g t a) z) y k) x j) t := by
  have hR_cd_t := contDiffOn_slice (dim2_scalarCurv_contDiffOn hT hrf a) ⟨ht.1.le, ht.2⟩
  have hp1_cd := contDiffOn_spatial_partial (A a).open_target hT (dim2_confFactor_contDiffOn hT hrf a) k
  exact hasDerivAt_partialAt_of_timeDeriv (A a).open_target ht hx hp1_cd
    ((contDiffOn_partialAt (A a).open_target hR_cd_t k).contDiffAt
      ((A a).open_target.mem_nhds hx) |>.differentiableAt (by simp))
    (fun y hy => (dim2_hasDerivAt_p1_confFactor hT hrf ht a hy k).deriv)
    j

private lemma dim2_hasDerivAt_laplacian_confFactor {X : Type} [TopologicalSpace X] {A : Atlas 2 X} {T : ℝ}
    {g : ℝ → X → Coefficients 2} (hT : 0 < T) (hrf : RicciFlow A T g)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (a : X) {x : Point 2} (hx : x ∈ (A a).target) :
    HasDerivAt (fun s => laplacian (g 0 a) (confFactor g a s) x)
      (-laplacian (g 0 a) (fun y => scalarCurv (g t a) y) x) t := by
  have hd_p1 : ∀ k : Fin 2, HasDerivAt (fun s => partialAt (confFactor g a s) x k)
      (-partialAt (fun y => scalarCurv (g t a) y) x k) t :=
    dim2_hasDerivAt_p1_confFactor hT hrf ht a hx
  have hd_p2 : ∀ j k : Fin 2,
      HasDerivAt (fun s => partialAt (fun y => partialAt (confFactor g a s) y k) x j)
        (-partialAt (fun y => partialAt (fun z => scalarCurv (g t a) z) y k) x j) t :=
    dim2_hasDerivAt_p2_confFactor hT hrf ht a hx
  have hsum : HasDerivAt
      (fun s => ∑ j : Fin 2, ∑ k : Fin 2, (g 0 a x)⁻¹ j k *
        (partialAt (fun y => partialAt (confFactor g a s) y k) x j -
          ∑ r : Fin 2, christoffel (g 0 a) x r j k * partialAt (confFactor g a s) x r))
      (∑ j : Fin 2, ∑ k : Fin 2, (g 0 a x)⁻¹ j k *
        (-partialAt (fun y => partialAt (fun z => scalarCurv (g t a) z) y k) x j -
          ∑ r : Fin 2, christoffel (g 0 a) x r j k *
            (-partialAt (fun y => scalarCurv (g t a) y) x r))) t :=
    HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ =>
      ((hd_p2 j k).fun_sub (HasDerivAt.fun_sum fun r _ => (hd_p1 r).const_mul _)).const_mul _
  have heq : (∑ j : Fin 2, ∑ k : Fin 2, (g 0 a x)⁻¹ j k *
        (-partialAt (fun y => partialAt (fun z => scalarCurv (g t a) z) y k) x j -
          ∑ r : Fin 2, christoffel (g 0 a) x r j k *
            (-partialAt (fun y => scalarCurv (g t a) y) x r))) =
      -laplacian (g 0 a) (fun y => scalarCurv (g t a) y) x := by
    unfold laplacian
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [mul_neg, Finset.sum_neg_distrib]; ring
  rw [heq] at hsum
  exact hsum

private lemma dim2_scalarCurv_pde {X : Type} [TopologicalSpace X] {A : Atlas 2 X} {T : ℝ}
    {g : ℝ → X → Coefficients 2} (hT : 0 < T) (hrf : RicciFlow A T g)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (a : X) {x : Point 2} (hx : x ∈ (A a).target) :
    HasDerivAt (fun s => scalarCurv (g s a) x)
      (scalarCurv (g t a) x ^ 2 +
        Real.exp (-confFactor g a t x) * laplacian (g 0 a) (fun y => scalarCurv (g t a) y) x) t := by
  have hR_eq : ∀ᶠ s in 𝓝 t, scalarCurv (g s a) x =
      Real.exp (-confFactor g a s x) * (scalarCurv (g 0 a) x - laplacian (g 0 a) (confFactor g a s) x) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact dim2_scalarCurv_eq_conformal hT hrf ⟨hs.1.le, hs.2⟩ a hx
  have hdu_t : HasDerivAt (fun s => confFactor g a s x) (-scalarCurv (g t a) x) t :=
    (dim2_du_dt hT hrf ⟨ht.1.le, ht.2⟩ a hx).hasDerivAt (Ico_mem_nhds ht.1 ht.2)
  have hd_lap := dim2_hasDerivAt_laplacian_confFactor hT hrf ht a hx
  have hprod := (hdu_t.fun_neg.exp).fun_mul ((hasDerivAt_const t (scalarCurv (g 0 a) x)).fun_sub hd_lap)
  have hRt_val : scalarCurv (g t a) x =
      Real.exp (-confFactor g a t x) * (scalarCurv (g 0 a) x - laplacian (g 0 a) (confFactor g a t) x) :=
    hR_eq.self_of_nhds
  have hval : Real.exp (-confFactor g a t x) * - -scalarCurv (g t a) x *
        (scalarCurv (g 0 a) x - laplacian (g 0 a) (confFactor g a t) x) +
      Real.exp (-confFactor g a t x) * (0 - -laplacian (g 0 a) (fun y => scalarCurv (g t a) y) x) =
      scalarCurv (g t a) x ^ 2 +
        Real.exp (-confFactor g a t x) * laplacian (g 0 a) (fun y => scalarCurv (g t a) y) x := by
    calc _ = scalarCurv (g t a) x *
          (Real.exp (-confFactor g a t x) * (scalarCurv (g 0 a) x - laplacian (g 0 a) (confFactor g a t) x)) +
          Real.exp (-confFactor g a t x) * laplacian (g 0 a) (fun y => scalarCurv (g t a) y) x := by ring
      _ = scalarCurv (g t a) x * scalarCurv (g t a) x +
          Real.exp (-confFactor g a t x) * laplacian (g 0 a) (fun y => scalarCurv (g t a) y) x := by rw [← hRt_val]
      _ = _ := by ring
  rw [hval] at hprod
  exact hprod.congr_of_eventuallyEq hR_eq

private lemma dim2_R_glob_continuousOn {X : Type} [TopologicalSpace X] {A : Atlas 2 X} {T : ℝ}
    {g : ℝ → X → Coefficients 2} (hA : SmoothAtlas A) (hT : 0 < T) (hrf : RicciFlow A T g) :
    ContinuousOn (fun p : ℝ × X => scalarCurv (g p.1 p.2) (A p.2 p.2)) (Set.Ico 0 T ×ˢ Set.univ) := by
  intro ⟨t, x⟩ ⟨ht, _⟩
  have hchart : ContinuousWithinAt (fun p : ℝ × X => scalarCurv (g p.1 x) (A x p.2))
      (Set.Ico 0 T ×ˢ (A x).source) (t, x) := by
    have h1 : ContinuousWithinAt (fun w : ℝ × Point 2 => scalarCurv (g w.1 x) w.2)
        (Set.Ico 0 T ×ˢ (A x).target) (t, A x x) :=
      (dim2_scalarCurv_contDiffOn hT hrf x).continuousOn (t, A x x) ⟨ht, (A x).map_source (hA.1 x)⟩
    have h2 : ContinuousWithinAt (fun p : ℝ × X => (p.1, A x p.2))
        (Set.Ico 0 T ×ˢ (A x).source) (t, x) :=
      continuousWithinAt_fst.prodMk
        (((A x).continuousOn.continuousWithinAt (hA.1 x)).comp continuousWithinAt_snd
          (fun _ hp => hp.2))
    exact ContinuousWithinAt.comp (f := fun p : ℝ × X => (p.1, A x p.2))
      (g := fun w : ℝ × Point 2 => scalarCurv (g w.1 x) w.2) h1 h2
      (fun _ hp => ⟨hp.1, (A x).map_source hp.2⟩)
  have hopen_mem : Set.Ico 0 T ×ˢ (A x).source ∈ 𝓝[Set.Ico 0 T ×ˢ Set.univ] (t, x) := by
    rw [nhdsWithin_prod_eq]
    exact Filter.prod_mem_prod self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ((A x).open_source.mem_nhds (hA.1 x)))
  have hcongr : (fun p : ℝ × X => scalarCurv (g p.1 p.2) (A p.2 p.2)) =ᶠ[𝓝[Set.Ico 0 T ×ˢ Set.univ] (t, x)]
      (fun p : ℝ × X => scalarCurv (g p.1 x) (A x p.2)) := by
    filter_upwards [hopen_mem] with p hp
    exact dim2_scalarCurv_chart hrf hp.1 p.2 x p.2 (hA.1 p.2) hp.2
  have hchart' : ContinuousWithinAt (fun p : ℝ × X => scalarCurv (g p.1 x) (A x p.2))
      (Set.Ico 0 T ×ˢ Set.univ) (t, x) :=
    hchart.mono_of_mem_nhdsWithin hopen_mem
  exact hchart'.congr_of_eventuallyEq hcongr rfl

private lemma dim2_min_at_zero_of_eps {X : Type} [TopologicalSpace X]
    {A : Atlas 2 X} {T : ℝ} {g : ℝ → X → Coefficients 2}
    (hA : SmoothAtlas A) (hT : 0 < T) (hrf : RicciFlow A T g)
    {t₁ t₀ ε : ℝ} (ht₁ : t₁ ∈ Set.Ico 0 T) (hε : 0 < ε) (ht₀ : t₀ ∈ Set.Icc 0 t₁)
    (x₀ : X)
    (hmin : ∀ p ∈ Set.Icc 0 t₁ ×ˢ (Set.univ : Set X),
      scalarCurv (g t₀ x₀) (A x₀ x₀) + ε * t₀ ≤ scalarCurv (g p.1 p.2) (A p.2 p.2) + ε * p.1) :
    t₀ = 0 := by
  by_contra ht₀0
  have ht₀_ioo : t₀ ∈ Set.Ioo 0 T :=
    ⟨lt_of_le_of_ne ht₀.1 (Ne.symm ht₀0), lt_of_le_of_lt ht₀.2 ht₁.2⟩
  have hd_F : HasDerivAt (fun s => scalarCurv (g s x₀) (A x₀ x₀) + ε * s)
      (scalarCurv (g t₀ x₀) (A x₀ x₀) ^ 2 +
        Real.exp (-confFactor g x₀ t₀ (A x₀ x₀)) *
          laplacian (g 0 x₀) (fun y => scalarCurv (g t₀ x₀) y) (A x₀ x₀) + ε) t₀ := by
    have h1 := dim2_scalarCurv_pde hT hrf ht₀_ioo x₀ ((A x₀).map_source (hA.1 x₀))
    have h2 := (hasDerivAt_id t₀).const_mul ε
    have h3 := h1.fun_add h2
    simpa [mul_one] using h3
  have hlocmin : IsLocalMin (fun y => scalarCurv (g t₀ x₀) y) (A x₀ x₀) := by
    filter_upwards [(A x₀).open_target.mem_nhds ((A x₀).map_source (hA.1 x₀))] with y hy
    have hx' : (A x₀).symm y ∈ (A x₀).source := (A x₀).map_target hy
    have h1 : scalarCurv (g t₀ ((A x₀).symm y)) (A ((A x₀).symm y) ((A x₀).symm y)) =
        scalarCurv (g t₀ x₀) y := by
      rw [dim2_scalarCurv_chart hrf ⟨ht₀_ioo.1.le, ht₀_ioo.2⟩ ((A x₀).symm y) x₀ ((A x₀).symm y)
        (hA.1 _) hx', (A x₀).right_inv hy]
    have h2 := hmin (t₀, (A x₀).symm y) ⟨ht₀, Set.mem_univ _⟩
    dsimp only at h2
    linarith
  have hR_cd_t0 : ContDiffAt ℝ ∞ (fun y => scalarCurv (g t₀ x₀) y) (A x₀ x₀) :=
    ((dim2_scalarCurv_contDiffOn hT hrf x₀).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hy => ⟨⟨ht₀_ioo.1.le, ht₀_ioo.2⟩, hy⟩)).contDiffAt
        ((A x₀).open_target.mem_nhds ((A x₀).map_source (hA.1 x₀)))
  have hlap_ge : 0 ≤ laplacian (g 0 x₀) (fun y => scalarCurv (g t₀ x₀) y) (A x₀ x₀) :=
    laplacian_nonneg_of_isLocalMin ((hrf.1 0 ⟨le_rfl, hT⟩).2.1 x₀ (A x₀ x₀)
      ((A x₀).map_source (hA.1 x₀))) hR_cd_t0 hlocmin
  have hd_pos : 0 < scalarCurv (g t₀ x₀) (A x₀ x₀) ^ 2 +
      Real.exp (-confFactor g x₀ t₀ (A x₀ x₀)) *
        laplacian (g 0 x₀) (fun y => scalarCurv (g t₀ x₀) y) (A x₀ x₀) + ε := by
    have hsq : 0 ≤ scalarCurv (g t₀ x₀) (A x₀ x₀) ^ 2 := sq_nonneg _
    have hprod_ge : 0 ≤ Real.exp (-confFactor g x₀ t₀ (A x₀ x₀)) *
        laplacian (g 0 x₀) (fun y => scalarCurv (g t₀ x₀) y) (A x₀ x₀) :=
      mul_nonneg (Real.exp_pos _).le hlap_ge
    linarith
  have hslope_lim := hd_F.tendsto_slope_zero_left
  have hpos_ev : ∀ᶠ h in 𝓝[<] (0 : ℝ),
      0 < h⁻¹ • ((scalarCurv (g (t₀ + h) x₀) (A x₀ x₀) + ε * (t₀ + h)) -
        (scalarCurv (g t₀ x₀) (A x₀ x₀) + ε * t₀)) :=
    (tendsto_order.1 hslope_lim).1 0 hd_pos
  have hmem_Icc : ∀ᶠ h in 𝓝[<] (0 : ℝ), t₀ + h ∈ Set.Icc 0 t₁ := by
    have h1 : ∀ᶠ h in 𝓝[<] (0 : ℝ), -t₀ < h :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (neg_lt_zero.mpr ht₀_ioo.1))
    filter_upwards [h1, self_mem_nhdsWithin] with h hgt (hlt : h < 0)
    exact ⟨by linarith, by linarith [ht₀.2]⟩
  obtain ⟨h, hh_pos, hh_icc, hh_neg⟩ := (hpos_ev.and (hmem_Icc.and self_mem_nhdsWithin)).exists
  have hle := hmin (t₀ + h, x₀) ⟨hh_icc, Set.mem_univ x₀⟩
  dsimp only at hle
  have hinv_neg : h⁻¹ < 0 := inv_lt_zero.mpr hh_neg
  rw [smul_eq_mul] at hh_pos
  nlinarith

private lemma lower_bound_of_min_at_zero {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {T : ℝ} (hT : 0 < T) {F : ℝ → X → ℝ}
    (hF : ContinuousOn (fun p : ℝ × X => F p.1 p.2) (Set.Ico 0 T ×ˢ Set.univ))
    (hmin0 : ∀ {t₁ t₀ ε : ℝ}, t₁ ∈ Set.Ico 0 T → 0 < ε → t₀ ∈ Set.Icc 0 t₁ → ∀ x₀ : X,
      (∀ p ∈ Set.Icc 0 t₁ ×ˢ (Set.univ : Set X), F t₀ x₀ + ε * t₀ ≤ F p.1 p.2 + ε * p.1) →
      t₀ = 0) :
    ∃ m : ℝ, ∀ t ∈ Set.Ico 0 T, ∀ x : X, m ≤ F t x := by
  have hF0 : ContinuousOn (fun x : X => F 0 x) Set.univ :=
    hF.comp ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
      (fun x _ => ⟨⟨le_rfl, hT⟩, Set.mem_univ x⟩)
  obtain ⟨x_min0, _, hx_min0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hF0
  refine ⟨F 0 x_min0, fun t₁ ht₁ x => ?_⟩
  suffices hε : ∀ ε : ℝ, 0 < ε → F 0 x_min0 ≤ F t₁ x + ε * t₁ by
    by_contra hlt
    push Not at hlt
    by_cases ht₁0 : t₁ = 0
    · subst ht₁0
      have h0 : F 0 x_min0 ≤ F 0 x := hx_min0 (Set.mem_univ x)
      linarith
    · have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1 (Ne.symm ht₁0)
      have := hε ((F 0 x_min0 - F t₁ x) / (2 * t₁)) (by positivity)
      have hsimp : (F 0 x_min0 - F t₁ x) / (2 * t₁) * t₁ = (F 0 x_min0 - F t₁ x) / 2 := by
        field_simp [ne_of_gt ht₁_pos]
      linarith
  intro ε hε
  let K : Set (ℝ × X) := Set.Icc 0 t₁ ×ˢ Set.univ
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hK_ne : K.Nonempty := ⟨(0, Classical.choice inferInstance), ⟨⟨le_rfl, ht₁.1⟩, Set.mem_univ _⟩⟩
  have hK_sub : K ⊆ Set.Ico 0 T ×ˢ Set.univ :=
    Set.prod_mono (fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht₁.2⟩) Set.Subset.rfl
  have hF_cont : ContinuousOn (fun p : ℝ × X => F p.1 p.2 + ε * p.1) K :=
    (hF.mono hK_sub).add ((continuousOn_const (c := ε)).mul continuousOn_fst)
  obtain ⟨⟨t₀, x₀⟩, ⟨ht₀, _⟩, hmin⟩ := hK_comp.exists_isMinOn hK_ne hF_cont
  have ht₀0 : t₀ = 0 := hmin0 ht₁ hε ht₀ x₀ (fun p hp => hmin hp)
  have hle : F t₀ x₀ + ε * t₀ ≤ F t₁ x + ε * t₁ :=
    hmin (a := (t₁, x)) ⟨⟨ht₁.1, le_rfl⟩, Set.mem_univ x⟩
  have hm0 : F 0 x_min0 ≤ F 0 x₀ := hx_min0 (Set.mem_univ x₀)
  simp only [ht₀0, mul_zero, add_zero] at hle
  linarith

private lemma dim2_R_glob_lower_bound {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {A : Atlas 2 X} {T : ℝ} {g : ℝ → X → Coefficients 2}
    (hA : SmoothAtlas A) (hT : 0 < T) (hrf : RicciFlow A T g) :
    ∃ m : ℝ, ∀ t ∈ Set.Ico 0 T, ∀ x : X, m ≤ scalarCurv (g t x) (A x x) :=
  lower_bound_of_min_at_zero hT (dim2_R_glob_continuousOn hA hT hrf)
    (fun ht₁ hε ht₀ x₀ hmin => dim2_min_at_zero_of_eps hA hT hrf ht₁ hε ht₀ x₀ hmin)

private lemma dim2_conformal_growth_bound {X : Type} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] {A : Atlas 2 X} {T : ℝ} {g : ℝ → X → Coefficients 2}
    (hA : SmoothAtlas A) (hT : 0 < T) (hrf : RicciFlow A T g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a x, x ∈ (A a).target → ∀ t₁ ∈ Set.Ico 0 T, ∀ t₂ ∈ Set.Ico 0 T,
      t₁ ≤ t₂ → confFactor g a t₂ x - confFactor g a t₁ x ≤ C * (t₂ - t₁) := by
  obtain ⟨m, hR_lb⟩ := dim2_R_glob_lower_bound hA hT hrf
  refine ⟨max 0 (-m), le_max_left 0 (-m), fun a x hx t₁ ht₁ t₂ ht₂ hle => ?_⟩
  have hcont : ContinuousOn (fun s => confFactor g a s x) (Set.Ico 0 T) := fun s hs =>
    (dim2_du_dt hT hrf hs a hx).continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun s => confFactor g a s x) (interior (Set.Ico 0 T)) := fun s hs =>
    ((dim2_du_dt hT hrf (interior_subset hs) a hx).differentiableWithinAt).mono interior_subset
  have hdle : ∀ s ∈ interior (Set.Ico 0 T), deriv (fun r => confFactor g a r x) s ≤ max 0 (-m) := by
    intro s hs
    have hs' := interior_subset hs
    rw [((dim2_du_dt hT hrf hs' a hx).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
    have hxs : (A a).symm x ∈ (A a).source := (A a).map_target hx
    have hR := hR_lb s hs' ((A a).symm x)
    rw [dim2_scalarCurv_chart hrf hs' ((A a).symm x) a ((A a).symm x) (hA.1 _) hxs,
      (A a).right_inv hx] at hR
    have : -m ≤ max 0 (-m) := le_max_right 0 (-m)
    linarith
  exact (convex_Ico 0 T).image_sub_le_mul_sub_of_deriv_le hcont hdiff hdle t₁ ht₁ t₂ ht₂ hle

-- Section 8: Main 2D Theorem
private lemma case_dim2 (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (A : Atlas 2 X) (T : ℝ) (g : ℝ → X → Coefficients 2)
    (hA : SmoothAtlas A) (hT : 0 < T) (hrf : RicciFlow A T g)
    (Y : ℝ → Type) [∀ t, MetricSpace (Y t)] [∀ t, CompactSpace (Y t)] [∀ t, Nonempty (Y t)]
    (hY : ∀ t ∈ Set.Ico 0 T, IntrinsicDistance A (g t) (Y t)) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z) (_ : Nonempty Z),
      Tendsto (fun t => GromovHausdorff.ghDist (Y t) Z) (𝓝[<] T) (𝓝 0) := by
  classical
  obtain ⟨_, F0, _⟩ := hY 0 ⟨le_rfl, hT⟩
  have hX_ne : Nonempty X := ⟨F0.symm (Classical.choice inferInstance)⟩
  obtain ⟨C, hC_nonneg, hu_growth⟩ := dim2_conformal_growth_bound hA hT hrf
  let u := confFactor g
  have hg_conf : ∀ t ∈ Set.Ico 0 T, ∀ a x, x ∈ (A a).target →
      g t a x = Real.exp (u a t x) • g 0 a x :=
    fun t ht a _ hx => dim2_g_conformal hT hrf ht a hx
  -- Step 7: Choose homeomorphisms F t : X ≃ₜ Y t and prove rescaled distance monotonicity
  have hmid : ∀ t (ht : t ∈ Set.Ico 0 T),
      ∀ x y : Y t, ∃ z : Y t, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2 :=
    fun t ht => (hY t ht).1
  have hF_ex : ∀ t : Set.Ico 0 T, ∃ F : X ≃ₜ Y t.1, ∀ a x, x ∈ (A a).source → ∀ ε : ℝ, 0 < ε →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ (A a).source ∧
        ∀ y ∈ U, ∀ z ∈ U,
          let r := normAt (g t.1 a) (A a x) (A a y - A a z)
          dist (F y) (F z) ≤ (1 + ε) * r ∧ r ≤ (1 + ε) * dist (F y) (F z) :=
    fun t => (hY t.1 t.2).2
  choose F hF using hF_ex
  let d : ∀ (t : Set.Ico 0 T), X → X → ℝ := fun t x y => dist (F t x) (F t y)
  let td : ∀ (t : Set.Ico 0 T), X → X → ℝ := fun t x y => Real.exp (-C * t.1 / 2) * d t x y
  have htd_mono : ∀ (t₁ t₂ : Set.Ico 0 T), t₁.1 ≤ t₂.1 → ∀ x y : X, td t₂ x y ≤ td t₁ x y := by
    intro t₁ t₂ hle x y
    suffices hdist : ∀ ε : ℝ, 0 < ε →
        d t₂ x y ≤ (1 + ε) ^ 2 * Real.exp (C * (t₂.1 - t₁.1) / 2) * d t₁ x y by
      have hd_le : d t₂ x y ≤ Real.exp (C * (t₂.1 - t₁.1) / 2) * d t₁ x y := by
        by_contra hgt
        push Not at hgt
        have hd1_pos : 0 < d t₁ x y := by
          by_contra hle0
          push Not at hle0
          have h0 : d t₁ x y = 0 := le_antisymm hle0 dist_nonneg
          have h1 := hdist 1 one_pos
          rw [h0, mul_zero] at h1 hgt
          have h2 : 0 ≤ d t₂ x y := dist_nonneg
          linarith
        have hK_pos : 0 < Real.exp (C * (t₂.1 - t₁.1) / 2) * d t₁ x y :=
          mul_pos (Real.exp_pos _) hd1_pos
        set η := (d t₂ x y - Real.exp (C * (t₂.1 - t₁.1) / 2) * d t₁ x y) /
          (Real.exp (C * (t₂.1 - t₁.1) / 2) * d t₁ x y)
        have hη : 0 < η := div_pos (sub_pos.mpr hgt) hK_pos
        let ε := min 1 (η / 4)
        have hε_pos : 0 < ε := by positivity
        have hε1 : ε ≤ 1 := min_le_left _ _
        have hε2 : ε ≤ η / 4 := min_le_right _ _
        have hsq : (1 + ε) ^ 2 ≤ 1 + 3 * ε := by nlinarith
        have h1 := hdist ε hε_pos
        have h2 : (1 + ε) ^ 2 * (Real.exp (C * (t₂.1 - t₁.1) / 2) * d t₁ x y) ≤
            (1 + 3 * (η / 4)) * (Real.exp (C * (t₂.1 - t₁.1) / 2) * d t₁ x y) := by
          have : (1 + ε) ^ 2 ≤ 1 + 3 * (η / 4) := by linarith
          exact mul_le_mul_of_nonneg_right this hK_pos.le
        have h3 : (1 + 3 * (η / 4)) * (Real.exp (C * (t₂.1 - t₁.1) / 2) * d t₁ x y) < d t₂ x y := by
          have hηK : η * (Real.exp (C * (t₂.1 - t₁.1) / 2) * d t₁ x y) =
              d t₂ x y - Real.exp (C * (t₂.1 - t₁.1) / 2) * d t₁ x y :=
            div_mul_cancel₀ _ (ne_of_gt hK_pos)
          linarith
        linarith
      calc td t₂ x y = Real.exp (-C * t₂.1 / 2) * d t₂ x y := rfl
        _ ≤ Real.exp (-C * t₂.1 / 2) * (Real.exp (C * (t₂.1 - t₁.1) / 2) * d t₁ x y) :=
            mul_le_mul_of_nonneg_left hd_le (Real.exp_pos _).le
        _ = (Real.exp (-C * t₂.1 / 2) * Real.exp (C * (t₂.1 - t₁.1) / 2)) * d t₁ x y := by ring
        _ = Real.exp (-C * t₁.1 / 2) * d t₁ x y := by
            rw [← Real.exp_add]; congr 2; ring
    -- Prove hdist via Lebesgue number + midpoint_extend
    intro ε hε
    let K := (1 + ε) ^ 2 * Real.exp (C * (t₂.1 - t₁.1) / 2)
    have hlocal (p : Y t₁.1) : ∃ U : Set (Y t₁.1), IsOpen U ∧ p ∈ U ∧
        ∀ q ∈ U, ∀ r ∈ U, dist (F t₂ ((F t₁).symm q)) (F t₂ ((F t₁).symm r)) ≤ K * dist q r := by
      let a := (F t₁).symm p
      have ha := hA.1 a
      obtain ⟨U, hU, hUa, _, hcompU⟩ := hF t₁ a a ha ε hε
      obtain ⟨V, hV, hVa, _, hcompV⟩ := hF t₂ a a ha ε hε
      refine ⟨(F t₁).symm ⁻¹' (U ∩ V), (hU.inter hV).preimage (F t₁).symm.continuous,
        ⟨hUa, hVa⟩, ?_⟩
      intro q hq r hr
      have h1 := (hcompU _ hq.1 _ hr.1).2
      have h2 := (hcompV _ hq.2 _ hr.2).1
      let v := A a ((F t₁).symm q) - A a ((F t₁).symm r)
      have ha_t := (A a).map_source ha
      have hratio : g t₂.1 a (A a a) = Real.exp (u a t₂.1 (A a a) - u a t₁.1 (A a a)) • g t₁.1 a (A a a) := by
        rw [hg_conf t₂.1 t₂.2 a (A a a) ha_t, hg_conf t₁.1 t₁.2 a (A a a) ha_t,
          smul_smul, ← Real.exp_add, sub_add_cancel]
      have hnorm : normAt (g t₂.1 a) (A a a) v =
          Real.exp ((u a t₂.1 (A a a) - u a t₁.1 (A a a)) / 2) * normAt (g t₁.1 a) (A a a) v := by
        have hsq : Real.sqrt (Real.exp (u a t₂.1 (A a a) - u a t₁.1 (A a a))) =
            Real.exp ((u a t₂.1 (A a a) - u a t₁.1 (A a a)) / 2) := by
          symm
          rw [← Real.sqrt_sq (Real.exp_pos _).le]
          congr 1
          rw [sq, ← Real.exp_add]
          congr 1; ring
        rw [normAt, normAt, ← hsq, ← Real.sqrt_mul (Real.exp_pos _).le]
        simp only [hratio, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, mul_assoc]
      have hexp_le : Real.exp ((u a t₂.1 (A a a) - u a t₁.1 (A a a)) / 2) ≤
          Real.exp (C * (t₂.1 - t₁.1) / 2) :=
        Real.exp_le_exp.mpr (by linarith [hu_growth a (A a a) ha_t t₁.1 t₁.2 t₂.1 t₂.2 hle])
      rw [(F t₁).apply_symm_apply, (F t₁).apply_symm_apply] at h1
      calc dist (F t₂ ((F t₁).symm q)) (F t₂ ((F t₁).symm r))
        _ ≤ (1 + ε) * normAt (g t₂.1 a) (A a a) v := h2
        _ = (1 + ε) * (Real.exp ((u a t₂.1 (A a a) - u a t₁.1 (A a a)) / 2) *
            normAt (g t₁.1 a) (A a a) v) := by rw [hnorm]
        _ ≤ (1 + ε) * (Real.exp (C * (t₂.1 - t₁.1) / 2) *
            ((1 + ε) * dist q r)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            exact mul_le_mul hexp_le h1 (Real.sqrt_nonneg _) (Real.exp_pos _).le
        _ = K * dist q r := by simp only [K]; ring
    choose U hU hUp hbound using hlocal
    obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU (fun p _ =>
      Set.mem_iUnion.mpr ⟨p, hUp p⟩)
    have hglob := midpoint_extend (fun p => F t₂ ((F t₁).symm p)) K δ hδ (hmid t₁.1 t₁.2) (by
      intro p q hpq
      obtain ⟨i, hi⟩ := hball p (Set.mem_univ p)
      exact hbound i p (hi (Metric.mem_ball_self hδ)) q (hi (by rw [Metric.mem_ball, dist_comm]; exact hpq)))
    simpa [d] using hglob (F t₁ x) (F t₁ y)
  -- Step 8: Pointwise limit tdT and uniform convergence on X × X
  let t0 : Set.Ico 0 T := ⟨0, ⟨le_rfl, hT⟩⟩
  have htd0 : ∀ x y : X, td t0 x y = d t0 x y := fun x y => by simp [td, t0]
  let tdT : X → X → ℝ := fun x y => sInf (Set.range fun t : Set.Ico 0 T => td t x y)
  have htd_nonneg : ∀ (t : Set.Ico 0 T) (x y : X), 0 ≤ td t x y := fun t x y =>
    mul_nonneg (Real.exp_pos _).le dist_nonneg
  have htdT_le : ∀ (t : Set.Ico 0 T) (x y : X), tdT x y ≤ td t x y := fun t x y =>
    csInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact htd_nonneg s x y⟩ ⟨t, rfl⟩
  have htdT_nonneg : ∀ x y : X, 0 ≤ tdT x y := fun x y =>
    le_csInf ⟨td t0 x y, ⟨t0, rfl⟩⟩ (by rintro _ ⟨s, rfl⟩; exact htd_nonneg s x y)
  have htd_tendsto : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ t₁ : Set.Ico 0 T, ∀ t : Set.Ico 0 T, t₁.1 ≤ t.1 → td t x y - tdT x y < ε := by
    intro x y ε hε
    have hlt : tdT x y < tdT x y + ε := by linarith
    have hne_rng : (Set.range fun t : Set.Ico 0 T => td t x y).Nonempty := ⟨td t0 x y, ⟨t0, rfl⟩⟩
    obtain ⟨_, ⟨t₁, rfl⟩, ht₁⟩ := exists_lt_of_csInf_lt hne_rng hlt
    exact ⟨t₁, fun t hle => by linarith [htd_mono t₁ t hle x y]⟩
  have htd_lip : ∀ (t : Set.Ico 0 T) (x y x' y' : X),
      |td t x y - td t x' y'| ≤ d t0 x x' + d t0 y y' := by
    intro t x y x' y'
    have h1 : td t x y ≤ td t x x' + td t x' y' + td t y' y := by
      simp only [td, d]
      have := dist_triangle (F t x) (F t x') (F t y)
      have := dist_triangle (F t x') (F t y') (F t y)
      have hpos := (Real.exp_pos (-C * t.1 / 2)).le
      nlinarith [dist_comm (F t y') (F t y)]
    have h2 : td t x' y' ≤ td t x' x + td t x y + td t y y' := by
      simp only [td, d]
      have := dist_triangle (F t x') (F t x) (F t y')
      have := dist_triangle (F t x) (F t y) (F t y')
      have hpos := (Real.exp_pos (-C * t.1 / 2)).le
      nlinarith [dist_comm (F t x') (F t x)]
    have hsym : ∀ a b, td t a b = td t b a := fun a b => by simp [td, d, dist_comm]
    have hm1 : td t x x' ≤ d t0 x x' := by simpa [htd0] using htd_mono t0 t t.2.1 x x'
    have hm2 : td t y y' ≤ d t0 y y' := by simpa [htd0] using htd_mono t0 t t.2.1 y y'
    rw [abs_le]
    constructor <;> linarith [hsym x' x, hsym y' y]
  have htdT_lip : ∀ x y x' y' : X, |tdT x y - tdT x' y'| ≤ d t0 x x' + d t0 y y' := by
    intro x y x' y'
    rw [abs_le]
    constructor
    · suffices ∀ ε > 0, -(d t0 x x' + d t0 y y') - ε ≤ tdT x y - tdT x' y' by
        by_contra hlt; push Not at hlt
        linarith [this (( -(d t0 x x' + d t0 y y') - (tdT x y - tdT x' y') ) / 2) (by linarith)]
      intro ε hε
      obtain ⟨t₁, ht₁⟩ := htd_tendsto x y ε hε
      have h1 := ht₁ t₁ le_rfl
      have h2 := htdT_le t₁ x' y'
      have h3 := (abs_le.mp (htd_lip t₁ x y x' y')).1
      linarith
    · suffices ∀ ε > 0, tdT x y - tdT x' y' ≤ d t0 x x' + d t0 y y' + ε by
        by_contra hlt; push Not at hlt
        linarith [this (((tdT x y - tdT x' y') - (d t0 x x' + d t0 y y')) / 2) (by linarith)]
      intro ε hε
      obtain ⟨t₁, ht₁⟩ := htd_tendsto x' y' ε hε
      have h1 := ht₁ t₁ le_rfl
      have h2 := htdT_le t₁ x y
      have h3 := (abs_le.mp (htd_lip t₁ x y x' y')).2
      linarith
  -- Uniform convergence of td t to tdT
  have htd_unif : ∀ ε : ℝ, 0 < ε → ∃ t₁ ∈ Set.Ico 0 T,
      ∀ (t : Set.Ico 0 T), t₁ ≤ t.1 → ∀ x y : X, |td t x y - tdT x y| ≤ ε := by
    intro ε hε
    let δ := ε / 6
    have hδ : 0 < δ := by positivity
    -- Cover compact X by finitely many d t0-balls of radius δ
    have hcov : (Set.univ : Set X) ⊆ ⋃ p : X, {q : X | d t0 p q < δ} := fun x _ =>
      Set.mem_iUnion.mpr ⟨x, by simp [d, hδ]⟩
    have hopen : ∀ p : X, IsOpen {q : X | d t0 p q < δ} := fun p => by
      have : {q : X | d t0 p q < δ} = (F t0) ⁻¹' Metric.ball (F t0 p) δ := by
        ext q; simp [d, Metric.mem_ball, dist_comm]
      rw [this]
      exact Metric.isOpen_ball.preimage (F t0).continuous
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
    -- For each pair (p, q) ∈ S ×ˢ S, pick time t_{p,q}
    have hpair : ∀ pq : X × X, ∃ t₁ : Set.Ico 0 T,
        ∀ t : Set.Ico 0 T, t₁.1 ≤ t.1 → td t pq.1 pq.2 - tdT pq.1 pq.2 < δ :=
      fun pq => htd_tendsto pq.1 pq.2 δ hδ
    choose tpq htpq using hpair
    have hSS_ne : (S ×ˢ S).Nonempty := by
      obtain ⟨x₀⟩ := hX_ne
      obtain ⟨p, hp, _⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x₀))
      exact ⟨(p, p), Finset.mem_product.mpr ⟨hp, hp⟩⟩
    let M : ℝ := (S ×ˢ S).sup' hSS_ne (fun pq => (tpq pq).1)
    have hM_mem : M ∈ Set.Ico 0 T := by
      obtain ⟨pq₀, _, hmax⟩ := Finset.exists_mem_eq_sup' hSS_ne (fun pq => (tpq pq).1)
      change (S ×ˢ S).sup' hSS_ne (fun pq => (tpq pq).1) ∈ Set.Ico 0 T
      rw [hmax]
      exact (tpq pq₀).2
    refine ⟨M, hM_mem, fun t ht x y => ?_⟩
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
    obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ y))
    have hle_pq : (tpq (p, q)).1 ≤ t.1 :=
      le_trans (Finset.le_sup' (f := fun pq => (tpq pq).1) (Finset.mem_product.mpr ⟨hp, hq⟩)) ht
    have h1 := htpq (p, q) t hle_pq
    have h2 := htd_lip t x y p q
    have h3 := htdT_lip x y p q
    have hxp' : d t0 x p < δ := by simpa [d, dist_comm] using hxp
    have hyq' : d t0 y q < δ := by simpa [d, dist_comm] using hyq
    have hge : 0 ≤ td t x y - tdT x y := sub_nonneg.mpr (htdT_le t x y)
    rw [abs_of_nonneg hge]
    have habs2 := (abs_le.mp h2).2
    have habs3 := (abs_le.mp h3).1
    dsimp only [δ] at h1 hxp' hyq'
    linarith
  -- Step 9: Limit pseudometric dT and SeparationQuotient Z
  let dT : X → X → ℝ := fun x y => Real.exp (C * T / 2) * tdT x y
  have hdT_self : ∀ x : X, dT x x = 0 := fun x => by
    have h0 : tdT x x = 0 := le_antisymm (by simpa [td, d] using htdT_le t0 x x) (htdT_nonneg x x)
    simp [dT, h0]
  have hdT_comm : ∀ x y : X, dT x y = dT y x := fun x y => by
    have hsym : ∀ t : Set.Ico 0 T, td t x y = td t y x := fun t => by simp [td, d, dist_comm]
    simp only [dT, tdT]
    congr 2; ext r; simp [hsym]
  have hdT_tri : ∀ x y z : X, dT x z ≤ dT x y + dT y z := fun x y z => by
    suffices h : tdT x z ≤ tdT x y + tdT y z by
      simp only [dT]; nlinarith [Real.exp_pos (C * T / 2)]
    suffices hε : ∀ ε > 0, tdT x z ≤ tdT x y + tdT y z + 2 * ε by
      by_contra hlt; push Not at hlt
      linarith [hε ((tdT x z - (tdT x y + tdT y z)) / 4) (by linarith)]
    intro ε hε
    obtain ⟨t₁, ht₁⟩ := htd_tendsto x y ε hε
    obtain ⟨t₂, ht₂⟩ := htd_tendsto y z ε hε
    let t_max : Set.Ico 0 T := ⟨max t₁.1 t₂.1, ⟨le_trans t₁.2.1 (le_max_left _ _),
      max_lt t₁.2.2 t₂.2.2⟩⟩
    have h1 := ht₁ t_max (le_max_left _ _)
    have h2 := ht₂ t_max (le_max_right _ _)
    have h3 : td t_max x z ≤ td t_max x y + td t_max y z := by
      simp only [td, d]
      nlinarith [dist_triangle (F t_max x) (F t_max y) (F t_max z),
        Real.exp_pos (-C * t_max.1 / 2)]
    linarith [htdT_le t_max x z]
  let pm : PseudoMetricSpace (XLimit X) :=
    { dist := fun a b => dT a.val b.val
      dist_self := fun a => hdT_self a.val
      dist_comm := fun a b => hdT_comm a.val b.val
      dist_triangle := fun a b c => hdT_tri a.val b.val c.val }
  let _ : PseudoMetricSpace (XLimit X) := pm
  let Z : Type := SeparationQuotient (XLimit X)
  let q : X → Z := fun x => SeparationQuotient.mk ⟨x⟩
  have hq_cont' : Continuous q := by
    have hid_cont : Continuous (fun x : X => (⟨x⟩ : XLimit X)) := by
      rw [continuous_iff_continuousAt]
      intro x
      rw [Metric.continuousAt_iff']
      intro ε hε
      have hopen : IsOpen {y : X | d t0 x y < ε / (Real.exp (C * T / 2) + 1)} := by
        have : {y : X | d t0 x y < ε / (Real.exp (C * T / 2) + 1)} =
            (F t0) ⁻¹' Metric.ball (F t0 x) (ε / (Real.exp (C * T / 2) + 1)) := by
          ext y; simp [d, Metric.mem_ball, dist_comm]
        rw [this]
        exact Metric.isOpen_ball.preimage (F t0).continuous
      filter_upwards [hopen.mem_nhds (by
        change d t0 x x < _
        simp only [d, dist_self]
        positivity)] with y hy
      change dT y x < ε
      rw [hdT_comm]
      have hle1 : tdT x y ≤ d t0 x y := by simpa [htd0] using htdT_le t0 x y
      have hpos_e : 0 < Real.exp (C * T / 2) := Real.exp_pos _
      calc dT x y = Real.exp (C * T / 2) * tdT x y := rfl
        _ ≤ Real.exp (C * T / 2) * d t0 x y := mul_le_mul_of_nonneg_left hle1 hpos_e.le
        _ < Real.exp (C * T / 2) * (ε / (Real.exp (C * T / 2) + 1)) :=
            mul_lt_mul_of_pos_left hy hpos_e
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
            nlinarith
    exact SeparationQuotient.continuous_mk.comp hid_cont
  have hq_surj : Function.Surjective q := fun z => by
    obtain ⟨⟨x⟩, rfl⟩ := SeparationQuotient.surjective_mk z
    exact ⟨x, rfl⟩
  have hZ_comp : CompactSpace Z := by
    rw [← isCompact_univ_iff, ← Set.range_eq_univ.mpr hq_surj, ← Set.image_univ]
    exact isCompact_univ.image hq_cont'
  have hZ_ne : Nonempty Z := ⟨q (Classical.choice hX_ne)⟩
  -- Uniform convergence of d t to dT
  have hd_unif : ∀ ε : ℝ, 0 < ε → ∃ t₁ ∈ Set.Ico 0 T,
      ∀ (t : Set.Ico 0 T), t₁ ≤ t.1 → ∀ x y : X, |d t x y - dT x y| ≤ ε := by
    intro ε hε
    let D0 := Metric.diam (Set.univ : Set (Y t0.1))
    have hD0_nn : 0 ≤ D0 := Metric.diam_nonneg
    have htdT_bd : ∀ x y : X, tdT x y ≤ D0 := fun x y => by
      calc tdT x y ≤ td t0 x y := htdT_le t0 x y
        _ = d t0 x y := htd0 x y
        _ ≤ D0 := Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
    -- e^{C t / 2} * td t - e^{C T / 2} * tdT
    -- = e^{C t / 2} * (td t - tdT) + (e^{C t / 2} - e^{C T / 2}) * tdT
    have hE_pos : 0 < Real.exp (C * T / 2) := Real.exp_pos _
    obtain ⟨t₁, ht₁, htd_close⟩ := htd_unif (ε / (2 * Real.exp (C * T / 2))) (by positivity)
    have hcont_exp : Continuous (fun s : ℝ => Real.exp (C * s / 2)) := by fun_prop
    have hexp_lim : Tendsto (fun s : ℝ => |Real.exp (C * s / 2) - Real.exp (C * T / 2)|)
        (𝓝[<] T) (𝓝 0) := by
      have h := (hcont_exp.continuousAt (x := T)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio T))
      simpa using (h.sub (tendsto_const_nhds (x := Real.exp (C * T / 2)))).abs
    have hev_exp : ∀ᶠ s in 𝓝[<] T,
        |Real.exp (C * s / 2) - Real.exp (C * T / 2)| * (D0 + 1) < ε / 2 := by
      have hlim := hexp_lim.mul_const (D0 + 1)
      rw [zero_mul] at hlim
      exact (tendsto_order.1 hlim).2 (ε / 2) (by positivity)
    obtain ⟨δ, hδ, hsub_δ⟩ := Metric.mem_nhdsWithin_iff.mp hev_exp
    let t₂ := max t₁ (max 0 (T - δ / 2))
    have ht₂_mem : t₂ ∈ Set.Ico 0 T := by
      refine ⟨le_trans (le_max_left 0 _) (le_max_right _ _), max_lt ht₁.2 (max_lt hT (by linarith))⟩
    refine ⟨t₂, ht₂_mem, fun t ht x y => ?_⟩
    have h1 : t₁ ≤ t.1 := le_trans (le_max_left _ _) ht
    have h2 : T - δ / 2 ≤ t.1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
    have ht_ball : t.1 ∈ Metric.ball T δ ∩ Set.Iio T := ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr t.2.2)]; linarith, t.2.2⟩
    have hexp_diff : |Real.exp (C * t.1 / 2) - Real.exp (C * T / 2)| * (D0 + 1) < ε / 2 :=
      hsub_δ ht_ball
    have hd_eq : d t x y = Real.exp (C * t.1 / 2) * td t x y := by
      simp only [td, ← mul_assoc, ← Real.exp_add]
      have : C * t.1 / 2 + -C * t.1 / 2 = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    have hsplit : d t x y - dT x y =
        Real.exp (C * t.1 / 2) * (td t x y - tdT x y) +
        (Real.exp (C * t.1 / 2) - Real.exp (C * T / 2)) * tdT x y := by
      rw [hd_eq]; simp only [dT]; ring
    have he_le : Real.exp (C * t.1 / 2) ≤ Real.exp (C * T / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [t.2.2])
    have hb1 : |Real.exp (C * t.1 / 2) * (td t x y - tdT x y)| ≤ ε / 2 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (C * t.1 / 2) * |td t x y - tdT x y|
        _ ≤ Real.exp (C * T / 2) * (ε / (2 * Real.exp (C * T / 2))) :=
            mul_le_mul he_le (htd_close t h1 x y) (abs_nonneg _) hE_pos.le
        _ = ε / 2 := by field_simp [ne_of_gt hE_pos]
    have hb2 : |(Real.exp (C * t.1 / 2) - Real.exp (C * T / 2)) * tdT x y| ≤ ε / 2 := by
      rw [abs_mul, abs_of_nonneg (htdT_nonneg x y)]
      have : tdT x y ≤ D0 + 1 := by linarith [htdT_bd x y]
      calc |Real.exp (C * t.1 / 2) - Real.exp (C * T / 2)| * tdT x y
        _ ≤ |Real.exp (C * t.1 / 2) - Real.exp (C * T / 2)| * (D0 + 1) :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ ≤ ε / 2 := hexp_diff.le
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  -- Step 10: Gromov-Hausdorff convergence to Z
  refine ⟨Z, inferInstance, hZ_comp, hZ_ne, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t₁, ht₁, hclose⟩ := hd_unif ε hε
  have hev : ∀ᶠ s in 𝓝[<] T, s ∈ Set.Ico t₁ T := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht₁.2),
      self_mem_nhdsWithin (s := Set.Iio T)] with s hs1 hs2
    exact ⟨le_of_lt hs1, hs2⟩
  filter_upwards [hev] with s hs
  have hs_ico : s ∈ Set.Ico 0 T := ⟨le_trans ht₁.1 hs.1, hs.2⟩
  let st : Set.Ico 0 T := ⟨s, hs_ico⟩
  have hgh_nn : 0 ≤ GromovHausdorff.ghDist (Y s) Z := by
    unfold GromovHausdorff.ghDist
    exact dist_nonneg
  have hgh_le : GromovHausdorff.ghDist (Y s) Z ≤ ε / 2 := by
    let Φ : ↥(Set.univ : Set (Y s)) → Z := fun p => q ((F st).symm p.1)
    have h1 := GromovHausdorff.ghDist_le_of_approx_subsets Φ (ε₁ := 0) (ε₂ := ε) (ε₃ := 0)
      (fun p => ⟨p, Set.mem_univ p, by simp⟩)
      (fun z => by
        obtain ⟨x, rfl⟩ := hq_surj z
        exact ⟨⟨F st x, Set.mem_univ _⟩, by simp [Φ]⟩)
      (fun p r => by
        have hdist_q : dist (Φ p) (Φ r) = dT ((F st).symm p.1) ((F st).symm r.1) :=
          SeparationQuotient.dist_mk (⟨(F st).symm p.1⟩ : XLimit X) (⟨(F st).symm r.1⟩ : XLimit X)
        have hdist_Y : dist p r = d st ((F st).symm p.1) ((F st).symm r.1) := by
          simp [d, Subtype.dist_eq]
        rw [hdist_q, hdist_Y]
        exact hclose st hs.1 ((F st).symm p.1) ((F st).symm r.1))
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hgh_nn]
  linarith

end OMA.P_mo_257697_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_257697_R1_H2_R1.H1 := by
  intro n hn X _ _ _ _ A T g hA hT hmax hns Y _ _ _ hY
  interval_cases n
  · exfalso
    apply hns
    intro t _ a u _
    ext i
    exact Fin.elim0 i
  · exact False.elim (OMA.P_mo_257697_R1_H2_R1_H1.case_dim1 X A T g hT hmax)
  · exact OMA.P_mo_257697_R1_H2_R1_H1.case_dim2 X A T g hA hT hmax.1 Y hY
