import OMAReductions.R_least_surface_cells_around_unit_spheres_fcc_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

/-!
Proof of least-surface-cells-around-unit-spheres-fcc.R1.H1:
Sharp three-dimensional Euclidean isoperimetric inequality for De Giorgi variational perimeter
on finite-volume null-measurable sets (possibly unbounded).

1. Reduce NullMeasurableSet D to a measurable representative D' with D =ᵐ[volume] D'.
2. For each R ≥ 1, approximate A_R = D' ∩ B(0, R) inside (-M, M)^3 (M = 2*(R+2)) by a strictly
   positive polynomial q and construct the smooth Knothe-Rosenblatt transport map T : (-M, M)^3 → B_3.
3. Cut off T by an explicit C^1 radial bump chi_R(x) = eta((‖x‖^2 - R^2) / (2*R + 1)) supported in
   closedBall 0 (R + 1) with chi_R = 1 on B(0, R) and ‖fderiv chi_R‖ ≤ 3. Since div T ≥ 0 on (-M, M)^3
   and ‖T‖ ≤ 1, we get div(chi_R • T) ≥ -3 on D' \ B(0, R) and div(chi_R • T) = div T on A_R.
4. Sending the polynomial approximation errors to 0 and then R → ∞ yields
   36 * π * (volume.real D)^2 ≤ (perimeter D).toReal^3.
-/

namespace OMA.P_least_surface_cells_around_unit_spheres_fcc_R1_H1

open OMA.S_least_surface_cells_around_unit_spheres_fcc
open MeasureTheory
open scoped BigOperators ContDiff ENNReal

private abbrev Vector (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def coordinateDerivative {n : ℕ} (i : Fin n)
    (f : Vector n → ℝ) (x : Vector n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

private lemma coordinateDerivative_eq_fderiv_apply {n : ℕ} (X : Vector n → Vector n)
    (i : Fin n) (x : Vector n) (hX : DifferentiableAt ℝ X x) :
    coordinateDerivative i (fun y => X y i) x = (fderiv ℝ X x (EuclideanSpace.single i 1)) i := by
  unfold coordinateDerivative
  let proj : Vector n →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcomp : (fun y => X y i) = proj ∘ X := rfl
  rw [hcomp, fderiv_comp x proj.differentiableAt hX, ContinuousLinearMap.fderiv]
  rfl

-- == Section 2: Explicit 1D ball-coordinate diffeomorphisms `H_m : (-1, 1) ≃ (0, 1)`

private noncomputable def psiVal (m : ℕ) (t : ℝ) : ℝ :=
  match m with
  | 0 => 1
  | 1 => Real.sqrt (1 - t ^ 2)
  | 2 => 1 - t ^ 2
  | _ => (1 - t ^ 2) * Real.sqrt (1 - t ^ 2)

private noncomputable def cVal (m : ℕ) : ℝ :=
  match m with
  | 0 => 2
  | 1 => Real.pi / 2
  | 2 => 4 / 3
  | _ => 3 * Real.pi / 8

private noncomputable def Hfun (m : ℕ) (t : ℝ) : ℝ :=
  match m with
  | 0 => (t + 1) / 2
  | 1 => (t * Real.sqrt (1 - t ^ 2) + Real.arcsin t + Real.pi / 2) / Real.pi
  | 2 => (3 * t - t ^ 3 + 2) / 4
  | _ => (t * (5 - 2 * t ^ 2) * Real.sqrt (1 - t ^ 2) +
      3 * Real.arcsin t + 3 * Real.pi / 2) / (3 * Real.pi)

private lemma cVal_pos (m : ℕ) : 0 < cVal m := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases m with _ | _ | _ | m <;> simp only [cVal] <;> linarith

private lemma psiVal_pos (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : 0 < psiVal m t := by
  have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rcases m with _ | _ | _ | m
  · simp only [psiVal]; norm_num
  · simp only [psiVal]; exact Real.sqrt_pos.mpr h1
  · simp only [psiVal]; exact h1
  · simp only [psiVal]; exact mul_pos h1 (Real.sqrt_pos.mpr h1)

private lemma Hfun_continuous (m : ℕ) : Continuous (Hfun m) := by
  rcases m with _ | _ | _ | m
  · change Continuous (fun t : ℝ => (t + 1) / 2); fun_prop
  · change Continuous (fun t : ℝ => (t * Real.sqrt (1 - t ^ 2) + Real.arcsin t + Real.pi / 2) / Real.pi); fun_prop
  · change Continuous (fun t : ℝ => (3 * t - t ^ 3 + 2) / 4); fun_prop
  · change Continuous (fun t : ℝ =>
      (t * (5 - 2 * t ^ 2) * Real.sqrt (1 - t ^ 2) + 3 * Real.arcsin t + 3 * Real.pi / 2) / (3 * Real.pi))
    fun_prop

private lemma Hfun_neg_one (m : ℕ) : Hfun m (-1) = 0 := by
  rcases m with _ | _ | _ | m
  · simp only [Hfun]; norm_num
  · simp only [Hfun, Real.arcsin_neg_one]
    rw [show (1 : ℝ) - (-1 : ℝ) ^ 2 = 0 by norm_num, Real.sqrt_zero]
    ring
  · simp only [Hfun]; norm_num
  · simp only [Hfun, Real.arcsin_neg_one]
    rw [show (1 : ℝ) - (-1 : ℝ) ^ 2 = 0 by norm_num, Real.sqrt_zero]
    ring

private lemma Hfun_one (m : ℕ) : Hfun m 1 = 1 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rcases m with _ | _ | _ | m
  · simp only [Hfun]; norm_num
  · simp only [Hfun, Real.arcsin_one]
    rw [show (1 : ℝ) - (1 : ℝ) ^ 2 = 0 by norm_num, Real.sqrt_zero,
      mul_zero, zero_add, add_halves, div_self hpi]
  · simp only [Hfun]; norm_num
  · simp only [Hfun, Real.arcsin_one]
    have h3pi : 3 * Real.pi ≠ 0 := by positivity
    rw [show (1 : ℝ) - (1 : ℝ) ^ 2 = 0 by norm_num, Real.sqrt_zero,
      mul_zero, zero_add, show 3 * (Real.pi / 2) + 3 * Real.pi / 2 = 3 * Real.pi by ring,
      div_self h3pi]

private lemma Hfun_hasDerivAt (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (Hfun m) (psiVal m t / cVal m) t := by
  have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h1ne : 1 - t ^ 2 ≠ 0 := h1.ne'
  have hsq : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hne1 : t ≠ -1 := ne_of_gt ht.1
  have hne2 : t ≠ 1 := ne_of_lt ht.2
  have hpow2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
      ((-2 * t) / (2 * Real.sqrt (1 - t ^ 2))) t := by
    have hinner : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub hpow2).congr_deriv (by ring)
    exact hinner.sqrt h1ne
  have harcsin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - t ^ 2)) t :=
    Real.hasDerivAt_arcsin hne1 hne2
  rcases m with _ | _ | _ | m
  · change HasDerivAt (fun x : ℝ => (x + 1) / 2) (1 / 2) t
    simpa using ((hasDerivAt_id' t).add_const 1).div_const 2
  · change HasDerivAt (fun x : ℝ => (x * Real.sqrt (1 - x ^ 2) + Real.arcsin x + Real.pi / 2) / Real.pi)
      (Real.sqrt (1 - t ^ 2) / (Real.pi / 2)) t
    have hmul := (hasDerivAt_id' t).mul hsqrt
    have hsum := (hmul.add harcsin).add_const (Real.pi / 2)
    have hdiv := hsum.div_const Real.pi
    refine hdiv.congr_deriv ?_
    field_simp [hsq, hpi]
    ring_nf
    rw [Real.sq_sqrt h1.le]
    ring
  · change HasDerivAt (fun x : ℝ => (3 * x - x ^ 3 + 2) / 4) ((1 - t ^ 2) / (4 / 3)) t
    have hpow3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    have h1' := ((hasDerivAt_id' t).const_mul 3).sub hpow3
    have h2' := (h1'.add_const 2).div_const 4
    exact h2'.congr_deriv (by ring)
  · change HasDerivAt (fun x : ℝ =>
        (x * (5 - 2 * x ^ 2) * Real.sqrt (1 - x ^ 2) + 3 * Real.arcsin x + 3 * Real.pi / 2) / (3 * Real.pi))
      ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2) / (3 * Real.pi / 8)) t
    have hpoly : HasDerivAt (fun x : ℝ => x * (5 - 2 * x ^ 2)) (5 - 6 * t ^ 2) t := by
      have hp1 : HasDerivAt (fun x : ℝ => 5 - 2 * x ^ 2) (-4 * t) t :=
        ((hasDerivAt_const t (5 : ℝ)).sub (hpow2.const_mul 2)).congr_deriv (by ring)
      exact ((hasDerivAt_id' t).mul hp1).congr_deriv (by ring)
    have hmul := hpoly.mul hsqrt
    have hsum := (hmul.add (harcsin.const_mul 3)).add_const (3 * Real.pi / 2)
    have hdiv := hsum.div_const (3 * Real.pi)
    refine hdiv.congr_deriv ?_
    field_simp [hsq, hpi]
    ring_nf
    rw [Real.sq_sqrt h1.le]
    ring

private lemma Hfun_contDiffAt (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (Hfun m) t := by
  have h1ne : 1 - t ^ 2 ≠ 0 := (by nlinarith [ht.1, ht.2] : 0 < 1 - t ^ 2).ne'
  have hne1 : t ≠ -1 := ne_of_gt ht.1
  have hne2 : t ≠ 1 := ne_of_lt ht.2
  have hsqrt : ContDiffAt ℝ ∞ (fun x : ℝ => Real.sqrt (1 - x ^ 2)) t :=
    ContDiffAt.sqrt (by fun_prop) h1ne
  have harcsin : ContDiffAt ℝ ∞ Real.arcsin t := Real.contDiffAt_arcsin hne1 hne2
  rcases m with _ | _ | _ | m
  · change ContDiffAt ℝ ∞ (fun x : ℝ => (x + 1) / 2) t; fun_prop
  · change ContDiffAt ℝ ∞ (fun x : ℝ => (x * Real.sqrt (1 - x ^ 2) + Real.arcsin x + Real.pi / 2) / Real.pi) t
    exact ((((contDiffAt_id.mul hsqrt).add harcsin).add contDiffAt_const).div_const Real.pi)
  · change ContDiffAt ℝ ∞ (fun x : ℝ => (3 * x - x ^ 3 + 2) / 4) t; fun_prop
  · change ContDiffAt ℝ ∞ (fun x : ℝ =>
      (x * (5 - 2 * x ^ 2) * Real.sqrt (1 - x ^ 2) + 3 * Real.arcsin x + 3 * Real.pi / 2) / (3 * Real.pi)) t
    have hpoly : ContDiffAt ℝ ∞ (fun x : ℝ => x * (5 - 2 * x ^ 2)) t := by fun_prop
    exact ((((hpoly.mul hsqrt).add (contDiffAt_const.mul harcsin)).add
      contDiffAt_const).div_const (3 * Real.pi))

private lemma Hfun_strictMonoOn (m : ℕ) : StrictMonoOn (Hfun m) (Set.Icc (-1 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (-1) 1)
  · exact (Hfun_continuous m).continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    rw [(Hfun_hasDerivAt m ht).deriv]
    exact div_pos (psiVal_pos m ht) (cVal_pos m)

private lemma Hfun_exists_Ioo (m : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ t ∈ Set.Ioo (-1 : ℝ) 1, Hfun m t = u := by
  have hmem : u ∈ Set.Icc (Hfun m (-1)) (Hfun m 1) := by
    rw [Hfun_neg_one, Hfun_one]
    exact ⟨hu.1.le, hu.2.le⟩
  obtain ⟨t, htIcc, htu⟩ :=
    intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) (Hfun_continuous m).continuousOn hmem
  refine ⟨t, ⟨?_, ?_⟩, htu⟩
  · refine lt_of_le_of_ne htIcc.1 ?_
    rintro rfl
    rw [Hfun_neg_one] at htu
    linarith [hu.1]
  · refine lt_of_le_of_ne htIcc.2 ?_
    rintro rfl
    rw [Hfun_one] at htu
    linarith [hu.2]

private noncomputable def invH (m : ℕ) (u : ℝ) : ℝ :=
  if h : u ∈ Set.Ioo (0 : ℝ) 1 then Classical.choose (Hfun_exists_Ioo m h) else 0

private lemma invH_mem (m : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    invH m u ∈ Set.Ioo (-1 : ℝ) 1 := by
  simp only [invH, dif_pos hu]
  exact (Classical.choose_spec (Hfun_exists_Ioo m hu)).1

private lemma Hfun_invH (m : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Hfun m (invH m u) = u := by
  simp only [invH, dif_pos hu]
  exact (Classical.choose_spec (Hfun_exists_Ioo m hu)).2

private lemma invH_Hfun (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    invH m (Hfun m t) = t := by
  have hmono := Hfun_strictMonoOn m
  have hu : Hfun m t ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · rw [← Hfun_neg_one m]
      exact hmono ⟨le_rfl, by norm_num⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
    · rw [← Hfun_one m]
      exact hmono ⟨ht.1.le, ht.2.le⟩ ⟨by norm_num, le_rfl⟩ ht.2
  have h1 : invH m (Hfun m t) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(invH_mem m hu).1.le, (invH_mem m hu).2.le⟩
  exact hmono.injOn h1 ⟨ht.1.le, ht.2.le⟩ (Hfun_invH m hu)

private lemma invH_contDiffAt_and_hasDerivAt (m : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (invH m) u ∧
    HasDerivAt (invH m) (cVal m / psiVal m (invH m u)) u := by
  let t := invH m u
  have ht : t ∈ Set.Ioo (-1 : ℝ) 1 := invH_mem m hu
  have htu : Hfun m t = u := Hfun_invH m hu
  have hderiv : HasDerivAt (Hfun m) (psiVal m t / cVal m) t := Hfun_hasDerivAt m ht
  have hd_pos : 0 < psiVal m t / cVal m := div_pos (psiVal_pos m ht) (cVal_pos m)
  let a : ℝ := psiVal m t / cVal m
  let f' : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x => a * x
      map_add' := fun x y => mul_add a x y
      map_smul' := fun c x => by simp only [RingHom.id_apply, smul_eq_mul]; ring
      invFun := fun x => a⁻¹ * x
      left_inv := fun x => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
      right_inv := fun x => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hfderiv : HasFDerivAt (Hfun m) (f' : ℝ →L[ℝ] ℝ) t := by
    have hf'eq : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (psiVal m t / cVal m) = (f' : ℝ →L[ℝ] ℝ) := by
      apply ContinuousLinearMap.ext
      intro x
      change x * a = a * x
      ring
    exact hf'eq ▸ hderiv.hasFDerivAt
  have hcd : ContDiffAt ℝ ∞ (Hfun m) t := Hfun_contDiffAt m ht
  have hstrict : HasStrictFDerivAt (Hfun m) (f' : ℝ →L[ℝ] ℝ) t :=
    hcd.hasStrictFDerivAt' hfderiv (by simp)
  let g := hcd.localInverse hfderiv (by simp)
  have hg_cd : ContDiffAt ℝ ∞ g u := by
    rw [← htu]
    exact hcd.to_localInverse hfderiv (by simp)
  have hg_fderiv : HasStrictFDerivAt g (f'.symm : ℝ →L[ℝ] ℝ) u := by
    rw [← htu]
    exact hstrict.to_localInverse
  have hright_inv : ∀ᶠ y in nhds u, Hfun m (g y) = y := by
    rw [← htu]
    exact hstrict.eventually_right_inverse
  have hg_mem : ∀ᶠ y in nhds u, g y ∈ Set.Ioo (-1 : ℝ) 1 := by
    have hg_cont : ContinuousAt g u := hg_cd.continuousAt
    have hgu : g u = t := by
      rw [← htu]
      exact hcd.localInverse_apply_image hfderiv (by simp)
    exact hg_cont.eventually (isOpen_Ioo.mem_nhds (hgu.symm ▸ ht))
  have heq : invH m =ᶠ[nhds u] g := by
    filter_upwards [hright_inv, hg_mem, isOpen_Ioo.mem_nhds hu] with y hy1 hy2 _
    have := invH_Hfun m hy2
    rwa [hy1] at this
  constructor
  · exact hg_cd.congr_of_eventuallyEq heq
  · have hg_deriv : HasDerivAt g (cVal m / psiVal m t) u :=
      (hg_fderiv.hasFDerivAt.hasDerivAt).congr_deriv (by
        change a⁻¹ * 1 = cVal m / psiVal m t
        dsimp only [a]
        rw [inv_div, mul_one])
    exact hg_deriv.congr_of_eventuallyEq heq

private lemma prod_cVal_eq_volume_ball {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    ∏ k : Fin n, cVal (n - 1 - k.val) =
      (volume (Metric.ball (0 : Vector n) 1)).toReal := by
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  interval_cases n
  · rw [EuclideanSpace.volume_ball_fin_two]
    simp [Fin.prod_univ_two, cVal, ENNReal.toReal_ofReal hpi]
  · rw [EuclideanSpace.volume_ball_fin_three]
    simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, cVal,
      ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    ring
  · have h4 : volume (Metric.ball (0 : Vector 4) 1) =
        ENNReal.ofReal 1 ^ Module.finrank ℝ (Vector 4) *
          ENNReal.ofReal (Real.pi ^ 2 / (Nat.factorial 2 : ℝ)) :=
      InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp) 0 1
    rw [h4]
    have h3v : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Fin.prod_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, h3v, cVal,
      ENNReal.ofReal_one, one_pow, one_mul, Nat.factorial_two, Nat.cast_ofNat,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi ^ 2 / 2)]
    norm_num
    ring

-- == Section 3: Polynomial Knothe-Ball transport map on `(-M, M)^n`

private noncomputable def Ipow (m : ℕ) (M : ℝ) : ℝ :=
  (M ^ (m + 1) - (-M) ^ (m + 1)) / ((m : ℝ) + 1)

private noncomputable def Jpow (m : ℕ) (M u : ℝ) : ℝ :=
  (u ^ (m + 1) - (-M) ^ (m + 1)) / ((m : ℝ) + 1)

private lemma integral_pow_Ipow (m : ℕ) (M : ℝ) :
    ∫ t in (-M)..M, t ^ m = Ipow m M := by
  rw [integral_pow]; rfl

private lemma integral_pow_Jpow (m : ℕ) (M u : ℝ) :
    ∫ t in (-M)..u, t ^ m = Jpow m M u := by
  rw [integral_pow]; rfl

private lemma hasDerivAt_Jpow (m : ℕ) (M u : ℝ) :
    HasDerivAt (fun t : ℝ => Jpow m M t) (u ^ m) u := by
  unfold Jpow
  have h1 : HasDerivAt (fun t : ℝ => t ^ (m + 1) - (-M) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * u ^ m) u := by
    have := ((hasDerivAt_id u).pow (m + 1)).sub_const ((-M) ^ (m + 1))
    simpa [Nat.add_sub_cancel] using this
  have h2 := h1.div_const ((m : ℝ) + 1)
  have hne : (m : ℝ) + 1 ≠ 0 := by positivity
  refine h2.congr_deriv ?_
  push_cast
  rw [mul_div_right_comm, div_self hne, one_mul]

private noncomputable def evalVec {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (x : Vector n) : ℝ :=
  MvPolynomial.eval (fun i : Fin n => x i) q

private noncomputable def rho {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ)
    (k : ℕ) (x : Vector n) : ℝ :=
  ∑ α ∈ q.support, q.coeff α *
    ∏ i : Fin n, if i.val < k then (x i) ^ (α i) else Ipow (α i) M

private noncomputable def Fcum {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ)
    (k : Fin n) (x : Vector n) : ℝ :=
  ∑ α ∈ q.support, q.coeff α *
    ∏ i : Fin n,
      if i.val < k.val then (x i) ^ (α i)
      else if i = k then Jpow (α i) M (x k)
      else Ipow (α i) M

private noncomputable def updVec {n : ℕ} (x : Vector n) (k : Fin n) (t : ℝ) : Vector n :=
  WithLp.toLp 2 (Function.update x.ofLp k t)

private lemma updVec_apply {n : ℕ} (x : Vector n) (k : Fin n) (t : ℝ) (i : Fin n) :
    updVec x k t i = if i = k then t else x i := by
  change Function.update x.ofLp k t i = if i = k then t else x i
  by_cases hi : i = k
  · subst hi; simp
  · simp [hi]

private lemma updVec_continuous {n : ℕ} (x : Vector n) (k : Fin n) :
    Continuous (fun t : ℝ => updVec x k t) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  by_cases hi : i = k
  · subst hi; simp [Function.update_self]; exact continuous_id
  · simp [Function.update_of_ne hi]; exact continuous_const

private lemma contDiff_finset_prod' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a s ha ih =>
    have h1 : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_finset_prod' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | @insert a s ha ih =>
    have h1 : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      ext y; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_finset_sum' {ι : Type*} {t₀ : ℝ}
    (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t₀ (0 : ℝ)
  | @insert a s ha ih =>
    have h1 : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma rho_n {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ) (x : Vector n) :
    rho q M n x = evalVec q x := by
  unfold rho evalVec
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [i.isLt]

private lemma rho_contDiff {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ) (k : ℕ) :
    ContDiff ℝ ∞ (rho q M k) := by
  unfold rho
  refine ContDiff.sum fun α _ => ContDiff.mul contDiff_const ?_
  refine contDiff_finset_prod' Finset.univ _ fun i _ => ?_
  split_ifs
  · exact ((EuclideanSpace.proj i : Vector n →L[ℝ] ℝ).contDiff).pow (α i)
  · exact contDiff_const

private lemma Fcum_contDiff {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ) (k : Fin n) :
    ContDiff ℝ ∞ (Fcum q M k) := by
  unfold Fcum
  refine ContDiff.sum fun α _ => ContDiff.mul contDiff_const ?_
  refine contDiff_finset_prod' Finset.univ _ fun i _ => ?_
  split_ifs
  · exact ((EuclideanSpace.proj i : Vector n →L[ℝ] ℝ).contDiff).pow (α i)
  · unfold Jpow
    exact ((((EuclideanSpace.proj k : Vector n →L[ℝ] ℝ).contDiff).pow (α i + 1)).sub contDiff_const).div_const _
  · exact contDiff_const

private lemma rho_eq_integral_succ {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ)
    (k : Fin n) (x : Vector n) :
    rho q M k.val x = ∫ t in (-M)..M, rho q M (k.val + 1) (updVec x k t) := by
  unfold rho
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hsplit : ∀ t : ℝ,
        (∏ i : Fin n, if i.val < k.val + 1 then (updVec x k t i) ^ (α i) else Ipow (α i) M) =
          (∏ i ∈ Finset.univ.erase k,
            if i.val < k.val then (x i) ^ (α i) else Ipow (α i) M) * t ^ (α k) := by
      intro t
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ k := Finset.ne_of_mem_erase hi
        have hlt : i.val < k.val + 1 ↔ i.val < k.val := by
          have : i.val ≠ k.val := fun h => hne (Fin.ext h)
          omega
        simp [hlt, updVec_apply, hne]
      · simp [updVec_apply]
    simp_rw [hsplit]
    rw [intervalIntegral.integral_const_mul, integral_pow_Ipow]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin n => if i.val < k.val then (x i) ^ (α i) else Ipow (α i) M)
      (Finset.mem_univ k), mul_comm]
    simp
  · intro α _
    apply Continuous.intervalIntegrable
    refine continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
    split_ifs
    · have hcont : Continuous (fun t : ℝ => updVec x k t i) := by
        simp_rw [updVec_apply]; split_ifs <;> fun_prop
      exact hcont.pow (α i)
    · exact continuous_const

private lemma Fcum_eq_integral_succ {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ)
    (k : Fin n) (x : Vector n) :
    Fcum q M k x = ∫ t in (-M)..(x k), rho q M (k.val + 1) (updVec x k t) := by
  unfold Fcum rho
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hsplit : ∀ t : ℝ,
        (∏ i : Fin n, if i.val < k.val + 1 then (updVec x k t i) ^ (α i) else Ipow (α i) M) =
          (∏ i ∈ Finset.univ.erase k,
            if i.val < k.val then (x i) ^ (α i) else Ipow (α i) M) * t ^ (α k) := by
      intro t
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ k := Finset.ne_of_mem_erase hi
        have hlt : i.val < k.val + 1 ↔ i.val < k.val := by
          have : i.val ≠ k.val := fun h => hne (Fin.ext h)
          omega
        simp [hlt, updVec_apply, hne]
      · simp [updVec_apply]
    simp_rw [hsplit]
    rw [intervalIntegral.integral_const_mul, integral_pow_Jpow]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin n =>
        if i.val < k.val then (x i) ^ (α i)
        else if i = k then Jpow (α i) M (x k)
        else Ipow (α i) M)
      (Finset.mem_univ k), mul_comm]
    simp only [lt_self_iff_false, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ k := Finset.ne_of_mem_erase hi
    simp [hne]
  · intro α _
    apply Continuous.intervalIntegrable
    refine continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
    split_ifs
    · have hcont : Continuous (fun t : ℝ => updVec x k t i) := by
        simp_rw [updVec_apply]; split_ifs <;> fun_prop
      exact hcont.pow (α i)
    · exact continuous_const

private lemma rho_pos_on_cube {n : ℕ} (q : MvPolynomial (Fin n) ℝ) {M : ℝ} (hM : 0 < M)
    (hq : ∀ x : Vector n, (∀ i : Fin n, x i ∈ Set.Icc (-M) M) → 0 < evalVec q x) :
    ∀ k : ℕ, k ≤ n → ∀ x : Vector n, (∀ i : Fin n, x i ∈ Set.Icc (-M) M) →
      0 < rho q M k x := by
  have haux : ∀ d : ℕ, d ≤ n → ∀ x : Vector n, (∀ i : Fin n, x i ∈ Set.Icc (-M) M) →
      0 < rho q M (n - d) x := by
    intro d
    induction d with
    | zero =>
      intro _ x hx
      rw [Nat.sub_zero, rho_n]
      exact hq x hx
    | succ d ih =>
      intro hd x hx
      let k : Fin n := ⟨n - (d + 1), by omega⟩
      have hk1 : k.val + 1 = n - d := by dsimp [k]; omega
      change 0 < rho q M k.val x
      rw [rho_eq_integral_succ q M k x, hk1]
      apply intervalIntegral.integral_pos (by linarith : -M < M)
      · exact ((rho_contDiff q M (n - d)).continuous.comp (updVec_continuous x k)).continuousOn
      · intro t ht
        apply (ih (by omega) (updVec x k t) _).le
        intro i
        rw [updVec_apply]
        split_ifs
        · exact ⟨ht.1.le, ht.2⟩
        · exact hx i
      · refine ⟨0, ⟨by linarith, by linarith⟩, ih (by omega) (updVec x k 0) ?_⟩
        intro i
        rw [updVec_apply]
        split_ifs
        · exact ⟨by linarith, by linarith⟩
        · exact hx i
  intro k hk x hx
  have := haux (n - k) (by omega) x hx
  rwa [Nat.sub_sub_self hk] at this

private noncomputable def Ufun {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ)
    (k : Fin n) (x : Vector n) : ℝ :=
  Fcum q M k x / rho q M k.val x

private lemma Ufun_mem_Ioo {n : ℕ} (q : MvPolynomial (Fin n) ℝ) {M : ℝ} (hM : 0 < M)
    (hq : ∀ x : Vector n, (∀ i : Fin n, x i ∈ Set.Icc (-M) M) → 0 < evalVec q x)
    (k : Fin n) {x : Vector n} (hx : ∀ i : Fin n, x i ∈ Set.Ioo (-M) M) :
    Ufun q M k x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hxIcc : ∀ i : Fin n, x i ∈ Set.Icc (-M) M := fun i => ⟨(hx i).1.le, (hx i).2.le⟩
  have hrho_pos : 0 < rho q M k.val x := rho_pos_on_cube q hM hq k.val k.isLt.le x hxIcc
  have hcont : Continuous (fun t : ℝ => rho q M (k.val + 1) (updVec x k t)) :=
    (rho_contDiff q M (k.val + 1)).continuous.comp (updVec_continuous x k)
  have hpos_t : ∀ t ∈ Set.Icc (-M) M, 0 < rho q M (k.val + 1) (updVec x k t) := by
    intro t ht
    apply rho_pos_on_cube q hM hq (k.val + 1) k.isLt
    intro i; rw [updVec_apply]; split_ifs
    · exact ht
    · exact hxIcc i
  have hF_pos : 0 < Fcum q M k x := by
    rw [Fcum_eq_integral_succ]
    apply intervalIntegral.integral_pos (hx k).1 hcont.continuousOn
    · intro t ht; exact (hpos_t t ⟨ht.1.le, le_trans ht.2 (hx k).2.le⟩).le
    · exact ⟨((-M) + x k) / 2, ⟨by linarith [(hx k).1], by linarith [(hx k).1]⟩,
        hpos_t _ ⟨by linarith [(hx k).1], by linarith [(hx k).2]⟩⟩
  have hrem_pos : 0 < ∫ t in (x k)..M, rho q M (k.val + 1) (updVec x k t) := by
    apply intervalIntegral.integral_pos (hx k).2 hcont.continuousOn
    · intro t ht; exact (hpos_t t ⟨le_trans (hx k).1.le ht.1.le, ht.2⟩).le
    · exact ⟨(x k + M) / 2, ⟨by linarith [(hx k).2], by linarith [(hx k).2]⟩,
        hpos_t _ ⟨by linarith [(hx k).1], by linarith [(hx k).2]⟩⟩
  have hadd : Fcum q M k x + ∫ t in (x k)..M, rho q M (k.val + 1) (updVec x k t) =
      rho q M k.val x := by
    rw [Fcum_eq_integral_succ, rho_eq_integral_succ]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  unfold Ufun
  exact ⟨div_pos hF_pos hrho_pos, (div_lt_one hrho_pos).mpr (by linarith)⟩

private lemma coordinateDerivative_eq_deriv_line {n : ℕ} (f : Vector n → ℝ)
    (k : Fin n) (x : Vector n) (d : ℝ) (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single k (1 : ℝ))) d 0) :
    coordinateDerivative k f x = d := by
  unfold coordinateDerivative
  have hline : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k (1 : ℝ)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add x
    simpa using this
  have hcomp : HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single k (1 : ℝ)))
      (fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))) 0 := by
    have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
      simpa using hf.hasFDerivAt
    exact hf'.comp_hasDerivAt 0 hline
  exact hcomp.unique hd

private lemma add_smul_single_apply {n : ℕ} (x : Vector n) (k : Fin n) (t : ℝ) (i : Fin n) :
    (x + t • EuclideanSpace.single k (1 : ℝ)) i = if i = k then x k + t else x i := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  split_ifs with h
  · subst h; ring
  · ring

private lemma rho_line_const {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ)
    {j : ℕ} {k : Fin n} (hjk : j ≤ k.val) (x : Vector n) (t : ℝ) :
    rho q M j (x + t • EuclideanSpace.single k (1 : ℝ)) = rho q M j x := by
  unfold rho
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with hi
  · have hne : i ≠ k := fun h => by subst h; omega
    rw [add_smul_single_apply, if_neg hne]
  · rfl

private lemma Ufun_line_const {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ)
    {j k : Fin n} (hjk : j.val < k.val) (x : Vector n) (t : ℝ) :
    Ufun q M j (x + t • EuclideanSpace.single k (1 : ℝ)) = Ufun q M j x := by
  unfold Ufun
  rw [rho_line_const q M (by omega : j.val ≤ k.val)]
  congr 1
  unfold Fcum
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h1 h2
  · have hne : i ≠ k := fun h => by subst h; omega
    rw [add_smul_single_apply, if_neg hne]
  · have hne : j ≠ k := fun h => by subst h; omega
    rw [add_smul_single_apply, if_neg hne]
  · rfl

private lemma hasDerivAt_Fcum_line {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ)
    (k : Fin n) (x : Vector n) :
    HasDerivAt (fun t : ℝ => Fcum q M k (x + t • EuclideanSpace.single k (1 : ℝ)))
      (rho q M (k.val + 1) x) 0 := by
  unfold Fcum rho
  have hterm : ∀ α ∈ q.support,
      HasDerivAt
        (fun t : ℝ => q.coeff α * ∏ i : Fin n,
          if i.val < k.val then ((x + t • EuclideanSpace.single k (1 : ℝ)) i) ^ (α i)
          else if i = k then Jpow (α i) M ((x + t • EuclideanSpace.single k (1 : ℝ)) k)
          else Ipow (α i) M)
        (q.coeff α * ∏ i : Fin n, if i.val < k.val + 1 then (x i) ^ (α i) else Ipow (α i) M) 0 := by
    intro α _
    have hrewrite : ∀ t : ℝ, (∏ i : Fin n,
          if i.val < k.val then ((x + t • EuclideanSpace.single k (1 : ℝ)) i) ^ (α i)
          else if i = k then Jpow (α i) M ((x + t • EuclideanSpace.single k (1 : ℝ)) k)
          else Ipow (α i) M) =
        (∏ i ∈ Finset.univ.erase k,
            if i.val < k.val then (x i) ^ (α i) else Ipow (α i) M) *
          Jpow (α k) M (x k + t) := by
      intro t
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
      simp only [lt_self_iff_false, ↓reduceIte, add_smul_single_apply]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ k := Finset.ne_of_mem_erase hi
      simp [hne]
    simp_rw [hrewrite]
    have hJ : HasDerivAt (fun t : ℝ => Jpow (α k) M (x k + t)) ((x k) ^ (α k)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => x k + t) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (x k)
      have hJ' : HasDerivAt (fun t : ℝ => Jpow (α k) M t) ((x k) ^ (α k)) (x k + (0 : ℝ)) := by
        simpa using hasDerivAt_Jpow (α k) M (x k)
      exact (hJ'.comp (0 : ℝ) hlin).congr_deriv (by ring)
    have hmul := (hJ.const_mul (∏ i ∈ Finset.univ.erase k,
        if i.val < k.val then (x i) ^ (α i) else Ipow (α i) M)).const_mul (q.coeff α)
    refine hmul.congr_deriv ?_
    congr 1
    symm
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin n => if i.val < k.val + 1 then (x i) ^ (α i) else Ipow (α i) M)
      (Finset.mem_univ k), mul_comm]
    simp only [Nat.lt_succ_self, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ k := Finset.ne_of_mem_erase hi
    have hlt : i.val < k.val + 1 ↔ i.val < k.val := by
      have : i.val ≠ k.val := fun h => hne (Fin.ext h)
      omega
    simp [hlt]
  exact hasDerivAt_finset_sum' q.support _ _ hterm

private noncomputable def zfun {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ)
    (k : Fin n) (x : Vector n) : ℝ :=
  invH (n - 1 - k.val) (Ufun q M k x)

private noncomputable def knotheMap {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ)
    (x : Vector n) : Vector n :=
  WithLp.toLp 2 (fun k : Fin n =>
    (∏ j : Fin n, if j.val < k.val then Real.sqrt (1 - (zfun q M j x) ^ 2) else 1) *
      zfun q M k x)

private lemma sum_knotheMap_sq_lt_one {n : ℕ} (q : MvPolynomial (Fin n) ℝ) {M : ℝ} (hM : 0 < M)
    (hq : ∀ x : Vector n, (∀ i : Fin n, x i ∈ Set.Icc (-M) M) → 0 < evalVec q x)
    {x : Vector n} (hx : ∀ i : Fin n, x i ∈ Set.Ioo (-M) M) :
    ∑ k : Fin n, (knotheMap q M x k) ^ 2 < 1 := by
  have hz_mem : ∀ j : Fin n, zfun q M j x ∈ Set.Ioo (-1 : ℝ) 1 := fun j =>
    invH_mem (n - 1 - j.val) (Ufun_mem_Ioo q hM hq j hx)
  have h1z : ∀ j : Fin n, 0 < 1 - (zfun q M j x) ^ 2 := fun j => by
    nlinarith [(hz_mem j).1, (hz_mem j).2]
  have hsq_term : ∀ k : Fin n, (knotheMap q M x k) ^ 2 =
      (∏ j : Fin n, if j.val < k.val then (1 - (zfun q M j x) ^ 2) else 1) *
        (zfun q M k x) ^ 2 := by
    intro k
    change ((∏ j : Fin n, if j.val < k.val then Real.sqrt (1 - (zfun q M j x) ^ 2) else 1) *
      zfun q M k x) ^ 2 = _
    rw [mul_pow, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · exact Real.sq_sqrt (h1z j).le
    · norm_num
  have hind : ∀ m : ℕ, m ≤ n →
      (∑ k : Fin n, if k.val < m then (knotheMap q M x k) ^ 2 else 0) =
        1 - ∏ j : Fin n, if j.val < m then (1 - (zfun q M j x) ^ 2) else 1 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      let km : Fin n := ⟨m, hm⟩
      have hsum_split : (∑ k : Fin n, if k.val < m + 1 then (knotheMap q M x k) ^ 2 else 0) =
          (∑ k : Fin n, if k.val < m then (knotheMap q M x k) ^ 2 else 0) +
            (knotheMap q M x km) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ km),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ km)]
        simp only [km, Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, zero_add]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : k.val ≠ m := fun h => Finset.ne_of_mem_erase hk (Fin.ext h)
        have hlt : k.val < m + 1 ↔ k.val < m := by omega
        simp [hlt]
      have hprod_split : (∏ j : Fin n, if j.val < m + 1 then (1 - (zfun q M j x) ^ 2) else 1) =
          (∏ j : Fin n, if j.val < m then (1 - (zfun q M j x) ^ 2) else 1) *
            (1 - (zfun q M km x) ^ 2) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ km),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ km)]
        simp only [km, Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, one_mul, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j.val ≠ m := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
        have hlt : j.val < m + 1 ↔ j.val < m := by omega
        simp [hlt]
      rw [hsum_split, ih (by omega), hsq_term km, hprod_split]
      ring
  have hfull := hind n le_rfl
  simp only [Fin.isLt, ↓reduceIte] at hfull
  rw [hfull]
  have hprod_pos : 0 < ∏ j : Fin n, (1 - (zfun q M j x) ^ 2) :=
    Finset.prod_pos fun j _ => h1z j
  linarith

private lemma knotheMap_contDiffAt {n : ℕ} (q : MvPolynomial (Fin n) ℝ) {M : ℝ} (hM : 0 < M)
    (hq : ∀ x : Vector n, (∀ i : Fin n, x i ∈ Set.Icc (-M) M) → 0 < evalVec q x)
    {x : Vector n} (hx : ∀ i : Fin n, x i ∈ Set.Ioo (-M) M) :
    ContDiffAt ℝ ∞ (knotheMap q M) x := by
  have hxIcc : ∀ i : Fin n, x i ∈ Set.Icc (-M) M := fun i => ⟨(hx i).1.le, (hx i).2.le⟩
  have hz_cd : ∀ j : Fin n, ContDiffAt ℝ ∞ (zfun q M j) x := by
    intro j
    have hrho_ne : rho q M j.val x ≠ 0 :=
      (rho_pos_on_cube q hM hq j.val j.isLt.le x hxIcc).ne'
    have hU_cd : ContDiffAt ℝ ∞ (Ufun q M j) x :=
      ((Fcum_contDiff q M j).contDiffAt).div ((rho_contDiff q M j.val).contDiffAt) hrho_ne
    have hinv := (invH_contDiffAt_and_hasDerivAt (n - 1 - j.val) (Ufun_mem_Ioo q hM hq j hx)).1
    exact hinv.comp x hU_cd
  have hcoord : ∀ k : Fin n, ContDiffAt ℝ ∞ (fun y : Vector n => knotheMap q M y k) x := by
    intro k
    refine ContDiffAt.mul ?_ (hz_cd k)
    refine contDiffAt_finset_prod' Finset.univ _ fun j _ => ?_
    split_ifs
    · have hz_mem : zfun q M j x ∈ Set.Ioo (-1 : ℝ) 1 :=
        invH_mem (n - 1 - j.val) (Ufun_mem_Ioo q hM hq j hx)
      have h1ne : 1 - (zfun q M j x) ^ 2 ≠ 0 := (by nlinarith [hz_mem.1, hz_mem.2] : 0 < 1 - (zfun q M j x) ^ 2).ne'
      exact ContDiffAt.sqrt (contDiffAt_const.sub ((hz_cd j).pow 2)) h1ne
    · exact contDiffAt_const
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contDiffAt.comp x
    (contDiffAt_pi.mpr hcoord)

private lemma prod_psi_cancel {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) (z : Fin n → ℝ)
    (hz : ∀ j : Fin n, z j ∈ Set.Ioo (-1 : ℝ) 1) :
    ∏ k : Fin n,
      ((∏ j : Fin n, if j.val < k.val then Real.sqrt (1 - (z j) ^ 2) else 1) /
        psiVal (n - 1 - k.val) (z k)) = 1 := by
  have h1 : ∀ j : Fin n, 0 < 1 - (z j) ^ 2 := fun j => by nlinarith [(hz j).1, (hz j).2]
  have hsq : ∀ j : Fin n, Real.sqrt (1 - (z j) ^ 2) ≠ 0 := fun j => (Real.sqrt_pos.mpr (h1 j)).ne'
  interval_cases n
  · simp [Fin.prod_univ_two, Fin.isValue, psiVal]
    exact hsq 0
  · simp [Fin.prod_univ_three, Fin.isValue, psiVal]
    have h0 := hsq 0; have h1' := hsq 1
    have hm0 := Real.sq_sqrt (h1 0).le
    generalize Real.sqrt (1 - z 0 ^ 2) = a at h0 hm0 ⊢
    generalize Real.sqrt (1 - z 1 ^ 2) = b at h1' ⊢
    rw [← hm0]
    field_simp
  · simp [Fin.prod_univ_four, Fin.isValue, psiVal]
    have h0 := hsq 0; have h1' := hsq 1; have h2' := hsq 2
    have hm0 := Real.sq_sqrt (h1 0).le; have hm1 := Real.sq_sqrt (h1 1).le
    generalize Real.sqrt (1 - z 0 ^ 2) = a at h0 hm0 ⊢
    generalize Real.sqrt (1 - z 1 ^ 2) = b at h1' hm1 ⊢
    generalize Real.sqrt (1 - z 2 ^ 2) = c at h2' ⊢
    rw [← hm0, ← hm1]
    field_simp

private lemma knotheMap_div_ge {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4)
    (q : MvPolynomial (Fin n) ℝ) {M : ℝ} (hM : 0 < M)
    (hq : ∀ x : Vector n, (∀ i : Fin n, x i ∈ Set.Icc (-M) M) → 0 < evalVec q x)
    {x : Vector n} (hx : ∀ i : Fin n, x i ∈ Set.Ioo (-M) M) :
    (n : ℝ) * ((volume (Metric.ball (0 : Vector n) 1)).toReal *
      evalVec q x / rho q M 0 x) ^ (1 / (n : ℝ)) ≤
      ∑ k : Fin n, coordinateDerivative k (fun y => knotheMap q M y k) x := by
  have hxIcc : ∀ i : Fin n, x i ∈ Set.Icc (-M) M := fun i => ⟨(hx i).1.le, (hx i).2.le⟩
  have hTdiff : DifferentiableAt ℝ (knotheMap q M) x :=
    (knotheMap_contDiffAt q hM hq hx).differentiableAt (by simp)
  let d : Fin n → ℝ := fun k =>
    (∏ j : Fin n, if j.val < k.val then Real.sqrt (1 - (zfun q M j x) ^ 2) else 1) *
      (cVal (n - 1 - k.val) / psiVal (n - 1 - k.val) (zfun q M k x)) *
      (rho q M (k.val + 1) x / rho q M k.val x)
  have hd_eq : ∀ k : Fin n, coordinateDerivative k (fun y => knotheMap q M y k) x = d k := by
    intro k
    have hdiff_k : DifferentiableAt ℝ (fun y => knotheMap q M y k) x :=
      ((EuclideanSpace.proj k : Vector n →L[ℝ] ℝ).differentiableAt).comp x hTdiff
    apply coordinateDerivative_eq_deriv_line _ k x (d k) hdiff_k
    have hline_eq : (fun t : ℝ => knotheMap q M (x + t • EuclideanSpace.single k (1 : ℝ)) k) =
        fun t : ℝ =>
          (∏ j : Fin n, if j.val < k.val then Real.sqrt (1 - (zfun q M j x) ^ 2) else 1) *
            invH (n - 1 - k.val) (Ufun q M k (x + t • EuclideanSpace.single k (1 : ℝ))) := by
      ext t
      change (∏ j : Fin n, if j.val < k.val then
          Real.sqrt (1 - (zfun q M j (x + t • EuclideanSpace.single k (1 : ℝ))) ^ 2) else 1) *
          zfun q M k (x + t • EuclideanSpace.single k (1 : ℝ)) = _
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs with hjk
      · unfold zfun
        rw [Ufun_line_const q M hjk x t]
      · rfl
    rw [hline_eq]
    have hU_deriv : HasDerivAt (fun t : ℝ => Ufun q M k (x + t • EuclideanSpace.single k (1 : ℝ)))
        (rho q M (k.val + 1) x / rho q M k.val x) 0 := by
      have hU_eq : (fun t : ℝ => Ufun q M k (x + t • EuclideanSpace.single k (1 : ℝ))) =
          fun t : ℝ => Fcum q M k (x + t • EuclideanSpace.single k (1 : ℝ)) / rho q M k.val x := by
        ext t
        unfold Ufun
        rw [rho_line_const q M le_rfl x t]
      rw [hU_eq]
      exact (hasDerivAt_Fcum_line q M k x).div_const (rho q M k.val x)
    have hinv_deriv := (invH_contDiffAt_and_hasDerivAt (n - 1 - k.val)
      (Ufun_mem_Ioo q hM hq k hx)).2
    have hinv' : HasDerivAt (invH (n - 1 - k.val))
        (cVal (n - 1 - k.val) / psiVal (n - 1 - k.val) (invH (n - 1 - k.val) (Ufun q M k x)))
        (Ufun q M k (x + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ))) := by
      simpa using hinv_deriv
    have hcomp := hinv'.comp (0 : ℝ) hU_deriv
    have hmul := hcomp.const_mul
      (∏ j : Fin n, if j.val < k.val then Real.sqrt (1 - (zfun q M j x) ^ 2) else 1)
    exact hmul.congr_deriv (by dsimp only [d, zfun]; ring)
  simp_rw [hd_eq]
  have hd_pos : ∀ k : Fin n, 0 < d k := by
    intro k
    have hz_mem : ∀ j : Fin n, zfun q M j x ∈ Set.Ioo (-1 : ℝ) 1 := fun j =>
      invH_mem (n - 1 - j.val) (Ufun_mem_Ioo q hM hq j hx)
    have h1 : 0 < ∏ j : Fin n, if j.val < k.val then Real.sqrt (1 - (zfun q M j x) ^ 2) else 1 :=
      Finset.prod_pos fun j _ => by
        split_ifs
        · exact Real.sqrt_pos.mpr (by nlinarith [(hz_mem j).1, (hz_mem j).2])
        · norm_num
    have h2 : 0 < cVal (n - 1 - k.val) / psiVal (n - 1 - k.val) (zfun q M k x) :=
      div_pos (cVal_pos _) (psiVal_pos _ (hz_mem k))
    have h3 : 0 < rho q M (k.val + 1) x / rho q M k.val x :=
      div_pos (rho_pos_on_cube q hM hq (k.val + 1) k.isLt x hxIcc)
        (rho_pos_on_cube q hM hq k.val k.isLt.le x hxIcc)
    exact mul_pos (mul_pos h1 h2) h3
  have hprod_d : ∏ k : Fin n, d k =
      (volume (Metric.ball (0 : Vector n) 1)).toReal * evalVec q x / rho q M 0 x := by
    have hsplit : ∏ k : Fin n, d k =
        (∏ k : Fin n, ((∏ j : Fin n, if j.val < k.val then Real.sqrt (1 - (zfun q M j x) ^ 2) else 1) /
          psiVal (n - 1 - k.val) (zfun q M k x))) *
        (∏ k : Fin n, cVal (n - 1 - k.val)) *
        (∏ k : Fin n, (rho q M (k.val + 1) x / rho q M k.val x)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      dsimp only [d]; ring
    have hpsi1 := prod_psi_cancel hn2 hn4 (fun j => zfun q M j x)
      (fun j => invH_mem (n - 1 - j.val) (Ufun_mem_Ioo q hM hq j hx))
    have hcball := prod_cVal_eq_volume_ball hn2 hn4
    have htele : ∏ k : Fin n, (rho q M (k.val + 1) x / rho q M k.val x) =
        evalVec q x / rho q M 0 x := by
      have hne : ∀ m ≤ n, rho q M m x ≠ 0 := fun m hm =>
        (rho_pos_on_cube q hM hq m hm x hxIcc).ne'
      rw [← rho_n q M x]
      interval_cases n
      · simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one]
        have h1 := hne 1 (by omega); have h0 := hne 0 (by omega)
        field_simp [h1, h0]
      · simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
        have h2 := hne 2 (by omega); have h1 := hne 1 (by omega); have h0 := hne 0 (by omega)
        field_simp [h2, h1, h0]
      · have h3v : ((3 : Fin 4) : ℕ) = 3 := rfl
        simp only [Fin.prod_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, h3v]
        have h3 := hne 3 (by omega); have h2 := hne 2 (by omega)
        have h1 := hne 1 (by omega); have h0 := hne 0 (by omega)
        field_simp [h3, h2, h1, h0]
    rw [hsplit, hpsi1, one_mul, hcball, htele, mul_div_assoc]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin n => (1 / (n : ℝ))) d
    (fun _ _ => by positivity)
    (by simp [hn_pos.ne'])
    (fun k _ => (hd_pos k).le)
  have hprod_rpow : (∏ k : Fin n, d k) ^ (1 / (n : ℝ)) = ∏ k : Fin n, d k ^ (1 / (n : ℝ)) :=
    (Real.finsetProd_rpow Finset.univ d (fun k _ => (hd_pos k).le) (1 / (n : ℝ))).symm
  rw [← hprod_d, hprod_rpow]
  have hsum_eq : ∑ k : Fin n, (1 / (n : ℝ)) * d k = (1 / (n : ℝ)) * ∑ k : Fin n, d k := by
    rw [← Finset.mul_sum]
  rw [hsum_eq] at hamgm
  have hmul := mul_le_mul_of_nonneg_left hamgm hn_pos.le
  have hsimp : (n : ℝ) * ((1 / (n : ℝ)) * ∑ k : Fin n, d k) = ∑ k : Fin n, d k := by
    field_simp [hn_pos.ne']
  linarith

-- == Section 4: Cube integral, Urysohn + Stone-Weierstrass approximation, cutoff, and main proof

private lemma rho_zero_eq_setIntegral {n : ℕ} (q : MvPolynomial (Fin n) ℝ) {M : ℝ} (hM : 0 < M) :
    rho q M 0 0 = ∫ x in {x : Vector n | ∀ i : Fin n, x i ∈ Set.Icc (-M) M}, evalVec q x := by
  let Qpi : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n => Set.Icc (-M) M
  let Q : Set (Vector n) := {x : Vector n | ∀ i : Fin n, x i ∈ Set.Icc (-M) M}
  have hQ_eq : Q = WithLp.toLp 2 '' Qpi := by
    ext x
    simp only [Q, Qpi, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const]
    constructor
    · intro hx; exact ⟨x.ofLp, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  have hvp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → Vector n) volume volume :=
    PiLp.volume_preserving_toLp (Fin n)
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin n → ℝ) → Vector n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.measurableEmbedding
  have hchange : ∫ x in Q, evalVec q x = ∫ y in Qpi, MvPolynomial.eval y q := by
    rw [hQ_eq, hvp.setIntegral_image_emb hemb]
    rfl
  rw [hchange]
  unfold rho
  simp only [Nat.not_lt_zero, ↓reduceIte]
  have hQpi_meas : MeasurableSet Qpi := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hQpi_comp : IsCompact Qpi := isCompact_univ_pi fun _ => isCompact_Icc
  have hterm_int : ∀ α ∈ q.support,
      IntegrableOn (fun y : Fin n → ℝ => q.coeff α * ∏ i : Fin n, y i ^ (α i)) Qpi volume := by
    intro α _
    have hcont : Continuous (fun y : Fin n → ℝ => q.coeff α * ∏ i : Fin n, y i ^ (α i)) :=
      continuous_const.mul (continuous_finsetProd _ fun i _ => (continuous_apply i).pow (α i))
    exact hcont.continuousOn.integrableOn_compact hQpi_comp
  have heval : (fun y : Fin n → ℝ => MvPolynomial.eval y q) =
      fun y : Fin n → ℝ => ∑ α ∈ q.support, q.coeff α * ∏ i : Fin n, y i ^ (α i) := by
    ext y; rw [MvPolynomial.eval_eq']
  rw [heval, integral_finsetSum _ hterm_int]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_const_mul]
  congr 1
  have hind : (fun y : Fin n → ℝ => Qpi.indicator (fun y => ∏ i : Fin n, y i ^ (α i)) y) =
      fun y : Fin n → ℝ => ∏ i : Fin n, (Set.Icc (-M) M).indicator (fun t : ℝ => t ^ (α i)) (y i) := by
    ext y
    by_cases hy : y ∈ Qpi
    · rw [Set.indicator_of_mem hy]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hy i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hy]
      simp only [Qpi, Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hy
      obtain ⟨i₀, hi₀⟩ := hy
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  rw [← integral_indicator hQpi_meas, hind,
    show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) from rfl,
    MeasureTheory.integral_fintype_prod_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -M ≤ M), integral_pow_Ipow]

private lemma exists_poly_approx {n : ℕ} {A : Set (Vector n)} (hmeas : MeasurableSet A)
    {M : ℝ} (hM : 0 < M) (hAsub : A ⊆ Metric.ball (0 : Vector n) (M / 2))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (q : MvPolynomial (Fin n) ℝ) (K : Set (Vector n)),
      K ⊆ A ∧ MeasurableSet K ∧
      (∀ x : Vector n, (∀ i : Fin n, x i ∈ Set.Icc (-M) M) → δ ≤ evalVec q x) ∧
      (∀ x ∈ K, 1 ≤ evalVec q x) ∧
      (volume.real A - ε / 2 ≤ volume.real K) ∧
      (∫ x in {x : Vector n | ∀ i : Fin n, x i ∈ Set.Icc (-M) M}, evalVec q x ≤
        (1 + 3 * δ) * (volume.real A + ε / 2) +
          3 * δ * volume.real {x : Vector n | ∀ i : Fin n, x i ∈ Set.Icc (-M) M}) := by
  let Q : Set (Vector n) := {x : Vector n | ∀ i : Fin n, x i ∈ Set.Icc (-M) M}
  have hQ_eq : Q = WithLp.toLp 2 '' Set.univ.pi (fun _ : Fin n => Set.Icc (-M) M) := by
    ext x
    simp only [Q, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun hx => ⟨x.ofLp, hx, rfl⟩, fun ⟨_, hy, h⟩ => h ▸ hy⟩
  have hQ_comp : IsCompact Q := by
    rw [hQ_eq]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
  have hQ_meas : MeasurableSet Q := hQ_comp.measurableSet
  have hball_sub_Q : Metric.ball (0 : Vector n) (M / 2) ⊆ Q := by
    intro x hx i
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hle : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    rw [abs_le] at hle
    exact ⟨by linarith, by linarith⟩
  have hA_fin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ball_lt_top.ne) (measure_mono hAsub)
  have hQ_fin : volume Q ≠ ⊤ := hQ_comp.measure_lt_top.ne
  have hε2_ne : ENNReal.ofReal (ε / 2) ≠ 0 := by simp [hε]
  obtain ⟨U₀, hAU₀, hU₀_open, hU₀_lt⟩ := A.exists_isOpen_lt_add hA_fin hε2_ne
  let U : Set (Vector n) := U₀ ∩ Metric.ball (0 : Vector n) (M / 2)
  have hAU : A ⊆ U := Set.subset_inter hAU₀ hAsub
  have hU_open : IsOpen U := hU₀_open.inter Metric.isOpen_ball
  have hU_sub_Q : U ⊆ Q := Set.inter_subset_right.trans hball_sub_Q
  have hU_le : volume U ≤ volume A + ENNReal.ofReal (ε / 2) :=
    (measure_mono Set.inter_subset_left).trans hU₀_lt.le
  obtain ⟨K, hKA, hK_comp, hK_closed, hK_lt⟩ :=
    hmeas.exists_isCompact_isClosed_lt_add hA_fin hε2_ne
  have hdisj : Disjoint K Uᶜ := Set.disjoint_compl_right_iff_subset.mpr (hKA.trans hAU)
  obtain ⟨h, hU0, hK1, h01⟩ := exists_continuous_zero_one_of_isClosed hU_open.isClosed_compl hK_closed hdisj.symm
  let coordHom : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(Vector n, ℝ) :=
    MvPolynomial.aeval (fun i : Fin n => (⟨fun x : Vector n => x i, (EuclideanSpace.proj i).continuous⟩ : C(Vector n, ℝ)))
  let polyAlg : Subalgebra ℝ C(Vector n, ℝ) := coordHom.range
  have hsep : polyAlg.SeparatesPoints := by
    intro x y hxy
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hno
      push Not at hno
      exact hxy (by ext i; exact hno i)
    obtain ⟨i, hi⟩ := hex
    refine ⟨⇑(coordHom (MvPolynomial.X i)), ⟨coordHom (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩, ?_⟩
    dsimp only [coordHom]
    rw [MvPolynomial.aeval_X]
    exact hi
  obtain ⟨g, hg, happrox⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hsep h hQ_comp hδ
  obtain ⟨q₀, hq₀⟩ := hg
  have hcoord_eval : ∀ (p : MvPolynomial (Fin n) ℝ) (x : Vector n),
      (coordHom p : Vector n → ℝ) x = evalVec p x := by
    intro p x
    induction p using MvPolynomial.induction_on with
    | C a => simp [coordHom, evalVec]
    | add p₁ p₂ ih₁ ih₂ => simp [coordHom, evalVec, ih₁, ih₂]
    | mul_X p₁ i ih =>
      rw [map_mul, ContinuousMap.mul_apply, ih]
      simp only [coordHom, evalVec, MvPolynomial.eval_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X]
      rfl
  have hg_eval : ∀ x : Vector n, (g : Vector n → ℝ) x = evalVec q₀ x := by
    intro x
    rw [← hq₀]
    exact hcoord_eval q₀ x
  let q : MvPolynomial (Fin n) ℝ := q₀ + MvPolynomial.C (2 * δ)
  have hq_eval : ∀ x, evalVec q x = evalVec q₀ x + 2 * δ := by
    intro x; simp [q, evalVec]
  have hq_lo : ∀ x ∈ Q, δ ≤ evalVec q x := by
    intro x hx
    have ha := happrox x hx
    rw [hg_eval, Real.norm_eq_abs, abs_lt] at ha
    have hh0 : 0 ≤ h x := (h01 x).1
    rw [hq_eval]; linarith
  have hq_K : ∀ x ∈ K, 1 ≤ evalVec q x := by
    intro x hx
    have hxQ : x ∈ Q := hU_sub_Q (hAU (hKA hx))
    have ha := happrox x hxQ
    have h1x : h x = 1 := hK1 hx
    rw [hg_eval, h1x, Real.norm_eq_abs, abs_lt] at ha
    rw [hq_eval]; linarith
  have hK_vol : volume.real A - ε / 2 ≤ volume.real K := by
    have hK_fin : volume K ≠ ⊤ := hK_comp.measure_lt_top.ne
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hK_fin, ENNReal.ofReal_ne_top⟩) hK_lt.le
    rw [ENNReal.toReal_add hK_fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)] at h1
    change volume.real A ≤ volume.real K + ε / 2 at h1
    linarith
  have hU_vol : volume.real U ≤ volume.real A + ε / 2 := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA_fin, ENNReal.ofReal_ne_top⟩) hU_le
    rw [ENNReal.toReal_add hA_fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)] at h1
    exact h1
  have hint_ub : ∫ x in Q, evalVec q x ≤
      (1 + 3 * δ) * (volume.real A + ε / 2) + 3 * δ * volume.real Q := by
    have hq_cont : Continuous (evalVec q) := by
      have : evalVec q = fun x => (coordHom q : Vector n → ℝ) x := by
        ext x; exact (hcoord_eval q x).symm
      rw [this]
      exact (coordHom q).continuous
    have hq_int : IntegrableOn (evalVec q) Q volume := hq_cont.continuousOn.integrableOn_compact hQ_comp
    have hpt : ∀ x ∈ Q, evalVec q x ≤
        U.indicator (fun _ => (1 + 3 * δ : ℝ)) x + (3 * δ : ℝ) := by
      intro x hx
      have ha := happrox x hx
      rw [hg_eval, Real.norm_eq_abs, abs_lt] at ha
      rw [hq_eval]
      by_cases hxU : x ∈ U
      · rw [Set.indicator_of_mem hxU]
        linarith [(h01 x).2]
      · rw [Set.indicator_of_notMem hxU]
        have hx0 : h x = 0 := hU0 hxU
        linarith
    have hU_int : IntegrableOn (U.indicator (fun _ => (1 + 3 * δ : ℝ))) Q volume :=
      (integrableOn_const (hs := hQ_fin)).indicator hU_open.measurableSet
    have hconst_int : IntegrableOn (fun _ : Vector n => (3 * δ : ℝ)) Q volume :=
      integrableOn_const (hs := hQ_fin)
    have hle := setIntegral_mono_on hq_int (hU_int.add hconst_int) hQ_meas hpt
    simp only [Pi.add_apply] at hle
    rw [integral_add hU_int hconst_int, setIntegral_indicator hU_open.measurableSet,
      Set.inter_eq_self_of_subset_right hU_sub_Q, setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul] at hle
    nlinarith
  exact ⟨q, K, hKA, hK_closed.measurableSet, hq_lo, hq_K, hK_vol, hint_ub⟩


-- == Section 5: Explicit C^1 radial cutoff and unbounded 3D isoperimetric inequality

private noncomputable def eta (t : ℝ) : ℝ :=
  1 - 3 * (max 0 (min 1 t)) ^ 2 + 2 * (max 0 (min 1 t)) ^ 3

private noncomputable def etaDeriv (t : ℝ) : ℝ :=
  6 * (max 0 (min 1 t)) ^ 2 - 6 * max 0 (min 1 t)

private lemma eta_eq_one_of_le_zero {t : ℝ} (ht : t ≤ 0) : eta t = 1 := by
  have hu : max (0 : ℝ) (min 1 t) = 0 := max_eq_left (le_trans (min_le_right 1 t) ht)
  simp [eta, hu]

private lemma eta_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : eta t = 0 := by
  have hu : max (0 : ℝ) (min 1 t) = 1 := by rw [min_eq_left ht]; norm_num
  simp [eta, hu]; ring

private lemma eta_eq_poly_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    eta t = 1 - 3 * t ^ 2 + 2 * t ^ 3 := by
  have hu : max (0 : ℝ) (min 1 t) = t := by rw [min_eq_right h1, max_eq_right h0]
  simp [eta, hu]

private lemma etaDeriv_eq_zero_of_le_zero {t : ℝ} (ht : t ≤ 0) : etaDeriv t = 0 := by
  have hu : max (0 : ℝ) (min 1 t) = 0 := max_eq_left (le_trans (min_le_right 1 t) ht)
  simp [etaDeriv, hu]

private lemma etaDeriv_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : etaDeriv t = 0 := by
  have hu : max (0 : ℝ) (min 1 t) = 1 := by rw [min_eq_left ht]; norm_num
  simp [etaDeriv, hu]

private lemma etaDeriv_eq_poly_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    etaDeriv t = -6 * t + 6 * t ^ 2 := by
  have hu : max (0 : ℝ) (min 1 t) = t := by rw [min_eq_right h1, max_eq_right h0]
  simp only [etaDeriv, hu]
  ring

private lemma eta_nonneg (t : ℝ) : 0 ≤ eta t := by
  dsimp only [eta]
  set u := max (0 : ℝ) (min 1 t)
  have h0 : 0 ≤ u := le_max_left 0 _
  have h1 : u ≤ 1 := max_le (by norm_num) (min_le_left 1 t)
  have hfac : 1 - 3 * u ^ 2 + 2 * u ^ 3 = (1 - u) ^ 2 * (1 + 2 * u) := by ring
  rw [hfac]
  nlinarith [sq_nonneg (1 - u)]

private lemma eta_le_one (t : ℝ) : eta t ≤ 1 := by
  dsimp only [eta]
  set u := max (0 : ℝ) (min 1 t)
  have h0 : 0 ≤ u := le_max_left 0 _
  have h1 : u ≤ 1 := max_le (by norm_num) (min_le_left 1 t)
  have hfac : 1 - (1 - 3 * u ^ 2 + 2 * u ^ 3) = u ^ 2 * (3 - 2 * u) := by ring
  nlinarith [sq_nonneg u]

private lemma abs_etaDeriv_le (t : ℝ) : |etaDeriv t| ≤ 3 / 2 := by
  have hdef : etaDeriv t = 6 * (max (0 : ℝ) (min 1 t)) ^ 2 - 6 * max (0 : ℝ) (min 1 t) := rfl
  rw [hdef]
  set u : ℝ := max (0 : ℝ) (min 1 t)
  have h0 : 0 ≤ u := le_max_left 0 _
  have h1 : u ≤ 1 := max_le (by norm_num) (min_le_left 1 t)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (u - 1 / 2)]

private lemma etaDeriv_continuous : Continuous etaDeriv := by
  unfold etaDeriv
  fun_prop

private lemma eta_hasDerivAt (t : ℝ) : HasDerivAt eta (etaDeriv t) t := by
  by_cases hlt0 : t < 0
  · rw [etaDeriv_eq_zero_of_le_zero hlt0.le]
    refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt0] with s hs
    exact eta_eq_one_of_le_zero hs.le
  · push Not at hlt0
    by_cases hgt1 : 1 < t
    · rw [etaDeriv_eq_zero_of_one_le hgt1.le]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt1] with s hs
      exact eta_eq_zero_of_one_le hs.le
    · push Not at hgt1
      by_cases h0 : t = 0
      · subst h0
        rw [etaDeriv_eq_zero_of_le_zero le_rfl, hasDerivAt_iff_isLittleO_nhds_zero]
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        have hδ : 0 < min (1 : ℝ) (c / 3) := lt_min one_pos (by positivity)
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
        have hh1 : |h| < 1 := lt_of_lt_of_le hh (min_le_left _ _)
        have hhc : |h| < c / 3 := lt_of_lt_of_le hh (min_le_right _ _)
        rw [zero_add, eta_eq_one_of_le_zero le_rfl, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
        by_cases hh0 : h ≤ 0
        · rw [eta_eq_one_of_le_zero hh0, sub_self, abs_zero]
          exact mul_nonneg hc.le (abs_nonneg h)
        · push Not at hh0
          have hh1' : h ≤ 1 := by linarith [(abs_lt.mp hh1).2]
          rw [eta_eq_poly_of_mem hh0.le hh1']
          have heq : 1 - 3 * h ^ 2 + 2 * h ^ 3 - 1 = -(h ^ 2 * (3 - 2 * h)) := by ring
          rw [heq, abs_neg, abs_of_nonneg (by nlinarith [sq_nonneg h])]
          have habs : |h| = h := abs_of_pos hh0
          rw [habs] at hhc ⊢
          nlinarith
      · by_cases h1 : t = 1
        · subst h1
          rw [etaDeriv_eq_zero_of_one_le le_rfl, hasDerivAt_iff_isLittleO_nhds_zero]
          rw [Asymptotics.isLittleO_iff]
          intro c hc
          have hδ : 0 < min (1 : ℝ) (c / 3) := lt_min one_pos (by positivity)
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
          have hh1 : |h| < 1 := lt_of_lt_of_le hh (min_le_left _ _)
          have hhc : |h| < c / 3 := lt_of_lt_of_le hh (min_le_right _ _)
          rw [eta_eq_zero_of_one_le le_rfl, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
          by_cases hh0 : 0 ≤ h
          · rw [eta_eq_zero_of_one_le (by linarith), abs_zero]
            exact mul_nonneg hc.le (abs_nonneg h)
          · push Not at hh0
            have hh1' : 0 ≤ 1 + h := by linarith [(abs_lt.mp hh1).1]
            rw [eta_eq_poly_of_mem hh1' (by linarith)]
            have heq : 1 - 3 * (1 + h) ^ 2 + 2 * (1 + h) ^ 3 = h ^ 2 * (3 + 2 * h) := by ring
            rw [heq, abs_of_nonneg (by nlinarith [sq_nonneg h])]
            have habs : |h| = -h := abs_of_neg hh0
            rw [habs] at hhc ⊢
            nlinarith
        · have ht0 : 0 < t := lt_of_le_of_ne hlt0 (Ne.symm h0)
          have ht1 : t < 1 := lt_of_le_of_ne hgt1 h1
          rw [etaDeriv_eq_poly_of_mem ht0.le ht1.le]
          have hpoly : HasDerivAt (fun s : ℝ => 1 - 3 * s ^ 2 + 2 * s ^ 3) (-6 * t + 6 * t ^ 2) t := by
            have hraw := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul (3 : ℝ))).add
              ((hasDerivAt_pow 3 t).const_mul (2 : ℝ))
            have hval : 0 - 3 * ((2 : ℕ) * t ^ (2 - 1)) + 2 * ((3 : ℕ) * t ^ (3 - 1)) = -6 * t + 6 * t ^ 2 := by
              norm_num; ring
            rwa [hval] at hraw
          refine hpoly.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
          exact eta_eq_poly_of_mem hs.1.le hs.2.le

private lemma eta_contDiff_one : ContDiff ℝ 1 eta := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (eta_hasDerivAt t).differentiableAt, ?_⟩
  exact etaDeriv_continuous.congr fun t => (eta_hasDerivAt t).deriv.symm

private noncomputable def radialArg (R : ℝ) (x : E3) : ℝ :=
  (‖x‖ ^ 2 - R ^ 2) / (2 * R + 1)

private noncomputable def chi (R : ℝ) (x : E3) : ℝ :=
  eta (radialArg R x)

private lemma radialArg_hasFDerivAt (R : ℝ) (x : E3) :
    HasFDerivAt (radialArg R) ((2 / (2 * R + 1)) • innerSL ℝ x) x := by
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := (h1.sub_const (R ^ 2)).const_mul ((2 * R + 1)⁻¹ : ℝ)
  have heq : (fun y : E3 => (2 * R + 1)⁻¹ * (‖y‖ ^ 2 - R ^ 2)) = radialArg R := by
    ext y; simp [radialArg, div_eq_inv_mul]
  have hderiv : (2 * R + 1)⁻¹ • ((2 : ℕ) • innerSL ℝ x) = (2 / (2 * R + 1)) • innerSL ℝ x := by
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, two_smul, FunLike.coe_add, Pi.add_apply]
    ring
  rw [heq, hderiv] at h2
  exact h2

private lemma radialArg_contDiff (R : ℝ) : ContDiff ℝ 1 (radialArg R) := by
  have heq : radialArg R = fun y : E3 => (inner ℝ y y - R ^ 2) / (2 * R + 1) := by
    ext y; simp [radialArg]
  rw [heq]
  exact ((contDiff_id.inner ℝ contDiff_id).sub contDiff_const).div_const (2 * R + 1)

private lemma chi_contDiff_one (R : ℝ) : ContDiff ℝ 1 (chi R) :=
  eta_contDiff_one.comp (radialArg_contDiff R)

private lemma chi_hasFDerivAt (R : ℝ) (x : E3) :
    HasFDerivAt (chi R) ((etaDeriv (radialArg R x) * (2 / (2 * R + 1))) • innerSL ℝ x) x := by
  have h := (eta_hasDerivAt (radialArg R x)).comp_hasFDerivAt x (radialArg_hasFDerivAt R x)
  rw [smul_smul] at h
  exact h

private lemma chi_eq_one_of_mem_ball {R : ℝ} (hR : 1 ≤ R) {x : E3}
    (hx : x ∈ Metric.ball (0 : E3) R) : chi R x = 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  refine eta_eq_one_of_le_zero ?_
  unfold radialArg
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) (by linarith)

private lemma chi_eq_zero_of_le_norm {R : ℝ} (hR : 1 ≤ R) {x : E3}
    (hx : R + 1 ≤ ‖x‖) : chi R x = 0 := by
  refine eta_eq_zero_of_one_le ?_
  unfold radialArg
  rw [le_div_iff₀ (by linarith)]
  nlinarith [norm_nonneg x]

private lemma chi_hasCompactSupport {R : ℝ} (hR : 1 ≤ R) : HasCompactSupport (chi R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (R + 1)) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hx (chi_eq_zero_of_le_norm hR hgt.le)

private lemma opNorm_fderiv_chi_le {R : ℝ} (hR : 1 ≤ R) (x : E3) :
    ‖fderiv ℝ (chi R) x‖ ≤ 3 := by
  rw [(chi_hasFDerivAt R x).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
  by_cases hx : ‖x‖ ≤ R + 1
  · have hinner : |innerSL ℝ x v| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
    have heta : |etaDeriv (radialArg R x)| ≤ 3 / 2 := abs_etaDeriv_le _
    have hfrac : 0 ≤ 2 / (2 * R + 1) := by positivity
    have hcoef : |etaDeriv (radialArg R x) * (2 / (2 * R + 1))| ≤ (3 / 2) * (2 / (2 * R + 1)) := by
      rw [abs_mul, abs_of_nonneg hfrac]
      exact mul_le_mul_of_nonneg_right heta hfrac
    have hprod : (3 / 2) * (2 / (2 * R + 1)) * ‖x‖ ≤ 3 := by
      have h1 : 2 / (2 * R + 1) * ‖x‖ ≤ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    calc
      |etaDeriv (radialArg R x) * (2 / (2 * R + 1))| * |innerSL ℝ x v|
          ≤ ((3 / 2) * (2 / (2 * R + 1))) * (‖x‖ * ‖v‖) :=
        mul_le_mul hcoef hinner (abs_nonneg _) (by positivity)
      _ = ((3 / 2) * (2 / (2 * R + 1)) * ‖x‖) * ‖v‖ := by ring
      _ ≤ 3 * ‖v‖ := mul_le_mul_of_nonneg_right hprod (norm_nonneg v)
  · push Not at hx
    have harg : 1 ≤ radialArg R x := by
      unfold radialArg
      rw [le_div_iff₀ (by linarith)]
      nlinarith [norm_nonneg x]
    rw [etaDeriv_eq_zero_of_one_le harg, zero_mul, abs_zero, zero_mul]
    exact mul_nonneg (by norm_num) (norm_nonneg v)

private lemma sum_coord_single (v : E3) :
    ∑ k : Fin 3, v k • EuclideanSpace.single k (1 : ℝ) = v := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private lemma divergence_smul {φ : E3 → ℝ} {T : E3 → E3} {x : E3}
    (hφ : DifferentiableAt ℝ φ x) (hT : DifferentiableAt ℝ T x) :
    divergence (fun z => φ z • T z) x =
      φ x * divergence T x + fderiv ℝ φ x (T x) := by
  have hY : HasFDerivAt (fun z => φ z • T z)
      (φ x • fderiv ℝ T x + (fderiv ℝ φ x).smulRight (T x)) x :=
    hφ.hasFDerivAt.smul hT.hasFDerivAt
  unfold divergence
  rw [hY.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul,
    ContinuousLinearMap.smulRight_apply, Pi.add_apply, Pi.smul_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  calc
    ∑ k : Fin 3, fderiv ℝ φ x (EuclideanSpace.single k 1) * T x k
        = ∑ k : Fin 3, fderiv ℝ φ x (T x k • EuclideanSpace.single k (1 : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]
    _ = fderiv ℝ φ x (∑ k : Fin 3, T x k • EuclideanSpace.single k (1 : ℝ)) := by
          rw [map_sum]
    _ = fderiv ℝ φ x (T x) := by rw [sum_coord_single]

private lemma divergence_eq_sum_coordinateDerivative {T : E3 → E3} {x : E3}
    (hT : DifferentiableAt ℝ T x) :
    divergence T x = ∑ i : Fin 3, coordinateDerivative i (fun z => T z i) x := by
  unfold divergence
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (coordinateDerivative_eq_fderiv_apply T i x hT).symm

private lemma perimeter_congr_ae {D D' : Set E3} (h : D =ᵐ[volume] D') :
    perimeter D = perimeter D' := by
  unfold perimeter
  refine iSup_congr fun φ => iSup_congr fun _ => ?_
  rw [setIntegral_congr_set h]

private lemma integrable_divergence_of_contDiff {Y : E3 → E3}
    (hY : ContDiff ℝ 1 Y) (hsupp : HasCompactSupport Y) :
    Integrable (divergence Y) volume := by
  have hcont : Continuous (divergence Y) := by
    unfold divergence
    refine continuous_finsetSum _ fun i _ => ?_
    have hfderiv_cont : Continuous (fderiv ℝ Y) := hY.continuous_fderiv (by decide)
    exact (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp
      ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single i 1)).continuous.comp hfderiv_cont)
  have hdiv_supp : HasCompactSupport (divergence Y) := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact ?_
    intro x hx
    by_contra hnot
    apply hx
    have hzero : Y =ᶠ[nhds x] 0 := by
      filter_upwards [(isClosed_tsupport Y).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    unfold divergence
    rw [hzero.fderiv_eq]
    simp
  exact hcont.integrable_of_hasCompactSupport hdiv_supp

private lemma cutoff_knothe_props {R : ℝ} (hR : 1 ≤ R)
    (q : MvPolynomial (Fin 3) ℝ)
    (hq_pos : ∀ x : E3, (∀ i : Fin 3, x i ∈ Set.Icc (-(2 * (R + 2))) (2 * (R + 2))) → 0 < evalVec q x) :
    let M : ℝ := 2 * (R + 2)
    let Y : E3 → E3 := fun x => chi R x • knotheMap q M x
    ContDiff ℝ 1 Y ∧ HasCompactSupport Y ∧ (∀ x : E3, ‖Y x‖ ≤ 1) ∧
    (∀ x ∈ Metric.ball (0 : E3) R,
      divergence Y x = ∑ i : Fin 3, coordinateDerivative i (fun z => knotheMap q M z i) x) ∧
    (∀ x : E3, -(3 : ℝ) ≤ divergence Y x) := by
  dsimp only
  set M : ℝ := 2 * (R + 2)
  have hM_pos : 0 < M := by dsimp [M]; linarith
  let Qopen : Set E3 := {x : E3 | ∀ i : Fin 3, x i ∈ Set.Ioo (-M) M}
  have hballM_sub_Qopen : Metric.ball (0 : E3) M ⊆ Qopen := by
    intro x hx i
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hle : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    rw [abs_le] at hle
    exact ⟨by linarith, by linarith⟩
  have hclosed_sub_Qopen : Metric.closedBall (0 : E3) (R + 1) ⊆ Qopen :=
    (Metric.closedBall_subset_ball (by dsimp [M]; linarith)).trans hballM_sub_Qopen
  let Y : E3 → E3 := fun x => chi R x • knotheMap q M x
  have hY_contDiff : ContDiff ℝ 1 Y := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Qopen
    · exact (chi_contDiff_one R).contDiffAt.smul
        ((knotheMap_contDiffAt q hM_pos hq_pos hx).of_le (by simp))
    · have hnot : x ∉ Metric.closedBall (0 : E3) (R + 1) := fun h => hx (hclosed_sub_Qopen h)
      have hzero : Y =ᶠ[nhds x] 0 := by
        filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hnot] with y hy
        rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
        simp [Y, chi_eq_zero_of_le_norm hR hy.le]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hY_supp : HasCompactSupport Y := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (R + 1)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    exact hx (by simp [Y, chi_eq_zero_of_le_norm hR hgt.le])
  have hY_norm : ∀ x : E3, ‖Y x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ Qopen
    · have hTsq : ‖knotheMap q M x‖ ^ 2 < 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact sum_knotheMap_sq_lt_one q hM_pos hq_pos hx
      have hTle : ‖knotheMap q M x‖ ≤ 1 := by nlinarith [norm_nonneg (knotheMap q M x)]
      have hchi0 : 0 ≤ chi R x := eta_nonneg _
      have hchi1 : chi R x ≤ 1 := eta_le_one _
      change ‖chi R x • knotheMap q M x‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hchi0]
      nlinarith [norm_nonneg (knotheMap q M x)]
    · have hnot : x ∉ Metric.closedBall (0 : E3) (R + 1) := fun h => hx (hclosed_sub_Qopen h)
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      simp [Y, chi_eq_zero_of_le_norm hR hnot.le]
  have hdiv_ball : ∀ x ∈ Metric.ball (0 : E3) R,
      divergence Y x = ∑ i : Fin 3, coordinateDerivative i (fun z => knotheMap q M z i) x := by
    intro x hx_ball
    have hY_eq : Y =ᶠ[nhds x] knotheMap q M := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with z hz
      simp [Y, chi_eq_one_of_mem_ball hR hz]
    have hxQopen : x ∈ Qopen :=
      hballM_sub_Qopen (Metric.ball_subset_ball (by dsimp [M]; linarith) hx_ball)
    have hTdiff : DifferentiableAt ℝ (knotheMap q M) x :=
      (knotheMap_contDiffAt q hM_pos hq_pos hxQopen).differentiableAt (by simp)
    unfold divergence
    rw [hY_eq.fderiv_eq]
    exact divergence_eq_sum_coordinateDerivative hTdiff
  have hdiv_ge_neg3 : ∀ x : E3, -(3 : ℝ) ≤ divergence Y x := by
    intro x
    by_cases hx : x ∈ Qopen
    · have hTdiff : DifferentiableAt ℝ (knotheMap q M) x :=
        (knotheMap_contDiffAt q hM_pos hq_pos hx).differentiableAt (by simp)
      have hchidiff : DifferentiableAt ℝ (chi R) x := (chi_hasFDerivAt R x).differentiableAt
      rw [divergence_smul hchidiff hTdiff, divergence_eq_sum_coordinateDerivative hTdiff]
      have hge := knotheMap_div_ge (n := 3) (by omega) (by omega) q hM_pos hq_pos hx
      have hqx := hq_pos x (fun i => ⟨(hx i).1.le, (hx i).2.le⟩)
      have hrho0 : 0 < rho q M 0 x :=
        rho_pos_on_cube q hM_pos hq_pos 0 (Nat.zero_le 3) x (fun i => ⟨(hx i).1.le, (hx i).2.le⟩)
      have hball_nn : 0 ≤ (volume (Metric.ball (0 : E3) 1)).toReal := ENNReal.toReal_nonneg
      have hnn : 0 ≤ (3 : ℝ) * ((volume (Metric.ball (0 : E3) 1)).toReal *
          evalVec q x / rho q M 0 x) ^ (1 / (3 : ℝ)) := by positivity
      have hdivT_nn : 0 ≤ ∑ i : Fin 3, coordinateDerivative i (fun z => knotheMap q M z i) x :=
        le_trans hnn (by simpa only [Nat.cast_ofNat] using hge)
      have hchi_nn : 0 ≤ chi R x := eta_nonneg _
      have hTsq : ‖knotheMap q M x‖ ^ 2 < 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact sum_knotheMap_sq_lt_one q hM_pos hq_pos hx
      have hTle : ‖knotheMap q M x‖ ≤ 1 := by nlinarith [norm_nonneg (knotheMap q M x)]
      have hterm : |fderiv ℝ (chi R) x (knotheMap q M x)| ≤ 3 := by
        calc
          |fderiv ℝ (chi R) x (knotheMap q M x)|
              = ‖fderiv ℝ (chi R) x (knotheMap q M x)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ (chi R) x‖ * ‖knotheMap q M x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 3 * 1 := mul_le_mul (opNorm_fderiv_chi_le hR x) hTle (norm_nonneg _) (by norm_num)
          _ = 3 := mul_one 3
      have hterm' := (abs_le.mp hterm).1
      nlinarith
    · have hnot : x ∉ Metric.closedBall (0 : E3) (R + 1) := fun h => hx (hclosed_sub_Qopen h)
      have hzero : Y =ᶠ[nhds x] 0 := by
        filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hnot] with y hy
        rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
        simp [Y, chi_eq_zero_of_le_norm hR hy.le]
      have hdiv0 : divergence Y x = 0 := by
        unfold divergence
        rw [hzero.fderiv_eq]
        simp
      linarith
  exact ⟨hY_contDiff, hY_supp, hY_norm, hdiv_ball, hdiv_ge_neg3⟩

private lemma bounded_slice_approx {D : Set E3} (hmeas : MeasurableSet D)
    (hDfin : volume D ≠ ⊤) (hPfin : perimeter D ≠ ⊤)
    {R : ℝ} (hR : 1 ≤ R)
    {ε δ : ℝ} (hε : 0 < ε) (hεA : ε < volume.real (D ∩ Metric.ball (0 : E3) R)) (hδ : 0 < δ) :
    let A : Set E3 := D ∩ Metric.ball (0 : E3) R
    let M : ℝ := 2 * (R + 2)
    let Q : Set E3 := {x : E3 | ∀ i : Fin 3, x i ∈ Set.Icc (-M) M}
    3 * ((volume (Metric.ball (0 : E3) 1)).toReal /
      ((1 + 3 * δ) * (volume.real A + ε / 2) + 3 * δ * volume.real Q)) ^ (1 / (3 : ℝ)) *
      (volume.real A - ε / 2) - 3 * volume.real (D \ Metric.ball (0 : E3) R) ≤
      (perimeter D).toReal := by
  dsimp only
  let A : Set E3 := D ∩ Metric.ball (0 : E3) R
  have hAmeas : MeasurableSet A := hmeas.inter Metric.isOpen_ball.measurableSet
  set M : ℝ := 2 * (R + 2)
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have hAsub : A ⊆ Metric.ball (0 : E3) (M / 2) :=
    Set.inter_subset_right.trans (Metric.ball_subset_ball (by dsimp [M]; linarith))
  let Q : Set E3 := {x : E3 | ∀ i : Fin 3, x i ∈ Set.Icc (-M) M}
  let Qopen : Set E3 := {x : E3 | ∀ i : Fin 3, x i ∈ Set.Ioo (-M) M}
  have hballM_sub_Qopen : Metric.ball (0 : E3) M ⊆ Qopen := by
    intro x hx i
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hle : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    rw [abs_le] at hle
    exact ⟨by linarith, by linarith⟩
  have hA_fin : volume A ≠ ⊤ := ne_top_of_le_ne_top hDfin (measure_mono Set.inter_subset_left)
  have hball_pos : 0 < (volume (Metric.ball (0 : E3) 1)).toReal := by
    rw [← prod_cVal_eq_volume_ball (n := 3) (by omega) (by omega)]
    exact Finset.prod_pos fun k _ => cVal_pos _
  obtain ⟨q, K, hKA, hK_meas, hq_lo, hq_K, hK_vol, hZ_ub⟩ :=
    exists_poly_approx (n := 3) hAmeas hM_pos hAsub hε hδ
  have hq_pos : ∀ x : E3, (∀ i : Fin 3, x i ∈ Set.Icc (-M) M) → 0 < evalVec q x :=
    fun x hx => lt_of_lt_of_le hδ (hq_lo x hx)
  obtain ⟨hY_contDiff, hY_supp, hY_norm, hdiv_ball, hdiv_ge_neg3⟩ :=
    cutoff_knothe_props hR q hq_pos
  let Y : E3 → E3 := fun x => chi R x • knotheMap q M x
  have hZ_eq : ∀ x : E3, rho q M 0 x = ∫ y in Q, evalVec q y := by
    intro x
    rw [← rho_zero_eq_setIntegral q hM_pos]
    unfold rho
    simp only [Nat.not_lt_zero, ↓reduceIte]
  have hZ_pos : 0 < ∫ y in Q, evalVec q y := by
    rw [← rho_zero_eq_setIntegral q hM_pos]
    exact rho_pos_on_cube q hM_pos hq_pos 0 (Nat.zero_le 3) 0 (fun _ => by simp [hM_pos.le])
  let C : ℝ := 3 * ((volume (Metric.ball (0 : E3) 1)).toReal /
    (∫ y in Q, evalVec q y)) ^ (1 / (3 : ℝ))
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hdiv_on_A : ∀ x ∈ A, K.indicator (fun _ => C) x ≤ divergence Y x := by
    intro x hxA
    have hx_ball : x ∈ Metric.ball (0 : E3) R := hxA.2
    rw [hdiv_ball x hx_ball]
    have hxQopen : x ∈ Qopen :=
      hballM_sub_Qopen (Metric.ball_subset_ball (by dsimp [M]; linarith) hx_ball)
    have hge := knotheMap_div_ge (n := 3) (by omega) (by omega) q hM_pos hq_pos hxQopen
    rw [hZ_eq x] at hge
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
      have hq1 : 1 ≤ evalVec q x := hq_K x hxK
      have h1 : (volume (Metric.ball (0 : E3) 1)).toReal / (∫ y in Q, evalVec q y) ≤
          (volume (Metric.ball (0 : E3) 1)).toReal * evalVec q x / (∫ y in Q, evalVec q y) := by
        rw [mul_div_right_comm]
        exact le_mul_of_one_le_right (div_nonneg hball_pos.le hZ_pos.le) hq1
      have h2 := Real.rpow_le_rpow (div_nonneg hball_pos.le hZ_pos.le) h1
        (by positivity : (0 : ℝ) ≤ 1 / (3 : ℝ))
      exact le_trans
        (by simpa only [Nat.cast_ofNat, C] using mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 3))
        hge
    · rw [Set.indicator_of_notMem hxK]
      have hqx := hq_pos x (fun i => ⟨(hxQopen i).1.le, (hxQopen i).2.le⟩)
      have hnn : 0 ≤ (3 : ℝ) * ((volume (Metric.ball (0 : E3) 1)).toReal *
          evalVec q x / ∫ y in Q, evalVec q y) ^ (1 / (3 : ℝ)) := by positivity
      exact le_trans hnn (by simpa only [Nat.cast_ofNat] using hge)
  have hdivY_int : Integrable (divergence Y) volume :=
    integrable_divergence_of_contDiff hY_contDiff hY_supp
  have hsplit : D = A ∪ (D \ Metric.ball (0 : E3) R) := (Set.inter_union_sdiff D (Metric.ball 0 R)).symm
  have hdisj : Disjoint A (D \ Metric.ball (0 : E3) R) :=
    Set.disjoint_iff.mpr fun x ⟨hxA, hxB⟩ => hxB.2 hxA.2
  have hDdiff_meas : MeasurableSet (D \ Metric.ball (0 : E3) R) :=
    hmeas.diff Metric.isOpen_ball.measurableSet
  have hDdiff_fin : volume (D \ Metric.ball (0 : E3) R) ≠ ⊤ :=
    ne_top_of_le_ne_top hDfin (measure_mono Set.sdiff_subset)
  have hint_split : ∫ x in D, divergence Y x =
      (∫ x in A, divergence Y x) + ∫ x in D \ Metric.ball (0 : E3) R, divergence Y x := by
    conv_lhs => rw [hsplit]
    exact setIntegral_union hdisj hDdiff_meas hdivY_int.integrableOn hdivY_int.integrableOn
  have hK_int : IntegrableOn (K.indicator (fun _ => C)) A volume :=
    (integrableOn_const (hs := hA_fin)).indicator hK_meas
  have hint_A : C * volume.real K ≤ ∫ x in A, divergence Y x := by
    have h1 := setIntegral_mono_on hK_int hdivY_int.integrableOn hAmeas hdiv_on_A
    rw [setIntegral_indicator hK_meas, Set.inter_eq_self_of_subset_right hKA,
      setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact h1
  have hint_diff : -(3 : ℝ) * volume.real (D \ Metric.ball (0 : E3) R) ≤
      ∫ x in D \ Metric.ball (0 : E3) R, divergence Y x := by
    have h1 := setIntegral_mono_on (integrableOn_const (hs := hDdiff_fin))
      hdivY_int.integrableOn hDdiff_meas (fun x _ => hdiv_ge_neg3 x)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact h1
  have hperim_ge : ∫ x in D, divergence Y x ≤ (perimeter D).toReal := by
    by_cases hnn : 0 ≤ ∫ x in D, divergence Y x
    · have hle : ENNReal.ofReal (∫ x in D, divergence Y x) ≤ perimeter D :=
        le_iSup_of_le Y (le_iSup_of_le ⟨hY_contDiff, hY_supp, hY_norm⟩ le_rfl)
      have h1 := ENNReal.toReal_mono hPfin hle
      rwa [ENNReal.toReal_ofReal hnn] at h1
    · linarith [ENNReal.toReal_nonneg (a := perimeter D)]
  have hC_ge : 3 * ((volume (Metric.ball (0 : E3) 1)).toReal /
      ((1 + 3 * δ) * (volume.real A + ε / 2) + 3 * δ * volume.real Q)) ^ (1 / (3 : ℝ)) ≤ C := by
    dsimp only [C]
    have hQnn : 0 ≤ volume.real Q := ENNReal.toReal_nonneg
    have hden_pos : 0 < (1 + 3 * δ) * (volume.real A + ε / 2) + 3 * δ * volume.real Q := by positivity
    have hdiv_le : (volume (Metric.ball (0 : E3) 1)).toReal /
        ((1 + 3 * δ) * (volume.real A + ε / 2) + 3 * δ * volume.real Q) ≤
        (volume (Metric.ball (0 : E3) 1)).toReal / (∫ y in Q, evalVec q y) :=
      div_le_div_of_nonneg_left hball_pos.le hZ_pos hZ_ub
    have hrpow := Real.rpow_le_rpow (div_nonneg hball_pos.le hden_pos.le) hdiv_le
      (by positivity : (0 : ℝ) ≤ 1 / (3 : ℝ))
    exact mul_le_mul_of_nonneg_left hrpow (by norm_num)
  have hmul_ge : 3 * ((volume (Metric.ball (0 : E3) 1)).toReal /
      ((1 + 3 * δ) * (volume.real A + ε / 2) + 3 * δ * volume.real Q)) ^ (1 / (3 : ℝ)) *
      (volume.real A - ε / 2) ≤ C * volume.real K :=
    mul_le_mul hC_ge hK_vol (by linarith) hC_pos.le
  linarith

private lemma bounded_slice_bound {D : Set E3} (hmeas : MeasurableSet D)
    (hDfin : volume D ≠ ⊤) (hPfin : perimeter D ≠ ⊤)
    {R : ℝ} (hR : 1 ≤ R) (hAR_pos : 0 < volume (D ∩ Metric.ball (0 : E3) R)) :
    3 * ((volume (Metric.ball (0 : E3) 1)).toReal / volume.real (D ∩ Metric.ball (0 : E3) R)) ^
        (1 / (3 : ℝ)) * volume.real (D ∩ Metric.ball (0 : E3) R) -
      3 * volume.real (D \ Metric.ball (0 : E3) R) ≤ (perimeter D).toReal := by
  let A : Set E3 := D ∩ Metric.ball (0 : E3) R
  let M : ℝ := 2 * (R + 2)
  let Q : Set E3 := {x : E3 | ∀ i : Fin 3, x i ∈ Set.Icc (-M) M}
  have hA_fin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top hDfin (measure_mono Set.inter_subset_left)
  have hvolR_pos : 0 < volume.real A := ENNReal.toReal_pos hAR_pos.ne' hA_fin
  have hball_pos : 0 < (volume (Metric.ball (0 : E3) 1)).toReal := by
    rw [← prod_cVal_eq_volume_ball (n := 3) (by omega) (by omega)]
    exact Finset.prod_pos fun k _ => cVal_pos _
  let f : ℝ → ℝ := fun t =>
    3 * ((volume (Metric.ball (0 : E3) 1)).toReal /
      ((1 + 3 * t) * (volume.real A + t / 2) + 3 * t * volume.real Q)) ^ (1 / (3 : ℝ)) *
      (volume.real A - t / 2) - 3 * volume.real (D \ Metric.ball (0 : E3) R)
  have hf_cont : ContinuousAt f 0 := by
    dsimp only [f]
    have hden_ne : (1 + 3 * (0 : ℝ)) * (volume.real A + 0 / 2) + 3 * 0 * volume.real Q ≠ 0 := by
      simpa using hvolR_pos.ne'
    have hquot_ne : (volume (Metric.ball (0 : E3) 1)).toReal /
        ((1 + 3 * (0 : ℝ)) * (volume.real A + 0 / 2) + 3 * 0 * volume.real Q) ≠ 0 :=
      div_ne_zero hball_pos.ne' hden_ne
    have hden_cont : ContinuousAt
        (fun t : ℝ => (1 + 3 * t) * (volume.real A + t / 2) + 3 * t * volume.real Q) 0 := by
      fun_prop
    have hquot_cont : ContinuousAt (fun t : ℝ =>
        (volume (Metric.ball (0 : E3) 1)).toReal /
          ((1 + 3 * t) * (volume.real A + t / 2) + 3 * t * volume.real Q)) 0 :=
      continuousAt_const.div hden_cont hden_ne
    have hrpow_cont : ContinuousAt (fun t : ℝ =>
        ((volume (Metric.ball (0 : E3) 1)).toReal /
          ((1 + 3 * t) * (volume.real A + t / 2) + 3 * t * volume.real Q)) ^ (1 / (3 : ℝ))) 0 :=
      hquot_cont.rpow continuousAt_const (Or.inl hquot_ne)
    exact ((continuousAt_const.mul hrpow_cont).mul (by fun_prop)).sub continuousAt_const
  have hf0 : f 0 = 3 * ((volume (Metric.ball (0 : E3) 1)).toReal / volume.real A) ^ (1 / (3 : ℝ)) *
      volume.real A - 3 * volume.real (D \ Metric.ball (0 : E3) R) := by
    dsimp only [f]; simp
  rw [← hf0]
  have hseq : Filter.Tendsto (fun m : ℕ => f (volume.real A / (2 * ((m : ℝ) + 1))))
      Filter.atTop (nhds (f 0)) := by
    refine hf_cont.tendsto.comp ?_
    have h1 : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h2 := h1.const_mul (volume.real A / 2)
    rw [mul_zero] at h2
    exact h2.congr fun m => by rw [← div_eq_mul_inv, div_div]
  refine le_of_tendsto hseq (Filter.Eventually.of_forall fun m => ?_)
  have ht_pos : 0 < volume.real A / (2 * ((m : ℝ) + 1)) := by positivity
  have ht_lt : volume.real A / (2 * ((m : ℝ) + 1)) < volume.real A := by
    rw [div_lt_iff₀ (by positivity)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith
  exact bounded_slice_approx hmeas hDfin hPfin hR ht_pos ht_lt ht_pos

private lemma isoperimetric_measurable {D : Set E3} (hmeas : MeasurableSet D)
    (hDfin : volume D ≠ ⊤) (hPfin : perimeter D ≠ ⊤) :
    36 * Real.pi * (volume.real D) ^ 2 ≤ (perimeter D).toReal ^ 3 := by
  by_cases hD0 : volume D = 0
  · rw [Measure.real_def, hD0, ENNReal.toReal_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  have hvolR_pos : 0 < volume.real D := ENNReal.toReal_pos hD0 hDfin
  have hball_val : (volume (Metric.ball (0 : E3) 1)).toReal = 4 / 3 * Real.pi := by
    rw [EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    ring
  have hball_pos : 0 < (volume (Metric.ball (0 : E3) 1)).toReal := by
    rw [hball_val]; positivity
  let s : ℕ → Set E3 := fun m => D ∩ Metric.ball (0 : E3) ((m : ℝ) + 1)
  have hs_mono : Monotone s := fun m₁ m₂ hm =>
    Set.inter_subset_inter_right D (Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hm 1))
  have hs_union : (⋃ m : ℕ, s m) = D := by
    ext x
    simp only [Set.mem_iUnion, s, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨_, hxD, _⟩; exact hxD
    · intro hxD
      obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
      exact ⟨m, hxD, by linarith⟩
  have htend_enn : Filter.Tendsto (fun m : ℕ => volume (s m)) Filter.atTop (nhds (volume D)) := by
    rw [← hs_union]
    exact MeasureTheory.tendsto_measure_iUnion_atTop (μ := (volume : Measure E3)) hs_mono
  have htend_real : Filter.Tendsto (fun m : ℕ => volume.real (s m)) Filter.atTop (nhds (volume.real D)) :=
    (ENNReal.continuousAt_toReal hDfin).tendsto.comp htend_enn
  have hdiff_eq : ∀ m : ℕ, volume.real (D \ Metric.ball (0 : E3) ((m : ℝ) + 1)) =
      volume.real D - volume.real (s m) := by
    intro m
    have hdisj : Disjoint (s m) (D \ Metric.ball (0 : E3) ((m : ℝ) + 1)) :=
      Set.disjoint_iff.mpr fun x ⟨hxA, hxB⟩ => hxB.2 hxA.2
    have hsm_fin : volume (s m) ≠ ⊤ := ne_top_of_le_ne_top hDfin (measure_mono Set.inter_subset_left)
    have hdm_fin : volume (D \ Metric.ball (0 : E3) ((m : ℝ) + 1)) ≠ ⊤ :=
      ne_top_of_le_ne_top hDfin (measure_mono Set.sdiff_subset)
    have hunion : volume D = volume (s m) + volume (D \ Metric.ball (0 : E3) ((m : ℝ) + 1)) := by
      have h1 : D = s m ∪ (D \ Metric.ball (0 : E3) ((m : ℝ) + 1)) :=
        (Set.inter_union_sdiff D _).symm
      conv_lhs => rw [h1]
      exact measure_union hdisj (hmeas.diff Metric.isOpen_ball.measurableSet)
    have hto := congrArg ENNReal.toReal hunion
    rw [ENNReal.toReal_add hsm_fin hdm_fin] at hto
    change volume.real D = volume.real (s m) + volume.real (D \ Metric.ball (0 : E3) ((m : ℝ) + 1)) at hto
    linarith
  have hev_pos : ∀ᶠ m : ℕ in Filter.atTop, 0 < volume (s m) := by
    filter_upwards [htend_real.eventually (Ioi_mem_nhds hvolR_pos)] with m hm
    by_contra h0
    push Not at h0
    have hzero : volume (s m) = 0 := nonpos_iff_eq_zero.mp h0
    rw [Measure.real_def, hzero, ENNReal.toReal_zero] at hm
    linarith
  let g : ℝ → ℝ := fun v =>
    3 * ((volume (Metric.ball (0 : E3) 1)).toReal / v) ^ (1 / (3 : ℝ)) * v -
      3 * (volume.real D - v)
  have hg_cont : ContinuousAt g (volume.real D) := by
    dsimp only [g]
    have hquot_ne : (volume (Metric.ball (0 : E3) 1)).toReal / volume.real D ≠ 0 :=
      div_ne_zero hball_pos.ne' hvolR_pos.ne'
    have hquot_cont : ContinuousAt (fun v : ℝ => (volume (Metric.ball (0 : E3) 1)).toReal / v) (volume.real D) :=
      continuousAt_const.div continuousAt_id hvolR_pos.ne'
    have hrpow_cont : ContinuousAt
        (fun v : ℝ => ((volume (Metric.ball (0 : E3) 1)).toReal / v) ^ (1 / (3 : ℝ))) (volume.real D) :=
      hquot_cont.rpow continuousAt_const (Or.inl hquot_ne)
    exact ((continuousAt_const.mul hrpow_cont).mul continuousAt_id).sub
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
  have hreal_bound : 3 * ((volume (Metric.ball (0 : E3) 1)).toReal / volume.real D) ^ (1 / (3 : ℝ)) *
      volume.real D ≤ (perimeter D).toReal := by
    have hgD : g (volume.real D) =
        3 * ((volume (Metric.ball (0 : E3) 1)).toReal / volume.real D) ^ (1 / (3 : ℝ)) * volume.real D := by
      dsimp only [g]; ring
    rw [← hgD]
    refine le_of_tendsto (hg_cont.tendsto.comp htend_real) ?_
    filter_upwards [hev_pos] with m hm
    dsimp only [Function.comp_apply, g]
    rw [← hdiff_eq m]
    exact bounded_slice_bound hmeas hDfin hPfin (by linarith [Nat.cast_nonneg (α := ℝ) m]) hm
  have hlhs_nn : 0 ≤ 3 * ((volume (Metric.ball (0 : E3) 1)).toReal / volume.real D) ^ (1 / (3 : ℝ)) *
      volume.real D := by positivity
  have hpow := pow_le_pow_left₀ hlhs_nn hreal_bound 3
  have hcalc : (3 * ((volume (Metric.ball (0 : E3) 1)).toReal / volume.real D) ^ (1 / (3 : ℝ)) *
      volume.real D) ^ 3 = 36 * Real.pi * (volume.real D) ^ 2 := by
    rw [mul_pow, mul_pow,
      ← Real.rpow_natCast (((volume (Metric.ball (0 : E3) 1)).toReal / volume.real D) ^ (1 / (3 : ℝ))),
      ← Real.rpow_mul (div_nonneg hball_pos.le hvolR_pos.le), hball_val]
    norm_num
    field_simp [hvolR_pos.ne']
    ring
  linarith

end OMA.P_least_surface_cells_around_unit_spheres_fcc_R1_H1

theorem OMA.solution : OMA.R_least_surface_cells_around_unit_spheres_fcc_R1.H1 := by
  intro D hDnull hDfin hPfin
  obtain ⟨D', hD'meas, hD'ae⟩ := hDnull
  have hvol : MeasureTheory.volume D = MeasureTheory.volume D' := MeasureTheory.measure_congr hD'ae
  have hper : OMA.S_least_surface_cells_around_unit_spheres_fcc.perimeter D =
      OMA.S_least_surface_cells_around_unit_spheres_fcc.perimeter D' :=
    OMA.P_least_surface_cells_around_unit_spheres_fcc_R1_H1.perimeter_congr_ae hD'ae
  rw [MeasureTheory.Measure.real_def, hvol, hper]
  exact OMA.P_least_surface_cells_around_unit_spheres_fcc_R1_H1.isoperimetric_measurable
    hD'meas (hvol ▸ hDfin) (hper ▸ hPfin)
