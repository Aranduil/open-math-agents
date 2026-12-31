import OMAStatements.S_mo_231626
import Mathlib

open OMA.S_mo_231626
open scoped ContDiff

noncomputable section

private lemma contDiff_dx {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dx f) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp h1

private lemma contDiff_dy {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dy f) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp h1

private lemma hasDerivAt_x {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x y : ℝ) :
    HasDerivAt (fun t => f (t, y)) (dx f (x, y)) x := by
  have hdiff : HasFDerivAt f (fderiv ℝ f (x, y)) (x, y) :=
    ((contDiff_infty_iff_fderiv.mp hf).1 (x, y)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact hdiff.comp_hasDerivAt x hline

private lemma hasDerivAt_y {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x y : ℝ) :
    HasDerivAt (fun t => f (x, t)) (dy f (x, y)) y := by
  have hdiff : HasFDerivAt f (fderiv ℝ f (x, y)) (x, y) :=
    ((contDiff_infty_iff_fderiv.mp hf).1 (x, y)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact hdiff.comp_hasDerivAt y hline

private lemma dx_dy_eq_dy_dx {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    dx (dy f) p = dy (dx f) p := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hf).2).1 p
  have h1 : HasFDerivAt (dy f)
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p hf'.hasFDerivAt
  have h2 : HasFDerivAt (dx f)
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p hf'.hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ f p :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
  change fderiv ℝ (dy f) p (1, 0) = fderiv ℝ (dx f) p (0, 1)
  rw [h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hsymm.eq (1, 0) (0, 1)

open Set MeasureTheory

private lemma along {g : ℝ → ℝ} {c d : ℝ} (hd : c ≤ d)
    (hg : ∀ t ∈ Icc c d, HasDerivAt g 0 t) (t : ℝ) (ht : t ∈ Icc c d) :
    g t = g d := by
  have e := constant_of_has_deriv_right_zero
    (f := g) (a := c) (b := d) (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt)
  exact (e t ht).trans (e d (right_mem_Icc.mpr hd)).symm

theorem OMA.solution : type_of% @OMA.S_mo_231626.main := by
  intro a b H ha hb hH bih r l t s
  have A : -a ≤ a := by linarith
  have B : -b ≤ b := by linarith
  let rim (f : ℝ × ℝ → ℝ) :=
    (∀ x, x = a ∨ x = -a → ∀ y ∈ Icc (-b) b, f (x,y) = 0) ∧
    (∀ y, y = b ∨ y = -b → ∀ x ∈ Icc (-a) a, f (x,y) = 0)
  have boundary (f : ℝ × ℝ → ℝ) (h : f (a,b) = 0)
      (hy : ∀ x, x = a ∨ x = -a → ∀ y ∈ Icc (-b) b, HasDerivAt (fun z => f (x,z)) 0 y)
      (hx : ∀ y, y = b ∨ y = -b → ∀ x ∈ Icc (-a) a, HasDerivAt (fun z => f (z,y)) 0 x) :
      rim f := by
    constructor
    · intro x e y hy'
      refine (along B (hy x e) y hy').trans ((along A (hx b (.inl rfl)) x ?_).trans h)
      rcases e with rfl|rfl
      exacts [⟨A,le_rfl⟩,⟨le_rfl,A⟩]
    · intro y e x hx'
      refine (along A (hx y e) x hx').trans ((along B (hy a (.inl rfl)) y ?_).trans h)
      rcases e with rfl|rfl
      exacts [⟨B,le_rfl⟩,⟨le_rfl,B⟩]
  have vert (x) (e : x=a ∨ x= -a) (y) (hy : y ∈ Icc (-b) b) :
      dy (dy H) (x,y)=0 ∧ dx (dy H) (x,y)=0 := by
    rcases e with rfl|rfl
    · exact r y hy
    · exact l y hy
  have hor (y) (e : y=b ∨ y= -b) (x) (hx : x ∈ Icc (-a) a) :
      dx (dx H) (x,y)=0 ∧ dx (dy H) (x,y)=0 := by
    rcases e with rfl|rfl
    · exact t x hx
    · exact s x hx
  -- Subtract the tangent plane once. The residual and its derivatives vanish
  -- on the four sides by propagation along the boundary.
  let α := dx H (a,b)
  let β := dy H (a,b)
  let u (p : ℝ × ℝ) := H p - α*p.1 - β*p.2 - (H (a,b) - α*a - β*b)
  let v p := dx H p - α
  let w p := dy H p - β
  have X := contDiff_dx hH
  have Y := contDiff_dy hH
  have VX (x y) : HasDerivAt (fun z => v (z,y)) (dx (dx H) (x,y)) x :=
    (hasDerivAt_x X x y).sub_const α
  have VY (x y) : HasDerivAt (fun z => v (x,z)) (dx (dy H) (x,y)) y := by
    rw [dx_dy_eq_dy_dx hH]
    exact (hasDerivAt_y X x y).sub_const α
  have WY (x y) : HasDerivAt (fun z => w (x,z)) (dy (dy H) (x,y)) y :=
    (hasDerivAt_y Y x y).sub_const β
  have bv : rim v := boundary _ (sub_self _)
    (fun x e y h => (VY x y).congr_deriv (vert x e y h).2)
    (fun y e x h => (VX x y).congr_deriv (hor y e x h).1)
  have bw : rim w := boundary _ (sub_self _)
    (fun x e y h => (WY x y).congr_deriv (vert x e y h).1)
    (fun y e x h => ((hasDerivAt_x Y x y).sub_const β).congr_deriv (hor y e x h).2)
  have UX (x y) : HasDerivAt (fun z => u (z,y)) (v (x,y)) x := by
    simpa [u,v] using (((hasDerivAt_x hH x y).sub ((hasDerivAt_id x).const_mul α)).sub_const
      (β*y)).sub_const (H (a,b)-α*a-β*b)
  have UY (x y) : HasDerivAt (fun z => u (x,z)) (w (x,y)) y := by
    simpa [u,w] using (((hasDerivAt_y hH x y).sub_const (α*x)).sub
      ((hasDerivAt_id y).const_mul β)).sub_const (H (a,b)-α*a-β*b)
  have bu : rim u := boundary _ (sub_self _)
    (fun x e y h => (UY x y).congr_deriv (bw.1 x e y h))
    (fun y e x h => (UX x y).congr_deriv (bv.2 y e x h))
  -- The divergence is the squared norm of the Hessian minus u Δ²H.
  let P p := v p * dx (dx H) p - u p * (dx (dx (dx H)) p + 2*dx (dy (dy H)) p)
  let Q p := w p * dy (dy H) p - u p * dy (dy (dy H)) p + 2 * (v p * dx (dy H) p)
  let E p := dx (dx H) p ^ 2 + dy (dy H) p ^ 2 + 2 * dx (dy H) p ^ 2
  have XX := contDiff_dx X
  have YY := contDiff_dy Y
  have XY := contDiff_dx Y
  have XXX := contDiff_dx XX
  have XYY := contDiff_dx YY
  have YYY := contDiff_dy YY
  have hu : ContDiff ℝ ∞ u := by unfold u; fun_prop
  have hv : ContDiff ℝ ∞ v := X.sub contDiff_const
  have hw : ContDiff ℝ ∞ w := Y.sub contDiff_const
  have hp : ContDiff ℝ ∞ P :=
    (hv.mul XX).sub (hu.mul (XXX.add (contDiff_const.mul XYY)))
  have hq : ContDiff ℝ ∞ Q :=
    ((hw.mul YY).sub (hu.mul YYY)).add (contDiff_const.mul (hv.mul XY))
  let D p := dx P p + dy Q p
  have cd : Continuous D := (contDiff_dx hp).continuous.add (contDiff_dy hq).continuous
  have ce : Continuous E :=
    ((XX.continuous.pow 2).add (YY.continuous.pow 2)).add (continuous_const.mul (XY.continuous.pow 2))
  let R := Icc (-a,-b) (a,b)
  let O := Ioo (-a) a ×ˢ Ioo (-b) b
  have eq : EqOn D E O := by
    rintro ⟨x,y⟩ h
    have p := (hasDerivAt_x hp x y).unique (((VX x y).fun_mul (hasDerivAt_x XX x y)).sub
      ((UX x y).fun_mul ((hasDerivAt_x XXX x y).add ((hasDerivAt_x XYY x y).const_mul 2))))
    have q := (hasDerivAt_y hq x y).unique ((((WY x y).fun_mul (hasDerivAt_y YY x y)).sub
      ((UY x y).fun_mul (hasDerivAt_y YYY x y))).add
        (((VY x y).fun_mul (hasDerivAt_y XY x y)).const_mul 2))
    unfold D E
    rw [p,q]
    simp only [Pi.add_apply,← dx_dy_eq_dy_dx Y]
    have bh := bih (x,y) h
    unfold biharmonic at bh
    linear_combination -(u (x,y)) * bh
  have hcl : closure O = R := by
    unfold O R
    rw [closure_prod_eq,closure_Ioo (by linarith),closure_Ioo (by linarith),Icc_prod_Icc]
  have eqR : EqOn D E R := hcl ▸ eq.closure cd ce
  have hd : IntegrableOn D R := cd.continuousOn.integrableOn_compact isCompact_Icc
  have zero : (∫ p in R, D p) = 0 := by
    have hr (x) (e : x=a ∨ x= -a) : (∫ y in (-b)..b, P (x,y)) = 0 := by
      have h : EqOn (fun y => P (x,y)) (fun _ => 0) (uIcc (-b) b) := by
        rw [uIcc_of_le B]
        intro y hy
        simp [P,bv.1 x e y hy,bu.1 x e y hy]
      rw [intervalIntegral.integral_congr h,intervalIntegral.integral_zero]
    have ht (y) (e : y=b ∨ y= -b) : (∫ x in (-a)..a, Q (x,y)) = 0 := by
      have h : EqOn (fun x => Q (x,y)) (fun _ => 0) (uIcc (-a) a) := by
        rw [uIcc_of_le A]
        intro x hx
        simp [Q,bw.2 y e x hx,bu.2 y e x hx,bv.2 y e x hx]
      rw [intervalIntegral.integral_congr h,intervalIntegral.integral_zero]
    have d := integral_divergence_prod_Icc_of_hasFDerivAt_of_le P Q (fderiv ℝ P)
      (fderiv ℝ Q) (-a,-b) (a,b) ⟨A,B⟩ hp.continuous.continuousOn hq.continuous.continuousOn
      (fun z _ => ((contDiff_infty_iff_fderiv.mp hp).1 z).hasFDerivAt)
      (fun z _ => ((contDiff_infty_iff_fderiv.mp hq).1 z).hasFDerivAt) hd
    apply d.trans
    dsimp only
    rw [ht b (.inl rfl),ht (-b) (.inr rfl),hr a (.inl rfl),hr (-a) (.inr rfl)]
    ring
  have nn : 0 ≤ᵐ[volume.restrict R] D := by
    filter_upwards [ae_restrict_mem (show MeasurableSet R from measurableSet_Icc)] with z hz
    change 0 ≤ D z
    rw [eqR hz]
    unfold E
    positivity
  have ae := (setIntegral_eq_zero_iff_of_nonneg_ae nn hd).mp zero
  intro z hz
  have val := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset (show O ⊆ R by rw [← hcl]; exact subset_closure) ae)
    (isOpen_Ioo.prod isOpen_Ioo) cd.continuousOn continuousOn_const hz
  have e : E z = 0 := (eq hz).symm.trans val
  unfold E at e
  refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg (dx (dx H) z),sq_nonneg (dy (dy H) z),
    sq_nonneg (dx (dy H) z)]
