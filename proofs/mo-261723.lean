import OMAStatements.S_mo_261723

open OMA.S_mo_261723
open ContinuousLinearMap

theorem OMA.solution : type_of% @OMA.S_mo_261723.main := by
  intro E _ _ _ φ T p hφ h0 hT
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let F : ℝ × E → E := Function.uncurry φ
  let D := fderiv ℝ F
  let B := fderiv ℝ D (0,p)
  let i := ContinuousLinearMap.inr ℝ ℝ E
  let X : E → E := fun x => deriv (fun t => φ t x) 0
  let A : ℝ → E →L[ℝ] E := fun t => fderiv ℝ (φ t) p
  have hF : Differentiable ℝ F := hφ.differentiable (by decide)
  have hD : Differentiable ℝ D :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable_one
  have ht (x : E) : HasDerivAt (fun s : ℝ => (s,x)) (1,0) 0 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ x)
  have hφt (x : E) := (hF (0,x)).hasFDerivAt.comp_hasDerivAt 0 (ht x)
  let K := (B (1,0)).comp i
  have hA : HasDerivAt A K 0 := by
    have h := (hD (0,p)).hasFDerivAt.comp_hasDerivAt 0 (ht p)
    have e : A = fun t => (D (t,p)).comp i :=
      funext fun t => ((hF (t,p)).hasFDerivAt.comp p (hasFDerivAt_prodMk_right t p)).fderiv
    simpa [K,e] using h.clm_comp (hasDerivAt_const (0 : ℝ) i)
  have hXderiv : fderiv ℝ X p = K := by
    have h := ((hD (0,p)).hasFDerivAt.comp p (hasFDerivAt_prodMk_right 0 p)).clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) ((1,0) : ℝ × E) p)
    have e : X = (fun x => D (0,x) (1,0)) := funext fun x => (hφt x).deriv
    erw [e, h.fderiv]
    simp only [comp_zero, zero_add]
    ext v
    exact (show IsSymmSndFDerivAt ℝ F (0,p) from hφ.contDiffAt.isSymmSndFDerivAt (by simp)) (0,v) (1,0)
  have hA0 : A 0 = 1 := by
    change fderiv ℝ (φ 0) p = 1
    rw [h0, fderiv_id]
    rfl
  have hp0 : φ 0 p = p := by rw [h0]; rfl
  have hTp : HasDerivAt (fun t => T (φ t p)) (fderiv ℝ T p (X p)) 0 := by
    have h : HasDerivAt (fun t => φ t p) (X p) 0 := (hφt p).differentiableAt.hasDerivAt
    simpa [hp0,Function.comp_def] using
      (hT.differentiable_one (φ 0 p)).hasFDerivAt.comp_hasDerivAt 0 h
  have hinv : HasDerivAt (fun t => Ring.inverse (A t)) (-K) 0 := by
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (E →L[ℝ] E)ˣ)
    have h' : HasFDerivAt Ring.inverse
        (-mulLeftRight ℝ (E →L[ℝ] E) 1 1) (A 0) := by simpa [hA0] using h
    simpa [mulLeftRight_apply, Function.comp_def] using h'.comp_hasDerivAt 0 hA
  let L := -K * T p + fderiv ℝ T p (X p) + T p * K
  refine ⟨L, ?_, ?_⟩
  · change HasDerivAt (fun t => Ring.inverse (A t) * T (φ t p) * A t) L 0
    simpa [L, hA0, hp0, Ring.inverse_one, Function.comp_def, Pi.mul_apply] using
      (hinv.fun_mul hTp).fun_mul hA
  · intro Y hY
    change L (Y p) = VectorField.lieBracket ℝ X (fun x => T x (Y x)) p -
      T p (VectorField.lieBracket ℝ X Y p)
    rw [VectorField.lieBracket, VectorField.lieBracket, fderiv_clm_apply hT.differentiable_one.differentiableAt hY, hXderiv]
    simp [L, map_sub, mul_apply_eq_comp]
    abel
