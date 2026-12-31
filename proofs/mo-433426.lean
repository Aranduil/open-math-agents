import OMAStatements.S_mo_433426
import Mathlib

/-! One theorem `S` replaces the five separate symmetry proofs: `k exp(i(ω·x - |ω|² t)) Ψ(a x - b - 2t a ω, l² t)` solves the equation whenever `a`
scales the Laplacian by `l²` and `‖k‖^σ = l²`. Phase, translation, rotation, Galilean boost and scaling are its special cases. `N` rewrites the
equation with `fderiv` on space-time and `W` is the only derivative rule, used twice for the second derivatives. `Q` does the same for the dark
soliton, whose first and second derivatives have the same shape. -/

open OMA.S_mo_433426 Complex Function Finset

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

abbrev P (d : ℕ) := Fin d → ℝ

abbrev δ (j : Fin d) : P d := Pi.single j 1

theorem U {F : E → ℂ} (h : ContDiff ℝ 2 F) : Differentiable ℝ F ∧ Differentiable ℝ (fderiv ℝ F) := ⟨h.differentiable two_ne_zero, (h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero⟩

theorem D {F : E × ℝ → ℂ} (h : Differentiable ℝ F) (x s) : HasDerivAt (fun s ↦ F (x, s)) (fderiv ℝ F (x, s) (0, 1)) s := (h (x, s)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s x).prodMk (hasDerivAt_id' s))

theorem W {F : E → ℂ} (h : Differentiable ℝ F) (k) (φ : E →L[ℝ] ℂ) (M : E →L[ℝ] E) (c p w : E) : fderiv ℝ (fun p ↦ k * cexp (I * φ p) * F (M p - c)) p w = k * cexp (I * φ p) * (I * φ w * F (M p - c) + fderiv ℝ F (M p - c) (M w)) := by
  have := (((φ.hasFDerivAt.const_mul I).cexp.const_mul k).mul ((h (M p - c)).hasFDerivAt.comp p (M.hasFDerivAt.sub_const c))).fderiv
  refine (congr($this w)).trans ?_
  simp
  ring

theorem N {σ} {F : P d × ℝ → ℂ} (h : ContDiff ℝ 2 F) : solvesNLS σ (curry F) ↔ ∀ p, I * fderiv ℝ F p (0, 1) = -∑ j, fderiv ℝ (fun q ↦ fderiv ℝ F q (δ j, 0)) p (δ j, 0) + (‖F p‖ ^ σ : ℝ) * F p := by
  have ⟨a, b⟩ := U h
  have S {G : P d × ℝ → ℂ} (h : Differentiable ℝ G) j t : pderivC j (fun y ↦ G (y, t)) = fun x ↦ fderiv ℝ G (x, t) (δ j, 0) := by
    ext x
    simpa [pderivC, comp_def] using ((h (update x j (x j), t)).hasFDerivAt.comp_hasDerivAt (x j) ((hasDerivAt_update x j (x j)).prodMk (hasDerivAt_const _ t))).deriv
  simp [solvesNLS, laplC, (D a _ _).deriv, S a, fun j ↦ S (b.clm_apply (differentiable_const (δ j, 0))) j]

theorem T (L : P d →L[ℝ] ℂ) (u) : L u = ∑ i, u i * L (δ i) := by
  have t := map_sum L (fun j ↦ u j • δ j) univ
  simp only [map_smul] at t
  simpa [← Pi.single_smul, univ_sum_single] using t

theorem S {σ} {F : P d × ℝ → ℂ} {Φ} (h : ContDiff ℝ 2 F) (H : solvesNLS σ (curry F)) (a : P d →L[ℝ] P d) (l : ℝ) (A : ∀ B : P d →L[ℝ] P d →L[ℝ] ℂ, ∑ j, B (a (δ j)) (a (δ j)) = l ^ 2 * ∑ j, B (δ j) (δ j)) (ω b) (k : ℂ) (K : ‖k‖ ^ σ = l ^ 2) (q : ∀ x t, Φ x t = k * cexp (I * ((∑ j, ω j * x j) - (∑ j, ω j ^ 2) * t : ℝ)) * F (a x - b - (2 * t) • a ω, l ^ 2 * t)) : solvesNLS σ Φ := by
  let φ : P d × ℝ →L[ℝ] ℂ := ofRealCLM ∘L ((∑ j, ω j • .proj j) ∘L .fst ℝ _ _ - (∑ j, ω j ^ 2) • .snd ℝ _ _)
  let M : P d × ℝ →L[ℝ] P d × ℝ := .prod (a ∘L .fst ℝ _ _ - .smulRight (.snd ℝ _ _) ((2 : ℝ) • a ω)) (l ^ 2 • .snd ℝ _ _)
  have e : Φ = curry fun p ↦ k * cexp (I * φ p) * F (M p - (b, 0)) := by
    ext x t
    simp [q, φ, M, smul_smul, mul_comm t, sub_right_comm]
  have ⟨u, v⟩ := U h
  rw [e, N (by fun_prop)]
  intro p
  have := (N h).1 H (M p - (b, 0))
  have w w := W (F := fun r ↦ I * φ w * F r + fderiv ℝ F r (M w)) (by fun_prop) k φ M (b, 0) p w
  simp only [W u, w]
  generalize M p - (b, 0) = r at *
  simp (disch := fun_prop) [fderiv_clm_apply, fderiv_fun_add, fderiv_const_mul, show ‖cexp (I * φ p)‖ = 1 by simp [norm_exp, φ, ← ofReal_pow], Real.mul_rpow (norm_nonneg k) (norm_nonneg _), K] at this ⊢
  generalize k * cexp (I * φ p) = X
  have A := A ((fderiv ℝ (fderiv ℝ F) r).bilinearComp (.inl ℝ _ ℝ) (.inl ℝ _ ℝ))
  have t := T (fderiv ℝ F r ∘L .inl ℝ _ ℝ ∘L a) ω
  have s (w f d b : ℂ) : X * (I * w * (I * w * f + d) + (I * w * d + b)) = X * (-(f * w ^ 2) + 2 * I * (w * d) + b) := by linear_combination X * w ^ 2 * f * I_sq
  simp at A t
  simp only [show φ (0, 1) = -∑ j, (ω j : ℂ) ^ 2 by simp [φ], fun j ↦ show φ (δ j, 0) = ω j by simp [φ, Pi.single_apply], show M (0, 1) = l ^ 2 • (0, 1) - (2 : ℝ) • (a ω, 0) by simp [M], fun j ↦ show M (δ j, 0) = (a (δ j), 0) by simp [M], map_sub, map_smul, real_smul, t, s, ← mul_sum, sum_add_distrib, sum_neg_distrib]
  push_cast
  linear_combination X * l ^ 2 * this + X * A - X * F r * (∑ j, (ω j : ℂ) ^ 2) * I_sq

theorem Q {f y : ℝ → ℝ} {p r x} (F : HasDerivAt f p x) (G : HasDerivAt y ((1 - y x ^ 2) * r) x) (α β : ℂ) : HasDerivAt (fun x ↦ cexp (I * f x) * (α * y x + (1 - y x ^ 2) * β)) (cexp (I * f x) * (I * p * (α * y x + (1 - y x ^ 2) * β) + (α - 2 * β * y x) * (1 - y x ^ 2) * r)) x := by
  refine ((F.ofReal_comp.const_mul I).cexp.mul ((G.ofReal_comp.const_mul α).add (((G.ofReal_comp.pow 2).const_sub 1).mul_const β))).congr_deriv ?_
  simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_433426.main := by
  refine ⟨fun d σ Ψ h H ↦ ⟨fun θ ↦ S h H (.id ℝ _) 1 (by simp) 0 0 (cexp (I * θ)) (by simp [norm_exp]) fun x t ↦ by simp,
    fun a ↦ S h H (.id ℝ _) 1 (by simp) 0 a 1 (by simp) fun x t ↦ by simp,
    fun R r ↦ S h H R.mulVecLin.toContinuousLinearMap 1 (fun B ↦ ?_) 0 0 1 (by simp) fun x t ↦ by simp,
    fun v ↦ S h H (.id ℝ _) 1 (by simp) v 0 1 (by simp) fun x t ↦ by simp; rfl,
    fun l s L ↦ S h H (l • .id ℝ _) l (by simp [mul_sum, sq, mul_assoc]) 0 0 (l ^ (2 / σ) : ℝ) ?_ fun x t ↦ by simp⟩,
    fun σ L V Ψ l h e b t ↦ ?_, fun θ a v x t ↦ ?_, ?_, fun V a b h ↦ ⟨1, one_ne_zero, fun e ↦ h (by simpa using congr($e b).symm)⟩, ?_⟩
  · have q (u : Fin d → ℝ) : B u u = ∑ i, ∑ k, (u i * u k : ℝ) * B (δ i) (δ k) := by
      rw [← B.flip_apply, T]
      simp [T (B _) u, mul_sum, mul_assoc]
    simp [q (R.col _)]
    rw [sum_comm]
    congr with i
    rw [sum_comm]
    have h k := congr((($(mul_eq_one_comm.1 r) i k : ℝ) : ℂ))
    simp [Matrix.mul_apply, Matrix.one_apply] at h
    simp [← sum_mul, h, apply_ite]
  · simp [abs_of_pos, Real.rpow_pos_of_pos L, ← Real.rpow_mul L.le, s]
  · have ⟨a, d⟩ := U h
    have c := d.continuous
    have := a.continuous
    have X x s : HasDerivAt (fun x ↦ Ψ x s) (fderiv ℝ (uncurry Ψ) (x, s) (1, 0)) x := (a (x, s)).hasFDerivAt.comp_hasDerivAt (f := (·, s)) x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x s))
    have g : Continuous fun p : ℝ × ℝ ↦ 2 * inner ℝ (uncurry Ψ (p.2, p.1)) (fderiv ℝ (uncurry Ψ) (p.2, p.1) (0, 1)) := by fun_prop
    have m s : Continuous fun x ↦ ‖Ψ x s‖ ^ 2 := by fun_prop
    have ⟨K, k⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := Set.Icc (t - 1) (t + 1) ×ˢ Set.Icc 0 L) g.continuousOn
    have j := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s x ↦ ‖Ψ x s‖ ^ 2) (Icc_mem_nhds (sub_one_lt t) (lt_add_one t)) (.of_forall fun s ↦ (m s).aestronglyMeasurable) ((m t).intervalIntegrable (μ := MeasureTheory.volume) 0 L) (g.comp (.prodMk_right t)).aestronglyMeasurable (.of_forall fun x h s q ↦ k (s, x) ⟨q, by grind [Set.uIoc_of_le]⟩) intervalIntegrable_const (.of_forall fun x h s q ↦ (D a x s).norm_sq)).2
    have G x := ((X x t).inner ℝ ((DifferentiableAt.hasDerivAt (by fun_prop : DifferentiableAt ℝ (fun x ↦ fderiv ℝ (uncurry Ψ) (x, t) (1, 0)) x)).const_mul I)).const_mul 2
    rw [j.deriv]
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (G x).congr_deriv ?_) ((g.comp (.prodMk_right t)).intervalIntegrable _ _)).trans ?_
    · have := e x t
      simp only [(X _ _).deriv, show deriv (Ψ x) t = _ from (D a x t).deriv, Complex.ext_iff] at this
      simp [Complex.inner] at *
      grind
    simp [← (X _ _).deriv, b t]
  · have y u : HasDerivAt Real.tanh (1 - Real.tanh u ^ 2) u := by
      rw [funext Real.tanh_eq_sinh_div_cosh]
      apply ((Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne').congr_deriv
      field_simp
    have f x := ((((hasDerivAt_id' x).sub_const a).const_mul v).const_add θ).sub_const ((v ^ 2 + 1) * t)
    have g x := (y _).comp x ((((hasDerivAt_id' x).sub_const a).sub_const (2 * v * t)).div_const √2)
    have A := (Q ((hasDerivAt_const_mul (v ^ 2 + 1)).const_sub (θ + v * (x - a))) ((y _).comp t (((hasDerivAt_const_mul (2 * v)).const_sub (x - a)).div_const √2)) 1 0).deriv
    have B x := (Q (f x) (g x) 1 0).deriv
    have C := (Q (f x) (g x) (I * v) (√2 : ℝ)⁻¹).deriv
    have r : (√2 : ℂ)⁻¹ ^ 2 = 1 / 2 := by norm_cast; simp
    have N : ‖darkSoliton1D θ a v x t‖ ^ 2 = Real.tanh ((x - a - 2 * v * t) / √2) ^ 2 := by
      rw [darkSoliton1D, norm_mul, mul_comm I, norm_exp_ofReal_mul_I]
      simp [-ofReal_tanh]
    rw [N]
    simp at A B C
    simp [darkSoliton1D, A, B, C]
    generalize cexp _ = e, tanh _ = T
    linear_combination -T * e * I_sq - 2 * T * (1 - T ^ 2) * e * r
  · have : cexp (I * (Real.pi / 2)) = I := by simp [mul_comm I]
    simp [this, div_neg, log_neg_one, Real.pi_ne_zero]
  · intro V R
    rw [show R = !![0, -1; 1, 0] from rfl]
    exact ⟨by simp [← Matrix.ext_iff, Fin.forall_fin_two, Matrix.mul_apply], by simp, fun h ↦ by simpa [V] using congr($h ![1, 0])⟩
