import OMAStatements.S_mo_269113
import Mathlib

/-! Everything is read off Fréchet derivatives. `S` is the only second-order rule: the derivative of `Df(φ y)(ψ y)` is `Df(Dψ) + D²f(Dφ, ψ)`. With `ψ` a
column of `Dφ` it gives the Ito rule, with `ψ = Dφ · v` the Stratonovich square with no exchange of sums, and with a curve the circle formula.
`T` writes a linear map in coordinates, and in `X` one `simp` with a typed `sum_comm` puts all the sums of the Ito rule in the same order. -/

open Finset Function Real

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ}

abbrev P (d : ℕ) := Fin d → ℝ

abbrev δ (j : Fin d) : P d := Pi.single j 1

theorem U {f : E → F} (h : ContDiff ℝ 2 f) : Differentiable ℝ f ∧ Differentiable ℝ (fderiv ℝ f) := ⟨h.differentiable two_ne_zero, (h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero⟩

noncomputable def D (i : Fin d) (g : P d → ℝ) y := deriv (fun t ↦ g (update y i t)) (y i)

theorem A {g : P d → ℝ} (h : Differentiable ℝ g) i : D i g = fun y ↦ fderiv ℝ g y (δ i) := by
  ext y
  simpa [D, comp_def] using ((h (update y i (y i))).hasFDerivAt.comp_hasDerivAt (y i) (hasDerivAt_update y i (y i))).deriv

theorem T (L : P d →L[ℝ] F) (u) : L u = ∑ i, u i • L (δ i) := by
  have t := map_sum L (fun j ↦ u j • δ j) univ
  simp only [map_smul] at t
  simpa [← Pi.single_smul, univ_sum_single] using t

theorem C {f : E → P d} (h : Differentiable ℝ f) y w k : fderiv ℝ (fun y ↦ f y k) y w = fderiv ℝ f y w k := congr($((hasFDerivAt_pi'.1 (h y).hasFDerivAt k).fderiv) w)

theorem S {f : P d → ℝ} (h : ContDiff ℝ 2 f) {φ ψ : E → P d} (p : Differentiable ℝ φ) (q : Differentiable ℝ ψ) : Differentiable ℝ (fun y ↦ fderiv ℝ f (φ y) (ψ y)) ∧ ∀ x w, fderiv ℝ (fun y ↦ fderiv ℝ f (φ y) (ψ y)) x w = fderiv ℝ f (φ x) (fderiv ℝ ψ x w) + fderiv ℝ (fderiv ℝ f) (φ x) (fderiv ℝ φ x w) (ψ x) := by
  have t x := (((U h).2 (φ x)).hasFDerivAt.comp x (p x).hasFDerivAt).clm_apply (q x).hasFDerivAt
  exact ⟨fun x ↦ (t x).differentiableAt, fun x w ↦ congr($((t x).fderiv) w).trans (by simp)⟩

theorem B {f : P d → ℝ} (h : ContDiff ℝ 2 f) i j : D i (fun y ↦ fderiv ℝ f y (δ j)) = fun y ↦ fderiv ℝ (fderiv ℝ f) y (δ i) (δ j) := by
  have b := (U h).2
  ext y
  rw [A (b.clm_apply (differentiable_const _))]
  simp [fderiv_clm_apply, b y]

theorem Z {f : P d → ℝ} {φ : E → P d} (a : Differentiable ℝ f) (b : Differentiable ℝ φ) : Differentiable ℝ (fun y ↦ f (φ y)) ∧ ∀ y w, fderiv ℝ (fun y ↦ f (φ y)) y w = fderiv ℝ f (φ y) (fderiv ℝ φ y w) := ⟨a.comp b, fun y w ↦ congr($(((a _).hasFDerivAt.comp y (b y).hasFDerivAt).fderiv) w)⟩

theorem X {m n} (L : P m →L[ℝ] ℝ) (B : P m →L[ℝ] P m →L[ℝ] ℝ) (b : P n) (a : Fin n → P n) (p : Fin n → P m) (q : Fin n → Fin n → P m) : ∑ i, b i * L (p i) + 1 / 2 * ∑ i, ∑ j, a i j * (L (q i j) + B (p i) (p j)) = ∑ k, (∑ i, b i * p i k + 1 / 2 * ∑ i, ∑ j, a i j * q i j k) * L (δ k) + 1 / 2 * ∑ k, ∑ l, (∑ i, ∑ j, p i k * a i j * p j l) * B (δ k) (δ l) := by
  simp only [T L (p _), T L (q _ _), T B (p _), T (B _) (p _), ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, mul_sum, sum_mul, mul_add, add_mul, sum_add_distrib, sum_comm (γ := Fin m) (α := Fin n)]
  rw [← add_assoc]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> repeat' refine sum_congr rfl fun _ _ ↦ ?_
  all_goals ring

theorem OMA.solution : type_of% @OMA.S_mo_269113.main := by
  refine ⟨fun n m f φ b a x h p ↦ ?_, fun n m f φ v x h p q ↦ ?_, fun φ g b a x p q l k ↦ ?_, fun f t h ↦ ?_⟩
  · intro pd β α
    have p : ContDiff ℝ 2 φ := contDiff_pi.2 p
    have ⟨u, v⟩ := U h
    have ⟨q, c⟩ := U p
    have r j := c.clm_apply (differentiable_const (δ j))
    simp only [β, α, show @pd = @D from rfl, A (Z u q).1, (Z u q).2, A (S h q (r _)).1, (S h q (r _)).2, fun k ↦ A (differentiable_pi.1 q k), C q, fun j k ↦ A (differentiable_pi.1 (r j) k), C (r _), A u, B h]
    exact X ..
  · intro pd V w
    have p : ContDiff ℝ 2 φ := contDiff_pi.2 p
    have q : ContDiff ℝ 1 v := contDiff_pi.2 q
    have ⟨a, _⟩ := U h
    have ⟨b, c⟩ := U p
    have e {g : P n → ℝ} (h : Differentiable ℝ g) y : ∑ i, v y i * D i g y = fderiv ℝ g y (v y) := by simpa [A h] using (T (fderiv ℝ g y) (v y)).symm
    have r := c.clm_apply (q.differentiable one_ne_zero)
    simp only [V, w, show @pd = @D from rfl, e (Z a b).1, (Z a b).2, fun k ↦ e (differentiable_pi.1 b k), C b]
    simp only [e (S h b r).1, (S h b r).2, fun k ↦ e (differentiable_pi.1 r k), C r, A a, B h]
    rw [T (fderiv ℝ f _) (fderiv ℝ φ _ _), T (fderiv ℝ f _) (fderiv ℝ _ _ _), T (fderiv ℝ (fderiv ℝ f) _) (fderiv ℝ _ _ _)]
    simp [T (fderiv ℝ (fderiv ℝ f) _ _) (fderiv ℝ φ x _), mul_sum, mul_assoc]
  · intro G Γ Δ B A
    have a := p.differentiable two_ne_zero x
    have b := (p.deriv' (n := 1)).differentiable one_ne_zero x
    have : deriv G x = _ := (((q.differentiable one_ne_zero _).hasDerivAt.comp x a.hasDerivAt).mul (b.hasDerivAt.pow 2)).deriv
    simp [A, B, Γ, Δ, this, G]
    field_simp
    ring
  · intro φ pd
    have ⟨a, _⟩ := U h
    let ψ t := ![-sin t, cos t]
    have p t : HasDerivAt φ (ψ t) t := hasDerivAt_pi.2 fun i ↦ by fin_cases i <;> simp [φ, ψ, hasDerivAt_cos, hasDerivAt_sin]
    have q t : HasDerivAt ψ (-φ t) t := hasDerivAt_pi.2 fun i ↦ by fin_cases i <;> simp [φ, ψ, hasDerivAt_cos, (hasDerivAt_sin t).fun_neg]
    have r := (S h (fun t ↦ (p t).differentiableAt) fun t ↦ (q t).differentiableAt).2 t 1
    have s : deriv (fun t ↦ f (φ t)) = _ := funext fun t ↦ ((a _).hasFDerivAt.comp_hasDerivAt t (p t)).deriv
    simp only [fderiv_apply_one_eq_deriv, (p t).deriv, (q t).deriv] at r
    rw [s, r, T (fderiv ℝ f _) (-φ t), T (fderiv ℝ (fderiv ℝ f) _) (ψ t)]
    simp [show pd = D from rfl, B h, h.contDiffAt.isSymmSndFDerivAt (x := φ t) (by simp) (δ 1) (δ 0), A a, T (fderiv ℝ (fderiv ℝ f) _ _) (ψ t), φ, ψ]
    ring
