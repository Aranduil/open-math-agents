import OMAStatements.S_mo_206131
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
open OMA.S_mo_206131
namespace Work
abbrev P := Point 3
abbrev I := Index 3
def s (x : P) : ℝ := x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
noncomputable def f (c : ℝ) (x : P) : ℝ := Real.exp (c * s x)
noncomputable def g (c : ℝ) : MetricField 3 := fun x => Matrix.diagonal (fun _ => f c x)
def z (c : ℝ) (i : I) := if i = 0 then 0 else c
def b (c : ℝ) (i : I) (x : P) := z c i * x i
def d (i j : I) : ℝ := if i = j then 1 else 0
lemma cdf (c : ℝ) (i : I) (x : P) : coordinateDeriv i (f c) x = 2 * b c i x * f c x := by
  have he (j : I) := hasFDerivAt_apply (𝕜 := ℝ) j x
  have h := (((((he 1).pow 2).add ((he 2).pow 2)).add ((he 3).pow 2)).const_mul c).exp
  unfold coordinateDeriv
  rw [show fderiv ℝ (f c) x = _ from h.fderiv]
  fin_cases i <;> simp [b, z, f, s] <;> ring
lemma cdg (c : ℝ) (i j m : I) (x : P) : coordinateDeriv i (fun y => g c y j m) x = 2*b c i x * f c x * d j m := by
  by_cases h : j = m
  · subst m; simpa [g, d] using cdf c i x
  · simp [coordinateDeriv, g, h, d]
def G (c : ℝ) (l i j : I) (x : P) := b c i x * d j l + b c j x * d i l - b c l x * d i j
lemma ch (c : ℝ) (l i j : I) : christoffel (g c) l i j = G c l i j := by
  funext x
  have hf : f c x ≠ 0 := (Real.exp_pos _).ne'
  have hi : (g c x)⁻¹ = Matrix.diagonal (fun _ => (f c x)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    simp [g, Matrix.diagonal_mul_diagonal, hf]
  simp [christoffel, hi, cdg, Matrix.diagonal_apply, ite_mul, Finset.sum_ite_eq, G]
  field_simp

def dg (c : ℝ) (m l i j : I) := z c i * d i m * d j l + z c j * d j m * d i l - z c l * d l m * d i j
lemma cdG (c : ℝ) (m l i j : I) (x : P) : coordinateDeriv m (G c l i j) x = dg c m l i j := by
  have he (a : I) := (hasFDerivAt_apply (𝕜 := ℝ) a x).const_mul (z c a)
  have H := (((he i).mul_const (d j l)).add ((he j).mul_const (d i l))).sub ((he l).mul_const (d i j))
  unfold coordinateDeriv
  rw [show fderiv ℝ (G c l i j) x = _ from H.fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  simp [dg, d, Pi.single_apply, eq_comm, mul_comm]
def R (c : ℝ) (l i j h : I) (x : P) := dg c i l j h - dg c j l i h + ∑ m, (G c l i m x * G c m j h x - G c l j m x * G c m i h x)
lemma curv (c : ℝ) (l h i j : I) (x : P) : curvature (g c) l h i j x = R c l i j h x := by simp [curvature, ch, cdG, R]
lemma sum4 (f : I → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by simp [Fin.sum_univ_succ]; ring
lemma ip (c : ℝ) (x u v : P) : OMA.S_mo_206131.inner (g c) x u v = f c x * (∑ i, u i * v i) := by
  simp [OMA.S_mo_206131.inner, g, Matrix.diagonal_apply, mul_ite, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
set_option maxHeartbeats 8000000 in
lemma poly (c : ℝ) (x u v : P) :
    let w := fun (i j : I) => u i*v j - u j*v i
    let e := fun (i j k : I) => b c i x * w j k - b c j x * w i k + b c k x * w i j
    (∑ l, (∑ i, ∑ j, ∑ h, u i * v j * v h * R c l i j h x) * u l) =
      - (c*((∑ i, u i*u i)*(∑ i, v i*v i) - (∑ i, u i*v i)^2) + c*((w 1 2)^2 + (w 1 3)^2 + (w 2 3)^2) + (e 0 1 2)^2 + (e 0 1 3)^2 + (e 0 2 3)^2 + (e 1 2 3)^2) := by
  dsimp only
  simp [sum4, R, dg, G, z, b, d]
  ring
lemma sec (c : ℝ) (hc : 1 < c) : SecAtMostNegOne (g c) {x | f c x < c} := by
  intro x hx u v
  change f c x < c at hx
  simp only [ip, curvatureVector, curv, poly]
  have hf : 0 < f c x := Real.exp_pos _
  have hc' : 0 ≤ c := by linarith
  have hg : 0 ≤ (∑ i, u i*u i)*(∑ i, v i*v i) - (∑ i, u i*v i)^2 := by
    apply sub_nonneg.mpr
    simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  calc
    _ ≤ f c x * (-(c*((∑ i, u i*u i)*(∑ i, v i*v i) - (∑ i, u i*v i)^2))) := by
      apply mul_le_mul_of_nonneg_left _ hf.le
      apply neg_le_neg
      simp only [add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    _ ≤ _ := by nlinarith only [mul_nonneg hf.le (mul_nonneg (sub_nonneg.mpr hx.le) hg)]
lemma ferm (c : ℝ) (hc : 1 < c) (S : Set ℝ) : FermiMetric (g c) {x | f c x < c} S := by
  have hf : ContDiff ℝ ⊤ (f c) := by unfold f s; fun_prop
  refine ⟨isOpen_lt hf.continuous continuous_const, ?_, ?_, ?_, sec c hc⟩
  · intro i j
    by_cases h : i=j <;> simp [g, h] <;> first | exact hf.contDiffOn | fun_prop
  · intro x hx
    constructor
    · intro i j; simp [g, Matrix.diagonal_apply, eq_comm]
    · intro u hu
      obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by by_contra! h; exact hu (funext h)
      rw [ip]
      apply mul_pos (Real.exp_pos _)
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
  · intro t _
    have ha : f c (axis t) = 1 := by simp [f, s, axis]
    refine ⟨show f c (axis t) < c by rwa [ha], ?_, ?_⟩
    · simp [g, ha]
    · intro i j l; rw [cdg]; by_cases h : i=0 <;> simp [b, z, axis, h]
lemma rad (c t : ℝ) : radialCurvature (g c) t = Matrix.diagonal (fun _ => -c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [radialCurvature, curv, R, G, dg, z, d, b, axis, Pi.single_apply]
noncomputable def J (p : ℝ) : JacobiField 3 := fun r t => Matrix.diagonal (fun _ => Real.sinh (p*(t-r))/p)
lemma jc (p : ℝ) (hp : 1 < p) (a b : ℝ) : IsNormalJacobi (g (p^2)) (Set.Ioo a b) (J p) := by
  have hp0 : p ≠ 0 := by linarith
  have hd (r t : ℝ) : HasDerivAt (fun t => Real.sinh (p*(t-r))/p) (Real.cosh (p*(t-r))) t := by
    simpa [hp0] using (((((hasDerivAt_id t).sub_const r).const_mul p).sinh).div_const p)
  have hd' (r t : ℝ) : HasDerivAt (fun t => Real.cosh (p*(t-r))) (p*Real.sinh (p*(t-r))) t := by
    simpa [mul_comm] using ((((hasDerivAt_id t).sub_const r).const_mul p).cosh)
  constructor
  · intro i j; by_cases h : i=j <;> simp [J, h, Real.sinh_eq] <;> fun_prop
  · intro r _
    refine ⟨by simp [J], ?_, ?_⟩
    · intro i j; by_cases h : i=j <;> simp [J, Matrix.one_apply, h, (hd r r).deriv]
    · intro t _ i j; rw [rad]
      by_cases h : i=j
      · subst j
        simp [J, fun t => (hd r t).deriv, (hd' r t).deriv]
        field_simp; ring
      · simp [J, h]
lemma can (p r t : ℝ) : candle (J p) r t = (Real.sinh (p*(t-r))/p)^3 := by simp [candle, J, Matrix.det_diagonal, div_pow]
def mix (e : ℝ → ℝ) : ℝ := e 3 - 3*e 1 + 3*e (-1) - e (-3)
lemma dmix (F : ℝ → ℝ → ℝ) (D : ℝ → ℝ) (x : ℝ) (h : ∀ m, HasDerivAt (F m) (D m) x) : HasDerivAt (fun y => mix (fun m => F m y)) (mix D) x := by
  exact (((h 3).sub ((h 1).const_mul 3)).add ((h (-1)).const_mul 3)).sub (h (-3))
noncomputable def E (m p r t : ℝ) := Real.exp ((m*p)*(t-r))
noncomputable def K (p r t : ℝ) := mix (fun m => E m p r t) / (8*p^3)
noncomputable def A (p : ℝ) := mix (fun m => (m*p-3)^2 * Real.exp ((m*p)*8))
lemma mixeq (p r t : ℝ) : (Real.sinh (p*(t-r))/p)^3 = K p r t := by
  let y := p*(t-r)
  have h3 : Real.exp (3*y) = Real.exp y ^ 3 := by simpa using Real.exp_nat_mul y 3
  have h3' : Real.exp (-3*y) = (Real.exp y ^ 3)⁻¹ := by rw [neg_mul, Real.exp_neg, h3]
  simp only [K, E, mix, mul_assoc]
  change (Real.sinh y / p)^3 = (Real.exp (3*y) - 3*Real.exp (1*y) + 3*Real.exp (-1*y) - Real.exp (-3*y))/(8*p^3)
  simp only [h3, h3', one_mul, neg_one_mul, Real.sinh_eq, Real.exp_neg]
  by_cases hp : p=0
  · simp [hp]
  · field_simp; ring
lemma kdiff (p : ℝ) : differentialExpression 3 (K p) 0 8 = A p / (8*p^3) := by
  have et (m r t : ℝ) : HasDerivAt (fun t => E m p r t) (m*p*E m p r t) t := by
    simpa [E, mul_comm] using ((((hasDerivAt_id t).sub_const r).const_mul (m*p)).exp)
  have er (m r t : ℝ) : HasDerivAt (fun r => E m p r t) (-(m*p)*E m p r t) r := by
    simpa [E, mul_comm] using (((((hasDerivAt_id r).const_sub t).const_mul (m*p))).exp)
  have kt (r t : ℝ) : deriv (K p r) t = mix (fun m => m*p*E m p r t) / (8*p^3) := ((dmix _ _ _ (fun m => et m r t)).div_const _).deriv
  have kr (r t : ℝ) : deriv (fun r => K p r t) r = mix (fun m => -(m*p)*E m p r t) / (8*p^3) := ((dmix _ _ _ (fun m => er m r t)).div_const _).deriv
  have krt (r t : ℝ) : deriv (fun r => mix (fun m => m*p*E m p r t)/(8*p^3)) r = mix (fun m => m*p * (-(m*p)*E m p r t)) / (8*p^3) := ((dmix _ _ _ (fun m => (er m r t).const_mul (m*p))).div_const _).deriv
  simp only [differentialExpression, kt, kr, krt]
  simp only [K, A, E, mix, sub_zero, Nat.cast_ofNat]
  ring
lemma bad : ¬ ∀ p : ℝ, 1 < p → p^3 * A 1 ≤ A p := by
  intro good
  let D := fun m : ℝ => (2*(m-3)*m + (m-3)^2*(m*8))*Real.exp (m*8)
  have hd (m : ℝ) : HasDerivAt (fun p : ℝ => (m*p-3)^2 * Real.exp ((m*p)*8)) (D m) 1 := by
    have h := (hasDerivAt_id (1:ℝ)).const_mul m
    have hh := (((h.sub_const 3).pow 2).mul ((h.mul_const 8).exp))
    apply hh.congr_deriv
    simp [D]; ring
  have H : HasDerivAt (fun p => A p - p^3 * A 1) (mix D - 3*A 1) 1 := by
    apply ((dmix _ _ _ hd).sub (((hasDerivAt_id (1:ℝ)).pow 3).mul_const (A 1))).congr_deriv
    norm_num
  have hn : 0 ≤ mix D - 3*A 1 := by
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp H).2
    filter_upwards [self_mem_nhdsWithin] with p hp
    change 1 < p at hp
    simp only [slope_def_field, one_pow, one_mul, sub_self, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (good _ hp)) (sub_nonneg.mpr hp.le)
  norm_num [mix, D, A] at hn
  have hx := Real.add_one_le_exp (4:ℝ)
  have hx' : Real.exp 8 = Real.exp 4 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
  have hlow : 25 ≤ Real.exp 8 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 5) (show 5 ≤ Real.exp 4 by linarith)]
  have hsmall : Real.exp (-24) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
  linarith [Real.exp_pos (-8)]
end Work
open Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206131.main) := by
  intro h
  apply bad
  intro p hp
  have hp' : 0 < p := by linarith
  have hc : 1 < p^2 := by nlinarith [sq_nonneg (p-1)]
  have hh := h 3 (by decide) 8 (-1) 9 (by norm_num) (by norm_num) (by norm_num) _ _ _ (ferm _ hc _) (jc p hp _ _) (by
    intro r _ t _ hrt
    rw [can]
    exact ne_of_gt (pow_pos (div_pos (Real.sinh_pos_iff.mpr (mul_pos hp' (sub_pos.mpr hrt))) hp') _))
  have H := hh.2 0 (by constructor <;> norm_num) 8 (by constructor <;> norm_num) (by norm_num)
  have hk : hyperbolic 3 = K 1 := by funext r t; simpa [hyperbolic] using mixeq 1 r t
  have hj : candle (J p) = K p := by funext r t; rw [can, mixeq]
  rw [hk, hj, kdiff, kdiff] at H
  norm_num at H
  have ht := (le_div_iff₀ (show 0 < 8*p^3 by positivity)).mp H
  linarith