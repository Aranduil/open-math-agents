import OMAReductions.R_overcharged_atoms_have_no_bound_state_R1_H3_R1

-- Step overcharged-atoms-have-no-bound-state.R1.H3.R1.H2
-- Credit: @sashaMSU
-- Source: the smoothed pair kernel and Legendre coefficients are from
-- @PythonProgrammer77, reductions/overcharged-atoms-have-no-bound-state.R1.H3.R1.lean.
-- Background: Lenzmann and Lewin, arXiv:1207.6898, Section 4.2.
-- Credit: @Qwert-ly

noncomputable section
open OMA.S_overcharged_atoms_have_no_bound_state
open scoped RealInnerProductSpace ContDiff
open Finset Filter Topology MeasureTheory

namespace LLKernel

-- Simultaneous recurrence for a Legendre polynomial and its derivative.
private def leg : ℕ → ℝ → ℝ × ℝ
  | 0, _ => (1, 0)
  | n+1, t =>
    let p := leg n t
    (t*p.1 - (1-t^2)*p.2/(n+1 : ℝ), (n+1 : ℝ)*p.1 + t*p.2)

private def P (n : ℕ) (t : ℝ) := (leg n t).1
private def D (n : ℕ) (t : ℝ) := (leg n t).2

private lemma ps (n : ℕ) (t : ℝ) :
    P (n+1) t = t*P n t - (1-t^2)*D n t/(n+1 : ℝ) := by
  simp [P, D, leg]

private lemma ds (n : ℕ) (t : ℝ) :
    D (n+1) t = (n+1 : ℝ)*P n t + t*D n t := by
  simp [P, D, leg]

private lemma pone (n : ℕ) : P n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ps, ih]

private lemma recP (n : ℕ) (t : ℝ) :
    (n+2 : ℝ)*P (n+2) t =
    (2*n+3 : ℝ)*t*P (n+1) t - (n+1 : ℝ)*P n t := by
  rw [ps (n+1), ds, ps]
  push_cast
  field_simp
  ring

private lemma ode (n : ℕ) (t : ℝ) :
    HasDerivAt (P n) (D n t) t ∧
    ∃ d, HasDerivAt (D n) d t ∧ (1-t^2)*d = 2*t*D n t - n*(n+1 : ℝ)*P n t := by
  induction n with
  | zero =>
    refine ⟨hasDerivAt_const _ _, 0, hasDerivAt_const _ _, ?_⟩
    simp [P, D, leg]
  | succ n ih =>
    obtain ⟨hp, d, hd, he⟩ := ih
    have ht := hasDerivAt_id' t
    constructor
    · rw [show P (n+1) = _ from funext (ps n), ds]
      convert! (ht.mul hp).sub ((((hasDerivAt_const t (1:ℝ)).sub
        (ht.pow 2)).mul hd).div_const (n+1 : ℝ)) using 1
      norm_num
      field_simp
      linear_combination he
    · rw [show D (n+1) = _ from funext (ds n)]
      refine ⟨_, (hp.const_mul (n+1 : ℝ)).add (ht.mul hd), ?_⟩
      rw [ps]
      push_cast
      field_simp
      linear_combination t * he

-- Differentiate along a unit sphere, keeping the features smooth on the ambient space.
private def tanV (x e : E3) := e - ⟪x,e⟫ • x

private lemma arc {x : E3} (hx : ‖x‖ = 1) (e : E3) :
    ∃ g : ℝ → E3, g 0 = x ∧ (∀ h, ‖g h‖ = 1) ∧ HasDerivAt g (tanV x e) 0 := by
  let v := tanV x e
  have hv : ⟪x,v⟫ = 0 := by
    simp [v, tanV, inner_sub_right, real_inner_smul_right, hx]
  let b := fun h : ℝ => 1 + h^2*‖v‖^2
  have hb (h : ℝ) : 0 < b h := by unfold b; positivity
  have h0 : b 0 = 1 := by simp [b]
  refine ⟨fun h => (Real.sqrt (b h))⁻¹ • (x + h • v), by simp [h0], ?_, ?_⟩
  · intro h
    have hh : ‖x + h • v‖ = Real.sqrt (b h) := by
      rw [← Real.sqrt_sq (norm_nonneg (x + h • v)), norm_add_sq_real,
        real_inner_smul_right, hv, hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      simp [b]
    rw [norm_smul, hh, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hb h)).ne']
  · have db : HasDerivAt b 0 0 := by
      simpa [b] using ((((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (‖v‖^2)).const_add 1)
    have hh := ((db.sqrt (hb 0).ne').inv (Real.sqrt_pos.mpr (hb 0)).ne').smul
      (((hasDerivAt_id' (0:ℝ)).smul (hasDerivAt_const _ v)).const_add x)
    simp [h0] at hh
    exact hh

private def raise (c : ℝ) (e : E3) (f : E3 → ℝ) (x : E3) :=
  c*⟪x,e⟫*f x - fderiv ℝ f x (tanV x e)

private lemma smoothRaise {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (e : E3) :
    ContDiff ℝ ∞ (raise c e f) := by
  unfold raise tanV
  exact ((contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).mul hf).sub
    ((hf.fderiv_right (by simp)).clm_apply
      (contDiff_const.sub ((contDiff_id.inner ℝ contDiff_const).smul contDiff_id)))

private lemma raiseSum {ι : Type} [Fintype ι] {f : ι → E3 → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (w : ι → ℝ) (c : ℝ) (e x : E3)
    (hx : ‖x‖ = 1) (F : E3 → ℝ) (d : ℝ)
    (hF : ∀ y, ‖y‖ = 1 → ∑ i, f i y * w i = F y)
    (hd : ∀ g : ℝ → E3, g 0 = x → HasDerivAt g (tanV x e) 0 →
      HasDerivAt (fun t => F (g t)) d 0) :
    ∑ i, raise c e (f i) x * w i = c*⟪x,e⟫*F x - d := by
  obtain ⟨g, hg, hu, hv⟩ := arc hx e
  have hh (i : ι) : HasDerivAt (fun t => f i (g t) * w i)
      (fderiv ℝ (f i) x (tanV x e) * w i) 0 :=
    (((hf i).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hv hg.symm).mul_const _
  have hs := HasDerivAt.fun_sum (u := univ) (fun i _ => hh i)
  simp_rw [hF _ (hu _)] at hs
  simp only [raise, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
  rw [hF _ hx, hs.unique (hd g hg hv)]


private lemma dotDer {x e : E3} {g : ℝ → E3} (hg : HasDerivAt g (tanV x e) 0)
    (y : E3) :
    HasDerivAt (fun h => ⟪g h,y⟫) (⟪y,e⟫ - ⟪x,e⟫*⟪x,y⟫) 0 := by
  simpa [tanV, inner_sub_left, real_inner_smul_left, real_inner_comm e y]
    using hg.inner ℝ (hasDerivAt_const _ y)

section
variable {ι : Type} [Fintype ι] {f : ι → E3 → ℝ} {n : ℕ} {C : ℝ}
  (hf : ∀ i, ContDiff ℝ ∞ (f i))
  (hK : ∀ x y : E3, ‖x‖ = 1 → ‖y‖ = 1 → ∑ i, f i x * f i y = C * P n ⟪x,y⟫)
include hf hK

private lemma firstRaise (e x y : E3) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∑ i, raise (n+1 : ℝ) e (f i) x * f i y =
      C*(⟪x,e⟫*D (n+1) ⟪y,x⟫ - ⟪y,e⟫*D n ⟪y,x⟫) := by
  rw [raiseSum hf (fun i => f i y) _ _ _ hx (fun z => C * P n ⟪z,y⟫)
    (C*(D n ⟪x,y⟫ * (⟪y,e⟫ - ⟪x,e⟫*⟪x,y⟫))) (fun z hz => hK z y hz hy)]
  · rw [real_inner_comm y x, ds]
    ring
  · intro g hg hv
    exact ((ode n ⟪x,y⟫).1.comp_of_eq 0 (dotDer hv y) (by rw [hg])).const_mul _

private lemma secondRaise (e x y : E3) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : ‖e‖ = 1) {d b : ℝ} (hd : HasDerivAt (D n) d ⟪y,x⟫)
    (hb : HasDerivAt (D (n+1)) b ⟪y,x⟫) :
    let X := ⟪x,e⟫
    let Y := ⟪y,e⟫
    let t := ⟪y,x⟫
    ∑ i, raise (n+1 : ℝ) e (f i) y * raise (n+1 : ℝ) e (f i) x =
      C * (D n t + X*Y*((n+1 : ℝ)*D (n+1) t + t*b + d) -
        X*X*b - Y*Y*((n+2 : ℝ)*D n t + t*d)) := by
  intro X Y t
  rw [raiseSum hf (fun i => raise (n+1 : ℝ) e (f i) x) _ _ _ hy
    (fun z => C*(X*D (n+1) ⟪z,x⟫ - ⟪z,e⟫*D n ⟪z,x⟫))
    (C*(X*(b*(X-Y*t)) - ((1-Y*Y)*D n t + Y*(d*(X-Y*t)))))]
  · dsimp [X,Y,t]
    ring
  · intro z hz
    simpa only [mul_comm (f _ z)] using firstRaise hf hK e x z hx hz
  · intro g hg hv
    have hu := dotDer hv x
    have hw := dotDer hv e
    rw [real_inner_self_eq_norm_sq, he, one_pow] at hw
    have hu' : ⟪y,x⟫ = ⟪g 0,x⟫ := by rw [hg]
    have h := (((hb.comp_of_eq 0 hu hu').const_mul X).sub
      (hw.mul (hd.comp_of_eq 0 hu hu'))).const_mul C
    simp only [Function.comp_apply, hg] at h
    exact h
end

private lemma gramStep (n : ℕ) (t b d : ℝ)
    (hb : (1-t^2)*b = 2*t*D (n+1) t - (n+1 : ℝ)*(n+2 : ℝ)*P (n+1) t) :
    3*D n t + t*((n+1 : ℝ)*D (n+1) t + t*b + d) -
      b - ((n+2 : ℝ)*D n t + t*d) =
      ((n+1 : ℝ)*(2*n+1 : ℝ))*P (n+1) t := by
  have hh : t*D (n+1) t - D n t = (n+1 : ℝ)*P (n+1) t := by
    rw [ps, ds]
    field_simp
    ring
  linear_combination -hb + (n-1 : ℝ)*hh

private lemma gram (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → E3 → ℝ) (C : ℝ), 0 < C ∧
    (∀ i, ContDiff ℝ ∞ (f i)) ∧
    ∀ x y : E3, ‖x‖ = 1 → ‖y‖ = 1 → ∑ i, f i x * f i y = C * P n ⟪x,y⟫ := by
  induction n with
  | zero =>
    exact ⟨Unit, inferInstance, fun _ _ => 1, 1, by norm_num, fun _ => contDiff_const,
      by simp [P, leg]⟩
  | succ n ih =>
    obtain ⟨ι, inst, f, C, hc, hf, hk⟩ := ih
    let E := EuclideanSpace.basisFun (Fin 3) ℝ
    refine ⟨Fin 3 × ι, inferInstance, fun p => raise (n+1 : ℝ) (E p.1) (f p.2),
      C*((n+1 : ℝ)*(2*n+1 : ℝ)), by positivity, fun _ => smoothRaise (hf _) _ _, ?_⟩
    intro y x hy hx
    obtain ⟨d, hd, _⟩ := (ode n ⟪y,x⟫).2
    obtain ⟨b, hb, he⟩ := (ode (n+1) ⟪y,x⟫).2
    push_cast at he
    rw [show (n:ℝ)+1+1 = n+2 by ring] at he
    have dot (u v : E3) : ∑ k, ⟪u,E k⟫ * ⟪v,E k⟫ = ⟪v,u⟫ := by
      rw [real_inner_comm u v]
      simpa only [real_inner_comm v (E _)] using E.sum_inner_mul_inner u v
    rw [Fintype.sum_prod_type]
    simp only [fun k => secondRaise hf hk (E k) x y hx hy (E.orthonormal.1 k) hd hb,
      ← mul_sum, sum_sub_distrib, sum_add_distrib, ← sum_mul, dot,
      real_inner_self_eq_norm_sq, hx, hy, one_pow, one_mul, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [gramStep n _ b d he, ← mul_assoc C]


private lemma bound (x y : E3) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (n : ℕ) :
    |P n ⟪x,y⟫| ≤ 1 := by
  obtain ⟨ι, inst, f, C, hc, _, hk⟩ := gram n
  have xx := hk x x hx hx
  have yy := hk y y hy hy
  rw [real_inner_self_eq_norm_sq, hx, one_pow, pone, mul_one] at xx
  rw [real_inner_self_eq_norm_sq, hy, one_pow, pone, mul_one] at yy
  have h (r : ℝ) : 0 ≤ ∑ i, (f i x * f i x + r * (f i x * f i y) + f i y * f i y)
      ↔ 0 ≤ C + r * (C * P n ⟪x,y⟫) + C := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, xx, yy, hk x y hx hy]
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hc
    linarith only [(h 2).mp (sum_nonneg fun i _ => by nlinarith [sq_nonneg (f i x + f i y)])]
  · apply le_of_mul_le_mul_left _ hc
    linarith only [(h (-2)).mp (sum_nonneg fun i _ => by nlinarith [sq_nonneg (f i x - f i y)])]

-- The generating function is determined by a first order differential equation.
private def G (t z : ℝ) := ∑' n, P n t * z^n
private def H (t z : ℝ) := ∑' n : ℕ, (n+1 : ℝ)*P (n+1) t*z^n
private def Q (t z : ℝ) := 1 - 2*t*z + z^2

section
variable {t : ℝ} (ht : ∀ n, |P n t| ≤ 1)
include ht

omit ht in
private lemma major {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ => (n+1 : ℝ)*|r|^n) := by
  have h : ‖|r|‖ < 1 := by simpa using hr
  simpa [add_mul] using ((summable_pow_mul_geometric_of_norm_lt_one 1 h).add
    (summable_geometric_of_norm_lt_one h))

private lemma gb {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n => P n t * z^n) (G t z) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg _) hz) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_left (by positivity) (ht n)

private lemma hbound {r z : ℝ} (h : |z| ≤ |r|) (n : ℕ) :
    ‖(n+1 : ℝ)*P (n+1) t*z^n‖ ≤ (n+1 : ℝ)*|r|^n := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (n+1 : ℝ))]
  exact mul_le_mul (mul_le_of_le_one_right (by positivity) (ht _))
    (pow_le_pow_left₀ (abs_nonneg _) h n) (by positivity) (by positivity)

private lemma hb {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ => (n+1 : ℝ)*P (n+1) t*z^n) (H t z) :=
  (Summable.of_norm_bounded (major hz) (hbound ht (le_refl |z|))).hasSum


private lemma weighted {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ => (n:ℝ)*(P n t*z^n)) (z*H t z) := by
  rw [← hasSum_nat_add_iff' 1, sum_range_one]
  simp only [Nat.cast_zero, zero_mul, sub_zero]
  convert! (hb ht hz).mul_left z using 1
  ext n
  push_cast
  rw [pow_succ]
  ring

private lemma gh {z : ℝ} (hz : |z| < 1) :
    Q t z * H t z = (t-z)*G t z := by
  have h := (hb ht hz).sub ((gb ht hz).mul_left t)
  rw [← hasSum_nat_add_iff' 1, sum_range_one] at h
  have he := (((hb ht hz).mul_left (2*t)).sub
    ((weighted ht hz).add (gb ht hz))).mul_left z
  have hu : H t z - t*G t z = z*(2*t*H t z - (z*H t z + G t z)) := by
    apply HasSum.unique _ he
    have hp : P 1 t = t := by simp [P, leg]
    have hp0 : P 0 t = 1 := rfl
    simp only [hp, hp0, Nat.cast_zero, zero_add, one_mul,
      pow_zero, mul_one, sub_self, sub_zero] at h
    convert! h using 1
    ext n
    push_cast
    rw [pow_succ]
    linear_combination -z*z^n * recP n t
  unfold Q
  linarith only [hu]

private lemma dg {z : ℝ} (hz : |z| < 1) :
    HasDerivAt (G t) (H t z) z := by
  obtain ⟨r, hr, hr1⟩ := exists_between hz
  have rp : 0 < r := (abs_nonneg _).trans_lt hr
  have hy : z ∈ Set.Ioo (-r) r := abs_lt.mp hr
  let f := fun (n : ℕ) (x : ℝ) => P (n+1) t*x^(n+1)
  let d := fun (n : ℕ) (x : ℝ) => (n+1 : ℝ)*P (n+1) t*x^n
  have hd (n : ℕ) (x : ℝ) : HasDerivAt (f n) (d n x) x := by
    unfold f d
    convert! ((hasDerivAt_id' x).pow (n+1)).const_mul (P (n+1) t) using 1
    simp
    ring
  have hh := hasDerivAt_tsum_of_isPreconnected (g := f) (g' := d)
    (major (r := r) (by rwa [abs_of_pos rp])) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => hd n y) (fun n y h => hbound ht
      (by rw [abs_of_pos rp]; exact (abs_lt.mpr h).le) n)
    hy ((summable_nat_add_iff 1).mpr (gb ht hz).summable) hy
  refine (hh.add_const (P 0 t)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_lt (continuous_abs) (continuous_const (y := (1:ℝ))) |>.mem_nhds hz]
    with x hx
  have hs := (gb ht (show |x| < 1 from hx)).summable.sum_add_tsum_nat_add 1
  rw [sum_range_one, pow_zero, mul_one, add_comm] at hs
  exact hs.symm

private lemma qpos {z : ℝ} (hz : |z| < 1) : 0 < Q t z := by
  have h : |t| ≤ 1 := by simpa [P, leg] using ht 1
  have e : t*z ≤ |z| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h)
  unfold Q
  nlinarith [sq_abs z, sq_pos_of_pos (sub_pos.mpr hz)]

private lemma gen {z : ℝ} (hz : |z| < 1) :
    G t z * Real.sqrt (Q t z) = 1 := by
  let F := fun x => G t x * Real.sqrt (Q t x)
  have hd (x : ℝ) (hx : x ∈ Set.Ioo (-1:ℝ) 1) : HasDerivAt F 0 x := by
    have h : |x| < 1 := abs_lt.mpr hx
    have hq : HasDerivAt (Q t) (2*(x-t)) x := by
      unfold Q
      convert! (((hasDerivAt_id' x).const_mul (2*t)).const_sub 1).add
        ((hasDerivAt_id' x).pow 2) using 1
      norm_num
      ring
    have hp := qpos ht h
    have hr := Real.sqrt_pos.mpr hp
    convert! (dg ht h).mul (hq.sqrt hp.ne') using 1
    symm
    field_simp
    linear_combination H t x * Real.sq_sqrt hp.le + gh ht h
  have h0 : F 0 = 1 := by
    have e : G t 0 = P 0 t * (0:ℝ)^0 :=
      tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])
    simp [F, e, Q, P, leg]
  exact (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) (abs_lt.mp hz) (by constructor <;> norm_num)).trans h0
end


-- In the radial integral the variable is the reciprocal of the cutoff radius.
private def U (r s : ℝ) := min r s / max r s
private def W (n : ℕ) (u : ℝ) := u^n * ((n+1 : ℝ) - n*u)
private def A (n : ℕ) := 2*(n+1 : ℝ)*(n+2 : ℝ)*(2*n+3 : ℝ)
private def phi (n : ℕ) (r t : ℝ) :=
  if t ∈ Set.Ioc 0 r⁻¹ then r^(n+1)*t^n*(1-r*t) else 0

private def poly (n : ℕ) (r s t : ℝ) :=
  (r*s)^(n+1)*(t^(n+n+1) - (r+s)*t^(n+n+2) + r*s*t^(n+n+3))

private lemma prodPhi (n : ℕ) (r s : ℝ) :
    (fun t => t*phi n r t*phi n s t) =
    (Set.Ioc 0 (min r⁻¹ s⁻¹)).indicator (poly n r s) := by
  ext t
  simp only [phi, Set.indicator, Set.mem_Ioc, le_min_iff, poly, pow_add, mul_pow]
  split_ifs <;> first | ring1 | grind

private lemma intPhi (n : ℕ) (r s : ℝ) :
    Integrable (fun t => t*phi n r t*phi n s t) := by
  rw [prodPhi]
  exact (integrable_indicator_iff measurableSet_Ioc).mpr
    ((show Continuous (poly n r s) by unfold poly; fun_prop).integrableOn_Ioc)

private lemma evalPoly (n : ℕ) (r b : ℝ) :
    (∫ t in (0:ℝ)..b, poly n r b⁻¹ t) =
      (r*b⁻¹)^(n+1)*(b^(n+n+2)/(2*n+2 : ℝ) -
      (r+b⁻¹)*(b^(n+n+3)/(2*n+3 : ℝ)) +
      r*b⁻¹*(b^(n+n+4)/(2*n+4 : ℝ))) := by
  unfold poly
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
    intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  · simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, zero_pow (Nat.succ_ne_zero _), sub_zero]
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma evalA (n : ℕ) (r s : ℝ) (hs : 0 < s) :
    A n * ((r*s)^(n+1)*((s⁻¹)^(n+n+2)/(2*n+2 : ℝ) -
      (r+s)*((s⁻¹)^(n+n+3)/(2*n+3 : ℝ)) +
      r*s*((s⁻¹)^(n+n+4)/(2*n+4 : ℝ)))) = W (n+1) (r/s) := by
  unfold A W
  push_cast
  simp only [div_pow, mul_pow, inv_pow, pow_add, pow_one]
  field_simp
  ring

private lemma radOrd (n : ℕ) {r s : ℝ} (hr : 0 ≤ r) (hle : r ≤ s) :
    A n * (∫ t, t*phi n r t*phi n s t) = W (n+1) (U r s) := by
  unfold U
  rw [min_eq_left hle, max_eq_right hle]
  rcases hr.eq_or_lt with h | h
  · subst r
    simp [phi, W]
  have hs := h.trans_le hle
  rw [prodPhi, integral_indicator measurableSet_Ioc,
      min_eq_right ((inv_le_inv₀ hs h).mpr hle)]
  rw [← intervalIntegral.integral_of_le (inv_nonneg.mpr hs.le)]
  have e := evalPoly n r s⁻¹
  rw [inv_inv] at e
  rw [e]
  exact evalA n r s hs


private lemma radial (n : ℕ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    W (n+1) (U r s) = A n * (∫ t, t*phi n r t*phi n s t) := by
  rcases le_total r s with h|h
  · exact (radOrd n hr h).symm
  · rw [show U r s = U s r by unfold U; rw [min_comm, max_comm], ← radOrd n hs h]
    simp_rw [mul_right_comm _ (phi n s _) (phi n r _)]

private lemma radPos {N : ℕ} (n : ℕ) (r w : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i) :
    0 ≤ ∑ i, ∑ j, W (n+1) (U (r i) (r j)) * (w i * w j) := by
  let f := fun i j (t : ℝ) => t*phi n (r i) t*phi n (r j) t * (w i * w j)
  have hf (i j) : Integrable (f i j) :=
    (intPhi n (r i) (r j)).mul_const _
  have eq (i j) : W (n+1) (U (r i) (r j)) * (w i * w j) = A n * ∫ t, f i j t := by
    unfold f
    rw [radial n (hr i) (hr j), integral_mul_const, mul_assoc]
  simp_rw [eq, ← mul_sum]
  apply mul_nonneg (by unfold A; positivity)
  simp_rw [← integral_finsetSum univ (fun j _ => hf _ j)]
  rw [← integral_finsetSum _ (f := fun i t => ∑ j, f i j t)
    (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  apply integral_nonneg
  intro t
  change 0 ≤ ∑ i, ∑ j, f i j t
  by_cases h : 0 ≤ t
  · have he : ∑ i, ∑ j, f i j t = t * (∑ i, phi n (r i) t * w i)^2 := by
      rw [sq, sum_mul, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun j _ => by unfold f; ring
    rw [he]
    positivity
  · simp [f, phi, Set.mem_Ioc, not_lt.mpr (le_of_not_ge h)]

private def dir (x : E3) : E3 :=
  if x = 0 then EuclideanSpace.basisFun (Fin 3) ℝ 0 else ‖x‖⁻¹ • x

private lemma unitD (x : E3) : ‖dir x‖ = 1 := by
  unfold dir
  split_ifs with h
  · exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 _
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

private lemma scaleD (x : E3) : ‖x‖ • dir x = x := by
  by_cases h : x = 0
  · simp [h]
  · simp [dir, h, smul_smul, norm_ne_zero_iff.mpr h]

private def coeff (a : ℝ) (x y : E3) (n : ℕ) :=
  2*a*(a^2)^n * (W n (U ‖x‖ ‖y‖) * P n ⟪dir x,dir y⟫)

private lemma positiveCoeff {N : ℕ} (a : ℝ) (ha : 0 < a) (x : Fin N → E3) (n : ℕ) :
    0 ≤ ∑ i, ∑ j, coeff a (x i) (x j) (n+1) := by
  obtain ⟨ι, inst, f, C, hc, _, hk⟩ := gram (n+1)
  simp only [coeff, ← mul_sum]
  apply mul_nonneg (by positivity)
  apply nonneg_of_mul_nonneg_left _ hc
  simp only [sum_mul, mul_assoc]
  have he (i j) : P (n+1) ⟪dir (x i),dir (x j)⟫ * C =
      ∑ k, f k (dir (x i)) * f k (dir (x j)) := by
    rw [hk _ _ (unitD _) (unitD _), mul_comm]
  simp_rw [he, mul_sum]
  rw [show (∑ i, ∑ j, ∑ k, W (n+1) (U ‖x i‖ ‖x j‖) *
    (f k (dir (x i)) * f k (dir (x j)))) =
    ∑ k, ∑ i, ∑ j, W (n+1) (U ‖x i‖ ‖x j‖) *
      (f k (dir (x i)) * f k (dir (x j))) from by
        rw [sum_comm (s := (univ : Finset ι))]
        exact sum_congr rfl fun _ _ => sum_comm]
  exact sum_nonneg fun k _ => radPos n (fun i => ‖x i‖)
    (fun i => f k (dir (x i))) (fun _ => norm_nonneg _)


private def K (a : ℝ) (x y : E3) :=
  let t := ⟪dir x,dir y⟫
  let u := U ‖x‖ ‖y‖
  let z := a^2*u
  2*a*(G t z + (1-u)*(z*H t z))

private lemma ratio (x y : E3) : 0 ≤ U ‖x‖ ‖y‖ ∧ U ‖x‖ ‖y‖ ≤ 1 := by
  unfold U
  exact ⟨by positivity, div_le_one_of_le₀ ((min_le_left ..).trans (le_max_left ..))
    (by positivity)⟩

private lemma damp {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (x y : E3) :
    |a^2*U ‖x‖ ‖y‖| < 1 := by
  obtain ⟨hu, hu1⟩ := ratio x y
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (sq_nonneg _) hu1).trans_lt (by nlinarith)

private lemma expansion {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (x y : E3) :
    HasSum (coeff a x y) (K a x y) := by
  have ht := bound _ _ (unitD x) (unitD y)
  have hz := damp ha ha1 x y
  convert! ((gb ht hz).add ((weighted ht hz).mul_left (1-U ‖x‖ ‖y‖))).mul_left (2*a) using 1
  ext n
  unfold coeff W
  rw [mul_pow (a^2)]
  ring

private lemma closed {t z : ℝ} (ht : ∀ n, |P n t| ≤ 1) (hz : |z| < 1)
    (u a : ℝ) :
    let d := Real.sqrt (Q t z)
    2*a*(G t z + (1-u)*(z*H t z)) =
      a*((1+u)/d + (1-u)*(1-z^2)/d^3) := by
  intro d
  have hd : 0 < d := Real.sqrt_pos.mpr (qpos ht hz)
  have he : d^2 = Q t z := Real.sq_sqrt (qpos ht hz).le
  have hg : G t z = 1/d := (eq_div_iff hd.ne').mpr (gen ht hz)
  have hh : H t z = ((t-z)*G t z)/d^2 := by
    rw [eq_div_iff (by positivity), he, mul_comm, gh ht hz]
  rw [hh, hg]
  field_simp
  unfold Q at he
  linear_combination a*(1-u)*he

private def pairK (a : ℝ) (x y : E3) :=
  let R := max ‖x‖ ‖y‖
  let r := min ‖x‖ ‖y‖
  let q := R/a-a*r
  let s := Real.sqrt (‖x-y‖^2-(R-r)^2+q^2)
  (R+r)/s + (R-r)*q*(R/a+a*r)/s^3

private lemma rescale {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (r t p : ℝ)
    (hp : p = R^2 - 2*(R*r*t) + r^2) :
    let u := r/R
    let z := a^2*u
    let d := Real.sqrt (Q t z)
    let q := R/a-a*r
    let s := Real.sqrt (p-(R-r)^2+q^2)
    a*((1+u)/d + (1-u)*(1-z^2)/d^3) =
      (R+r)/s + (R-r)*q*(R/a+a*r)/s^3 := by
  intro u z d q s
  have hs : s = R/a*d := by
    have h : p-(R-r)^2+q^2 = (R/a)^2*Q t z := by
      rw [hp]
      unfold q Q z u
      field_simp
      ring
    unfold s
    rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hs]
  by_cases hd : d = 0
  · simp [hd]
  unfold q z u
  field_simp
  ring

private lemma offDiag {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {x y : E3} (h : x ≠ y) :
    K a x y = pairK a x y := by
  have hR : 0 < max ‖x‖ ‖y‖ := by
    by_cases hx : x = 0
    · exact lt_max_of_lt_right (norm_pos_iff.mpr (fun hy => h (hx.trans hy.symm)))
    · exact lt_max_of_lt_left (norm_pos_iff.mpr hx)
  dsimp only [K, pairK]
  rw [closed (bound _ _ (unitD x) (unitD y)) (damp ha ha1 x y)]
  apply rescale ha hR
  have hi : ⟪x,y⟫ = ‖x‖*‖y‖*⟪dir x,dir y⟫ := by
    calc
      _ = ⟪‖x‖ • dir x, ‖y‖ • dir y⟫ := by rw [scaleD, scaleD]
      _ = _ := by rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [norm_sub_sq_real, hi]
  rcases le_total ‖x‖ ‖y‖ with hl|hl
  · rw [max_eq_right hl, min_eq_left hl]; ring
  · rw [max_eq_left hl, min_eq_right hl]


private lemma diag {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (x : E3) :
    K a x x ≤ 2*a/(1-a^2) := by
  have hp : 0 < 1-a^2 := by nlinarith
  have h := gen (bound _ _ (unitD x) (unitD x)) (damp ha ha1 x x)
  rw [real_inner_self_eq_norm_sq, unitD, one_pow] at h
  unfold K
  simp only [real_inner_self_eq_norm_sq, unitD, one_pow]
  by_cases hx : x = 0
  · have hu : U ‖x‖ ‖x‖ = 0 := by simp [hx,U]
    simp [hu, Q] at h
    simp only [hu, mul_zero, zero_mul, add_zero, h, mul_one]
    rw [le_div_iff₀ hp]
    nlinarith [mul_nonneg ha.le (sq_nonneg a)]
  · have hu : U ‖x‖ ‖x‖ = 1 := by simp [U, norm_ne_zero_iff.mpr hx]
    rw [hu, mul_one, show Q 1 (a^2) = (1-a^2)^2 by unfold Q; ring,
      Real.sqrt_sq hp.le] at h
    simp only [hu, mul_one, sub_self, zero_mul, add_zero]
    exact le_of_eq ((eq_div_iff hp.ne').mpr (by rw [mul_assoc, h, mul_one]))

private lemma lower {N : ℕ} {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (x : Fin N → E3) :
    2*a*(N:ℝ)^2 ≤ ∑ i, ∑ j, K a (x i) (x j) := by
  have h := hasSum_sum (s := univ) (fun i _ => hasSum_sum (s := univ)
    (fun j _ => expansion ha ha1 (x i) (x j)))
  rw [← hasSum_nat_add_iff' 1, sum_range_one] at h
  have he := sub_nonneg.mp (hasSum_le (fun n => positiveCoeff a ha x n) hasSum_zero h)
  simpa [coeff, W, P, leg, sq, mul_comm, mul_left_comm, mul_assoc] using he

private lemma upper {N : ℕ} {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (x : Fin N → E3)
    (hx : Function.Injective x) :
    (∑ i, ∑ j, K a (x i) (x j)) ≤
    2*(∑ i, ∑ j, if i < j then pairK a (x i) (x j) else 0) + N*(2*a/(1-a^2)) := by
  let f := fun i j => if i < j then pairK a (x i) (x j) else 0
  have he (i j) : K a (x i) (x j) ≤ f i j + f j i + if i = j then 2*a/(1-a^2) else 0 := by
    have hk : K a (x i) (x j) = K a (x j) (x i) := by
      dsimp only [K, U]
      rw [max_comm, min_comm, real_inner_comm]
    rcases lt_trichotomy i j with h|h|h
    · simp [f, h, not_lt.mpr h.le, h.ne, offDiag ha ha1 (hx.ne h.ne)]
    · subst j
      simpa [f] using diag ha ha1 (x i)
    · rw [hk]
      simp [f, h, not_lt.mpr h.le, h.ne', offDiag ha ha1 (hx.ne h.ne)]
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => he i j))).trans_eq ?_
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm (f := fun i j => f j i), ← two_mul]

end LLKernel

open LLKernel in
theorem OMA.solution : OMA.R_overcharged_atoms_have_no_bound_state_R1_H3_R1.H2 := by
  intro N x hx a ha ha1
  change a*N*(N - 1/(1-a^2)) ≤ ∑ i, ∑ j, if i < j then pairK a (x i) (x j) else 0
  have h := (lower ha ha1 x).trans (upper ha ha1 x hx)
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

