import OMAStatements.S_mo_431080
import Mathlib

noncomputable section

noncomputable section

namespace MO431080Proof

open MeasureTheory Complex Filter Topology Set
open scoped Real

/-- The Kaiser-Carlitz probability density `π / (2 cosh²(π t))` on `ℝ`. -/
def rho (t : ℝ) : ℝ := Real.pi / (2 * Real.cosh (Real.pi * t) ^ 2)

lemma rho_pos (t : ℝ) : 0 < rho t := by
  unfold rho
  positivity

lemma rho_nonneg (t : ℝ) : 0 ≤ rho t := (rho_pos t).le

lemma rho_continuous : Continuous rho :=
  continuous_const.div (continuous_const.mul ((Real.continuous_cosh.comp
    (continuous_const.mul continuous_id)).pow 2)) fun _ => by positivity

lemma cosh_ge_half_exp_abs (u : ℝ) : Real.exp |u| / 2 ≤ Real.cosh u := by
  rw [Real.cosh_eq]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    have : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
    linarith
  · rw [abs_of_nonpos hu]
    have : 0 ≤ Real.exp u := (Real.exp_pos _).le
    linarith

lemma rho_le_exp (t : ℝ) : rho t ≤ 2 * Real.pi * Real.exp (-(2 * Real.pi) * |t|) := by
  unfold rho
  have h1 : Real.exp (Real.pi * |t|) / 2 ≤ Real.cosh (Real.pi * t) := by
    simpa [abs_mul, abs_of_pos Real.pi_pos] using cosh_ge_half_exp_abs (Real.pi * t)
  have hpos : 0 < Real.exp (Real.pi * |t|) / 2 := by positivity
  have hsq : (Real.exp (Real.pi * |t|) / 2) ^ 2 ≤ Real.cosh (Real.pi * t) ^ 2 :=
    pow_le_pow_left₀ hpos.le h1 2
  have hmul : 2 * (Real.exp (Real.pi * |t|) / 2) ^ 2 ≤ 2 * Real.cosh (Real.pi * t) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by norm_num)
  calc Real.pi / (2 * Real.cosh (Real.pi * t) ^ 2)
      ≤ Real.pi / (2 * (Real.exp (Real.pi * |t|) / 2) ^ 2) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hmul
    _ = 2 * Real.pi * (Real.exp (Real.pi * |t|) ^ 2)⁻¹ := by ring
    _ = 2 * Real.pi * Real.exp (-(2 * Real.pi) * |t|) := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]
        congr 2; ring

lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => Real.exp (-a * |t|)) := by
  have hIoi : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  have hpos : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Ioi 0) :=
    hIoi.congr_fun (fun t (ht : 0 < t) => by simp [abs_of_pos ht]) measurableSet_Ioi
  have hneg : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Iic 0) := by
    have hIci : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr hpos
    have : IntegrableOn (fun t : ℝ => Real.exp (-a * |-t|)) (Iic 0) := by
      simpa using hIci.comp_neg
    simpa [abs_neg] using this
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

lemma integrable_pow_exp_rho (N : ℕ) {c : ℝ} (hc : c < 2 * Real.pi) :
    Integrable (fun t : ℝ => (1 + |t|) ^ N * Real.exp (c * |t|) * rho t) := by
  set δ : ℝ := (2 * Real.pi - c) / 2 with hδ_def
  have hδ : 0 < δ := by linarith
  -- Bound (1 + |t|)^N ≤ K * exp(δ * |t|) using 1 + u ≤ exp u
  have hpow : ∀ t : ℝ, (1 + |t|) ^ N ≤
      ((max 1 ((N : ℝ) / δ)) ^ N * Real.exp N) * Real.exp (δ * |t|) := by
    intro t
    by_cases hN : N = 0
    · subst hN; simp; exact mul_nonneg hδ.le (abs_nonneg t)
    · have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have h1 : 1 + δ / N * |t| ≤ Real.exp (δ / N * |t|) := by
        linarith [Real.add_one_le_exp (δ / N * |t|)]
      have hM : (N : ℝ) / δ ≤ max 1 ((N : ℝ) / δ) := le_max_right _ _
      have hM1 : (1 : ℝ) ≤ max 1 ((N : ℝ) / δ) := le_max_left _ _
      have hstep : 1 + |t| ≤ max 1 ((N : ℝ) / δ) * Real.exp (1 + δ / N * |t|) := by
        have h2 : δ / N * |t| + 1 ≤ Real.exp (1 + δ / N * |t|) := by
          have := Real.add_one_le_exp (δ / N * |t|)
          have h3 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
          rw [Real.exp_add]
          nlinarith [Real.exp_pos (δ / N * |t|)]
        have h4 : |t| = ((N : ℝ) / δ) * (δ / N * |t|) := by field_simp
        have h5 : 1 + |t| ≤ max 1 ((N : ℝ) / δ) * (1 + δ / N * |t|) := by
          have hn : 0 ≤ δ / N * |t| := by positivity
          calc 1 + |t| = 1 * 1 + ((N : ℝ) / δ) * (δ / N * |t|) := by rw [one_mul, ← h4]
            _ ≤ max 1 ((N : ℝ) / δ) * 1 + max 1 ((N : ℝ) / δ) * (δ / N * |t|) :=
                add_le_add (mul_le_mul_of_nonneg_right hM1 zero_le_one)
                  (mul_le_mul_of_nonneg_right hM hn)
            _ = max 1 ((N : ℝ) / δ) * (1 + δ / N * |t|) := by ring
        have hMpos : 0 ≤ max 1 ((N : ℝ) / δ) := by positivity
        exact h5.trans (mul_le_mul_of_nonneg_left (by linarith) hMpos)
      calc (1 + |t|) ^ N
          ≤ (max 1 ((N : ℝ) / δ) * Real.exp (1 + δ / N * |t|)) ^ N :=
            pow_le_pow_left₀ (by positivity) hstep N
        _ = (max 1 ((N : ℝ) / δ)) ^ N * (Real.exp (1 + δ / N * |t|)) ^ N := mul_pow _ _ _
        _ = (max 1 ((N : ℝ) / δ)) ^ N * Real.exp N * Real.exp (δ * |t|) := by
            rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
            congr 2; field_simp
  set K : ℝ := (max 1 ((N : ℝ) / δ)) ^ N * Real.exp N
  refine ((integrable_exp_neg_mul_abs hδ).const_mul (2 * Real.pi * K)).mono' ?_ ?_
  · exact ((continuous_const.add continuous_abs).pow N |>.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)) |>.mul
      rho_continuous).aestronglyMeasurable
  · filter_upwards with t
    have hρ0 : 0 ≤ rho t := rho_nonneg t
    have hK0 : 0 ≤ K := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 + |t|) ^ N * Real.exp (c * |t|) * rho t
        ≤ (K * Real.exp (δ * |t|)) * Real.exp (c * |t|) *
            (2 * Real.pi * Real.exp (-(2 * Real.pi) * |t|)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hpow t) (Real.exp_pos _).le) (rho_le_exp t) hρ0
            (by positivity)
      _ = 2 * Real.pi * K *
            (Real.exp (δ * |t|) * Real.exp (c * |t|) * Real.exp (-(2 * Real.pi) * |t|)) := by ring
      _ = 2 * Real.pi * K * Real.exp (-δ * |t|) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2; rw [hδ_def]; ring

lemma integrable_pow_rho (N : ℕ) : Integrable (fun t : ℝ => (1 + |t|) ^ N * rho t) := by
  simpa using integrable_pow_exp_rho N (c := 0) (by positivity)

lemma integrable_rho : Integrable rho := by
  simpa using integrable_pow_rho 0

lemma hasDerivAt_half_tanh (t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.tanh (Real.pi * u) / 2) (rho t) t := by
  have hpi : HasDerivAt (fun u : ℝ => Real.pi * u) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have hsh : HasDerivAt (fun u : ℝ => Real.sinh (Real.pi * u))
      (Real.cosh (Real.pi * t) * Real.pi) t := hpi.sinh
  have hch : HasDerivAt (fun u : ℝ => Real.cosh (Real.pi * u))
      (Real.sinh (Real.pi * t) * Real.pi) t := hpi.cosh
  have hq := (hsh.div hch (Real.cosh_pos _).ne').div_const 2
  have hq' : HasDerivAt (fun u : ℝ => Real.tanh (Real.pi * u) / 2) _ t :=
    hq.congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [Real.tanh_eq_sinh_div_cosh])
  convert hq' using 1
  unfold rho
  have hid := Real.cosh_sq_sub_sinh_sq (Real.pi * t)
  have hne : Real.cosh (Real.pi * t) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp
  nlinarith

lemma integral_rho : ∫ t : ℝ, rho t = 1 := by
  have htanh : Tendsto Real.tanh atTop (nhds 1) := by
    have heq : Real.tanh = fun x : ℝ => (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) := by
      ext x
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have h1 : Real.exp (-(2 * x)) = Real.exp (-x) * (Real.exp x)⁻¹ := by
        rw [← Real.exp_neg x, ← Real.exp_add]; congr 1; ring
      rw [h1]
      have hx : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
      have hch : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
      field_simp
    rw [heq]
    have he : Tendsto (fun x : ℝ => Real.exp (-(2 * x))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id))
    have hdiv : Tendsto (fun x : ℝ => (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x)))) atTop (nhds ((1 - 0) / (1 + 0))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub he).div ((tendsto_const_nhds (x := (1 : ℝ))).add he) (by norm_num)
    simpa only [sub_zero, add_zero, div_one] using hdiv
  have htop : Tendsto (fun u : ℝ => Real.tanh (Real.pi * u) / 2) atTop (nhds (1 / 2)) :=
    (htanh.comp (Tendsto.const_mul_atTop Real.pi_pos tendsto_id)).div_const 2
  have hbot : Tendsto (fun u : ℝ => Real.tanh (Real.pi * u) / 2) atBot (nhds (-1 / 2)) := by
    have : (fun u : ℝ => Real.tanh (Real.pi * u) / 2) =
        fun u : ℝ => -(Real.tanh (Real.pi * (-u)) / 2) := by
      ext u; simp [mul_neg, Real.tanh_neg, neg_div]
    rw [this]; simpa [neg_div] using (htop.comp tendsto_neg_atBot_atTop).neg
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hasDerivAt_half_tanh integrable_rho hbot htop]
  norm_num

lemma integral_rho_complex : ∫ t : ℝ, (rho t : ℂ) = 1 := by
  exact_mod_cast (integral_ofReal (f := rho)).trans (by simp [integral_rho])

/-! ### Part 2: Universal strip-residue identity -/

lemma sin_half_add_I (t : ℝ) :
    Complex.sin ((Real.pi : ℂ) * (1 / 2 + (t : ℂ) * I)) = (Real.cosh (Real.pi * t) : ℂ) := by
  have : (Real.pi : ℂ) * (1 / 2 + (t : ℂ) * I) =
      ((Real.pi * t : ℝ) : ℂ) * I + (Real.pi : ℂ) / 2 := by push_cast; ring
  rw [this, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]

lemma sin_neg_half_add_I (t : ℝ) :
    Complex.sin ((Real.pi : ℂ) * (-1 / 2 + (t : ℂ) * I)) = -(Real.cosh (Real.pi * t) : ℂ) := by
  have : (Real.pi : ℂ) * (-1 / 2 + (t : ℂ) * I) =
      -((Real.pi : ℂ) * (1 / 2 + ((-t : ℝ) : ℂ) * I)) := by push_cast; ring
  rw [this, Complex.sin_neg, sin_half_add_I, mul_neg, Real.cosh_neg]

lemma sinh_le_norm_sin (a b : ℝ) :
    |Real.sinh b| ≤ ‖Complex.sin ((a : ℂ) + (b : ℂ) * I)‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, Complex.sq_norm]
  rw [Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I]
  have hre : (Complex.sin a * Complex.cosh b + Complex.cos a * (Complex.sinh b * I)).re =
      Real.sin a * Real.cosh b := by
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  have him : (Complex.sin a * Complex.cosh b + Complex.cos a * (Complex.sinh b * I)).im =
      Real.cos a * Real.sinh b := by
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  rw [Complex.normSq_apply, hre, him]
  have h1 := Real.sin_sq_add_cos_sq a
  have h2 := Real.cosh_sq_sub_sinh_sq b
  nlinarith [sq_nonneg (Real.sin a)]

/-- Universal strip-residue theorem: for holomorphic `F` on `{x.re - 1/2 - δ < Re z < x.re + 1/2 + δ}`
with sub-exponential bound `‖F z‖ ≤ C * (1 + |z.im|)^N * exp(c * |z.im|)` (`c < 2 π`) on the closed
strip, `∫ (F(x + 1/2 + i t) - F(x - 1/2 + i t)) ρ(t) dt = F'(x)`. -/
theorem strip_delta_integral_subexp {F : ℂ → ℂ} {x : ℂ} {δ C c : ℝ} {N : ℕ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hc0 : 0 ≤ c) (hc : c < 2 * Real.pi)
    (hdiff : DifferentiableOn ℂ F {z : ℂ | x.re - 1 / 2 - δ < z.re ∧ z.re < x.re + 1 / 2 + δ})
    (hbound : ∀ z : ℂ, x.re - 1 / 2 ≤ z.re → z.re ≤ x.re + 1 / 2 →
      ‖F z‖ ≤ C * (1 + |z.im|) ^ N * Real.exp (c * |z.im|)) :
    ∫ t : ℝ, (F (x + 1 / 2 + (t : ℂ) * I) - F (x - 1 / 2 + (t : ℂ) * I)) * (rho t : ℂ) =
      deriv F x := by
  set δ' : ℝ := min δ (1 / 4)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  set U : Set ℂ := {w : ℂ | -(1 / 2 + δ') < w.re ∧ w.re < 1 / 2 + δ'}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have h0U : (0 : ℂ) ∈ U := ⟨by simp; linarith, by simp; linarith⟩
  set F₁ : ℂ → ℂ := fun w => F (x + w)
  have hF₁_diff : DifferentiableOn ℂ F₁ U := by
    refine hdiff.comp (differentiable_id.const_add x).differentiableOn ?_
    intro w hw
    change -(1 / 2 + δ') < w.re ∧ w.re < 1 / 2 + δ' at hw
    change x.re - 1 / 2 - δ < (x + w).re ∧ (x + w).re < x.re + 1 / 2 + δ
    simp only [add_re]
    have : δ' ≤ δ := min_le_left _ _
    constructor <;> linarith
  have hderivF₁ : deriv F₁ 0 = deriv F x := by
    have hd : DifferentiableAt ℂ F x :=
      hdiff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re |>.inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
          (show x.re - 1 / 2 - δ < x.re ∧ x.re < x.re + 1 / 2 + δ from ⟨by linarith, by linarith⟩))
    have hd0 : HasDerivAt F (deriv F x) (x + 0) := by simpa using hd.hasDerivAt
    simpa [F₁, Function.comp_def] using (HasDerivAt.comp (0 : ℂ) hd0 ((hasDerivAt_id (0 : ℂ)).const_add x)).deriv
  -- Remainder H(w) = F₁(w) - F₁(0) - F₁'(0) * w has a double zero at 0
  set d : ℂ := deriv F₁ 0
  set H : ℂ → ℂ := fun w => F₁ w - F₁ 0 - d * w
  have hH_diff : DifferentiableOn ℂ H U :=
    (hF₁_diff.sub (differentiableOn_const _)).sub
      ((differentiableOn_id.const_mul d))
  have hH0 : H 0 = 0 := by simp [H]
  have hH'0 : deriv H 0 = 0 := by
    have hF₁0 : HasDerivAt F₁ d 0 := (hF₁_diff.differentiableAt (hU_open.mem_nhds h0U)).hasDerivAt
    have hHd : HasDerivAt H (d - 0 - d * 1) 0 :=
      (hF₁0.sub (hasDerivAt_const 0 (F₁ 0))).sub ((hasDerivAt_id 0).const_mul d)
    simpa using hHd.deriv
  set H₁ : ℂ → ℂ := dslope H 0
  have hH₁_diff : DifferentiableOn ℂ H₁ U :=
    (differentiableOn_dslope (hU_open.mem_nhds h0U)).mpr hH_diff
  have hH₁0 : H₁ 0 = 0 := by change dslope H 0 0 = 0; rw [dslope_same, hH'0]
  set H₂ : ℂ → ℂ := dslope H₁ 0
  have hH₂_diff : DifferentiableOn ℂ H₂ U :=
    (differentiableOn_dslope (hU_open.mem_nhds h0U)).mpr hH₁_diff
  have hH_eq : ∀ w : ℂ, H w = w ^ 2 * H₂ w := by
    intro w
    have e1 : H w = w * H₁ w := by
      have := sub_smul_dslope H 0 w
      simpa [hH0, smul_eq_mul] using this.symm
    have e2 : H₁ w = w * H₂ w := by
      have := sub_smul_dslope H₁ 0 w
      simpa [hH₁0, smul_eq_mul] using this.symm
    rw [e1, e2]; ring
  -- S₁(w) = dslope (sin (π ·)) 0 is entire and nonvanishing on U (since |w.re| < 3/4 < 1)
  set S : ℂ → ℂ := fun w => Complex.sin ((Real.pi : ℂ) * w)
  have hS_diff : Differentiable ℂ S :=
    Complex.differentiable_sin.comp (differentiable_id.const_mul (Real.pi : ℂ))
  set S₁ : ℂ → ℂ := dslope S 0
  have hS₁_diff : DifferentiableOn ℂ S₁ U := (differentiableOn_dslope (hU_open.mem_nhds h0U)).mpr hS_diff.differentiableOn
  have hS_eq : ∀ w : ℂ, S w = w * S₁ w := by
    intro w
    have := sub_smul_dslope S 0 w
    simpa [S, smul_eq_mul] using this.symm
  have hS₁_ne : ∀ w ∈ U, S₁ w ≠ 0 := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      change dslope S 0 0 ≠ 0
      rw [dslope_same]
      have hd : HasDerivAt S (Real.pi : ℂ) 0 := by
        simpa [S] using ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)).csin
      rw [hd.deriv]
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · intro h0
      have hSw : S w = 0 := by rw [hS_eq, h0, mul_zero]
      rw [Complex.sin_eq_zero_iff] at hSw
      rcases hSw with ⟨k, hk⟩
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hwk : w = (k : ℂ) := mul_left_cancel₀ hpi (by linear_combination hk)
      have hk0 : k ≠ 0 := by intro hk0; apply hw0; simp [hwk, hk0]
      have habs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have hwre : w.re = (k : ℝ) := by simp [hwk]
      have hlt : |w.re| < 1 := by
        have : δ' ≤ 1 / 4 := min_le_right _ _
        rw [abs_lt]; constructor <;> linarith [hw.1, hw.2]
      linarith [hwre ▸ hlt]
  -- G(w) = π² H₂(w) / S₁(w)² is holomorphic on U and equals H(w) * π² / sin²(π w) for w ≠ 0
  set G : ℂ → ℂ := fun w => (Real.pi : ℂ) ^ 2 * H₂ w / (S₁ w) ^ 2
  have hG_diff : DifferentiableOn ℂ G U :=
    (hH₂_diff.const_mul _).div (hS₁_diff.pow 2)
      (fun w hw => pow_ne_zero 2 (hS₁_ne w hw))
  have hG_eq : ∀ w ∈ U, w ≠ 0 → G w = H w * ((Real.pi : ℂ) ^ 2 / (S w) ^ 2) := by
    intro w hw hw0
    simp only [G, hH_eq w, hS_eq w]
    have h1 : S₁ w ≠ 0 := hS₁_ne w hw
    field_simp
  -- Uniform growth bound on H along {|w.re| ≤ 1/2}
  have hF₁_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℂ, -1 / 2 ≤ w.re → w.re ≤ 1 / 2 →
      ‖H w‖ ≤ K * (1 + |w.im|) ^ (N + 1) * Real.exp (c * |w.im|) := by
    set A : ℝ := (1 + |x.im|) ^ N * Real.exp (c * |x.im|)
    set K : ℝ := C * A + ‖F₁ 0‖ + ‖d‖
    refine ⟨K, by positivity, fun w hw1 hw2 => ?_⟩
    have hxw : ‖F₁ w‖ ≤ C * A * (1 + |w.im|) ^ N * Real.exp (c * |w.im|) := by
      have hb := hbound (x + w) (by simp; linarith) (by simp; linarith)
      have him : |(x + w).im| ≤ |x.im| + |w.im| := by simpa [add_im] using abs_add_le x.im w.im
      have h1 : 1 + |(x + w).im| ≤ (1 + |x.im|) * (1 + |w.im|) := by
        nlinarith [abs_nonneg x.im, abs_nonneg w.im]
      have h2 : Real.exp (c * |(x + w).im|) ≤ Real.exp (c * |x.im|) * Real.exp (c * |w.im|) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc ‖F₁ w‖ ≤ C * (1 + |(x + w).im|) ^ N * Real.exp (c * |(x + w).im|) := hb
        _ ≤ C * ((1 + |x.im|) * (1 + |w.im|)) ^ N *
              (Real.exp (c * |x.im|) * Real.exp (c * |w.im|)) := by
            gcongr
        _ = C * A * (1 + |w.im|) ^ N * Real.exp (c * |w.im|) := by
            simp only [A, mul_pow]; ring
    have hwn : ‖w‖ ≤ 1 + |w.im| := by
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ 1 / 2 + |w.im| := by gcongr; rw [abs_le]; exact ⟨by linarith, hw2⟩
        _ ≤ 1 + |w.im| := by linarith
    have hp1 : (1 : ℝ) ≤ 1 + |w.im| := by linarith [abs_nonneg w.im]
    have hexp1 : (1 : ℝ) ≤ Real.exp (c * |w.im|) :=
      Real.one_le_exp (mul_nonneg hc0 (abs_nonneg w.im))
    have hpN : (1 + |w.im|) ^ N ≤ (1 + |w.im|) ^ (N + 1) :=
      pow_le_pow_right₀ hp1 (Nat.le_succ N)
    have hp0 : (1 : ℝ) ≤ (1 + |w.im|) ^ (N + 1) := one_le_pow₀ hp1
    have hp1' : 1 + |w.im| ≤ (1 + |w.im|) ^ (N + 1) := by
      simpa using pow_le_pow_right₀ hp1 (Nat.succ_le_succ (Nat.zero_le N))
    calc ‖H w‖ ≤ ‖F₁ w‖ + ‖F₁ 0‖ + ‖d‖ * ‖w‖ := by
          calc ‖F₁ w - F₁ 0 - d * w‖ ≤ ‖F₁ w - F₁ 0‖ + ‖d * w‖ := norm_sub_le _ _
            _ ≤ ‖F₁ w‖ + ‖F₁ 0‖ + ‖d‖ * ‖w‖ := by gcongr; exact norm_sub_le _ _; rw [norm_mul]
      _ ≤ C * A * (1 + |w.im|) ^ (N + 1) * Real.exp (c * |w.im|) +
          ‖F₁ 0‖ * (1 + |w.im|) ^ (N + 1) * Real.exp (c * |w.im|) +
          ‖d‖ * (1 + |w.im|) ^ (N + 1) * Real.exp (c * |w.im|) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact hxw.trans (by gcongr)
          · calc ‖F₁ 0‖ = ‖F₁ 0‖ * 1 * 1 := by ring
              _ ≤ ‖F₁ 0‖ * (1 + |w.im|) ^ (N + 1) * Real.exp (c * |w.im|) := by gcongr
          · calc ‖d‖ * ‖w‖ ≤ ‖d‖ * (1 + |w.im|) := by gcongr
              _ ≤ ‖d‖ * (1 + |w.im|) ^ (N + 1) * 1 := by rw [mul_one]; gcongr
              _ ≤ ‖d‖ * (1 + |w.im|) ^ (N + 1) * Real.exp (c * |w.im|) := by gcongr
      _ = K * (1 + |w.im|) ^ (N + 1) * Real.exp (c * |w.im|) := by simp only [K]; ring
  rcases hF₁_bound with ⟨K, hK, hHb⟩
  -- Apply Cauchy on rectangle [-1/2, 1/2] × [-R, R] for R ≥ 1
  have hrect : ∀ R : ℝ, 1 ≤ R →
      ∫ t in (-R)..R, (H (1 / 2 + (t : ℂ) * I) - H (-1 / 2 + (t : ℂ) * I)) * (rho t : ℂ) =
        ((∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G ((σ : ℂ) + (R : ℂ) * I)) -
         (∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G ((σ : ℂ) + ((-R : ℝ) : ℂ) * I))) /
        ((2 * Real.pi : ℂ) * I) := by
    intro R hR
    set z : ℂ := (-1 / 2 : ℂ) + ((-R : ℝ) : ℂ) * I
    set w : ℂ := (1 / 2 : ℂ) + (R : ℂ) * I
    have hzre : z.re = -1 / 2 := by simp [z]
    have hwre : w.re = 1 / 2 := by simp [w]
    have hzim : z.im = -R := by simp [z]
    have hwim : w.im = R := by simp [w]
    have hsub : Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im ⊆ U := by
      intro p hp
      rw [hzre, hwre, Set.uIcc_of_le (by norm_num)] at hp
      exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G z w
      (hG_diff.mono hsub)
    rw [hzre, hwre, hzim, hwim] at hcauchy
    have hvR : ∀ t : ℝ, G (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) =
        (2 * Real.pi : ℂ) * (H (1 / 2 + (t : ℂ) * I) * (rho t : ℂ)) := by
      intro t
      have hmem : ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I ∈ U := ⟨by simp; linarith, by simp; linarith⟩
      have hne : ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I ≠ 0 := by
        intro h; have := congr_arg Complex.re h; norm_num at this
      rw [hG_eq _ hmem hne]
      have hs : S (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = (Real.cosh (Real.pi * t) : ℂ) := by
        simpa [S] using sin_half_add_I t
      rw [hs]; simp only [rho]; push_cast
      have hcne : (Real.cosh (Real.pi * t) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
      field_simp
    have hvL : ∀ t : ℝ, G (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) =
        (2 * Real.pi : ℂ) * (H (-1 / 2 + (t : ℂ) * I) * (rho t : ℂ)) := by
      intro t
      have hmem : ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I ∈ U := ⟨by simp; linarith, by simp; linarith⟩
      have hne : ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I ≠ 0 := by
        intro h; have := congr_arg Complex.re h; norm_num at this
      rw [hG_eq _ hmem hne]
      have hs : S (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = -(Real.cosh (Real.pi * t) : ℂ) := by
        simpa [S] using sin_neg_half_add_I t
      rw [hs, neg_sq]; simp only [rho]; push_cast
      have hcne : (Real.cosh (Real.pi * t) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
      field_simp
    simp_rw [hvR, hvL, intervalIntegral.integral_const_mul, smul_eq_mul] at hcauchy
    have hcontR : Continuous (fun t : ℝ => H (1 / 2 + (t : ℂ) * I) * (rho t : ℂ)) :=
      (hH_diff.continuousOn.comp_continuous (by fun_prop) (fun t => ⟨by simp; linarith, by simp; linarith⟩)).mul
        (Complex.continuous_ofReal.comp rho_continuous)
    have hcontL : Continuous (fun t : ℝ => H (-1 / 2 + (t : ℂ) * I) * (rho t : ℂ)) :=
      (hH_diff.continuousOn.comp_continuous (by fun_prop) (fun t => ⟨by simp; linarith, by simp; linarith⟩)).mul
        (Complex.continuous_ofReal.comp rho_continuous)
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (hcontR.intervalIntegrable _ _)
      (hcontL.intervalIntegrable _ _)]
    have h2piI : (2 * Real.pi : ℂ) * I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero) I_ne_zero
    rw [eq_div_iff h2piI]
    linear_combination hcauchy
  -- Horizontal bound → 0 as R → +∞
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ => ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G ((σ : ℂ) + ((sgn * R : ℝ) : ℂ) * I))
        atTop (nhds 0) := by
    intro sgn hsgn
    set Bfn : ℝ → ℝ := fun R =>
      4 * Real.pi ^ 2 * K * (1 + R) ^ (N + 1) * Real.exp ((c - 2 * Real.pi) * R) /
        (1 - Real.exp (-2 * Real.pi)) ^ 2
    have hB_tend : Tendsto Bfn atTop (nhds 0) := by
      have ha : 0 < 2 * Real.pi - c := by linarith
      set η : ℝ := (2 * Real.pi - c) / 2
      have hη : 0 < η := by positivity
      -- Compare (1 + R)^(N+1) * exp(-(2π - c) R) using tendsto_pow_mul_exp_neg_atTop_nhds_zero
      have h1 : Tendsto (fun R : ℝ => (1 + R) ^ (N + 1) * Real.exp (-(2 * Real.pi - c) * (1 + R)))
          atTop (nhds 0) := by
        have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + 1)
        have hlin : Tendsto (fun R : ℝ => (2 * Real.pi - c) * (1 + R)) atTop atTop :=
          Tendsto.const_mul_atTop ha (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
        have hsc := this.comp hlin
        have hpos : (2 * Real.pi - c) ^ (N + 1) ≠ 0 := pow_ne_zero _ ha.ne'
        have hcm := hsc.const_mul ((2 * Real.pi - c) ^ (N + 1))⁻¹
        rw [mul_zero] at hcm
        refine hcm.congr fun R => ?_
        simp only [Function.comp_apply, mul_pow]
        have : -((2 * Real.pi - c) * (1 + R)) = -(2 * Real.pi - c) * (1 + R) := by ring
        rw [this]; field_simp
      have h2 := h1.const_mul
        (4 * Real.pi ^ 2 * K * Real.exp (2 * Real.pi - c) / (1 - Real.exp (-2 * Real.pi)) ^ 2)
      simp only [mul_zero] at h2
      refine h2.congr fun R => ?_
      simp only [Bfn]
      have : Real.exp (2 * Real.pi - c) * Real.exp (-(2 * Real.pi - c) * (1 + R)) =
          Real.exp ((c - 2 * Real.pi) * R) := by rw [← Real.exp_add]; congr 1; ring
      calc 4 * Real.pi ^ 2 * K * Real.exp (2 * Real.pi - c) / (1 - Real.exp (-2 * Real.pi)) ^ 2 *
            ((1 + R) ^ (N + 1) * Real.exp (-(2 * Real.pi - c) * (1 + R)))
          = 4 * Real.pi ^ 2 * K * (1 + R) ^ (N + 1) *
              (Real.exp (2 * Real.pi - c) * Real.exp (-(2 * Real.pi - c) * (1 + R))) /
              (1 - Real.exp (-2 * Real.pi)) ^ 2 := by field_simp
        _ = _ := by rw [this]
    refine squeeze_zero_norm' ?_ hB_tend
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    have hpt : ∀ σ ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        ‖G ((σ : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ Bfn R := by
      intro σ hσ
      rw [Set.uIoc_of_le (by norm_num)] at hσ
      set p : ℂ := (σ : ℂ) + ((sgn * R : ℝ) : ℂ) * I
      have hpU : p ∈ U := by simp [p, U]; constructor <;> linarith [hσ.1, hσ.2]
      have him : |p.im| = R := by
        simp [p, abs_mul, hsgn, abs_of_pos (lt_of_lt_of_le zero_lt_one hR)]
      have hpne : p ≠ 0 := by intro h; rw [h, zero_im, abs_zero] at him; linarith
      rw [hG_eq p hpU hpne, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      have hHp : ‖H p‖ ≤ K * (1 + R) ^ (N + 1) * Real.exp (c * R) := by
        simpa [him] using hHb p (by simp [p]; linarith [hσ.1]) (by simp [p]; linarith [hσ.2])
      have hSp : Real.exp (Real.pi * R) * (1 - Real.exp (-2 * Real.pi)) / 2 ≤ ‖S p‖ := by
        have h1 : |Real.sinh (Real.pi * (sgn * R))| ≤ ‖S p‖ := by
          have : (Real.pi : ℂ) * p =
              ((Real.pi * σ : ℝ) : ℂ) + ((Real.pi * (sgn * R) : ℝ) : ℂ) * I := by
            simp [p]; ring
          simpa [S, this] using sinh_le_norm_sin (Real.pi * σ) (Real.pi * (sgn * R))
        have h2 : |Real.sinh (Real.pi * (sgn * R))| = Real.sinh (Real.pi * R) := by
          rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl
          · have hpr : 0 ≤ Real.pi * R := mul_nonneg Real.pi_pos.le (by linarith)
            simp [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hpr)]
          · have hpr : 0 ≤ Real.pi * R := mul_nonneg Real.pi_pos.le (by linarith)
            simp [mul_neg, Real.sinh_neg, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hpr)]
        rw [h2] at h1
        refine le_trans ?_ h1
        rw [Real.sinh_eq]
        have he : Real.exp (-(Real.pi * R)) ≤ Real.exp (Real.pi * R) * Real.exp (-2 * Real.pi) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
        linarith
      have h1sub : 0 < 1 - Real.exp (-2 * Real.pi) := by
        have : Real.exp (-2 * Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
        linarith
      have hSp_pos : 0 < Real.exp (Real.pi * R) * (1 - Real.exp (-2 * Real.pi)) / 2 := by
        positivity
      calc ‖H p‖ * (Real.pi ^ 2 / ‖S p‖ ^ 2)
          ≤ (K * (1 + R) ^ (N + 1) * Real.exp (c * R)) *
              (Real.pi ^ 2 / (Real.exp (Real.pi * R) * (1 - Real.exp (-2 * Real.pi)) / 2) ^ 2) := by
            gcongr
        _ = 4 * Real.pi ^ 2 * K * (1 + R) ^ (N + 1) *
              (Real.exp (c * R) / (Real.exp (Real.pi * R)) ^ 2) /
              (1 - Real.exp (-2 * Real.pi)) ^ 2 := by field_simp; ring
        _ = Bfn R := by
            simp only [Bfn]
            have hex : Real.exp (c * R) / Real.exp (Real.pi * R) ^ 2 =
                Real.exp ((c - 2 * Real.pi) * R) := by
              rw [← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; ring
            rw [hex]
    have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |(1 / 2 : ℝ) - (-1 / 2 : ℝ)| = 1 := by norm_num
    rw [hlen, mul_one] at this; exact this
  have hH_tend : Tendsto (fun R : ℝ =>
      ∫ t in (-R)..R, (H (1 / 2 + (t : ℂ) * I) - H (-1 / 2 + (t : ℂ) * I)) * (rho t : ℂ))
      atTop (nhds 0) := by
    have h1 := hhoriz 1 (by simp)
    have h2 := hhoriz (-1) (by simp)
    simp only [one_mul, neg_one_mul] at h1 h2
    have h3 : Tendsto (fun R : ℝ =>
        ((∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G ((σ : ℂ) + (R : ℂ) * I)) -
         (∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G ((σ : ℂ) + ((-R : ℝ) : ℂ) * I))) /
        ((2 * Real.pi : ℂ) * I)) atTop (nhds 0) := by
      simpa using (h1.sub h2).div_const ((2 * Real.pi : ℂ) * I)
    exact h3.congr' (by filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR; exact (hrect R hR).symm)
  -- Match with full-line integral of H via integrable dominance
  have hH_int : Integrable (fun t : ℝ =>
      (H (1 / 2 + (t : ℂ) * I) - H (-1 / 2 + (t : ℂ) * I)) * (rho t : ℂ)) := by
    refine ((integrable_pow_exp_rho (N + 1) hc).const_mul (2 * K)).mono' ?_ ?_
    · have hc1 : Continuous (fun t : ℝ => H (1 / 2 + (t : ℂ) * I)) :=
        hH_diff.continuousOn.comp_continuous (by fun_prop) (fun t => ⟨by simp; linarith, by simp; linarith⟩)
      have hc2 : Continuous (fun t : ℝ => H (-1 / 2 + (t : ℂ) * I)) :=
        hH_diff.continuousOn.comp_continuous (by fun_prop) (fun t => ⟨by simp; linarith, by simp; linarith⟩)
      exact ((hc1.sub hc2).mul (Complex.continuous_ofReal.comp rho_continuous)).aestronglyMeasurable
    · filter_upwards with t
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho_nonneg t)]
      have b1 : ‖H (1 / 2 + (t : ℂ) * I)‖ ≤ K * (1 + |t|) ^ (N + 1) * Real.exp (c * |t|) := by
        simpa using hHb (1 / 2 + (t : ℂ) * I) (by norm_num) (by norm_num)
      have b2 : ‖H (-1 / 2 + (t : ℂ) * I)‖ ≤ K * (1 + |t|) ^ (N + 1) * Real.exp (c * |t|) := by
        simpa using hHb (-1 / 2 + (t : ℂ) * I) (by norm_num) (by norm_num)
      have b12 : ‖H (1 / 2 + (t : ℂ) * I) - H (-1 / 2 + (t : ℂ) * I)‖ ≤
          2 * K * (1 + |t|) ^ (N + 1) * Real.exp (c * |t|) :=
        (norm_sub_le _ _).trans (by linarith)
      calc ‖H (1 / 2 + (t : ℂ) * I) - H (-1 / 2 + (t : ℂ) * I)‖ * rho t
          ≤ (2 * K * (1 + |t|) ^ (N + 1) * Real.exp (c * |t|)) * rho t :=
            mul_le_mul_of_nonneg_right b12 (rho_nonneg t)
        _ = 2 * K * ((1 + |t|) ^ (N + 1) * Real.exp (c * |t|) * rho t) := by ring
  have hH_zero : ∫ t : ℝ,
      (H (1 / 2 + (t : ℂ) * I) - H (-1 / 2 + (t : ℂ) * I)) * (rho t : ℂ) = 0 :=
    tendsto_nhds_unique
      (intervalIntegral_tendsto_integral hH_int tendsto_neg_atTop_atBot tendsto_id) hH_tend
  -- Unpack H(1/2 + it) - H(-1/2 + it) = (F(x + 1/2 + it) - F(x - 1/2 + it)) - d
  have hdiff_eq : ∀ t : ℝ,
      (F (x + 1 / 2 + (t : ℂ) * I) - F (x - 1 / 2 + (t : ℂ) * I)) * (rho t : ℂ) =
      (H (1 / 2 + (t : ℂ) * I) - H (-1 / 2 + (t : ℂ) * I)) * (rho t : ℂ) + d * (rho t : ℂ) := by
    intro t
    have e1 : x + (1 / 2 + (t : ℂ) * I) = x + 1 / 2 + (t : ℂ) * I := by ring
    have e2 : x + (-1 / 2 + (t : ℂ) * I) = x - 1 / 2 + (t : ℂ) * I := by ring
    simp only [H, F₁, e1, e2]; ring
  simp_rw [hdiff_eq]
  have hd_int : Integrable (fun t : ℝ => d * (rho t : ℂ)) :=
    (Complex.ofRealCLM.integrable_comp integrable_rho).const_mul d
  rw [integral_add hH_int hd_int, hH_zero, zero_add,
    integral_const_mul, integral_rho_complex, mul_one, hderivF₁]

/-- Polynomial-growth specialization on `{0 < Re z}` for `1 / 2 < x.re`. -/
theorem strip_delta_integral {F : ℂ → ℂ} {x : ℂ} {C : ℝ} {N : ℕ}
    (hx : 1 / 2 < x.re) (hC : 0 ≤ C)
    (hdiff : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    (hbound : ∀ z : ℂ, x.re - 1 / 2 ≤ z.re → z.re ≤ x.re + 1 / 2 →
      ‖F z‖ ≤ C * (1 + |z.im|) ^ N) :
    ∫ t : ℝ, (F (x + 1 / 2 + (t : ℂ) * I) - F (x - 1 / 2 + (t : ℂ) * I)) * (rho t : ℂ) =
      deriv F x := by
  refine strip_delta_integral_subexp (δ := (x.re - 1 / 2) / 2) (C := C) (c := 0) (N := N)
    (by linarith) hC le_rfl (by positivity) (hdiff.mono fun z hz => by simp at hz ⊢; linarith)
    (fun z h1 h2 => by simpa using hbound z h1 h2)

/-! ### Part 3: Bernoulli, Hurwitz zeta, π²/6, Balakrishnan, log, digamma, Todd -/

/-- Exact Bernoulli-polynomial moments `∫ (-1/2 + x + i t)^n ρ(t) dt = B_n(x)`. -/
theorem integral_bernoulli_poly (n : ℕ) (x : ℂ) :
    ∫ t : ℝ, (-1 / 2 + (t : ℂ) * I + x) ^ n * (rho t : ℂ) =
      Polynomial.aeval x (Polynomial.bernoulli n) := by
  set P : Polynomial ℚ := Polynomial.bernoulli (n + 1)
  set F : ℂ → ℂ := fun z => Polynomial.aeval z P / ((n + 1 : ℕ) : ℂ)
  have hstep : ∀ z : ℂ, F (z + 1) - F z = z ^ n := by
    intro z
    have hcomp := congr_arg (Polynomial.aeval z) (Polynomial.bernoulli_comp_one_add_X (n + 1))
    simp only [Polynomial.aeval_comp, map_add, map_one, map_mul, map_natCast,
      Polynomial.aeval_X, Nat.add_sub_cancel, map_pow, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at hcomp
    have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [F, P, add_comm z 1, hcomp, Nat.cast_add, Nat.cast_one]
    field_simp; ring
  have hF_diff : Differentiable ℂ F := by
    have : F = fun z => (P.map (algebraMap ℚ ℂ)).eval z / ((n + 1 : ℕ) : ℂ) := by
      ext z; simp [F, Polynomial.aeval_def, Polynomial.eval_map]
    rw [this]; exact fun _ => ((P.map (algebraMap ℚ ℂ)).differentiableAt).div_const _
  have hF_deriv : deriv F x = Polynomial.aeval x (Polynomial.bernoulli n) := by
    set Pc : Polynomial ℂ := P.map (algebraMap ℚ ℂ)
    have heq : F = fun z => Pc.eval z / ((n + 1 : ℕ) : ℂ) := by
      ext z; simp [F, Pc, Polynomial.aeval_def, Polynomial.eval_map]
    have hd : HasDerivAt F (Pc.derivative.eval x / ((n + 1 : ℕ) : ℂ)) x := by
      rw [heq]; exact Pc.hasDerivAt x |>.div_const _
    rw [hd.deriv]
    have hdpe : Pc.derivative.eval x =
        ((n + 1 : ℕ) : ℂ) * Polynomial.aeval x (Polynomial.bernoulli n) := by
      have hdb : P.derivative = ((n + 1 : ℕ) : Polynomial ℚ) * Polynomial.bernoulli n := by
        simpa [P] using Polynomial.derivative_bernoulli_add_one n
      rw [show Pc.derivative = P.derivative.map (algebraMap ℚ ℂ) from Polynomial.derivative_map P _,
        hdb, Polynomial.eval_map, ← Polynomial.aeval_def, map_mul, map_natCast]
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [hdpe, mul_div_cancel_left₀ _ hne]
  -- Polynomial growth of F on the strip [x.re - 1/2, x.re + 1/2]
  set Pc : Polynomial ℂ := P.map (algebraMap ℚ ℂ)
  set M : ℝ := (1 + |x.re| + 1 / 2) ^ Pc.natDegree * (Pc.sum fun _ a => ‖a‖)
  have hF_bound : ∀ z : ℂ, x.re - 1 / 2 ≤ z.re → z.re ≤ x.re + 1 / 2 →
      ‖F z‖ ≤ M * (1 + |z.im|) ^ Pc.natDegree := by
    intro z h1 h2
    have hzn : ‖z‖ ≤ (1 + |x.re| + 1 / 2) * (1 + |z.im|) := by
      have hre : |z.re| ≤ |x.re| + 1 / 2 := by
        rw [abs_le]; constructor <;> linarith [neg_abs_le x.re, le_abs_self x.re]
      calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ (|x.re| + 1 / 2) + |z.im| := by gcongr
        _ ≤ (1 + |x.re| + 1 / 2) * (1 + |z.im|) := by nlinarith [abs_nonneg x.re, abs_nonneg z.im]
    have hev : ‖Pc.eval z‖ ≤ M * (1 + |z.im|) ^ Pc.natDegree := by
      rw [Polynomial.eval_eq_sum_range]
      calc ‖∑ i ∈ Finset.range (Pc.natDegree + 1), Pc.coeff i * z ^ i‖
          ≤ ∑ i ∈ Finset.range (Pc.natDegree + 1), ‖Pc.coeff i‖ * ‖z‖ ^ i := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by rw [norm_mul, norm_pow])
        _ ≤ ∑ i ∈ Finset.range (Pc.natDegree + 1),
              ‖Pc.coeff i‖ * ((1 + |x.re| + 1 / 2) * (1 + |z.im|)) ^ Pc.natDegree := by
            refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            refine (pow_le_pow_left₀ (norm_nonneg _) hzn i).trans ?_
            exact pow_le_pow_right₀ (by nlinarith [abs_nonneg x.re, abs_nonneg z.im])
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        _ = M * (1 + |z.im|) ^ Pc.natDegree := by
            rw [← Finset.sum_mul, ← Pc.sum_over_range' (f := fun _ a => ‖a‖) (fun _ => norm_zero) (Pc.natDegree + 1) (Nat.lt_succ_self _), mul_pow]
            simp only [M]; ring
    have hFev : ‖F z‖ ≤ ‖Pc.eval z‖ := by
      have : F z = Pc.eval z / ((n + 1 : ℕ) : ℂ) := by
        simp [F, Pc, Polynomial.aeval_def, Polynomial.eval_map]
      rw [this, norm_div, Complex.norm_natCast]
      exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_pos n)
    exact hFev.trans hev
  have hM0 : 0 ≤ M := mul_nonneg (by positivity)
    (by rw [Polynomial.sum_def]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hres := strip_delta_integral_subexp (F := F) (x := x) (δ := 1) (C := M) (c := 0)
    (N := Pc.natDegree) zero_lt_one hM0 le_rfl (by positivity) hF_diff.differentiableOn
    (fun z h1 h2 => by simpa using hF_bound z h1 h2)
  rw [hF_deriv] at hres
  refine (integral_congr_ae ?_).trans hres
  filter_upwards with t
  have e1 : x + 1 / 2 + (t : ℂ) * I = (-1 / 2 + (t : ℂ) * I + x) + 1 := by ring
  have e2 : x - 1 / 2 + (t : ℂ) * I = -1 / 2 + (t : ℂ) * I + x := by ring
  rw [e1, e2, hstep]

theorem integral_bernoulli (n : ℕ) :
    ∫ t : ℝ, (-1 / 2 + (t : ℂ) * I) ^ n * (rho t : ℂ) = ((bernoulli n : ℚ) : ℂ) := by
  have h := integral_bernoulli_poly n 0
  simp only [add_zero, Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.eval_zero_map,
    Polynomial.bernoulli_eval_zero] at h
  simpa using h

/-- Exact Todd exponential identity `∫ e^{u(-1/2 + x + i t)} ρ(t) dt = u e^{u x} / (e^u - 1)`. -/
theorem integral_todd_exp {u : ℂ} (hu0 : u ≠ 0) (hu : ‖u‖ < 2 * Real.pi) (x : ℂ) :
    ∫ t : ℝ, Complex.exp (u * (-1 / 2 + (t : ℂ) * I + x)) * (rho t : ℂ) =
      u * Complex.exp (u * x) / (Complex.exp u - 1) := by
  have heu : Complex.exp u - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero, Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩
    have hk0 : k ≠ 0 := by intro hk0; apply hu0; simp [hk, hk0]
    have hnorm : 2 * Real.pi ≤ ‖u‖ := by
      rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one]
      have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      nlinarith [Real.pi_pos]
    linarith
  set F : ℂ → ℂ := fun z => Complex.exp (u * z) / (Complex.exp u - 1)
  have hstep : ∀ z : ℂ, F (z + 1) - F z = Complex.exp (u * z) := by
    intro z
    simp only [F, mul_add, mul_one, Complex.exp_add]
    field_simp
  have hF_diff : Differentiable ℂ F := fun _ =>
    ((differentiableAt_id.const_mul u).cexp).div_const _
  have hF_deriv : deriv F x = u * Complex.exp (u * x) / (Complex.exp u - 1) := by
    have hd : HasDerivAt F (Complex.exp (u * x) * u / (Complex.exp u - 1)) x := by
      have h1 : HasDerivAt (fun z => u * z) u x := by simpa using (hasDerivAt_id x).const_mul u
      exact h1.cexp.div_const _
    rw [hd.deriv, mul_comm]
  set C : ℝ := Real.exp (‖u‖ * (|x.re| + 1 / 2)) / ‖Complex.exp u - 1‖
  have hres := strip_delta_integral_subexp (F := F) (x := x) (δ := 1) (C := C) (c := ‖u‖) (N := 0)
    zero_lt_one (by positivity) (norm_nonneg u) hu hF_diff.differentiableOn ?_
  · rw [hF_deriv] at hres
    refine (integral_congr_ae ?_).trans hres
    filter_upwards with t
    have e1 : x + 1 / 2 + (t : ℂ) * I = (-1 / 2 + (t : ℂ) * I + x) + 1 := by ring
    have e2 : x - 1 / 2 + (t : ℂ) * I = -1 / 2 + (t : ℂ) * I + x := by ring
    rw [e1, e2, hstep]
  · intro z h1 h2
    simp only [F, norm_div, Complex.norm_exp, pow_zero, mul_one, C, div_mul_eq_mul_div]
    gcongr
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hre : |z.re| ≤ |x.re| + 1 / 2 := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le x.re, le_abs_self x.re]
    calc (u * z).re ≤ ‖u * z‖ := Complex.re_le_norm _
      _ = ‖u‖ * ‖z‖ := norm_mul u z
      _ ≤ ‖u‖ * (|z.re| + |z.im|) := by gcongr; exact Complex.norm_le_abs_re_add_abs_im z
      _ ≤ ‖u‖ * (|x.re| + 1 / 2) + ‖u‖ * |z.im| := by
          have := mul_le_mul_of_nonneg_left hre (norm_nonneg u); linarith

/-- Uniform upper bound on `‖z ^ (-s)‖` for `Re z ≥ a > 0` and `Re s > 0`. -/
lemma norm_cpow_neg_le {z s : ℂ} {a : ℝ} (ha : 0 < a) (hz : a ≤ z.re) (hs : 0 < s.re) :
    ‖z ^ (-s)‖ ≤ a ^ (-s.re) * Real.exp (Real.pi * |s.im|) := by
  have hz0 : z ≠ 0 := by intro h; rw [h, zero_re] at hz; linarith
  rw [Complex.norm_cpow_of_ne_zero hz0, neg_re, neg_im, mul_neg,
    div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm z.arg s.im]
  have han : a ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have h1 : ‖z‖ ^ (-s.re) ≤ a ^ (-s.re) :=
    Real.rpow_le_rpow_of_nonpos ha han (neg_nonpos.mpr hs.le)
  have h2 : s.im * z.arg ≤ Real.pi * |s.im| := by
    calc s.im * z.arg ≤ |s.im * z.arg| := le_abs_self _
      _ = |s.im| * |z.arg| := abs_mul _ _
      _ ≤ |s.im| * Real.pi := mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi z) (abs_nonneg _)
      _ = Real.pi * |s.im| := mul_comm _ _
  gcongr

/-- Exact Hurwitz zeta identity: for `Re s > 0` and `x > 1 / 2`,
`∫ (-1/2 + i t + x)^(-s) ρ(t) dt = s * ∑' m : ℕ, (x + m)^(-(s + 1))`. -/
theorem integral_hurwitz_zeta {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 1 / 2 < x) :
    ∫ t : ℝ, (-1 / 2 + (t : ℂ) * I + (x : ℂ)) ^ (-s) * (rho t : ℂ) =
      s * ∑' m : ℕ, ((x : ℂ) + (m : ℂ)) ^ (-(s + 1)) := by
  have hterm : ∀ m : ℕ,
      ∫ t : ℝ, ((-1 / 2 + (t : ℂ) * I + (x : ℂ) + (m : ℂ)) ^ (-s) -
        (-1 / 2 + (t : ℂ) * I + (x : ℂ) + ((m + 1 : ℕ) : ℂ)) ^ (-s)) * (rho t : ℂ) =
      s * ((x : ℂ) + (m : ℂ)) ^ (-(s + 1)) := by
    intro m
    set Fm : ℂ → ℂ := fun z => -((z + (m : ℂ)) ^ (-s))
    have hdiff : DifferentiableOn ℂ Fm {z : ℂ | 0 < z.re} := by
      intro z hz
      have hslit : z + (m : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by have hz' : 0 < z.re := hz; have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; simp only [add_re, natCast_re]; linarith))
      exact (((differentiableAt_id.add_const (m : ℂ)).cpow_const hslit).neg).differentiableWithinAt
    have hder : deriv Fm (x : ℂ) = s * ((x : ℂ) + (m : ℂ)) ^ (-(s + 1)) := by
      have hslit : (x : ℂ) + (m : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; simp only [add_re, ofReal_re, natCast_re]; linarith))
      have hd : HasDerivAt Fm (-((-s) * ((x : ℂ) + (m : ℂ)) ^ (-s - 1) * 1)) (x : ℂ) :=
        (((hasDerivAt_id (x : ℂ)).add_const (m : ℂ)).cpow_const hslit).neg
      rw [hd.deriv]
      have : -s - 1 = -(s + 1) := by ring
      rw [this]; ring
    set K : ℝ := (x - 1 / 2) ^ (-s.re) * Real.exp (Real.pi * |s.im|)
    have hres := strip_delta_integral (F := Fm) (x := (x : ℂ)) (C := K) (N := 0)
      (by simpa using hx) (by positivity) hdiff fun z h1 _ => by
        simp only [Fm, norm_neg, pow_zero, mul_one, K]
        refine norm_cpow_neg_le (by linarith) ?_ hs
        have h1' : x - 1 / 2 ≤ z.re := h1
        simp only [add_re, natCast_re]
        linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [hder] at hres
    refine (integral_congr_ae ?_).trans hres
    filter_upwards with t
    simp only [Fm, Nat.cast_add, Nat.cast_one]
    have e1 : (x : ℂ) + 1 / 2 + (t : ℂ) * I + (m : ℂ) =
        -1 / 2 + (t : ℂ) * I + (x : ℂ) + ((m : ℂ) + 1) := by ring
    have e2 : (x : ℂ) - 1 / 2 + (t : ℂ) * I + (m : ℂ) =
        -1 / 2 + (t : ℂ) * I + (x : ℂ) + (m : ℂ) := by ring
    rw [e1, e2]; ring
  have hint : ∀ m : ℕ, Integrable (fun t : ℝ =>
      (-1 / 2 + (t : ℂ) * I + (x : ℂ) + (m : ℂ)) ^ (-s) * (rho t : ℂ)) := by
    intro m
    set K : ℝ := (x - 1 / 2) ^ (-s.re) * Real.exp (Real.pi * |s.im|)
    refine (integrable_rho.const_mul K).mono' ?_ ?_
    · refine (Continuous.mul ?_ (Complex.continuous_ofReal.comp rho_continuous)).aestronglyMeasurable
      refine continuous_iff_continuousAt.mpr fun t => ?_
      exact ((by fun_prop : Continuous fun u : ℝ =>
        -1 / 2 + (u : ℂ) * I + (x : ℂ) + (m : ℂ)).continuousAt).cpow continuousAt_const
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          simp; linarith)))
    · filter_upwards with t
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho_nonneg t)]
      exact mul_le_mul_of_nonneg_right
        (norm_cpow_neg_le (by linarith) (by simp; linarith [Nat.cast_nonneg (α := ℝ) m]) hs)
        (rho_nonneg t)
  set I0 : ℂ := ∫ t : ℝ, (-1 / 2 + (t : ℂ) * I + (x : ℂ)) ^ (-s) * (rho t : ℂ)
  have htele : ∀ M : ℕ, ∑ m ∈ Finset.range M, s * ((x : ℂ) + (m : ℂ)) ^ (-(s + 1)) =
      I0 - ∫ t : ℝ, (-1 / 2 + (t : ℂ) * I + (x : ℂ) + (M : ℂ)) ^ (-s) * (rho t : ℂ) := by
    intro M
    induction M with
    | zero => simp [I0]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, ← hterm M]
      have hsub : ∫ t : ℝ, ((-1 / 2 + (t : ℂ) * I + (x : ℂ) + (M : ℂ)) ^ (-s) -
          (-1 / 2 + (t : ℂ) * I + (x : ℂ) + ((M + 1 : ℕ) : ℂ)) ^ (-s)) * (rho t : ℂ) =
          (∫ t : ℝ, (-1 / 2 + (t : ℂ) * I + (x : ℂ) + (M : ℂ)) ^ (-s) * (rho t : ℂ)) -
          (∫ t : ℝ, (-1 / 2 + (t : ℂ) * I + (x : ℂ) + ((M + 1 : ℕ) : ℂ)) ^ (-s) * (rho t : ℂ)) := by
        simp_rw [sub_mul]; exact integral_sub (hint M) (hint (M + 1))
      rw [hsub]; ring
  -- Tail → 0 as M → ∞
  have htail : Tendsto (fun M : ℕ =>
      ∫ t : ℝ, (-1 / 2 + (t : ℂ) * I + (x : ℂ) + (M : ℂ)) ^ (-s) * (rho t : ℂ))
      atTop (nhds 0) := by
    have hbd : Tendsto (fun M : ℕ =>
        (x - 1 / 2 + (M : ℝ)) ^ (-s.re) * Real.exp (Real.pi * |s.im|)) atTop (nhds 0) := by
      have h1 : Tendsto (fun M : ℕ => (x - 1 / 2 + (M : ℝ)) ^ (-s.re)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hs).comp
          (tendsto_atTop_add_const_left atTop (x - 1 / 2) tendsto_natCast_atTop_atTop)
      simpa using h1.mul_const (Real.exp (Real.pi * |s.im|))
    refine squeeze_zero_norm (fun M => ?_) hbd
    calc ‖∫ t : ℝ, (-1 / 2 + (t : ℂ) * I + (x : ℂ) + (M : ℂ)) ^ (-s) * (rho t : ℂ)‖
        ≤ ∫ t : ℝ, ((x - 1 / 2 + (M : ℝ)) ^ (-s.re) * Real.exp (Real.pi * |s.im|)) * rho t := by
          refine norm_integral_le_of_norm_le (integrable_rho.const_mul _) ?_
          filter_upwards with t
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho_nonneg t)]
          exact mul_le_mul_of_nonneg_right
            (norm_cpow_neg_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (by simp; linarith) hs)
            (rho_nonneg t)
      _ = (x - 1 / 2 + (M : ℝ)) ^ (-s.re) * Real.exp (Real.pi * |s.im|) := by
          rw [integral_const_mul, integral_rho, mul_one]
  -- Summability of (x + m)^(-(s + 1)) (since Re(s + 1) > 1)
  have hsum : Summable (fun m : ℕ => ((x : ℂ) + (m : ℂ)) ^ (-(s + 1))) := by
    have hp : 1 < (s + 1).re := by simp; linarith
    have hreal : Summable (fun m : ℕ => ((m : ℝ) ^ (-(s + 1).re))) := by
      simpa [Real.rpow_neg] using (Real.summable_nat_rpow_inv.mpr hp)
    refine Summable.of_norm_bounded_eventually_nat
      (hreal.mul_right (Real.exp (Real.pi * |(s + 1).im|))) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
    exact norm_cpow_neg_le hmpos (by simp; linarith) (by linarith)
  have hlim : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, s * ((x : ℂ) + (m : ℂ)) ^ (-(s + 1)))
      atTop (nhds (s * ∑' m : ℕ, ((x : ℂ) + (m : ℂ)) ^ (-(s + 1)))) :=
    (hsum.mul_left s).hasSum.tendsto_sum_nat.trans (by rw [tsum_mul_left])
  have hlim2 : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, s * ((x : ℂ) + (m : ℂ)) ^ (-(s + 1)))
      atTop (nhds I0) := by
    simp_rw [htele]; simpa using tendsto_const_nhds.sub htail
  exact tendsto_nhds_unique hlim2 hlim

theorem integral_inv_one :
    ∫ t : ℝ, (-1 / 2 + (t : ℂ) * I + 1)⁻¹ * (rho t : ℂ) = (Real.pi : ℂ) ^ 2 / 6 := by
  have h := integral_hurwitz_zeta (s := 1) (x := 1) (by simp) (by norm_num)
  simp only [cpow_neg_one, one_mul, ofReal_one] at h
  rw [h]
  have hz : HasSum (fun m : ℕ => (1 / ((m + 1 : ℕ) : ℝ) ^ 2 : ℝ)) (Real.pi ^ 2 / 6) :=
    (_root_.hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _).mpr <| by
      have hsh : ∀ M : ℕ, ∑ m ∈ Finset.range M, (1 / ((m + 1 : ℕ) : ℝ) ^ 2) =
          ∑ n ∈ Finset.range (M + 1), (1 / (n : ℝ) ^ 2) := by
        intro M; rw [Finset.sum_range_succ']; simp
      simp_rw [hsh]
      exact hasSum_zeta_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hzc : HasSum (fun m : ℕ => ((1 : ℂ) + (m : ℂ)) ^ (-(1 + 1 : ℂ))) ((Real.pi : ℂ) ^ 2 / 6) := by
    have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp hz.tendsto_sum_nat
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · convert h1 using 1
      · ext M; simp only [Function.comp_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have : -(1 + 1 : ℂ) = ((-2 : ℤ) : ℂ) := by norm_num
        rw [this, Complex.cpow_intCast, zpow_neg, zpow_two]
        push_cast; rw [one_div, sq, add_comm (1 : ℂ) (m : ℂ)]
      · push_cast; rfl
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hz.summable
      have : -(1 + 1 : ℂ) = ((-2 : ℤ) : ℂ) := by norm_num
      rw [this, Complex.cpow_intCast, zpow_neg, norm_inv, zpow_two, ← sq, norm_pow]
      have hmn : ‖(1 : ℂ) + (m : ℂ)‖ = (m + 1 : ℝ) := by
        rw [show (1 : ℂ) + (m : ℂ) = ((m + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hmn, one_div]; push_cast; rfl
  exact hzc.tsum_eq

/-- Scalar Balakrishnan identity: `(sin(π s)/π) ∫_{0}^{∞} t^(-s) (a + t)⁻¹ dt = a^(-s)`
for `0 < Re s < 1` and `0 < Re a`. -/
theorem scalar_balakrishnan {s a : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) (ha : 0 < a.re) :
    Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-s) * (a + (t : ℂ))⁻¹ = a ^ (-s) := by
  -- Step 1: Beta-integral computation at a = 1 via substitution x = 1 / (1 + t)
  have h_one : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-s) * (1 + (t : ℂ))⁻¹ =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) := by
    have hbeta : Complex.betaIntegral s (1 - s) =
        (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) := by
      have h1 := Complex.Gamma_mul_Gamma_eq_betaIntegral hs0 (show 0 < (1 - s).re by simp; linarith)
      rw [add_sub_cancel, Complex.Gamma_one, one_mul, Complex.Gamma_mul_Gamma_one_sub] at h1
      exact h1.symm
    rw [← hbeta, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    -- Map t ∈ Ioi 0 ↦ x = (1 + t)⁻¹ ∈ Ioo 0 1, with |deriv| = (1 + t)⁻²
    set φ : ℝ → ℝ := fun t => (1 + t)⁻¹
    have hφ_im : φ '' Ioi 0 = Ioo 0 1 := by
      ext x; simp only [φ, mem_image, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩
      · rintro ⟨hx0, hx1⟩
        refine ⟨x⁻¹ - 1, sub_pos.mpr ((one_lt_inv₀ hx0).mpr hx1), ?_⟩
        rw [add_sub_cancel, inv_inv]
    have hφ_inj : InjOn φ (Ioi 0) := fun t₁ _ t₂ _ h => add_left_cancel (inv_inj.mp h)
    have hφ_der : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-(1 + t) ^ (-2 : ℤ)) (Ioi 0) t := by
      intro t ht
      have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by simpa using (hasDerivAt_id t).const_add 1
      have h2 := h1.inv (by linarith [show 0 < t from ht] : (1 + t : ℝ) ≠ 0)
      refine h2.hasDerivWithinAt.congr_deriv ?_
      rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]; ring
    rw [← hφ_im, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hφ_der hφ_inj]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [mem_Ioi] at ht
    have h1t : 0 < 1 + t := by linarith
    have habs : |-(1 + t) ^ (-2 : ℤ)| = ((1 + t) ^ 2)⁻¹ := by
      rw [abs_neg, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast,
        abs_of_pos (by positivity)]
    rw [habs, Complex.real_smul]
    have hsub : (1 : ℂ) - ((φ t : ℝ) : ℂ) = ((t / (1 + t) : ℝ) : ℂ) := by
      simp only [φ]; push_cast
      have : (1 : ℂ) + (t : ℂ) ≠ 0 := by exact_mod_cast h1t.ne'
      field_simp; ring
    rw [hsub]
    simp only [φ]
    rw [show (1 - s - 1 : ℂ) = -s by ring]
    have e1 : (((1 + t)⁻¹ : ℝ) : ℂ) ^ (s - 1) = ((1 + t : ℝ) : ℂ) ^ (1 - s) := by
      rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
        if_neg (by rw [Complex.arg_ofReal_of_nonneg h1t.le]; exact Real.pi_ne_zero.symm),
        ← Complex.cpow_neg, neg_sub]
    have e2 : ((t / (1 + t) : ℝ) : ℂ) ^ (-s) =
        (t : ℂ) ^ (-s) * ((1 + t : ℝ) : ℂ) ^ s := by
      rw [show ((t / (1 + t) : ℝ) : ℂ) = (t : ℂ) * (((1 + t)⁻¹ : ℝ) : ℂ) by
          push_cast; rw [div_eq_mul_inv],
        Complex.mul_cpow_ofReal_nonneg ht.le (inv_nonneg.mpr h1t.le),
        Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
        if_neg (by rw [Complex.arg_ofReal_of_nonneg h1t.le]; exact Real.pi_ne_zero.symm),
        ← Complex.cpow_neg, neg_neg]
    rw [e1, e2]
    have e3 : ((1 + t : ℝ) : ℂ) ^ (1 - s) * ((1 + t : ℝ) : ℂ) ^ s = ((1 + t : ℝ) : ℂ) := by
      rw [← Complex.cpow_add _ _ (by exact_mod_cast h1t.ne'), sub_add_cancel, Complex.cpow_one]
    have hcne : ((1 + t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1t.ne'
    have hmul : (((((1 + t) ^ 2)⁻¹ : ℝ) : ℂ)) * (((1 + t : ℝ) : ℂ) ^ (1 - s) *
        ((t : ℂ) ^ (-s) * ((1 + t : ℝ) : ℂ) ^ s)) =
        (t : ℂ) ^ (-s) * (((((1 + t) ^ 2)⁻¹ : ℝ) : ℂ) *
          (((1 + t : ℝ) : ℂ) ^ (1 - s) * ((1 + t : ℝ) : ℂ) ^ s)) := by ring
    rw [hmul, e3]; push_cast
    have hcne' : (1 : ℂ) + (t : ℂ) ≠ 0 := by exact_mod_cast h1t.ne'
    field_simp
  -- Step 2: Positive real r > 0 by scaling t = r * u
  have h_real : ∀ r : ℝ, 0 < r →
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-s) * ((r : ℂ) + (t : ℂ))⁻¹ =
        (r : ℂ) ^ (-s) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s)) := by
    intro r hr
    have him : (fun u : ℝ => r * u) '' Ioi 0 = Ioi 0 := by
      ext t; simp only [mem_image, mem_Ioi]
      exact ⟨fun ⟨u, hu, h⟩ => h ▸ mul_pos hr hu,
        fun ht => ⟨t / r, div_pos ht hr, mul_div_cancel₀ t hr.ne'⟩⟩
    have hder : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u => r * u) r (Ioi 0) u :=
      fun u _ => (by simpa using (hasDerivAt_id u).const_mul r : HasDerivAt _ r u).hasDerivWithinAt
    have hinj : InjOn (fun u : ℝ => r * u) (Ioi 0) := fun _ _ _ _ h => mul_left_cancel₀ hr.ne' h
    conv_lhs => rw [← him]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj]
    have hcongr : ∫ u in Ioi (0 : ℝ), |r| •
        (((r * u : ℝ) : ℂ) ^ (-s) * ((r : ℂ) + ((r * u : ℝ) : ℂ))⁻¹) =
        (r : ℂ) ^ (-s) * ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (-s) * (1 + (u : ℂ))⁻¹ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      simp only [mem_Ioi] at hu
      rw [abs_of_pos hr, Complex.real_smul, show ((r * u : ℝ) : ℂ) = (r : ℂ) * (u : ℂ) by push_cast; rfl,
        Complex.mul_cpow_ofReal_nonneg hr.le hu.le]
      have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have : ((r : ℂ) + (r : ℂ) * (u : ℂ))⁻¹ = (r : ℂ)⁻¹ * (1 + (u : ℂ))⁻¹ := by
        rw [← mul_inv, mul_add, mul_one]
      rw [this]; field_simp
    rw [hcongr, h_one]
  -- Step 3: Analytic continuation from (0, ∞) to {z : ℂ | 0 < z.re}
  set U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  set L : ℂ → ℂ := fun z => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-s) * (z + (t : ℂ))⁻¹
  have hL_diff : DifferentiableOn ℂ L U := by
    intro z₀ hz₀
    refine DifferentiableAt.differentiableWithinAt ?_
    set δ : ℝ := z₀.re / 2
    have hδ : 0 < δ := half_pos hz₀
    have hbound_int : IntegrableOn (fun t : ℝ => t ^ (-s.re) * (δ + t) ^ (-2 : ℤ)) (Ioi 0) := by
      rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
      refine IntegrableOn.union ?_ ?_
      · have h1 : IntegrableOn (fun t : ℝ => t ^ (-s.re)) (Ioc 0 1) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
            (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -s.re))
        refine (h1.const_mul (δ ^ (-2 : ℤ))).mono'
          (((measurable_id.pow_const (-s.re)).mul
            ((((measurable_const (a := δ)).add measurable_id).pow_const (2 : ℕ)).inv)).aestronglyMeasurable) ?_
        refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
        have ht0 : 0 < t := ht.1
        have hdt : 0 < δ + t := by linarith
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (zpow_nonneg hdt.le _))]
        have hle : (δ + t) ^ (-2 : ℤ) ≤ δ ^ (-2 : ℤ) := by
          simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hδ.le (by linarith) 2)
        exact (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht0.le _)).trans_eq (mul_comm _ _)
      · have h2 : IntegrableOn (fun t : ℝ => t ^ (-s.re - 2)) (Ioi 1) :=
          integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
        refine h2.mono'
          (((measurable_id.pow_const (-s.re)).mul
            ((((measurable_const (a := δ)).add measurable_id).pow_const (2 : ℕ)).inv)).aestronglyMeasurable) ?_
        refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 1 < t) => ?_
        have ht0 : 0 < t := by linarith
        have hdt : 0 < δ + t := by linarith
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (zpow_nonneg hdt.le _)),
          Real.rpow_sub ht0, Real.rpow_two, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht0.le _)
        simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ ht0.le (by linarith) 2)
    have hF_int : ∀ z ∈ Metric.ball z₀ δ,
        IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s) * (z + (t : ℂ))⁻¹) (Ioi 0) := by
      intro z hz
      have hzre : δ ≤ z.re := by
        have hdist : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
        have : |z.re - z₀.re| < δ := (Complex.abs_re_le_norm (z - z₀)).trans_lt hdist
        have hz₀' : 0 < z₀.re := hz₀
        rw [abs_lt] at this; simp only [δ] at this ⊢; linarith
      have hdom : IntegrableOn (fun t : ℝ => t ^ (-s.re) * (δ + t)⁻¹) (Ioi 0) := by
        rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
        refine IntegrableOn.union ?_ ?_
        · have h1 : IntegrableOn (fun t : ℝ => t ^ (-s.re)) (Ioc 0 1) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
              (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -s.re))
          refine (h1.const_mul δ⁻¹).mono'
            (((measurable_id.pow_const (-s.re)).mul
              ((measurable_const.add measurable_id).inv)).aestronglyMeasurable) ?_
          refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
          have ht0 : 0 < t := ht.1
          have hdt : 0 < δ + t := by linarith
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (inv_nonneg.mpr hdt.le)),
            mul_comm δ⁻¹]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hδ (by linarith)) (Real.rpow_nonneg ht0.le _)
        · refine (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) zero_lt_one).mono'
            (((measurable_id.pow_const (-s.re)).mul
              ((measurable_const.add measurable_id).inv)).aestronglyMeasurable) ?_
          refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 1 < t) => ?_
          have ht0 : 0 < t := by linarith
          have hdt : 0 < δ + t := by linarith
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (inv_nonneg.mpr hdt.le)),
            Real.rpow_sub ht0, Real.rpow_one, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ ht0 (by linarith)) (Real.rpow_nonneg ht0.le _)
      refine hdom.mono' ?_ ?_
      · refine (ContinuousOn.mul ?_ ?_).aestronglyMeasurable measurableSet_Ioi
        · exact fun t (ht : 0 < t) => (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
            (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using ht)))).continuousWithinAt
        · exact ContinuousOn.inv₀ (continuousOn_const.add Complex.continuous_ofReal.continuousOn)
            fun t (ht : 0 < t) => by intro h; have := congr_arg Complex.re h; simp at this; linarith
      · refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) => ?_
        rw [norm_mul, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos ht,
          neg_re]
        gcongr
        exact (show δ + t ≤ (z + (t : ℂ)).re by simp; linarith).trans (Complex.re_le_norm _)
    have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z (t : ℝ) => (t : ℂ) ^ (-s) * (z + (t : ℂ))⁻¹)
      (F' := fun z (t : ℝ) => -((t : ℂ) ^ (-s) * ((z + (t : ℂ)) ^ 2)⁻¹))
      (Metric.ball_mem_nhds z₀ hδ)
      (Eventually.of_forall fun z =>
        ((Complex.measurable_ofReal.pow_const (-s)).mul
          ((measurable_const.add Complex.measurable_ofReal).inv)).aestronglyMeasurable)
      (hF_int z₀ (Metric.mem_ball_self hδ))
      ?_ ?_ hbound_int ?_
    · exact hhd.2.differentiableAt
    · refine (ContinuousOn.neg (ContinuousOn.mul
        (fun t (ht : 0 < t) => (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using ht)))).continuousWithinAt)
        (ContinuousOn.inv₀ ((continuousOn_const.add Complex.continuous_ofReal.continuousOn).pow 2)
          (fun t (ht : 0 < t) => pow_ne_zero 2 (by
            have hz₀' : 0 < z₀.re := hz₀
            intro h; have := congr_arg Complex.re h; simp at this; linarith))))).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) z hz => ?_
      have hdist : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
      have hzre : δ ≤ z.re := by
        have : |z.re - z₀.re| < δ := (Complex.abs_re_le_norm (z - z₀)).trans_lt hdist
        have hz₀' : 0 < z₀.re := hz₀
        rw [abs_lt] at this; simp only [δ] at this ⊢; linarith
      rw [norm_neg, norm_mul, norm_inv, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos ht,
        neg_re, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
      gcongr
      exact (show δ + t ≤ (z + (t : ℂ)).re by simp; linarith).trans (Complex.re_le_norm _)
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) z hz => ?_
      have hdist : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
      have hzre : δ ≤ z.re := by
        have : |z.re - z₀.re| < δ := (Complex.abs_re_le_norm (z - z₀)).trans_lt hdist
        have hz₀' : 0 < z₀.re := hz₀
        rw [abs_lt] at this; simp only [δ] at this ⊢; linarith
      have hne : z + (t : ℂ) ≠ 0 := by intro h; have := congr_arg Complex.re h; simp at this; linarith
      have h0 : HasDerivAt (fun w : ℂ => (w + (t : ℂ))⁻¹) (-1 / (z + (t : ℂ)) ^ 2) z :=
        HasDerivAt.inv (c := fun w : ℂ => w + (t : ℂ)) ((hasDerivAt_id z).add_const (t : ℂ)) hne
      exact (h0.const_mul ((t : ℂ) ^ (-s))).congr_deriv (by rw [neg_div, one_div, mul_neg])
  set LHS : ℂ → ℂ := fun z => Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ) * L z
  set RHS : ℂ → ℂ := fun z => z ^ (-s)
  have hLHS_an : AnalyticOnNhd ℂ LHS U :=
    DifferentiableOn.analyticOnNhd (hL_diff.const_mul _) hU_open
  have hRHS_an : AnalyticOnNhd ℂ RHS U :=
    DifferentiableOn.analyticOnNhd (fun z (hz : 0 < z.re) => (differentiableAt_id.cpow_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl hz))).differentiableWithinAt) hU_open
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
    intro h; rw [Complex.sin_eq_zero_iff] at h
    rcases h with ⟨k, hk⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsk : s = (k : ℂ) := mul_left_cancel₀ hpi (by linear_combination hk)
    have hre : s.re = (k : ℝ) := by simp [hsk]
    have : (0 : ℤ) < k := by exact_mod_cast (hre ▸ hs0 : (0 : ℝ) < k)
    have : k < (1 : ℤ) := by exact_mod_cast (hre ▸ hs1 : (k : ℝ) < 1)
    omega
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfreq : ∃ᶠ z in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, LHS z = RHS z := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    rcases hV with ⟨W, hW_open, h1W, hsub⟩
    rcases Metric.isOpen_iff.mp hW_open 1 h1W with ⟨ε, hε, hball⟩
    set r : ℝ := 1 + min (ε / 2) (1 / 2)
    have hr_pos : 0 < r := by positivity
    have hr_mem : (r : ℂ) ∈ W ∩ {(1 : ℂ)}ᶜ := by
      refine ⟨hball ?_, ?_⟩
      · rw [Metric.mem_ball, Complex.dist_eq, show (r : ℂ) - 1 = ((min (ε / 2) (1 / 2) : ℝ) : ℂ) by
          simp [r], Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      · simp only [mem_compl_iff, mem_singleton_iff]
        intro h; have : r = 1 := Complex.ofReal_injective h
        have : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
        linarith [show r - 1 = min (ε / 2) (1 / 2) by simp [r]]
    refine ⟨(r : ℂ), hsub hr_mem, ?_⟩
    simp only [LHS, RHS, L, h_real r hr_pos]
    field_simp
  exact hLHS_an.eqOn_of_preconnected_of_frequently_eq hRHS_an hU_conn (by simp [U]) hfreq ha

/-- Scalar logarithm resolvent integral: `∫_{0}^{∞} ((1 + t)⁻¹ - (a + t)⁻¹) dt = log a`
for `0 < Re a`. -/
theorem scalar_log_integral {a : ℂ} (ha : 0 < a.re) :
    ∫ t in Ioi (0 : ℝ), (((1 + t : ℝ) : ℂ)⁻¹ - (a + (t : ℂ))⁻¹) = Complex.log a := by
  set F : ℝ → ℂ := fun t => Complex.log ((1 + t : ℝ) : ℂ) - Complex.log (a + (t : ℂ))
  have hslit_a : ∀ t : ℝ, 0 ≤ t → a + (t : ℂ) ∈ Complex.slitPlane :=
    fun t ht => Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hslit_1 : ∀ t : ℝ, 0 ≤ t → ((1 + t : ℝ) : ℂ) ∈ Complex.slitPlane :=
    fun t ht => Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt (ContinuousAt.sub ?_ ?_)
    · exact ContinuousAt.comp (g := Complex.log) (f := fun u : ℝ => ((1 + u : ℝ) : ℂ))
        (Complex.hasDerivAt_log (hslit_1 0 le_rfl)).continuousAt
        (by fun_prop : Continuous fun u : ℝ => ((1 + u : ℝ) : ℂ)).continuousAt
    · exact ContinuousAt.comp (g := Complex.log) (f := fun u : ℝ => a + (u : ℂ))
        (Complex.hasDerivAt_log (hslit_a 0 le_rfl)).continuousAt
        (by fun_prop : Continuous fun u : ℝ => a + (u : ℂ)).continuousAt
  have hder : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt F ((((1 + t : ℝ) : ℂ)⁻¹ - (a + (t : ℂ))⁻¹)) t := by
    intro t ht
    have d1 : HasDerivAt (fun u : ℝ => ((1 + u : ℝ) : ℂ)) 1 t := by
      simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).ofReal_comp
    have d2 : HasDerivAt (fun u : ℝ => a + (u : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_add a
    have l1 : HasDerivAt (fun u : ℝ => Complex.log ((1 + u : ℝ) : ℂ)) (((1 + t : ℝ) : ℂ)⁻¹ * 1) t :=
      HasDerivAt.comp t (Complex.hasDerivAt_log (hslit_1 t ht.le)) d1
    have l2 : HasDerivAt (fun u : ℝ => Complex.log (a + (u : ℂ))) ((a + (t : ℂ))⁻¹ * 1) t :=
      HasDerivAt.comp t (Complex.hasDerivAt_log (hslit_a t ht.le)) d2
    rw [mul_one] at l1 l2
    exact l1.sub l2
  have hint : IntegrableOn (fun t : ℝ => (((1 + t : ℝ) : ℂ)⁻¹ - (a + (t : ℂ))⁻¹)) (Ioi 0) := by
    set m : ℝ := min 1 a.re
    have hm : 0 < m := lt_min zero_lt_one ha
    have hdom : IntegrableOn (fun t : ℝ => ‖a - 1‖ * (m + t) ^ (-2 : ℤ)) (Ioi 0) := by
      have h1 : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Ioi m) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) hm
      have h2 : IntegrableOn (fun t : ℝ => (m + t) ^ (-2 : ℤ)) (Ioi 0) := by
        have htr : Integrable (fun t : ℝ => Set.indicator (Ioi m) (fun u => u ^ (-2 : ℝ)) (m + t)) :=
          (integrable_indicator_iff measurableSet_Ioi |>.mpr h1).comp_add_left m
        refine (integrable_indicator_iff measurableSet_Ioi).mp (htr.congr (Eventually.of_forall fun t => ?_))
        by_cases ht : 0 < t
        · have hmt : m < m + t := by linarith
          have ht' : t ∈ Ioi (0 : ℝ) := ht
          have hmt' : m + t ∈ Ioi m := hmt
          dsimp only
          rw [Set.indicator_of_mem hmt', Set.indicator_of_mem ht', ← Real.rpow_intCast]; norm_cast
        · have hmt : m + t ∉ Ioi m := by simp; linarith
          have ht' : t ∉ Ioi (0 : ℝ) := ht
          dsimp only
          rw [Set.indicator_of_notMem hmt, Set.indicator_of_notMem ht']
      exact h2.const_mul ‖a - 1‖
    refine hdom.mono' ?_ ?_
    · refine (ContinuousOn.sub ?_ ?_).aestronglyMeasurable measurableSet_Ioi
      · exact ContinuousOn.inv₀ (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).continuousOn
          fun t (ht : 0 < t) => Complex.ofReal_ne_zero.mpr (by linarith)
      · exact ContinuousOn.inv₀ (continuousOn_const.add Complex.continuous_ofReal.continuousOn)
          fun t (ht : 0 < t) => by intro h; have := congr_arg Complex.re h; simp at this; linarith
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) => ?_
      have h1ne : ((1 + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hane : a + (t : ℂ) ≠ 0 := by intro h; have := congr_arg Complex.re h; simp at this; linarith
      have heq : (((1 + t : ℝ) : ℂ)⁻¹ - (a + (t : ℂ))⁻¹) =
          (a - 1) / (((1 + t : ℝ) : ℂ) * (a + (t : ℂ))) := by
        field_simp; push_cast; ring
      rw [heq, norm_div, norm_mul, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast,
        div_eq_mul_inv]
      gcongr
      rw [sq]
      refine mul_le_mul ?_ ?_ (by positivity) (norm_nonneg _)
      · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith [min_le_left 1 a.re]
      · exact (show m + t ≤ (a + (t : ℂ)).re by simp; linarith [min_le_right 1 a.re]).trans
          (Complex.re_le_norm _)
  have htop : Tendsto F atTop (nhds 0) := by
    have heq : ∀ᶠ t : ℝ in atTop, F t = -Complex.log ((a + (t : ℂ)) / ((1 + t : ℝ) : ℂ)) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have h1p : 0 < 1 + t := by linarith
      simp only [F, show (a + (t : ℂ)) / ((1 + t : ℝ) : ℂ) =
        (a + (t : ℂ)) * (((1 + t)⁻¹ : ℝ) : ℂ) by push_cast; rw [div_eq_mul_inv]]
      have harg : ((a + (t : ℂ)) * (((1 + t)⁻¹ : ℝ) : ℂ)).arg = (a + (t : ℂ)).arg :=
        Complex.arg_mul_real (inv_pos.mpr h1p) (a + (t : ℂ))
      apply Complex.ext
      · have hane : ‖a + (t : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (by
          intro h; have := congr_arg Complex.re h; simp at this; linarith)
        simp only [sub_re, neg_re, Complex.log_re, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg h1p.le, Real.norm_of_nonneg (inv_nonneg.mpr h1p.le),
          Real.log_mul hane (inv_pos.mpr h1p).ne', Real.log_inv]
        ring
      · rw [sub_im, neg_im, Complex.log_im, Complex.log_im, Complex.log_im, harg,
          Complex.arg_ofReal_of_nonneg h1p.le, zero_sub]
    have hq : Tendsto (fun t : ℝ => (a + (t : ℂ)) / ((1 + t : ℝ) : ℂ)) atTop (nhds 1) := by
      have h1 : Tendsto (fun t : ℝ => 1 + (a - 1) / ((1 + t : ℝ) : ℂ)) atTop (nhds (1 + 0)) := by
        refine tendsto_const_nhds.add ?_
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have : Tendsto (fun t : ℝ => ‖a - 1‖ / (1 + t)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop 1 tendsto_id)
        refine this.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        have h1p : 0 < 1 + t := by linarith
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h1p.le]
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have hne : ((1 + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      field_simp; push_cast; ring
    have hlog := (((Complex.hasDerivAt_log Complex.one_mem_slitPlane).continuousAt).tendsto.comp hq).neg
    simp only [Complex.log_one, neg_zero] at hlog
    exact hlog.congr' (heq.mono fun t h => h.symm)
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hder hint htop]
  simp [F]

/-- Logarithmic derivative of `Real.Gamma` as Gauss's digamma limit for `0 < x`. -/
theorem digamma_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun M : ℕ => Real.log (M : ℝ) - ∑ m ∈ Finset.range M, (x + (m : ℝ))⁻¹)
      atTop (nhds (deriv Real.Gamma x / Real.Gamma x)) := by
  set δ : ℝ := x / 2
  have hδ : 0 < δ := half_pos hx
  set g : ℕ → ℝ → ℝ := fun M y => Real.log (y.GammaSeq M)
  set g' : ℕ → ℝ → ℝ := fun M y =>
    Real.log (M : ℝ) - ∑ m ∈ Finset.range (M + 1), (y + (m : ℝ))⁻¹
  have hgs_pos : ∀ M ≥ 1, ∀ y : ℝ, 0 < y → 0 < y.GammaSeq M := by
    intro M hM y hy
    unfold Real.GammaSeq
    refine div_pos (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hM) y)
      (Nat.cast_pos.mpr (Nat.factorial_pos M))) ?_
    exact Finset.prod_pos fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hg_der : ∀ M ≥ 1, ∀ y : ℝ, 0 < y → HasDerivAt (g M) (g' M y) y := by
    intro M hM y hy
    have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hge : ∀ᶠ z : ℝ in nhds y, g M z =
        z * Real.log (M : ℝ) + Real.log (M.factorial : ℝ) -
          ∑ m ∈ Finset.range (M + 1), Real.log (z + (m : ℝ)) := by
      filter_upwards [lt_mem_nhds hy] with z hz
      simp only [g, Real.GammaSeq]
      have hp1 : 0 < (M : ℝ) ^ z := Real.rpow_pos_of_pos hMp z
      have hp2 : 0 < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
      have hp3 : ∀ m ∈ Finset.range (M + 1), z + (m : ℝ) ≠ 0 :=
        fun m _ => (by linarith [Nat.cast_nonneg (α := ℝ) m] : 0 < z + m).ne'
      rw [Real.log_div (mul_pos hp1 hp2).ne' (Finset.prod_ne_zero_iff.mpr hp3),
        Real.log_mul hp1.ne' hp2.ne', Real.log_rpow hMp, Real.log_prod hp3]
    have hd1 : HasDerivAt (fun z : ℝ => z * Real.log (M : ℝ) + Real.log (M.factorial : ℝ))
        (Real.log (M : ℝ)) y := by
      simpa using ((hasDerivAt_id y).mul_const (Real.log (M : ℝ))).add_const (Real.log (M.factorial : ℝ))
    have hd2 : HasDerivAt (fun z : ℝ => ∑ m ∈ Finset.range (M + 1), Real.log (z + (m : ℝ)))
        (∑ m ∈ Finset.range (M + 1), (y + (m : ℝ))⁻¹) y := by
      simpa using HasDerivAt.fun_sum fun (m : ℕ) (_ : m ∈ Finset.range (M + 1)) =>
        ((hasDerivAt_id y).add_const (m : ℝ)).log (show y + (m : ℝ) ≠ 0 by
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith)
    exact (hd1.sub hd2).congr_of_eventuallyEq hge
  -- Uniform convergence of g' M on ball x δ via telescoping step d_M(y) = log((M+1)/M) - 1/(y+M+1)
  set d : ℕ → ℝ → ℝ := fun k y =>
    Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) - (y + ((k + 2 : ℕ) : ℝ))⁻¹
  have hd_step : ∀ k : ℕ, ∀ y : ℝ, g' (k + 2) y - g' (k + 1) y = d k y := by
    intro k y
    simp only [g', d, Finset.sum_range_succ]
    have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    rw [Real.log_div h2.ne' h1.ne']; push_cast; ring
  have hd_bound : ∀ k : ℕ, ∀ y ∈ Metric.ball x δ,
      ‖d k y‖ ≤ (2 + x + δ) / ((k + 1 : ℝ) ^ 2) := by
    intro k y hy
    have hyb : δ < y ∧ y < x + δ := by
      have := Metric.mem_ball.mp hy; rw [Real.dist_eq, abs_lt] at this
      exact ⟨by linarith [show δ = x / 2 from rfl], by linarith⟩
    have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hk2 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
    have hyk : 0 < y + (k + 2 : ℝ) := by linarith
    have hlog_hi : Real.log ((k + 2 : ℝ) / (k + 1 : ℝ)) ≤ 1 / (k + 1 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
      have heq : (k + 2 : ℝ) / (k + 1 : ℝ) - 1 = 1 / (k + 1 : ℝ) := by field_simp; ring
      linarith
    have hlog_lo : ((k : ℝ) + 2)⁻¹ ≤ Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk1 hk2)
      rw [Real.log_div hk1.ne' hk2.ne'] at h1
      have heq : ((k : ℝ) + 1) / ((k : ℝ) + 2) - 1 = -((k : ℝ) + 2)⁻¹ := by field_simp; ring
      rw [Real.log_div hk2.ne' hk1.ne']; linarith
    have hd_eq : d k y = Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) - (y + ((k : ℝ) + 2))⁻¹ := by
      simp [d]
    rw [hd_eq, Real.norm_eq_abs, abs_le]
    constructor
    · have h0 : (y + ((k : ℝ) + 2))⁻¹ ≤ ((k : ℝ) + 2)⁻¹ := inv_anti₀ hk2 (by linarith)
      have hpos : 0 ≤ (2 + x + δ) / ((k : ℝ) + 1) ^ 2 := by positivity
      linarith
    · calc Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) - (y + ((k : ℝ) + 2))⁻¹
          ≤ 1 / ((k : ℝ) + 1) - 1 / (y + ((k : ℝ) + 2)) := by rw [one_div (y + _)]; linarith
        _ = (y + 1) / ((k + 1 : ℝ) * (y + (k + 2 : ℝ))) := by field_simp; ring
        _ ≤ (2 + x + δ) / (k + 1 : ℝ) ^ 2 := by
            rw [sq]
            refine div_le_div₀ (by positivity) (by linarith) (by positivity) ?_
            exact mul_le_mul_of_nonneg_left (by linarith) hk1.le
  have hsum_u : Summable (fun k : ℕ => (2 + x + δ) / (k + 1 : ℝ) ^ 2) := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
    have h2 : Summable (fun k : ℕ => (1 : ℝ) / (k + 1 : ℝ) ^ 2) := by
      simpa using (summable_nat_add_iff 1).mpr h1
    simpa [div_eq_mul_inv, mul_comm] using h2.mul_left (2 + x + δ)
  set ψlim : ℝ → ℝ := fun y => g' 1 y + ∑' k : ℕ, d k y
  have hunif : TendstoUniformlyOn (fun k => g' (k + 1)) ψlim atTop (Metric.ball x δ) := by
    have hts := tendstoUniformlyOn_tsum_nat hsum_u hd_bound
    have htel : ∀ K : ℕ, ∀ y : ℝ, g' (K + 1) y = g' 1 y + ∑ k ∈ Finset.range K, d k y := by
      intro K y; induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ, ← hd_step K y]; linarith
    rw [Metric.tendstoUniformlyOn_iff] at hts ⊢
    intro ε hε
    filter_upwards [hts ε hε] with K hK y hy
    simpa [ψlim, htel K y, dist_eq_norm] using hK y hy
  have hg_pt : ∀ y ∈ Metric.ball x δ, Tendsto (fun k => g (k + 1) y) atTop
      (nhds (Real.log (Real.Gamma y))) := by
    intro y hy
    have hyp : 0 < y := by
      have := Metric.mem_ball.mp hy; rw [Real.dist_eq, abs_lt] at this; linarith [show δ = x / 2 from rfl]
    exact ((Real.continuousAt_log (Real.Gamma_pos_of_pos hyp).ne').tendsto.comp
      (Real.GammaSeq_tendsto_Gamma y)).comp (tendsto_add_atTop_nat 1)
  have hder_lim : HasDerivAt (fun y => Real.log (Real.Gamma y)) (ψlim x) x :=
    hasDerivAt_of_tendstoUniformlyOn (Metric.isOpen_ball) hunif
      (Eventually.of_forall fun k y hy => hg_der (k + 1) (Nat.succ_pos k) y (by
        have := Metric.mem_ball.mp hy; rw [Real.dist_eq, abs_lt] at this; linarith [show δ = x / 2 from rfl]))
      hg_pt (Metric.mem_ball_self hδ)
  have hder_true : HasDerivAt (fun y => Real.log (Real.Gamma y))
      (deriv Real.Gamma x / Real.Gamma x) x :=
    ((Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt).log
      (Real.Gamma_pos_of_pos hx).ne'
  have hψ_eq : ψlim x = deriv Real.Gamma x / Real.Gamma x := hder_lim.unique hder_true
  have hg'_tend : Tendsto (fun k => g' (k + 1) x) atTop (nhds (deriv Real.Gamma x / Real.Gamma x)) :=
    hψ_eq ▸ hunif.tendsto_at (Metric.mem_ball_self hδ)
  -- Shift k + 1 back to M and drop the last (x + M)⁻¹ → 0 term
  have hg'M : Tendsto (fun M => g' M x) atTop (nhds (deriv Real.Gamma x / Real.Gamma x)) :=
    (tendsto_add_atTop_iff_nat 1).mp hg'_tend
  have hlast : Tendsto (fun M : ℕ => (x + (M : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop)
  simpa [g', Finset.sum_range_succ, sub_add_eq_sub_sub] using hg'M.add hlast

/-- Exact digamma identity: for `x > 1 / 2`,
`∫ log(-1/2 + i t + x) ρ(t) dt = Γ'(x) / Γ(x)`. -/
theorem integral_digamma {x : ℝ} (hx : 1 / 2 < x) :
    ∫ t : ℝ, Complex.log (-1 / 2 + (t : ℂ) * I + (x : ℂ)) * (rho t : ℂ) =
      ((deriv Real.Gamma x / Real.Gamma x : ℝ) : ℂ) := by
  have hlog_bound : ∀ a : ℝ, 0 < a → ∀ z : ℂ, a ≤ z.re → z.re ≤ a + 1 →
      ‖Complex.log z‖ ≤ (|Real.log a| + a + 1 + Real.pi) * (1 + |z.im|) := by
    intro a ha z h1 h2
    have hzn_lo : a ≤ ‖z‖ := h1.trans (Complex.re_le_norm z)
    have hzn_hi : ‖z‖ ≤ (a + 1) + |z.im| :=
      (Complex.norm_le_abs_re_add_abs_im z).trans (by rw [abs_of_pos (by linarith)]; gcongr)
    have hlog_abs : |Real.log ‖z‖| ≤ |Real.log a| + (a + 1) + |z.im| := by
      rw [abs_le]; constructor
      · have := Real.log_le_log ha hzn_lo
        linarith [neg_abs_le (Real.log a), abs_nonneg z.im]
      · have := (Real.log_le_sub_one_of_pos (lt_of_lt_of_le ha hzn_lo)).trans
          (by linarith : ‖z‖ - 1 ≤ a + 1 + |z.im|)
        linarith [abs_nonneg (Real.log a)]
    calc ‖Complex.log z‖ ≤ |(Complex.log z).re| + |(Complex.log z).im| := by
          exact Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (|Real.log a| + (a + 1) + |z.im|) + Real.pi := by
          rw [Complex.log_re, Complex.log_im]
          exact add_le_add hlog_abs (Complex.abs_arg_le_pi z)
      _ ≤ (|Real.log a| + a + 1 + Real.pi) * (1 + |z.im|) := by
          nlinarith [abs_nonneg (Real.log a), abs_nonneg z.im, Real.pi_pos]
  have hterm : ∀ m : ℕ,
      ∫ t : ℝ, (Complex.log (-1 / 2 + (t : ℂ) * I + (x : ℂ) + ((m + 1 : ℕ) : ℂ)) -
        Complex.log (-1 / 2 + (t : ℂ) * I + (x : ℂ) + (m : ℂ))) * (rho t : ℂ) =
      ((x : ℂ) + (m : ℂ))⁻¹ := by
    intro m
    set Fm : ℂ → ℂ := fun z => Complex.log (z + (m : ℂ))
    have hdiff : DifferentiableOn ℂ Fm {z : ℂ | 0 < z.re} := by
      intro z hz
      have hz' : 0 < z.re := hz
      have hsl : z + (m : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          simp only [add_re, natCast_re]; linarith))
      have hd : HasDerivAt Fm ((z + (m : ℂ))⁻¹ * 1) z :=
        HasDerivAt.comp z (Complex.hasDerivAt_log hsl) ((hasDerivAt_id z).add_const (m : ℂ))
      exact hd.differentiableAt.differentiableWithinAt
    have hder : deriv Fm (x : ℂ) = ((x : ℂ) + (m : ℂ))⁻¹ := by
      have hsl : (x : ℂ) + (m : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          simp only [add_re, ofReal_re, natCast_re]; linarith))
      have hd : HasDerivAt Fm (((x : ℂ) + (m : ℂ))⁻¹ * 1) (x : ℂ) :=
        HasDerivAt.comp (x : ℂ) (Complex.hasDerivAt_log hsl) ((hasDerivAt_id (x : ℂ)).add_const (m : ℂ))
      rw [hd.deriv, mul_one]
    set a : ℝ := x - 1 / 2 + m
    have ha : 0 < a := by simp only [a]; linarith [Nat.cast_nonneg (α := ℝ) m]
    set K : ℝ := |Real.log a| + a + 1 + Real.pi
    have hres := strip_delta_integral (F := Fm) (x := (x : ℂ)) (C := K) (N := 1)
      (by simpa using hx) (by positivity) hdiff fun z h1 h2 => by
        simpa [Fm, pow_one, K] using hlog_bound a ha (z + (m : ℂ))
          (by simp at h1 ⊢; simp [a]; linarith) (by simp at h2 ⊢; simp [a]; linarith)
    rw [hder] at hres
    refine (integral_congr_ae ?_).trans hres
    filter_upwards with t
    simp only [Fm, Nat.cast_add, Nat.cast_one]
    have e1 : (x : ℂ) + 1 / 2 + (t : ℂ) * I + (m : ℂ) =
        -1 / 2 + (t : ℂ) * I + (x : ℂ) + ((m : ℂ) + 1) := by ring
    have e2 : (x : ℂ) - 1 / 2 + (t : ℂ) * I + (m : ℂ) =
        -1 / 2 + (t : ℂ) * I + (x : ℂ) + (m : ℂ) := by ring
    rw [e1, e2]
  have hint : ∀ m : ℕ, Integrable (fun t : ℝ =>
      Complex.log (-1 / 2 + (t : ℂ) * I + (x : ℂ) + (m : ℂ)) * (rho t : ℂ)) := by
    intro m
    set a : ℝ := x - 1 / 2 + m
    have ha : 0 < a := by simp only [a]; linarith [Nat.cast_nonneg (α := ℝ) m]
    set K : ℝ := |Real.log a| + a + 1 + Real.pi
    refine ((integrable_pow_rho 1).const_mul K).mono' ?_ ?_
    · refine (Continuous.mul ?_ (Complex.continuous_ofReal.comp rho_continuous)).aestronglyMeasurable
      refine continuous_iff_continuousAt.mpr fun t => ?_
      exact ContinuousAt.comp (g := Complex.log)
        (f := fun u : ℝ => -1 / 2 + (u : ℂ) * I + (x : ℂ) + (m : ℂ))
        (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith)))).continuousAt
        (by fun_prop : Continuous fun u : ℝ => -1 / 2 + (u : ℂ) * I + (x : ℂ) + (m : ℂ)).continuousAt
    · filter_upwards with t
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho_nonneg t), pow_one]
      have hb := hlog_bound a ha (-1 / 2 + (t : ℂ) * I + (x : ℂ) + (m : ℂ))
        (by simp [a]; linarith) (by simp [a]; linarith)
      have him : (-1 / 2 + (t : ℂ) * I + (x : ℂ) + (m : ℂ)).im = t := by simp
      rw [him] at hb
      calc ‖Complex.log (-1 / 2 + (t : ℂ) * I + (x : ℂ) + (m : ℂ))‖ * rho t
          ≤ (K * (1 + |t|)) * rho t := mul_le_mul_of_nonneg_right hb (rho_nonneg t)
        _ = K * ((1 + |t|) * rho t) := by ring
  set I0 : ℂ := ∫ t : ℝ, Complex.log (-1 / 2 + (t : ℂ) * I + (x : ℂ)) * (rho t : ℂ)
  have htele : ∀ M : ℕ, I0 =
      (∫ t : ℝ, Complex.log (-1 / 2 + (t : ℂ) * I + (x : ℂ) + (M : ℂ)) * (rho t : ℂ)) -
        ∑ m ∈ Finset.range M, ((x : ℂ) + (m : ℂ))⁻¹ := by
    intro M; induction M with
    | zero => simp [I0]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, ← hterm M]
      have hsub : ∫ t : ℝ, (Complex.log (-1 / 2 + (t : ℂ) * I + (x : ℂ) + ((M + 1 : ℕ) : ℂ)) -
          Complex.log (-1 / 2 + (t : ℂ) * I + (x : ℂ) + (M : ℂ))) * (rho t : ℂ) =
          (∫ t : ℝ, Complex.log (-1 / 2 + (t : ℂ) * I + (x : ℂ) + ((M + 1 : ℕ) : ℂ)) * (rho t : ℂ)) -
          (∫ t : ℝ, Complex.log (-1 / 2 + (t : ℂ) * I + (x : ℂ) + (M : ℂ)) * (rho t : ℂ)) := by
        simp_rw [sub_mul]; exact integral_sub (hint (M + 1)) (hint M)
      rw [hsub]; ring
  -- Remainder ∫ (log(x - 1/2 + M + i t) - log M) ρ(t) dt → 0 as M → ∞
  have hrem : Tendsto (fun M : ℕ =>
      (∫ t : ℝ, Complex.log (-1 / 2 + (t : ℂ) * I + (x : ℂ) + (M : ℂ)) * (rho t : ℂ)) -
        (Real.log (M : ℝ) : ℂ)) atTop (nhds 0) := by
    have heq : ∀ (M : ℕ), 1 ≤ M →
        (∫ t : ℝ, Complex.log (-1 / 2 + (t : ℂ) * I + (x : ℂ) + (M : ℂ)) * (rho t : ℂ)) -
          (Real.log (M : ℝ) : ℂ) =
        ∫ t : ℝ, Complex.log (1 + (((x - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) / (M : ℂ)) * (rho t : ℂ) := by
      intro M hM
      have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      have h1 : (Real.log (M : ℝ) : ℂ) = ∫ t : ℝ, (Real.log (M : ℝ) : ℂ) * (rho t : ℂ) := by
        rw [integral_const_mul, integral_rho_complex, mul_one]
      have hrc : Integrable (fun t : ℝ => (rho t : ℂ)) := integrable_rho.ofReal
      rw [h1, ← integral_sub (hint M) (hrc.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only; rw [← sub_mul]; congr 1
      set w : ℂ := -1 / 2 + (t : ℂ) * I + (x : ℂ) + (M : ℂ)
      have hwq : w * (((M : ℝ)⁻¹ : ℝ) : ℂ) = 1 + (((x - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) / (M : ℂ) := by
        simp only [w]; push_cast
        have hne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMp.ne'
        field_simp; ring
      rw [← hwq]
      have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (by
        intro h; have := congr_arg Complex.re h; simp [w] at this; linarith)
      apply Complex.ext
      · rw [sub_re, Complex.log_re, Complex.ofReal_re, Complex.log_re, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hMp.le),
          Real.log_mul hw_ne (inv_pos.mpr hMp).ne', Real.log_inv, sub_eq_add_neg]
      · rw [sub_im, Complex.log_im, Complex.ofReal_im, sub_zero, Complex.log_im,
          Complex.arg_mul_real (inv_pos.mpr hMp) w]
    have hdom_tend : Tendsto (fun k : ℕ =>
        ∫ t : ℝ, Complex.log (1 + (((x - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) / ((k + 1 : ℕ) : ℂ)) * (rho t : ℂ))
        atTop (nhds (∫ t : ℝ, (0 : ℂ))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun t => (x - 1 / 2 + |t| + Real.pi) * rho t) ?_ ?_ ?_ ?_
      · intro k
        have hkp : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        refine (Continuous.mul ?_ (Complex.continuous_ofReal.comp rho_continuous)).aestronglyMeasurable
        refine continuous_iff_continuousAt.mpr fun t => ?_
        have hsl : 1 + (((x - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) / ((k + 1 : ℕ) : ℂ) ∈ Complex.slitPlane := by
          refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
          have hre1 : (1 + (((x - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) / ((k + 1 : ℕ) : ℂ)).re =
              1 + (x - 1 / 2) / ((k + 1 : ℕ) : ℝ) := by
            rw [add_re, one_re, ← Complex.ofReal_natCast, div_ofReal_re]; simp
          rw [hre1]; linarith [div_pos (by linarith : 0 < x - 1 / 2) hkp]
        exact ContinuousAt.comp (g := Complex.log)
          (f := fun u : ℝ => 1 + (((x - 1 / 2 : ℝ) : ℂ) + (u : ℂ) * I) / ((k + 1 : ℕ) : ℂ))
          (Complex.hasDerivAt_log hsl).continuousAt
          (by fun_prop : Continuous fun u : ℝ =>
            1 + (((x - 1 / 2 : ℝ) : ℂ) + (u : ℂ) * I) / ((k + 1 : ℕ) : ℂ)).continuousAt
      · have : (fun t : ℝ => (x - 1 / 2 + |t| + Real.pi) * rho t) =
            fun t => (x - 1 / 2 + Real.pi - 1) * rho t + (1 + |t|) ^ 1 * rho t := by
          ext t; ring
        rw [this]
        exact (integrable_rho.const_mul _).add (integrable_pow_rho 1)
      · intro k
        filter_upwards with t
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho_nonneg t)]
        refine mul_le_mul_of_nonneg_right ?_ (rho_nonneg t)
        set q : ℂ := 1 + (((x - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) / ((k + 1 : ℕ) : ℂ)
        have hkp : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hqre : 1 ≤ q.re := by
          have : q.re = 1 + (x - 1 / 2) / ((k + 1 : ℕ) : ℝ) := by
            simp only [q, add_re, one_re, ← Complex.ofReal_natCast, div_ofReal_re]; simp
          rw [this]; linarith [div_pos (by linarith : 0 < x - 1 / 2) (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
        have hqn_lo : 1 ≤ ‖q‖ := hqre.trans (Complex.re_le_norm q)
        have hqn_hi : ‖q‖ ≤ 1 + (x - 1 / 2 + |t|) := by
          calc ‖q‖ ≤ 1 + ‖(((x - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) / ((k + 1 : ℕ) : ℂ)‖ := by
                have := norm_add_le (1 : ℂ) ((((x - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) / ((k + 1 : ℕ) : ℂ))
                rwa [norm_one] at this
            _ = 1 + ‖((x - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I‖ / ((k + 1 : ℕ) : ℝ) := by
                rw [norm_div, Complex.norm_natCast]
            _ ≤ 1 + ‖((x - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I‖ := by
                gcongr; exact div_le_self (norm_nonneg _) hkp
            _ ≤ 1 + (x - 1 / 2 + |t|) := by
                gcongr
                refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
                have hpos' : 0 < x - 1 / 2 := by linarith
                simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
                  sub_self, add_zero, add_im, mul_im, zero_add, abs_of_pos hpos', le_refl]
        have hlog_re : |Real.log ‖q‖| ≤ x - 1 / 2 + |t| := by
          rw [abs_of_nonneg (Real.log_nonneg hqn_lo)]
          linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hqn_lo)]
        calc ‖Complex.log q‖ ≤ |(Complex.log q).re| + |(Complex.log q).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ ≤ (x - 1 / 2 + |t|) + Real.pi := by
              rw [Complex.log_re, Complex.log_im]
              exact add_le_add hlog_re (Complex.abs_arg_le_pi q)
          _ = x - 1 / 2 + |t| + Real.pi := by ring
      · filter_upwards with t
        have hq : Tendsto (fun k : ℕ =>
            1 + (((x - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) / ((k + 1 : ℕ) : ℂ)) atTop (nhds 1) := by
          have h0 : Tendsto (fun k : ℕ =>
              ((x - 1 / 2 : ℝ) + (t : ℂ) * I) / ((k + 1 : ℕ) : ℂ)) atTop (nhds 0) :=
            tendsto_zero_iff_norm_tendsto_zero.mpr (by
              have ht1 : Tendsto (fun k : ℕ => ‖(((x - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ / ((k + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
                tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
              exact ht1.congr fun k => by rw [norm_div, Complex.norm_natCast])
          simpa using tendsto_const_nhds.add h0
        simpa using (((Complex.hasDerivAt_log Complex.one_mem_slitPlane).continuousAt).tendsto.comp hq).mul_const
          (rho t : ℂ)
    rw [integral_zero] at hdom_tend
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    exact hdom_tend.congr fun k => (heq (k + 1) (Nat.succ_pos k)).symm
  -- Combine htele, hrem, and digamma_limit
  have hdig : Tendsto (fun M : ℕ =>
      (Real.log (M : ℝ) : ℂ) - ∑ m ∈ Finset.range M, ((x : ℂ) + (m : ℂ))⁻¹)
      atTop (nhds ((deriv Real.Gamma x / Real.Gamma x : ℝ) : ℂ)) := by
    have := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (digamma_limit (by linarith : 0 < x))
    refine this.congr fun M => ?_
    simp only [Function.comp_apply, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_inv,
      Complex.ofReal_add, Complex.ofReal_natCast]
  have hI0_tend : Tendsto (fun _ : ℕ => I0) atTop
      (nhds ((deriv Real.Gamma x / Real.Gamma x : ℝ) : ℂ)) := by
    have hsum' := hrem.add hdig
    rw [zero_add] at hsum'
    exact hsum'.congr fun M => by rw [htele M]; ring
  exact tendsto_nhds_unique tendsto_const_nhds hI0_tend

/-! ### Part 4: Orthonormal polynomial Hilbert basis of `L²(ℝ, ρ)`, tridiagonal matrix `B`,
    commuting `ℓ²(ℕ)` resolvent family `R`, compatible functional calculus, and `OMA.solution` -/

section Part4

open OMA.S_mo_431080 InnerProductSpace

/-- The Kaiser-Carlitz probability measure `dμ(t) = ρ(t) dt` on `ℝ`. -/
def mu : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (rho t))

lemma mu_eq : mu = volume.withDensity (fun t => ENNReal.ofReal (rho t)) := rfl

lemma integral_mu {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ t, f t ∂mu = ∫ t, rho t • f t := by
  rw [mu_eq, integral_withDensity_eq_integral_toReal_smul rho_continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  exact integral_congr_ae (Eventually.of_forall fun t => by
    dsimp only; rw [ENNReal.toReal_ofReal (rho_nonneg t)])

lemma integral_mu_complex (f : ℝ → ℂ) :
    ∫ t, f t ∂mu = ∫ t, f t * (rho t : ℂ) := by
  rw [integral_mu]
  exact integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [Complex.real_smul, mul_comm])

lemma integrable_mu_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} :
    Integrable f mu ↔ Integrable (fun t => rho t • f t) volume := by
  have hmeas : AEMeasurable (fun t => ENNReal.ofReal (rho t)) volume :=
    rho_continuous.measurable.ennreal_ofReal.aemeasurable
  have hlt : ∀ᵐ t ∂volume, ENNReal.ofReal (rho t) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hne : ∀ᵐ t ∂volume, ENNReal.ofReal (rho t) ≠ 0 :=
    Eventually.of_forall fun t => (ENNReal.ofReal_pos.mpr (rho_pos t)).ne'
  rw [mu_eq, integrable_withDensity_iff_integrable_smul₀' hmeas hlt]
  exact ⟨fun h => h.congr (Eventually.of_forall fun t => by simp [ENNReal.toReal_ofReal (rho_nonneg t)]),
    fun h => h.congr (Eventually.of_forall fun t => by simp [ENNReal.toReal_ofReal (rho_nonneg t)])⟩

instance instIsFiniteMeasureMu : IsFiniteMeasure mu := by
  constructor
  rw [mu_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_rho (Eventually.of_forall rho_nonneg),
    integral_rho]
  exact ENNReal.ofReal_lt_top

lemma poly_eval_bound (p : Polynomial ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖p.eval (t : ℂ)‖ ≤ C * (1 + |t|) ^ p.natDegree := by
  refine ⟨p.sum fun _ a => ‖a‖,
    by rw [Polynomial.sum_def]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _, fun t => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (t : ℂ) ^ k‖
      ≤ ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ * |t| ^ k :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs])
    _ ≤ ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ * (1 + |t|) ^ p.natDegree :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (abs_nonneg t) (by linarith) k).trans
            (pow_le_pow_right₀ (by linarith [abs_nonneg t])
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
          (norm_nonneg _)
    _ = (p.sum fun _ a => ‖a‖) * (1 + |t|) ^ p.natDegree := by
        rw [← Finset.sum_mul, ← p.sum_over_range' (f := fun _ a => ‖a‖) (fun _ => norm_zero) (p.natDegree + 1) (Nat.lt_succ_self _)]

lemma memLp_poly_mu (p : Polynomial ℂ) : MemLp (fun t : ℝ => p.eval (t : ℂ)) 2 mu := by
  rcases poly_eval_bound p with ⟨C, hC, hbd⟩
  have hmeas : AEStronglyMeasurable (fun t : ℝ => p.eval (t : ℂ)) mu :=
    (p.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas, integrable_mu_iff]
  refine ((integrable_pow_rho (2 * p.natDegree)).const_mul (C ^ 2)).mono'
    (rho_continuous.smul ((p.continuous.comp Complex.continuous_ofReal).norm.pow 2)).aestronglyMeasurable ?_
  filter_upwards with t
  simp only [smul_eq_mul]
  rw [Real.norm_of_nonneg (mul_nonneg (rho_nonneg t) (sq_nonneg _))]
  calc rho t * ‖p.eval (t : ℂ)‖ ^ 2
      ≤ rho t * (C * (1 + |t|) ^ p.natDegree) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbd t) 2) (rho_nonneg t)
    _ = C ^ 2 * ((1 + |t|) ^ (2 * p.natDegree) * rho t) := by
        rw [mul_pow, ← pow_mul, mul_comm 2]; ring

/-- Embedding of `Polynomial ℂ` into `L²(ℝ, mu)`. -/
def polyToL2 : Polynomial ℂ →ₗ[ℂ] Lp ℂ 2 mu where
  toFun p := (memLp_poly_mu p).toLp (fun t : ℝ => p.eval (t : ℂ))
  map_add' p q := by
    rw [← MemLp.toLp_add (memLp_poly_mu p) (memLp_poly_mu q)]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun _ => by simp)
  map_smul' c p := by
    simp only [RingHom.id_apply, ← MemLp.toLp_const_smul c (memLp_poly_mu p)]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun _ => by simp)

lemma polyToL2_coeFn (p : Polynomial ℂ) :
    ∀ᵐ t ∂mu, (polyToL2 p : ℝ → ℂ) t = p.eval (t : ℂ) :=
  MemLp.coeFn_toLp (memLp_poly_mu p)

lemma polyToL2_inner (p q : Polynomial ℂ) :
    inner ℂ (polyToL2 p) (polyToL2 q) =
      ∫ t : ℝ, star (p.eval (t : ℂ)) * q.eval (t : ℂ) * (rho t : ℂ) := by
  rw [L2.inner_def, ← integral_mu_complex]
  refine integral_congr_ae ?_
  filter_upwards [polyToL2_coeFn p, polyToL2_coeFn q] with t hp hq
  rw [hp, hq, RCLike.inner_apply, ← star_def, mul_comm]

lemma polyToL2_injective : Function.Injective polyToL2 := by
  intro p q hpq
  have h0 : polyToL2 (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  have hz : ∀ᵐ (t : ℝ) ∂mu, (polyToL2 (p - q) : ℝ → ℂ) t = 0 := by
    rw [h0]; exact Lp.coeFn_zero ℂ 2 mu
  have hae : ∀ᵐ (t : ℝ) ∂mu, (p - q).eval (t : ℂ) = 0 := by
    filter_upwards [polyToL2_coeFn (p - q), hz] with t h1 h2
    exact h1.symm.trans h2
  rw [mu_eq, ae_withDensity_iff rho_continuous.measurable.ennreal_ofReal] at hae
  have hae_vol : (fun t : ℝ => (p - q).eval (t : ℂ)) =ᵐ[volume] 0 := by
    filter_upwards [hae] with t ht
    exact ht (ENNReal.ofReal_pos.mpr (rho_pos t)).ne'
  have hall : ∀ t : ℝ, (p - q).eval (t : ℂ) = 0 :=
    congr_fun ((Continuous.ae_eq_iff_eq volume
      ((p - q).continuous.comp Complex.continuous_ofReal) continuous_const).mp hae_vol)
  refine sub_eq_zero.mp ?_
  by_contra hne
  have hfin : ((p - q).roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  have hinf : (Set.range (fun n : ℕ => (n : ℂ))).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  rcases (hinf.sdiff hfin).nonempty with ⟨_, ⟨n, rfl⟩, hnot⟩
  apply hnot
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
  exact hall n

def monomL2 (k : ℕ) : Lp ℂ 2 mu := polyToL2 (Polynomial.X ^ k)

lemma monomL2_linearIndependent : LinearIndependent ℂ monomL2 := by
  have hX : LinearIndependent ℂ (fun k : ℕ => (Polynomial.X ^ k : Polynomial ℂ)) := by
    have hb := (Polynomial.basisMonomials ℂ).linearIndependent
    convert hb using 1
    ext k; simp [Polynomial.monomial_one_right_eq_X_pow]
  exact hX.map' polyToL2 (LinearMap.ker_eq_bot.mpr polyToL2_injective)

/-- Orthonormal polynomial sequence in `L²(ℝ, mu)`. -/
def psi : ℕ → Lp ℂ 2 mu := gramSchmidtNormed ℂ monomL2

lemma psi_orthonormal : Orthonormal ℂ psi :=
  gramSchmidtNormed_orthonormal monomL2_linearIndependent

lemma psi_zero : psi 0 = polyToL2 1 := by
  have hgs : gramSchmidt ℂ monomL2 0 = monomL2 0 := by
    rw [gramSchmidt_def, show Finset.Iio 0 = ∅ by ext x; simp, Finset.sum_empty, sub_zero]
  have hnorm : ‖monomL2 0‖ = 1 := by
    have hi : inner ℂ (monomL2 0) (monomL2 0) = (1 : ℂ) := by
      rw [monomL2, polyToL2_inner]
      simpa using integral_rho_complex
    have hsq : ‖monomL2 0‖ ^ 2 = 1 := by
      have hre := congr_arg Complex.re hi
      rw [inner_self_eq_norm_sq_to_K] at hre
      exact_mod_cast hre
    nlinarith [norm_nonneg (monomL2 0)]
  rw [psi, gramSchmidtNormed, hgs, hnorm]
  simp only [RCLike.ofReal_one, inv_one, one_smul, monomL2, pow_zero]

lemma span_psi_Iic (k : ℕ) :
    Submodule.span ℂ (psi '' Set.Iic k) =
      (Polynomial.degreeLE ℂ k).map polyToL2 := by
  rw [psi, span_gramSchmidtNormed, span_gramSchmidt_Iic]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨Polynomial.X ^ j, Polynomial.mem_degreeLE.mpr ?_, rfl⟩
    rw [Polynomial.degree_X_pow]
    exact_mod_cast (Set.mem_Iic.mp hj)
  · rintro _ ⟨p, hp, rfl⟩
    have hp' : p.degree ≤ (k : WithBot ℕ) := Polynomial.mem_degreeLE.mp hp
    rw [p.as_sum_range' (k + 1) (by
      by_cases hp0 : p = 0
      · subst hp0; exact Nat.succ_pos k
      · exact Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hp')), map_sum]
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨j, Set.mem_Iic.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), rfl⟩)

lemma exists_psiPoly (k : ℕ) :
    ∃ p : Polynomial ℂ, polyToL2 p = psi k ∧ p.natDegree ≤ k := by
  have hmem : psi k ∈ (Polynomial.degreeLE ℂ k).map polyToL2 := by
    rw [← span_psi_Iic k]
    exact Submodule.subset_span ⟨k, Set.mem_Iic.mpr le_rfl, rfl⟩
  rcases hmem with ⟨p, hp, hpe⟩
  exact ⟨p, hpe, Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp)⟩

/-- Unique polynomial `P k` representing `psi k`, with `deg(P k) ≤ k` and `P 0 = 1`. -/
def psiPoly (k : ℕ) : Polynomial ℂ := (exists_psiPoly k).choose

lemma psiPoly_toL2 (k : ℕ) : polyToL2 (psiPoly k) = psi k := (exists_psiPoly k).choose_spec.1

lemma psiPoly_natDegree_le (k : ℕ) : (psiPoly k).natDegree ≤ k := (exists_psiPoly k).choose_spec.2

lemma psiPoly_zero : psiPoly 0 = 1 :=
  polyToL2_injective ((psiPoly_toL2 0).trans psi_zero)

lemma psiPoly_orthonormal (i j : ℕ) :
    ∫ t : ℝ, star ((psiPoly i).eval (t : ℂ)) * (psiPoly j).eval (t : ℂ) * (rho t : ℂ) =
      if i = j then 1 else 0 := by
  rw [← polyToL2_inner, psiPoly_toL2, psiPoly_toL2]
  by_cases h : i = j
  · subst h; simp [inner_self_eq_norm_sq_to_K, psi_orthonormal.1 i]
  · simp [h, psi_orthonormal.2 h]

/-- Fourier uniqueness on `L¹(ℝ)` via `Measure.ext_of_charFun`. -/
lemma ae_zero_of_fourier_zero_real {h : ℝ → ℝ} (hint : Integrable h)
    (hfour : ∀ ξ : ℝ, ∫ t : ℝ, Complex.exp (((ξ * t : ℝ) : ℂ) * I) * (h t : ℂ) = 0) :
    h =ᵐ[volume] 0 := by
  set hp : ℝ → ℝ := fun t => max (h t) 0
  set hm : ℝ → ℝ := fun t => max (-h t) 0
  have hhp_nn : ∀ t, 0 ≤ hp t := fun _ => le_max_right _ _
  have hhm_nn : ∀ t, 0 ≤ hm t := fun _ => le_max_right _ _
  have hhp_int : Integrable hp := hint.pos_part
  have hhm_int : Integrable hm := hint.neg.pos_part
  have hdecomp : ∀ t, h t = hp t - hm t := fun t => by
    simp only [hp, hm]; rcases le_total 0 (h t) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h0, max_eq_left (by linarith), zero_sub, neg_neg]
  set νp : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (hp t))
  set νm : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (hm t))
  have : IsFiniteMeasure νp := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hhp_int (Eventually.of_forall hhp_nn)]
    exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure νm := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hhm_int (Eventually.of_forall hhm_nn)]
    exact ENNReal.ofReal_lt_top⟩
  have hcf : charFun νp = charFun νm := by
    ext ξ
    have ep : charFun νp ξ = ∫ t : ℝ, (hp t : ℂ) * Complex.exp (((ξ * t : ℝ) : ℂ) * I) := by
      rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul₀
        hhp_int.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (Eventually.of_forall fun t => by
        simp [ENNReal.toReal_ofReal (hhp_nn t), Complex.real_smul, mul_comm])
    have em : charFun νm ξ = ∫ t : ℝ, (hm t : ℂ) * Complex.exp (((ξ * t : ℝ) : ℂ) * I) := by
      rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul₀
        hhm_int.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (Eventually.of_forall fun t => by
        simp [ENNReal.toReal_ofReal (hhm_nn t), Complex.real_smul, mul_comm])
    rw [ep, em, ← sub_eq_zero]
    have hip : Integrable (fun t : ℝ => (hp t : ℂ) * Complex.exp (((ξ * t : ℝ) : ℂ) * I)) := by
      refine hhp_int.mono' ((Complex.continuous_ofReal.measurable.comp_aemeasurable hhp_int.aemeasurable).aestronglyMeasurable.mul
        (by fun_prop : Continuous fun t : ℝ => Complex.exp (((ξ * t : ℝ) : ℂ) * I)).aestronglyMeasurable) ?_
      filter_upwards with t
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (hhp_nn t)]
    have him : Integrable (fun t : ℝ => (hm t : ℂ) * Complex.exp (((ξ * t : ℝ) : ℂ) * I)) := by
      refine hhm_int.mono' ((Complex.continuous_ofReal.measurable.comp_aemeasurable hhm_int.aemeasurable).aestronglyMeasurable.mul
        (by fun_prop : Continuous fun t : ℝ => Complex.exp (((ξ * t : ℝ) : ℂ) * I)).aestronglyMeasurable) ?_
      filter_upwards with t
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (hhm_nn t)]
    rw [← integral_sub hip him, ← hfour ξ]
    exact integral_congr_ae (Eventually.of_forall fun t => by
      dsimp only; rw [hdecomp t]; push_cast; ring)
  have hν : νp = νm := Measure.ext_of_charFun hcf
  -- Deduce ∫ s, h = 0 on all measurable sets, hence h = 0 a.e.
  have hset : ∀ s : Set ℝ, MeasurableSet s → ∫ t in s, h t = 0 := by
    intro s hs
    have eq_int : ∫ t in s, hp t = ∫ t in s, hm t := by
      have lp : νp s = ENNReal.ofReal (∫ t in s, hp t) := by
        rw [withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal hhp_int.integrableOn
          (Eventually.of_forall hhp_nn)]
      have lm : νm s = ENNReal.ofReal (∫ t in s, hm t) := by
        rw [withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal hhm_int.integrableOn
          (Eventually.of_forall hhm_nn)]
      have hep : 0 ≤ ∫ t in s, hp t := setIntegral_nonneg hs fun t _ => hhp_nn t
      have hem : 0 ≤ ∫ t in s, hm t := setIntegral_nonneg hs fun t _ => hhm_nn t
      have := congr_arg ENNReal.toReal (lp.symm.trans (by rw [hν, lm]))
      simpa [ENNReal.toReal_ofReal hep, ENNReal.toReal_ofReal hem] using this
    simp_rw [hdecomp]
    rw [integral_sub hhp_int.integrableOn hhm_int.integrableOn, eq_int, sub_self]
  exact hint.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => hset s hs

lemma ae_zero_of_fourier_zero_complex {g : ℝ → ℂ} (hint : Integrable g)
    (hfour : ∀ ξ : ℝ, ∫ t : ℝ, Complex.exp (((ξ * t : ℝ) : ℂ) * I) * g t = 0) :
    g =ᵐ[volume] 0 := by
  have hint_c : ∀ ξ : ℝ, Integrable (fun t : ℝ => Complex.exp (((ξ * t : ℝ) : ℂ) * I) * g t) := by
    intro ξ
    refine hint.norm.mono'
      ((by fun_prop : Continuous fun t : ℝ => Complex.exp (((ξ * t : ℝ) : ℂ) * I)).aestronglyMeasurable.mul
        hint.aestronglyMeasurable) ?_
    filter_upwards with t
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hre_int : Integrable (fun t => (g t).re) := Complex.reCLM.integrable_comp hint
  have him_int : Integrable (fun t => (g t).im) := Complex.imCLM.integrable_comp hint
  have hre_f : ∀ ξ : ℝ, ∫ t : ℝ, Complex.exp (((ξ * t : ℝ) : ℂ) * I) * ((g t).re : ℂ) = 0 := by
    intro ξ
    have h1 := hfour ξ
    have h2 : ∫ t : ℝ, star (Complex.exp (((-ξ * t : ℝ) : ℂ) * I) * g t) = 0 := by
      have := congr_arg (starRingEnd ℂ) (hfour (-ξ))
      rw [map_zero, ← integral_conj] at this
      exact this
    have h2i : Integrable (fun t : ℝ => star (Complex.exp (((-ξ * t : ℝ) : ℂ) * I) * g t)) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp (hint_c (-ξ))
    have hsum : ∫ t : ℝ, (Complex.exp (((ξ * t : ℝ) : ℂ) * I) * g t +
        star (Complex.exp (((-ξ * t : ℝ) : ℂ) * I) * g t)) = 0 := by
      rw [integral_add (hint_c ξ) h2i, h1, h2, add_zero]
    have hcongr : ∀ t : ℝ, Complex.exp (((ξ * t : ℝ) : ℂ) * I) * g t +
        star (Complex.exp (((-ξ * t : ℝ) : ℂ) * I) * g t) =
        (2 : ℂ) * (Complex.exp (((ξ * t : ℝ) : ℂ) * I) * ((g t).re : ℂ)) := by
      intro t
      have hst : star (Complex.exp (((-ξ * t : ℝ) : ℂ) * I)) =
          Complex.exp (((ξ * t : ℝ) : ℂ) * I) := by
        change (starRingEnd ℂ) _ = _
        rw [← Complex.exp_conj]; congr 1; apply Complex.ext
        · simp
        · simp
      rw [star_mul', hst, ← mul_add]
      have : g t + star (g t) = (2 : ℂ) * ((g t).re : ℂ) := by
        apply Complex.ext
        · simp; ring
        · simp
      rw [this]; ring
    simp_rw [hcongr] at hsum
    rw [integral_const_mul] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left two_ne_zero
  have him_f : ∀ ξ : ℝ, ∫ t : ℝ, Complex.exp (((ξ * t : ℝ) : ℂ) * I) * ((g t).im : ℂ) = 0 := by
    intro ξ
    have hre_part := hre_f ξ
    have htot := hfour ξ
    have hgi : ∀ t : ℝ, Complex.exp (((ξ * t : ℝ) : ℂ) * I) * g t =
        Complex.exp (((ξ * t : ℝ) : ℂ) * I) * ((g t).re : ℂ) +
        I * (Complex.exp (((ξ * t : ℝ) : ℂ) * I) * ((g t).im : ℂ)) := by
      intro t
      conv_lhs => rw [← Complex.re_add_im (g t)]
      ring
    simp_rw [hgi] at htot
    have hi1 : Integrable (fun t : ℝ => Complex.exp (((ξ * t : ℝ) : ℂ) * I) * ((g t).re : ℂ)) :=
      hre_int.norm.mono' ((by fun_prop : Continuous fun t : ℝ =>
        Complex.exp (((ξ * t : ℝ) : ℂ) * I)).aestronglyMeasurable.mul
        (Complex.ofRealCLM.integrable_comp hre_int).aestronglyMeasurable)
        (Eventually.of_forall fun t => by
          change ‖Complex.exp (((ξ * t : ℝ) : ℂ) * I) * ((g t).re : ℂ)‖ ≤ ‖(g t).re‖
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
    have hi2 : Integrable (fun t : ℝ => I * (Complex.exp (((ξ * t : ℝ) : ℂ) * I) * ((g t).im : ℂ))) :=
      (him_int.norm.mono' ((by fun_prop : Continuous fun t : ℝ =>
        Complex.exp (((ξ * t : ℝ) : ℂ) * I)).aestronglyMeasurable.mul
        (Complex.ofRealCLM.integrable_comp him_int).aestronglyMeasurable)
        (Eventually.of_forall fun t => by
          change ‖Complex.exp (((ξ * t : ℝ) : ℂ) * I) * ((g t).im : ℂ)‖ ≤ ‖(g t).im‖
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])).const_mul I
    rw [integral_add hi1 hi2, hre_part, zero_add, integral_const_mul] at htot
    exact (mul_eq_zero.mp htot).resolve_left I_ne_zero
  filter_upwards [ae_zero_of_fourier_zero_real hre_int hre_f,
    ae_zero_of_fourier_zero_real him_int him_f] with t hr hi
  exact Complex.ext hr hi

/-- Exponential moment integrability of any `f ∈ L²(ℝ, mu)` for `c < π`. -/
lemma integrable_L2_mul_exp_rho (f : Lp ℂ 2 mu) (N : ℕ) {c : ℝ} (hc : c < Real.pi) :
    Integrable (fun t : ℝ => (1 + |t|) ^ N * Real.exp (c * |t|) * ‖(f : ℝ → ℂ) t‖ * rho t) := by
  have hf2 : Integrable (fun t : ℝ => rho t * ‖(f : ℝ → ℂ) t‖ ^ 2) := by
    have := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
    simpa [smul_eq_mul] using integrable_mu_iff.mp this
  have hg2 : Integrable (fun t : ℝ => (1 + |t|) ^ (2 * N) * Real.exp ((2 * c) * |t|) * rho t) :=
    integrable_pow_exp_rho (2 * N) (by linarith)
  have hmeas_f : AEStronglyMeasurable (fun t : ℝ => (f : ℝ → ℂ) t) volume := by
    have h1 := (integrable_mu_iff (f := fun t => (f : ℝ → ℂ) t)).mp
      (Lp.memLp f |>.integrable one_le_two)
    have : (fun t : ℝ => (f : ℝ → ℂ) t) = fun t => (rho t)⁻¹ • (rho t • (f : ℝ → ℂ) t) := by
      ext t; rw [inv_smul_smul₀ (rho_pos t).ne']
    rw [this]
    exact (rho_continuous.inv₀ fun t => (rho_pos t).ne').aestronglyMeasurable.smul h1.aestronglyMeasurable
  -- Elementary AM-GM: a * b ≤ (a² + b²) / 2
  refine ((hg2.add hf2).div_const 2).mono' ?_ ?_
  · exact (((continuous_const.add continuous_abs).pow N |>.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable.mul
      hmeas_f.norm |>.mul rho_continuous.aestronglyMeasurable)
  · filter_upwards with t
    have hρ : 0 ≤ rho t := rho_nonneg t
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) hρ)]
    set A : ℝ := (1 + |t|) ^ N * Real.exp (c * |t|)
    set B : ℝ := ‖(f : ℝ → ℂ) t‖
    have hab : A * B ≤ (A ^ 2 + B ^ 2) / 2 := by nlinarith [sq_nonneg (A - B)]
    have hA2 : A ^ 2 = (1 + |t|) ^ (2 * N) * Real.exp ((2 * c) * |t|) := by
      simp only [A, mul_pow, ← pow_mul, ← Real.exp_nat_mul]; ring_nf
    calc A * B * rho t ≤ ((A ^ 2 + B ^ 2) / 2) * rho t := mul_le_mul_of_nonneg_right hab hρ
      _ = (A ^ 2 * rho t + rho t * B ^ 2) / 2 := by ring
      _ = ((1 + |t|) ^ (2 * N) * Real.exp ((2 * c) * |t|) * rho t + rho t * B ^ 2) / 2 := by
          rw [hA2]

/-- Completeness of the orthonormal polynomial sequence `psi` in `L²(ℝ, mu)`
(Carleman/hamburger exponential-tail determinacy of the `sech²` measure). -/
theorem psi_orthogonal_eq_bot : (Submodule.span ℂ (Set.range psi))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hmon : ∀ n : ℕ, ∫ t : ℝ, (t : ℂ) ^ n * (f : ℝ → ℂ) t * (rho t : ℂ) = 0 := by
    intro n
    have hmem : monomL2 n ∈ Submodule.span ℂ (Set.range psi) := by
      rw [psi, span_gramSchmidtNormed_range, span_gramSchmidt]
      exact Submodule.subset_span ⟨n, rfl⟩
    have hi : inner ℂ (monomL2 n) f = 0 := by
      rw [← inner_conj_symm, (Submodule.mem_orthogonal' _ _).mp hf _ hmem, map_zero]
    rw [← hi, L2.inner_def, integral_mu_complex]
    refine integral_congr_ae ?_
    have hc : ∀ᵐ t ∂volume, (monomL2 n : ℝ → ℂ) t = (t : ℂ) ^ n := by
      have hm : ∀ᵐ t ∂volume.withDensity (fun t => ENNReal.ofReal (rho t)),
          (monomL2 n : ℝ → ℂ) t = (Polynomial.X ^ n : Polynomial ℂ).eval (t : ℂ) :=
        polyToL2_coeFn (Polynomial.X ^ n)
      rw [ae_withDensity_iff rho_continuous.measurable.ennreal_ofReal] at hm
      filter_upwards [hm] with t ht
      simpa using ht (ENNReal.ofReal_pos.mpr (rho_pos t)).ne'
    filter_upwards [hc] with t ht
    rw [ht, RCLike.inner_apply, map_pow, Complex.conj_ofReal, mul_comm ((f : ℝ → ℂ) t)]
  have hmeas_f : AEStronglyMeasurable (fun t : ℝ => (f : ℝ → ℂ) t) volume := by
    have h1 := (integrable_mu_iff (f := fun t => (f : ℝ → ℂ) t)).mp
      ((Lp.memLp f).integrable one_le_two)
    have : (fun t : ℝ => (f : ℝ → ℂ) t) = fun t => (rho t)⁻¹ • (rho t • (f : ℝ → ℂ) t) := by
      ext t; rw [inv_smul_smul₀ (rho_pos t).ne']
    rw [this]
    exact (rho_continuous.inv₀ fun t => (rho_pos t).ne').aestronglyMeasurable.smul h1.aestronglyMeasurable
  -- Analytic Fourier-Laplace transform Φ(w) = ∫ exp(w * t * I) * f(t) * ρ(t) dt on {|Im w| < 3/4 * π}
  set S : Set ℂ := {w : ℂ | |w.im| < 2}
  have h2pi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hS_conn : IsPreconnected S := by
    have hconv : Convex ℝ S := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      change |(a • w₁ + b • w₂).im| < 2
      simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      calc |a * w₁.im + b * w₂.im| ≤ |a * w₁.im| + |b * w₂.im| := abs_add_le _ _
        _ = a * |w₁.im| + b * |w₂.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * 2 + b * 2 := by
            rcases eq_or_lt_of_le ha with rfl | ha'
            · simp at hab; subst hab; simp [show |w₂.im| < 2 from hw₂]
            · linarith [mul_lt_mul_of_pos_left (show |w₁.im| < 2 from hw₁) ha',
                mul_le_mul_of_nonneg_left (show |w₂.im| ≤ 2 from le_of_lt hw₂) hb]
        _ = 2 := by linarith
    exact hconv.isPreconnected
  set Φ : ℂ → ℂ := fun w => ∫ t : ℝ, Complex.exp (w * (t : ℂ) * I) * (f : ℝ → ℂ) t * (rho t : ℂ)
  have hΦ_diff : DifferentiableOn ℂ Φ S := by
    intro w₀ hw₀
    have hw₀' : |w₀.im| < 2 := hw₀
    set δ : ℝ := (2 - |w₀.im|) / 2
    have hδ : 0 < δ := by simp only [δ]; linarith
    set r : ℝ := |w₀.im| + δ
    have hr : r < Real.pi := by simp only [r, δ]; linarith [hw₀', h2pi]
    have hexp_bd : ∀ w ∈ Metric.ball w₀ δ, ∀ t : ℝ,
        ‖Complex.exp (w * (t : ℂ) * I)‖ ≤ Real.exp (r * |t|) := by
      intro w hw t
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have him : |w.im| ≤ r := by
        have hdw : ‖w - w₀‖ < δ := by simpa [Metric.mem_ball, Complex.dist_eq] using hw
        have : |w.im - w₀.im| < δ := (Complex.abs_im_le_norm (w - w₀)).trans_lt hdw
        simp only [r]; linarith [abs_sub_abs_le_abs_sub w.im w₀.im]
      have hre : (w * (t : ℂ) * I).re = -w.im * t := by simp
      rw [hre]
      calc -w.im * t ≤ |-w.im * t| := le_abs_self _
        _ = |w.im| * |t| := by rw [abs_mul, abs_neg]
        _ ≤ r * |t| := mul_le_mul_of_nonneg_right him (abs_nonneg t)
    have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w (t : ℝ) => Complex.exp (w * (t : ℂ) * I) * (f : ℝ → ℂ) t * (rho t : ℂ))
      (F' := fun w (t : ℝ) => ((t : ℂ) * I) * Complex.exp (w * (t : ℂ) * I) * (f : ℝ → ℂ) t * (rho t : ℂ))
      (Metric.ball_mem_nhds w₀ hδ)
      (Eventually.of_forall fun w =>
        (((by fun_prop : Continuous fun t : ℝ => Complex.exp (w * (t : ℂ) * I)).aestronglyMeasurable.mul
          hmeas_f).mul (Complex.continuous_ofReal.comp rho_continuous).aestronglyMeasurable))
      ((show Integrable (fun t : ℝ => Real.exp (r * |t|) * ‖(f : ℝ → ℂ) t‖ * rho t) by
          simpa using integrable_L2_mul_exp_rho f 0 hr).mono'
        (((by fun_prop : Continuous fun t : ℝ => Complex.exp (w₀ * (t : ℂ) * I)).aestronglyMeasurable.mul
          hmeas_f).mul (Complex.continuous_ofReal.comp rho_continuous).aestronglyMeasurable)
        (Eventually.of_forall fun t => by
          change ‖Complex.exp (w₀ * (t : ℂ) * I) * (f : ℝ → ℂ) t * (rho t : ℂ)‖ ≤ _
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho_nonneg t)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hexp_bd w₀ (Metric.mem_ball_self hδ) t) (norm_nonneg _)) (rho_nonneg t)))
      (((by fun_prop : Continuous fun t : ℝ => ((t : ℂ) * I) * Complex.exp (w₀ * (t : ℂ) * I)).aestronglyMeasurable.mul
        hmeas_f).mul (Complex.continuous_ofReal.comp rho_continuous).aestronglyMeasurable)
      (Eventually.of_forall fun t w hw => by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (rho_nonneg t), pow_one]
        have h1 : |t| ≤ 1 + |t| := by linarith [abs_nonneg t]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul h1 (hexp_bd w hw t) (norm_nonneg _) (by positivity))
          (norm_nonneg _)) (rho_nonneg t))
      (integrable_L2_mul_exp_rho f 1 hr)
      (Eventually.of_forall fun t w _ => by
        have h1 : HasDerivAt (fun u : ℂ => u * ((t : ℂ) * I)) ((t : ℂ) * I) w := by
          simpa using (hasDerivAt_id w).mul_const ((t : ℂ) * I)
        have h1' : HasDerivAt (fun u : ℂ => u * (t : ℂ) * I) ((t : ℂ) * I) w :=
          h1.congr_of_eventuallyEq (Eventually.of_forall fun u => by dsimp only; ring)
        have h2 : HasDerivAt (fun u : ℂ => Complex.exp (u * (t : ℂ) * I) * (f : ℝ → ℂ) t * (rho t : ℂ))
            ((Complex.exp (w * (t : ℂ) * I) * ((t : ℂ) * I)) * (f : ℝ → ℂ) t * (rho t : ℂ)) w :=
          (h1'.cexp.mul_const ((f : ℝ → ℂ) t)).mul_const (rho t : ℂ)
        exact h2.congr_deriv (by ring))
    exact hhd.2.differentiableAt.differentiableWithinAt
  -- Φ vanishes on the ball {‖w‖ < 2} by power-series expansion of exp(w * t * I)
  have hΦ_ball : ∀ w : ℂ, ‖w‖ < 2 → Φ w = 0 := by
    intro w hw
    have hwr : ‖w‖ < Real.pi := by linarith
    set psum : ℕ → ℝ → ℂ := fun M t =>
      (∑ n ∈ Finset.range M, (w * (t : ℂ) * I) ^ n / (n.factorial : ℂ)) *
        (f : ℝ → ℂ) t * (rho t : ℂ)
    have hpsum_zero : ∀ M : ℕ, ∫ t : ℝ, psum M t = 0 := by
      intro M
      have heq : ∀ t : ℝ, psum M t = ∑ n ∈ Finset.range M,
          (w ^ n * I ^ n / (n.factorial : ℂ)) * ((t : ℂ) ^ n * (f : ℝ → ℂ) t * (rho t : ℂ)) := by
        intro t; simp only [psum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_pow, mul_pow]; ring
      simp_rw [heq]
      rw [integral_finsetSum]
      · refine Finset.sum_eq_zero fun n _ => ?_
        rw [integral_const_mul, hmon n, mul_zero]
      · intro n _
        refine ((integrable_L2_mul_exp_rho f n (c := 0) Real.pi_pos).mono'
          (((by fun_prop : Continuous fun t : ℝ => (t : ℂ) ^ n).aestronglyMeasurable.mul hmeas_f).mul
            (Complex.continuous_ofReal.comp rho_continuous).aestronglyMeasurable)
          (Eventually.of_forall fun t => by
            change ‖(t : ℂ) ^ n * (f : ℝ → ℂ) t * (rho t : ℂ)‖ ≤
              (1 + |t|) ^ n * Real.exp (0 * |t|) * ‖(f : ℝ → ℂ) t‖ * rho t
            simp only [zero_mul, Real.exp_zero, mul_one, norm_mul, norm_pow,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (rho_nonneg t)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg t) (by linarith) n) (norm_nonneg _))
              (rho_nonneg t))).const_mul _
    have htend : Tendsto (fun M => ∫ t : ℝ, psum M t) atTop (nhds (Φ w)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun t => (1 + |t|) ^ 0 * Real.exp (‖w‖ * |t|) * ‖(f : ℝ → ℂ) t‖ * rho t) ?_
        (integrable_L2_mul_exp_rho f 0 hwr) ?_ ?_
      · intro M
        exact (((by fun_prop : Continuous fun t : ℝ =>
          ∑ n ∈ Finset.range M, (w * (t : ℂ) * I) ^ n / (n.factorial : ℂ)).aestronglyMeasurable.mul
          hmeas_f).mul (Complex.continuous_ofReal.comp rho_continuous).aestronglyMeasurable)
      · intro M; filter_upwards with t
        simp only [psum, pow_zero, one_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (rho_nonneg t)]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (rho_nonneg t)
        have hwt : ‖w * (t : ℂ) * I‖ = ‖w‖ * |t| := by
          rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        calc ‖∑ n ∈ Finset.range M, (w * (t : ℂ) * I) ^ n / (n.factorial : ℂ)‖
            ≤ ∑ n ∈ Finset.range M, (‖w‖ * |t|) ^ n / (n.factorial : ℝ) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by
                rw [norm_div, norm_pow, hwt, Complex.norm_natCast])
          _ ≤ Real.exp (‖w‖ * |t|) := Real.sum_le_exp_of_nonneg (by positivity) M
      · filter_upwards with t
        have hexp : HasSum (fun n : ℕ => (w * (t : ℂ) * I) ^ n / (n.factorial : ℂ))
            (Complex.exp (w * (t : ℂ) * I)) := by
          simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (w * (t : ℂ) * I)
        exact (hexp.tendsto_sum_nat.mul_const ((f : ℝ → ℂ) t)).mul_const (rho t : ℂ)
    have ht0 : Tendsto (fun M => ∫ t : ℝ, psum M t) atTop (nhds 0) :=
      tendsto_const_nhds.congr fun M => (hpsum_zero M).symm
    exact tendsto_nhds_unique htend ht0
  -- By identity theorem on S, Φ(ξ) = 0 for all ξ ∈ ℝ
  have hΦ_an : AnalyticOnNhd ℂ Φ S := hΦ_diff.analyticOnNhd hS_open
  have hΦ_real : ∀ ξ : ℝ, Φ (ξ : ℂ) = 0 := by
    intro ξ
    have hfreq : ∃ᶠ w in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, Φ w = (0 : ℂ → ℂ) w := by
      rw [Filter.frequently_iff]
      intro V hV
      rw [mem_nhdsWithin] at hV
      rcases hV with ⟨W, hW_open, h0W, hsub⟩
      rcases Metric.isOpen_iff.mp hW_open 0 h0W with ⟨ε, hε, hball⟩
      set r : ℝ := min (ε / 2) 1
      have hrp : 0 < r := lt_min (half_pos hε) zero_lt_one
      refine ⟨(r : ℂ), hsub ⟨hball (by
        simp [abs_of_pos hrp]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)),
        by simp [hrp.ne']⟩, hΦ_ball (r : ℂ) (by
          simp [abs_of_pos hrp]; exact lt_of_le_of_lt (min_le_right _ _) one_lt_two)⟩
    exact hΦ_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hS_conn
      (show (0 : ℂ) ∈ S by simp [S]) hfreq (show (ξ : ℂ) ∈ S by simp [S])
  -- Conclude f(t) * ρ(t) = 0 a.e., hence f = 0 in Lp ℂ 2 mu
  have hg_int : Integrable (fun t : ℝ => (f : ℝ → ℂ) t * (rho t : ℂ)) :=
    (show Integrable (fun t : ℝ => ‖(f : ℝ → ℂ) t‖ * rho t) by
      simpa using integrable_L2_mul_exp_rho f 0 (c := 0) Real.pi_pos).mono'
      (hmeas_f.mul (Complex.continuous_ofReal.comp rho_continuous).aestronglyMeasurable)
      (Eventually.of_forall fun t => by
        change ‖(f : ℝ → ℂ) t * (rho t : ℂ)‖ ≤ _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho_nonneg t)])
  have hg_ae : (fun t : ℝ => (f : ℝ → ℂ) t * (rho t : ℂ)) =ᵐ[volume] 0 :=
    ae_zero_of_fourier_zero_complex hg_int fun ξ => by
      simpa [Φ, mul_assoc] using hΦ_real ξ
  have hf_ae_mu : ∀ᵐ t ∂mu, (f : ℝ → ℂ) t = 0 := by
    change ∀ᵐ t ∂volume.withDensity (fun t => ENNReal.ofReal (rho t)), (f : ℝ → ℂ) t = 0
    rw [ae_withDensity_iff rho_continuous.measurable.ennreal_ofReal]
    filter_upwards [hg_ae] with t ht _
    have hρne : (rho t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rho_pos t).ne'
    exact (mul_eq_zero.mp ht).resolve_right hρne
  exact Lp.ext_iff.mpr (Filter.EventuallyEq.trans hf_ae_mu (Lp.coeFn_zero ℂ 2 mu).symm)

/-- The complete orthonormal polynomial Hilbert basis of `L²(ℝ, mu)`. -/
def polyBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 mu) :=
  HilbertBasis.mkOfOrthogonalEqBot psi_orthonormal psi_orthogonal_eq_bot

@[simp] lemma polyBasis_apply (k : ℕ) : polyBasis k = psi k := by
  rw [polyBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Spectral parameter `z(t) = -1/2 + i t` on the critical line `Re z = -1/2`. -/
def specPt (t : ℝ) : ℂ := -1 / 2 + (t : ℂ) * I

lemma continuous_specPt : Continuous specPt := by unfold specPt; fun_prop

lemma continuous_eval_poly (p : Polynomial ℂ) :
    Continuous (fun t : ℝ => p.eval (t : ℂ)) := p.continuous.comp Complex.continuous_ofReal

lemma continuous_rho_c : Continuous (fun t : ℝ => (rho t : ℂ)) :=
  Complex.continuous_ofReal.comp rho_continuous

lemma continuous_poly_pair (i j : ℕ) :
    Continuous (fun t : ℝ => star ((psiPoly i).eval (t : ℂ)) * (psiPoly j).eval (t : ℂ)) :=
  (continuous_star.comp (continuous_eval_poly (psiPoly i))).mul (continuous_eval_poly (psiPoly j))

/-- General matrix functional calculus `calcMat g i j = ∫ g(-1/2 + i t) conj(P_i(t)) P_j(t) ρ(t) dt`. -/
def bernCalcMat (g : ℂ → ℂ) : InfMatrix :=
  fun i j => ∫ t : ℝ, g (specPt t) *
    star ((psiPoly i).eval (t : ℂ)) * (psiPoly j).eval (t : ℂ) * (rho t : ℂ)

/-- The infinite Jacobi matrix `B` representing the Bernoulli umbra. -/
def bernB : InfMatrix := bernCalcMat id

/-- The index-lowering linear functional `eval(A) = A_{0, 0}`. -/
def bernEval : InfMatrix →ₗ[ℂ] ℂ where
  toFun A := A 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma bernEval_calcMat (g : ℂ → ℂ) :
    bernEval (bernCalcMat g) = ∫ t : ℝ, g (specPt t) * (rho t : ℂ) := by
  simp [bernEval, bernCalcMat, psiPoly_zero]

/-- Tridiagonality of `bernB`: `B_{i, j} = 0` whenever `|i - j| > 1`. -/
lemma bernB_eq_zero_of_gt {i j : ℕ} (h : i + 1 < j ∨ j + 1 < i) : bernB i j = 0 := by
  have hpq : ∀ (c : ℂ) (a b : ℕ), b + 1 < a →
      inner ℂ (psi a) (polyToL2 ((Polynomial.C (-1 / 2) + Polynomial.C c * Polynomial.X) * psiPoly b)) = 0 := by
    intro c a b hab
    set q : Polynomial ℂ := (Polynomial.C (-1 / 2) + Polynomial.C c * Polynomial.X) * psiPoly b
    have hdeg : q.degree ≤ ((b + 1 : ℕ) : WithBot ℕ) := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · refine (Polynomial.degree_le_natDegree).trans ?_
        have hlin : (Polynomial.C (-1 / 2) + Polynomial.C c * Polynomial.X : Polynomial ℂ).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · rw [Polynomial.natDegree_C]; exact Nat.zero_le 1
          · exact (Polynomial.natDegree_C_mul_le c Polynomial.X).trans (by simp)
        have hqd : q.natDegree ≤ b + 1 :=
          (Polynomial.natDegree_mul_le).trans (by linarith [psiPoly_natDegree_le b])
        exact_mod_cast hqd
    have hmem : polyToL2 q ∈ Submodule.span ℂ (psi '' Set.Iic (b + 1)) := by
      rw [span_psi_Iic]; exact ⟨q, Polynomial.mem_degreeLE.mpr hdeg, rfl⟩
    exact Submodule.span_induction
      (fun _ ⟨r, hr, hre⟩ => hre ▸ psi_orthonormal.2 (by have := Set.mem_Iic.mp hr; omega))
      (inner_zero_right _) (fun _ _ _ _ h1 h2 => by rw [inner_add_right, h1, h2, add_zero])
      (fun _ _ _ h1 => by rw [inner_smul_right, h1, mul_zero]) hmem
  rcases h with hij | hji
  · have h0 := hpq (-I) j i hij
    rw [← psiPoly_toL2 j, polyToL2_inner] at h0
    have h0' := congr_arg (starRingEnd ℂ) h0
    rw [map_zero, ← integral_conj] at h0'
    rw [bernB, bernCalcMat, ← h0']
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only [id_eq, specPt]
    have hqev : ((Polynomial.C (-1 / 2) + Polynomial.C (-I) * Polynomial.X) * psiPoly i).eval (t : ℂ) =
        (-1 / 2 + (-I) * (t : ℂ)) * (psiPoly i).eval (t : ℂ) := by
      simp [Polynomial.eval_mul, Polynomial.eval_add]
    rw [hqev]
    have hρc : star (rho t : ℂ) = (rho t : ℂ) := Complex.conj_ofReal _
    have h12 : star (-1 / 2 + (-I) * (t : ℂ)) = -1 / 2 + (t : ℂ) * I := by
      apply Complex.ext
      · simp
      · simp
    simp only [map_mul, ← star_def, star_star, hρc, h12]
    ring
  · have h0 := hpq I i j hji
    rw [← psiPoly_toL2 i, polyToL2_inner] at h0
    rw [bernB, bernCalcMat, ← h0]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only [id_eq, specPt]
    have hqev : ((Polynomial.C (-1 / 2) + Polynomial.C I * Polynomial.X) * psiPoly j).eval (t : ℂ) =
        (-1 / 2 + I * (t : ℂ)) * (psiPoly j).eval (t : ℂ) := by
      simp [Polynomial.eval_mul, Polynomial.eval_add]
    rw [hqev]; ring

lemma bernB_rowColFinite : IsRowColFinite bernB :=
  ⟨fun i => (Set.finite_le_nat (i + 1)).subset fun _ hj =>
      not_lt.mp fun h => hj (bernB_eq_zero_of_gt (Or.inl h)),
   fun j => (Set.finite_le_nat (j + 1)).subset fun _ hi =>
      not_lt.mp fun h => hi (bernB_eq_zero_of_gt (Or.inr h))⟩

lemma matShift_bernB_eq (x : ℂ) :
    matShift bernB x = bernCalcMat (fun z => z + x) := by
  ext i j
  have hint1 : Integrable (fun t : ℝ => specPt t *
      star ((psiPoly i).eval (t : ℂ)) * (psiPoly j).eval (t : ℂ) * (rho t : ℂ)) := by
    rcases poly_eval_bound (psiPoly i) with ⟨Ci, hCi, hbi⟩
    rcases poly_eval_bound (psiPoly j) with ⟨Cj, hCj, hbj⟩
    refine ((integrable_pow_rho (1 + (psiPoly i).natDegree + (psiPoly j).natDegree)).const_mul
      (Ci * Cj)).mono' (((continuous_specPt.mul (continuous_star.comp (continuous_eval_poly _))).mul
        (continuous_eval_poly _)).mul continuous_rho_c).aestronglyMeasurable ?_
    filter_upwards with t
    rw [norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (rho_nonneg t)]
    have hs : ‖specPt t‖ ≤ 1 + |t| :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (by simp [specPt]; linarith)
    calc ‖specPt t‖ * ‖(psiPoly i).eval (t : ℂ)‖ * ‖(psiPoly j).eval (t : ℂ)‖ * rho t
        ≤ (1 + |t|) * (Ci * (1 + |t|) ^ (psiPoly i).natDegree) *
            (Cj * (1 + |t|) ^ (psiPoly j).natDegree) * rho t :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hs (hbi t) (norm_nonneg _)
            (by positivity)) (hbj t) (norm_nonneg _) (by positivity)) (rho_nonneg t)
      _ = Ci * Cj * ((1 + |t|) ^ (1 + (psiPoly i).natDegree + (psiPoly j).natDegree) * rho t) := by
          rw [pow_add, pow_add, pow_one]; ring
  have hint2 : Integrable (fun t : ℝ => x *
      (star ((psiPoly i).eval (t : ℂ)) * (psiPoly j).eval (t : ℂ) * (rho t : ℂ))) := by
    rcases poly_eval_bound (psiPoly i) with ⟨Ci, hCi, hbi⟩
    rcases poly_eval_bound (psiPoly j) with ⟨Cj, hCj, hbj⟩
    refine ((integrable_pow_rho ((psiPoly i).natDegree + (psiPoly j).natDegree)).const_mul
      (‖x‖ * Ci * Cj)).mono' (continuous_const.mul ((continuous_poly_pair i j).mul continuous_rho_c)).aestronglyMeasurable ?_
    filter_upwards with t
    rw [norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (rho_nonneg t)]
    calc ‖x‖ * (‖(psiPoly i).eval (t : ℂ)‖ * ‖(psiPoly j).eval (t : ℂ)‖ * rho t)
        ≤ ‖x‖ * ((Ci * (1 + |t|) ^ (psiPoly i).natDegree) *
            (Cj * (1 + |t|) ^ (psiPoly j).natDegree) * rho t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul (hbi t) (hbj t) (norm_nonneg _) (by positivity)) (rho_nonneg t))
            (norm_nonneg x)
      _ = ‖x‖ * Ci * Cj * ((1 + |t|) ^ ((psiPoly i).natDegree + (psiPoly j).natDegree) * rho t) := by
          rw [pow_add]; ring
  simp only [matShift, matAdd, matSmul, matOne, bernB, bernCalcMat, id_eq]
  have heq : (fun t : ℝ => (specPt t + x) *
      star ((psiPoly i).eval (t : ℂ)) * (psiPoly j).eval (t : ℂ) * (rho t : ℂ)) =
      fun t => specPt t * star ((psiPoly i).eval (t : ℂ)) * (psiPoly j).eval (t : ℂ) * (rho t : ℂ) +
        x * (star ((psiPoly i).eval (t : ℂ)) * (psiPoly j).eval (t : ℂ) * (rho t : ℂ)) := by
    ext t; ring
  rw [heq, integral_add hint1 hint2, integral_const_mul, psiPoly_orthonormal]

/-- Three-term polynomial expansion `(z(t) + x) P_j(t) = ∑_{k < j+2} (B + x I)_{k, j} P_k(t)`. -/
lemma specPt_mul_psiPoly (x : ℂ) (j : ℕ) (t : ℝ) :
    (specPt t + x) * (psiPoly j).eval (t : ℂ) =
      ∑ k ∈ Finset.range (j + 2), matShift bernB x k j * (psiPoly k).eval (t : ℂ) := by
  set q : Polynomial ℂ := (Polynomial.C (-1 / 2 + x) + Polynomial.C I * Polynomial.X) * psiPoly j
  have hdeg : q.degree ≤ ((j + 1 : ℕ) : WithBot ℕ) := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · refine Polynomial.degree_le_natDegree.trans ?_
      have hlin : (Polynomial.C (-1 / 2 + x) + Polynomial.C I * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      exact_mod_cast Polynomial.natDegree_mul_le.trans (by linarith [psiPoly_natDegree_le j])
  have hmem : polyToL2 q ∈ Submodule.span ℂ (psi '' Set.Iic (j + 1)) := by
    rw [span_psi_Iic]; exact ⟨q, Polynomial.mem_degreeLE.mpr hdeg, rfl⟩
  -- Finite orthonormal expansion in span {psi 0, ..., psi (j + 1)}
  set r : Polynomial ℂ := ∑ k ∈ Finset.range (j + 2), Polynomial.C (matShift bernB x k j) * psiPoly k
  have hcoeff : ∀ k : ℕ, inner ℂ (psi k) (polyToL2 q) = matShift bernB x k j := by
    intro k
    rw [← psiPoly_toL2 k, polyToL2_inner, matShift_bernB_eq, bernCalcMat]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [specPt]
    have hqev : q.eval (u : ℂ) = (-1 / 2 + x + I * (u : ℂ)) * (psiPoly j).eval (u : ℂ) := by
      simp [q]
    rw [hqev]; ring
  have hdiff_orth : ∀ k ≤ j + 1, inner ℂ (psi k) (polyToL2 q - polyToL2 r) = 0 := by
    intro k hk
    rw [inner_sub_right, hcoeff k]
    simp only [r, map_sum, ← Polynomial.smul_eq_C_mul, map_smul, psiPoly_toL2, inner_sum,
      inner_smul_right]
    have hkr : k ∈ Finset.range (j + 2) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    rw [Finset.sum_eq_single k
      (fun m _ hmk => by rw [psi_orthonormal.2 (Ne.symm hmk), mul_zero])
      (fun hn => (hn hkr).elim),
      inner_self_eq_norm_sq_to_K, psi_orthonormal.1 k]
    simp
  have hr_mem : polyToL2 r ∈ Submodule.span ℂ (psi '' Set.Iic (j + 1)) := by
    simp only [r, map_sum, ← Polynomial.smul_eq_C_mul, map_smul, psiPoly_toL2]
    exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, Set.mem_Iic.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), rfl⟩)
  have hself : inner ℂ (polyToL2 q - polyToL2 r) (polyToL2 q - polyToL2 r) = 0 := by
    have hsub : polyToL2 q - polyToL2 r ∈ Submodule.span ℂ (psi '' Set.Iic (j + 1)) :=
      Submodule.sub_mem _ hmem hr_mem
    refine Submodule.span_induction (p := fun v _ => inner ℂ v (polyToL2 q - polyToL2 r) = 0)
      ?_ (inner_zero_left _)
      (fun _ _ _ _ h1 h2 => by rw [inner_add_left, h1, h2, add_zero])
      (fun _ _ _ h1 => by rw [inner_smul_left, h1, mul_zero]) hsub
    rintro _ ⟨k, hk, rfl⟩
    exact hdiff_orth k (Set.mem_Iic.mp hk)
  have hqr : q = r := polyToL2_injective (sub_eq_zero.mp (inner_self_eq_zero.mp hself))
  have hev := congr_arg (Polynomial.eval (t : ℂ)) hqr
  have hql : q.eval (t : ℂ) = (specPt t + x) * (psiPoly j).eval (t : ℂ) := by
    simp only [q, specPt, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X]
    ring
  have hrl : r.eval (t : ℂ) =
      ∑ k ∈ Finset.range (j + 2), matShift bernB x k j * (psiPoly k).eval (t : ℂ) := by
    simp only [r, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  rwa [hql, hrl] at hev

lemma matShift_eq_zero_of_gt (x : ℂ) {i j : ℕ} (h : i + 1 < j ∨ j + 1 < i) :
    matShift bernB x i j = 0 := by
  have hne : i ≠ j := by omega
  simp [matShift, matAdd, matSmul, matOne, hne, bernB_eq_zero_of_gt h]

/-- Exact polynomial power law: `((B + x I)^n)_{i, j} = calcMat((z + x)^n)_{i, j}` for all `n, x`. -/
theorem bernCalcMat_pow (n : ℕ) (x : ℂ) :
    bernCalcMat (fun z => (z + x) ^ n) = matPow (matShift bernB x) n := by
  induction n with
  | zero =>
    ext i j
    simp only [bernCalcMat, pow_zero, one_mul, matPow, matOne, psiPoly_orthonormal]
  | succ n ih =>
    ext i j
    rw [matPow, ← ih, matMul, tsum_eq_sum (s := Finset.range (j + 2)) fun k hk => by
      rw [Finset.mem_range, not_lt] at hk
      rw [matShift_eq_zero_of_gt x (Or.inr (by omega)), mul_zero]]
    have hint_k : ∀ k : ℕ, Integrable (fun t : ℝ =>
        (specPt t + x) ^ n * star ((psiPoly i).eval (t : ℂ)) *
          (matShift bernB x k j * (psiPoly k).eval (t : ℂ)) * (rho t : ℂ)) := by
      intro k
      rcases poly_eval_bound (psiPoly i) with ⟨Ci, hCi, hbi⟩
      rcases poly_eval_bound (psiPoly k) with ⟨Ck, hCk, hbk⟩
      set A : ℝ := 1 + ‖x‖
      set D : ℕ := n + (psiPoly i).natDegree + (psiPoly k).natDegree
      refine ((integrable_pow_rho D).const_mul (A ^ n * Ci * ‖matShift bernB x k j‖ * Ck)).mono'
        (((((continuous_specPt.add continuous_const).pow n).mul
          (continuous_star.comp (continuous_eval_poly _))).mul
          (continuous_const.mul (continuous_eval_poly _))).mul continuous_rho_c).aestronglyMeasurable ?_
      filter_upwards with t
      simp only [norm_mul, norm_pow, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (rho_nonneg t)]
      have hs : ‖specPt t + x‖ ≤ A * (1 + |t|) := by
        calc ‖specPt t + x‖ ≤ ‖specPt t‖ + ‖x‖ := norm_add_le _ _
          _ ≤ (1 + |t|) + ‖x‖ := add_le_add
              ((Complex.norm_le_abs_re_add_abs_im _).trans (by simp [specPt]; linarith)) le_rfl
          _ ≤ A * (1 + |t|) := by simp only [A]; nlinarith [norm_nonneg x, abs_nonneg t]
      calc ‖specPt t + x‖ ^ n * ‖(psiPoly i).eval (t : ℂ)‖ *
            (‖matShift bernB x k j‖ * ‖(psiPoly k).eval (t : ℂ)‖) * rho t
          ≤ (A * (1 + |t|)) ^ n * (Ci * (1 + |t|) ^ (psiPoly i).natDegree) *
              (‖matShift bernB x k j‖ * (Ck * (1 + |t|) ^ (psiPoly k).natDegree)) * rho t :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
              (pow_le_pow_left₀ (norm_nonneg _) hs n) (hbi t) (norm_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_left (hbk t) (norm_nonneg _)) (by positivity) (by positivity))
              (rho_nonneg t)
        _ = A ^ n * Ci * ‖matShift bernB x k j‖ * Ck * ((1 + |t|) ^ D * rho t) := by
            simp only [D, mul_pow, pow_add]; ring
    have hexp : ∀ t : ℝ, (specPt t + x) ^ (n + 1) *
        star ((psiPoly i).eval (t : ℂ)) * (psiPoly j).eval (t : ℂ) * (rho t : ℂ) =
        ∑ k ∈ Finset.range (j + 2), (specPt t + x) ^ n * star ((psiPoly i).eval (t : ℂ)) *
          (matShift bernB x k j * (psiPoly k).eval (t : ℂ)) * (rho t : ℂ) := by
      intro t
      rw [pow_succ, show (specPt t + x) ^ n * (specPt t + x) *
        star ((psiPoly i).eval (t : ℂ)) * (psiPoly j).eval (t : ℂ) * (rho t : ℂ) =
        (specPt t + x) ^ n * star ((psiPoly i).eval (t : ℂ)) *
          ((specPt t + x) * (psiPoly j).eval (t : ℂ)) * (rho t : ℂ) by ring,
        specPt_mul_psiPoly x j t, Finset.mul_sum, Finset.sum_mul]
    simp only [bernCalcMat]
    simp_rw [hexp]
    rw [integral_finsetSum _ fun k _ => hint_k k]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (fun t : ℝ => (specPt t + x) ^ n * star ((psiPoly i).eval (t : ℂ)) *
        (matShift bernB x k j * (psiPoly k).eval (t : ℂ)) * (rho t : ℂ)) =
        fun t => ((specPt t + x) ^ n * star ((psiPoly i).eval (t : ℂ)) *
          (psiPoly k).eval (t : ℂ) * (rho t : ℂ)) * matShift bernB x k j := by
      ext t; ring
    rw [this, integral_mul_const]

lemma eLpNorm_mul_le_of_bound {g : ℂ → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hMb : ∀ t : ℝ, ‖g (specPt t)‖ ≤ M) (f : Lp ℂ 2 mu) :
    (eLpNorm (fun t : ℝ => g (specPt t) * (f : ℝ → ℂ) t) 2 mu).toReal ≤ M * ‖f‖ := by
  have hle : eLpNorm (fun t : ℝ => g (specPt t) * (f : ℝ → ℂ) t) 2 mu ≤
      eLpNorm ((M : ℂ) • (fun t : ℝ => (f : ℝ → ℂ) t)) 2 mu :=
    eLpNorm_mono_ae (Eventually.of_forall fun t => by
      change ‖g (specPt t) * (f : ℝ → ℂ) t‖ ≤ ‖(M : ℂ) • (f : ℝ → ℂ) t‖
      rw [norm_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hM0]
      exact mul_le_mul_of_nonneg_right (hMb t) (norm_nonneg _))
  have hsm : eLpNorm ((M : ℂ) • (fun t : ℝ => (f : ℝ → ℂ) t)) 2 mu =
      ENNReal.ofReal M * eLpNorm (fun t : ℝ => (f : ℝ → ℂ) t) 2 mu := by
    rw [eLpNorm_const_smul]
    congr 1
    rw [← enorm_norm, Complex.norm_real, Real.norm_of_nonneg hM0, Real.enorm_eq_ofReal hM0]
  rw [hsm] at hle
  calc (eLpNorm (fun t : ℝ => g (specPt t) * (f : ℝ → ℂ) t) 2 mu).toReal
      ≤ (ENNReal.ofReal M * eLpNorm (fun t : ℝ => (f : ℝ → ℂ) t) 2 mu).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).2.ne) hle
    _ = M * ‖f‖ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0, Lp.norm_def]

def IsBoundedOnCrit (g : ℂ → ℂ) : Prop :=
  AEStronglyMeasurable (fun t : ℝ => g (specPt t)) mu ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖g (specPt t)‖ ≤ M

lemma memLp_mul_of_cond {g : ℂ → ℂ} (hg : IsBoundedOnCrit g)
    (f : Lp ℂ 2 mu) : MemLp (fun t : ℝ => g (specPt t) * (f : ℝ → ℂ) t) 2 mu :=
  MemLp.of_le_mul (Lp.memLp f) (hg.1.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun t => by
      change ‖g (specPt t) * (f : ℝ → ℂ) t‖ ≤ _
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hg.2.choose_spec.2 t) (norm_nonneg _))

def multL2OfCond (g : ℂ → ℂ) (hg : IsBoundedOnCrit g) : Lp ℂ 2 mu →L[ℂ] Lp ℂ 2 mu :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul_of_cond hg f).toLp (fun t => g (specPt t) * (f : ℝ → ℂ) t)
      map_add' := fun f₁ f₂ => by
        rw [← MemLp.toLp_add (memLp_mul_of_cond hg f₁) (memLp_mul_of_cond hg f₂)]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f₁ f₂] with t ht
        change g (specPt t) * ((f₁ + f₂ : Lp ℂ 2 mu) : ℝ → ℂ) t =
          g (specPt t) * (f₁ : ℝ → ℂ) t + g (specPt t) * (f₂ : ℝ → ℂ) t
        rw [ht, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, ← MemLp.toLp_const_smul c (memLp_mul_of_cond hg f)]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with t ht
        change g (specPt t) * (((c • f : Lp ℂ 2 mu) : ℝ → ℂ) t) =
          c * (g (specPt t) * (f : ℝ → ℂ) t)
        rw [ht, Pi.smul_apply, smul_eq_mul]; ring }
    hg.2.choose
    (fun f => by
      change ‖(memLp_mul_of_cond hg f).toLp (fun t => g (specPt t) * (f : ℝ → ℂ) t)‖ ≤ _
      rw [Lp.norm_toLp]
      exact eLpNorm_mul_le_of_bound hg.2.choose_spec.1 hg.2.choose_spec.2 f)

/-- Bounded multiplication operator `f ↦ (t ↦ g(specPt t) * f(t))` on `L²(ℝ, mu)`. -/
def multL2 (g : ℂ → ℂ) : Lp ℂ 2 mu →L[ℂ] Lp ℂ 2 mu :=
  open scoped Classical in
  if hg : IsBoundedOnCrit g then multL2OfCond g hg else 0

lemma multL2_cond {g : ℂ → ℂ} (hmeas : ContinuousOn g {z : ℂ | z.re = -1 / 2})
    {M : ℝ} (hM0 : 0 ≤ M) (hMb : ∀ t : ℝ, ‖g (specPt t)‖ ≤ M) :
    IsBoundedOnCrit g :=
  ⟨(hmeas.comp_continuous continuous_specPt fun t => by simp [specPt]).aestronglyMeasurable,
    ⟨M, hM0, hMb⟩⟩

lemma multL2_coeFn {g : ℂ → ℂ} (hg : IsBoundedOnCrit g) (f : Lp ℂ 2 mu) :
    ∀ᵐ t ∂mu, (multL2 g f : ℝ → ℂ) t = g (specPt t) * (f : ℝ → ℂ) t := by
  classical
  have h1 : multL2 g = multL2OfCond g hg := dif_pos hg
  rw [h1]
  change (multL2OfCond g hg f : ℝ → ℂ) =ᵐ[mu] _
  exact MemLp.coeFn_toLp (memLp_mul_of_cond hg f)

lemma multL2_norm_le {g : ℂ → ℂ}
    (hg : IsBoundedOnCrit g)
    {M : ℝ} (hM0 : 0 ≤ M) (hMb : ∀ t : ℝ, ‖g (specPt t)‖ ≤ M) :
    ‖multL2 g‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun f => ?_
  rw [Lp.norm_def, eLpNorm_congr_ae (multL2_coeFn hg f)]
  exact eLpNorm_mul_le_of_bound hM0 hMb f

/-- Bounded functional calculus conjugated to `Seq2 = ℓ²(ℕ)` via `polyBasis`. -/
def bernCalcBounded (g : ℂ → ℂ) : Seq2 →L[ℂ] Seq2 :=
  polyBasis.repr.toLinearIsometry.toContinuousLinearMap ∘L
    multL2 g ∘L polyBasis.repr.symm.toLinearIsometry.toContinuousLinearMap

lemma bernCalcBounded_id : bernCalcBounded (fun _ => 1) = ContinuousLinearMap.id ℂ Seq2 := by
  have hg := multL2_cond (g := fun _ => (1 : ℂ)) continuousOn_const zero_le_one (fun _ => by norm_num)
  have hm : multL2 (fun _ => 1) = ContinuousLinearMap.id ℂ (Lp ℂ 2 mu) := by
    ext1 f; refine Lp.ext_iff.mpr ?_
    filter_upwards [multL2_coeFn hg f] with t ht; simp [ht]
  ext1 v; simp [bernCalcBounded, hm]

lemma bernCalcBounded_mul {g h : ℂ → ℂ}
    (hg : IsBoundedOnCrit g) (hh : IsBoundedOnCrit h) :
    bernCalcBounded (fun z => g z * h z) = bernCalcBounded g * bernCalcBounded h := by
  rcases hg.2 with ⟨Mg, hMg0, hMgb⟩
  rcases hh.2 with ⟨Mh, hMh0, hMhb⟩
  have hgh : IsBoundedOnCrit (fun z => g z * h z) :=
    ⟨hg.1.mul hh.1, ⟨Mg * Mh, mul_nonneg hMg0 hMh0, fun t => by
      rw [norm_mul]; exact mul_le_mul (hMgb t) (hMhb t) (norm_nonneg _) hMg0⟩⟩
  have hm : multL2 (fun z => g z * h z) = multL2 g ∘L multL2 h := by
    ext1 f; refine Lp.ext_iff.mpr ?_
    filter_upwards [multL2_coeFn hgh f, multL2_coeFn hg (multL2 h f), multL2_coeFn hh f]
      with t h1 h2 h3
    simp [h1, h2, h3, mul_assoc]
  ext1 v; simp [bernCalcBounded, hm]

lemma bernCalcBounded_norm_le {g : ℂ → ℂ}
    (hg : IsBoundedOnCrit g)
    {M : ℝ} (hM0 : 0 ≤ M) (hMb : ∀ t : ℝ, ‖g (specPt t)‖ ≤ M) :
    ‖bernCalcBounded g‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun v => ?_
  simp only [bernCalcBounded, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.norm_map]
  calc ‖multL2 g (polyBasis.repr.symm v)‖
      ≤ ‖multL2 g‖ * ‖polyBasis.repr.symm v‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖multL2 g‖ * ‖v‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right (multL2_norm_le hg hM0 hMb) (norm_nonneg v)

lemma opMatrix_bernCalcBounded {g : ℂ → ℂ}
    (hg : IsBoundedOnCrit g) :
    opMatrix (bernCalcBounded g) = bernCalcMat g := by
  ext i j
  simp only [opMatrix, bernCalcBounded, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  have hsymm : ∀ k : ℕ, polyBasis.repr.symm (lp.single 2 k (1 : ℂ)) = psi k := fun k => by
    simp [HilbertBasis.repr_symm_single]
  rw [← polyBasis.repr.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
    hsymm i, hsymm j, L2.inner_def, ← psiPoly_toL2 i, ← psiPoly_toL2 j, bernCalcMat,
    ← integral_mu_complex]
  refine integral_congr_ae ?_
  filter_upwards [polyToL2_coeFn (psiPoly i), polyToL2_coeFn (psiPoly j),
    multL2_coeFn hg (polyToL2 (psiPoly j))] with t hi hj hm
  rw [hi, hm, hj, RCLike.inner_apply, ← star_def]; ring

/-- The commuting `ℓ²(ℕ)` resolvent family `R(x) = (B + x I)⁻¹` for `Re x > 1 / 2`. -/
def bernR (x : ℂ) : Seq2 →L[ℂ] Seq2 :=
  open scoped Classical in
  if 1 / 2 < x.re then bernCalcBounded (fun z => (z + x)⁻¹) else 0

lemma bernR_eq {x : ℂ} (hx : 1 / 2 < x.re) :
    bernR x = bernCalcBounded (fun z => (z + x)⁻¹) := by
  classical exact if_pos hx

lemma inv_cond {x : ℂ} (hx : 1 / 2 < x.re) : IsBoundedOnCrit (fun z => (z + x)⁻¹) := by
  refine multL2_cond ?_ (inv_nonneg.mpr (by linarith : 0 ≤ x.re - 1 / 2)) fun t => ?_
  · exact ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) fun z (hz : z.re = -1 / 2) => by
      intro h; have := congr_arg Complex.re h; simp [hz] at this; linarith
  · rw [norm_inv]
    exact inv_anti₀ (by linarith)
      ((show x.re - 1 / 2 ≤ (specPt t + x).re by simp [specPt]; linarith).trans
        (Complex.re_le_norm _))

lemma bernR_pow_opMatrix {x : ℂ} (hx : 1 / 2 < x.re) (k : ℕ) :
    opMatrix (bernR x ^ k) = bernCalcMat (fun z => (z + x) ^ (-(k : ℤ))) := by
  have hpow : bernR x ^ k = bernCalcBounded (fun z => (z + x) ^ (-(k : ℤ))) ∧
      IsBoundedOnCrit (fun z => (z + x) ^ (-(k : ℤ))) := by
    induction k with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, neg_zero, zpow_zero]
      exact ⟨bernCalcBounded_id.symm, multL2_cond (g := fun _ => (1 : ℂ)) continuousOn_const zero_le_one fun _ => by norm_num⟩
    | succ k ih =>
      have h1 := inv_cond hx
      rw [pow_succ, ih.1, bernR_eq hx, ← bernCalcBounded_mul ih.2 h1]
      rcases ih.2.2 with ⟨M1, hM1, hb1⟩
      rcases h1.2 with ⟨M2, hM2, hb2⟩
      have hfun : (fun z : ℂ => (z + x) ^ (-((k + 1 : ℕ) : ℤ))) =
          fun z => (z + x) ^ (-(k : ℤ)) * (z + x)⁻¹ := by
        ext z
        by_cases hz : z + x = 0
        · rw [hz, inv_zero, mul_zero, zero_zpow]; omega
        · rw [show (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) + (-1) by omega, zpow_add₀ hz, zpow_neg_one]
      rw [hfun]
      exact ⟨rfl, ih.2.1.mul h1.1, ⟨M1 * M2, mul_nonneg hM1 hM2, fun t => by
        rw [norm_mul]; exact mul_le_mul (hb1 t) (hb2 t) (norm_nonneg _) hM1⟩⟩
  rw [hpow.1, opMatrix_bernCalcBounded hpow.2]

theorem bernR_isResolvent : IsResolventFamily bernB bernR := by
  refine ⟨fun x hx => ?_, fun x y hx hy => ?_⟩
  · have hc := inv_cond hx
    have hmat : opMatrix (bernR x) = bernCalcMat (fun z => (z + x)⁻¹) := by
      rw [bernR_eq hx, opMatrix_bernCalcBounded hc]
    have hnorm : ‖bernR x‖ ≤ (x.re - 1 / 2)⁻¹ := by
      rw [bernR_eq hx]
      refine bernCalcBounded_norm_le hc (inv_nonneg.mpr (by linarith)) fun t => ?_
      rw [norm_inv]
      exact inv_anti₀ (by linarith)
        ((show x.re - 1 / 2 ≤ (specPt t + x).re by simp [specPt]; linarith).trans
          (Complex.re_le_norm _))
    have hne : ∀ t : ℝ, specPt t + x ≠ 0 := fun t h => by
      have := congr_arg Complex.re h; simp [specPt] at this; linarith
    have hint_inv : ∀ a b : ℕ, Integrable (fun t : ℝ =>
        (specPt t + x)⁻¹ * star ((psiPoly a).eval (t : ℂ)) *
          (psiPoly b).eval (t : ℂ) * (rho t : ℂ)) := by
      intro a b
      rcases poly_eval_bound (psiPoly a) with ⟨Ca, hCa, hba⟩
      rcases poly_eval_bound (psiPoly b) with ⟨Cb, hCb, hbb⟩
      set M : ℝ := (x.re - 1 / 2)⁻¹
      have hM0 : 0 ≤ M := inv_nonneg.mpr (by linarith)
      refine ((integrable_pow_rho ((psiPoly a).natDegree + (psiPoly b).natDegree)).const_mul
        (M * Ca * Cb)).mono'
        ((((Continuous.inv₀ (continuous_specPt.add continuous_const) hne).mul
          (continuous_star.comp (continuous_eval_poly _))).mul (continuous_eval_poly _)).mul
          continuous_rho_c).aestronglyMeasurable ?_
      filter_upwards with t
      simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (rho_nonneg t)]
      have hinv : ‖(specPt t + x)⁻¹‖ ≤ M := by
        rw [norm_inv]; exact inv_anti₀ (by linarith)
          ((show x.re - 1 / 2 ≤ (specPt t + x).re by simp [specPt]; linarith).trans
            (Complex.re_le_norm _))
      calc ‖(specPt t + x)⁻¹‖ * ‖(psiPoly a).eval (t : ℂ)‖ * ‖(psiPoly b).eval (t : ℂ)‖ * rho t
          ≤ M * (Ca * (1 + |t|) ^ (psiPoly a).natDegree) *
              (Cb * (1 + |t|) ^ (psiPoly b).natDegree) * rho t :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hinv (hba t) (norm_nonneg _) hM0)
              (hbb t) (norm_nonneg _) (by positivity)) (rho_nonneg t)
        _ = M * Ca * Cb * ((1 + |t|) ^ ((psiPoly a).natDegree + (psiPoly b).natDegree) * rho t) := by
            rw [pow_add]; ring
    have hsumL : ∀ i j : ℕ, Summable (fun k => matShift bernB x i k * opMatrix (bernR x) k j) :=
      fun i j => summable_of_ne_finset_zero (s := Finset.range (i + 2)) fun k hk => by
        rw [Finset.mem_range, not_lt] at hk
        rw [matShift_eq_zero_of_gt x (Or.inl (by omega)), zero_mul]
    have hsumR : ∀ i j : ℕ, Summable (fun k => opMatrix (bernR x) i k * matShift bernB x k j) :=
      fun i j => summable_of_ne_finset_zero (s := Finset.range (j + 2)) fun k hk => by
        rw [Finset.mem_range, not_lt] at hk
        rw [matShift_eq_zero_of_gt x (Or.inr (by omega)), mul_zero]
    -- Right inverse: opMatrix(R x) * (B + x I) = I
    have hRinv : matMul (opMatrix (bernR x)) (matShift bernB x) = matOne := by
      ext i j
      rw [hmat, matMul, tsum_eq_sum (s := Finset.range (j + 2)) fun k hk => by
        rw [Finset.mem_range, not_lt] at hk
        rw [matShift_eq_zero_of_gt x (Or.inr (by omega)), mul_zero]]
      simp only [bernCalcMat, ← integral_mul_const]
      rw [← integral_finsetSum _ fun k _ => (hint_inv i k).mul_const _]
      have hcongr : ∀ t : ℝ, ∑ k ∈ Finset.range (j + 2),
          (specPt t + x)⁻¹ * star ((psiPoly i).eval (t : ℂ)) *
            (psiPoly k).eval (t : ℂ) * (rho t : ℂ) * matShift bernB x k j =
          star ((psiPoly i).eval (t : ℂ)) * (psiPoly j).eval (t : ℂ) * (rho t : ℂ) := by
        intro t
        calc ∑ k ∈ Finset.range (j + 2), _
            = (specPt t + x)⁻¹ * star ((psiPoly i).eval (t : ℂ)) *
                (∑ k ∈ Finset.range (j + 2), matShift bernB x k j * (psiPoly k).eval (t : ℂ)) *
                (rho t : ℂ) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ => by ring
          _ = (specPt t + x)⁻¹ * star ((psiPoly i).eval (t : ℂ)) *
                ((specPt t + x) * (psiPoly j).eval (t : ℂ)) * (rho t : ℂ) := by
              rw [← specPt_mul_psiPoly x j t]
          _ = star ((psiPoly i).eval (t : ℂ)) * (psiPoly j).eval (t : ℂ) * (rho t : ℂ) := by
              have := hne t; field_simp
      simp_rw [hcongr]
      rw [psiPoly_orthonormal, matOne]
    -- Left inverse: (B + x I) * opMatrix(R x) = I using skew-Hermitian reflection of specPt
    have hadj : ∀ a b : ℕ,
        matShift bernB x a b = -star (matShift bernB (1 - star x) b a) := by
      intro a b
      rw [matShift_bernB_eq, matShift_bernB_eq, bernCalcMat, bernCalcMat]
      change _ = -((starRingEnd ℂ) (∫ t : ℝ, _))
      rw [← integral_conj, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      have hsp : -star (specPt t + (1 - star x)) = specPt t + x := by
        apply Complex.ext <;> simp [specPt] <;> ring
      have hρc : star (rho t : ℂ) = (rho t : ℂ) := Complex.conj_ofReal _
      simp only [map_mul, ← star_def, star_star, hρc]
      rw [← hsp]; ring
    have hLinv : matMul (matShift bernB x) (opMatrix (bernR x)) = matOne := by
      ext i j
      rw [hmat, matMul, tsum_eq_sum (s := Finset.range (i + 2)) fun k hk => by
        rw [Finset.mem_range, not_lt] at hk
        rw [matShift_eq_zero_of_gt x (Or.inl (by omega)), zero_mul]]
      simp only [bernCalcMat, ← integral_const_mul]
      rw [← integral_finsetSum _ fun k _ => (hint_inv k j).const_mul _]
      have hcongr : ∀ t : ℝ, ∑ k ∈ Finset.range (i + 2),
          matShift bernB x i k * ((specPt t + x)⁻¹ * star ((psiPoly k).eval (t : ℂ)) *
            (psiPoly j).eval (t : ℂ) * (rho t : ℂ)) =
          star ((psiPoly i).eval (t : ℂ)) * (psiPoly j).eval (t : ℂ) * (rho t : ℂ) := by
        intro t
        have hsum_st : ∑ k ∈ Finset.range (i + 2),
            matShift bernB x i k * star ((psiPoly k).eval (t : ℂ)) =
            (specPt t + x) * star ((psiPoly i).eval (t : ℂ)) := by
          have h1 : ∑ k ∈ Finset.range (i + 2),
              matShift bernB x i k * star ((psiPoly k).eval (t : ℂ)) =
              -star (∑ k ∈ Finset.range (i + 2),
                matShift bernB (1 - star x) k i * (psiPoly k).eval (t : ℂ)) := by
            rw [star_sum, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun k _ => by rw [hadj i k, star_mul', neg_mul]
          rw [h1, ← specPt_mul_psiPoly (1 - star x) i t, star_mul', ← neg_mul]
          congr 1
          apply Complex.ext <;> simp [specPt] <;> ring
        calc ∑ k ∈ Finset.range (i + 2), _
            = (specPt t + x)⁻¹ * (∑ k ∈ Finset.range (i + 2),
                matShift bernB x i k * star ((psiPoly k).eval (t : ℂ))) *
                (psiPoly j).eval (t : ℂ) * (rho t : ℂ) := by
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ => by ring
          _ = (specPt t + x)⁻¹ * ((specPt t + x) * star ((psiPoly i).eval (t : ℂ))) *
                (psiPoly j).eval (t : ℂ) * (rho t : ℂ) := by rw [hsum_st]
          _ = star ((psiPoly i).eval (t : ℂ)) * (psiPoly j).eval (t : ℂ) * (rho t : ℂ) := by
              have := hne t; field_simp
      simp_rw [hcongr]
      rw [psiPoly_orthonormal, matOne]
    exact ⟨hsumL, hsumR, hLinv, hRinv, hnorm⟩
  · have hcx := inv_cond hx
    have hcy := inv_cond hy
    rw [bernR_eq hx, bernR_eq hy, ← bernCalcBounded_mul hcx hcy,
      ← bernCalcBounded_mul hcy hcx]
    have hcomm : bernCalcBounded (fun z => (z + x)⁻¹ * (z + y)⁻¹) =
        bernCalcBounded (fun z => (z + y)⁻¹ * (z + x)⁻¹) := by
      congr 1; ext z; ring
    refine ⟨hcomm, ?_⟩
    -- First resolvent identity: (z + x)⁻¹ - (z + y)⁻¹ = (y - x) * ((z + x)⁻¹ * (z + y)⁻¹) on Re z = -1/2
    have hmul : multL2 (fun z => (z + x)⁻¹) - multL2 (fun z => (z + y)⁻¹) =
        (y - x) • multL2 (fun z => (z + x)⁻¹ * (z + y)⁻¹) := by
      rcases hcx.2 with ⟨Mx, hMx, hbx⟩
      rcases hcy.2 with ⟨My, hMy, hby⟩
      have hcxy : IsBoundedOnCrit (fun z => (z + x)⁻¹ * (z + y)⁻¹) :=
        ⟨hcx.1.mul hcy.1, ⟨Mx * My, mul_nonneg hMx hMy, fun t => by
          rw [norm_mul]; exact mul_le_mul (hbx t) (hby t) (norm_nonneg _) hMx⟩⟩
      ext1 f; refine Lp.ext_iff.mpr ?_
      filter_upwards [Lp.coeFn_sub (multL2 (fun z => (z + x)⁻¹) f) (multL2 (fun z => (z + y)⁻¹) f),
        multL2_coeFn hcx f, multL2_coeFn hcy f,
        Lp.coeFn_smul (y - x) (multL2 (fun z => (z + x)⁻¹ * (z + y)⁻¹) f),
        multL2_coeFn hcxy f] with t hsub h1 h2 hsm h3
      change ((multL2 (fun z => (z + x)⁻¹) f - multL2 (fun z => (z + y)⁻¹) f : Lp ℂ 2 mu) : ℝ → ℂ) t =
        (((y - x) • multL2 (fun z => (z + x)⁻¹ * (z + y)⁻¹) f : Lp ℂ 2 mu) : ℝ → ℂ) t
      rw [hsub, Pi.sub_apply, h1, h2, hsm, Pi.smul_apply, smul_eq_mul, h3]
      have hnx : specPt t + x ≠ 0 := fun h => by have := congr_arg Complex.re h; simp [specPt] at this; linarith
      have hny : specPt t + y ≠ 0 := fun h => by have := congr_arg Complex.re h; simp [specPt] at this; linarith
      field_simp; ring
    ext1 v
    simp only [bernCalcBounded, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, ← map_sub, ← map_smul]
    congr 1
    simpa using congr_arg (fun T : Lp ℂ 2 mu →L[ℂ] Lp ℂ 2 mu => T (polyBasis.repr.symm v)) hmul

/-- Two bounded operators on `ℓ²(ℕ)` with equal standard-basis matrices coincide. -/
lemma eq_of_opMatrix_eq {T₁ T₂ : Seq2 →L[ℂ] Seq2} (h : opMatrix T₁ = opMatrix T₂) :
    T₁ = T₂ := by
  have hzero : ∀ v : Seq2, (∀ i : ℕ, inner ℂ (lp.single 2 i (1 : ℂ)) v = 0) → v = 0 := by
    intro v hv
    apply lp.ext; ext i
    have hsi : polyBasis.repr.symm (lp.single 2 i (1 : ℂ)) = polyBasis i := by
      simp [HilbertBasis.repr_symm_single]
    have hvi : polyBasis.repr (polyBasis.repr.symm v) i = v i := by simp
    rw [← hvi, polyBasis.repr_apply_apply, ← hsi, polyBasis.repr.symm.inner_map_map, hv i]
    rfl
  have hsingle : ∀ j : ℕ, T₁ (lp.single 2 j (1 : ℂ)) = T₂ (lp.single 2 j (1 : ℂ)) := fun j =>
    sub_eq_zero.mp (hzero _ fun i => by
      rw [inner_sub_right, sub_eq_zero]
      exact congr_fun (congr_fun h i) j)
  ext1 v
  have hs0 : HasSum (fun j : ℕ => v j • polyBasis j) (polyBasis.repr.symm v) := by
    simpa using polyBasis.hasSum_repr (polyBasis.repr.symm v)
  have hs : HasSum (fun j : ℕ => v j • lp.single 2 j (1 : ℂ)) v := by
    have hm := hs0.mapL polyBasis.repr.toLinearIsometry.toContinuousLinearMap
    simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.apply_symm_apply] at hm
    refine hm.congr_fun fun j => ?_
    have hrj : polyBasis.repr (polyBasis j) = lp.single 2 j (1 : ℂ) :=
      polyBasis.repr.symm.injective (by simp [HilbertBasis.repr_symm_single])
    simp only [map_smul, hrj]
  have hs1 : HasSum (fun j : ℕ => T₁ (v j • lp.single 2 j (1 : ℂ))) (T₁ v) := hs.mapL T₁
  have hs2 : HasSum (fun j : ℕ => T₁ (v j • lp.single 2 j (1 : ℂ))) (T₂ v) :=
    (hs.mapL T₂).congr_fun fun j => by
      simp only [map_smul, hsingle j]
  exact hs1.unique hs2

lemma poly_pair_bound (i j : ℕ) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ u : ℝ,
      ‖star ((psiPoly i).eval (u : ℂ)) * (psiPoly j).eval (u : ℂ)‖ ≤ C * (1 + |u|) ^ D := by
  rcases poly_eval_bound (psiPoly i) with ⟨Ci, hCi, hbi⟩
  rcases poly_eval_bound (psiPoly j) with ⟨Cj, hCj, hbj⟩
  refine ⟨Ci * Cj, (psiPoly i).natDegree + (psiPoly j).natDegree, mul_nonneg hCi hCj, fun u => ?_⟩
  rw [norm_mul, norm_star, pow_add]
  calc ‖(psiPoly i).eval (u : ℂ)‖ * ‖(psiPoly j).eval (u : ℂ)‖
      ≤ (Ci * (1 + |u|) ^ (psiPoly i).natDegree) * (Cj * (1 + |u|) ^ (psiPoly j).natDegree) :=
        mul_le_mul (hbi u) (hbj u) (norm_nonneg _) (by positivity)
    _ = Ci * Cj * ((1 + |u|) ^ (psiPoly i).natDegree * (1 + |u|) ^ (psiPoly j).natDegree) := by
        ring

lemma integrable_poly_pair_rho (i j : ℕ) :
    Integrable (fun u : ℝ =>
      ‖star ((psiPoly i).eval (u : ℂ)) * (psiPoly j).eval (u : ℂ)‖ * rho u) := by
  rcases poly_pair_bound i j with ⟨C, D, hC, hbd⟩
  refine ((integrable_pow_rho D).const_mul C).mono'
    ((continuous_poly_pair i j).norm.mul rho_continuous).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (rho_nonneg u))]
  calc ‖star ((psiPoly i).eval (u : ℂ)) * (psiPoly j).eval (u : ℂ)‖ * rho u
      ≤ (C * (1 + |u|) ^ D) * rho u := mul_le_mul_of_nonneg_right (hbd u) (rho_nonneg u)
    _ = C * ((1 + |u|) ^ D * rho u) := by ring

lemma integrableOn_rpow_mul_shift_inv {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ => t ^ (-α) * (δ + t)⁻¹) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun t : ℝ => t ^ (-α)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine (h1.const_mul δ⁻¹).mono'
      (((measurable_id.pow_const (-α)).mul
        (((measurable_const (a := δ)).add measurable_id).inv)).aestronglyMeasurable) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
    have ht0 : 0 < t := ht.1
    have hdt : 0 < δ + t := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (inv_nonneg.mpr hdt.le)),
      mul_comm δ⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hδ (by linarith)) (Real.rpow_nonneg ht0.le _)
  · refine (integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) zero_lt_one).mono'
      (((measurable_id.pow_const (-α)).mul
        (((measurable_const (a := δ)).add measurable_id).inv)).aestronglyMeasurable) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 1 < t) => ?_
    have ht0 : 0 < t := by linarith
    have hdt : 0 < δ + t := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (inv_nonneg.mpr hdt.le)),
      Real.rpow_sub ht0, Real.rpow_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ ht0 (by linarith)) (Real.rpow_nonneg ht0.le _)

lemma cpow_neg_cond {x s : ℂ} (hx : 1 / 2 < x.re) (hs : 0 < s.re) :
    IsBoundedOnCrit (fun z => (z + x) ^ (-s)) := by
  set M : ℝ := (x.re - 1 / 2) ^ (-s.re) * Real.exp (Real.pi * |s.im|)
  refine multL2_cond ?_ (by positivity : 0 ≤ M) fun t => ?_
  · intro z (hz : z.re = -1 / 2)
    exact ((continuousAt_id.add continuousAt_const).cpow continuousAt_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hz]; linarith)))).continuousWithinAt
  · exact norm_cpow_neg_le (by linarith) (by simp [specPt]; linarith) hs

/-- Compatibility of Balakrishnan's fractional power `negPowOp bernR x s` with `bernCalcMat`
and `bernCalcBounded`. -/
theorem bernCalcMat_negPow {x s : ℂ} (hx : 1 / 2 < x.re) (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    bernCalcMat (fun z => (z + x) ^ (-s)) = opMatrix (negPowOp bernR x s) := by
  set δ : ℝ := x.re - 1 / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  -- Continuity and Bochner integrability of t ↦ t^(-s) • bernR (x + t) on (0, ∞)
  have hR_cont : ContinuousOn (fun t : ℝ => bernR (x + (t : ℂ))) (Ioi 0) := by
    intro t₀ (ht₀ : 0 < t₀)
    refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε => ?_)
    refine ⟨min (t₀ / 2) (ε / (δ⁻¹ ^ 2 + 1)), lt_min (half_pos ht₀) (by positivity), fun t ht => ?_⟩
    have ht_pos : 0 < t := by
      have : |t - t₀| < t₀ / 2 := by
        simpa [Real.dist_eq] using lt_of_lt_of_le ht (min_le_left _ _)
      rw [abs_lt] at this; linarith
    have hxt : 1 / 2 < (x + (t : ℂ)).re := by simp; linarith
    have hxt₀ : 1 / 2 < (x + (t₀ : ℂ)).re := by simp; linarith
    have hres := (bernR_isResolvent.2 (x + (t : ℂ)) (x + (t₀ : ℂ)) hxt hxt₀).2
    have hnt : ‖bernR (x + (t : ℂ))‖ ≤ δ⁻¹ :=
      (bernR_isResolvent.1 _ hxt).2.2.2.2.trans (inv_anti₀ hδ (by simp [δ]; linarith))
    have hnt₀ : ‖bernR (x + (t₀ : ℂ))‖ ≤ δ⁻¹ :=
      (bernR_isResolvent.1 _ hxt₀).2.2.2.2.trans (inv_anti₀ hδ (by simp [δ]; linarith))
    rw [dist_eq_norm, hres, show x + (t₀ : ℂ) - (x + (t : ℂ)) = ((t₀ - t : ℝ) : ℂ) by push_cast; ring,
      norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have hdt : |t - t₀| < ε / (δ⁻¹ ^ 2 + 1) := by
      simpa [Real.dist_eq] using lt_of_lt_of_le ht (min_le_right _ _)
    have hprod : ‖bernR (x + (t : ℂ)) * bernR (x + (t₀ : ℂ))‖ ≤ δ⁻¹ ^ 2 :=
      (norm_mul_le _ _).trans (by rw [sq]; exact mul_le_mul hnt hnt₀ (norm_nonneg _) (by positivity))
    calc |t - t₀| * ‖bernR (x + (t : ℂ)) * bernR (x + (t₀ : ℂ))‖
        ≤ |t - t₀| * (δ⁻¹ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < (ε / (δ⁻¹ ^ 2 + 1)) * (δ⁻¹ ^ 2 + 1) :=
          mul_lt_mul_of_pos_right hdt (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hφ_int : IntegrableOn (fun t : ℝ => ((t : ℂ) ^ (-s)) • bernR (x + (t : ℂ))) (Ioi 0) := by
    refine (integrableOn_rpow_mul_shift_inv hs0 hs1 hδ).mono' ?_ ?_
    · refine (ContinuousOn.smul (f := fun t : ℝ => (t : ℂ) ^ (-s)) ?_ hR_cont).aestronglyMeasurable measurableSet_Ioi
      exact fun t (ht : 0 < t) => (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using ht)))).continuousWithinAt
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) => ?_
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, neg_re]
      have hxt : 1 / 2 < (x + (t : ℂ)).re := by simp; linarith
      have hn : ‖bernR (x + (t : ℂ))‖ ≤ (δ + t)⁻¹ := by
        refine (bernR_isResolvent.1 _ hxt).2.2.2.2.trans_eq ?_
        simp only [δ, add_re, ofReal_re]; ring
      exact mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg ht.le _)
  ext i j
  -- Apply the bounded linear matrix-entry functional inside the Bochner integral
  set L : (Seq2 →L[ℂ] Seq2) →L[ℂ] ℂ :=
    (innerSL ℂ (lp.single 2 i (1 : ℂ))).comp
      (ContinuousLinearMap.apply ℂ Seq2 (lp.single 2 j (1 : ℂ)))
  have hL : ∀ T : Seq2 →L[ℂ] Seq2, L T = opMatrix T i j := fun _ => rfl
  simp only [negPowOp, opMatrix, smul_apply, inner_smul_right]
  change _ = _ * L (∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ (-s)) • bernR (x + (t : ℂ)))
  rw [← L.integral_comp_comm hφ_int]
  have hstep : ∫ t in Ioi (0 : ℝ), L (((t : ℂ) ^ (-s)) • bernR (x + (t : ℂ))) =
      ∫ t in Ioi (0 : ℝ), ∫ u : ℝ, ((t : ℂ) ^ (-s) * (specPt u + x + (t : ℂ))⁻¹) *
        (star ((psiPoly i).eval (u : ℂ)) * (psiPoly j).eval (u : ℂ) * (rho u : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have hxt : 1 / 2 < (x + (t : ℂ)).re := by simp; linarith
    rw [map_smul, smul_eq_mul, hL, bernR_eq hxt, opMatrix_bernCalcBounded (inv_cond hxt),
      bernCalcMat, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u => by ring)
  rw [hstep]
  -- Fubini swap via factored L¹ majorant on (0, ∞) × ℝ
  have hprod_int : Integrable (Function.uncurry fun (t u : ℝ) =>
      ((t : ℂ) ^ (-s) * (specPt u + x + (t : ℂ))⁻¹) *
        (star ((psiPoly i).eval (u : ℂ)) * (psiPoly j).eval (u : ℂ) * (rho u : ℂ)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine ((integrableOn_rpow_mul_shift_inv hs0 hs1 hδ).mul_prod
      (integrable_poly_pair_rho i j)).mono' ?_ ?_
    · have hcont : ContinuousOn (fun p : ℝ × ℝ =>
          ((p.1 : ℂ) ^ (-s) * (specPt p.2 + x + (p.1 : ℂ))⁻¹) *
            (star ((psiPoly i).eval (p.2 : ℂ)) * (psiPoly j).eval (p.2 : ℂ) * (rho p.2 : ℂ)))
          (Ioi (0 : ℝ) ×ˢ Set.univ) := by
        refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_)
          ((((continuous_poly_pair i j).mul continuous_rho_c).comp continuous_snd).continuousOn)
        · exact fun p (hp : 0 < p.1 ∧ True) =>
            ((Complex.continuous_ofReal.comp continuous_fst).continuousAt.cpow continuousAt_const
              (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hp.1)))).continuousWithinAt
        · refine ContinuousOn.inv₀ (((continuous_specPt.comp continuous_snd).add continuous_const).add
            (Complex.continuous_ofReal.comp continuous_fst)).continuousOn fun p (hp : 0 < p.1 ∧ True) => ?_
          intro h; have := congr_arg Complex.re h; simp [specPt] at this; linarith [hp.1]
      rw [show (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) = (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Set.univ) by rw [← Measure.prod_restrict, Measure.restrict_univ]]
      exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
    · rw [show (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) = (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Set.univ) by rw [← Measure.prod_restrict, Measure.restrict_univ]]
      refine (ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mono
        fun p (hp : 0 < p.1 ∧ True) => ?_
      dsimp only [Function.uncurry]
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hp.1, neg_re,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho_nonneg p.2)]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hp.1.le _))
        (mul_nonneg (norm_nonneg _) (rho_nonneg p.2))
      exact inv_anti₀ (by linarith [hp.1])
        ((show δ + p.1 ≤ (specPt p.2 + x + (p.1 : ℂ)).re by simp [specPt, δ]; linarith).trans
          (Complex.re_le_norm _))
  rw [MeasureTheory.integral_integral_swap hprod_int,
    ← integral_const_mul, bernCalcMat]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [integral_mul_const, ← mul_assoc,
    scalar_balakrishnan hs0 hs1 (show 0 < (specPt u + x).re by simp [specPt]; linarith)]
  ring

lemma negPowOp_eq_bernCalcBounded {x s : ℂ} (hx : 1 / 2 < x.re) (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    negPowOp bernR x s = bernCalcBounded (fun z => (z + x) ^ (-s)) :=
  eq_of_opMatrix_eq ((bernCalcMat_negPow hx hs0 hs1).symm.trans
    (opMatrix_bernCalcBounded (cpow_neg_cond hx hs0)).symm)

lemma bernR_pow_mul_negPowOp_opMatrix {x s : ℂ} (hx : 1 / 2 < x.re) (k : ℕ)
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    opMatrix (bernR x ^ k * negPowOp bernR x s) =
      bernCalcMat (fun z => (z + x) ^ (-((k : ℂ) + s))) := by
  have hk_op : bernR x ^ k = bernCalcBounded (fun z => (z + x) ^ (-(k : ℂ))) := by
    refine eq_of_opMatrix_eq ((bernR_pow_opMatrix hx k).trans ?_)
    have hc : IsBoundedOnCrit (fun z => (z + x) ^ (-(k : ℂ))) := by
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · simpa using multL2_cond (g := fun _ => (1 : ℂ)) continuousOn_const zero_le_one fun _ => by norm_num
      · exact cpow_neg_cond hx (by exact_mod_cast hkp)
    rw [opMatrix_bernCalcBounded hc]
    ext i j; simp only [bernCalcMat]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have hne : specPt t + x ≠ 0 := fun h => by
      have := congr_arg Complex.re h; simp [specPt] at this; linarith
    have hpow : (specPt t + x) ^ (-(k : ℤ)) = (specPt t + x) ^ (-(k : ℂ)) := by
      rw [← Complex.cpow_intCast]; push_cast; rfl
    dsimp only; rw [hpow]
  have hkc : IsBoundedOnCrit (fun z => (z + x) ^ (-(k : ℂ))) := by
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · simpa using multL2_cond (g := fun _ => (1 : ℂ)) continuousOn_const zero_le_one fun _ => by norm_num
    · exact cpow_neg_cond hx (by exact_mod_cast hkp)
  have hsc := cpow_neg_cond hx hs0
  have hksc := cpow_neg_cond (s := (k : ℂ) + s) hx (by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    simp only [add_re, natCast_re]; linarith)
  rw [hk_op, negPowOp_eq_bernCalcBounded hx hs0 hs1, ← bernCalcBounded_mul hkc hsc]
  have hmulc : IsBoundedOnCrit (fun z => (z + x) ^ (-(k : ℂ)) * (z + x) ^ (-s)) := by
    rcases hkc.2 with ⟨M1, hM1, hb1⟩
    rcases hsc.2 with ⟨M2, hM2, hb2⟩
    exact ⟨hkc.1.mul hsc.1, ⟨M1 * M2, mul_nonneg hM1 hM2, fun t => by
      change ‖(specPt t + x) ^ (-(k : ℂ)) * (specPt t + x) ^ (-s)‖ ≤ _
      rw [norm_mul]; exact mul_le_mul (hb1 t) (hb2 t) (norm_nonneg _) hM1⟩⟩
  rw [opMatrix_bernCalcBounded hmulc]
  ext i j; simp only [bernCalcMat]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hne : specPt t + x ≠ 0 := fun h => by
    have := congr_arg Complex.re h; simp [specPt] at this; linarith
  dsimp only
  rw [← Complex.cpow_add _ _ hne, show -(k : ℂ) + -s = -((k : ℂ) + s) by ring]

/-- Compatibility of the sectorial operator logarithm `logMatrix bernR x` with `bernCalcMat`. -/
theorem bernCalcMat_log {x : ℂ} (hx : 1 / 2 < x.re) :
    bernCalcMat (fun z => Complex.log (z + x)) = logMatrix bernR x := by
  set m : ℝ := min 1 (x.re - 1 / 2)
  have hm : 0 < m := lt_min zero_lt_one (by linarith)
  have hm_int : IntegrableOn (fun t : ℝ => ((m + t) ^ 2)⁻¹) (Ioi 0) := by
    have h1 : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Ioi m) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hm
    have htr : Integrable (fun t : ℝ => Set.indicator (Ioi m) (fun u => u ^ (-2 : ℝ)) (m + t)) :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr h1).comp_add_left m
    refine (integrable_indicator_iff measurableSet_Ioi).mp (htr.congr (Eventually.of_forall fun t => ?_))
    by_cases ht : 0 < t
    · have hmt : m + t ∈ Ioi m := by simp; linarith
      have ht' : t ∈ Ioi (0 : ℝ) := ht
      dsimp only
      rw [Set.indicator_of_mem hmt, Set.indicator_of_mem ht',
        show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]; rfl
    · have hmt : m + t ∉ Ioi m := by simp; linarith
      have ht' : t ∉ Ioi (0 : ℝ) := ht
      dsimp only; rw [Set.indicator_of_notMem hmt, Set.indicator_of_notMem ht']
  ext i j
  simp only [logMatrix]
  have hstep : ∫ t in Ioi (0 : ℝ),
      (((1 + t : ℝ) : ℂ)⁻¹ * matOne i j - opMatrix (bernR (x + (t : ℂ))) i j) =
      ∫ t in Ioi (0 : ℝ), ∫ u : ℝ, (((1 + t : ℝ) : ℂ)⁻¹ - (specPt u + x + (t : ℂ))⁻¹) *
        (star ((psiPoly i).eval (u : ℂ)) * (psiPoly j).eval (u : ℂ) * (rho u : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have hxt : 1 / 2 < (x + (t : ℂ)).re := by simp; linarith
    have h1 : ((1 + t : ℝ) : ℂ)⁻¹ * matOne i j =
        ∫ u : ℝ, ((1 + t : ℝ) : ℂ)⁻¹ *
          (star ((psiPoly i).eval (u : ℂ)) * (psiPoly j).eval (u : ℂ) * (rho u : ℂ)) := by
      rw [integral_const_mul, psiPoly_orthonormal, matOne]
    have hi1 : Integrable (fun u : ℝ => ((1 + t : ℝ) : ℂ)⁻¹ *
        (star ((psiPoly i).eval (u : ℂ)) * (psiPoly j).eval (u : ℂ) * (rho u : ℂ))) :=
      ((integrable_poly_pair_rho i j).mono' ((continuous_poly_pair i j).mul continuous_rho_c).aestronglyMeasurable (Eventually.of_forall fun u => by
        change ‖(star ((psiPoly i).eval (u : ℂ)) * (psiPoly j).eval (u : ℂ)) * (rho u : ℂ)‖ ≤ _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho_nonneg u)])).const_mul _
    have hi2 : Integrable (fun u : ℝ => (specPt u + x + (t : ℂ))⁻¹ *
        star ((psiPoly i).eval (u : ℂ)) * (psiPoly j).eval (u : ℂ) * (rho u : ℂ)) := by
      refine ((integrable_poly_pair_rho i j).const_mul (m + t)⁻¹).mono' ?_ ?_
      · refine (((Continuous.inv₀ ((continuous_specPt.add continuous_const).add continuous_const) fun u => ?_).mul
          (continuous_star.comp (continuous_eval_poly _))).mul (continuous_eval_poly _)
          |>.mul continuous_rho_c).aestronglyMeasurable
        intro h; have := congr_arg Complex.re h; simp [specPt] at this; linarith
      · filter_upwards with u
        have hinv : ‖(specPt u + x + (t : ℂ))⁻¹‖ ≤ (m + t)⁻¹ := by
          rw [norm_inv]; exact inv_anti₀ (by linarith)
            ((show m + t ≤ (specPt u + x + (t : ℂ)).re by
              simp [specPt]; linarith [min_le_right 1 (x.re - 1 / 2)]).trans (Complex.re_le_norm _))
        rw [mul_assoc _ (star _), norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (rho_nonneg u), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)) (rho_nonneg u)
    rw [h1, bernR_eq hxt, opMatrix_bernCalcBounded (inv_cond hxt), bernCalcMat,
      show (fun u : ℝ => (specPt u + (x + (t : ℂ)))⁻¹ *
        star ((psiPoly i).eval (u : ℂ)) * (psiPoly j).eval (u : ℂ) * (rho u : ℂ)) =
        fun u => (specPt u + x + (t : ℂ))⁻¹ *
          star ((psiPoly i).eval (u : ℂ)) * (psiPoly j).eval (u : ℂ) * (rho u : ℂ) by
        ext u; rw [add_assoc],
      ← integral_sub hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall fun u => by ring)
  rw [hstep]
  -- Factored L¹ majorant on (0, ∞) × ℝ
  rcases poly_pair_bound i j with ⟨C, D, hC, hbd⟩
  have hu_int : Integrable (fun u : ℝ =>
      (2 + ‖x‖) * (1 + |u|) *
        ‖star ((psiPoly i).eval (u : ℂ)) * (psiPoly j).eval (u : ℂ)‖ * rho u) := by
    refine ((integrable_pow_rho (D + 1)).const_mul ((2 + ‖x‖) * C)).mono'
      (((continuous_const.mul (continuous_const.add continuous_abs)).mul
        (continuous_poly_pair i j).norm).mul rho_continuous).aestronglyMeasurable ?_
    filter_upwards with u
    have hρu : 0 ≤ rho u := rho_nonneg u
    rw [Real.norm_of_nonneg (by positivity)]
    calc (2 + ‖x‖) * (1 + |u|) *
          ‖star ((psiPoly i).eval (u : ℂ)) * (psiPoly j).eval (u : ℂ)‖ * rho u
        ≤ (2 + ‖x‖) * (1 + |u|) * (C * (1 + |u|) ^ D) * rho u :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hbd u) (by positivity)) (rho_nonneg u)
      _ = (2 + ‖x‖) * C * ((1 + |u|) ^ (D + 1) * rho u) := by rw [pow_succ]; ring
  have hprod_int : Integrable (Function.uncurry fun (t u : ℝ) =>
      (((1 + t : ℝ) : ℂ)⁻¹ - (specPt u + x + (t : ℂ))⁻¹) *
        (star ((psiPoly i).eval (u : ℂ)) * (psiPoly j).eval (u : ℂ) * (rho u : ℂ)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine (hm_int.mul_prod hu_int).mono' ?_ ?_
    · have hcont : ContinuousOn (fun p : ℝ × ℝ =>
          (((1 + p.1 : ℝ) : ℂ)⁻¹ - (specPt p.2 + x + (p.1 : ℂ))⁻¹) *
            (star ((psiPoly i).eval (p.2 : ℂ)) * (psiPoly j).eval (p.2 : ℂ) * (rho p.2 : ℂ)))
          (Ioi (0 : ℝ) ×ˢ Set.univ) := by
        refine ContinuousOn.mul (ContinuousOn.sub ?_ ?_)
          ((((continuous_poly_pair i j).mul continuous_rho_c).comp continuous_snd).continuousOn)
        · exact ContinuousOn.inv₀ (Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)).continuousOn
            fun p (hp : 0 < p.1 ∧ True) => Complex.ofReal_ne_zero.mpr (by linarith [hp.1])
        · exact ContinuousOn.inv₀ (((continuous_specPt.comp continuous_snd).add continuous_const).add
            (Complex.continuous_ofReal.comp continuous_fst)).continuousOn fun p (hp : 0 < p.1 ∧ True) => by
            intro h; have := congr_arg Complex.re h; simp [specPt] at this; linarith [hp.1]
      rw [show (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) = (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Set.univ) by rw [← Measure.prod_restrict, Measure.restrict_univ]]
      exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
    · rw [show (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) = (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Set.univ) by rw [← Measure.prod_restrict, Measure.restrict_univ]]
      refine (ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mono
        fun p (hp : 0 < p.1 ∧ True) => ?_
      dsimp only [Function.uncurry]
      have h1ne : ((1 + p.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hp.1])
      have hane : specPt p.2 + x + (p.1 : ℂ) ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp [specPt] at this; linarith [hp.1]
      have hdiff_eq : ((1 + p.1 : ℝ) : ℂ)⁻¹ - (specPt p.2 + x + (p.1 : ℂ))⁻¹ =
          (specPt p.2 + x - 1) / (((1 + p.1 : ℝ) : ℂ) * (specPt p.2 + x + (p.1 : ℂ))) := by
        field_simp; push_cast; ring
      have hnum : ‖specPt p.2 + x - 1‖ ≤ (2 + ‖x‖) * (1 + |p.2|) := by
        calc ‖specPt p.2 + x - 1‖ = ‖(specPt p.2 - 1) + x‖ := by congr 1; ring
          _ ≤ ‖specPt p.2 - 1‖ + ‖x‖ := norm_add_le _ _
          _ ≤ (2 + |p.2|) + ‖x‖ := add_le_add
              ((Complex.norm_le_abs_re_add_abs_im _).trans (by simp [specPt]; norm_num)) le_rfl
          _ ≤ (2 + ‖x‖) * (1 + |p.2|) := by nlinarith [norm_nonneg x, abs_nonneg p.2]
      have hden : (m + p.1) ^ 2 ≤ ‖((1 + p.1 : ℝ) : ℂ) * (specPt p.2 + x + (p.1 : ℂ))‖ := by
        rw [norm_mul, sq]
        refine mul_le_mul ?_ ?_ (by linarith [hp.1]) (norm_nonneg _)
        · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hp.1])]
          linarith [min_le_left 1 (x.re - 1 / 2)]
        · exact (show m + p.1 ≤ (specPt p.2 + x + (p.1 : ℂ)).re by
            simp [specPt]; linarith [min_le_right 1 (x.re - 1 / 2)]).trans (Complex.re_le_norm _)
      have hfrac : ‖((1 + p.1 : ℝ) : ℂ)⁻¹ - (specPt p.2 + x + (p.1 : ℂ))⁻¹‖ ≤
          ((m + p.1) ^ 2)⁻¹ * ((2 + ‖x‖) * (1 + |p.2|)) := by
        rw [hdiff_eq, norm_div, div_eq_mul_inv, mul_comm ((m + p.1) ^ 2)⁻¹]
        have hmp1 : 0 < m + p.1 := by linarith [hp.1]
        exact mul_le_mul hnum (inv_anti₀ (pow_pos hmp1 2) hden) (inv_nonneg.mpr (norm_nonneg _))
          (by positivity)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho_nonneg p.2)]
      calc ‖((1 + p.1 : ℝ) : ℂ)⁻¹ - (specPt p.2 + x + (p.1 : ℂ))⁻¹‖ *
            (‖star ((psiPoly i).eval (p.2 : ℂ)) * (psiPoly j).eval (p.2 : ℂ)‖ * rho p.2)
          ≤ (((m + p.1) ^ 2)⁻¹ * ((2 + ‖x‖) * (1 + |p.2|))) *
              (‖star ((psiPoly i).eval (p.2 : ℂ)) * (psiPoly j).eval (p.2 : ℂ)‖ * rho p.2) :=
            mul_le_mul_of_nonneg_right hfrac (mul_nonneg (norm_nonneg _) (rho_nonneg p.2))
        _ = ((m + p.1) ^ 2)⁻¹ * ((2 + ‖x‖) * (1 + |p.2|) *
              ‖star ((psiPoly i).eval (p.2 : ℂ)) * (psiPoly j).eval (p.2 : ℂ)‖ * rho p.2) := by
            ring
  rw [MeasureTheory.integral_integral_swap hprod_int, bernCalcMat]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [integral_mul_const,
    scalar_log_integral (show 0 < (specPt u + x).re by simp [specPt]; linarith)]
  ring

theorem bern_isCompatibleCalculus :
    IsCompatibleCalculus bernB bernR bernCalcBounded bernCalcMat := by
  refine ⟨bernCalcBounded_id, ?_, ?_, ?_, ?_, bernCalcMat_pow, ?_, ?_, ?_⟩
  · intro g h hgc hhc ⟨Mg, hMg⟩ ⟨Mh, hMh⟩
    have c1 := multL2_cond hgc.continuousOn (le_trans (norm_nonneg (g 0)) (hMg 0)) fun t => hMg _
    have c2 := multL2_cond hhc.continuousOn (le_trans (norm_nonneg (h 0)) (hMh 0)) fun t => hMh _
    refine ⟨bernCalcBounded_mul c1 c2, ?_⟩
    rw [← bernCalcBounded_mul c1 c2, ← bernCalcBounded_mul c2 c1]
    congr 1; ext z; ring
  · intro g hgc ⟨Mg, hMg⟩
    exact (opMatrix_bernCalcBounded (multL2_cond hgc.continuousOn
      (le_trans (norm_nonneg (g 0)) (hMg 0)) fun t => hMg _)).symm
  · intro a g h hgc hhc ⟨Cg, Ng, hCg, hgb⟩ ⟨Ch, Nh, hCh, hhb⟩
    ext i j
    rcases poly_pair_bound i j with ⟨Cp, Dp, hCp, hpb⟩
    have hint_of : ∀ (q : ℂ → ℂ) (Cq : ℝ) (Nq : ℕ), Continuous q → 0 ≤ Cq →
        (∀ z : ℂ, ‖q z‖ ≤ Cq * (1 + |z.im|) ^ Nq) →
        Integrable (fun t : ℝ => q (specPt t) *
          star ((psiPoly i).eval (t : ℂ)) * (psiPoly j).eval (t : ℂ) * (rho t : ℂ)) := by
      intro q Cq Nq hqc hCq0 hqb
      refine ((integrable_pow_rho (Nq + Dp)).const_mul (Cq * Cp)).mono'
        ((((hqc.comp continuous_specPt).mul (continuous_star.comp (continuous_eval_poly _))).mul
          (continuous_eval_poly _)).mul continuous_rho_c).aestronglyMeasurable ?_
      filter_upwards with t
      rw [mul_assoc (q _), norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (rho_nonneg t)]
      have hqt : ‖q (specPt t)‖ ≤ Cq * (1 + |t|) ^ Nq := by simpa [specPt] using hqb (specPt t)
      calc ‖q (specPt t)‖ *
            ‖star ((psiPoly i).eval (t : ℂ)) * (psiPoly j).eval (t : ℂ)‖ * rho t
          ≤ (Cq * (1 + |t|) ^ Nq) * (Cp * (1 + |t|) ^ Dp) * rho t :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hqt (hpb t) (norm_nonneg _) (by positivity)) (rho_nonneg t)
        _ = Cq * Cp * ((1 + |t|) ^ (Nq + Dp) * rho t) := by rw [pow_add]; ring
    have hig := hint_of g Cg Ng hgc hCg fun z => hgb z (Set.mem_univ z)
    have hih := hint_of h Ch Nh hhc hCh fun z => hhb z (Set.mem_univ z)
    simp only [bernCalcMat, matAdd, matSmul]
    have heq : (fun t : ℝ => (a * g (specPt t) + h (specPt t)) *
        star ((psiPoly i).eval (t : ℂ)) * (psiPoly j).eval (t : ℂ) * (rho t : ℂ)) =
        fun t => a * (g (specPt t) * star ((psiPoly i).eval (t : ℂ)) *
          (psiPoly j).eval (t : ℂ) * (rho t : ℂ)) +
          (h (specPt t) * star ((psiPoly i).eval (t : ℂ)) *
            (psiPoly j).eval (t : ℂ) * (rho t : ℂ)) := by
      ext t; ring
    rw [heq, integral_add (hig.const_mul a) hih, integral_const_mul]
  · intro g h C c N hC hc hg_cont hg_bd hg_tend i j
    rcases poly_pair_bound i j with ⟨Cp, Dp, hCp, hpb⟩
    simp only [bernCalcMat]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun t => C * Cp * ((1 + |t|) ^ (N + Dp) * Real.exp (c * |t|) * rho t)) ?_
      ((integrable_pow_exp_rho (N + Dp) hc).const_mul (C * Cp)) ?_ ?_
    · intro n
      have hgn : Continuous (fun t : ℝ => g n (specPt t)) :=
        (hg_cont n).comp_continuous continuous_specPt fun t => by simp [specPt]
      exact (((hgn.mul (continuous_star.comp (continuous_eval_poly _))).mul
        (continuous_eval_poly _)).mul continuous_rho_c).aestronglyMeasurable
    · intro n; filter_upwards with t
      rw [mul_assoc (g n _), norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (rho_nonneg t)]
      have hgt : ‖g n (specPt t)‖ ≤ C * (1 + |t|) ^ N * Real.exp (c * |t|) := by
        simpa [specPt] using hg_bd n (specPt t) (by simp [specPt])
      calc ‖g n (specPt t)‖ *
            ‖star ((psiPoly i).eval (t : ℂ)) * (psiPoly j).eval (t : ℂ)‖ * rho t
          ≤ (C * (1 + |t|) ^ N * Real.exp (c * |t|)) * (Cp * (1 + |t|) ^ Dp) * rho t :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hgt (hpb t) (norm_nonneg _) (by positivity)) (rho_nonneg t)
        _ = C * Cp * ((1 + |t|) ^ (N + Dp) * Real.exp (c * |t|) * rho t) := by
            rw [pow_add]; ring
    · filter_upwards with t
      exact (((hg_tend (specPt t) (by simp [specPt])).mul_const _).mul_const _).mul_const _
  · intro x hx
    rw [bernR_eq hx, opMatrix_bernCalcBounded (inv_cond hx)]
  · intro x s hx hs0 hs1
    exact bernCalcMat_negPow hx hs0 hs1
  · intro x hx
    exact bernCalcMat_log hx

end Part4

end MO431080Proof

open MeasureTheory Filter MO431080Proof in
theorem OMA.solution : type_of% @OMA.S_mo_431080.main := by
  refine ⟨bernB, bernEval, bernR, bernCalcBounded, bernCalcMat,
    bernB_rowColFinite, bernR_isResolvent, bern_isCompatibleCalculus,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have h0 : OMA.S_mo_431080.matShift bernB 0 = bernB := by
      ext i j; simp [OMA.S_mo_431080.matShift, OMA.S_mo_431080.matAdd, OMA.S_mo_431080.matSmul]
    rw [← h0, ← bernCalcMat_pow n 0, bernEval_calcMat]
    simpa [specPt] using integral_bernoulli n
  · intro n x
    rw [← bernCalcMat_pow n x, bernEval_calcMat]
    simpa [specPt, add_comm, add_left_comm, add_assoc] using integral_bernoulli_poly n x
  · have h1 : (1 : ℝ) / 2 < (1 : ℂ).re := by norm_num
    rw [bernR_eq h1, opMatrix_bernCalcBounded (inv_cond h1), bernEval_calcMat]
    refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans integral_inv_one
    rfl
  · intro k hk x hx
    have hxr : (1 : ℝ) / 2 < (x : ℂ).re := by simpa using hx
    have hks : (0 : ℝ) < ((k : ℂ)).re := by
      simp only [Complex.natCast_re]; exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
    rw [bernR_pow_opMatrix hxr k, bernEval_calcMat]
    have hlhs : (∫ t : ℝ, (specPt t + (x : ℂ)) ^ (-(k : ℤ)) * (rho t : ℂ)) =
        ∫ t : ℝ, (-1 / 2 + (t : ℂ) * Complex.I + (x : ℂ)) ^ (-(k : ℂ)) * (rho t : ℂ) := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [specPt]
      rw [← Complex.cpow_intCast]; push_cast; rfl
    rw [hlhs, integral_hurwitz_zeta hks hx]
    congr 1; apply tsum_congr; intro m
    rw [← Complex.cpow_intCast]; push_cast; rfl
  · intro k s hs0 hs1 x hx
    have hxr : (1 : ℝ) / 2 < (x : ℂ).re := by simpa using hx
    have hks : 0 < ((k : ℂ) + s).re := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      simp only [Complex.add_re, Complex.natCast_re]; linarith
    rw [bernR_pow_mul_negPowOp_opMatrix hxr k hs0 hs1, bernEval_calcMat]
    simpa [specPt] using integral_hurwitz_zeta hks hx
  · intro x hx
    have hxr : (1 : ℝ) / 2 < (x : ℂ).re := by simpa using hx
    rw [← bernCalcMat_log hxr, bernEval_calcMat]
    simpa [specPt] using integral_digamma hx
  · intro u x hu hnorm
    rw [bernEval_calcMat]
    simpa [specPt] using integral_todd_exp hu hnorm x
  · intro F x hx hdiff ⟨C, N, hC, hbd⟩
    rw [bernEval_calcMat]
    refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans
      (strip_delta_integral hx hC hdiff fun z h1 h2 => hbd z ⟨h1, h2⟩)
    simp only [specPt]
    have e1 : -1 / 2 + (t : ℂ) * Complex.I + x + 1 = x + 1 / 2 + (t : ℂ) * Complex.I := by ring
    have e2 : -1 / 2 + (t : ℂ) * Complex.I + x = x - 1 / 2 + (t : ℂ) * Complex.I := by ring
    rw [e1, e2]

end
