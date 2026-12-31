import OMAStatements.S_mo_327218_c2

namespace MO327218C2Proof

open Polynomial Real intervalIntegral MeasureTheory Set
open OMA.S_mo_327218_c2

/-!
### Section 1: Binomial, Pochhammer, and Gamma identities
-/

private lemma choose_mul_sub (r : ℝ) (m : ℕ) :
    Ring.choose r m * (r - (m : ℝ)) = ((m + 1 : ℕ) : ℝ) * Ring.choose r (m + 1) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r (m + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose r m
  have h3 : (descPochhammer ℤ (m + 1)).smeval r =
      (descPochhammer ℤ m).smeval r * (r - (m : ℝ)) := by
    rw [descPochhammer_succ_right, smeval_mul, smeval_sub, smeval_X, smeval_natCast,
      pow_one, pow_zero, nsmul_eq_mul, mul_one]
  rw [h1, h2, nsmul_eq_mul, nsmul_eq_mul] at h3
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [Nat.factorial_succ, Nat.cast_mul] at h3
  apply mul_left_cancel₀ hm
  linarith

private lemma choose_succ_mul_eq (r : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * Ring.choose (r + 1) (n + 1) = (r + 1) * Ring.choose r n := by
  have h := Ring.choose_add_smul_choose r n 1
  rw [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_one, Ring.choose_one_right] at h
  exact h

private lemma choose_eq_gamma_div (x : ℝ) (hx : 0 < x + 1) :
    ∀ n : ℕ, Ring.choose (x + (n : ℝ)) n =
      Real.Gamma (x + (n : ℝ) + 1) / ((n.factorial : ℝ) * Real.Gamma (x + 1))
  | 0 => by
    have hg : Real.Gamma (x + 1) ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
    simp [hg]
  | n + 1 => by
    have ih := choose_eq_gamma_div x hx n
    have hstep := choose_succ_mul_eq (x + (n : ℝ)) n
    have h1 : x + ((n + 1 : ℕ) : ℝ) = x + (n : ℝ) + 1 := by push_cast; ring
    have hpos : 0 < x + (n : ℝ) + 1 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hgam : Real.Gamma (x + (n : ℝ) + 1 + 1) =
        (x + (n : ℝ) + 1) * Real.Gamma (x + (n : ℝ) + 1) :=
      Real.Gamma_add_one hpos.ne'
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hg : Real.Gamma (x + 1) ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
    rw [h1]
    apply mul_left_cancel₀ hn1
    rw [hstep, ih, hgam, Nat.factorial_succ, Nat.cast_mul]
    field_simp [hn1, hfac, hg]

private lemma pochhammerReal_pos (a : ℝ) (ha : 0 < a) : ∀ m : ℕ, 0 < pochhammerReal a m
  | 0 => by simp [pochhammerReal]
  | m + 1 => by
    rw [pochhammerReal]
    exact mul_pos (pochhammerReal_pos a ha m) (by positivity)

private lemma pochhammerReal_mul_gamma (a : ℝ) (ha : 0 < a) :
    ∀ m : ℕ, Real.Gamma a * pochhammerReal a m = Real.Gamma (a + (m : ℝ))
  | 0 => by simp [pochhammerReal]
  | m + 1 => by
    rw [pochhammerReal, ← mul_assoc, pochhammerReal_mul_gamma a ha m]
    have hpos : 0 < a + (m : ℝ) := by positivity
    rw [show a + ((m + 1 : ℕ) : ℝ) = (a + (m : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one hpos.ne', mul_comm]

private lemma pochhammerReal_nat_add_one (k : ℕ) :
    ∀ m : ℕ, (k.factorial : ℝ) * pochhammerReal ((k : ℝ) + 1) m = ((k + m).factorial : ℝ)
  | 0 => by simp [pochhammerReal]
  | m + 1 => by
    rw [pochhammerReal, ← mul_assoc, pochhammerReal_nat_add_one k m]
    rw [show k + (m + 1) = (k + m) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

private lemma pochhammerReal_neg_nat (j : ℕ) :
    ∀ m : ℕ, m ≤ j →
      pochhammerReal (-(j : ℝ)) m * ((j - m).factorial : ℝ) = (-1 : ℝ) ^ m * (j.factorial : ℝ)
  | 0, _ => by simp [pochhammerReal]
  | m + 1, hm => by
    have hm' : m ≤ j := Nat.le_of_succ_le hm
    have ih := pochhammerReal_neg_nat j m hm'
    have hsub : j - m = (j - (m + 1)) + 1 := by omega
    rw [pochhammerReal]
    have hfac : ((j - m).factorial : ℝ) =
        (((j - (m + 1)) + 1 : ℕ) : ℝ) * ((j - (m + 1)).factorial : ℝ) := by
      rw [hsub, Nat.factorial_succ, Nat.cast_mul]
    have hcast : (-(j : ℝ) + (m : ℝ)) = -(((j - (m + 1)) + 1 : ℕ) : ℝ) := by
      have h1 : (j : ℝ) = (m : ℝ) + (((j - (m + 1)) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show j = m + (j - (m + 1) + 1) by omega)
      linarith
    calc
      pochhammerReal (-(j : ℝ)) m * (-(j : ℝ) + (m : ℝ)) * ((j - (m + 1)).factorial : ℝ)
          = -(pochhammerReal (-(j : ℝ)) m *
              ((((j - (m + 1)) + 1 : ℕ) : ℝ) * ((j - (m + 1)).factorial : ℝ))) := by
            rw [hcast]; ring
      _ = -(pochhammerReal (-(j : ℝ)) m * ((j - m).factorial : ℝ)) := by rw [← hfac]
      _ = -((-1 : ℝ) ^ m * (j.factorial : ℝ)) := by rw [ih]
      _ = (-1 : ℝ) ^ (m + 1) * (j.factorial : ℝ) := by rw [pow_succ]; ring

/-!
### Section 2: Beta integral and integrability on [-1, 1]
-/

private lemma intervalIntegrable_beta_unit_left (p q : ℝ) (hp : -1 < p) :
    IntervalIntegrable (fun t : ℝ => t ^ p * (1 - t) ^ q) volume 0 (1 / 2) := by
  apply IntervalIntegrable.mul_continuousOn
  · exact intervalIntegral.intervalIntegrable_rpow' hp
  · apply continuousOn_of_forall_continuousAt
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    have hpos : 1 - x ≠ 0 := by linarith [hx.2]
    exact (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl hpos)

private lemma intervalIntegrable_beta_unit (p q : ℝ) (hp : -1 < p) (hq : -1 < q) :
    IntervalIntegrable (fun t : ℝ => t ^ p * (1 - t) ^ q) volume 0 1 := by
  refine (intervalIntegrable_beta_unit_left p q hp).trans ?_
  have hright := (intervalIntegrable_beta_unit_left q p hq).comp_sub_left (1 : ℝ)
  have hlim1 : (1 : ℝ) - 0 = 1 := by norm_num
  have hlim2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hlim1, hlim2] at hright
  refine hright.symm.congr fun t _ => ?_
  simp only [sub_sub_cancel, mul_comm]

private lemma integral_beta_unit (p q : ℝ) (hp : -1 < p) (hq : -1 < q) :
    ∫ t in (0 : ℝ)..1, t ^ p * (1 - t) ^ q =
      Real.Gamma (p + 1) * Real.Gamma (q + 1) / Real.Gamma (p + q + 2) := by
  have hu : (0 : ℝ) < (((p + 1 : ℝ) : ℂ)).re := by simpa using (by linarith : 0 < p + 1)
  have hv : (0 : ℝ) < (((q + 1 : ℝ) : ℂ)).re := by simpa using (by linarith : 0 < q + 1)
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hcongr : ∫ t in (0 : ℝ)..1, ((t ^ p * (1 - t) ^ q : ℝ) : ℂ) =
      Complex.betaIntegral ((p + 1 : ℝ) : ℂ) ((q + 1 : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h1 : (((p + 1 : ℝ) : ℂ) - 1) = (p : ℂ) := by push_cast; ring
    have h2 : (((q + 1 : ℝ) : ℂ) - 1) = (q : ℂ) := by push_cast; ring
    rw [h1, h2, Complex.ofReal_mul, Complex.ofReal_cpow ht0, Complex.ofReal_cpow ht1,
      Complex.ofReal_sub, Complex.ofReal_one]
  rw [hcongr, Complex.betaIntegral_eq_Gamma_mul_div _ _ hu hv]
  have hsum : (((p + 1 : ℝ) : ℂ) + ((q + 1 : ℝ) : ℂ)) = ((p + q + 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsum, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  push_cast
  rfl

private lemma weight_eq_scaled_beta (a b x : ℝ) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    (1 - x) ^ a * (1 + x) ^ b =
      (2 : ℝ) ^ (a + b) * ((-(2 : ℝ)⁻¹ * x + (2 : ℝ)⁻¹) ^ a *
        (1 - (-(2 : ℝ)⁻¹ * x + (2 : ℝ)⁻¹)) ^ b) := by
  have ht1 : 0 ≤ -(2 : ℝ)⁻¹ * x + (2 : ℝ)⁻¹ := by linarith
  have ht2 : 0 ≤ 1 - (-(2 : ℝ)⁻¹ * x + (2 : ℝ)⁻¹) := by linarith
  have h1 : 1 - x = 2 * (-(2 : ℝ)⁻¹ * x + (2 : ℝ)⁻¹) := by ring
  have h2 : 1 + x = 2 * (1 - (-(2 : ℝ)⁻¹ * x + (2 : ℝ)⁻¹)) := by ring
  rw [h1, h2, Real.mul_rpow (by positivity) ht1, Real.mul_rpow (by positivity) ht2,
    Real.rpow_add two_pos]
  ring

private lemma intervalIntegrable_weight (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    IntervalIntegrable (fun x : ℝ => (1 - x) ^ a * (1 + x) ^ b) volume (-1) 1 := by
  have h0 : IntervalIntegrable (fun t : ℝ => t ^ a * (1 - t) ^ b) volume 1 0 :=
    (intervalIntegrable_beta_unit a b ha hb).symm
  have h1 : IntervalIntegrable
      (fun x : ℝ => (-(2 : ℝ)⁻¹ * x + (2 : ℝ)⁻¹) ^ a * (1 - (-(2 : ℝ)⁻¹ * x + (2 : ℝ)⁻¹)) ^ b)
      volume (-1) 1 := by
    have hcomp := (h0.comp_add_right (2 : ℝ)⁻¹).comp_mul_left (c := -(2 : ℝ)⁻¹)
    convert hcomp using 1 <;> norm_num
  refine (h1.const_mul ((2 : ℝ) ^ (a + b))).congr fun x hx => ?_
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
  exact (weight_eq_scaled_beta a b x hx.1.le hx.2).symm

private lemma intervalIntegrable_weight_mul_poly (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    (P : Polynomial ℝ) :
    IntervalIntegrable (fun x : ℝ => (1 - x) ^ a * (1 + x) ^ b * P.eval x) volume (-1) 1 :=
  (intervalIntegrable_weight a b ha hb).mul_continuousOn P.continuous.continuousOn

private lemma integral_weight (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ a * (1 + x) ^ b =
      (2 : ℝ) ^ (a + b + 1) * (Real.Gamma (a + 1) * Real.Gamma (b + 1) / Real.Gamma (a + b + 2)) := by
  have hcongr : ∫ x in (-1 : ℝ)..1, (1 - x) ^ a * (1 + x) ^ b =
      ∫ x in (-1 : ℝ)..1, (2 : ℝ) ^ (a + b) *
        ((-(2 : ℝ)⁻¹ * x + (2 : ℝ)⁻¹) ^ a * (1 - (-(2 : ℝ)⁻¹ * x + (2 : ℝ)⁻¹)) ^ b) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    exact weight_eq_scaled_beta a b x hx.1 hx.2
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := fun t : ℝ => t ^ a * (1 - t) ^ b) (by norm_num : -(2 : ℝ)⁻¹ ≠ 0) (2 : ℝ)⁻¹
  have hlim1 : -(2 : ℝ)⁻¹ * (-1 : ℝ) + (2 : ℝ)⁻¹ = 1 := by norm_num
  have hlim2 : -(2 : ℝ)⁻¹ * (1 : ℝ) + (2 : ℝ)⁻¹ = 0 := by norm_num
  rw [hlim1, hlim2, smul_eq_mul, intervalIntegral.integral_symm 0 1,
    integral_beta_unit a b ha hb] at hsub
  have hpow2 : (2 : ℝ) ^ (a + b + 1) = (2 : ℝ) ^ (a + b) * 2 := by
    rw [Real.rpow_add two_pos, Real.rpow_one]
  have hinv : (-(2 : ℝ)⁻¹)⁻¹ = -2 := by norm_num
  rw [hsub, hpow2, hinv]
  ring

/-!
### Section 3: 1-step Rodrigues derivative identity and Master Rodrigues Formula
-/

private lemma weight_mul_jacobi_eq_sum (α β : ℝ) (n : ℕ) {y : ℝ}
    (hy1 : 0 < 1 - y) (hy2 : 0 < 1 + y) :
    (1 - y) ^ α * (1 + y) ^ β * (jacobiPoly α β n).eval y =
      ∑ s ∈ Finset.range (n + 1),
        (Ring.choose ((n : ℝ) + α) (n - s) * Ring.choose ((n : ℝ) + β) s *
          (-1 : ℝ) ^ s * ((2 : ℝ)⁻¹) ^ n) *
          ((1 - y) ^ (α + (s : ℝ)) * (1 + y) ^ (β + ((n - s : ℕ) : ℝ))) := by
  unfold jacobiPoly
  rw [Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have h1 : (y - 1) * (2 : ℝ)⁻¹ = (-1 : ℝ) * (2 : ℝ)⁻¹ * (1 - y) := by ring
  have h2 : (y + 1) * (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ * (1 + y) := by ring
  rw [h1, h2, mul_pow, mul_pow, mul_pow]
  have hpow2 : ((2 : ℝ)⁻¹) ^ s * ((2 : ℝ)⁻¹) ^ (n - s) = ((2 : ℝ)⁻¹) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hsn]
  rw [Real.rpow_add hy1, Real.rpow_add hy2, Real.rpow_natCast, Real.rpow_natCast]
  calc
    (1 - y) ^ α * (1 + y) ^ β *
        (Ring.choose ((n : ℝ) + α) (n - s) * Ring.choose ((n : ℝ) + β) s *
          ((-1 : ℝ) ^ s * ((2 : ℝ)⁻¹) ^ s * (1 - y) ^ s) *
          (((2 : ℝ)⁻¹) ^ (n - s) * (1 + y) ^ (n - s)))
        = (Ring.choose ((n : ℝ) + α) (n - s) * Ring.choose ((n : ℝ) + β) s *
            (-1 : ℝ) ^ s * (((2 : ℝ)⁻¹) ^ s * ((2 : ℝ)⁻¹) ^ (n - s))) *
            ((1 - y) ^ α * (1 - y) ^ s * ((1 + y) ^ β * (1 + y) ^ (n - s))) := by ring
    _ = _ := by rw [hpow2]

private lemma hasDerivAt_pow_weight (p q : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => (1 - y) ^ p * (1 + y) ^ q)
      (-(p * ((1 - x) ^ (p - 1) * (1 + x) ^ q)) + q * ((1 - x) ^ p * (1 + x) ^ (q - 1))) x := by
  have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
  have hx2 : 1 + x ≠ 0 := by linarith [hx.1]
  have hd1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by norm_num)
  have hd2 : HasDerivAt (fun y : ℝ => 1 + y) 1 x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)).congr_deriv (by norm_num)
  have h1 := hd1.rpow_const (p := p) (Or.inl hx1)
  have h2 := hd2.rpow_const (p := q) (Or.inl hx2)
  exact (h1.fun_mul h2).congr_deriv (by ring)

private lemma hasDerivAt_weight_mul_jacobi (a b : ℝ) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt
      (fun y : ℝ =>
        (1 - y) ^ (a + 1) * (1 + y) ^ (b + 1) * (jacobiPoly (a + 1) (b + 1) k).eval y)
      (-2 * ((k + 1 : ℕ) : ℝ) *
        ((1 - x) ^ a * (1 + x) ^ b * (jacobiPoly a b (k + 1)).eval x)) x := by
  let coeff (s : ℕ) : ℝ :=
    Ring.choose ((k : ℝ) + (a + 1)) (k - s) * Ring.choose ((k : ℝ) + (b + 1)) s *
      (-1 : ℝ) ^ s * ((2 : ℝ)⁻¹) ^ k
  have hev : (fun y : ℝ =>
        (1 - y) ^ (a + 1) * (1 + y) ^ (b + 1) * (jacobiPoly (a + 1) (b + 1) k).eval y)
      =ᶠ[nhds x] fun y : ℝ =>
        ∑ s ∈ Finset.range (k + 1),
          coeff s * ((1 - y) ^ (a + 1 + (s : ℝ)) * (1 + y) ^ (b + 1 + ((k - s : ℕ) : ℝ))) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact weight_mul_jacobi_eq_sum (a + 1) (b + 1) k (by linarith [hy.2]) (by linarith [hy.1])
  have hsum_deriv : HasDerivAt
      (fun y : ℝ =>
        ∑ s ∈ Finset.range (k + 1),
          coeff s * ((1 - y) ^ (a + 1 + (s : ℝ)) * (1 + y) ^ (b + 1 + ((k - s : ℕ) : ℝ))))
      (∑ s ∈ Finset.range (k + 1),
        coeff s *
          (-((a + 1 + (s : ℝ)) *
              ((1 - x) ^ (a + 1 + (s : ℝ) - 1) * (1 + x) ^ (b + 1 + ((k - s : ℕ) : ℝ)))) +
            (b + 1 + ((k - s : ℕ) : ℝ)) *
              ((1 - x) ^ (a + 1 + (s : ℝ)) * (1 + x) ^ (b + 1 + ((k - s : ℕ) : ℝ) - 1)))) x := by
    have hterm : ∀ s ∈ Finset.range (k + 1),
        HasDerivAt
          (fun y : ℝ =>
            coeff s * ((1 - y) ^ (a + 1 + (s : ℝ)) * (1 + y) ^ (b + 1 + ((k - s : ℕ) : ℝ))))
          (coeff s *
            (-((a + 1 + (s : ℝ)) *
                ((1 - x) ^ (a + 1 + (s : ℝ) - 1) * (1 + x) ^ (b + 1 + ((k - s : ℕ) : ℝ)))) +
              (b + 1 + ((k - s : ℕ) : ℝ)) *
                ((1 - x) ^ (a + 1 + (s : ℝ)) * (1 + x) ^ (b + 1 + ((k - s : ℕ) : ℝ) - 1)))) x :=
      fun s _ => (hasDerivAt_pow_weight (a + 1 + (s : ℝ)) (b + 1 + ((k - s : ℕ) : ℝ)) hx).const_mul _
    simpa only [Finset.sum_apply] using HasDerivAt.fun_sum hterm
  refine (hsum_deriv.congr_of_eventuallyEq hev).congr_deriv ?_
  let T (t : ℕ) : ℝ :=
    Ring.choose (((k + 1 : ℕ) : ℝ) + a) (k + 1 - t) *
      Ring.choose (((k + 1 : ℕ) : ℝ) + b) t *
      (-1 : ℝ) ^ t * ((2 : ℝ)⁻¹) ^ k *
      ((1 - x) ^ (a + (t : ℝ)) * (1 + x) ^ (b + ((k + 1 - t : ℕ) : ℝ)))
  have hS1 : ∑ s ∈ Finset.range (k + 1),
      coeff s * ((a + 1 + (s : ℝ)) *
        ((1 - x) ^ (a + 1 + (s : ℝ) - 1) * (1 + x) ^ (b + 1 + ((k - s : ℕ) : ℝ)))) =
      ∑ t ∈ Finset.range (k + 2), ((k + 1 - t : ℕ) : ℝ) * T t := by
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hch := choose_mul_sub (((k + 1 : ℕ) : ℝ) + a) (k - s)
    have hsub1 : ((k + 1 : ℕ) : ℝ) + a - ((k - s : ℕ) : ℝ) = a + 1 + (s : ℝ) := by
      have : (k : ℝ) = ((k - s : ℕ) : ℝ) + (s : ℝ) := by exact_mod_cast (Nat.sub_add_cancel hsk).symm
      push_cast; linarith
    have hidx : k - s + 1 = k + 1 - s := by omega
    rw [hsub1, hidx] at hch
    have hka : (k : ℝ) + (a + 1) = ((k + 1 : ℕ) : ℝ) + a := by push_cast; ring
    have hkb : (k : ℝ) + (b + 1) = ((k + 1 : ℕ) : ℝ) + b := by push_cast; ring
    have he1 : a + 1 + (s : ℝ) - 1 = a + (s : ℝ) := by ring
    have he2 : b + 1 + ((k - s : ℕ) : ℝ) = b + ((k + 1 - s : ℕ) : ℝ) := by
      have : ((k + 1 - s : ℕ) : ℝ) = ((k - s : ℕ) : ℝ) + 1 := by exact_mod_cast hidx.symm
      linarith
    dsimp only [coeff, T]
    rw [hka, hkb, he1, he2]
    calc
      Ring.choose (((k + 1 : ℕ) : ℝ) + a) (k - s) * Ring.choose (((k + 1 : ℕ) : ℝ) + b) s *
          (-1 : ℝ) ^ s * ((2 : ℝ)⁻¹) ^ k *
          ((a + 1 + (s : ℝ)) * ((1 - x) ^ (a + (s : ℝ)) * (1 + x) ^ (b + ((k + 1 - s : ℕ) : ℝ))))
          = (Ring.choose (((k + 1 : ℕ) : ℝ) + a) (k - s) * (a + 1 + (s : ℝ))) *
              (Ring.choose (((k + 1 : ℕ) : ℝ) + b) s * (-1 : ℝ) ^ s * ((2 : ℝ)⁻¹) ^ k *
                ((1 - x) ^ (a + (s : ℝ)) * (1 + x) ^ (b + ((k + 1 - s : ℕ) : ℝ)))) := by ring
      _ = (((k + 1 - s : ℕ) : ℝ) * Ring.choose (((k + 1 : ℕ) : ℝ) + a) (k + 1 - s)) *
              (Ring.choose (((k + 1 : ℕ) : ℝ) + b) s * (-1 : ℝ) ^ s * ((2 : ℝ)⁻¹) ^ k *
                ((1 - x) ^ (a + (s : ℝ)) * (1 + x) ^ (b + ((k + 1 - s : ℕ) : ℝ)))) := by
            rw [hch]
      _ = ((k + 1 - s : ℕ) : ℝ) *
            (Ring.choose (((k + 1 : ℕ) : ℝ) + a) (k + 1 - s) *
              Ring.choose (((k + 1 : ℕ) : ℝ) + b) s * (-1 : ℝ) ^ s * ((2 : ℝ)⁻¹) ^ k *
              ((1 - x) ^ (a + (s : ℝ)) * (1 + x) ^ (b + ((k + 1 - s : ℕ) : ℝ)))) := by ring
  have hS2 : ∑ s ∈ Finset.range (k + 1),
      coeff s * ((b + 1 + ((k - s : ℕ) : ℝ)) *
        ((1 - x) ^ (a + 1 + (s : ℝ)) * (1 + x) ^ (b + 1 + ((k - s : ℕ) : ℝ) - 1))) =
      -(∑ t ∈ Finset.range (k + 2), (t : ℝ) * T t) := by
    conv_rhs => rw [Finset.sum_range_succ']
    rw [Nat.cast_zero, zero_mul, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hch := choose_mul_sub (((k + 1 : ℕ) : ℝ) + b) s
    have hsub1 : ((k + 1 : ℕ) : ℝ) + b - (s : ℝ) = b + 1 + ((k - s : ℕ) : ℝ) := by
      have : (k : ℝ) = ((k - s : ℕ) : ℝ) + (s : ℝ) := by exact_mod_cast (Nat.sub_add_cancel hsk).symm
      push_cast; linarith
    rw [hsub1] at hch
    have hka : (k : ℝ) + (a + 1) = ((k + 1 : ℕ) : ℝ) + a := by push_cast; ring
    have hkb : (k : ℝ) + (b + 1) = ((k + 1 : ℕ) : ℝ) + b := by push_cast; ring
    have he1 : a + 1 + (s : ℝ) = a + ((s + 1 : ℕ) : ℝ) := by push_cast; ring
    have he2 : b + 1 + ((k - s : ℕ) : ℝ) - 1 = b + ((k + 1 - (s + 1) : ℕ) : ℝ) := by
      rw [Nat.succ_sub_succ]; ring
    have hidx : k + 1 - (s + 1) = k - s := Nat.succ_sub_succ k s
    dsimp only [coeff, T]
    rw [hka, hkb, he1, he2, hidx, pow_succ]
    calc
      Ring.choose (((k + 1 : ℕ) : ℝ) + a) (k - s) * Ring.choose (((k + 1 : ℕ) : ℝ) + b) s *
          (-1 : ℝ) ^ s * ((2 : ℝ)⁻¹) ^ k *
          ((b + 1 + ((k - s : ℕ) : ℝ)) *
            ((1 - x) ^ (a + ((s + 1 : ℕ) : ℝ)) * (1 + x) ^ (b + ((k - s : ℕ) : ℝ))))
          = Ring.choose (((k + 1 : ℕ) : ℝ) + a) (k - s) *
              (Ring.choose (((k + 1 : ℕ) : ℝ) + b) s * (b + 1 + ((k - s : ℕ) : ℝ))) *
              (-1 : ℝ) ^ s * ((2 : ℝ)⁻¹) ^ k *
              ((1 - x) ^ (a + ((s + 1 : ℕ) : ℝ)) * (1 + x) ^ (b + ((k - s : ℕ) : ℝ))) := by ring
      _ = Ring.choose (((k + 1 : ℕ) : ℝ) + a) (k - s) *
              (((s + 1 : ℕ) : ℝ) * Ring.choose (((k + 1 : ℕ) : ℝ) + b) (s + 1)) *
              (-1 : ℝ) ^ s * ((2 : ℝ)⁻¹) ^ k *
              ((1 - x) ^ (a + ((s + 1 : ℕ) : ℝ)) * (1 + x) ^ (b + ((k - s : ℕ) : ℝ))) := by
            rw [hch]
      _ = -(((s + 1 : ℕ) : ℝ) *
            (Ring.choose (((k + 1 : ℕ) : ℝ) + a) (k - s) *
              Ring.choose (((k + 1 : ℕ) : ℝ) + b) (s + 1) *
              ((-1 : ℝ) ^ s * (-1 : ℝ)) * ((2 : ℝ)⁻¹) ^ k *
              ((1 - x) ^ (a + ((s + 1 : ℕ) : ℝ)) * (1 + x) ^ (b + ((k - s : ℕ) : ℝ))))) := by
            ring
  have hsplit : ∑ s ∈ Finset.range (k + 1),
      coeff s *
        (-((a + 1 + (s : ℝ)) *
            ((1 - x) ^ (a + 1 + (s : ℝ) - 1) * (1 + x) ^ (b + 1 + ((k - s : ℕ) : ℝ)))) +
          (b + 1 + ((k - s : ℕ) : ℝ)) *
            ((1 - x) ^ (a + 1 + (s : ℝ)) * (1 + x) ^ (b + 1 + ((k - s : ℕ) : ℝ) - 1))) =
      -(∑ s ∈ Finset.range (k + 1),
          coeff s * ((a + 1 + (s : ℝ)) *
            ((1 - x) ^ (a + 1 + (s : ℝ) - 1) * (1 + x) ^ (b + 1 + ((k - s : ℕ) : ℝ))))) +
      ∑ s ∈ Finset.range (k + 1),
          coeff s * ((b + 1 + ((k - s : ℕ) : ℝ)) *
            ((1 - x) ^ (a + 1 + (s : ℝ)) * (1 + x) ^ (b + 1 + ((k - s : ℕ) : ℝ) - 1))) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hsplit, hS1, hS2, weight_mul_jacobi_eq_sum a b (k + 1) (by linarith [hx.2]) (by linarith [hx.1])]
  rw [show -(∑ t ∈ Finset.range (k + 2), ((k + 1 - t : ℕ) : ℝ) * T t) +
        -(∑ t ∈ Finset.range (k + 2), (t : ℝ) * T t) =
      -(∑ t ∈ Finset.range (k + 2), (((k + 1 - t : ℕ) : ℝ) + (t : ℝ)) * T t) by
        rw [← neg_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun t _ => by ring]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htk : t ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hadd : ((k + 1 - t : ℕ) : ℝ) + (t : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel htk
  rw [hadd]
  dsimp only [T]
  rw [pow_succ]
  ring

private lemma rodrigues_step (a b : ℝ) (ha : -1 < a) (hb : -1 < b) (k : ℕ) (Q : Polynomial ℝ) :
    ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ a * (1 + x) ^ b * (jacobiPoly a b (k + 1)).eval x * Q.eval x =
      (2 * ((k + 1 : ℕ) : ℝ))⁻¹ *
        ∫ x in (-1 : ℝ)..1,
          (1 - x) ^ (a + 1) * (1 + x) ^ (b + 1) * (jacobiPoly (a + 1) (b + 1) k).eval x *
            Q.derivative.eval x := by
  let F : ℝ → ℝ := fun y =>
    ((1 - y) ^ (a + 1) * (1 + y) ^ (b + 1) * (jacobiPoly (a + 1) (b + 1) k).eval y) * Q.eval y
  let f1 : ℝ → ℝ := fun x =>
    (-2 * ((k + 1 : ℕ) : ℝ)) *
      ((1 - x) ^ a * (1 + x) ^ b * (jacobiPoly a b (k + 1)).eval x * Q.eval x)
  let f2 : ℝ → ℝ := fun x =>
    (1 - x) ^ (a + 1) * (1 + x) ^ (b + 1) * (jacobiPoly (a + 1) (b + 1) k).eval x *
      Q.derivative.eval x
  have hcont : ContinuousOn F (Set.Icc (-1 : ℝ) 1) := by
    have hc1 : Continuous (fun y : ℝ => (1 - y) ^ (a + 1)) :=
      (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ a + 1)).comp
        (continuous_const.sub continuous_id)
    have hc2 : Continuous (fun y : ℝ => (1 + y) ^ (b + 1)) :=
      (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ b + 1)).comp
        (continuous_const.add continuous_id)
    exact (((hc1.mul hc2).mul (jacobiPoly (a + 1) (b + 1) k).continuous).mul
      Q.continuous).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (f1 x + f2 x) x := by
    intro x hx
    exact ((hasDerivAt_weight_mul_jacobi a b k hx).fun_mul (Q.hasDerivAt x)).congr_deriv
      (by dsimp only [f1, f2]; ring)
  have hint1 : IntervalIntegrable f1 volume (-1) 1 := by
    have h := intervalIntegrable_weight_mul_poly a b ha hb (jacobiPoly a b (k + 1) * Q)
    have h' : IntervalIntegrable
        (fun x : ℝ => (1 - x) ^ a * (1 + x) ^ b * (jacobiPoly a b (k + 1)).eval x * Q.eval x)
        volume (-1) 1 := by
      refine h.congr fun x _ => ?_
      simp [Polynomial.eval_mul, mul_assoc]
    exact h'.const_mul (-2 * ((k + 1 : ℕ) : ℝ))
  have hint2 : IntervalIntegrable f2 volume (-1) 1 := by
    have h := intervalIntegrable_weight_mul_poly (a + 1) (b + 1) (by linarith) (by linarith)
      (jacobiPoly (a + 1) (b + 1) k * Q.derivative)
    refine h.congr fun x _ => ?_
    simp [f2, Polynomial.eval_mul, mul_assoc]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1 : ℝ) ≤ 1) hcont hderiv (hint1.add hint2)
  have hF1 : F 1 = 0 := by
    dsimp only [F]
    rw [sub_self, Real.zero_rpow (by linarith : a + 1 ≠ 0)]
    ring
  have hFm1 : F (-1) = 0 := by
    dsimp only [F]
    have : (1 : ℝ) + (-1 : ℝ) = 0 := by norm_num
    rw [this, Real.zero_rpow (by linarith : b + 1 ≠ 0)]
    ring
  rw [hF1, hFm1, sub_self, intervalIntegral.integral_add hint1 hint2] at hftc
  have hpull : ∫ x in (-1 : ℝ)..1, f1 x =
      (-2 * ((k + 1 : ℕ) : ℝ)) *
        ∫ x in (-1 : ℝ)..1,
          (1 - x) ^ a * (1 + x) ^ b * (jacobiPoly a b (k + 1)).eval x * Q.eval x :=
    intervalIntegral.integral_const_mul _ _
  rw [hpull] at hftc
  have hne : (2 * ((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have heq : (2 * ((k + 1 : ℕ) : ℝ)) *
      ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ a * (1 + x) ^ b * (jacobiPoly a b (k + 1)).eval x * Q.eval x =
      ∫ x in (-1 : ℝ)..1, f2 x := by
    linarith
  calc
    ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ a * (1 + x) ^ b * (jacobiPoly a b (k + 1)).eval x * Q.eval x
        = (2 * ((k + 1 : ℕ) : ℝ))⁻¹ *
            ((2 * ((k + 1 : ℕ) : ℝ)) *
              ∫ x in (-1 : ℝ)..1,
                (1 - x) ^ a * (1 + x) ^ b * (jacobiPoly a b (k + 1)).eval x * Q.eval x) := by
          rw [inv_mul_cancel_left₀ hne]
    _ = (2 * ((k + 1 : ℕ) : ℝ))⁻¹ * ∫ x in (-1 : ℝ)..1, f2 x := by rw [heq]

private lemma jacobiPoly_zero (α β : ℝ) : jacobiPoly α β 0 = 1 := by
  simp [jacobiPoly]

private lemma rodrigues_integral :
    ∀ (n : ℕ) (α β : ℝ), -1 < α → -1 < β → ∀ (Q : Polynomial ℝ),
      ∫ x in (-1 : ℝ)..1,
          (1 - x) ^ α * (1 + x) ^ β * (jacobiPoly α β n).eval x * Q.eval x =
        (((2 : ℝ) ^ n * (n.factorial : ℝ))⁻¹) *
          ∫ x in (-1 : ℝ)..1,
            (1 - x) ^ ((n : ℝ) + α) * (1 + x) ^ ((n : ℝ) + β) *
              (Polynomial.derivative^[n] Q).eval x
  | 0, α, β, _, _, Q => by
    simp [jacobiPoly_zero]
  | n + 1, α, β, hα, hβ, Q => by
    rw [rodrigues_step α β hα hβ n Q,
      rodrigues_integral n (α + 1) (β + 1) (by linarith) (by linarith) Q.derivative]
    rw [← mul_assoc]
    have hcoeff : (2 * ((n + 1 : ℕ) : ℝ))⁻¹ * ((2 : ℝ) ^ n * (n.factorial : ℝ))⁻¹ =
        ((2 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ))⁻¹ := by
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, ← mul_inv]
      congr 1
      ring
    rw [hcoeff]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    have h1 : (n : ℝ) + (α + 1) = ((n + 1 : ℕ) : ℝ) + α := by push_cast; ring
    have h2 : (n : ℝ) + (β + 1) = ((n + 1 : ℕ) : ℝ) + β := by push_cast; ring
    rw [h1, h2, ← Function.iterate_succ_apply Polynomial.derivative n Q]

/-!
### Section 4: Degree, leading coefficient, and Gauss expansion of Legendre polynomials
-/

private lemma jacobi_term_monic (n s : ℕ) :
    ((Polynomial.X - 1 : Polynomial ℝ) ^ s * (Polynomial.X + 1 : Polynomial ℝ) ^ (n - s)).Monic :=
  ((Polynomial.monic_X_sub_C (1 : ℝ)).pow s).mul ((Polynomial.monic_X_add_C (1 : ℝ)).pow (n - s))

private lemma jacobi_term_natDegree {n s : ℕ} (hsn : s ≤ n) :
    ((Polynomial.X - 1 : Polynomial ℝ) ^ s * (Polynomial.X + 1 : Polynomial ℝ) ^ (n - s)).natDegree
      = n := by
  have hm1 : ((Polynomial.X - 1 : Polynomial ℝ) ^ s).Monic :=
    (Polynomial.monic_X_sub_C (1 : ℝ)).pow s
  have hm2 : ((Polynomial.X + 1 : Polynomial ℝ) ^ (n - s)).Monic :=
    (Polynomial.monic_X_add_C (1 : ℝ)).pow (n - s)
  rw [hm1.natDegree_mul hm2, Polynomial.natDegree_pow, Polynomial.natDegree_pow,
    ← Polynomial.C_1, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_add_C]
  omega

private lemma jacobi_summand_eq (α β : ℝ) {n s : ℕ} (hsn : s ≤ n) :
    Polynomial.C (Ring.choose ((n : ℝ) + α) (n - s) * Ring.choose ((n : ℝ) + β) s) *
        ((Polynomial.X - 1) * Polynomial.C ((2 : ℝ)⁻¹)) ^ s *
        ((Polynomial.X + 1) * Polynomial.C ((2 : ℝ)⁻¹)) ^ (n - s) =
      Polynomial.C (((2 : ℝ)⁻¹) ^ n *
        (Ring.choose ((n : ℝ) + α) (n - s) * Ring.choose ((n : ℝ) + β) s)) *
        ((Polynomial.X - 1) ^ s * (Polynomial.X + 1) ^ (n - s)) := by
  have h2 : Polynomial.C (((2 : ℝ)⁻¹) ^ s) * Polynomial.C (((2 : ℝ)⁻¹) ^ (n - s)) =
      Polynomial.C (((2 : ℝ)⁻¹) ^ n) := by
    rw [← Polynomial.C_mul, ← pow_add, Nat.add_sub_of_le hsn]
  rw [mul_pow, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow]
  calc
    Polynomial.C (Ring.choose ((n : ℝ) + α) (n - s) * Ring.choose ((n : ℝ) + β) s) *
        ((Polynomial.X - 1) ^ s * Polynomial.C (((2 : ℝ)⁻¹) ^ s)) *
        ((Polynomial.X + 1) ^ (n - s) * Polynomial.C (((2 : ℝ)⁻¹) ^ (n - s)))
        = (Polynomial.C (((2 : ℝ)⁻¹) ^ s) * Polynomial.C (((2 : ℝ)⁻¹) ^ (n - s))) *
            Polynomial.C (Ring.choose ((n : ℝ) + α) (n - s) * Ring.choose ((n : ℝ) + β) s) *
            ((Polynomial.X - 1) ^ s * (Polynomial.X + 1) ^ (n - s)) := by ring
    _ = Polynomial.C (((2 : ℝ)⁻¹) ^ n) *
          Polynomial.C (Ring.choose ((n : ℝ) + α) (n - s) * Ring.choose ((n : ℝ) + β) s) *
          ((Polynomial.X - 1) ^ s * (Polynomial.X + 1) ^ (n - s)) := by rw [h2]
    _ = Polynomial.C (((2 : ℝ)⁻¹) ^ n *
          (Ring.choose ((n : ℝ) + α) (n - s) * Ring.choose ((n : ℝ) + β) s)) *
          ((Polynomial.X - 1) ^ s * (Polynomial.X + 1) ^ (n - s)) := by rw [← Polynomial.C_mul]

private lemma jacobiPoly_natDegree_le (α β : ℝ) (n : ℕ) : (jacobiPoly α β n).natDegree ≤ n := by
  unfold jacobiPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [jacobi_summand_eq α β hsn]
  exact (Polynomial.natDegree_C_mul_le _ _).trans_eq (jacobi_term_natDegree hsn)

private lemma jacobiPoly_coeff_self (α β : ℝ) (n : ℕ) :
    (jacobiPoly α β n).coeff n = ((2 : ℝ)⁻¹) ^ n * Ring.choose (2 * (n : ℝ) + α + β) n := by
  unfold jacobiPoly
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ s ∈ Finset.range (n + 1),
      (Polynomial.C (Ring.choose ((n : ℝ) + α) (n - s) * Ring.choose ((n : ℝ) + β) s) *
          ((Polynomial.X - 1) * Polynomial.C ((2 : ℝ)⁻¹)) ^ s *
          ((Polynomial.X + 1) * Polynomial.C ((2 : ℝ)⁻¹)) ^ (n - s)).coeff n =
        ((2 : ℝ)⁻¹) ^ n * (Ring.choose ((n : ℝ) + α) (n - s) * Ring.choose ((n : ℝ) + β) s) := by
    intro s hs
    have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [jacobi_summand_eq α β hsn, Polynomial.coeff_C_mul]
    have hlc : ((Polynomial.X - 1 : Polynomial ℝ) ^ s *
        (Polynomial.X + 1 : Polynomial ℝ) ^ (n - s)).coeff n = 1 := by
      have hdeg := jacobi_term_natDegree hsn
      have hmon := (jacobi_term_monic n s).leadingCoeff
      rw [Polynomial.leadingCoeff, hdeg] at hmon
      exact hmon
    rw [hlc, mul_one]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hcv := Ring.add_choose_eq (r := (n : ℝ) + β) (s := (n : ℝ) + α) n (Commute.all _ _)
  rw [show ((n : ℝ) + β) + ((n : ℝ) + α) = 2 * (n : ℝ) + α + β by ring] at hcv
  rw [hcv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun s _ => by ring

private lemma iterate_derivative_of_natDegree_le {p : Polynomial ℝ} {n : ℕ}
    (hp : p.natDegree ≤ n) :
    Polynomial.derivative^[n] p = Polynomial.C ((n.factorial : ℝ) * p.coeff n) := by
  ext m
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
  cases m with
  | zero =>
    simp [Nat.descFactorial_self]
  | succ m =>
    have hlt : p.natDegree < m + 1 + n := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero, Polynomial.coeff_C_succ]

private lemma nat_legendre_coeff (M r : ℕ) :
    ∑ s ∈ Finset.range (r + 1), M.choose s * M.choose s * (M - s).choose (r - s) =
      M.choose r * (M + r).choose r := by
  have h1 : ∀ s ∈ Finset.range (r + 1),
      M.choose s * M.choose s * (M - s).choose (r - s) =
        M.choose r * (M.choose s * r.choose (r - s)) := by
    intro s hs
    have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hm := Nat.choose_mul (n := M) hsr
    rw [Nat.choose_symm hsr]
    calc
      M.choose s * M.choose s * (M - s).choose (r - s)
          = M.choose s * (M.choose s * (M - s).choose (r - s)) := by ring
      _ = M.choose s * (M.choose r * r.choose s) := by rw [hm]
      _ = M.choose r * (M.choose s * r.choose s) := by ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma legendrePoly_eq_sum (M : ℕ) :
    legendrePoly M =
      ∑ r ∈ Finset.range (M + 1),
        Polynomial.C (((M.choose r * (M + r).choose r : ℕ) : ℝ)) *
          ((Polynomial.X - 1) * Polynomial.C ((2 : ℝ)⁻¹)) ^ r := by
  unfold legendrePoly jacobiPoly
  let u : Polynomial ℝ := (Polynomial.X - 1) * Polynomial.C ((2 : ℝ)⁻¹)
  have hv : (Polynomial.X + 1) * Polynomial.C ((2 : ℝ)⁻¹) = u + 1 := by
    dsimp only [u]
    have h2 : Polynomial.C ((2 : ℝ)⁻¹) * 2 = 1 := by
      rw [← Polynomial.C_ofNat 2, ← Polynomial.C_mul]
      norm_num
    calc
      (Polynomial.X + 1) * Polynomial.C ((2 : ℝ)⁻¹)
          = (Polynomial.X - 1) * Polynomial.C ((2 : ℝ)⁻¹) + Polynomial.C ((2 : ℝ)⁻¹) * 2 := by
            ring
      _ = u + 1 := by rw [h2]
  have hstep1 : ∑ s ∈ Finset.range (M + 1),
      Polynomial.C (Ring.choose ((M : ℝ) + 0) (M - s) * Ring.choose ((M : ℝ) + 0) s) *
        u ^ s * ((Polynomial.X + 1) * Polynomial.C ((2 : ℝ)⁻¹)) ^ (M - s) =
      ∑ s ∈ Finset.range (M + 1), ∑ r ∈ Finset.range (M + 1),
        if s ≤ r then
          Polynomial.C (((M.choose s * M.choose s * (M - s).choose (r - s) : ℕ) : ℝ)) * u ^ r
        else 0 := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsM : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [hv, add_zero, Ring.choose_natCast, Ring.choose_natCast, Nat.choose_symm hsM, add_pow]
    simp only [one_pow, mul_one]
    rw [Finset.mul_sum]
    have hrew : ∑ k ∈ Finset.range (M - s + 1),
        Polynomial.C ((M.choose s : ℝ) * (M.choose s : ℝ)) * u ^ s *
          (u ^ k * ((M - s).choose k : Polynomial ℝ)) =
        ∑ k ∈ Finset.range (M - s + 1),
          Polynomial.C (((M.choose s * M.choose s * (M - s).choose k : ℕ) : ℝ)) * u ^ (s + k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Polynomial.C_eq_natCast, pow_add]
      have hc : Polynomial.C (((M.choose s * M.choose s * (M - s).choose k : ℕ) : ℝ)) =
          Polynomial.C ((M.choose s : ℝ) * (M.choose s : ℝ)) *
            Polynomial.C (((M - s).choose k : ℕ) : ℝ) := by
        rw [← Polynomial.C_mul]; push_cast; rfl
      rw [hc]
      ring
    rw [hrew]
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ => r - s) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      omega
    · intro r1 hr1 r2 hr2 h
      simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2
      omega
    · intro k hk
      refine ⟨s + k, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      rw [Nat.add_sub_of_le hr.2]
  change ∑ s ∈ Finset.range (M + 1),
      Polynomial.C (Ring.choose ((M : ℝ) + 0) (M - s) * Ring.choose ((M : ℝ) + 0) s) *
        u ^ s * ((Polynomial.X + 1) * Polynomial.C ((2 : ℝ)⁻¹)) ^ (M - s) = _
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrM : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hfilt : (Finset.range (M + 1)).filter (fun s => s ≤ r) = Finset.range (r + 1) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, ← map_sum]
  congr 1
  rw [← Nat.cast_sum, nat_legendre_coeff M r]

private lemma iterate_derivative_sub_one_half_pow (r n : ℕ) :
    Polynomial.derivative^[n] (((Polynomial.X - 1) * Polynomial.C ((2 : ℝ)⁻¹)) ^ r) =
      Polynomial.C (((2 : ℝ)⁻¹) ^ r * (r.descFactorial n : ℝ)) * (Polynomial.X - 1) ^ (r - n) := by
  have h1 : ((Polynomial.X - 1) * Polynomial.C ((2 : ℝ)⁻¹)) ^ r =
      Polynomial.C (((2 : ℝ)⁻¹) ^ r) * (Polynomial.X - Polynomial.C (1 : ℝ)) ^ r := by
    rw [mul_pow, ← Polynomial.C_pow, map_one, mul_comm]
  rw [h1, Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_sub_pow,
    nsmul_eq_mul, ← Polynomial.C_eq_natCast, ← mul_assoc, ← Polynomial.C_mul, map_one]

/-!
### Section 5: Proofs of the 4 conjuncts of OMA.S_mo_327218_c2.main
-/

private lemma jacobi_legendre_part (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) (n j : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ α * (1 + x) ^ β * (jacobiPoly α β n).eval x * (legendrePoly (n + j)).eval x =
      (2 : ℝ) ^ (α + β + 1) * ((2 * n + j).factorial : ℝ) /
        (((n.factorial : ℝ) ^ 2) * (j.factorial : ℝ)) *
        (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1) /
          Real.Gamma (2 * (n : ℝ) + α + β + 2)) *
        hyp3F2 j (2 * (n : ℝ) + (j : ℝ) + 1) ((n : ℝ) + α + 1)
          ((n : ℝ) + 1) (2 * (n : ℝ) + α + β + 2) 1 := by
  rw [rodrigues_integral n α β hα hβ (legendrePoly (n + j)), legendrePoly_eq_sum (n + j)]
  have hderiv_sum : Polynomial.derivative^[n]
      (∑ r ∈ Finset.range (n + j + 1),
        Polynomial.C ((((n + j).choose r * ((n + j) + r).choose r : ℕ) : ℝ)) *
          ((Polynomial.X - 1) * Polynomial.C ((2 : ℝ)⁻¹)) ^ r) =
      ∑ m ∈ Finset.range (j + 1),
        Polynomial.C ((((n + j).choose (n + m) * ((n + j) + (n + m)).choose (n + m) : ℕ) : ℝ) *
          (((2 : ℝ)⁻¹) ^ (n + m) * ((n + m).descFactorial n : ℝ))) *
          (Polynomial.X - 1) ^ m := by
    have hmap : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℝ),
        Polynomial.derivative^[n] (∑ r ∈ s, f r) = ∑ r ∈ s, Polynomial.derivative^[n] (f r) := by
      intro s f
      induction n with
      | zero => simp
      | succ k ih =>
        simp only [Function.iterate_succ_apply', ih, map_sum]
    rw [hmap]
    have hzero : ∀ r ∈ Finset.range (n + j + 1),
        Polynomial.derivative^[n]
          (Polynomial.C ((((n + j).choose r * ((n + j) + r).choose r : ℕ) : ℝ)) *
            ((Polynomial.X - 1) * Polynomial.C ((2 : ℝ)⁻¹)) ^ r) =
        if n ≤ r then
          Polynomial.C ((((n + j).choose r * ((n + j) + r).choose r : ℕ) : ℝ) *
            (((2 : ℝ)⁻¹) ^ r * (r.descFactorial n : ℝ))) * (Polynomial.X - 1) ^ (r - n)
        else 0 := by
      intro r _
      rw [Polynomial.iterate_derivative_C_mul, iterate_derivative_sub_one_half_pow,
        ← mul_assoc, ← Polynomial.C_mul]
      split_ifs with hnr
      · rfl
      · have hlt : r < n := Nat.lt_of_not_ge hnr
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
        simp
    rw [Finset.sum_congr rfl hzero, ← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ => r - n) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      omega
    · intro r1 hr1 r2 hr2 h
      simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2
      omega
    · intro m hm
      refine ⟨n + m, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      rw [Nat.add_sub_of_le hr.2]
  rw [hderiv_sum]
  have hcongr_int : ∫ x in (-1 : ℝ)..1,
      (1 - x) ^ ((n : ℝ) + α) * (1 + x) ^ ((n : ℝ) + β) *
        (∑ m ∈ Finset.range (j + 1),
          Polynomial.C ((((n + j).choose (n + m) * ((n + j) + (n + m)).choose (n + m) : ℕ) : ℝ) *
            (((2 : ℝ)⁻¹) ^ (n + m) * ((n + m).descFactorial n : ℝ))) *
            (Polynomial.X - 1) ^ m).eval x =
      ∑ m ∈ Finset.range (j + 1),
        ((((n + j).choose (n + m) * ((n + j) + (n + m)).choose (n + m) : ℕ) : ℝ) *
          (((2 : ℝ)⁻¹) ^ (n + m) * ((n + m).descFactorial n : ℝ)) * (-1 : ℝ) ^ m) *
          ∫ x in (-1 : ℝ)..1,
            (1 - x) ^ ((n : ℝ) + α + (m : ℝ)) * (1 + x) ^ ((n : ℝ) + β) := by
    have hpt : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        (1 - x) ^ ((n : ℝ) + α) * (1 + x) ^ ((n : ℝ) + β) *
          (∑ m ∈ Finset.range (j + 1),
            Polynomial.C ((((n + j).choose (n + m) * ((n + j) + (n + m)).choose (n + m) : ℕ) : ℝ) *
              (((2 : ℝ)⁻¹) ^ (n + m) * ((n + m).descFactorial n : ℝ))) *
              (Polynomial.X - 1) ^ m).eval x =
        ∑ m ∈ Finset.range (j + 1),
          ((((n + j).choose (n + m) * ((n + j) + (n + m)).choose (n + m) : ℕ) : ℝ) *
            (((2 : ℝ)⁻¹) ^ (n + m) * ((n + m).descFactorial n : ℝ)) * (-1 : ℝ) ^ m) *
            ((1 - x) ^ ((n : ℝ) + α + (m : ℝ)) * (1 + x) ^ ((n : ℝ) + β)) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      rw [Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
      have hx1 : x - 1 = (-1 : ℝ) * (1 - x) := by ring
      rw [hx1, mul_pow]
      have hrp : (1 - x) ^ ((n : ℝ) + α) * (1 - x) ^ m = (1 - x) ^ ((n : ℝ) + α + (m : ℝ)) := by
        by_cases h1x : 1 - x = 0
        · rw [h1x]
          cases m with
          | zero => simp
          | succ m =>
            have hne : (n : ℝ) + α + ((m + 1 : ℕ) : ℝ) ≠ 0 := by
              have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
              have h1 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              push_cast; linarith
            rw [Real.zero_rpow hne, zero_pow (Nat.succ_ne_zero m), mul_zero]
        · have hpos : 0 < 1 - x := lt_of_le_of_ne (by linarith [hx.2]) (Ne.symm h1x)
          rw [← Real.rpow_natCast (1 - x) m, ← Real.rpow_add hpos]
      calc
        (1 - x) ^ ((n : ℝ) + α) * (1 + x) ^ ((n : ℝ) + β) *
            ((((n + j).choose (n + m) * ((n + j) + (n + m)).choose (n + m) : ℕ) : ℝ) *
              (((2 : ℝ)⁻¹) ^ (n + m) * ((n + m).descFactorial n : ℝ)) *
              ((-1 : ℝ) ^ m * (1 - x) ^ m))
            = ((((n + j).choose (n + m) * ((n + j) + (n + m)).choose (n + m) : ℕ) : ℝ) *
                (((2 : ℝ)⁻¹) ^ (n + m) * ((n + m).descFactorial n : ℝ)) * (-1 : ℝ) ^ m) *
                (((1 - x) ^ ((n : ℝ) + α) * (1 - x) ^ m) * (1 + x) ^ ((n : ℝ) + β)) := by ring
        _ = _ := by rw [hrp]
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m _ => intervalIntegral.integral_const_mul _ _
    · intro m _
      exact (intervalIntegrable_weight ((n : ℝ) + α + (m : ℝ)) ((n : ℝ) + β)
        (by linarith) (by linarith)).const_mul _
  rw [hcongr_int, Finset.mul_sum]
  unfold hyp3F2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [integral_weight ((n : ℝ) + α + (m : ℝ)) ((n : ℝ) + β) (by linarith) (by linarith)]
  have hpow : (2 : ℝ) ^ (((n : ℝ) + α + (m : ℝ)) + ((n : ℝ) + β) + 1) =
      (2 : ℝ) ^ (α + β + 1) * (2 : ℝ) ^ n * (2 : ℝ) ^ (n + m) := by
    rw [show ((n : ℝ) + α + (m : ℝ)) + ((n : ℝ) + β) + 1 =
        (α + β + 1) + ((n + (n + m) : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add two_pos, Real.rpow_natCast, pow_add, mul_assoc]
  rw [hpow, one_pow, mul_one]
  have hgam1 : Real.Gamma (((n : ℝ) + α + (m : ℝ)) + 1) =
      Real.Gamma ((n : ℝ) + α + 1) * pochhammerReal ((n : ℝ) + α + 1) m := by
    rw [pochhammerReal_mul_gamma ((n : ℝ) + α + 1) (by linarith) m]
    congr 1; ring
  have hgam2 : Real.Gamma (((n : ℝ) + α + (m : ℝ)) + ((n : ℝ) + β) + 2) =
      Real.Gamma (2 * (n : ℝ) + α + β + 2) * pochhammerReal (2 * (n : ℝ) + α + β + 2) m := by
    rw [pochhammerReal_mul_gamma (2 * (n : ℝ) + α + β + 2) (by linarith) m]
    congr 1; ring
  have hpoch_neg := pochhammerReal_neg_nat j m hmj
  have hpoch_2nj := pochhammerReal_nat_add_one (2 * n + j) m
  have hpoch_n := pochhammerReal_nat_add_one n m
  have hcomb : (((n + j).choose (n + m) * ((n + j) + (n + m)).choose (n + m) : ℕ) : ℝ) *
      ((n + m).descFactorial n : ℝ) *
      ((m.factorial : ℝ) * ((j - m).factorial : ℝ) * ((n + m).factorial : ℝ)) =
      ((2 * n + j + m).factorial : ℝ) := by
    have hnat : (n + j).choose (n + m) * ((n + j) + (n + m)).choose (n + m) *
        (n + m).descFactorial n * (m.factorial * (j - m).factorial * (n + m).factorial) =
        (2 * n + j + m).factorial := by
      have h1 : (n + j).choose (n + m) * (n + m).factorial * (j - m).factorial =
          (n + j).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show n + m ≤ n + j by omega)
        rwa [show n + j - (n + m) = j - m by omega] at this
      have h2 : ((n + j) + (n + m)).choose (n + m) * (n + m).factorial * (n + j).factorial =
          (2 * n + j + m).factorial := by
        have h2a := Nat.choose_mul_factorial_mul_factorial (show n + m ≤ (n + j) + (n + m) by omega)
        rw [show (n + j) + (n + m) - (n + m) = n + j by omega] at h2a
        exact h2a.trans (congrArg Nat.factorial (by omega))
      have h3 : (n + m).descFactorial n * m.factorial = (n + m).factorial := by
        have h4 := Nat.descFactorial_eq_factorial_mul_choose (n + m) n
        have h5 := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + m by omega)
        rw [show n + m - n = m by omega] at h5
        nlinarith
      have hpos : 0 < (n + j).factorial * (n + m).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      apply Nat.mul_right_cancel hpos
      calc
        (n + j).choose (n + m) * ((n + j) + (n + m)).choose (n + m) *
            (n + m).descFactorial n * (m.factorial * (j - m).factorial * (n + m).factorial) *
            ((n + j).factorial * (n + m).factorial)
            = ((n + j).choose (n + m) * (n + m).factorial * (j - m).factorial) *
              (((n + j) + (n + m)).choose (n + m) * (n + m).factorial * (n + j).factorial) *
              ((n + m).descFactorial n * m.factorial) := by ring
        _ = (n + j).factorial * (2 * n + j + m).factorial * (n + m).factorial := by
            rw [h1, h2, h3]
        _ = (2 * n + j + m).factorial * ((n + j).factorial * (n + m).factorial) := by ring
    exact_mod_cast hnat
  rw [hgam1, hgam2, inv_pow]
  have hne_2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hne_2nm : (2 : ℝ) ^ (n + m) ≠ 0 := pow_ne_zero (n + m) two_ne_zero
  have hne_nf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hne_jf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hne_mf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hne_jmf : ((j - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - m))
  set PN : ℝ := pochhammerReal ((n : ℝ) + 1) m
  set PD : ℝ := pochhammerReal (2 * (n : ℝ) + α + β + 2) m
  set G : ℝ := Real.Gamma (2 * (n : ℝ) + α + β + 2)
  have hne_pn : PN ≠ 0 := (pochhammerReal_pos _ (by positivity) m).ne'
  have hne_pd : PD ≠ 0 := (pochhammerReal_pos _ (by linarith) m).ne'
  have hne_g : G ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hkey : (((n + j).choose (n + m) * ((n + j) + (n + m)).choose (n + m) : ℕ) : ℝ) *
      ((n + m).descFactorial n : ℝ) * (-1 : ℝ) ^ m *
      ((m.factorial : ℝ) * (j.factorial : ℝ) * PN * (n.factorial : ℝ)) =
      ((2 * n + j).factorial : ℝ) * pochhammerReal (-(j : ℝ)) m *
        pochhammerReal (2 * (n : ℝ) + (j : ℝ) + 1) m := by
    have h2nj_cast : ((2 * n + j : ℕ) : ℝ) + 1 = 2 * (n : ℝ) + (j : ℝ) + 1 := by push_cast; ring
    rw [h2nj_cast] at hpoch_2nj
    apply mul_right_cancel₀ hne_jmf
    calc
      (((n + j).choose (n + m) * ((n + j) + (n + m)).choose (n + m) : ℕ) : ℝ) *
          ((n + m).descFactorial n : ℝ) * (-1 : ℝ) ^ m *
          ((m.factorial : ℝ) * (j.factorial : ℝ) * PN * (n.factorial : ℝ)) *
          ((j - m).factorial : ℝ)
          = ((((n + j).choose (n + m) * ((n + j) + (n + m)).choose (n + m) : ℕ) : ℝ) *
              ((n + m).descFactorial n : ℝ) *
              ((m.factorial : ℝ) * ((j - m).factorial : ℝ) * ((n.factorial : ℝ) * PN))) *
              ((-1 : ℝ) ^ m * (j.factorial : ℝ)) := by ring
      _ = ((((n + j).choose (n + m) * ((n + j) + (n + m)).choose (n + m) : ℕ) : ℝ) *
              ((n + m).descFactorial n : ℝ) *
              ((m.factorial : ℝ) * ((j - m).factorial : ℝ) * ((n + m).factorial : ℝ))) *
              (pochhammerReal (-(j : ℝ)) m * ((j - m).factorial : ℝ)) := by
            rw [hpoch_n, hpoch_neg]
      _ = ((2 * n + j + m).factorial : ℝ) *
              (pochhammerReal (-(j : ℝ)) m * ((j - m).factorial : ℝ)) := by rw [hcomb]
      _ = (((2 * n + j).factorial : ℝ) * pochhammerReal (2 * (n : ℝ) + (j : ℝ) + 1) m) *
              (pochhammerReal (-(j : ℝ)) m * ((j - m).factorial : ℝ)) := by rw [← hpoch_2nj]
      _ = _ := by ring
  have hkey_div :
      (((n + j).choose (n + m) * ((n + j) + (n + m)).choose (n + m) : ℕ) : ℝ) *
        ((n + m).descFactorial n : ℝ) * (-1 : ℝ) ^ m / (n.factorial : ℝ) =
      ((2 * n + j).factorial : ℝ) * pochhammerReal (-(j : ℝ)) m *
        pochhammerReal (2 * (n : ℝ) + (j : ℝ) + 1) m /
        ((n.factorial : ℝ) ^ 2 * (j.factorial : ℝ) * PN * (m.factorial : ℝ)) := by
    rw [div_eq_div_iff hne_nf (by positivity)]
    linear_combination (n.factorial : ℝ) * hkey
  have hstep_lhs :
      ((2 : ℝ) ^ n * (n.factorial : ℝ))⁻¹ *
        (((((n + j).choose (n + m) * ((n + j) + (n + m)).choose (n + m) : ℕ) : ℝ) *
            (((2 : ℝ) ^ (n + m))⁻¹ * ((n + m).descFactorial n : ℝ)) * (-1 : ℝ) ^ m) *
          ((2 : ℝ) ^ (α + β + 1) * (2 : ℝ) ^ n * (2 : ℝ) ^ (n + m) *
            (Real.Gamma ((n : ℝ) + α + 1) * pochhammerReal ((n : ℝ) + α + 1) m *
              Real.Gamma ((n : ℝ) + β + 1) / (G * PD)))) =
      ((((n + j).choose (n + m) * ((n + j) + (n + m)).choose (n + m) : ℕ) : ℝ) *
          ((n + m).descFactorial n : ℝ) * (-1 : ℝ) ^ m / (n.factorial : ℝ)) *
        ((2 : ℝ) ^ (α + β + 1) * Real.Gamma ((n : ℝ) + α + 1) *
          pochhammerReal ((n : ℝ) + α + 1) m * Real.Gamma ((n : ℝ) + β + 1) / (G * PD)) := by
    field_simp [hne_2n, hne_2nm, hne_nf, hne_g, hne_pd]
  rw [hstep_lhs, hkey_div]
  field_simp [hne_nf, hne_jf, hne_pn, hne_mf, hne_g, hne_pd]

private lemma jacobi_monomial_part (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) (n j : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ α * (1 + x) ^ β * (jacobiPoly α β n).eval x * x ^ (n + j) =
      (-1 : ℝ) ^ j * (2 : ℝ) ^ ((n : ℝ) + α + β + 1) * ((n + j).factorial : ℝ) /
        ((n.factorial : ℝ) * (j.factorial : ℝ)) *
        (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1) /
          Real.Gamma (2 * (n : ℝ) + α + β + 2)) *
        hyp2F1 j ((n : ℝ) + β + 1) (2 * (n : ℝ) + α + β + 2) 2 := by
  have hrew_poly : ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ α * (1 + x) ^ β * (jacobiPoly α β n).eval x * x ^ (n + j) =
      ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ α * (1 + x) ^ β * (jacobiPoly α β n).eval x *
          ((Polynomial.X : Polynomial ℝ) ^ (n + j)).eval x := by
    refine intervalIntegral.integral_congr fun x _ => by simp
  rw [hrew_poly, rodrigues_integral n α β hα hβ ((Polynomial.X : Polynomial ℝ) ^ (n + j)),
    Polynomial.iterate_derivative_X_pow_eq_C_mul, show n + j - n = j by omega]
  have hcongr_int : ∫ x in (-1 : ℝ)..1,
      (1 - x) ^ ((n : ℝ) + α) * (1 + x) ^ ((n : ℝ) + β) *
        (Polynomial.C (((n + j).descFactorial n : ℝ)) * (Polynomial.X : Polynomial ℝ) ^ j).eval x =
      ∑ m ∈ Finset.range (j + 1),
        (((n + j).descFactorial n : ℝ) * (j.choose m : ℝ) * (-1 : ℝ) ^ (j - m)) *
          ∫ x in (-1 : ℝ)..1,
            (1 - x) ^ ((n : ℝ) + α) * (1 + x) ^ ((n : ℝ) + β + (m : ℝ)) := by
    have hpt : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        (1 - x) ^ ((n : ℝ) + α) * (1 + x) ^ ((n : ℝ) + β) *
          (Polynomial.C (((n + j).descFactorial n : ℝ)) * (Polynomial.X : Polynomial ℝ) ^ j).eval x =
        ∑ m ∈ Finset.range (j + 1),
          (((n + j).descFactorial n : ℝ) * (j.choose m : ℝ) * (-1 : ℝ) ^ (j - m)) *
            ((1 - x) ^ ((n : ℝ) + α) * (1 + x) ^ ((n : ℝ) + β + (m : ℝ))) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hxbin : x ^ j = ∑ m ∈ Finset.range (j + 1),
          (1 + x) ^ m * (-1 : ℝ) ^ (j - m) * (j.choose m : ℝ) := by
        conv_lhs => rw [show x = (1 + x) + (-1 : ℝ) by ring, add_pow]
      rw [hxbin, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hrp : (1 + x) ^ ((n : ℝ) + β) * (1 + x) ^ m = (1 + x) ^ ((n : ℝ) + β + (m : ℝ)) := by
        by_cases h1x : 1 + x = 0
        · rw [h1x]
          cases m with
          | zero => simp
          | succ m =>
            have hne : (n : ℝ) + β + ((m + 1 : ℕ) : ℝ) ≠ 0 := by
              have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
              have h1 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              push_cast; linarith
            rw [Real.zero_rpow hne, zero_pow (Nat.succ_ne_zero m), mul_zero]
        · have hpos : 0 < 1 + x := lt_of_le_of_ne (by linarith [hx.1]) (Ne.symm h1x)
          rw [← Real.rpow_natCast (1 + x) m, ← Real.rpow_add hpos]
      calc
        (1 - x) ^ ((n : ℝ) + α) * (1 + x) ^ ((n : ℝ) + β) *
            (((n + j).descFactorial n : ℝ) * ((1 + x) ^ m * (-1 : ℝ) ^ (j - m) * (j.choose m : ℝ)))
            = (((n + j).descFactorial n : ℝ) * (j.choose m : ℝ) * (-1 : ℝ) ^ (j - m)) *
              ((1 - x) ^ ((n : ℝ) + α) * ((1 + x) ^ ((n : ℝ) + β) * (1 + x) ^ m)) := by ring
        _ = _ := by rw [hrp]
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m _ => intervalIntegral.integral_const_mul _ _
    · intro m _
      exact (intervalIntegrable_weight ((n : ℝ) + α) ((n : ℝ) + β + (m : ℝ))
        (by linarith) (by linarith)).const_mul _
  rw [hcongr_int, Finset.mul_sum]
  unfold hyp2F1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [integral_weight ((n : ℝ) + α) ((n : ℝ) + β + (m : ℝ)) (by linarith) (by linarith)]
  have hpow : (2 : ℝ) ^ (((n : ℝ) + α) + ((n : ℝ) + β + (m : ℝ)) + 1) =
      (2 : ℝ) ^ ((n : ℝ) + α + β + 1) * (2 : ℝ) ^ n * (2 : ℝ) ^ m := by
    rw [show ((n : ℝ) + α) + ((n : ℝ) + β + (m : ℝ)) + 1 =
        ((n : ℝ) + α + β + 1) + ((n + m : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add two_pos, Real.rpow_natCast, pow_add, mul_assoc]
  rw [hpow]
  have hgam1 : Real.Gamma (((n : ℝ) + β + (m : ℝ)) + 1) =
      Real.Gamma ((n : ℝ) + β + 1) * pochhammerReal ((n : ℝ) + β + 1) m := by
    rw [pochhammerReal_mul_gamma ((n : ℝ) + β + 1) (by linarith) m]
    congr 1; ring
  have hgam2 : Real.Gamma (((n : ℝ) + α) + ((n : ℝ) + β + (m : ℝ)) + 2) =
      Real.Gamma (2 * (n : ℝ) + α + β + 2) * pochhammerReal (2 * (n : ℝ) + α + β + 2) m := by
    rw [pochhammerReal_mul_gamma (2 * (n : ℝ) + α + β + 2) (by linarith) m]
    congr 1; ring
  rw [hgam1, hgam2]
  have hsign : (-1 : ℝ) ^ (j - m) = (-1 : ℝ) ^ j * (-1 : ℝ) ^ m := by
    have hjm : (-1 : ℝ) ^ (j - m) * (-1 : ℝ) ^ m = (-1 : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hmj]
    have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← mul_pow]; norm_num
    calc
      (-1 : ℝ) ^ (j - m) = (-1 : ℝ) ^ (j - m) * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) := by rw [hsq, mul_one]
      _ = ((-1 : ℝ) ^ (j - m) * (-1 : ℝ) ^ m) * (-1 : ℝ) ^ m := by ring
      _ = (-1 : ℝ) ^ j * (-1 : ℝ) ^ m := by rw [hjm]
  have hdesc : ((n + j).descFactorial n : ℝ) * (j.factorial : ℝ) = ((n + j).factorial : ℝ) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose (n + j) n
    have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + j by omega)
    rw [show n + j - n = j by omega] at h2
    have hnat : (n + j).descFactorial n * j.factorial = (n + j).factorial := by nlinarith
    exact_mod_cast hnat
  have hcho : (j.choose m : ℝ) * ((m.factorial : ℝ) * ((j - m).factorial : ℝ)) = (j.factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hmj
    have : j.choose m * (m.factorial * (j - m).factorial) = j.factorial := by linarith
    exact_mod_cast this
  have hpoch_neg := pochhammerReal_neg_nat j m hmj
  have hne_2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hne_nf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hne_jf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hne_mf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hne_jmf : ((j - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - m))
  set PD : ℝ := pochhammerReal (2 * (n : ℝ) + α + β + 2) m
  set G : ℝ := Real.Gamma (2 * (n : ℝ) + α + β + 2)
  have hne_pd : PD ≠ 0 := (pochhammerReal_pos _ (by linarith) m).ne'
  have hne_g : G ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hkey : ((n + j).descFactorial n : ℝ) * (j.choose m : ℝ) * (-1 : ℝ) ^ m *
      ((j.factorial : ℝ) * (m.factorial : ℝ)) =
      ((n + j).factorial : ℝ) * pochhammerReal (-(j : ℝ)) m := by
    apply mul_right_cancel₀ hne_jmf
    calc
      ((n + j).descFactorial n : ℝ) * (j.choose m : ℝ) * (-1 : ℝ) ^ m *
          ((j.factorial : ℝ) * (m.factorial : ℝ)) * ((j - m).factorial : ℝ)
          = (((n + j).descFactorial n : ℝ) * (j.factorial : ℝ)) *
            ((j.choose m : ℝ) * ((m.factorial : ℝ) * ((j - m).factorial : ℝ))) *
            (-1 : ℝ) ^ m := by ring
      _ = ((n + j).factorial : ℝ) * (j.factorial : ℝ) * (-1 : ℝ) ^ m := by rw [hdesc, hcho]
      _ = ((n + j).factorial : ℝ) * ((-1 : ℝ) ^ m * (j.factorial : ℝ)) := by ring
      _ = ((n + j).factorial : ℝ) * (pochhammerReal (-(j : ℝ)) m * ((j - m).factorial : ℝ)) := by
            rw [hpoch_neg]
      _ = _ := by ring
  have hkey_div :
      ((n + j).descFactorial n : ℝ) * (j.choose m : ℝ) * (-1 : ℝ) ^ m =
      ((n + j).factorial : ℝ) * pochhammerReal (-(j : ℝ)) m /
        ((j.factorial : ℝ) * (m.factorial : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hne_jf hne_mf)]
    exact hkey
  rw [hsign]
  have hstep_lhs :
      ((2 : ℝ) ^ n * (n.factorial : ℝ))⁻¹ *
        (((n + j).descFactorial n : ℝ) * (j.choose m : ℝ) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ m) *
          ((2 : ℝ) ^ ((n : ℝ) + α + β + 1) * (2 : ℝ) ^ n * (2 : ℝ) ^ m *
            (Real.Gamma ((n : ℝ) + α + 1) *
              (Real.Gamma ((n : ℝ) + β + 1) * pochhammerReal ((n : ℝ) + β + 1) m) / (G * PD)))) =
      (((n + j).descFactorial n : ℝ) * (j.choose m : ℝ) * (-1 : ℝ) ^ m) *
        ((-1 : ℝ) ^ j * (2 : ℝ) ^ ((n : ℝ) + α + β + 1) * (2 : ℝ) ^ m *
          Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1) *
          pochhammerReal ((n : ℝ) + β + 1) m / ((n.factorial : ℝ) * G * PD)) := by
    field_simp [hne_2n, hne_nf, hne_g, hne_pd]
  rw [hstep_lhs, hkey_div]
  field_simp [hne_nf, hne_jf, hne_mf, hne_g, hne_pd]

private lemma legendre_j1_part (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ α * (1 + x) ^ β * (jacobiPoly α β n).eval x * (legendrePoly (n + 1)).eval x =
      (2 : ℝ) ^ (α + β + 1) * ((2 * n + 1).factorial : ℝ) / ((n.factorial : ℝ) ^ 2) *
        (β - α) *
        (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1) /
          Real.Gamma (2 * (n : ℝ) + α + β + 3)) := by
  rw [jacobi_legendre_part α β hα hβ n 1]
  unfold hyp3F2
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pochhammerReal, Nat.cast_zero, Nat.cast_one, add_zero, Nat.factorial_zero,
    Nat.factorial_one, pow_zero, pow_one, one_mul, mul_one, div_one]
  set D : ℝ := 2 * (n : ℝ) + α + β + 2
  set G : ℝ := Real.Gamma D
  have hDpos : 0 < D := by dsimp only [D]; linarith
  have hD : D ≠ 0 := hDpos.ne'
  have hG : G ≠ 0 := (Real.Gamma_pos_of_pos hDpos).ne'
  have hgam : Real.Gamma (2 * (n : ℝ) + α + β + 3) = D * G := by
    rw [show 2 * (n : ℝ) + α + β + 3 = D + 1 by dsimp only [D]; ring,
      Real.Gamma_add_one hD]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hgam]
  field_simp [hD, hn1, hnf, hG]
  dsimp only [D]
  ring

private lemma monomial_j1_part (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ α * (1 + x) ^ β * (jacobiPoly α β n).eval x * x ^ (n + 1) =
      (2 : ℝ) ^ ((n : ℝ) + α + β + 1) * ((n : ℝ) + 1) * (β - α) *
        (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1) /
          Real.Gamma (2 * (n : ℝ) + α + β + 3)) := by
  rw [jacobi_monomial_part α β hα hβ n 1]
  unfold hyp2F1
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pochhammerReal, Nat.cast_zero, Nat.cast_one, add_zero, Nat.factorial_zero,
    Nat.factorial_one, pow_zero, pow_one, one_mul, mul_one, div_one]
  set D : ℝ := 2 * (n : ℝ) + α + β + 2
  set G : ℝ := Real.Gamma D
  have hDpos : 0 < D := by dsimp only [D]; linarith
  have hD : D ≠ 0 := hDpos.ne'
  have hG : G ≠ 0 := (Real.Gamma_pos_of_pos hDpos).ne'
  have hgam : Real.Gamma (2 * (n : ℝ) + α + β + 3) = D * G := by
    rw [show 2 * (n : ℝ) + α + β + 3 = D + 1 by dsimp only [D]; ring,
      Real.Gamma_add_one hD]
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hgam, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  field_simp [hD, hnf, hG]
  dsimp only [D]
  ring

end MO327218C2Proof

theorem OMA.solution : type_of% @OMA.S_mo_327218_c2.main := by
  intro α β hα hβ n
  exact
    ⟨fun j => MO327218C2Proof.jacobi_legendre_part α β hα hβ n j,
     fun j => MO327218C2Proof.jacobi_monomial_part α β hα hβ n j,
     MO327218C2Proof.legendre_j1_part α β hα hβ n,
     MO327218C2Proof.monomial_j1_part α β hα hβ n⟩
