import OMAReductions.R_InscribedSquare_inscribed_rectangle_problem_R1_H2_R2
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.Segment

/-
Uniform approximation of Jordan curves by regular rational polynomial loops.
Author: Xavier Butler (with AI research assistance).
-/

namespace InscribedSquarePolyApproxH1

open Filter MeasureTheory Set Topology Finset
open scoped BigOperators Real

abbrev Pt := EuclideanSpace ℝ (Fin 2)

/- =========================================================================
   SECTION 1: Circle Geometry & Trigonometric Polynomials
   ========================================================================= -/

mutual
noncomputable def cosPoly : ℕ → MvPolynomial (Fin 2) ℚ
  | 0 => 1
  | k + 1 => MvPolynomial.X 0 * cosPoly k - MvPolynomial.X 1 * sinPoly k

noncomputable def sinPoly : ℕ → MvPolynomial (Fin 2) ℚ
  | 0 => 0
  | k + 1 => MvPolynomial.X 1 * cosPoly k + MvPolynomial.X 0 * sinPoly k
end

lemma eval_cosPoly_sinPoly (k : ℕ) (t : ℝ) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![Real.cos t, Real.sin t] (cosPoly k) = Real.cos ((k : ℝ) * t) ∧
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![Real.cos t, Real.sin t] (sinPoly k) = Real.sin ((k : ℝ) * t) := by
  induction k with
  | zero =>
    simp [cosPoly, sinPoly]
  | succ k ih =>
    have hk : ((k + 1 : ℕ) : ℝ) * t = t + (k : ℝ) * t := by push_cast; ring
    rw [hk, Real.cos_add, Real.sin_add]
    constructor
    · change MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![Real.cos t, Real.sin t]
        (MvPolynomial.X 0 * cosPoly k - MvPolynomial.X 1 * sinPoly k) = _
      rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, ih.1, ih.2]
      simp [mul_comm]
    · change MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![Real.cos t, Real.sin t]
        (MvPolynomial.X 1 * cosPoly k + MvPolynomial.X 0 * sinPoly k) = _
      rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, ih.1, ih.2]
      simp [mul_comm]

lemma circle_exp_re (t : ℝ) : (Circle.exp t : ℂ).re = Real.cos t := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  simp [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im]

lemma circle_exp_im (t : ℝ) : (Circle.exp t : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  simp [Complex.add_im, Complex.mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]

lemma circle_exp_periodic (t : ℝ) : Circle.exp (t + 2 * Real.pi) = Circle.exp t := by
  apply Subtype.ext
  rw [Circle.coe_exp, Circle.coe_exp]
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  have h : Complex.exp (↑(2 * Real.pi) * Complex.I) = 1 := by
    push_cast
    exact Complex.exp_two_pi_mul_I
  rw [h, mul_one]

lemma circle_exp_add_int_mul_two_pi (t : ℝ) (k : ℤ) :
    Circle.exp (t + k * (2 * Real.pi)) = Circle.exp t := by
  apply Subtype.ext
  rw [Circle.coe_exp, Circle.coe_exp]
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  have h : Complex.exp (↑((k : ℝ) * (2 * Real.pi)) * Complex.I) = 1 := by
    have : (↑((k : ℝ) * (2 * Real.pi)) * Complex.I : ℂ) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  rw [h, mul_one]

lemma circle_exp_surj (z : Circle) : ∃ t : ℝ, Circle.exp t = z := by
  refine ⟨Complex.arg (z : ℂ), ?_⟩
  apply Subtype.ext
  rw [Circle.coe_exp]
  have hz : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [hz, Complex.ofReal_one, one_mul] at h
  exact h

lemma circle_exp_dist_eq (s t : ℝ) :
    dist (Circle.exp s) (Circle.exp t) = 2 * |Real.sin ((s - t) / 2)| := by
  have hd : dist (Circle.exp s) (Circle.exp t) =
      ‖Complex.exp (↑s * Complex.I) - Complex.exp (↑t * Complex.I)‖ := by
    change dist (Circle.exp s : ℂ) (Circle.exp t : ℂ) = _
    rw [Circle.coe_exp, Circle.coe_exp, Complex.dist_eq]
  rw [hd]
  have h1 : Complex.exp (↑s * Complex.I) - Complex.exp (↑t * Complex.I) =
      Complex.exp (↑((s + t) / 2) * Complex.I) *
        (2 * Complex.I * ↑(Real.sin ((s - t) / 2))) := by
    have hs : (↑s * Complex.I : ℂ) = ↑((s + t) / 2) * Complex.I + ↑((s - t) / 2) * Complex.I := by
      push_cast; ring
    have ht : (↑t * Complex.I : ℂ) = ↑((s + t) / 2) * Complex.I + (-(↑((s - t) / 2) * Complex.I)) := by
      push_cast; ring
    rw [hs, ht, Complex.exp_add, Complex.exp_add, ← mul_sub]
    congr 1
    have hneg : -(↑((s - t) / 2) * Complex.I) = ↑(-((s - t) / 2)) * Complex.I := by
      push_cast; ring
    rw [hneg, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  simp

lemma circle_exp_dist_le (s t : ℝ) :
    dist (Circle.exp s) (Circle.exp t) ≤ |s - t| := by
  rw [circle_exp_dist_eq]
  have h : |Real.sin ((s - t) / 2)| ≤ |(s - t) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

lemma circle_exp_dist_ge (s t : ℝ) (h : |s - t| ≤ Real.pi) :
    (2 / Real.pi) * |s - t| ≤ dist (Circle.exp s) (Circle.exp t) := by
  rw [circle_exp_dist_eq]
  have h1 : 0 ≤ |s - t| / 2 := by positivity
  have h2 : |s - t| / 2 ≤ Real.pi / 2 := by linarith
  have h3 := Real.mul_le_sin h1 h2
  have h4 : |Real.sin ((s - t) / 2)| = Real.sin (|s - t| / 2) := by
    rcases le_total 0 (s - t) with hst | hst
    · rw [abs_of_nonneg hst] at h ⊢
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    · rw [abs_of_nonpos hst] at h ⊢
      have harg : (s - t) / 2 = -(-(s - t) / 2) := by ring
      rw [harg, Real.sin_neg, abs_neg]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  rw [h4]
  linarith

lemma circle_exp_rep_close (x y : Circle) :
    ∃ s t : ℝ, Circle.exp s = x ∧ Circle.exp t = y ∧ |s - t| ≤ Real.pi := by
  obtain ⟨s, rfl⟩ := circle_exp_surj x
  obtain ⟨t₀, rfl⟩ := circle_exp_surj y
  let k : ℤ := ⌊(s - t₀) / (2 * Real.pi) + 1 / 2⌋
  refine ⟨s, t₀ + k * (2 * Real.pi), rfl, circle_exp_add_int_mul_two_pi t₀ k, ?_⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk1 : (k : ℝ) ≤ (s - t₀) / (2 * Real.pi) + 1 / 2 := Int.floor_le _
  have hk2 : (s - t₀) / (2 * Real.pi) + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hsimp : ((s - t₀) / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) = s - t₀ + Real.pi := by
    field_simp [hpi.ne']
  have hlo : -Real.pi ≤ s - (t₀ + k * (2 * Real.pi)) := by
    have := mul_le_mul_of_nonneg_right hk1 hpi.le
    linarith
  have hhi : s - (t₀ + k * (2 * Real.pi)) ≤ Real.pi := by
    have := mul_le_mul_of_nonneg_right hk2.le hpi.le
    linarith
  exact abs_le.mpr ⟨hlo, hhi⟩

/- =========================================================================
   SECTION 2: Fejer Kernel & Rational C1 Approximation
   ========================================================================= -/

noncomputable def fejerKernel (N : ℕ) (t : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 N, (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.cos ((k : ℝ) * t)

lemma fejerKernel_continuous (N : ℕ) : Continuous (fejerKernel N) := by
  unfold fejerKernel
  fun_prop

lemma fejerKernel_even (N : ℕ) (t : ℝ) : fejerKernel N (-t) = fejerKernel N t := by
  unfold fejerKernel
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_neg, Real.cos_neg]

lemma fejerKernel_periodic (N : ℕ) (t : ℝ) :
    fejerKernel N (t + 2 * Real.pi) = fejerKernel N t := by
  unfold fejerKernel
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have h : (k : ℝ) * (t + 2 * Real.pi) = (k : ℝ) * t + (k : ℕ) * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_nat_mul_two_pi]

lemma fejerKernel_mul_sin_sq (N : ℕ) (t : ℝ) :
    fejerKernel N t * (2 * ((N : ℝ) + 1) * Real.sin (t / 2) ^ 2) =
      1 - Real.cos (((N : ℝ) + 1) * t) := by
  have hsin : 2 * Real.sin (t / 2) ^ 2 = 1 - Real.cos t := by
    have hc := Real.cos_two_mul (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at hc
    have hcs := Real.sin_sq_add_cos_sq (t / 2)
    linarith
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  have hfactor : fejerKernel N t * ((N : ℝ) + 1) =
      ((N : ℝ) + 1) + 2 * ∑ k ∈ Finset.Icc 1 N,
        (((N : ℝ) + 1 - (k : ℝ)) * Real.cos ((k : ℝ) * t)) := by
    unfold fejerKernel
    rw [add_mul, one_mul, mul_assoc, Finset.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [hN]
  have hmain : fejerKernel N t * (2 * ((N : ℝ) + 1) * Real.sin (t / 2) ^ 2) =
      (fejerKernel N t * ((N : ℝ) + 1)) * (1 - Real.cos t) := by
    rw [← hsin]; ring
  rw [hmain, hfactor]
  clear hmain hfactor hN hsin
  -- Now prove by induction on N that
  -- ((N+1) + 2 * ∑_{k=1}^N (N+1-k) cos(k t)) * (1 - cos t) = 1 - cos((N+1) t)
  induction N with
  | zero =>
    simp
  | succ m ih =>
    have hsplit : ∑ k ∈ Finset.Icc 1 (m + 1),
        ((((m + 1 : ℕ) : ℝ) + 1 - (k : ℝ)) * Real.cos ((k : ℝ) * t)) =
      ∑ k ∈ Finset.Icc 1 m, (((m : ℝ) + 1 - (k : ℝ)) * Real.cos ((k : ℝ) * t)) +
      ∑ k ∈ Finset.Icc 1 (m + 1), Real.cos ((k : ℝ) * t) := by
      have h1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      push_cast
      have hcong : ∑ x ∈ Finset.Icc 1 m, ((m : ℝ) + 1 + 1 - (x : ℝ)) * Real.cos ((x : ℝ) * t) =
          ∑ x ∈ Finset.Icc 1 m, (((m : ℝ) + 1 - (x : ℝ)) * Real.cos ((x : ℝ) * t) + Real.cos ((x : ℝ) * t)) :=
        Finset.sum_congr rfl fun x _ => by ring
      rw [hcong, Finset.sum_add_distrib]
      ring
    -- Helper: (1 + 2 * ∑_{k=1}^{m+1} cos(k t)) * (1 - cos t) = cos((m+1) t) - cos((m+2) t)
    have hdir : (1 + 2 * ∑ k ∈ Finset.Icc 1 (m + 1), Real.cos ((k : ℝ) * t)) * (1 - Real.cos t) =
        Real.cos (((m : ℝ) + 1) * t) - Real.cos (((m : ℝ) + 2) * t) := by
      have hstep : ∀ k : ℕ, 2 * Real.cos ((k : ℝ) * t) * (1 - Real.cos t) =
          (Real.cos ((k : ℝ) * t) - Real.cos (((k + 1 : ℕ) : ℝ) * t)) -
          (Real.cos (((k : ℝ) - 1) * t) - Real.cos ((k : ℝ) * t)) := by
        intro k
        have ha := Real.cos_add ((k : ℝ) * t) t
        have hb := Real.cos_sub ((k : ℝ) * t) t
        have h1' : (((k + 1 : ℕ) : ℝ) * t) = (k : ℝ) * t + t := by push_cast; ring
        have h2' : (((k : ℝ) - 1) * t) = (k : ℝ) * t - t := by ring
        rw [h1', h2', ha, hb]
        ring
      have hsum : ∑ k ∈ Finset.Icc 1 (m + 1), (2 * Real.cos ((k : ℝ) * t) * (1 - Real.cos t)) =
          (Real.cos (((m + 1 : ℕ) : ℝ) * t) - Real.cos (((m + 2 : ℕ) : ℝ) * t)) -
          (1 - Real.cos t) := by
        clear ih hsplit
        induction m with
        | zero =>
          simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
          have h2t := Real.cos_two_mul t
          have h2 : ((2 : ℕ) : ℝ) * t = 2 * t := by push_cast; ring
          rw [h2, h2t]; ring
        | succ r ihr =>
          have h1 : Finset.Icc 1 (r + 1 + 1) = insert (r + 1 + 1) (Finset.Icc 1 (r + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h1, Finset.sum_insert (by simp), ihr, hstep (r + 1 + 1)]
          have hprev : ((((r + 1 + 1 : ℕ) : ℝ) - 1) * t) = (((r + 1 : ℕ) : ℝ) * t) := by
            push_cast; ring
          rw [hprev]
          ring
      calc
        (1 + 2 * ∑ k ∈ Finset.Icc 1 (m + 1), Real.cos ((k : ℝ) * t)) * (1 - Real.cos t)
            = (1 - Real.cos t) + ∑ k ∈ Finset.Icc 1 (m + 1), (2 * Real.cos ((k : ℝ) * t) * (1 - Real.cos t)) := by
              rw [add_mul, one_mul, Finset.mul_sum, Finset.sum_mul]
        _ = Real.cos (((m + 1 : ℕ) : ℝ) * t) - Real.cos (((m + 2 : ℕ) : ℝ) * t) := by
              rw [hsum]; ring
        _ = Real.cos (((m : ℝ) + 1) * t) - Real.cos (((m : ℝ) + 2) * t) := by
              push_cast; rfl
    rw [hsplit]
    have hlhs : (((m + 1 : ℕ) : ℝ) + 1 +
          2 * (∑ k ∈ Finset.Icc 1 m, ((m : ℝ) + 1 - (k : ℝ)) * Real.cos ((k : ℝ) * t) +
               ∑ k ∈ Finset.Icc 1 (m + 1), Real.cos ((k : ℝ) * t))) * (1 - Real.cos t) =
        (((m : ℝ) + 1 + 2 * ∑ k ∈ Finset.Icc 1 m, ((m : ℝ) + 1 - (k : ℝ)) * Real.cos ((k : ℝ) * t)) *
          (1 - Real.cos t)) +
        ((1 + 2 * ∑ k ∈ Finset.Icc 1 (m + 1), Real.cos ((k : ℝ) * t)) * (1 - Real.cos t)) := by
      push_cast; ring
    rw [hlhs, ih, hdir]
    have : (((m + 1 : ℕ) : ℝ) + 1) * t = ((m : ℝ) + 2) * t := by push_cast; ring
    rw [this]; ring

lemma fejerKernel_nonneg (N : ℕ) (t : ℝ) : 0 ≤ fejerKernel N t := by
  by_cases hs : Real.sin (t / 2) = 0
  · have hcos : Real.cos t = 1 := by
      have hc := Real.cos_two_mul (t / 2)
      have h2 : 2 * (t / 2) = t := by ring
      rw [h2] at hc
      have hcs := Real.sin_sq_add_cos_sq (t / 2)
      rw [hs] at hcs
      linarith
    have hcosk : ∀ k : ℕ, Real.cos ((k : ℝ) * t) = 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        have h1 : ((k + 1 : ℕ) : ℝ) * t = (k : ℝ) * t + t := by push_cast; ring
        rw [h1, Real.cos_add, ihk, hcos]
        have hs0 : Real.sin t = 0 := by
          have := Real.sin_sq_add_cos_sq t
          rw [hcos] at this
          nlinarith
        rw [hs0]; ring
    unfold fejerKernel
    have hsum : 0 ≤ ∑ k ∈ Finset.Icc 1 N, (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.cos ((k : ℝ) * t) := by
      refine Finset.sum_nonneg fun k hk => ?_
      rw [hcosk k, mul_one]
      have hk' : (k : ℝ) ≤ (N : ℝ) + 1 := by
        have := (Finset.mem_Icc.mp hk).2
        exact_mod_cast (by omega : k ≤ N + 1)
      have hpos : 0 < (N : ℝ) + 1 := by positivity
      rw [sub_nonneg, div_le_one hpos]
      exact hk'
    linarith
  · have hpos : 0 < 2 * ((N : ℝ) + 1) * Real.sin (t / 2) ^ 2 := by
      have hsq : 0 < Real.sin (t / 2) ^ 2 := sq_pos_of_ne_zero hs
      positivity
    have heq := fejerKernel_mul_sin_sq N t
    have hrhs : 0 ≤ 1 - Real.cos (((N : ℝ) + 1) * t) := by
      linarith [Real.cos_le_one (((N : ℝ) + 1) * t)]
    nlinarith

lemma fejerKernel_le_of_abs (N : ℕ) (t δ : ℝ) (hδ : 0 < δ) (hδpi : δ ≤ Real.pi)
    (ht1 : δ ≤ |t|) (ht2 : |t| ≤ Real.pi) :
    fejerKernel N t ≤ 1 / (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2) := by
  have hsin_d_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_le : Real.sin (δ / 2) ≤ |Real.sin (t / 2)| := by
    have h1 : |Real.sin (t / 2)| = Real.sin (|t| / 2) := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonneg ht]))]
      · rw [abs_of_nonpos ht]
        have hnn : 0 ≤ -t / 2 := by linarith
        have hle : -t / 2 ≤ Real.pi := by linarith [abs_of_nonpos ht]
        have : t / 2 = -(-t / 2) := by ring
        rw [this, Real.sin_neg, abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn hle)]
    rw [h1]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsq : Real.sin (δ / 2) ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
    have hsq1 : Real.sin (δ / 2) ^ 2 ≤ |Real.sin (t / 2)| ^ 2 :=
      pow_le_pow_left₀ hsin_d_pos.le hsin_le 2
    simpa [sq_abs] using hsq1
  have heq := fejerKernel_mul_sin_sq N t
  have hrhs : 1 - Real.cos (((N : ℝ) + 1) * t) ≤ 2 := by
    linarith [Real.neg_one_le_cos (((N : ℝ) + 1) * t)]
  have hfk_nn : 0 ≤ fejerKernel N t := fejerKernel_nonneg N t
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hden : 0 < ((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hmul : fejerKernel N t * (2 * ((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2) ≤
      fejerKernel N t * (2 * ((N : ℝ) + 1) * Real.sin (t / 2) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hfk_nn
    nlinarith
  linarith

lemma fejerKernel_integral (N : ℕ) :
    (∫ t in (-Real.pi)..Real.pi, fejerKernel N t) = 2 * Real.pi := by
  unfold fejerKernel
  have hint_sum : IntervalIntegrable
      (fun t => 2 * ∑ k ∈ Finset.Icc 1 N, (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.cos ((k : ℝ) * t))
      volume (-Real.pi) Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add intervalIntegrable_const hint_sum]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finsetSum]
  · have hzero : ∀ k ∈ Finset.Icc 1 N,
        (∫ t in (-Real.pi)..Real.pi, (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.cos ((k : ℝ) * t)) = 0 := by
      intro k hk
      rw [intervalIntegral.integral_const_mul]
      have hkpos : (k : ℝ) ≠ 0 := by
        have := (Finset.mem_Icc.mp hk).1
        exact_mod_cast (by omega : k ≠ 0)
      have hprim : ∀ x, HasDerivAt (fun x => Real.sin ((k : ℝ) * x) / (k : ℝ))
          (Real.cos ((k : ℝ) * x)) x := by
        intro x
        have h1 : HasDerivAt (fun x => (k : ℝ) * x) (k : ℝ) x := by
          simpa using (hasDerivAt_id x).const_mul (k : ℝ)
        have h2 := (Real.hasDerivAt_sin ((k : ℝ) * x)).comp x h1
        have h3 := h2.div_const (k : ℝ)
        have hsimp : Real.cos ((k : ℝ) * x) * (k : ℝ) / (k : ℝ) = Real.cos ((k : ℝ) * x) :=
          mul_div_cancel_right₀ _ hkpos
        rwa [hsimp] at h3
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hprim x)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hs1 : Real.sin ((k : ℝ) * Real.pi) = 0 := by
        simpa [mul_comm] using Real.sin_nat_mul_pi k
      have hs2 : Real.sin ((k : ℝ) * -Real.pi) = 0 := by
        rw [mul_neg, Real.sin_neg, hs1, neg_zero]
      rw [hs1, hs2]; ring
    rw [Finset.sum_eq_zero hzero, mul_zero, add_zero]
    ring
  · intro k _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma integral_periodic_shift (f : ℝ → ℝ) (hf : Continuous f)
    (hper : ∀ t, f (t + 2 * Real.pi) = f t) (a : ℝ) :
    (∫ t in a..(a + 2 * Real.pi), f t) = ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
  have h1 : (∫ t in (0 : ℝ)..(a + 2 * Real.pi), f t) =
      (∫ t in (0 : ℝ)..a, f t) + (∫ t in a..(a + 2 * Real.pi), f t) :=
    (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  have h2 : (∫ t in (0 : ℝ)..(a + 2 * Real.pi), f t) =
      (∫ t in (0 : ℝ)..(2 * Real.pi), f t) + (∫ t in (2 * Real.pi)..(a + 2 * Real.pi), f t) :=
    (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  have h3 : (∫ t in (2 * Real.pi)..(a + 2 * Real.pi), f t) = ∫ t in (0 : ℝ)..a, f t := by
    have hcomp := intervalIntegral.integral_comp_add_right f (2 * Real.pi) (a := (0 : ℝ)) (b := a)
    simp only [zero_add] at hcomp
    have hcongr : (∫ x in (0 : ℝ)..a, f (x + 2 * Real.pi)) = ∫ x in (0 : ℝ)..a, f x :=
      intervalIntegral.integral_congr fun x _ => hper x
    rw [← hcongr, hcomp]
  linarith

lemma fejer_approx_zero_mean (u : ℝ → ℝ) (hu : Continuous u)
    (hper : ∀ t, u (t + 2 * Real.pi) = u t)
    (hmean : (∫ t in (0 : ℝ)..(2 * Real.pi), u t) = 0)
    (η : ℝ) (hη : 0 < η) :
    ∃ (N : ℕ) (a b : ℕ → ℝ), ∀ θ : ℝ,
      |(∑ k ∈ Finset.Icc 1 N, (a k * Real.cos ((k : ℝ) * θ) + b k * Real.sin ((k : ℝ) * θ))) - u θ| < η := by
  -- Boundedness and uniform continuity of u on compact [0, 2π] (hence on all ℝ by periodicity)
  have huc : UniformContinuous u := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) (4 * Real.pi)) := isCompact_Icc
    have huc_seg := hcomp.uniformContinuousOn_of_continuous hu.continuousOn
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ₀, hδ₀, hseg⟩ := Metric.uniformContinuousOn_iff.mp huc_seg ε hε
    refine ⟨min δ₀ Real.pi, lt_min hδ₀ Real.pi_pos, fun x y hxy => ?_⟩
    let k : ℤ := ⌊x / (2 * Real.pi)⌋
    let x' := x - k * (2 * Real.pi)
    let y' := y - k * (2 * Real.pi)
    have hpi2 : 0 < 2 * Real.pi := by positivity
    have hx'0 : 0 ≤ x' := by
      have := Int.floor_le (x / (2 * Real.pi))
      have h1 : (k : ℝ) * (2 * Real.pi) ≤ x := by
        have := mul_le_mul_of_nonneg_right this hpi2.le
        rwa [div_mul_cancel₀ _ hpi2.ne'] at this
      linarith
    have hx'1 : x' ≤ 2 * Real.pi := by
      have := Int.lt_floor_add_one (x / (2 * Real.pi))
      have h1 : x < ((k : ℝ) + 1) * (2 * Real.pi) := by
        have := mul_lt_mul_of_pos_right this hpi2
        rwa [div_mul_cancel₀ _ hpi2.ne'] at this
      linarith
    have hshift : ∀ z : ℝ, u (z - k * (2 * Real.pi)) = u z := by
      intro z
      have hp := Function.Periodic.int_mul hper (-k) z
      simp only [Int.cast_neg, neg_mul] at hp
      simpa [sub_eq_add_neg] using hp
    have hdist : dist x' y' = dist x y := by
      simp [x', y', Real.dist_eq]
    have hxy_pi : |x - y| < Real.pi := by
      have : dist x y < Real.pi := hxy.trans_le (min_le_right _ _)
      simpa [Real.dist_eq] using this
    by_cases hy0 : 0 ≤ y'
    · have hy1 : y' ≤ 4 * Real.pi := by
        have : y' - x' = y - x := by ring
        linarith [(abs_lt.mp hxy_pi).1]
      rw [← hshift x, ← hshift y]
      exact hseg x' ⟨hx'0, by linarith⟩ y' ⟨hy0, hy1⟩ (by rw [hdist]; exact hxy.trans_le (min_le_left _ _))
    · push Not at hy0
      let x'' := x' + 2 * Real.pi
      let y'' := y' + 2 * Real.pi
      have hx'' : x'' ∈ Set.Icc (0 : ℝ) (4 * Real.pi) := ⟨by linarith, by linarith⟩
      have hy'' : y'' ∈ Set.Icc (0 : ℝ) (4 * Real.pi) := by
        have : x' - y' = x - y := by ring
        exact ⟨by linarith [(abs_lt.mp hxy_pi).2], by linarith⟩
      have h1 : u x'' = u x := by rw [show x'' = x' + 2 * Real.pi from rfl, hper, hshift]
      have h2 : u y'' = u y := by rw [show y'' = y' + 2 * Real.pi from rfl, hper, hshift]
      rw [← h1, ← h2]
      have hd2 : dist x'' y'' = dist x y := by simp [x'', y'', x', y', Real.dist_eq]
      exact hseg x'' hx'' y'' hy'' (by rw [hd2]; exact hxy.trans_le (min_le_left _ _))
  -- Bound |u t| ≤ M
  have hbdd : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |u t| ≤ M := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
    obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hu.continuousOn
    refine ⟨max M₀ 1, by positivity, fun t => ?_⟩
    let k : ℤ := ⌊t / (2 * Real.pi)⌋
    let t' := t - k * (2 * Real.pi)
    have hpi2 : 0 < 2 * Real.pi := by positivity
    have ht' : t' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      constructor
      · have := mul_le_mul_of_nonneg_right (Int.floor_le (t / (2 * Real.pi))) hpi2.le
        rw [div_mul_cancel₀ _ hpi2.ne'] at this; linarith
      · have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / (2 * Real.pi))) hpi2
        rw [div_mul_cancel₀ _ hpi2.ne'] at this; linarith
    have hshift : u t' = u t := by
      have hp := Function.Periodic.int_mul hper (-k) t
      simp only [Int.cast_neg, neg_mul] at hp
      simpa [t', sub_eq_add_neg] using hp
    rw [← hshift]
    exact (Real.norm_eq_abs _ ▸ hM₀ t' ht').trans (le_max_left _ _)
  obtain ⟨M, hMpos, hM⟩ := hbdd
  obtain ⟨δ₀, hδ₀, hδ₀_uc⟩ := Metric.uniformContinuous_iff.mp huc (η / 2) (by linarith)
  let δ := min (δ₀ / 2) (Real.pi / 2)
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδpi : δ ≤ Real.pi := (min_le_right _ _).trans (by linarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin (δ / 2) ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * M / (η * Real.sin (δ / 2) ^ 2))
  -- Define Fourier-Fejer coefficients a_k, b_k
  let a : ℕ → ℝ := fun k =>
    (1 - (k : ℝ) / ((N : ℝ) + 1)) / Real.pi * ∫ s in (0 : ℝ)..(2 * Real.pi), u s * Real.cos ((k : ℝ) * s)
  let b : ℕ → ℝ := fun k =>
    (1 - (k : ℝ) / ((N : ℝ) + 1)) / Real.pi * ∫ s in (0 : ℝ)..(2 * Real.pi), u s * Real.sin ((k : ℝ) * s)
  refine ⟨N, a, b, fun θ => ?_⟩
  -- Rewrite the trig sum as the Fejer convolution integral
  have hconv : (∑ k ∈ Finset.Icc 1 N, (a k * Real.cos ((k : ℝ) * θ) + b k * Real.sin ((k : ℝ) * θ))) =
      (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, u (θ - t) * fejerKernel N t := by
    have hstep1 : (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, u (θ - t) * fejerKernel N t =
        (1 / (2 * Real.pi)) * ∫ s in (0 : ℝ)..(2 * Real.pi), u s * fejerKernel N (θ - s) := by
      congr 1
      have hsub1 : (∫ t in (-Real.pi)..Real.pi, u (θ - t) * fejerKernel N t) =
          ∫ s in (θ - Real.pi)..(θ + Real.pi), u s * fejerKernel N (θ - s) := by
        have h := intervalIntegral.integral_comp_sub_left (fun s => u s * fejerKernel N (θ - s)) θ
          (a := -Real.pi) (b := Real.pi)
        simp only [sub_sub_cancel, sub_neg_eq_add] at h
        exact h
      rw [hsub1]
      have hper_int : ∀ s, (u (s + 2 * Real.pi) * fejerKernel N (θ - (s + 2 * Real.pi))) =
          u s * fejerKernel N (θ - s) := by
        intro s
        rw [hper s]
        have harg : θ - (s + 2 * Real.pi) = (θ - s) - 2 * Real.pi := by ring
        rw [harg]
        have hfp := fejerKernel_periodic N ((θ - s) - 2 * Real.pi)
        have hadd : (θ - s) - 2 * Real.pi + 2 * Real.pi = θ - s := by ring
        rw [hadd] at hfp
        rw [hfp]
      have hshift := integral_periodic_shift (fun s => u s * fejerKernel N (θ - s))
        (hu.mul ((fejerKernel_continuous N).comp (continuous_const.sub continuous_id)))
        hper_int (θ - Real.pi)
      have hend : (θ - Real.pi) + 2 * Real.pi = θ + Real.pi := by ring
      rwa [hend] at hshift
    rw [hstep1]
    have hexpand : ∀ s, u s * fejerKernel N (θ - s) =
        u s + ∑ k ∈ Finset.Icc 1 N,
          2 * (1 - (k : ℝ) / ((N : ℝ) + 1)) *
            (u s * Real.cos ((k : ℝ) * s) * Real.cos ((k : ℝ) * θ) +
             u s * Real.sin ((k : ℝ) * s) * Real.sin ((k : ℝ) * θ)) := by
      intro s
      unfold fejerKernel
      rw [mul_add, mul_one, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : Real.cos ((k : ℝ) * (θ - s)) =
          Real.cos ((k : ℝ) * θ) * Real.cos ((k : ℝ) * s) +
          Real.sin ((k : ℝ) * θ) * Real.sin ((k : ℝ) * s) := by
        rw [mul_sub, Real.cos_sub]
      rw [hc]; ring
    simp_rw [hexpand]
    rw [intervalIntegral.integral_add (hu.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [hmean, zero_add]
    rw [intervalIntegral.integral_finsetSum (fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    simp only [a, b]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  rw [hconv]
  -- Subtract u θ = (1 / (2π)) * ∫_{-π}^{π} u θ * F_N(t) dt
  have hdiff : (1 / (2 * Real.pi)) * (∫ t in (-Real.pi)..Real.pi, u (θ - t) * fejerKernel N t) - u θ =
      (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, (u (θ - t) - u θ) * fejerKernel N t := by
    have hu_eq : u θ = (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, u θ * fejerKernel N t := by
      rw [intervalIntegral.integral_const_mul, fejerKernel_integral N]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
    conv_lhs => rhs; rw [hu_eq]
    have hc1 : Continuous (fun t => u (θ - t) * fejerKernel N t) :=
      (hu.comp (continuous_const.sub continuous_id)).mul (fejerKernel_continuous N)
    have hc2 : Continuous (fun t => u θ * fejerKernel N t) :=
      continuous_const.mul (fejerKernel_continuous N)
    rw [← mul_sub, ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  -- Bound |∫_{-π}^{π} (u(θ - t) - u θ) F_N(t) dt| via splitting at -δ and δ
  have hpi_neg_le : -Real.pi ≤ -δ := by linarith
  have hδ_le_δ : -δ ≤ δ := by linarith
  have hcg : Continuous (fun t => (u (θ - t) - u θ) * fejerKernel N t) :=
    ((hu.comp (continuous_const.sub continuous_id)).sub continuous_const).mul (fejerKernel_continuous N)
  have hint_g : ∀ p q : ℝ, IntervalIntegrable (fun t => (u (θ - t) - u θ) * fejerKernel N t) volume p q :=
    fun p q => hcg.intervalIntegrable p q
  have hsplit : (∫ t in (-Real.pi)..Real.pi, (u (θ - t) - u θ) * fejerKernel N t) =
      (∫ t in (-Real.pi)..(-δ), (u (θ - t) - u θ) * fejerKernel N t) +
      (∫ t in (-δ)..δ, (u (θ - t) - u θ) * fejerKernel N t) +
      (∫ t in δ..Real.pi, (u (θ - t) - u θ) * fejerKernel N t) := by
    have ha := intervalIntegral.integral_add_adjacent_intervals (hint_g (-Real.pi) (-δ)) (hint_g (-δ) δ)
    have hb := intervalIntegral.integral_add_adjacent_intervals (hint_g (-Real.pi) δ) (hint_g δ Real.pi)
    linarith
  -- Bound the middle part |t| ≤ δ
  have hmid : |∫ t in (-δ)..δ, (u (θ - t) - u θ) * fejerKernel N t| ≤
      (η / 2) * ∫ t in (-Real.pi)..Real.pi, fejerKernel N t := by
    have h1 : ‖∫ t in (-δ)..δ, (u (θ - t) - u θ) * fejerKernel N t‖ ≤
        ∫ t in (-δ)..δ, (η / 2) * fejerKernel N t := by
      refine intervalIntegral.norm_integral_le_of_norm_le hδ_le_δ ?_
        ((continuous_const.mul (fejerKernel_continuous N)).intervalIntegrable _ _)
      refine Filter.Eventually.of_forall fun t ht => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerKernel_nonneg N t)]
      refine mul_le_mul_of_nonneg_right ?_ (fejerKernel_nonneg N t)
      have hdist : dist (θ - t) θ < δ₀ := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg]
        have ht' : |t| ≤ δ := abs_le.mpr ⟨ht.1.le, ht.2⟩
        have hlt : δ ≤ δ₀ / 2 := min_le_left _ _
        linarith
      exact (Real.dist_eq _ _ ▸ hδ₀_uc hdist).le
    rw [← Real.norm_eq_abs]
    refine h1.trans ?_
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub1 : (∫ t in (-δ)..δ, fejerKernel N t) ≤ ∫ t in (-Real.pi)..δ, fejerKernel N t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((fejerKernel_continuous N).intervalIntegrable (-Real.pi) (-δ))
        ((fejerKernel_continuous N).intervalIntegrable (-δ) δ)]
      have hnn : 0 ≤ ∫ t in (-Real.pi)..(-δ), fejerKernel N t :=
        intervalIntegral.integral_nonneg hpi_neg_le fun t _ => fejerKernel_nonneg N t
      linarith
    have hsub2 : (∫ t in (-Real.pi)..δ, fejerKernel N t) ≤ ∫ t in (-Real.pi)..Real.pi, fejerKernel N t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((fejerKernel_continuous N).intervalIntegrable (-Real.pi) δ)
        ((fejerKernel_continuous N).intervalIntegrable δ Real.pi)]
      have hnn : 0 ≤ ∫ t in δ..Real.pi, fejerKernel N t :=
        intervalIntegral.integral_nonneg hδpi fun t _ => fejerKernel_nonneg N t
      linarith
    exact hsub1.trans hsub2
  -- Bound each tail
  have htail_bound : ∀ t : ℝ, δ ≤ |t| → |t| ≤ Real.pi →
      ‖(u (θ - t) - u θ) * fejerKernel N t‖ ≤ (2 * M) / (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2) := by
    intro t ht1 ht2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerKernel_nonneg N t)]
    have hu_b : |u (θ - t) - u θ| ≤ 2 * M := by
      have h1 := abs_sub (u (θ - t)) (u θ)
      linarith [hM (θ - t), hM θ]
    have hf_b := fejerKernel_le_of_abs N t δ hδpos hδpi ht1 ht2
    calc
      |u (θ - t) - u θ| * fejerKernel N t
          ≤ (2 * M) * (1 / (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2)) :=
            mul_le_mul hu_b hf_b (fejerKernel_nonneg N t) (by positivity)
      _ = (2 * M) / (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2) := by ring
  have htail1 : |∫ t in (-Real.pi)..(-δ), (u (θ - t) - u θ) * fejerKernel N t| ≤
      ((2 * M) / (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2)) * (Real.pi - δ) := by
    rw [← Real.norm_eq_abs]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := (2 * M) / (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2))
      (f := fun t => (u (θ - t) - u θ) * fejerKernel N t) (a := -Real.pi) (b := -δ)
      (fun t ht => by
        rw [Set.uIoc_of_le hpi_neg_le] at ht
        exact htail_bound t (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
          (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.1]))
    have hlen : |-δ - -Real.pi| = Real.pi - δ := by
      rw [show -δ - -Real.pi = Real.pi - δ by ring, abs_of_nonneg (by linarith)]
    rwa [hlen] at h
  have htail2 : |∫ t in δ..Real.pi, (u (θ - t) - u θ) * fejerKernel N t| ≤
      ((2 * M) / (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2)) * (Real.pi - δ) := by
    rw [← Real.norm_eq_abs]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := (2 * M) / (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2))
      (f := fun t => (u (θ - t) - u θ) * fejerKernel N t) (a := δ) (b := Real.pi)
      (fun t ht => by
        rw [Set.uIoc_of_le hδpi] at ht
        exact htail_bound t (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1])
          (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2]))
    have hlen : |Real.pi - δ| = Real.pi - δ := abs_of_nonneg (by linarith)
    rwa [hlen] at h
  rw [hsplit]
  have htri : |(∫ t in (-Real.pi)..(-δ), (u (θ - t) - u θ) * fejerKernel N t) +
      (∫ t in (-δ)..δ, (u (θ - t) - u θ) * fejerKernel N t) +
      (∫ t in δ..Real.pi, (u (θ - t) - u θ) * fejerKernel N t)| ≤
      |∫ t in (-Real.pi)..(-δ), (u (θ - t) - u θ) * fejerKernel N t| +
      |∫ t in (-δ)..δ, (u (θ - t) - u θ) * fejerKernel N t| +
      |∫ t in δ..Real.pi, (u (θ - t) - u θ) * fejerKernel N t| := by
    linarith [abs_add_le
      ((∫ t in (-Real.pi)..(-δ), (u (θ - t) - u θ) * fejerKernel N t) +
        (∫ t in (-δ)..δ, (u (θ - t) - u θ) * fejerKernel N t))
      (∫ t in δ..Real.pi, (u (θ - t) - u θ) * fejerKernel N t),
      abs_add_le
        (∫ t in (-Real.pi)..(-δ), (u (θ - t) - u θ) * fejerKernel N t)
        (∫ t in (-δ)..δ, (u (θ - t) - u θ) * fejerKernel N t)]
  have hN_est : (2 * M) / (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2) < η / 2 := by
    have hden : 0 < ((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2 := by positivity
    rw [div_lt_iff₀ hden]
    have hN' : 4 * M / (η * Real.sin (δ / 2) ^ 2) < (N : ℝ) + 1 := by linarith
    have h1 : 4 * M < ((N : ℝ) + 1) * (η * Real.sin (δ / 2) ^ 2) :=
      (div_lt_iff₀ (by positivity)).mp hN'
    linarith
  have hpi_sub : Real.pi - δ < Real.pi := by linarith
  have htail_sum : ((2 * M) / (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2)) * (Real.pi - δ) +
      ((2 * M) / (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2)) * (Real.pi - δ) < η * Real.pi := by
    have hnn : 0 ≤ Real.pi - δ := by linarith
    have h1 : ((2 * M) / (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2)) * (Real.pi - δ) ≤
        (η / 2) * Real.pi := by
      have := mul_le_mul hN_est.le hpi_sub.le hnn (by positivity)
      exact this
    have h2 : ((2 * M) / (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2)) * (Real.pi - δ) <
        (η / 2) * Real.pi := by
      by_cases hpd : Real.pi - δ = 0
      · rw [hpd, mul_zero]; positivity
      · exact mul_lt_mul'' hN_est hpi_sub (by positivity) (by positivity)
    linarith
  rw [fejerKernel_integral N] at hmid
  have htot : |(∫ t in (-Real.pi)..(-δ), (u (θ - t) - u θ) * fejerKernel N t) +
      (∫ t in (-δ)..δ, (u (θ - t) - u θ) * fejerKernel N t) +
      (∫ t in δ..Real.pi, (u (θ - t) - u θ) * fejerKernel N t)| < 2 * Real.pi * η := by
    linarith
  have hpi2 : 0 < 2 * Real.pi := by positivity
  calc
    1 / (2 * Real.pi) * |(∫ t in (-Real.pi)..(-δ), (u (θ - t) - u θ) * fejerKernel N t) +
        (∫ t in (-δ)..δ, (u (θ - t) - u θ) * fejerKernel N t) +
        (∫ t in δ..Real.pi, (u (θ - t) - u θ) * fejerKernel N t)|
        < 1 / (2 * Real.pi) * (2 * Real.pi * η) :=
          mul_lt_mul_of_pos_left htot (by positivity)
    _ = η := by field_simp [hpi2.ne']

lemma rat_approx_real (x δ : ℝ) (hδ : 0 < δ) : ∃ q : ℚ, |(q : ℝ) - x| < δ := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x - δ < x + δ by linarith)
  exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

lemma rat_C1_approx_coord (g gp : ℝ → ℝ)
    (hper : ∀ t, g (t + 2 * Real.pi) = g t)
    (hgp_cont : Continuous gp)
    (hgp_per : ∀ t, gp (t + 2 * Real.pi) = gp t)
    (hderiv : ∀ t, HasDerivAt g (gp t) t)
    (η : ℝ) (hη : 0 < η) :
    ∃ P : MvPolynomial (Fin 2) ℚ,
      let h (t : ℝ) : ℝ := MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![Real.cos t, Real.sin t] P
      (∀ t, |h t - g t| < η) ∧
      ∃ hp : ℝ → ℝ, Continuous hp ∧ (∀ t, HasDerivAt h (hp t) t) ∧ (∀ t, |hp t - gp t| < η) := by
  have hmean : (∫ t in (0 : ℝ)..(2 * Real.pi), gp t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      (hgp_cont.intervalIntegrable _ _)]
    have h0 := hper 0
    simp only [zero_add] at h0
    linarith
  let δ := η / (6 * (1 + 2 * Real.pi))
  have hδ : 0 < δ := by positivity
  obtain ⟨N, a, b, hfejer⟩ := fejer_approx_zero_mean gp hgp_cont hgp_per hmean δ hδ
  have hstep_pos : 0 < δ / (2 * ((N : ℝ) + 1)) := by positivity
  have hqa : ∀ k : ℕ, ∃ q : ℚ, |(q : ℝ) - a k| < δ / (2 * ((N : ℝ) + 1)) :=
    fun k => rat_approx_real (a k) _ hstep_pos
  have hqb : ∀ k : ℕ, ∃ q : ℚ, |(q : ℝ) - b k| < δ / (2 * ((N : ℝ) + 1)) :=
    fun k => rat_approx_real (b k) _ hstep_pos
  choose qa hqa_spec using hqa
  choose qb hqb_spec using hqb
  let c0_target : ℝ := g 0 + ∑ k ∈ Finset.Icc 1 N, (qb k : ℝ) / (k : ℝ)
  obtain ⟨q0, hq0⟩ := rat_approx_real c0_target δ hδ
  let P : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.C q0 + ∑ k ∈ Finset.Icc 1 N,
      (MvPolynomial.C (qa k / (k : ℚ)) * sinPoly k - MvPolynomial.C (qb k / (k : ℚ)) * cosPoly k)
  let h : ℝ → ℝ := fun t => MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![Real.cos t, Real.sin t] P
  let hp : ℝ → ℝ := fun t =>
    ∑ k ∈ Finset.Icc 1 N, ((qa k : ℝ) * Real.cos ((k : ℝ) * t) + (qb k : ℝ) * Real.sin ((k : ℝ) * t))
  have hh_eq : ∀ t : ℝ, h t = (q0 : ℝ) + ∑ k ∈ Finset.Icc 1 N,
      ((qa k : ℝ) / (k : ℝ) * Real.sin ((k : ℝ) * t) - (qb k : ℝ) / (k : ℝ) * Real.cos ((k : ℝ) * t)) := by
    intro t
    simp only [h, P, MvPolynomial.eval₂_add, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sub,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(eval_cosPoly_sinPoly k t).1, (eval_cosPoly_sinPoly k t).2]
    change ((qa k / (k : ℚ) : ℚ) : ℝ) * Real.sin ((k : ℝ) * t) -
        ((qb k / (k : ℚ) : ℚ) : ℝ) * Real.cos ((k : ℝ) * t) = _
    rw [Rat.cast_div, Rat.cast_div, Rat.cast_natCast]
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (hp t) t := by
    intro t
    have hfun : h = fun x => (q0 : ℝ) + ∑ k ∈ Finset.Icc 1 N,
        ((qa k : ℝ) / (k : ℝ) * Real.sin ((k : ℝ) * x) - (qb k : ℝ) / (k : ℝ) * Real.cos ((k : ℝ) * x)) :=
      funext hh_eq
    rw [hfun]
    have hsum_d : HasDerivAt (fun x => ∑ k ∈ Finset.Icc 1 N,
        ((qa k : ℝ) / (k : ℝ) * Real.sin ((k : ℝ) * x) - (qb k : ℝ) / (k : ℝ) * Real.cos ((k : ℝ) * x)))
        (hp t) t := by
      simpa only [hp] using HasDerivAt.fun_sum (u := Finset.Icc 1 N) fun k hk => by
        have hk0 : (k : ℝ) ≠ 0 := by
          have := (Finset.mem_Icc.mp hk).1
          exact_mod_cast (by omega : k ≠ 0)
        have hkx : HasDerivAt (fun x => (k : ℝ) * x) (k : ℝ) t := by
          simpa using (hasDerivAt_id t).const_mul (k : ℝ)
        have hs : HasDerivAt (fun x => (qa k : ℝ) / (k : ℝ) * Real.sin ((k : ℝ) * x))
            ((qa k : ℝ) / (k : ℝ) * (Real.cos ((k : ℝ) * t) * (k : ℝ))) t :=
          ((Real.hasDerivAt_sin ((k : ℝ) * t)).comp t hkx).const_mul ((qa k : ℝ) / (k : ℝ))
        have hc : HasDerivAt (fun x => (qb k : ℝ) / (k : ℝ) * Real.cos ((k : ℝ) * x))
            ((qb k : ℝ) / (k : ℝ) * (-Real.sin ((k : ℝ) * t) * (k : ℝ))) t :=
          ((Real.hasDerivAt_cos ((k : ℝ) * t)).comp t hkx).const_mul ((qb k : ℝ) / (k : ℝ))
        refine (hs.sub hc).congr_deriv ?_
        field_simp [hk0]
        ring
    have htot := (hasDerivAt_const t (q0 : ℝ)).add hsum_d
    rw [zero_add] at htot
    exact htot
  have hhp_bound : ∀ t : ℝ, |hp t - gp t| < 2 * δ := by
    intro t
    let trig := ∑ k ∈ Finset.Icc 1 N, (a k * Real.cos ((k : ℝ) * t) + b k * Real.sin ((k : ℝ) * t))
    have hdiff_sum : |hp t - trig| ≤ ∑ k ∈ Finset.Icc 1 N, (|(qa k : ℝ) - a k| + |(qb k : ℝ) - b k|) := by
      have heq : hp t - trig = ∑ k ∈ Finset.Icc 1 N,
          (((qa k : ℝ) - a k) * Real.cos ((k : ℝ) * t) + ((qb k : ℝ) - b k) * Real.sin ((k : ℝ) * t)) := by
        simp only [hp, trig, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [heq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      have h1 : |((qa k : ℝ) - a k) * Real.cos ((k : ℝ) * t)| ≤ |(qa k : ℝ) - a k| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      have h2 : |((qb k : ℝ) - b k) * Real.sin ((k : ℝ) * t)| ≤ |(qb k : ℝ) - b k| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      linarith [abs_add_le (((qa k : ℝ) - a k) * Real.cos ((k : ℝ) * t))
        (((qb k : ℝ) - b k) * Real.sin ((k : ℝ) * t))]
    have hsum_lt : ∑ k ∈ Finset.Icc 1 N, (|(qa k : ℝ) - a k| + |(qb k : ℝ) - b k|) ≤ δ := by
      have hle : ∑ k ∈ Finset.Icc 1 N, (|(qa k : ℝ) - a k| + |(qb k : ℝ) - b k|) ≤
          ∑ _k ∈ Finset.Icc 1 N, (δ / ((N : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have ha := hqa_spec k
        have hb := hqb_spec k
        have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
        have hsum2 : δ / (2 * ((N : ℝ) + 1)) + δ / (2 * ((N : ℝ) + 1)) = δ / ((N : ℝ) + 1) := by
          field_simp [hN1]; ring
        linarith
      refine hle.trans ?_
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : ((N + 1 - 1 : ℕ) : ℝ) = (N : ℝ) := by norm_cast
      rw [hcard]
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [mul_div_assoc', div_le_iff₀ hN1]
      nlinarith
    have hfe := hfejer t
    have htri : |hp t - gp t| ≤ |hp t - trig| + |trig - gp t| := by
      have : hp t - gp t = (hp t - trig) + (trig - gp t) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  have hh0 : |h 0 - g 0| < δ := by
    rw [hh_eq 0]
    have hval : (q0 : ℝ) + ∑ k ∈ Finset.Icc 1 N,
        ((qa k : ℝ) / (k : ℝ) * Real.sin ((k : ℝ) * 0) - (qb k : ℝ) / (k : ℝ) * Real.cos ((k : ℝ) * 0)) - g 0 =
        (q0 : ℝ) - c0_target := by
      have hsum0 : ∑ k ∈ Finset.Icc 1 N,
          ((qa k : ℝ) / (k : ℝ) * Real.sin ((k : ℝ) * 0) - (qb k : ℝ) / (k : ℝ) * Real.cos ((k : ℝ) * 0)) =
          -∑ k ∈ Finset.Icc 1 N, (qb k : ℝ) / (k : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by simp
      rw [hsum0]; simp only [c0_target]; ring
    rw [hval]
    exact hq0
  have hh_per : ∀ t, h (t + 2 * Real.pi) = h t := by
    intro t
    simp only [h, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hh_bound : ∀ t : ℝ, |h t - g t| < η := by
    intro t
    let m : ℤ := ⌊t / (2 * Real.pi)⌋
    let t' := t - m * (2 * Real.pi)
    have hpi2 : 0 < 2 * Real.pi := by positivity
    have ht0 : 0 ≤ t' := by
      have := mul_le_mul_of_nonneg_right (Int.floor_le (t / (2 * Real.pi))) hpi2.le
      rw [div_mul_cancel₀ _ hpi2.ne'] at this; linarith
    have ht1 : t' ≤ 2 * Real.pi := by
      have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / (2 * Real.pi))) hpi2
      rw [div_mul_cancel₀ _ hpi2.ne'] at this; linarith
    have hsh1 : h t' = h t := by
      have hp' := Function.Periodic.int_mul hh_per (-m) t
      simp only [Int.cast_neg, neg_mul] at hp'
      simpa [t', sub_eq_add_neg] using hp'
    have hsh2 : g t' = g t := by
      have hp' := Function.Periodic.int_mul hper (-m) t
      simp only [Int.cast_neg, neg_mul] at hp'
      simpa [t', sub_eq_add_neg] using hp'
    rw [← hsh1, ← hsh2]
    have hftc : (h t' - g t') - (h 0 - g 0) = ∫ u in (0 : ℝ)..t', (hp u - gp u) := by
      have hd : ∀ u, HasDerivAt (fun x => h x - g x) (hp u - gp u) u :=
        fun u => (hh_deriv u).sub (hderiv u)
      have hc : Continuous (fun u => hp u - gp u) := (by fun_prop : Continuous hp).sub hgp_cont
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
        (hc.intervalIntegrable _ _)).symm
    have hint_le : |∫ u in (0 : ℝ)..t', (hp u - gp u)| ≤ (2 * δ) * t' := by
      rw [← Real.norm_eq_abs]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * δ)
        (f := fun u => hp u - gp u) (a := (0 : ℝ)) (b := t')
        (fun u _ => by rw [Real.norm_eq_abs]; exact (hhp_bound u).le)
      rwa [sub_zero, abs_of_nonneg ht0] at h
    have htri : |h t' - g t'| ≤ |h 0 - g 0| + |∫ u in (0 : ℝ)..t', (hp u - gp u)| := by
      have : h t' - g t' = (h 0 - g 0) + ∫ u in (0 : ℝ)..t', (hp u - gp u) := by linarith
      rw [this]; exact abs_add_le _ _
    have h2d : (2 * δ) * t' ≤ (2 * δ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_left ht1 (by positivity)
    have hδ_le : δ + 2 * δ * (2 * Real.pi) < η := by
      have h1 : δ * (1 + 4 * Real.pi) < δ * (6 * (1 + 2 * Real.pi)) :=
        mul_lt_mul_of_pos_left (by linarith [Real.pi_pos]) hδ
      have h2 : δ * (6 * (1 + 2 * Real.pi)) = η := by
        simp only [δ]
        have hpos : 6 * (1 + 2 * Real.pi) ≠ 0 := by positivity
        field_simp [hpos]
      linarith
    linarith
  refine ⟨P, hh_bound, hp, by fun_prop, hh_deriv, fun t => ?_⟩
  have h2d_lt : 2 * δ < η := by
    have h1 : 2 * δ < δ * (6 * (1 + 2 * Real.pi)) := by nlinarith [Real.pi_pos]
    have h2 : δ * (6 * (1 + 2 * Real.pi)) = η := by
      simp only [δ]
      have hpos : 6 * (1 + 2 * Real.pi) ≠ 0 := by positivity
      field_simp [hpos]
    linarith
  exact (hhp_bound t).trans h2d_lt

lemma pt_eq_basis_comb (v : Pt) :
    v = (v 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (v 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

lemma pt_norm_le_sum_abs (v : Pt) : ‖v‖ ≤ |v 0| + |v 1| := by
  have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hle : ‖v‖ ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by
    rw [hsq]
    nlinarith [sq_abs (v 0), sq_abs (v 1), abs_nonneg (v 0), abs_nonneg (v 1)]
  nlinarith [norm_nonneg v, abs_nonneg (v 0), abs_nonneg (v 1)]

lemma rat_C1_approx (g gp : ℝ → Pt)
    (hper : ∀ t, g (t + 2 * Real.pi) = g t)
    (hgp_cont : Continuous gp)
    (hgp_per : ∀ t, gp (t + 2 * Real.pi) = gp t)
    (hderiv : ∀ t, HasDerivAt g (gp t) t)
    (η : ℝ) (hη : 0 < η) :
    ∃ P : Fin 2 → MvPolynomial (Fin 2) ℚ,
      let h (t : ℝ) : Pt := WithLp.toLp 2 (fun i : Fin 2 =>
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![Real.cos t, Real.sin t] (P i))
      (∀ t, ‖h t - g t‖ < η) ∧
      ∃ hp : ℝ → Pt, Continuous hp ∧ (∀ t, HasDerivAt h (hp t) t) ∧ (∀ t, ‖hp t - gp t‖ < η) := by
  have hcoord : ∀ i : Fin 2, ∃ Pi : MvPolynomial (Fin 2) ℚ,
      let hi (t : ℝ) : ℝ := MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![Real.cos t, Real.sin t] Pi
      (∀ t, |hi t - g t i| < η / 2) ∧
      ∃ hpi : ℝ → ℝ, Continuous hpi ∧ (∀ t, HasDerivAt hi (hpi t) t) ∧ (∀ t, |hpi t - gp t i| < η / 2) := by
    intro i
    have hproj : Continuous (fun v : Pt => v i) := PiLp.continuous_apply 2 _ i
    have hd_i : ∀ t, HasDerivAt (fun x => g x i) (gp t i) t := fun t => by
      let L : Pt →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) i).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap
      exact L.hasFDerivAt.comp_hasDerivAt t (hderiv t)
    exact rat_C1_approx_coord (fun x => g x i) (fun x => gp x i)
      (fun t => by rw [hper t]) (hproj.comp hgp_cont) (fun t => by rw [hgp_per t]) hd_i (η / 2) (by linarith)
  choose P hP_spec using hcoord
  choose hp_coord hhp_cont hhp_deriv hhp_bound using fun i => (hP_spec i).2
  let h (t : ℝ) : Pt := WithLp.toLp 2 (fun i : Fin 2 =>
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![Real.cos t, Real.sin t] (P i))
  let hp (t : ℝ) : Pt := WithLp.toLp 2 (fun i : Fin 2 => hp_coord i t)
  refine ⟨P, fun t => ?_, hp, ?_, fun t => ?_, fun t => ?_⟩
  · have hb0 := (hP_spec 0).1 t
    have hb1 := (hP_spec 1).1 t
    have hle := pt_norm_le_sum_abs (h t - g t)
    simp only [PiLp.sub_apply, h] at hle
    linarith
  · have hhp_eq : hp = fun t =>
        (hp_coord 0 t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (hp_coord 1 t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
      funext fun t => pt_eq_basis_comb (hp t)
    rw [hhp_eq]
    exact ((hhp_cont 0).smul continuous_const).add ((hhp_cont 1).smul continuous_const)
  · change HasDerivAt h (hp t) t
    have hh_eq : h = fun t =>
        (MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![Real.cos t, Real.sin t] (P 0)) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![Real.cos t, Real.sin t] (P 1)) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
      funext fun t => pt_eq_basis_comb (h t)
    rw [hh_eq, pt_eq_basis_comb (hp t)]
    exact ((hhp_deriv 0 t).smul_const _).add ((hhp_deriv 1 t).smul_const _)
  · have hb0 := hhp_bound 0 t
    have hb1 := hhp_bound 1 t
    have hle := pt_norm_le_sum_abs (hp t - gp t)
    simp only [PiLp.sub_apply, hp] at hle
    linarith

/- =========================================================================
   SECTION 3: Minimal Simple Closed Polygon by Loop-Erasure
   ========================================================================= -/

lemma segment_overlap_endpoint {u v z q : Pt}
    (hq1 : q ∈ segment ℝ u v) (hq2 : q ∈ segment ℝ v z) (hqv : q ≠ v) :
    u ∈ segment ℝ v z ∨ z ∈ segment ℝ u v := by
  rw [segment_eq_image] at hq1 hq2
  obtain ⟨s, ⟨hs0, hs1⟩, hqs⟩ := hq1
  obtain ⟨t, ⟨ht0, ht1⟩, hqt⟩ := hq2
  have hs_lt : s < 1 := by
    by_contra h
    have hs_eq : s = 1 := le_antisymm hs1 (not_lt.mp h)
    subst hs_eq
    simp at hqs
    exact hqv hqs.symm
  have ht_pos : 0 < t := by
    by_contra h
    have ht_eq : t = 0 := le_antisymm (not_lt.mp h) ht0
    subst ht_eq
    simp at hqt
    exact hqv hqt.symm
  have ha : 0 < 1 - s := by linarith
  have hrel : (1 - s) • (u - v) = t • (z - v) := by
    dsimp only at hqs hqt
    have hdiff : ((1 - s) • u + s • v) - v = ((1 - t) • v + t • z) - v := by rw [hqs, hqt]
    calc
      (1 - s) • (u - v) = ((1 - s) • u + s • v) - v := by module
      _ = ((1 - t) • v + t • z) - v := hdiff
      _ = t • (z - v) := by module
  rcases le_total (1 - s) t with hle | hle
  · right
    rw [segment_eq_image]
    refine ⟨1 - (1 - s) / t, ⟨by rw [sub_nonneg, div_le_one ht_pos]; exact hle,
      by have : 0 ≤ (1 - s) / t := div_nonneg ha.le ht_pos.le; linarith⟩, ?_⟩
    have hzv : z - v = ((1 - s) / t) • (u - v) := by
      have hmul : t⁻¹ • ((1 - s) • (u - v)) = t⁻¹ • (t • (z - v)) := congrArg (t⁻¹ • ·) hrel
      rw [smul_smul, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at hmul
      rw [← hmul, div_eq_inv_mul]
    have hz : z = v + ((1 - s) / t) • (u - v) := by rw [← hzv]; abel
    calc
      (1 - (1 - (1 - s) / t)) • u + (1 - (1 - s) / t) • v
          = v + ((1 - s) / t) • (u - v) := by module
      _ = z := hz.symm
  · left
    rw [segment_eq_image]
    refine ⟨t / (1 - s), ⟨div_nonneg ht_pos.le ha.le, (div_le_one ha).mpr hle⟩, ?_⟩
    have huv : u - v = (t / (1 - s)) • (z - v) := by
      have hmul : (1 - s)⁻¹ • ((1 - s) • (u - v)) = (1 - s)⁻¹ • (t • (z - v)) :=
        congrArg ((1 - s)⁻¹ • ·) hrel
      rw [smul_smul, smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at hmul
      rw [hmul, div_eq_inv_mul]
    have hu : u = v + (t / (1 - s)) • (z - v) := by rw [← huv]; abel
    calc
      (1 - t / (1 - s)) • v + (t / (1 - s)) • z
          = v + (t / (1 - s)) • (z - v) := by module
      _ = u := hu.symm

structure ValidPoly (origEdge : ℤ → Set Pt) (N K M : ℕ) (w : ℕ → Pt) (idx : ℕ → ℤ) : Prop where
  hM : 3 ≤ M
  hw_per : ∀ r, w (r + M) = w r
  hidx_per : ∀ r, idx (r + M) = idx r + (N : ℤ)
  hedge : ∀ r, w r ∈ origEdge (idx r) ∧ w (r + 1) ∈ origEdge (idx r) ∧ w r ≠ w (r + 1)
  hstep : ∀ r, 0 < idx (r + 1) - idx r ∧ idx (r + 1) - idx r < (K : ℤ)

lemma validPoly_shift {origEdge : ℤ → Set Pt} {N K M : ℕ} {w : ℕ → Pt} {idx : ℕ → ℤ}
    (h : ValidPoly origEdge N K M w idx) (s : ℕ) :
    ValidPoly origEdge N K M (fun r => w (r + s)) (fun r => idx (r + s)) where
  hM := h.hM
  hw_per r := by rw [show r + M + s = r + s + M by omega]; exact h.hw_per (r + s)
  hidx_per r := by rw [show r + M + s = r + s + M by omega]; exact h.hidx_per (r + s)
  hedge r := by
    have h1 := h.hedge (r + s)
    rwa [show r + s + 1 = r + 1 + s by omega] at h1
  hstep r := by
    have h1 := h.hstep (r + s)
    rwa [show r + s + 1 = r + 1 + s by omega] at h1

lemma validPoly_idx_mono {origEdge : ℤ → Set Pt} {N K M : ℕ} {w : ℕ → Pt} {idx : ℕ → ℤ}
    (h : ValidPoly origEdge N K M w idx) : StrictMono idx :=
  strictMono_nat_of_lt_succ fun r => by linarith [(h.hstep r).1]

lemma validPoly_idx_step_bound {origEdge : ℤ → Set Pt} {N K M : ℕ} {w : ℕ → Pt} {idx : ℕ → ℤ}
    (h : ValidPoly origEdge N K M w idx) (a d : ℕ) :
    idx (a + d) - idx a ≤ (d : ℤ) * (K : ℤ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs := (h.hstep (a + d)).2
    have hcast : ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 := by push_cast; ring
    rw [hcast, add_mul, one_mul, show a + (d + 1) = a + d + 1 by omega]
    linarith

lemma validPoly_card_ge {origEdge : ℤ → Set Pt} {N K M : ℕ} {w : ℕ → Pt} {idx : ℕ → ℤ}
    (h : ValidPoly origEdge N K M w idx) (hNK : 8 * K < N) : 9 ≤ M := by
  have h1 := validPoly_idx_step_bound h 0 M
  rw [zero_add, show idx M = idx 0 + (N : ℤ) from by simpa using h.hidx_per 0] at h1
  have h2 : (N : ℤ) ≤ (M : ℤ) * (K : ℤ) := by linarith
  have h3 : (8 * K : ℤ) < (N : ℤ) := by exact_mod_cast hNK
  have h4 : (8 : ℤ) * (K : ℤ) < (M : ℤ) * (K : ℤ) := by linarith
  have hK : 0 < (K : ℤ) := by
    have := (h.hstep 0).1
    have := (h.hstep 0).2
    linarith
  have hM : (8 : ℤ) < (M : ℤ) := lt_of_mul_lt_mul_right h4 hK.le
  omega

lemma validPoly_of_fin {origEdge : ℤ → Set Pt} {N K M : ℕ}
    (hM : 3 ≤ M)
    (hper_orig : ∀ k : ℤ, origEdge (k + (N : ℤ)) = origEdge k)
    (wf : Fin M → Pt) (idxf : Fin M → ℤ)
    (hedge_lt : ∀ r : ℕ, (hr : r + 1 < M) →
      wf ⟨r, by omega⟩ ∈ origEdge (idxf ⟨r, by omega⟩) ∧
      wf ⟨r + 1, hr⟩ ∈ origEdge (idxf ⟨r, by omega⟩) ∧
      wf ⟨r, by omega⟩ ≠ wf ⟨r + 1, hr⟩)
    (hedge_last :
      wf ⟨M - 1, by omega⟩ ∈ origEdge (idxf ⟨M - 1, by omega⟩) ∧
      wf ⟨0, by omega⟩ ∈ origEdge (idxf ⟨M - 1, by omega⟩) ∧
      wf ⟨M - 1, by omega⟩ ≠ wf ⟨0, by omega⟩)
    (hstep_lt : ∀ r : ℕ, (hr : r + 1 < M) →
      0 < idxf ⟨r + 1, hr⟩ - idxf ⟨r, by omega⟩ ∧
      idxf ⟨r + 1, hr⟩ - idxf ⟨r, by omega⟩ < (K : ℤ))
    (hstep_last :
      0 < idxf ⟨0, by omega⟩ + (N : ℤ) - idxf ⟨M - 1, by omega⟩ ∧
      idxf ⟨0, by omega⟩ + (N : ℤ) - idxf ⟨M - 1, by omega⟩ < (K : ℤ)) :
    ∃ (w : ℕ → Pt) (idx : ℕ → ℤ), ValidPoly origEdge N K M w idx := by
  have hMpos : 0 < M := by omega
  let w : ℕ → Pt := fun r => wf ⟨r % M, Nat.mod_lt r hMpos⟩
  let idx : ℕ → ℤ := fun r => idxf ⟨r % M, Nat.mod_lt r hMpos⟩ + ((r / M : ℕ) : ℤ) * (N : ℤ)
  have horig_shift : ∀ (k : ℤ) (q : ℕ), origEdge (k + (q : ℤ) * (N : ℤ)) = origEdge k := by
    intro k q
    induction q with
    | zero => simp
    | succ q ih =>
      have : k + ((q + 1 : ℕ) : ℤ) * (N : ℤ) = (k + (q : ℤ) * (N : ℤ)) + (N : ℤ) := by
        push_cast; ring
      rw [this, hper_orig, ih]
  refine ⟨w, idx, ⟨hM, ?_, ?_, ?_, ?_⟩⟩
  · intro r
    simp only [w, Nat.add_mod_right]
  · intro r
    simp only [idx, Nat.add_mod_right, Nat.add_div_right _ hMpos]
    push_cast; ring
  · intro r
    have hrm : r % M < M := Nat.mod_lt r hMpos
    by_cases hlast : r % M + 1 < M
    · have hmod1 : (r + 1) % M = r % M + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt hlast]
      have h1 := hedge_lt (r % M) hlast
      simp only [w, idx, hmod1, horig_shift]
      exact h1
    · have hrm_eq : r % M = M - 1 := by omega
      have hmod1 : (r + 1) % M = 0 := by
        rw [Nat.add_mod, hrm_eq, Nat.mod_eq_of_lt (by omega : 1 < M), show M - 1 + 1 = M by omega,
          Nat.mod_self]
      simp only [w, idx, hrm_eq, hmod1, horig_shift]
      exact hedge_last
  · intro r
    have hrm : r % M < M := Nat.mod_lt r hMpos
    by_cases hlast : r % M + 1 < M
    · have hmod1 : (r + 1) % M = r % M + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt hlast]
      have hdiv1 : (r + 1) / M = r / M := by
        have hdecomp : r + 1 = M * (r / M) + (r % M + 1) := by
          have := Nat.div_add_mod r M; omega
        rw [hdecomp, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hlast, add_zero]
      simp only [idx, hmod1, hdiv1]
      have h1 := hstep_lt (r % M) hlast
      have hsub : idxf ⟨r % M + 1, hlast⟩ + ((r / M : ℕ) : ℤ) * (N : ℤ) -
          (idxf ⟨r % M, hrm⟩ + ((r / M : ℕ) : ℤ) * (N : ℤ)) =
          idxf ⟨r % M + 1, hlast⟩ - idxf ⟨r % M, hrm⟩ := by ring
      rw [hsub]
      exact h1
    · have hrm_eq : r % M = M - 1 := by omega
      have hmod1 : (r + 1) % M = 0 := by
        rw [Nat.add_mod, hrm_eq, Nat.mod_eq_of_lt (by omega : 1 < M), show M - 1 + 1 = M by omega,
          Nat.mod_self]
      have hdiv1 : (r + 1) / M = r / M + 1 := by
        have hdecomp : r + 1 = M * (r / M + 1) := by
          have := Nat.div_add_mod r M; rw [hrm_eq] at this; nlinarith
        rw [hdecomp, Nat.mul_div_cancel_left _ hMpos]
      simp only [idx, hrm_eq, hmod1, hdiv1]
      push_cast
      have h1 : idxf ⟨0, by omega⟩ + ((r / M : ℤ) + 1) * (N : ℤ) -
          (idxf ⟨M - 1, by omega⟩ + (r / M : ℤ) * (N : ℤ)) =
          idxf ⟨0, by omega⟩ + (N : ℤ) - idxf ⟨M - 1, by omega⟩ := by ring
      rw [h1]
      exact hstep_last

lemma validPoly_splice_vertex {origEdge : ℤ → Set Pt} {N K M : ℕ} {w : ℕ → Pt} {idx : ℕ → ℤ}
    (h : ValidPoly origEdge N K M w idx)
    (hper_orig : ∀ k : ℤ, origEdge (k + (N : ℤ)) = origEdge k)
    (b : ℕ) (hb1 : 3 ≤ b) (hb2 : b + 1 < M)
    (q : Pt) (hq1 : q ∈ origEdge (idx 1)) (hq2 : q ∈ origEdge (idx b))
    (hq_ne1 : w 1 ≠ q) (hq_neb : q ≠ w (b + 1))
    (hgap : idx b - idx 1 < (K : ℤ)) :
    ∃ (w' : ℕ → Pt) (idx' : ℕ → ℤ), ValidPoly origEdge N K (M - (b - 2)) w' idx' := by
  have hM' : 4 ≤ M - (b - 2) := by omega
  let wf : Fin (M - (b - 2)) → Pt := fun i =>
    if i.val = 0 then w 0
    else if i.val = 1 then w 1
    else if i.val = 2 then q
    else w (i.val + b - 2)
  let idxf : Fin (M - (b - 2)) → ℤ := fun i =>
    if i.val = 0 then idx 0
    else if i.val = 1 then idx 1
    else if i.val = 2 then idx b
    else idx (i.val + b - 2)
  have hwf0 : wf ⟨0, by omega⟩ = w 0 := rfl
  have hwf1 : wf ⟨1, by omega⟩ = w 1 := rfl
  have hwf2 : wf ⟨2, by omega⟩ = q := rfl
  have hwf_ge : ∀ r (hr : r < M - (b - 2)), 3 ≤ r → wf ⟨r, hr⟩ = w (r + b - 2) := by
    intro r hr h3; simp only [wf, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega, ↓reduceIte]
  have hid0 : idxf ⟨0, by omega⟩ = idx 0 := rfl
  have hid1 : idxf ⟨1, by omega⟩ = idx 1 := rfl
  have hid2 : idxf ⟨2, by omega⟩ = idx b := rfl
  have hid_ge : ∀ r (hr : r < M - (b - 2)), 3 ≤ r → idxf ⟨r, hr⟩ = idx (r + b - 2) := by
    intro r hr h3; simp only [idxf, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega, ↓reduceIte]
  refine validPoly_of_fin (by omega) hper_orig wf idxf ?_ ?_ ?_ ?_
  · intro r hr
    by_cases h0 : r = 0
    · subst h0; rw [hwf0, hid0, hwf1]; exact h.hedge 0
    · by_cases h1 : r = 1
      · subst h1; rw [hwf1, hid1, hwf2]; exact ⟨(h.hedge 1).1, hq1, hq_ne1⟩
      · by_cases h2 : r = 2
        · subst h2; rw [hwf2, hid2, hwf_ge 3 hr (by omega), show 3 + b - 2 = b + 1 by omega]
          exact ⟨hq2, (h.hedge b).2.1, hq_neb⟩
        · rw [hwf_ge r (by omega) (by omega), hid_ge r (by omega) (by omega),
            hwf_ge (r + 1) hr (by omega), show r + 1 + b - 2 = r + b - 2 + 1 by omega]
          exact h.hedge (r + b - 2)
  · rw [hwf_ge (M - (b - 2) - 1) (by omega) (by omega), hid_ge (M - (b - 2) - 1) (by omega) (by omega),
      hwf0, show M - (b - 2) - 1 + b - 2 = M - 1 by omega]
    have hm := h.hedge (M - 1)
    rw [show M - 1 + 1 = M by omega, show w M = w 0 from by simpa using h.hw_per 0] at hm
    exact hm
  · intro r hr
    by_cases h0 : r = 0
    · subst h0; rw [hid0, hid1]; exact h.hstep 0
    · by_cases h1 : r = 1
      · subst h1; rw [hid1, hid2]
        exact ⟨by have := validPoly_idx_mono h (show 1 < b by omega); linarith, hgap⟩
      · by_cases h2 : r = 2
        · subst h2; rw [hid2, hid_ge 3 hr (by omega), show 3 + b - 2 = b + 1 by omega]
          exact h.hstep b
        · rw [hid_ge r (by omega) (by omega), hid_ge (r + 1) hr (by omega),
            show r + 1 + b - 2 = r + b - 2 + 1 by omega]
          exact h.hstep (r + b - 2)
  · rw [hid0, hid_ge (M - (b - 2) - 1) (by omega) (by omega), show M - (b - 2) - 1 + b - 2 = M - 1 by omega]
    have hm := h.hstep (M - 1)
    rw [show M - 1 + 1 = M by omega, show idx M = idx 0 + (N : ℤ) from by simpa using h.hidx_per 0] at hm
    exact hm

lemma validPoly_drop_left {origEdge : ℤ → Set Pt} {N K M : ℕ} {w : ℕ → Pt} {idx : ℕ → ℤ}
    (h : ValidPoly origEdge N K M w idx)
    (hper_orig : ∀ k : ℤ, origEdge (k + (N : ℤ)) = origEdge k)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 3 ≤ M)
    (hw1_mem : w 1 ∈ origEdge (idx (k + 1)))
    (hw1_ne : w 1 ≠ w (k + 2))
    (hgap : idx (k + 1) - idx 0 < (K : ℤ)) :
    ∃ (w' : ℕ → Pt) (idx' : ℕ → ℤ), ValidPoly origEdge N K (M - k) w' idx' := by
  have hM' : 3 ≤ M - k := by omega
  let wf : Fin (M - k) → Pt := fun i =>
    if i.val = 0 then w 0
    else if i.val = 1 then w 1
    else w (i.val + k)
  let idxf : Fin (M - k) → ℤ := fun i =>
    if i.val = 0 then idx 0
    else if i.val = 1 then idx (k + 1)
    else idx (i.val + k)
  have hwf0 : wf ⟨0, by omega⟩ = w 0 := rfl
  have hwf1 : wf ⟨1, by omega⟩ = w 1 := rfl
  have hwf_ge : ∀ r (hr : r < M - k), 2 ≤ r → wf ⟨r, hr⟩ = w (r + k) := by
    intro r hr h2; simp only [wf, show r ≠ 0 by omega, show r ≠ 1 by omega, ↓reduceIte]
  have hid0 : idxf ⟨0, by omega⟩ = idx 0 := rfl
  have hid1 : idxf ⟨1, by omega⟩ = idx (k + 1) := rfl
  have hid_ge : ∀ r (hr : r < M - k), 2 ≤ r → idxf ⟨r, hr⟩ = idx (r + k) := by
    intro r hr h2; simp only [idxf, show r ≠ 0 by omega, show r ≠ 1 by omega, ↓reduceIte]
  refine validPoly_of_fin hM' hper_orig wf idxf ?_ ?_ ?_ ?_
  · intro r hr
    by_cases h0 : r = 0
    · subst h0; rw [hwf0, hid0, hwf1]; exact h.hedge 0
    · by_cases h1 : r = 1
      · subst h1; rw [hwf1, hid1, hwf_ge 2 hr (by omega), show 2 + k = k + 2 by omega]
        exact ⟨hw1_mem, (h.hedge (k + 1)).2.1, hw1_ne⟩
      · rw [hwf_ge r (by omega) (by omega), hid_ge r (by omega) (by omega),
          hwf_ge (r + 1) hr (by omega), show r + 1 + k = r + k + 1 by omega]
        exact h.hedge (r + k)
  · rw [hwf_ge (M - k - 1) (by omega) (by omega), hid_ge (M - k - 1) (by omega) (by omega),
      hwf0, show M - k - 1 + k = M - 1 by omega]
    have hm := h.hedge (M - 1)
    rw [show M - 1 + 1 = M by omega, show w M = w 0 from by simpa using h.hw_per 0] at hm
    exact hm
  · intro r hr
    by_cases h0 : r = 0
    · subst h0; rw [hid0, hid1]
      exact ⟨by have := validPoly_idx_mono h (show 0 < k + 1 by omega); linarith, hgap⟩
    · by_cases h1 : r = 1
      · subst h1; rw [hid1, hid_ge 2 hr (by omega), show 2 + k = k + 2 by omega]
        exact h.hstep (k + 1)
      · rw [hid_ge r (by omega) (by omega), hid_ge (r + 1) hr (by omega),
          show r + 1 + k = r + k + 1 by omega]
        exact h.hstep (r + k)
  · rw [hid0, hid_ge (M - k - 1) (by omega) (by omega), show M - k - 1 + k = M - 1 by omega]
    have hm := h.hstep (M - 1)
    rw [show M - 1 + 1 = M by omega, show idx M = idx 0 + (N : ℤ) from by simpa using h.hidx_per 0] at hm
    exact hm

lemma validPoly_drop_right {origEdge : ℤ → Set Pt} {N K M : ℕ} {w : ℕ → Pt} {idx : ℕ → ℤ}
    (h : ValidPoly origEdge N K M w idx)
    (hper_orig : ∀ k : ℤ, origEdge (k + (N : ℤ)) = origEdge k)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 3 ≤ M)
    (hwk_mem : w (k + 2) ∈ origEdge (idx 1))
    (hwk_ne : w 1 ≠ w (k + 2))
    (hgap : idx (k + 2) - idx 1 < (K : ℤ)) :
    ∃ (w' : ℕ → Pt) (idx' : ℕ → ℤ), ValidPoly origEdge N K (M - k) w' idx' := by
  have hM' : 3 ≤ M - k := by omega
  let wf : Fin (M - k) → Pt := fun i =>
    if i.val = 0 then w 0
    else if i.val = 1 then w 1
    else w (i.val + k)
  let idxf : Fin (M - k) → ℤ := fun i =>
    if i.val = 0 then idx 0
    else if i.val = 1 then idx 1
    else idx (i.val + k)
  have hwf0 : wf ⟨0, by omega⟩ = w 0 := rfl
  have hwf1 : wf ⟨1, by omega⟩ = w 1 := rfl
  have hwf_ge : ∀ r (hr : r < M - k), 2 ≤ r → wf ⟨r, hr⟩ = w (r + k) := by
    intro r hr h2; simp only [wf, show r ≠ 0 by omega, show r ≠ 1 by omega, ↓reduceIte]
  have hid0 : idxf ⟨0, by omega⟩ = idx 0 := rfl
  have hid1 : idxf ⟨1, by omega⟩ = idx 1 := rfl
  have hid_ge : ∀ r (hr : r < M - k), 2 ≤ r → idxf ⟨r, hr⟩ = idx (r + k) := by
    intro r hr h2; simp only [idxf, show r ≠ 0 by omega, show r ≠ 1 by omega, ↓reduceIte]
  refine validPoly_of_fin hM' hper_orig wf idxf ?_ ?_ ?_ ?_
  · intro r hr
    by_cases h0 : r = 0
    · subst h0; rw [hwf0, hid0, hwf1]; exact h.hedge 0
    · by_cases h1 : r = 1
      · subst h1; rw [hwf1, hid1, hwf_ge 2 hr (by omega), show 2 + k = k + 2 by omega]
        exact ⟨(h.hedge 1).1, hwk_mem, hwk_ne⟩
      · rw [hwf_ge r (by omega) (by omega), hid_ge r (by omega) (by omega),
          hwf_ge (r + 1) hr (by omega), show r + 1 + k = r + k + 1 by omega]
        exact h.hedge (r + k)
  · rw [hwf_ge (M - k - 1) (by omega) (by omega), hid_ge (M - k - 1) (by omega) (by omega),
      hwf0, show M - k - 1 + k = M - 1 by omega]
    have hm := h.hedge (M - 1)
    rw [show M - 1 + 1 = M by omega, show w M = w 0 from by simpa using h.hw_per 0] at hm
    exact hm
  · intro r hr
    by_cases h0 : r = 0
    · subst h0; rw [hid0, hid1]; exact h.hstep 0
    · by_cases h1 : r = 1
      · subst h1; rw [hid1, hid_ge 2 hr (by omega), show 2 + k = k + 2 by omega]
        exact ⟨by have := validPoly_idx_mono h (show 1 < k + 2 by omega); linarith, hgap⟩
      · rw [hid_ge r (by omega) (by omega), hid_ge (r + 1) hr (by omega),
          show r + 1 + k = r + k + 1 by omega]
        exact h.hstep (r + k)
  · rw [hid0, hid_ge (M - k - 1) (by omega) (by omega), show M - k - 1 + k = M - 1 by omega]
    have hm := h.hstep (M - 1)
    rw [show M - 1 + 1 = M by omega, show idx M = idx 0 + (N : ℤ) from by simpa using h.hidx_per 0] at hm
    exact hm

lemma gap_lt_K_of_step_lt {origEdge : ℤ → Set Pt} {N K : ℕ}
    (hinter_close : ∀ a b : ℤ, (origEdge a ∩ origEdge b).Nonempty →
      |(a : ℝ) - (b : ℝ)| ≤ (N : ℝ) / 2 → |a - b| < (K : ℤ))
    {a b : ℤ} (hinter : (origEdge a ∩ origEdge b).Nonempty)
    (hpos : a < b) (hbound : (b : ℝ) - (a : ℝ) ≤ (N : ℝ) / 2) :
    b - a < (K : ℤ) := by
  have habs : |(a : ℝ) - (b : ℝ)| ≤ (N : ℝ) / 2 := by
    rw [abs_of_neg (by exact_mod_cast (by linarith : a - b < 0))]; linarith
  have hlt := hinter_close a b hinter habs
  rw [abs_of_neg (by linarith)] at hlt
  linarith

lemma minimal_validPoly_adj {origEdge : ℤ → Set Pt} {N K M : ℕ} {w : ℕ → Pt} {idx : ℕ → ℤ}
    (hVP : ValidPoly origEdge N K M w idx)
    (hper_orig : ∀ k : ℤ, origEdge (k + (N : ℤ)) = origEdge k)
    (hconv_orig : ∀ k : ℤ, Convex ℝ (origEdge k))
    (hNK : 8 * K < N)
    (hinter_close : ∀ a b : ℤ, (origEdge a ∩ origEdge b).Nonempty →
      |(a : ℝ) - (b : ℝ)| ≤ (N : ℝ) / 2 → |a - b| < (K : ℤ))
    (hmin : ∀ M' < M, ¬ ∃ (w' : ℕ → Pt) (idx' : ℕ → ℤ), ValidPoly origEdge N K M' w' idx')
    (r : ℕ) :
    (segment ℝ (w r) (w (r + 1))) ∩ (segment ℝ (w (r + 1)) (w (r + 2))) = {w (r + 1)} := by
  have hM9 : 9 ≤ M := validPoly_card_ge hVP hNK
  have h3K_half : (3 * K : ℝ) ≤ (N : ℝ) / 2 := by
    have : (6 * K : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 6 * K < N)
    linarith
  ext q
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hq1, hq2⟩
    by_contra hne
    let s := r + M - 1
    have hVPs := validPoly_shift hVP s
    let ws := fun i => w (i + s)
    let idxs := fun i => idx (i + s)
    have hws1 : ws 1 = w r := by simp only [ws, s, show 1 + (r + M - 1) = r + M by omega]; exact hVP.hw_per r
    have hws2 : ws 2 = w (r + 1) := by simp only [ws, s, show 2 + (r + M - 1) = r + 1 + M by omega]; exact hVP.hw_per (r + 1)
    have hws3 : ws 3 = w (r + 2) := by simp only [ws, s, show 3 + (r + M - 1) = r + 2 + M by omega]; exact hVP.hw_per (r + 2)
    rw [← hws1, ← hws2] at hq1
    rw [← hws2, ← hws3] at hq2
    rw [← hws2] at hne
    have hsame13 : ws 1 = ws 3 → False := fun heq13 => by
      have hbd : (idxs 3 : ℝ) - (idxs 0 : ℝ) ≤ (N : ℝ) / 2 := by
        have hb : (idxs 3 : ℝ) - (idxs 0 : ℝ) ≤ (3 * K : ℝ) := by
          exact_mod_cast validPoly_idx_step_bound hVPs 0 3
        linarith
      have hgap03 := gap_lt_K_of_step_lt hinter_close
        ⟨ws 1, (hVPs.hedge 0).2.1, heq13 ▸ (hVPs.hedge 3).1⟩
        (validPoly_idx_mono hVPs (show 0 < 3 by omega)) hbd
      have hmem13 : w (1 + s) ∈ origEdge (idx (3 + s)) := by
        change ws 1 ∈ origEdge (idxs 3); rw [heq13]; exact (hVPs.hedge 3).1
      have hne14 : w (1 + s) ≠ w (4 + s) := by
        change ws 1 ≠ ws 4; rw [heq13]; exact (hVPs.hedge 3).2.2
      exact hmin (M - 2) (by omega)
        (validPoly_drop_left hVPs hper_orig 2 (by omega) (by omega) hmem13 hne14 hgap03)
    rcases segment_overlap_endpoint hq1 hq2 hne with hw1_in | hw3_in
    · by_cases heq13 : ws 1 = ws 3
      · exact hsame13 heq13
      · have hw1_orig : ws 1 ∈ origEdge (idxs 2) :=
          (hconv_orig (idxs 2)).segment_subset (hVPs.hedge 2).1 (hVPs.hedge 2).2.1 hw1_in
        have hbd : (idxs 2 : ℝ) - (idxs 0 : ℝ) ≤ (N : ℝ) / 2 := by
          have hb : (idxs 2 : ℝ) - (idxs 0 : ℝ) ≤ (2 * K : ℝ) := by
            exact_mod_cast validPoly_idx_step_bound hVPs 0 2
          linarith
        have hgap02 := gap_lt_K_of_step_lt hinter_close
          ⟨ws 1, (hVPs.hedge 0).2.1, hw1_orig⟩
          (validPoly_idx_mono hVPs (show 0 < 2 by omega)) hbd
        exact hmin (M - 1) (by omega)
          (validPoly_drop_left hVPs hper_orig 1 (by omega) (by omega) hw1_orig heq13 hgap02)
    · by_cases heq13 : ws 1 = ws 3
      · exact hsame13 heq13
      · have hw3_orig : ws 3 ∈ origEdge (idxs 1) :=
          (hconv_orig (idxs 1)).segment_subset (hVPs.hedge 1).1 (hVPs.hedge 1).2.1 hw3_in
        have hbd : (idxs 3 : ℝ) - (idxs 1 : ℝ) ≤ (N : ℝ) / 2 := by
          have hb : (idxs 3 : ℝ) - (idxs 1 : ℝ) ≤ (2 * K : ℝ) := by
            exact_mod_cast validPoly_idx_step_bound hVPs 1 2
          linarith
        have hgap13 := gap_lt_K_of_step_lt hinter_close
          ⟨ws 3, hw3_orig, (hVPs.hedge 3).1⟩
          (validPoly_idx_mono hVPs (show 1 < 3 by omega)) hbd
        exact hmin (M - 1) (by omega)
          (validPoly_drop_right hVPs hper_orig 1 (by omega) (by omega) hw3_orig heq13 hgap13)
  · rintro rfl
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

lemma minimal_validPoly_disj_short {origEdge : ℤ → Set Pt} {N K M : ℕ} {w0 : ℕ → Pt} {idx0 : ℕ → ℤ}
    (hV : ValidPoly origEdge N K M w0 idx0)
    (hper_orig : ∀ k : ℤ, origEdge (k + (N : ℤ)) = origEdge k)
    (hconv_orig : ∀ k : ℤ, Convex ℝ (origEdge k))
    (hNK : 8 * K < N)
    (hKpos : 0 < K)
    (hinter_close : ∀ a b : ℤ, (origEdge a ∩ origEdge b).Nonempty →
      |(a : ℝ) - (b : ℝ)| ≤ (N : ℝ) / 2 → |a - b| < (K : ℤ))
    (hmin : ∀ M' < M, ¬ ∃ (w' : ℕ → Pt) (idx' : ℕ → ℤ), ValidPoly origEdge N K M' w' idx')
    (b : ℕ) (hb1 : 3 ≤ b) (hb2 : b ≤ M - 1) (hgap : idx0 b - idx0 1 < (K : ℤ)) :
    (segment ℝ (w0 1) (w0 2)) ∩ (segment ℝ (w0 b) (w0 (b + 1))) = ∅ := by
  by_contra hne
  obtain ⟨q, hq1, hqb⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hq_o1 : q ∈ origEdge (idx0 1) :=
    (hconv_orig (idx0 1)).segment_subset (hV.hedge 1).1 (hV.hedge 1).2.1 hq1
  have hq_ob : q ∈ origEdge (idx0 b) :=
    (hconv_orig (idx0 b)).segment_subset (hV.hedge b).1 (hV.hedge b).2.1 hqb
  have hb_far : b + 3 ≤ M := by
    have hbd := validPoly_idx_step_bound hV b (M + 1 - b)
    rw [show b + (M + 1 - b) = 1 + M by omega, hV.hidx_per 1] at hbd
    have h2 : (7 : ℤ) * (K : ℤ) < ((M + 1 - b : ℕ) : ℤ) * (K : ℤ) := by
      have : (8 * K : ℤ) < (N : ℤ) := by exact_mod_cast hNK
      linarith
    have h3 : (7 : ℤ) < ((M + 1 - b : ℕ) : ℤ) := lt_of_mul_lt_mul_right h2 (by exact_mod_cast hKpos.le)
    omega
  have h3K_half : (3 * K : ℝ) ≤ (N : ℝ) / 2 := by
    have : (6 * K : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 6 * K < N)
    linarith
  by_cases hqw1 : q = w0 1
  · by_cases hqwb : q = w0 (b + 1)
    · have hbd : (idx0 (b + 1) : ℝ) - (idx0 0 : ℝ) ≤ (N : ℝ) / 2 := by
        have h1 : idx0 (b + 1) - idx0 0 < 3 * (K : ℤ) := by linarith [(hV.hstep 0).2, (hV.hstep b).2]
        have h2 : (idx0 (b + 1) : ℝ) - (idx0 0 : ℝ) < (3 * K : ℝ) := by exact_mod_cast h1
        linarith
      have hgap0b1 := gap_lt_K_of_step_lt hinter_close
        ⟨q, hqw1 ▸ (hV.hedge 0).2.1, hqwb ▸ (hV.hedge (b + 1)).1⟩
        (validPoly_idx_mono hV (show 0 < b + 1 by omega)) hbd
      have hne1 : w0 1 ≠ w0 (b + 2) := by rw [← hqw1, hqwb]; exact (hV.hedge (b + 1)).2.2
      have hmem1 : w0 1 ∈ origEdge (idx0 (b + 1)) := by rw [← hqw1, hqwb]; exact (hV.hedge (b + 1)).1
      exact hmin (M - b) (by omega)
        (validPoly_drop_left hV hper_orig b (by omega) (by omega) hmem1 hne1 hgap0b1)
    · have hbd : (idx0 b : ℝ) - (idx0 0 : ℝ) ≤ (N : ℝ) / 2 := by
        have h1 : idx0 b - idx0 0 < 2 * (K : ℤ) := by linarith [(hV.hstep 0).2]
        have h2 : (idx0 b : ℝ) - (idx0 0 : ℝ) < (2 * K : ℝ) := by exact_mod_cast h1
        linarith
      have hgap0b := gap_lt_K_of_step_lt hinter_close
        ⟨q, hqw1 ▸ (hV.hedge 0).2.1, hq_ob⟩
        (validPoly_idx_mono hV (show 0 < b by omega)) hbd
      have hne1 : w0 1 ≠ w0 (b - 1 + 2) := by
        rw [show b - 1 + 2 = b + 1 by omega, ← hqw1]; exact hqwb
      have hmem1 : w0 1 ∈ origEdge (idx0 (b - 1 + 1)) := by
        rw [show b - 1 + 1 = b by omega, ← hqw1]; exact hq_ob
      exact hmin (M - (b - 1)) (by omega)
        (validPoly_drop_left hV hper_orig (b - 1) (by omega) (by omega) hmem1 hne1
          (by rwa [show b - 1 + 1 = b by omega]))
  · by_cases hqwb : q = w0 (b + 1)
    · have hbd : (idx0 (b + 1) : ℝ) - (idx0 1 : ℝ) ≤ (N : ℝ) / 2 := by
        have h1 : idx0 (b + 1) - idx0 1 < 2 * (K : ℤ) := by linarith [(hV.hstep b).2]
        have h2 : (idx0 (b + 1) : ℝ) - (idx0 1 : ℝ) < (2 * K : ℝ) := by exact_mod_cast h1
        linarith
      have hgap1b1 := gap_lt_K_of_step_lt hinter_close
        ⟨q, hq_o1, hqwb ▸ (hV.hedge (b + 1)).1⟩
        (validPoly_idx_mono hV (show 1 < b + 1 by omega)) hbd
      have hne1 : w0 1 ≠ w0 (b - 1 + 2) := by
        rw [show b - 1 + 2 = b + 1 by omega, ← hqwb]; exact Ne.symm hqw1
      have hmem1 : w0 (b - 1 + 2) ∈ origEdge (idx0 1) := by
        rw [show b - 1 + 2 = b + 1 by omega, ← hqwb]; exact hq_o1
      exact hmin (M - (b - 1)) (by omega)
        (validPoly_drop_right hV hper_orig (b - 1) (by omega) (by omega) hmem1 hne1
          (by rwa [show b - 1 + 2 = b + 1 by omega]))
    · exact hmin (M - (b - 2)) (by omega)
        (validPoly_splice_vertex hV hper_orig b hb1 (by omega) q hq_o1 hq_ob (Ne.symm hqw1) hqwb hgap)

lemma minimal_validPoly_disj {origEdge : ℤ → Set Pt} {N K M : ℕ} {w : ℕ → Pt} {idx : ℕ → ℤ}
    (hVP : ValidPoly origEdge N K M w idx)
    (hper_orig : ∀ k : ℤ, origEdge (k + (N : ℤ)) = origEdge k)
    (hconv_orig : ∀ k : ℤ, Convex ℝ (origEdge k))
    (hNK : 8 * K < N)
    (hKpos : 0 < K)
    (hinter_close : ∀ a b : ℤ, (origEdge a ∩ origEdge b).Nonempty →
      |(a : ℝ) - (b : ℝ)| ≤ (N : ℝ) / 2 → |a - b| < (K : ℤ))
    (hmin : ∀ M' < M, ¬ ∃ (w' : ℕ → Pt) (idx' : ℕ → ℤ), ValidPoly origEdge N K M' w' idx')
    (a b : ℕ) (hab1 : a + 2 ≤ b) (hab2 : b ≤ a + M - 2) :
    (segment ℝ (w a) (w (a + 1))) ∩ (segment ℝ (w b) (w (b + 1))) = ∅ := by
  by_contra hne
  obtain ⟨q, hqa, hqb⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hq_oa : q ∈ origEdge (idx a) :=
    (hconv_orig (idx a)).segment_subset (hVP.hedge a).1 (hVP.hedge a).2.1 hqa
  have hq_ob : q ∈ origEdge (idx b) :=
    (hconv_orig (idx b)).segment_subset (hVP.hedge b).1 (hVP.hedge b).2.1 hqb
  by_cases hhalf : (idx b : ℝ) - (idx a : ℝ) ≤ (N : ℝ) / 2
  · have hgap := gap_lt_K_of_step_lt hinter_close ⟨q, hq_oa, hq_ob⟩
      (validPoly_idx_mono hVP (show a < b by omega)) hhalf
    let s := a + M - 1
    have hVPs := validPoly_shift hVP s
    have hgap' : idx ((b - a + 1) + s) - idx (1 + s) < (K : ℤ) := by
      rw [show (b - a + 1) + s = b + M by omega, show 1 + s = a + M by omega,
        hVP.hidx_per b, hVP.hidx_per a]; linarith
    have hE := minimal_validPoly_disj_short hVPs hper_orig hconv_orig hNK hKpos hinter_close hmin
      (b - a + 1) (by omega) (by omega) hgap'
    rw [show 1 + s = a + M by omega, hVP.hw_per a,
      show 2 + s = a + 1 + M by omega, hVP.hw_per (a + 1),
      show b - a + 1 + s = b + M by omega, hVP.hw_per b,
      show b - a + 1 + 1 + s = b + 1 + M by omega, hVP.hw_per (b + 1)] at hE
    exact hne hE
  · push Not at hhalf
    have hqa' : q ∈ origEdge (idx (a + M)) := by rw [hVP.hidx_per a, hper_orig]; exact hq_oa
    have hbd : (idx (a + M) : ℝ) - (idx b : ℝ) ≤ (N : ℝ) / 2 := by
      rw [hVP.hidx_per a, Int.cast_add, Int.cast_natCast]; linarith
    have hgap := gap_lt_K_of_step_lt hinter_close ⟨q, hq_ob, hqa'⟩
      (validPoly_idx_mono hVP (show b < a + M by omega)) hbd
    let s := b + M - 1
    have hVPs := validPoly_shift hVP s
    let b' := a + M - b + 1
    have hgap' : idx (b' + s) - idx (1 + s) < (K : ℤ) := by
      rw [show b' + s = (a + M) + M by omega, show 1 + s = b + M by omega,
        hVP.hidx_per (a + M), hVP.hidx_per b]; linarith
    have hE := minimal_validPoly_disj_short hVPs hper_orig hconv_orig hNK hKpos hinter_close hmin
      b' (by omega) (by omega) hgap'
    rw [show 1 + s = b + M by omega, hVP.hw_per b,
      show 2 + s = b + 1 + M by omega, hVP.hw_per (b + 1),
      show b' + s = (a + M) + M by omega, hVP.hw_per, hVP.hw_per,
      show b' + 1 + s = (a + 1 + M) + M by omega, hVP.hw_per, hVP.hw_per,
      Set.inter_comm] at hE
    exact hne hE

lemma minimal_simple_polygon (γ : Circle → Pt) (hγ : IsEmbedding γ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (N M : ℕ) (w : ℕ → Pt) (idx : ℕ → ℤ),
      0 < N ∧ 9 ≤ M ∧
      (∀ r, w (r + M) = w r) ∧
      (∀ r, idx (r + M) = idx r + (N : ℤ)) ∧
      (∀ r, w r ≠ w (r + 1)) ∧
      (∀ r, 0 < idx (r + 1) - idx r) ∧
      (∀ r, (segment ℝ (w r) (w (r + 1))) ∩ (segment ℝ (w (r + 1)) (w (r + 2))) = {w (r + 1)}) ∧
      (∀ a b, a + 2 ≤ b → b ≤ a + M - 2 →
        (segment ℝ (w a) (w (a + 1))) ∩ (segment ℝ (w b) (w (b + 1))) = ∅) ∧
      (∀ r, ∀ x ∈ segment ℝ (w r) (w (r + 1)), ∀ t : ℝ,
        2 * Real.pi * (idx r : ℝ) / (N : ℝ) ≤ t →
        t ≤ 2 * Real.pi * (idx (r + 1) : ℝ) / (N : ℝ) →
        dist x (γ (Circle.exp t)) < ε / 3) := by
  let e := hγ.toHomeomorph
  have : CompactSpace (range γ) := isCompact_iff_compactSpace.mp (isCompact_range hγ.continuous)
  have hfw : UniformContinuous γ := uniformContinuousOn_univ.mp
    (isCompact_univ.uniformContinuousOn_of_continuous hγ.continuous.continuousOn)
  have hbw : UniformContinuous e.symm := uniformContinuousOn_univ.mp
    (isCompact_univ.uniformContinuousOn_of_continuous e.symm.continuous.continuousOn)
  obtain ⟨η₀, hη₀, hη₀_fw⟩ := Metric.uniformContinuous_iff.mp hfw (ε / 6) (by linarith)
  let η : ℝ := min (η₀ / 2) (Real.pi / 32)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_pi : η ≤ Real.pi / 32 := min_le_right _ _
  obtain ⟨δ₀, hδ₀, hδ₀_bw⟩ := Metric.uniformContinuous_iff.mp hbw ((2 / Real.pi) * η) (by positivity)
  let δ : ℝ := min (δ₀ / 2) (ε / 12)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨ρ₀, hρ₀, hρ₀_fw⟩ := Metric.uniformContinuous_iff.mp hfw (δ / 2) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (2 * Real.pi / ρ₀) (max (2 * Real.pi / (η / 2)) 128))
  let N : ℕ := max N₀ 128
  have hN_ge : 128 ≤ N := le_max_right _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hstep_ρ : 2 * Real.pi / (N : ℝ) < ρ₀ := by
    have h1 : 2 * Real.pi / ρ₀ < (N : ℝ) :=
      (le_max_left _ _).trans_lt (hN₀.trans_le (by exact_mod_cast le_max_left N₀ 128))
    exact (div_lt_iff₀ hN_pos).mpr ((div_lt_iff₀ hρ₀).mp h1 |> fun h => by linarith)
  have hstep_η : 2 * Real.pi / (N : ℝ) < η / 2 := by
    have h1 : 2 * Real.pi / (η / 2) < (N : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt
        (hN₀.trans_le (by exact_mod_cast le_max_left N₀ 128))
    exact (div_lt_iff₀ hN_pos).mpr ((div_lt_iff₀ (by positivity)).mp h1 |> fun h => by linarith)
  let K : ℕ := Nat.ceil (η * (N : ℝ) / (2 * Real.pi))
  have hK_ge : 2 ≤ K := by
    have h2 : (2 : ℝ) < η * (N : ℝ) / (2 * Real.pi) := by
      have h1 : 4 * Real.pi < η * (N : ℝ) := by
        have := (div_lt_iff₀ hN_pos).mp hstep_η
        linarith
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      linarith
    have h3 : (2 : ℝ) < (K : ℝ) := h2.trans_le (Nat.le_ceil _)
    have : 2 < K := by exact_mod_cast h3
    omega
  have hNK : 8 * K < N := by
    have hceil : (K : ℝ) < η * (N : ℝ) / (2 * Real.pi) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hηN : η * (N : ℝ) / (2 * Real.pi) ≤ (N : ℝ) / 64 := by
      have hpi2 : 0 < 2 * Real.pi := by positivity
      rw [div_le_div_iff₀ hpi2 (by norm_num : (0 : ℝ) < 64)]
      nlinarith [hη_pi, Real.pi_pos]
    have h8K : (8 * K : ℝ) < (N : ℝ) := by
      have hN128 : (128 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
      linarith
    exact_mod_cast h8K
  have hK_ang : 2 * Real.pi * (K : ℝ) / (N : ℝ) < 2 * η := by
    have hceil : (K : ℝ) < η * (N : ℝ) / (2 * Real.pi) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmul : 2 * Real.pi * (K : ℝ) < η * (N : ℝ) + 2 * Real.pi := by
      have hpi2 : 0 < 2 * Real.pi := by positivity
      have := mul_lt_mul_of_pos_left hceil hpi2
      have hsimp : 2 * Real.pi * (η * (N : ℝ) / (2 * Real.pi) + 1) = η * (N : ℝ) + 2 * Real.pi := by
        field_simp [hpi2.ne']
      linarith
    rw [div_lt_iff₀ hN_pos]
    have := (div_lt_iff₀ hN_pos).mp hstep_η
    linarith
  let Γ : ℝ → Pt := fun t => γ (Circle.exp t)
  let ang : ℤ → ℝ := fun k => 2 * Real.pi * (k : ℝ) / (N : ℝ)
  let origEdge : ℤ → Set Pt := fun k => segment ℝ (Γ (ang k)) (Γ (ang (k + 1)))
  have hper_orig : ∀ k : ℤ, origEdge (k + (N : ℤ)) = origEdge k := by
    intro k
    have h1 : ang (k + (N : ℤ)) = ang k + 2 * Real.pi := by
      simp only [ang]; push_cast; field_simp [hN_pos.ne']
    have h2 : ang (k + (N : ℤ) + 1) = ang (k + 1) + 2 * Real.pi := by
      simp only [ang]; push_cast; field_simp [hN_pos.ne']; ring
    simp only [origEdge, Γ, h1, h2, circle_exp_periodic]
  have hconv_orig : ∀ k : ℤ, Convex ℝ (origEdge k) := fun k => convex_segment _ _
  have hedge_diam : ∀ k : ℤ, ∀ x ∈ origEdge k, dist x (Γ (ang k)) < δ / 2 := by
    intro k x hx
    have hstep_d : dist (Γ (ang (k + 1))) (Γ (ang k)) < δ / 2 := by
      apply hρ₀_fw
      refine (circle_exp_dist_le (ang (k + 1)) (ang k)).trans_lt ?_
      have hdiff : ang (k + 1) - ang k = 2 * Real.pi / (N : ℝ) := by
        simp only [ang]; push_cast; field_simp [hN_pos.ne']; ring
      rw [hdiff, abs_of_pos (by positivity)]
      exact hstep_ρ
    unfold origEdge at hx
    rw [segment_eq_image] at hx
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hx
    have hdist : dist ((1 - s) • Γ (ang k) + s • Γ (ang (k + 1))) (Γ (ang k)) =
        s * dist (Γ (ang (k + 1))) (Γ (ang k)) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : (1 - s) • Γ (ang k) + s • Γ (ang (k + 1)) - Γ (ang k) =
          s • (Γ (ang (k + 1)) - Γ (ang k)) := by module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    rw [hdist]
    have h1 : s * dist (Γ (ang (k + 1))) (Γ (ang k)) ≤ 1 * dist (Γ (ang (k + 1))) (Γ (ang k)) :=
      mul_le_mul_of_nonneg_right hs1 dist_nonneg
    linarith
  have hinter_close : ∀ a b : ℤ, (origEdge a ∩ origEdge b).Nonempty →
      |(a : ℝ) - (b : ℝ)| ≤ (N : ℝ) / 2 → |a - b| < (K : ℤ) := by
    intro a b ⟨q, hqa, hqb⟩ hhalf
    have hdist_γ : dist (Γ (ang a)) (Γ (ang b)) < δ₀ := by
      have h1 := hedge_diam a q hqa
      have h2 := hedge_diam b q hqb
      have hδ_lt : δ < δ₀ := by have := min_le_left (δ₀ / 2) (ε / 12); linarith
      rw [dist_comm] at h1
      linarith [dist_triangle (Γ (ang a)) q (Γ (ang b))]
    have hdist_c : dist (Circle.exp (ang a)) (Circle.exp (ang b)) < (2 / Real.pi) * η := by
      have hbw_ap := hδ₀_bw (a := ⟨Γ (ang a), ⟨Circle.exp (ang a), rfl⟩⟩)
        (b := ⟨Γ (ang b), ⟨Circle.exp (ang b), rfl⟩⟩) hdist_γ
      have ha' : e.symm ⟨Γ (ang a), ⟨Circle.exp (ang a), rfl⟩⟩ = Circle.exp (ang a) :=
        e.symm_apply_apply _
      have hb' : e.symm ⟨Γ (ang b), ⟨Circle.exp (ang b), rfl⟩⟩ = Circle.exp (ang b) :=
        e.symm_apply_apply _
      rwa [ha', hb'] at hbw_ap
    have hang_diff : |ang a - ang b| = 2 * Real.pi * |(a : ℝ) - (b : ℝ)| / (N : ℝ) := by
      have h1 : ang a - ang b = 2 * Real.pi * ((a : ℝ) - (b : ℝ)) / (N : ℝ) := by
        simp only [ang]; ring
      rw [h1, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        abs_of_pos hN_pos]
    have hle_pi : |ang a - ang b| ≤ Real.pi := by
      rw [hang_diff, div_le_iff₀ hN_pos]
      nlinarith [Real.pi_pos]
    have hge := circle_exp_dist_ge (ang a) (ang b) hle_pi
    have hang_lt : |ang a - ang b| < η := by
      have hpos : 0 < 2 / Real.pi := by positivity
      exact lt_of_mul_lt_mul_left (hge.trans_lt hdist_c) hpos.le
    rw [hang_diff, div_lt_iff₀ hN_pos] at hang_lt
    have hab_real : |(a : ℝ) - (b : ℝ)| < η * (N : ℝ) / (2 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      linarith
    have hab_K : |(a : ℝ) - (b : ℝ)| < (K : ℝ) := hab_real.trans_le (Nat.le_ceil _)
    have hcast : ((|a - b| : ℤ) : ℝ) < ((K : ℤ) : ℝ) := by
      simpa [Int.cast_abs, Int.cast_sub] using hab_K
    exact_mod_cast hcast
  have hexists : ∃ M : ℕ, ∃ (w : ℕ → Pt) (idx : ℕ → ℤ), ValidPoly origEdge N K M w idx := by
    refine ⟨N, fun r => Γ (ang r), fun r => (r : ℤ), ⟨by omega, ?_, ?_, ?_, ?_⟩⟩
    · intro r
      have h1 : ang ((r + N : ℕ) : ℤ) = ang (r : ℤ) + 2 * Real.pi := by
        simp only [ang]; push_cast; field_simp [hN_pos.ne']
      simp only [Γ, h1, circle_exp_periodic]
    · intro r; push_cast; ring
    · intro r
      refine ⟨left_mem_segment ℝ _ _, ?_, ?_⟩
      · simpa only [Nat.cast_add, Nat.cast_one] using right_mem_segment ℝ (Γ (ang r)) (Γ (ang (r + 1)))
      · intro heq
        have hc := hγ.injective heq
        have hd : dist (Circle.exp (ang (r : ℤ))) (Circle.exp (ang ((r + 1 : ℕ) : ℤ))) = 0 := by
          rw [hc, dist_self]
        have hdiff : |ang (r : ℤ) - ang ((r + 1 : ℕ) : ℤ)| = 2 * Real.pi / (N : ℝ) := by
          have h1 : ang (r : ℤ) - ang ((r + 1 : ℕ) : ℤ) = -(2 * Real.pi / (N : ℝ)) := by
            simp only [ang]; push_cast; field_simp [hN_pos.ne']; ring
          rw [h1, abs_neg, abs_of_pos (by positivity)]
        have hle_pi : |ang (r : ℤ) - ang ((r + 1 : ℕ) : ℤ)| ≤ Real.pi := by
          rw [hdiff, div_le_iff₀ hN_pos]
          have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
          nlinarith [Real.pi_pos]
        have hge := circle_exp_dist_ge _ _ hle_pi
        rw [hd, hdiff] at hge
        have hpos : 0 < 2 / Real.pi * (2 * Real.pi / (N : ℝ)) := by positivity
        linarith
    · intro r
      have h1 : ((r + 1 : ℕ) : ℤ) - (r : ℤ) = 1 := by push_cast; ring
      rw [h1]
      exact ⟨by omega, by exact_mod_cast (by omega : 1 < K)⟩
  classical
  let M : ℕ := Nat.find hexists
  obtain ⟨w, idx, hVP⟩ := Nat.find_spec hexists
  have hmin : ∀ M' < M, ¬ ∃ (w' : ℕ → Pt) (idx' : ℕ → ℤ), ValidPoly origEdge N K M' w' idx' :=
    fun M' hlt => Nat.find_min hexists hlt
  have hM9 : 9 ≤ M := validPoly_card_ge hVP hNK
  refine ⟨N, M, w, idx, by omega, hM9, hVP.hw_per, hVP.hidx_per,
    fun r => (hVP.hedge r).2.2, fun r => (hVP.hstep r).1,
    fun r => minimal_validPoly_adj hVP hper_orig hconv_orig hNK hinter_close hmin r,
    fun a b hab1 hab2 => minimal_validPoly_disj hVP hper_orig hconv_orig hNK (by omega) hinter_close hmin a b hab1 hab2, ?_⟩
  intro r x hx t ht1 ht2
  have hx_orig : x ∈ origEdge (idx r) :=
    (hconv_orig (idx r)).segment_subset (hVP.hedge r).1 (hVP.hedge r).2.1 hx
  have hd1 : dist x (Γ (ang (idx r))) < δ / 2 := hedge_diam (idx r) x hx_orig
  have hd2 : dist (Γ (ang (idx r))) (γ (Circle.exp t)) < ε / 6 := by
    apply hη₀_fw
    refine (circle_exp_dist_le (ang (idx r)) t).trans_lt ?_
    have hdiff_nn : 0 ≤ t - ang (idx r) := by simp only [ang]; linarith
    have hdiff_le : t - ang (idx r) ≤ ang (idx (r + 1)) - ang (idx r) := by
      simp only [ang]; linarith
    have hstep_le : ang (idx (r + 1)) - ang (idx r) < 2 * η := by
      have h1 : ang (idx (r + 1)) - ang (idx r) =
          2 * Real.pi * ((idx (r + 1) - idx r : ℤ) : ℝ) / (N : ℝ) := by
        simp only [ang]; push_cast; ring
      rw [h1]
      have hltK : ((idx (r + 1) - idx r : ℤ) : ℝ) < (K : ℝ) := by exact_mod_cast (hVP.hstep r).2
      have hmul : 2 * Real.pi * ((idx (r + 1) - idx r : ℤ) : ℝ) / (N : ℝ) <
          2 * Real.pi * (K : ℝ) / (N : ℝ) := by
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hltK (by positivity)) hN_pos
      exact hmul.trans hK_ang
    have habs : |ang (idx r) - t| = t - ang (idx r) := by
      rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
    rw [habs]
    have h2η : 2 * η ≤ η₀ := by
      have := min_le_left (η₀ / 2) (Real.pi / 32)
      linarith
    linarith
  have hδ_ε : δ ≤ ε / 12 := min_le_right _ _
  linarith [dist_triangle x (Γ (ang (idx r))) (γ (Circle.exp t))]

/- =========================================================================
   SECTION 4: Quadratic Bezier C1 Corner-Rounding
   ========================================================================= -/

lemma periodicExt_continuous {a : ℝ} {f : ℝ → Pt} (hf : Continuous f)
    (heq : f (a + 2 * Real.pi) = f a) :
    let F : ℝ → Pt := fun t => f (t - (⌊(t - a) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi))
    Continuous F ∧ (∀ t, F (t + 2 * Real.pi) = F t) ∧
    (∀ t ∈ Set.Icc a (a + 2 * Real.pi), F t = f t) := by
  have hpi2 : 0 < 2 * Real.pi := by positivity
  let F : ℝ → Pt := fun t => f (t - (⌊(t - a) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi))
  have hper : ∀ t, F (t + 2 * Real.pi) = F t := by
    intro t
    simp only [F]
    have hdiv : (t + 2 * Real.pi - a) / (2 * Real.pi) = (t - a) / (2 * Real.pi) + 1 := by
      field_simp [hpi2.ne']; ring
    rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
    congr 1; ring
  have hIco : ∀ t, a ≤ t → t < a + 2 * Real.pi → F t = f t := by
    intro t ht1 ht2
    simp only [F]
    have hfl : ⌊(t - a) / (2 * Real.pi)⌋ = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg (by linarith) hpi2.le, (div_lt_one hpi2).mpr (by linarith)⟩
    rw [hfl]; simp
  have hIcc : ∀ t ∈ Set.Icc a (a + 2 * Real.pi), F t = f t := by
    intro t ⟨ht1, ht2⟩
    rcases lt_or_eq_of_le ht2 with hlt | rfl
    · exact hIco t ht1 hlt
    · rw [hper a, hIco a le_rfl (by linarith), heq]
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro t₀
    let k : ℤ := ⌊(t₀ - a) / (2 * Real.pi)⌋
    let u₀ := t₀ - (k : ℝ) * (2 * Real.pi)
    have hu₀_ge : a ≤ u₀ := by
      have := mul_le_mul_of_nonneg_right (Int.floor_le ((t₀ - a) / (2 * Real.pi))) hpi2.le
      rw [div_mul_cancel₀ _ hpi2.ne'] at this; linarith
    have hu₀_lt : u₀ < a + 2 * Real.pi := by
      have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((t₀ - a) / (2 * Real.pi))) hpi2
      rw [div_mul_cancel₀ _ hpi2.ne'] at this; linarith
    have hF_shift : ∀ t, F (t - (k : ℝ) * (2 * Real.pi)) = F t := by
      intro t
      have hp := Function.Periodic.int_mul hper (-k) t
      simp only [Int.cast_neg, neg_mul] at hp
      simpa [sub_eq_add_neg] using hp
    rcases lt_or_eq_of_le hu₀_ge with hu₀_gt | hu₀_eq
    · -- Interior point of [a, a + 2π): locally F t = f (t - k * 2π)
      have hnhds : ∀ᶠ t in 𝓝 t₀, F t = f (t - (k : ℝ) * (2 * Real.pi)) := by
        have hopen : IsOpen (Set.Ioo (a + (k : ℝ) * (2 * Real.pi)) (a + ((k : ℝ) + 1) * (2 * Real.pi))) :=
          isOpen_Ioo
        have hmem : t₀ ∈ Set.Ioo (a + (k : ℝ) * (2 * Real.pi)) (a + ((k : ℝ) + 1) * (2 * Real.pi)) :=
          ⟨by linarith, by linarith⟩
        filter_upwards [hopen.mem_nhds hmem] with t ht
        rw [← hF_shift t]
        exact hIco (t - (k : ℝ) * (2 * Real.pi)) (by linarith [ht.1]) (by linarith [ht.2])
      exact ContinuousAt.congr (hf.continuousAt.comp ((continuous_id.sub continuous_const).continuousAt))
        (Filter.EventuallyEq.symm hnhds)
    · -- Boundary point u₀ = a: patch left (f (t - (k-1)*2π)) and right (f (t - k*2π))
      have hright : ContinuousWithinAt F (Set.Ici t₀) t₀ := by
        have hnhds : ∀ᶠ t in 𝓝[Set.Ici t₀] t₀, F t = f (t - (k : ℝ) * (2 * Real.pi)) := by
          have hmem : Set.Ico t₀ (t₀ + Real.pi) ∈ 𝓝[Set.Ici t₀] t₀ :=
            Ico_mem_nhdsGE (by linarith [Real.pi_pos])
          filter_upwards [hmem] with t ht
          rw [← hF_shift t]
          exact hIco (t - (k : ℝ) * (2 * Real.pi)) (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
        have hval : F t₀ = f (t₀ - (k : ℝ) * (2 * Real.pi)) := by
          rw [← hF_shift t₀]
          exact hIco (t₀ - (k : ℝ) * (2 * Real.pi)) (by linarith) (by linarith)
        exact ((hf.continuousAt.comp ((continuous_id.sub continuous_const).continuousAt)).continuousWithinAt).congr_of_eventuallyEq
          hnhds hval
      have hleft : ContinuousWithinAt F (Set.Iic t₀) t₀ := by
        have hF_shift' : ∀ t, F (t - ((k : ℝ) - 1) * (2 * Real.pi)) = F t := by
          intro t
          have : t - ((k : ℝ) - 1) * (2 * Real.pi) = (t - (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
          rw [this, hper, hF_shift]
        have hnhds : ∀ᶠ t in 𝓝[Set.Iic t₀] t₀, F t = f (t - ((k : ℝ) - 1) * (2 * Real.pi)) := by
          have hmem : Set.Ioc (t₀ - Real.pi) t₀ ∈ 𝓝[Set.Iic t₀] t₀ :=
            Ioc_mem_nhdsLE (by linarith [Real.pi_pos])
          filter_upwards [hmem] with t ht
          rw [← hF_shift' t]
          exact hIcc (t - ((k : ℝ) - 1) * (2 * Real.pi)) ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
        have hval : F t₀ = f (t₀ - ((k : ℝ) - 1) * (2 * Real.pi)) := by
          rw [← hF_shift' t₀]
          exact hIcc _ ⟨by linarith [Real.pi_pos], by linarith⟩
        exact ((hf.continuousAt.comp ((continuous_id.sub continuous_const).continuousAt)).continuousWithinAt).congr_of_eventuallyEq
          hnhds hval
      exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
  exact ⟨hcont, hper, hIcc⟩

lemma corner_no_backtrack {u v z : Pt} (huv : u ≠ v) (hvz : v ≠ z)
    (hadj : (segment ℝ u v) ∩ (segment ℝ v z) = {v})
    {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    a • (L₁⁻¹ • (v - u)) + b • (L₂⁻¹ • (z - v)) ≠ 0 := by
  intro hzero
  have hv1 : L₁⁻¹ • (v - u) ≠ 0 := by
    intro h
    have := smul_eq_zero.mp h
    rcases this with h1 | h2
    · exact (inv_ne_zero hL₁.ne') h1
    · exact huv (sub_eq_zero.mp h2).symm
  have hv2 : L₂⁻¹ • (z - v) ≠ 0 := by
    intro h
    have := smul_eq_zero.mp h
    rcases this with h1 | h2
    · exact (inv_ne_zero hL₂.ne') h1
    · exact hvz (sub_eq_zero.mp h2).symm
  have ha_pos : 0 < a := by
    rcases eq_or_lt_of_le ha with rfl | h
    · simp only [zero_smul, zero_add] at hzero
      rcases smul_eq_zero.mp hzero with rfl | hv2'
      · linarith
      · exact False.elim (hv2 hv2')
    · exact h
  have hb_pos : 0 < b := by
    rcases eq_or_lt_of_le hb with rfl | h
    · simp only [zero_smul, add_zero] at hzero
      rcases smul_eq_zero.mp hzero with rfl | hv1'
      · linarith
      · exact False.elim (hv1 hv1')
    · exact h
  let c : ℝ := (a * L₂) / (b * L₁)
  have hc_pos : 0 < c := by positivity
  have hrel : z - v = (-c) • (v - u) := by
    have h1 : (b * L₂⁻¹) • (z - v) = (-(a * L₁⁻¹)) • (v - u) := by
      have h' : (a * L₁⁻¹) • (v - u) + (b * L₂⁻¹) • (z - v) = 0 := by
        simpa [smul_smul] using hzero
      calc
        (b * L₂⁻¹) • (z - v) = -((a * L₁⁻¹) • (v - u)) := eq_neg_of_add_eq_zero_right h'
        _ = (-(a * L₁⁻¹)) • (v - u) := by rw [neg_smul]
    have hinv : (b * L₂⁻¹)⁻¹ * (b * L₂⁻¹) = 1 := inv_mul_cancel₀ (by positivity)
    have hmul := congrArg ((b * L₂⁻¹)⁻¹ • ·) h1
    rw [smul_smul, smul_smul, hinv, one_smul] at hmul
    rw [hmul]
    congr 1
    simp only [c]
    field_simp [hL₁.ne', hL₂.ne', hb_pos.ne']
  let t : ℝ := min (1 / 2) (1 / (2 * c))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_le : t ≤ 1 / 2 := min_le_left _ _
  have hct_le : c * t ≤ 1 / 2 := by
    have h1 : t ≤ 1 / (2 * c) := min_le_right _ _
    have h2 : c * t ≤ c * (1 / (2 * c)) := mul_le_mul_of_nonneg_left h1 hc_pos.le
    have h3 : c * (1 / (2 * c)) = 1 / 2 := by field_simp [hc_pos.ne']
    linarith
  let q : Pt := v + t • (z - v)
  have hq_ne : q ≠ v := by
    intro h
    have ht0 : t • (z - v) = 0 := by
      have h1 : q - v = 0 := by rw [h, sub_self]
      simpa [q] using h1
    rcases smul_eq_zero.mp ht0 with ht' | hzv
    · linarith
    · exact hvz (sub_eq_zero.mp hzv).symm
  have hq1 : q ∈ segment ℝ u v := by
    rw [segment_eq_image]
    refine ⟨1 - c * t, ⟨by linarith, by nlinarith⟩, ?_⟩
    simp only [q, hrel]
    module
  have hq2 : q ∈ segment ℝ v z := by
    rw [segment_eq_image]
    refine ⟨t, ⟨ht_pos.le, by linarith⟩, ?_⟩
    simp only [q]
    module
  have hmem : q ∈ ({v} : Set Pt) := hadj ▸ ⟨hq1, hq2⟩
  exact hq_ne (Set.mem_singleton_iff.mp hmem)

lemma corner_bezier_injective {u v : Pt} (hno : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → a • u + b • v ≠ 0)
    {s₁ s₂ : ℝ} (hs₁0 : 0 ≤ s₁) (hs₁1 : s₁ ≤ 1) (hs₂0 : 0 ≤ s₂) (hs₂1 : s₂ ≤ 1)
    (heq : (-((1 - s₁) ^ 2) • u + (s₁ ^ 2) • v) = (-((1 - s₂) ^ 2) • u + (s₂ ^ 2) • v)) :
    s₁ = s₂ := by
  by_contra hne
  wlog hlt : s₁ < s₂ generalizing s₁ s₂
  · exact this hs₂0 hs₂1 hs₁0 hs₁1 heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hdiff : ((s₂ - s₁) * (2 - s₁ - s₂)) • u + ((s₂ - s₁) * (s₁ + s₂)) • v = 0 := by
    have hsub : (-((1 - s₂) ^ 2) • u + (s₂ ^ 2) • v) - (-((1 - s₁) ^ 2) • u + (s₁ ^ 2) • v) = 0 := by
      rw [heq, sub_self]
    have hcalc : ((s₂ - s₁) * (2 - s₁ - s₂)) • u + ((s₂ - s₁) * (s₁ + s₂)) • v =
        (-((1 - s₂) ^ 2) • u + (s₂ ^ 2) • v) - (-((1 - s₁) ^ 2) • u + (s₁ ^ 2) • v) := by
      have h1 : (s₂ - s₁) * (2 - s₁ - s₂) = -((1 - s₂) ^ 2) - (-((1 - s₁) ^ 2)) := by ring
      have h2 : (s₂ - s₁) * (s₁ + s₂) = s₂ ^ 2 - s₁ ^ 2 := by ring
      rw [h1, h2]; module
    rw [hcalc, hsub]
  exact hno ((s₂ - s₁) * (2 - s₁ - s₂)) ((s₂ - s₁) * (s₁ + s₂))
    (mul_nonneg (by linarith) (by linarith))
    (mul_nonneg (by linarith) (by linarith))
    (by nlinarith) hdiff

lemma corner_vs_straight_disj {u v : Pt} (hno : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → a • u + b • v ≠ 0)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {c : ℝ} (hc : 1 ≤ c) :
    (-((1 - s) ^ 2) • u + (s ^ 2) • v ≠ (-c) • u ∨ (s = 0 ∧ c = 1)) ∧
    (-((1 - s) ^ 2) • u + (s ^ 2) • v ≠ c • v ∨ (s = 1 ∧ c = 1)) := by
  constructor
  · by_cases hsc : s = 0 ∧ c = 1
    · exact Or.inr hsc
    · left
      intro heq
      have h0 : (c - (1 - s) ^ 2) • u + (s ^ 2) • v = 0 := by
        have hsub : (-((1 - s) ^ 2) • u + (s ^ 2) • v) - ((-c) • u) = 0 := by rw [heq, sub_self]
        calc
          (c - (1 - s) ^ 2) • u + (s ^ 2) • v = (-((1 - s) ^ 2) • u + (s ^ 2) • v) - ((-c) • u) := by
            module
          _ = 0 := hsub
      have ha : 0 ≤ c - (1 - s) ^ 2 := by nlinarith
      have hb : 0 ≤ s ^ 2 := sq_nonneg s
      have hab : 0 < (c - (1 - s) ^ 2) + s ^ 2 := by
        by_contra hle
        push Not at hle
        have hs0' : s = 0 := by nlinarith
        have hc1' : c = 1 := by nlinarith
        exact hsc ⟨hs0', hc1'⟩
      exact hno _ _ ha hb hab h0
  · by_cases hsc : s = 1 ∧ c = 1
    · exact Or.inr hsc
    · left
      intro heq
      have h0 : ((1 - s) ^ 2) • u + (c - s ^ 2) • v = 0 := by
        have hsub : (c • v) - (-((1 - s) ^ 2) • u + (s ^ 2) • v) = 0 := by rw [heq, sub_self]
        calc
          ((1 - s) ^ 2) • u + (c - s ^ 2) • v = (c • v) - (-((1 - s) ^ 2) • u + (s ^ 2) • v) := by
            module
          _ = 0 := hsub
      have ha : 0 ≤ (1 - s) ^ 2 := sq_nonneg _
      have hb : 0 ≤ c - s ^ 2 := by nlinarith
      have hab : 0 < (1 - s) ^ 2 + (c - s ^ 2) := by
        by_contra hle
        push Not at hle
        have hs1' : s = 1 := by nlinarith
        have hc1' : c = 1 := by nlinarith
        exact hsc ⟨hs1', hc1'⟩
      exact hno _ _ ha hb hab h0

noncomputable def smoothRamp (a ρ t : ℝ) : ℝ :=
  max 0 (min 1 ((t - (a - ρ)) / (2 * ρ)))

lemma smoothRamp_continuous (a ρ : ℝ) : Continuous (smoothRamp a ρ) := by
  unfold smoothRamp; fun_prop

lemma smoothRamp_of_le (a ρ t : ℝ) (hρ : 0 < ρ) (ht : t ≤ a - ρ) : smoothRamp a ρ t = 0 := by
  unfold smoothRamp
  have h1 : (t - (a - ρ)) / (2 * ρ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [min_eq_right (by linarith), max_eq_left h1]

lemma smoothRamp_of_ge (a ρ t : ℝ) (hρ : 0 < ρ) (ht : a + ρ ≤ t) : smoothRamp a ρ t = 1 := by
  unfold smoothRamp
  have h1 : 1 ≤ (t - (a - ρ)) / (2 * ρ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ρ)]; linarith
  rw [min_eq_left h1, max_eq_right (by norm_num)]

lemma smoothRamp_of_mem (a ρ t : ℝ) (hρ : 0 < ρ) (ht1 : a - ρ ≤ t) (ht2 : t ≤ a + ρ) :
    smoothRamp a ρ t = (t - (a - ρ)) / (2 * ρ) := by
  unfold smoothRamp
  have h0 : 0 ≤ (t - (a - ρ)) / (2 * ρ) := div_nonneg (by linarith) (by positivity)
  have h1 : (t - (a - ρ)) / (2 * ρ) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < 2 * ρ)]; linarith
  rw [min_eq_right h1, max_eq_right h0]

lemma dist_pt_to_segment_pos {p a b : Pt} (hnot : p ∉ segment ℝ a b) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ segment ℝ a b, d ≤ dist p x := by
  have hcomp : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hne : (segment ℝ a b).Nonempty := ⟨a, left_mem_segment ℝ a b⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn hne (continuous_const.dist continuous_id).continuousOn
  have hd : 0 < dist p x₀ := dist_pos.mpr (fun h => hnot (h ▸ hx₀))
  exact ⟨dist p x₀, hd, fun x hx => hmin hx⟩

structure SimplePolyData (N M : ℕ) (w : ℕ → Pt) (idx : ℕ → ℤ) : Prop where
  hNpos : 0 < N
  hM9 : 9 ≤ M
  hw_per : ∀ r, w (r + M) = w r
  hidx_per : ∀ r, idx (r + M) = idx r + (N : ℤ)
  hw_ne : ∀ r, w r ≠ w (r + 1)
  hstep_pos : ∀ r, 0 < idx (r + 1) - idx r
  hadj : ∀ r, (segment ℝ (w r) (w (r + 1))) ∩ (segment ℝ (w (r + 1)) (w (r + 2))) = {w (r + 1)}
  hdisj : ∀ a b, a + 2 ≤ b → b ≤ a + M - 2 →
    (segment ℝ (w a) (w (a + 1))) ∩ (segment ℝ (w b) (w (b + 1))) = ∅

lemma poly_vertex_not_on_noninc_edge {N M : ℕ} {w : ℕ → Pt} {idx : ℕ → ℤ}
    (hP : SimplePolyData N M w idx) (r s : Fin M)
    (h1 : s.val ≠ r.val) (h2 : (s.val + 1) % M ≠ r.val) :
    w r.val ∉ segment ℝ (w s.val) (w (s.val + 1)) := by
  have hM9 := hP.hM9
  intro hmem
  by_cases hlt : r.val < s.val
  · by_cases hgap1 : r.val + 1 = s.val
    · have hmem' : w r.val ∈ segment ℝ (w (r.val + 1)) (w (r.val + 2)) := by
        rw [hgap1, show r.val + 2 = s.val + 1 by omega]; exact hmem
      have hinter : w r.val ∈ (segment ℝ (w r.val) (w (r.val + 1))) ∩
          (segment ℝ (w (r.val + 1)) (w (r.val + 2))) := ⟨left_mem_segment ℝ _ _, hmem'⟩
      rw [hP.hadj r.val] at hinter
      exact hP.hw_ne r.val (Set.mem_singleton_iff.mp hinter)
    · have hE := hP.hdisj r.val s.val (by omega) (by
        have : s.val ≠ M - 1 ∨ r.val ≠ 0 := by
          by_contra hcon; push Not at hcon
          have : (s.val + 1) % M = r.val := by rw [hcon.1, hcon.2, show M - 1 + 1 = M by omega, Nat.mod_self]
          exact h2 this
        omega)
      have hinter : w r.val ∈ (segment ℝ (w r.val) (w (r.val + 1))) ∩
          (segment ℝ (w s.val) (w (s.val + 1))) := ⟨left_mem_segment ℝ _ _, hmem⟩
      rw [hE] at hinter; exact hinter
  · push Not at hlt
    have hs_lt : s.val < r.val := lt_of_le_of_ne hlt h1
    have hgap1 : s.val + 1 ≠ r.val := fun heq => h2 (by rw [heq, Nat.mod_eq_of_lt r.isLt])
    have hE := hP.hdisj s.val r.val (by omega) (by
      by_cases hwrap : r.val = M - 1 ∧ s.val = 0
      · exfalso
        have hmem' : w (M - 1) ∈ segment ℝ (w 0) (w 1) := by
          have hr_eq := hwrap.1; have hs_eq := hwrap.2
          rw [hr_eq, hs_eq] at hmem; exact hmem
        have hinter : w (M - 1) ∈ (segment ℝ (w (M - 1)) (w M)) ∩ (segment ℝ (w M) (w (M + 1))) := by
          refine ⟨left_mem_segment ℝ _ _, ?_⟩
          rw [show w M = w 0 from by simpa using hP.hw_per 0,
            show w (M + 1) = w 1 from by simpa [Nat.add_comm] using hP.hw_per 1]
          exact hmem'
        have h1' := hP.hadj (M - 1)
        rw [show M - 1 + 1 = M by omega, show M - 1 + 2 = M + 1 by omega] at h1'
        rw [h1'] at hinter
        have hw_eq : w (M - 1) = w M := Set.mem_singleton_iff.mp hinter
        have hne := hP.hw_ne (M - 1); rw [show M - 1 + 1 = M by omega] at hne
        exact hne hw_eq
      · omega)
    have hinter : w r.val ∈ (segment ℝ (w s.val) (w (s.val + 1))) ∩
        (segment ℝ (w r.val) (w (r.val + 1))) := ⟨hmem, left_mem_segment ℝ _ _⟩
    rw [hE] at hinter; exact hinter

lemma poly_vertices_distinct {N M : ℕ} {w : ℕ → Pt} {idx : ℕ → ℤ}
    (hP : SimplePolyData N M w idx) (r r' : Fin M) (hne : r ≠ r') :
    w r.val ≠ w r'.val := by
  have hM9 := hP.hM9
  intro heq
  have hne_val : r.val ≠ r'.val := fun hv => hne (Fin.ext hv)
  wlog hlt : r.val < r'.val generalizing r r'
  · exact this r' r (Ne.symm hne) heq.symm (Ne.symm hne_val)
      (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne_val))
  by_cases h1 : r.val + 1 = r'.val
  · exact hP.hw_ne r.val (h1 ▸ heq)
  · by_cases hwrap : r.val = 0 ∧ r'.val = M - 1
    · have heq' : w (M - 1) = w M := by
        rw [show w M = w 0 from by simpa using hP.hw_per 0, ← hwrap.1, ← hwrap.2, heq]
      have hne' := hP.hw_ne (M - 1); rw [show M - 1 + 1 = M by omega] at hne'
      exact hne' heq'
    · have hE := hP.hdisj r.val r'.val (by omega) (by omega)
      have hinter : w r.val ∈ (segment ℝ (w r.val) (w (r.val + 1))) ∩
          (segment ℝ (w r'.val) (w (r'.val + 1))) :=
        ⟨left_mem_segment ℝ _ _, heq ▸ left_mem_segment ℝ _ _⟩
      rw [hE] at hinter; exact hinter

lemma poly_min_L {N M : ℕ} {w : ℕ → Pt} {idx : ℕ → ℤ} (hP : SimplePolyData N M w idx) :
    ∃ L_min : ℝ, 0 < L_min ∧ ∀ r, L_min ≤
      2 * Real.pi * (idx (r + 1) : ℝ) / (N : ℝ) - 2 * Real.pi * (idx r : ℝ) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hP.hNpos
  have hMpos : 0 < M := by have := hP.hM9; omega
  let ang : ℕ → ℝ := fun r => 2 * Real.pi * (idx r : ℝ) / (N : ℝ)
  have hang_per : ∀ r, ang (r + M) = ang r + 2 * Real.pi := by
    intro r; simp only [ang, hP.hidx_per]; push_cast; field_simp [hN_pos.ne']
  let L : ℕ → ℝ := fun r => ang (r + 1) - ang r
  have hL_pos : ∀ r, 0 < L r := by
    intro r
    have h1 : ang (r + 1) - ang r = 2 * Real.pi * ((idx (r + 1) - idx r : ℤ) : ℝ) / (N : ℝ) := by
      simp only [ang]; push_cast; ring
    rw [show L r = ang (r + 1) - ang r from rfl, h1]
    have hst : (0 : ℝ) < ((idx (r + 1) - idx r : ℤ) : ℝ) := by exact_mod_cast hP.hstep_pos r
    positivity
  have hL_per : ∀ r, L (r + M) = L r := by
    intro r; simp only [L, show r + M + 1 = r + 1 + M by omega, hang_per]; ring
  have hFinM_ne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hMpos⟩, Finset.mem_univ _⟩
  let Lf : Fin M → ℝ := fun r => L r.val
  refine ⟨(Finset.univ : Finset (Fin M)).inf' hFinM_ne Lf, ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]; intro r _; exact hL_pos r.val
  · intro r
    have hrm : r % M < M := Nat.mod_lt r hMpos
    have hLeq : L r = L (r % M) := by
      have hdecomp : r = r % M + (r / M) * M := by linarith [Nat.div_add_mod r M]
      conv_lhs => rw [hdecomp]
      induction (r / M) with
      | zero => simp
      | succ q ih => rw [show r % M + (q + 1) * M = (r % M + q * M) + M by ring, hL_per, ih]
    change (Finset.univ : Finset (Fin M)).inf' hFinM_ne Lf ≤ L r
    rw [hLeq]
    exact Finset.inf'_le Lf (Finset.mem_univ ⟨r % M, hrm⟩)

lemma periodic_nonneg_bound {M : ℕ} (hM : 0 < M) (g : ℕ → ℝ) (hnn : ∀ r, 0 ≤ g r)
    (hg : ∀ r, g (r + M) = g r) : ∃ B : ℝ, 0 < B ∧ ∀ r, g r ≤ B := by
  refine ⟨1 + ∑ i : Fin M, g i.val, ?_, fun r => ?_⟩
  · have hsum : 0 ≤ ∑ i : Fin M, g i.val := Finset.sum_nonneg fun i _ => hnn i.val
    linarith
  · have hrm : r % M < M := Nat.mod_lt r hM
    have hgeq : g r = g (r % M) := by
      have hdecomp : r = r % M + (r / M) * M := by linarith [Nat.div_add_mod r M]
      conv_lhs => rw [hdecomp]
      induction (r / M) with
      | zero => simp
      | succ q ih => rw [show r % M + (q + 1) * M = (r % M + q * M) + M by ring, hg, ih]
    rw [hgeq]
    have hle : g (r % M) ≤ ∑ i : Fin M, g i.val :=
      Finset.single_le_sum (f := fun i : Fin M => g i.val) (fun i _ => hnn i.val)
        (Finset.mem_univ ⟨r % M, hrm⟩)
    linarith

lemma poly_max_V {N M : ℕ} {w : ℕ → Pt} {idx : ℕ → ℤ} (hP : SimplePolyData N M w idx) :
    ∃ V_max : ℝ, 0 < V_max ∧ ∀ r,
      ‖(2 * Real.pi * (idx (r + 1) : ℝ) / (N : ℝ) - 2 * Real.pi * (idx r : ℝ) / (N : ℝ))⁻¹ •
        (w (r + 1) - w r)‖ ≤ V_max := by
  have hMpos : 0 < M := by have := hP.hM9; omega
  refine periodic_nonneg_bound hMpos _ (fun _ => norm_nonneg _) fun r => ?_
  have hidx1 : (idx (r + M + 1) : ℝ) = (idx (r + 1) : ℝ) + (N : ℝ) := by
    rw [show r + M + 1 = r + 1 + M by omega, hP.hidx_per]; push_cast; ring
  have hidx0 : (idx (r + M) : ℝ) = (idx r : ℝ) + (N : ℝ) := by
    rw [hP.hidx_per]; push_cast; ring
  have hL : 2 * Real.pi * (idx (r + M + 1) : ℝ) / (N : ℝ) - 2 * Real.pi * (idx (r + M) : ℝ) / (N : ℝ) =
      2 * Real.pi * (idx (r + 1) : ℝ) / (N : ℝ) - 2 * Real.pi * (idx r : ℝ) / (N : ℝ) := by
    rw [hidx1, hidx0]; ring
  rw [hL, show r + M + 1 = r + 1 + M by omega, hP.hw_per, hP.hw_per]

lemma poly_min_sep {N M : ℕ} {w : ℕ → Pt} {idx : ℕ → ℤ} (hP : SimplePolyData N M w idx) :
    let ang : ℕ → ℝ := fun r => 2 * Real.pi * (idx r : ℝ) / (N : ℝ)
    let L : ℕ → ℝ := fun r => ang (r + 1) - ang r
    let v : ℕ → Pt := fun r => (L r)⁻¹ • (w (r + 1) - w r)
    ∃ (L_min V_max d_sep : ℝ), 0 < L_min ∧ 0 < V_max ∧ 0 < d_sep ∧
      (∀ r, L_min ≤ L r) ∧
      (∀ r, ‖v r‖ ≤ V_max) ∧
      (∀ (r s : Fin M), s.val ≠ r.val → (s.val + 1) % M ≠ r.val →
        ∀ x ∈ segment ℝ (w s.val) (w (s.val + 1)), d_sep ≤ dist (w r.val) x) ∧
      (∀ (r r' : Fin M), r ≠ r' → d_sep ≤ dist (w r.val) (w r'.val)) := by
  dsimp only
  obtain ⟨L_min, hL_min_pos, hL_ge⟩ := poly_min_L hP
  obtain ⟨V_max, hV_max_pos, hv_le⟩ := poly_max_V hP
  have hMpos : 0 < M := by have := hP.hM9; omega
  have hnoninc_dist : ∀ (r s : Fin M), s.val ≠ r.val → (s.val + 1) % M ≠ r.val →
      ∃ d : ℝ, 0 < d ∧ ∀ x ∈ segment ℝ (w s.val) (w (s.val + 1)), d ≤ dist (w r.val) x :=
    fun r s h1 h2 => dist_pt_to_segment_pos (poly_vertex_not_on_noninc_edge hP r s h1 h2)
  classical
  let d_pair : Fin M × Fin M → ℝ := fun p =>
    if h : p.2.val ≠ p.1.val ∧ (p.2.val + 1) % M ≠ p.1.val then
      Classical.choose (hnoninc_dist p.1 p.2 h.1 h.2)
    else 1
  have hd_pair_pos : ∀ p : Fin M × Fin M, 0 < d_pair p := by
    intro p; simp only [d_pair]; split_ifs with h
    · exact (Classical.choose_spec (hnoninc_dist p.1 p.2 h.1 h.2)).1
    · norm_num
  let d_vert : Fin M × Fin M → ℝ := fun p =>
    if p.1 ≠ p.2 then dist (w p.1.val) (w p.2.val) else 1
  have hd_vert_pos : ∀ p : Fin M × Fin M, 0 < d_vert p := by
    intro p; simp only [d_vert]; split_ifs with h
    · exact dist_pos.mpr (poly_vertices_distinct hP p.1 p.2 h)
    · norm_num
  have hFinM2_ne : (Finset.univ : Finset (Fin M × Fin M)).Nonempty :=
    ⟨(⟨0, hMpos⟩, ⟨0, hMpos⟩), Finset.mem_univ _⟩
  let d1 := (Finset.univ : Finset (Fin M × Fin M)).inf' hFinM2_ne d_pair
  let d2 := (Finset.univ : Finset (Fin M × Fin M)).inf' hFinM2_ne d_vert
  have hd1 : 0 < d1 := by rw [Finset.lt_inf'_iff]; intro p _; exact hd_pair_pos p
  have hd2 : 0 < d2 := by rw [Finset.lt_inf'_iff]; intro p _; exact hd_vert_pos p
  refine ⟨L_min, V_max, min d1 d2, hL_min_pos, hV_max_pos, lt_min hd1 hd2, hL_ge, hv_le, ?_, ?_⟩
  · intro r s h1 h2 x hx
    have hle : min d1 d2 ≤ d_pair (r, s) :=
      (min_le_left _ _).trans (Finset.inf'_le d_pair (Finset.mem_univ (r, s)))
    have hd_eq : d_pair (r, s) = Classical.choose (hnoninc_dist r s h1 h2) := by
      have h12 : s.val ≠ r.val ∧ (s.val + 1) % M ≠ r.val := ⟨h1, h2⟩
      simp only [d_pair, dif_pos h12]
    exact hle.trans (hd_eq ▸ (Classical.choose_spec (hnoninc_dist r s h1 h2)).2 x hx)
  · intro r r' hne
    have hle : min d1 d2 ≤ d_vert (r, r') :=
      (min_le_right _ _).trans (Finset.inf'_le d_vert (Finset.mem_univ (r, r')))
    have hd_eq : d_vert (r, r') = dist (w r.val) (w r'.val) := by
      simp only [d_vert, if_pos hne]
    exact hle.trans hd_eq.le

lemma smooth_poly_build {N M : ℕ} {w : ℕ → Pt} {idx : ℕ → ℤ} (hP : SimplePolyData N M w idx)
    (ρ : ℝ) (hρ_pos : 0 < ρ)
    (hρ_L : ∀ r, 3 * ρ < 2 * Real.pi * (idx (r + 1) : ℝ) / (N : ℝ) - 2 * Real.pi * (idx r : ℝ) / (N : ℝ)) :
    let ang : ℕ → ℝ := fun r => 2 * Real.pi * (idx r : ℝ) / (N : ℝ)
    let L : ℕ → ℝ := fun r => ang (r + 1) - ang r
    let v : ℕ → Pt := fun r => (L r)⁻¹ • (w (r + 1) - w r)
    let vprev : ℕ → Pt := fun r => v (r + M - 1)
    ∃ g gp : ℝ → Pt,
      Continuous gp ∧
      (∀ t, g (t + 2 * Real.pi) = g t) ∧
      (∀ t, gp (t + 2 * Real.pi) = gp t) ∧
      (∀ t, HasDerivAt g (gp t) t) ∧
      (∀ r < M, ∀ t ∈ Set.Icc (ang r - ρ) (ang r + ρ),
        gp t = (1 - (t - (ang r - ρ)) / (2 * ρ)) • vprev r + ((t - (ang r - ρ)) / (2 * ρ)) • v r) ∧
      (∀ r < M, ∀ t ∈ Set.Icc (ang r + ρ) (ang (r + 1) - ρ), gp t = v r) ∧
      (∀ r < M, ∀ t ∈ Set.Icc (ang r - ρ) (ang r + ρ),
        g t = w r - ((1 - (t - (ang r - ρ)) / (2 * ρ)) ^ 2 * ρ) • vprev r +
              (((t - (ang r - ρ)) / (2 * ρ)) ^ 2 * ρ) • v r) ∧
      (∀ r < M, ∀ t ∈ Set.Icc (ang r + ρ) (ang (r + 1) - ρ),
        g t = w r + (t - ang r) • v r) := by
  dsimp only
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hP.hNpos
  have hM9 := hP.hM9
  let ang : ℕ → ℝ := fun r => 2 * Real.pi * (idx r : ℝ) / (N : ℝ)
  have hang_per : ∀ r, ang (r + M) = ang r + 2 * Real.pi := by
    intro r; simp only [ang, hP.hidx_per]; push_cast; field_simp [hN_pos.ne']
  have hang_mono : StrictMono ang := by
    have hm : StrictMono idx := strictMono_nat_of_lt_succ fun i => by linarith [hP.hstep_pos i]
    intro i j hij; simp only [ang]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast hm hij) (by positivity)) hN_pos
  let L : ℕ → ℝ := fun r => ang (r + 1) - ang r
  have hL_pos : ∀ r, 0 < L r := fun r => by have := hρ_L r; simp only [L, ang]; linarith
  have hL_per : ∀ r, L (r + M) = L r := by
    intro r; simp only [L, show r + M + 1 = r + 1 + M by omega, hang_per]; ring
  let v : ℕ → Pt := fun r => (L r)⁻¹ • (w (r + 1) - w r)
  have hv_per : ∀ r, v (r + M) = v r := by
    intro r; simp only [v, hL_per, show r + M + 1 = r + 1 + M by omega, hP.hw_per]
  let vprev : ℕ → Pt := fun r => v (r + M - 1)
  have hvprev_succ : ∀ r, vprev (r + 1) = v r := by
    intro r; simp only [vprev, show r + 1 + M - 1 = r + M by omega, hv_per]
  let gp₀ : ℝ → Pt := fun t =>
    vprev 0 + ∑ r ∈ Finset.range M, smoothRamp (ang r) ρ t • (v r - vprev r)
  have hgp₀_cont : Continuous gp₀ := by
    unfold gp₀
    refine continuous_const.add (continuous_finsetSum _ fun r _ => ?_)
    exact (smoothRamp_continuous (ang r) ρ).smul continuous_const
  have htele : ∀ k : ℕ, vprev 0 + ∑ j ∈ Finset.range k, (v j - vprev j) = vprev k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ← add_assoc, ih, hvprev_succ]; abel
  have hgp₀_end : gp₀ (ang 0 - ρ + 2 * Real.pi) = gp₀ (ang 0 - ρ) := by
    have haM : ang 0 - ρ + 2 * Real.pi = ang M - ρ := by
      have := hang_per 0; simp only [zero_add] at this; linarith
    rw [haM]
    have hleft : gp₀ (ang 0 - ρ) = vprev 0 := by
      simp only [gp₀]
      have h0 : ∑ r ∈ Finset.range M, smoothRamp (ang r) ρ (ang 0 - ρ) • (v r - vprev r) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        have hle : ang 0 ≤ ang r := hang_mono.monotone (Nat.zero_le r)
        rw [smoothRamp_of_le (ang r) ρ (ang 0 - ρ) hρ_pos (by linarith), zero_smul]
      rw [h0, add_zero]
    have hright : gp₀ (ang M - ρ) = vprev M := by
      simp only [gp₀]
      have h1 : ∑ r ∈ Finset.range M, smoothRamp (ang r) ρ (ang M - ρ) • (v r - vprev r) =
          ∑ r ∈ Finset.range M, (v r - vprev r) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrM : r < M := Finset.mem_range.mp hr
        have hstep1 : ang (r + 1) ≤ ang M := hang_mono.monotone (by omega)
        have hLr := hρ_L r
        rw [smoothRamp_of_ge (ang r) ρ (ang M - ρ) hρ_pos (by simp only [ang] at hLr ⊢; linarith), one_smul]
      rw [h1, htele M]
    rw [hleft, hright]
    simp only [vprev, show M + M - 1 = (M - 1) + M by omega, zero_add, hv_per]
  let a₀ : ℝ := ang 0 - ρ
  obtain ⟨hgp_cont, hgp_per, hgp_eq⟩ := periodicExt_continuous (a := a₀) hgp₀_cont hgp₀_end
  let gp : ℝ → Pt := fun t => gp₀ (t - (⌊(t - a₀) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi))
  have hgp_corner : ∀ r < M, ∀ t ∈ Set.Icc (ang r - ρ) (ang r + ρ),
      gp t = (1 - (t - (ang r - ρ)) / (2 * ρ)) • vprev r + ((t - (ang r - ρ)) / (2 * ρ)) • v r := by
    intro r hr t ⟨ht1, ht2⟩
    have ht_in : t ∈ Set.Icc a₀ (a₀ + 2 * Real.pi) := by
      have ha1 : ang 0 ≤ ang r := hang_mono.monotone (Nat.zero_le r)
      have ha2 : ang (r + 1) ≤ ang M := hang_mono.monotone (by omega)
      have hLr := hρ_L r
      have haM : a₀ + 2 * Real.pi = ang M - ρ := by
        have := hang_per 0; simp only [zero_add] at this; simp only [a₀]; linarith
      exact ⟨by simp only [a₀]; linarith, by linarith [show ang (r + 1) - ang r > 3 * ρ from hLr]⟩
    change (fun t => gp₀ (t - (⌊(t - a₀) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi))) t = _
    rw [hgp_eq t ht_in]; simp only [gp₀]
    have hsplit : ∑ j ∈ Finset.range M, smoothRamp (ang j) ρ t • (v j - vprev j) =
        (∑ j ∈ Finset.range r, (v j - vprev j)) +
        ((t - (ang r - ρ)) / (2 * ρ)) • (v r - vprev r) := by
      have h1 : Finset.range M = Finset.range r ∪ {r} ∪ Finset.Ico (r + 1) M := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
      have hd1 : Disjoint (Finset.range r) ({r} : Finset ℕ) := by simp [Finset.disjoint_singleton_right]
      have hd2 : Disjoint (Finset.range r ∪ {r}) (Finset.Ico (r + 1) M) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico] at hj1 hj2; omega
      rw [h1, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
      have hlt_sum : ∑ j ∈ Finset.range r, smoothRamp (ang j) ρ t • (v j - vprev j) =
          ∑ j ∈ Finset.range r, (v j - vprev j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hle : ang (j + 1) ≤ ang r := hang_mono.monotone (by have := Finset.mem_range.mp hj; omega)
        have hLj := hρ_L j
        rw [smoothRamp_of_ge (ang j) ρ t hρ_pos (by simp only [ang] at hLj ⊢; linarith), one_smul]
      have hgt_sum : ∑ j ∈ Finset.Ico (r + 1) M, smoothRamp (ang j) ρ t • (v j - vprev j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hle : ang (r + 1) ≤ ang j := hang_mono.monotone (Finset.mem_Ico.mp hj).1
        have hLr := hρ_L r
        rw [smoothRamp_of_le (ang j) ρ t hρ_pos (by simp only [ang] at hLr ⊢; linarith), zero_smul]
      rw [hlt_sum, hgt_sum, add_zero, smoothRamp_of_mem (ang r) ρ t hρ_pos ht1 ht2]
    rw [hsplit, ← add_assoc, htele r]; module
  have hgp_straight : ∀ r < M, ∀ t ∈ Set.Icc (ang r + ρ) (ang (r + 1) - ρ), gp t = v r := by
    intro r hr t ⟨ht1, ht2⟩
    have ht_in : t ∈ Set.Icc a₀ (a₀ + 2 * Real.pi) := by
      have ha1 : ang 0 ≤ ang r := hang_mono.monotone (Nat.zero_le r)
      have ha2 : ang (r + 1) ≤ ang M := hang_mono.monotone (by omega)
      have haM : a₀ + 2 * Real.pi = ang M - ρ := by
        have := hang_per 0; simp only [zero_add] at this; simp only [a₀]; linarith
      exact ⟨by simp only [a₀]; linarith, by linarith⟩
    change (fun t => gp₀ (t - (⌊(t - a₀) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi))) t = _
    rw [hgp_eq t ht_in]; simp only [gp₀]
    have hsplit : ∑ j ∈ Finset.range M, smoothRamp (ang j) ρ t • (v j - vprev j) =
        ∑ j ∈ Finset.range (r + 1), (v j - vprev j) := by
      have h1 : Finset.range M = Finset.range (r + 1) ∪ Finset.Ico (r + 1) M := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd : Disjoint (Finset.range (r + 1)) (Finset.Ico (r + 1) M) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
      rw [h1, Finset.sum_union hd]
      have hle_sum : ∑ j ∈ Finset.range (r + 1), smoothRamp (ang j) ρ t • (v j - vprev j) =
          ∑ j ∈ Finset.range (r + 1), (v j - vprev j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hle : ang j ≤ ang r := hang_mono.monotone (by have := Finset.mem_range.mp hj; omega)
        rw [smoothRamp_of_ge (ang j) ρ t hρ_pos (by linarith), one_smul]
      have hgt_sum : ∑ j ∈ Finset.Ico (r + 1) M, smoothRamp (ang j) ρ t • (v j - vprev j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hle : ang (r + 1) ≤ ang j := hang_mono.monotone (Finset.mem_Ico.mp hj).1
        rw [smoothRamp_of_le (ang j) ρ t hρ_pos (by linarith), zero_smul]
      rw [hle_sum, hgt_sum, add_zero]
    rw [hsplit, htele (r + 1), hvprev_succ r]
  let g : ℝ → Pt := fun t => (w 0 - ρ • vprev 0) + ∫ u in a₀..t, gp u
  have hg_deriv : ∀ t, HasDerivAt g (gp t) t := by
    intro t
    have h1 : HasDerivAt (fun x => ∫ u in a₀..x, gp u) (gp t) t :=
      intervalIntegral.integral_hasDerivAt_right (hgp_cont.intervalIntegrable a₀ t)
        (hgp_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hgp_cont.continuousAt
    have htot := (hasDerivAt_const t (w 0 - ρ • vprev 0)).add h1
    rw [zero_add] at htot
    exact htot
  have hcorner_prim : ∀ (r : ℕ) (u : ℝ),
      HasDerivAt (fun x =>
        (-(1 - (x - (ang r - ρ)) / (2 * ρ)) ^ 2 * ρ) • vprev r +
        (((x - (ang r - ρ)) / (2 * ρ)) ^ 2 * ρ) • v r)
        ((1 - (u - (ang r - ρ)) / (2 * ρ)) • vprev r +
         ((u - (ang r - ρ)) / (2 * ρ)) • v r) u := by
    intro r u
    have hs : HasDerivAt (fun x => (x - (ang r - ρ)) / (2 * ρ)) (1 / (2 * ρ)) u := by
      simpa using ((hasDerivAt_id u).sub_const (ang r - ρ)).div_const (2 * ρ)
    have h1 : HasDerivAt (fun x => -(1 - (x - (ang r - ρ)) / (2 * ρ)) ^ 2 * ρ)
        (1 - (u - (ang r - ρ)) / (2 * ρ)) u := by
      have ha : HasDerivAt (fun x => 1 - (x - (ang r - ρ)) / (2 * ρ)) (-(1 / (2 * ρ))) u := by
        have hsub : HasDerivAt (fun x => 1 - (x - (ang r - ρ)) / (2 * ρ)) (0 - 1 / (2 * ρ)) u :=
          (hasDerivAt_const u (1 : ℝ)).sub hs
        rwa [zero_sub] at hsub
      refine ((ha.pow 2).neg.mul_const ρ).congr_deriv ?_
      generalize (u - (ang r - ρ)) / (2 * ρ) = s
      simp only [Nat.reduceSub, pow_one]
      field_simp [hρ_pos.ne']
      push_cast; ring
    have h2 : HasDerivAt (fun x => ((x - (ang r - ρ)) / (2 * ρ)) ^ 2 * ρ)
        ((u - (ang r - ρ)) / (2 * ρ)) u := by
      refine ((hs.pow 2).mul_const ρ).congr_deriv ?_
      generalize (u - (ang r - ρ)) / (2 * ρ) = s
      simp only [Nat.reduceSub, pow_one]
      field_simp [hρ_pos.ne']
      push_cast; ring
    exact (h1.smul_const (vprev r)).add (h2.smul_const (v r))
  have hg_junc : ∀ r ≤ M, g (ang r - ρ) = w r - ρ • vprev r := by
    intro r hr; induction r with
    | zero => simp only [g, a₀, intervalIntegral.integral_same, add_zero]
    | succ r ih =>
      have hrM : r < M := by omega
      have hLr := hρ_L r
      have hint_corner : (∫ u in (ang r - ρ)..(ang r + ρ), gp u) = ρ • vprev r + ρ • v r := by
        have hcongr : (∫ u in (ang r - ρ)..(ang r + ρ), gp u) =
            ∫ u in (ang r - ρ)..(ang r + ρ),
              ((1 - (u - (ang r - ρ)) / (2 * ρ)) • vprev r +
               ((u - (ang r - ρ)) / (2 * ρ)) • v r) :=
          intervalIntegral.integral_congr fun u hu =>
            hgp_corner r hrM u (by rwa [Set.uIcc_of_le (by linarith)] at hu)
        rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hcorner_prim r u)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        have h0 : (ang r - ρ - (ang r - ρ)) / (2 * ρ) = 0 := by simp
        have h1 : (ang r + ρ - (ang r - ρ)) / (2 * ρ) = 1 := by
          rw [show ang r + ρ - (ang r - ρ) = 2 * ρ by ring, div_self (by positivity)]
        rw [h0, h1]; module
      have hint_straight : (∫ u in (ang r + ρ)..(ang (r + 1) - ρ), gp u) = (L r - 2 * ρ) • v r := by
        have hcongr : (∫ u in (ang r + ρ)..(ang (r + 1) - ρ), gp u) =
            ∫ _u in (ang r + ρ)..(ang (r + 1) - ρ), v r :=
          intervalIntegral.integral_congr fun u hu =>
            hgp_straight r hrM u (by rwa [Set.uIcc_of_le (by simp only [ang] at hLr ⊢; linarith)] at hu)
        rw [hcongr, intervalIntegral.integral_const]; congr 1; simp only [L]; ring
      have hsplit : (∫ u in a₀..(ang (r + 1) - ρ), gp u) =
          (∫ u in a₀..(ang r - ρ), gp u) + (∫ u in (ang r - ρ)..(ang r + ρ), gp u) +
          (∫ u in (ang r + ρ)..(ang (r + 1) - ρ), gp u) := by
        have ha := intervalIntegral.integral_add_adjacent_intervals
          (hgp_cont.intervalIntegrable (μ := volume) a₀ (ang r - ρ))
          (hgp_cont.intervalIntegrable (μ := volume) (ang r - ρ) (ang r + ρ))
        have hb := intervalIntegral.integral_add_adjacent_intervals
          (hgp_cont.intervalIntegrable (μ := volume) a₀ (ang r + ρ))
          (hgp_cont.intervalIntegrable (μ := volume) (ang r + ρ) (ang (r + 1) - ρ))
        rw [← ha] at hb; exact hb.symm
      have hLv : L r • v r = w (r + 1) - w r := by
        simp only [v, smul_smul, mul_inv_cancel₀ (hL_pos r).ne', one_smul]
      calc
        g (ang (r + 1) - ρ) = g (ang r - ρ) + (∫ u in (ang r - ρ)..(ang r + ρ), gp u) +
            (∫ u in (ang r + ρ)..(ang (r + 1) - ρ), gp u) := by simp only [g, hsplit]; abel
        _ = (w r - ρ • vprev r) + (ρ • vprev r + ρ • v r) + (L r - 2 * ρ) • v r := by
            rw [ih (by omega), hint_corner, hint_straight]
        _ = w r + L r • v r - ρ • v r := by module
        _ = w (r + 1) - ρ • vprev (r + 1) := by rw [hLv, hvprev_succ]; abel
  have hg_corner_eq : ∀ r < M, ∀ t ∈ Set.Icc (ang r - ρ) (ang r + ρ),
      g t = w r - ((1 - (t - (ang r - ρ)) / (2 * ρ)) ^ 2 * ρ) • vprev r +
            (((t - (ang r - ρ)) / (2 * ρ)) ^ 2 * ρ) • v r := by
    intro r hr t ⟨ht1, ht2⟩
    have hsplit : g t = g (ang r - ρ) + ∫ u in (ang r - ρ)..t, gp u := by
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (hgp_cont.intervalIntegrable (μ := volume) a₀ (ang r - ρ))
        (hgp_cont.intervalIntegrable (μ := volume) (ang r - ρ) t)
      simp only [g, gp, ← ha, add_assoc]
    rw [hsplit, hg_junc r (by omega)]
    have hcongr : (∫ u in (ang r - ρ)..t, gp u) =
        ∫ u in (ang r - ρ)..t,
          ((1 - (u - (ang r - ρ)) / (2 * ρ)) • vprev r +
           ((u - (ang r - ρ)) / (2 * ρ)) • v r) :=
      intervalIntegral.integral_congr fun u hu =>
        hgp_corner r hr u (by rw [Set.uIcc_of_le ht1] at hu; exact ⟨hu.1, hu.2.trans ht2⟩)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hcorner_prim r u)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have h0 : (ang r - ρ - (ang r - ρ)) / (2 * ρ) = 0 := by simp
    rw [h0]; module
  have hg_straight_eq : ∀ r < M, ∀ t ∈ Set.Icc (ang r + ρ) (ang (r + 1) - ρ),
      g t = w r + (t - ang r) • v r := by
    intro r hr t ⟨ht1, ht2⟩
    have hsplit : g t = g (ang r + ρ) + ∫ u in (ang r + ρ)..t, gp u := by
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (hgp_cont.intervalIntegrable (μ := volume) a₀ (ang r + ρ))
        (hgp_cont.intervalIntegrable (μ := volume) (ang r + ρ) t)
      simp only [g, gp, ← ha, add_assoc]
    rw [hsplit]
    have hg_start := hg_corner_eq r hr (ang r + ρ) ⟨by linarith, le_rfl⟩
    have h1 : (ang r + ρ - (ang r - ρ)) / (2 * ρ) = 1 := by
      rw [show ang r + ρ - (ang r - ρ) = 2 * ρ by ring, div_self (by positivity)]
    rw [h1] at hg_start
    have hg_start' : g (ang r + ρ) = w r + ρ • v r := by rw [hg_start]; module
    have hcongr : (∫ u in (ang r + ρ)..t, gp u) = ∫ _u in (ang r + ρ)..t, v r :=
      intervalIntegral.integral_congr fun u hu =>
        hgp_straight r hr u (by rw [Set.uIcc_of_le ht1] at hu; exact ⟨hu.1, hu.2.trans ht2⟩)
    rw [hg_start', hcongr, intervalIntegral.integral_const]; module
  have hg_per : ∀ t, g (t + 2 * Real.pi) = g t := by
    intro t
    have hperiod_int : (∫ u in a₀..(a₀ + 2 * Real.pi), gp u) = 0 := by
      have haM : a₀ + 2 * Real.pi = ang M - ρ := by
        have := hang_per 0; simp only [zero_add] at this; simp only [a₀]; linarith
      have hj := hg_junc M le_rfl
      rw [← haM] at hj
      have hvw : w M - ρ • vprev M = w 0 - ρ • vprev 0 := by
        have hwM : w M = w 0 := by simpa using hP.hw_per 0
        have hvM : vprev M = vprev 0 := by
          simp only [vprev, show M + M - 1 = (M - 1) + M by omega, zero_add, hv_per]
        rw [hwM, hvM]
      simp only [g] at hj
      simpa [hvw] using congrArg (· - (w 0 - ρ • vprev 0)) hj
    have hshift : (∫ u in t..(t + 2 * Real.pi), gp u) = ∫ u in a₀..(a₀ + 2 * Real.pi), gp u := by
      have h1 : (∫ u in a₀..t, gp u) + (∫ u in t..(t + 2 * Real.pi), gp u) =
          ∫ u in a₀..(t + 2 * Real.pi), gp u :=
        intervalIntegral.integral_add_adjacent_intervals
          (hgp_cont.intervalIntegrable (μ := volume) a₀ t)
          (hgp_cont.intervalIntegrable (μ := volume) t (t + 2 * Real.pi))
      have h2 : (∫ u in a₀..(a₀ + 2 * Real.pi), gp u) +
          (∫ u in (a₀ + 2 * Real.pi)..(t + 2 * Real.pi), gp u) =
          ∫ u in a₀..(t + 2 * Real.pi), gp u :=
        intervalIntegral.integral_add_adjacent_intervals
          (hgp_cont.intervalIntegrable (μ := volume) a₀ (a₀ + 2 * Real.pi))
          (hgp_cont.intervalIntegrable (μ := volume) (a₀ + 2 * Real.pi) (t + 2 * Real.pi))
      have h3 : (∫ u in (a₀ + 2 * Real.pi)..(t + 2 * Real.pi), gp u) = ∫ u in a₀..t, gp u := by
        have hc := intervalIntegral.integral_comp_add_right gp (2 * Real.pi) (a := a₀) (b := t)
        have hcg : (∫ u in a₀..t, gp (u + 2 * Real.pi)) = ∫ u in a₀..t, gp u :=
          intervalIntegral.integral_congr fun u _ => hgp_per u
        rw [← hcg, hc]
      rw [h3] at h2
      have hsub : (∫ u in a₀..t, gp u) + (∫ u in t..(t + 2 * Real.pi), gp u) =
          (∫ u in a₀..(a₀ + 2 * Real.pi), gp u) + (∫ u in a₀..t, gp u) := by rw [h1, h2]
      simpa [add_sub_cancel_left, add_sub_cancel_right] using congrArg (· - ∫ u in a₀..t, gp u) hsub
    have hadd : (∫ u in a₀..t, gp u) + (∫ u in t..(t + 2 * Real.pi), gp u) =
        ∫ u in a₀..(t + 2 * Real.pi), gp u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hgp_cont.intervalIntegrable (μ := volume) a₀ t)
        (hgp_cont.intervalIntegrable (μ := volume) t (t + 2 * Real.pi))
    simp only [g]; rw [← hadd, hshift, hperiod_int, add_zero]
  exact ⟨g, gp, hgp_cont, hg_per, hgp_per, hg_deriv, hgp_corner, hgp_straight, hg_corner_eq, hg_straight_eq⟩

lemma smooth_poly_inj_cor_str {N M : ℕ} {w : ℕ → Pt} {idx : ℕ → ℤ} (hP : SimplePolyData N M w idx)
    {V_max d_sep ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_L : ∀ r, 3 * ρ < 2 * Real.pi * (idx (r + 1) : ℝ) / (N : ℝ) - 2 * Real.pi * (idx r : ℝ) / (N : ℝ))
    (hρ_sep : 2 * ρ * V_max ≤ d_sep / 4)
    (hd_edge : ∀ (r s : Fin M), s.val ≠ r.val → (s.val + 1) % M ≠ r.val →
      ∀ x ∈ segment ℝ (w s.val) (w (s.val + 1)), d_sep ≤ dist (w r.val) x)
    {g : ℝ → Pt}
    (hg_corner_eq : ∀ r < M, ∀ t ∈ Set.Icc (2 * Real.pi * (idx r : ℝ) / (N : ℝ) - ρ)
      (2 * Real.pi * (idx r : ℝ) / (N : ℝ) + ρ),
      let ang : ℕ → ℝ := fun k => 2 * Real.pi * (idx k : ℝ) / (N : ℝ)
      let v : ℕ → Pt := fun k => (ang (k + 1) - ang k)⁻¹ • (w (k + 1) - w k)
      g t = w r - ((1 - (t - (ang r - ρ)) / (2 * ρ)) ^ 2 * ρ) • v (r + M - 1) +
            (((t - (ang r - ρ)) / (2 * ρ)) ^ 2 * ρ) • v r)
    (hg_straight_eq : ∀ r < M, ∀ t ∈ Set.Icc (2 * Real.pi * (idx r : ℝ) / (N : ℝ) + ρ)
      (2 * Real.pi * (idx (r + 1) : ℝ) / (N : ℝ) - ρ),
      let ang : ℕ → ℝ := fun k => 2 * Real.pi * (idx k : ℝ) / (N : ℝ)
      let v : ℕ → Pt := fun k => (ang (k + 1) - ang k)⁻¹ • (w (k + 1) - w k)
      g t = w r + (t - ang r) • v r)
    (hcorner_ball : ∀ r < M, ∀ t ∈ Set.Icc (2 * Real.pi * (idx r : ℝ) / (N : ℝ) - ρ)
      (2 * Real.pi * (idx r : ℝ) / (N : ℝ) + ρ), dist (g t) (w r) ≤ 2 * ρ * V_max)
    (hstraight_seg : ∀ r < M, ∀ t ∈ Set.Icc (2 * Real.pi * (idx r : ℝ) / (N : ℝ) + ρ)
      (2 * Real.pi * (idx (r + 1) : ℝ) / (N : ℝ) - ρ), g t ∈ segment ℝ (w r) (w (r + 1)))
    (hd_sep_pos : 0 < d_sep)
    (rc rs : ℕ) (hrc : rc < M) (hrs : rs < M)
    (tc : ℝ) (htc1 : 2 * Real.pi * (idx rc : ℝ) / (N : ℝ) - ρ ≤ tc)
    (htc2 : tc ≤ 2 * Real.pi * (idx rc : ℝ) / (N : ℝ) + ρ)
    (ts : ℝ) (hts1 : 2 * Real.pi * (idx rs : ℝ) / (N : ℝ) + ρ ≤ ts)
    (hts2 : ts < 2 * Real.pi * (idx (rs + 1) : ℝ) / (N : ℝ) - ρ)
    (hge : g tc = g ts) : tc = ts := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hP.hNpos
  have hM9 := hP.hM9
  let ang : ℕ → ℝ := fun r => 2 * Real.pi * (idx r : ℝ) / (N : ℝ)
  have hang_per : ∀ r, ang (r + M) = ang r + 2 * Real.pi := by
    intro r; simp only [ang, hP.hidx_per]; push_cast; field_simp [hN_pos.ne']
  let L : ℕ → ℝ := fun r => ang (r + 1) - ang r
  have hL_pos : ∀ r, 0 < L r := fun r => by have := hρ_L r; simp only [L, ang]; linarith
  have hL_per : ∀ r, L (r + M) = L r := by
    intro r; simp only [L, show r + M + 1 = r + 1 + M by omega, hang_per]; ring
  let v : ℕ → Pt := fun r => (L r)⁻¹ • (w (r + 1) - w r)
  have hv_per : ∀ r, v (r + M) = v r := by
    intro r; simp only [v, hL_per, show r + M + 1 = r + 1 + M by omega, hP.hw_per]
  let vprev : ℕ → Pt := fun r => v (r + M - 1)
  have hvprev_succ : ∀ r, vprev (r + 1) = v r := by
    intro r; simp only [vprev, show r + 1 + M - 1 = r + M by omega, hv_per]
  have hno_back : ∀ r, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → a • vprev r + b • v r ≠ 0 := by
    intro r a b ha hb hab
    have h1 := corner_no_backtrack (hP.hw_ne (r + M - 1)) (hP.hw_ne (r + M - 1 + 1)) (hP.hadj (r + M - 1))
      (hL_pos (r + M - 1)) (hL_pos (r + M - 1 + 1)) ha hb hab
    change a • v (r + M - 1) + b • v (r + M - 1 + 1) ≠ 0 at h1
    rw [show r + M - 1 + 1 = r + M by omega, hv_per r] at h1
    exact h1
  by_cases h1 : rs = rc
  · subst h1
    have hce : g tc = w rs - ((1 - (tc - (ang rs - ρ)) / (2 * ρ)) ^ 2 * ρ) • vprev rs +
        (((tc - (ang rs - ρ)) / (2 * ρ)) ^ 2 * ρ) • v rs := hg_corner_eq rs hrc tc ⟨htc1, htc2⟩
    have hse : g ts = w rs + (ts - ang rs) • v rs := hg_straight_eq rs hrs ts ⟨hts1, hts2.le⟩
    let u := (tc - (ang rs - ρ)) / (2 * ρ)
    have hu0 : 0 ≤ u := div_nonneg (by linarith) (by positivity)
    have hu1 : u ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hveq : (-((1 - u) ^ 2) • (ρ • vprev rs) + (u ^ 2) • (ρ • v rs)) =
        ((ts - ang rs) / ρ) • (ρ • v rs) := by
      have hsub : (w rs - ((1 - u) ^ 2 * ρ) • vprev rs + (u ^ 2 * ρ) • v rs) - w rs =
          (w rs + (ts - ang rs) • v rs) - w rs := by rw [← hce, ← hse, hge]
      have hsimp1 : (-((1 - u) ^ 2) • (ρ • vprev rs) + (u ^ 2) • (ρ • v rs)) =
          (w rs - ((1 - u) ^ 2 * ρ) • vprev rs + (u ^ 2 * ρ) • v rs) - w rs := by
        simp only [smul_smul]; module
      have hsimp2 : ((ts - ang rs) / ρ) • (ρ • v rs) = (w rs + (ts - ang rs) • v rs) - w rs := by
        rw [smul_smul, div_mul_cancel₀ _ hρ_pos.ne']; abel
      rw [hsimp1, hsimp2, hsub]
    have hno' : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → a • (ρ • vprev rs) + b • (ρ • v rs) ≠ 0 := by
      intro a b ha hb hab
      simpa [smul_smul] using hno_back rs (a * ρ) (b * ρ) (mul_nonneg ha hρ_pos.le)
        (mul_nonneg hb hρ_pos.le) (by nlinarith)
    have hc_ge : 1 ≤ (ts - ang rs) / ρ := (one_le_div hρ_pos).mpr (by simp only [ang]; linarith)
    rcases (corner_vs_straight_disj hno' hu0 hu1 hc_ge).2 with hneq | ⟨hu_eq, hc_eq⟩
    · exact False.elim (hneq hveq)
    · have htc_eq : tc = ang rs + ρ := by
        have := (div_eq_one_iff_eq (by positivity : (2 * ρ) ≠ 0)).mp hu_eq; linarith
      have hts_eq : ts = ang rs + ρ := by
        have := (div_eq_one_iff_eq hρ_pos.ne').mp hc_eq; linarith
      linarith
  · by_cases h2 : (rs + 1) % M = rc
    · have hce : g tc = w rc - ((1 - (tc - (ang rc - ρ)) / (2 * ρ)) ^ 2 * ρ) • vprev rc +
          (((tc - (ang rc - ρ)) / (2 * ρ)) ^ 2 * ρ) • v rc := hg_corner_eq rc hrc tc ⟨htc1, htc2⟩
      have hse : g ts = w rs + (ts - ang rs) • v rs := hg_straight_eq rs hrs ts ⟨hts1, hts2.le⟩
      let u := (tc - (ang rc - ρ)) / (2 * ρ)
      have hu0 : 0 ≤ u := div_nonneg (by linarith) (by positivity)
      have hu1 : u ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hvs : v rs = vprev rc := by
        by_cases hrs_last : rs + 1 = M
        · have hrc0 : rc = 0 := by rw [← h2, hrs_last, Nat.mod_self]
          subst hrc0; simp only [vprev, zero_add]; congr 1; omega
        · rw [show rc = rs + 1 by rw [← h2, Nat.mod_eq_of_lt (by omega)], hvprev_succ]
      have hwr : w (rs + 1) = w rc := by
        by_cases hrs_last : rs + 1 = M
        · have hrc0 : rc = 0 := by rw [← h2, hrs_last, Nat.mod_self]
          subst hrc0; rw [hrs_last]; simpa using hP.hw_per 0
        · rw [show rc = rs + 1 by rw [← h2, Nat.mod_eq_of_lt (by omega)]]
      have hse' : g ts = w rc + (-(ang (rs + 1) - ts)) • vprev rc := by
        have hLv : L rs • v rs = w (rs + 1) - w rs := by
          simp only [v, smul_smul, mul_inv_cancel₀ (hL_pos rs).ne', one_smul]
        rw [hse, ← hwr, show ts - ang rs = L rs - (ang (rs + 1) - ts) by simp only [L]; ring,
          sub_smul, hLv, hvs, neg_smul]; abel
      have hveq : (-((1 - u) ^ 2) • (ρ • vprev rc) + (u ^ 2) • (ρ • v rc)) =
          (-((ang (rs + 1) - ts) / ρ)) • (ρ • vprev rc) := by
        have hsub : (w rc - ((1 - u) ^ 2 * ρ) • vprev rc + (u ^ 2 * ρ) • v rc) - w rc =
            (w rc + (-(ang (rs + 1) - ts)) • vprev rc) - w rc := by rw [← hce, ← hse', hge]
        have hsimp1 : (-((1 - u) ^ 2) • (ρ • vprev rc) + (u ^ 2) • (ρ • v rc)) =
            (w rc - ((1 - u) ^ 2 * ρ) • vprev rc + (u ^ 2 * ρ) • v rc) - w rc := by
          simp only [smul_smul]; module
        have hsimp2 : (-((ang (rs + 1) - ts) / ρ)) • (ρ • vprev rc) =
            (w rc + (-(ang (rs + 1) - ts)) • vprev rc) - w rc := by
          rw [smul_smul, neg_mul, div_mul_cancel₀ _ hρ_pos.ne']; abel
        rw [hsimp1, hsimp2, hsub]
      have hno' : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → a • (ρ • vprev rc) + b • (ρ • v rc) ≠ 0 := by
        intro a b ha hb hab
        simpa [smul_smul] using hno_back rc (a * ρ) (b * ρ) (mul_nonneg ha hρ_pos.le)
          (mul_nonneg hb hρ_pos.le) (by nlinarith)
      have hc_gt : 1 < (ang (rs + 1) - ts) / ρ := (one_lt_div hρ_pos).mpr (by simp only [ang]; linarith)
      rcases (corner_vs_straight_disj hno' hu0 hu1 hc_gt.le).1 with hneq | ⟨_, hc_eq⟩
      · exact False.elim (hneq hveq)
      · linarith
    · have hball := hcorner_ball rc hrc tc ⟨htc1, htc2⟩
      have hseg := hstraight_seg rs hrs ts ⟨hts1, hts2.le⟩
      have hsep := hd_edge ⟨rc, hrc⟩ ⟨rs, hrs⟩ h1 h2 (g ts) hseg
      rw [← hge, dist_comm] at hsep; linarith

lemma smooth_poly_inj {N M : ℕ} {w : ℕ → Pt} {idx : ℕ → ℤ} (hP : SimplePolyData N M w idx)
    {V_max d_sep ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_L : ∀ r, 3 * ρ < 2 * Real.pi * (idx (r + 1) : ℝ) / (N : ℝ) - 2 * Real.pi * (idx r : ℝ) / (N : ℝ))
    (hρ_sep : 2 * ρ * V_max ≤ d_sep / 4)
    (hd_edge : ∀ (r s : Fin M), s.val ≠ r.val → (s.val + 1) % M ≠ r.val →
      ∀ x ∈ segment ℝ (w s.val) (w (s.val + 1)), d_sep ≤ dist (w r.val) x)
    (hd_vert : ∀ (r r' : Fin M), r ≠ r' → d_sep ≤ dist (w r.val) (w r'.val))
    {g : ℝ → Pt}
    (hg_corner_eq : ∀ r < M, ∀ t ∈ Set.Icc (2 * Real.pi * (idx r : ℝ) / (N : ℝ) - ρ)
      (2 * Real.pi * (idx r : ℝ) / (N : ℝ) + ρ),
      let ang : ℕ → ℝ := fun k => 2 * Real.pi * (idx k : ℝ) / (N : ℝ)
      let v : ℕ → Pt := fun k => (ang (k + 1) - ang k)⁻¹ • (w (k + 1) - w k)
      g t = w r - ((1 - (t - (ang r - ρ)) / (2 * ρ)) ^ 2 * ρ) • v (r + M - 1) +
            (((t - (ang r - ρ)) / (2 * ρ)) ^ 2 * ρ) • v r)
    (hg_straight_eq : ∀ r < M, ∀ t ∈ Set.Icc (2 * Real.pi * (idx r : ℝ) / (N : ℝ) + ρ)
      (2 * Real.pi * (idx (r + 1) : ℝ) / (N : ℝ) - ρ),
      let ang : ℕ → ℝ := fun k => 2 * Real.pi * (idx k : ℝ) / (N : ℝ)
      let v : ℕ → Pt := fun k => (ang (k + 1) - ang k)⁻¹ • (w (k + 1) - w k)
      g t = w r + (t - ang r) • v r)
    (hcorner_ball : ∀ r < M, ∀ t ∈ Set.Icc (2 * Real.pi * (idx r : ℝ) / (N : ℝ) - ρ)
      (2 * Real.pi * (idx r : ℝ) / (N : ℝ) + ρ), dist (g t) (w r) ≤ 2 * ρ * V_max)
    (hstraight_seg : ∀ r < M, ∀ t ∈ Set.Icc (2 * Real.pi * (idx r : ℝ) / (N : ℝ) + ρ)
      (2 * Real.pi * (idx (r + 1) : ℝ) / (N : ℝ) - ρ), g t ∈ segment ℝ (w r) (w (r + 1)))
    (hd_sep_pos : 0 < d_sep) :
    let a₀ : ℝ := 2 * Real.pi * (idx 0 : ℝ) / (N : ℝ) - ρ
    ∀ s ∈ Set.Ico a₀ (a₀ + 2 * Real.pi), ∀ t ∈ Set.Ico a₀ (a₀ + 2 * Real.pi), g s = g t → s = t := by
  dsimp only
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hP.hNpos
  have hM9 := hP.hM9
  let ang : ℕ → ℝ := fun r => 2 * Real.pi * (idx r : ℝ) / (N : ℝ)
  have hang_per : ∀ r, ang (r + M) = ang r + 2 * Real.pi := by
    intro r; simp only [ang, hP.hidx_per]; push_cast; field_simp [hN_pos.ne']
  let L : ℕ → ℝ := fun r => ang (r + 1) - ang r
  have hL_pos : ∀ r, 0 < L r := fun r => by have := hρ_L r; simp only [L, ang]; linarith
  have hL_per : ∀ r, L (r + M) = L r := by
    intro r; simp only [L, show r + M + 1 = r + 1 + M by omega, hang_per]; ring
  let v : ℕ → Pt := fun r => (L r)⁻¹ • (w (r + 1) - w r)
  have hv_per : ∀ r, v (r + M) = v r := by
    intro r; simp only [v, hL_per, show r + M + 1 = r + 1 + M by omega, hP.hw_per]
  have hv_ne : ∀ r, v r ≠ 0 := by
    intro r h; rcases smul_eq_zero.mp h with h1 | h2
    · exact (inv_ne_zero (hL_pos r).ne') h1
    · exact hP.hw_ne r (sub_eq_zero.mp h2).symm
  let vprev : ℕ → Pt := fun r => v (r + M - 1)
  have hno_back : ∀ r, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → a • vprev r + b • v r ≠ 0 := by
    intro r a b ha hb hab
    have h1 := corner_no_backtrack (hP.hw_ne (r + M - 1)) (hP.hw_ne (r + M - 1 + 1)) (hP.hadj (r + M - 1))
      (hL_pos (r + M - 1)) (hL_pos (r + M - 1 + 1)) ha hb hab
    change a • v (r + M - 1) + b • v (r + M - 1 + 1) ≠ 0 at h1
    rw [show r + M - 1 + 1 = r + M by omega, hv_per r] at h1
    exact h1
  let a₀ : ℝ := ang 0 - ρ
  have hlocate : ∀ t ∈ Set.Ico a₀ (a₀ + 2 * Real.pi),
      ∃ r < M, ang r - ρ ≤ t ∧ t < ang (r + 1) - ρ := by
    intro t ⟨ht1, ht2⟩
    have haM : a₀ + 2 * Real.pi = ang M - ρ := by
      have := hang_per 0; simp only [zero_add] at this; simp only [a₀]; linarith
    rw [haM] at ht2
    let S := (Finset.range (M + 1)).filter (fun r => ang r - ρ ≤ t)
    have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht1⟩
    let r := S.max' ⟨0, h0S⟩
    have hrS : r ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hr_le : r < M + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hrS).1
    have htr : ang r - ρ ≤ t := (Finset.mem_filter.mp hrS).2
    have hrM : r < M := by
      by_contra h; have heq : r = M := by omega
      rw [heq] at htr; linarith
    have ht_lt : t < ang (r + 1) - ρ := by
      by_contra h; push Not at h
      have := Finset.le_max' S (r + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
      omega
    exact ⟨r, hrM, htr, ht_lt⟩
  have hcor_str := smooth_poly_inj_cor_str hP hρ_pos hρ_L hρ_sep hd_edge hg_corner_eq hg_straight_eq
    hcorner_ball hstraight_seg hd_sep_pos
  intro s hs t ht heq
  obtain ⟨r₁, hr₁, hs1, hs2⟩ := hlocate s hs
  obtain ⟨r₂, hr₂, ht1, ht2⟩ := hlocate t ht
  by_cases hs_cor : s ≤ ang r₁ + ρ
  · by_cases ht_cor : t ≤ ang r₂ + ρ
    · by_cases hrr : r₁ = r₂
      · subst hrr
        have hce1 : g s = w r₁ - ((1 - (s - (ang r₁ - ρ)) / (2 * ρ)) ^ 2 * ρ) • vprev r₁ +
            (((s - (ang r₁ - ρ)) / (2 * ρ)) ^ 2 * ρ) • v r₁ := hg_corner_eq r₁ hr₁ s ⟨hs1, hs_cor⟩
        have hce2 : g t = w r₁ - ((1 - (t - (ang r₁ - ρ)) / (2 * ρ)) ^ 2 * ρ) • vprev r₁ +
            (((t - (ang r₁ - ρ)) / (2 * ρ)) ^ 2 * ρ) • v r₁ := hg_corner_eq r₁ hr₁ t ⟨ht1, ht_cor⟩
        let u₁ := (s - (ang r₁ - ρ)) / (2 * ρ)
        let u₂ := (t - (ang r₁ - ρ)) / (2 * ρ)
        have hu₁0 : 0 ≤ u₁ := div_nonneg (by linarith) (by positivity)
        have hu₁1 : u₁ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have hu₂0 : 0 ≤ u₂ := div_nonneg (by linarith) (by positivity)
        have hu₂1 : u₂ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have hveq : (-((1 - u₁) ^ 2) • (ρ • vprev r₁) + (u₁ ^ 2) • (ρ • v r₁)) =
            (-((1 - u₂) ^ 2) • (ρ • vprev r₁) + (u₂ ^ 2) • (ρ • v r₁)) := by
          have hsub : (w r₁ - ((1 - u₁) ^ 2 * ρ) • vprev r₁ + (u₁ ^ 2 * ρ) • v r₁) - w r₁ =
              (w r₁ - ((1 - u₂) ^ 2 * ρ) • vprev r₁ + (u₂ ^ 2 * ρ) • v r₁) - w r₁ := by
            rw [← hce1, ← hce2, heq]
          have h1 : (-((1 - u₁) ^ 2) • (ρ • vprev r₁) + (u₁ ^ 2) • (ρ • v r₁)) =
              (w r₁ - ((1 - u₁) ^ 2 * ρ) • vprev r₁ + (u₁ ^ 2 * ρ) • v r₁) - w r₁ := by
            simp only [smul_smul]; module
          have h2 : (-((1 - u₂) ^ 2) • (ρ • vprev r₁) + (u₂ ^ 2) • (ρ • v r₁)) =
              (w r₁ - ((1 - u₂) ^ 2 * ρ) • vprev r₁ + (u₂ ^ 2 * ρ) • v r₁) - w r₁ := by
            simp only [smul_smul]; module
          rw [h1, h2, hsub]
        have hno' : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → a • (ρ • vprev r₁) + b • (ρ • v r₁) ≠ 0 := by
          intro a b ha hb hab
          simpa [smul_smul] using hno_back r₁ (a * ρ) (b * ρ) (mul_nonneg ha hρ_pos.le)
            (mul_nonneg hb hρ_pos.le) (by nlinarith)
        have hu_eq := corner_bezier_injective hno' hu₁0 hu₁1 hu₂0 hu₂1 hveq
        have hmul := congrArg (· * (2 * ρ)) hu_eq
        simp only [u₁, u₂] at hmul
        rw [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)] at hmul
        linarith
      · have hb1 := hcorner_ball r₁ hr₁ s ⟨hs1, hs_cor⟩
        have hb2 := hcorner_ball r₂ hr₂ t ⟨ht1, ht_cor⟩
        have hsep := hd_vert ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ (fun h => hrr (congrArg Fin.val h))
        rw [heq] at hb1; rw [dist_comm (g t) (w r₁)] at hb1
        linarith [dist_triangle (w r₁) (g t) (w r₂)]
    · push Not at ht_cor
      exact hcor_str r₁ r₂ hr₁ hr₂ s hs1 hs_cor t ht_cor.le ht2 heq
  · push Not at hs_cor
    by_cases ht_cor : t ≤ ang r₂ + ρ
    · exact (hcor_str r₂ r₁ hr₂ hr₁ t ht1 ht_cor s hs_cor.le hs2 heq.symm).symm
    · push Not at ht_cor
      by_cases hrr : r₁ = r₂
      · subst hrr
        have hs' : g s = w r₁ + (s - ang r₁) • v r₁ := hg_straight_eq r₁ hr₁ s ⟨hs_cor.le, hs2.le⟩
        have ht' : g t = w r₁ + (t - ang r₁) • v r₁ := hg_straight_eq r₁ hr₁ t ⟨ht_cor.le, ht2.le⟩
        rw [hs', ht'] at heq
        have hsub : (s - t) • v r₁ = 0 := by
          have h1 : (w r₁ + (s - ang r₁) • v r₁) - (w r₁ + (t - ang r₁) • v r₁) = 0 := by rw [heq, sub_self]
          calc (s - t) • v r₁ = (w r₁ + (s - ang r₁) • v r₁) - (w r₁ + (t - ang r₁) • v r₁) := by module
            _ = 0 := h1
        rcases smul_eq_zero.mp hsub with hst | hv0
        · linarith
        · exact False.elim (hv_ne r₁ hv0)
      · exfalso
        have hstr_ne : ∀ r (hr : r < M) (u : ℝ), ang r + ρ < u → u < ang (r + 1) - ρ →
            g u ≠ w r ∧ g u ≠ w (r + 1) := by
          intro r hr u hu1 hu2
          have hu' : g u = w r + (u - ang r) • v r := hg_straight_eq r hr u ⟨hu1.le, hu2.le⟩
          constructor
          · rw [hu']; intro h
            have h0 : (u - ang r) • v r = 0 := by
              have : w r + (u - ang r) • v r - w r = 0 := by rw [h, sub_self]
              simpa using this
            rcases smul_eq_zero.mp h0 with h1 | h2
            · linarith
            · exact hv_ne r h2
          · rw [hu']; intro h
            have hLv : L r • v r = w (r + 1) - w r := by
              simp only [v, smul_smul, mul_inv_cancel₀ (hL_pos r).ne', one_smul]
            have h0 : (ang (r + 1) - u) • v r = 0 := by
              have h1 : w (r + 1) - (w r + (u - ang r) • v r) = 0 := by rw [h, sub_self]
              have h2 : (ang (r + 1) - u) • v r = (L r - (u - ang r)) • v r := by congr 1; simp only [L]; ring
              rw [h2, sub_smul, hLv]
              calc w (r + 1) - w r - (u - ang r) • v r = w (r + 1) - (w r + (u - ang r) • v r) := by abel
                _ = 0 := h1
            rcases smul_eq_zero.mp h0 with h1 | h2
            · linarith
            · exact hv_ne r h2
        wlog hlt : r₁ < r₂ generalizing r₁ r₂ s t
        · exact this t ht s hs heq.symm r₂ hr₂ ht1 ht2 r₁ hr₁ hs1 hs2
            ht_cor hs_cor (Ne.symm hrr) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hrr))
        have hs_seg := hstraight_seg r₁ hr₁ s ⟨hs_cor.le, hs2.le⟩
        have ht_seg := hstraight_seg r₂ hr₂ t ⟨ht_cor.le, ht2.le⟩
        have ⟨hs_ne1, hs_ne2⟩ := hstr_ne r₁ hr₁ s hs_cor hs2
        by_cases h1 : r₁ + 1 = r₂
        · subst h1
          have hinter : g s ∈ (segment ℝ (w r₁) (w (r₁ + 1))) ∩ (segment ℝ (w (r₁ + 1)) (w (r₁ + 2))) :=
            ⟨hs_seg, heq ▸ ht_seg⟩
          rw [hP.hadj r₁] at hinter; exact hs_ne2 (Set.mem_singleton_iff.mp hinter)
        · by_cases hwrap : r₁ = 0 ∧ r₂ = M - 1
          · obtain ⟨hr10, hr2M⟩ := hwrap
            subst hr10; subst hr2M
            have hinter : g s ∈ (segment ℝ (w (M - 1)) (w M)) ∩ (segment ℝ (w M) (w (M + 1))) := by
              refine ⟨?_, ?_⟩
              · rw [show w M = w (M - 1 + 1) by congr 1; omega]; exact heq ▸ ht_seg
              · rw [show w M = w 0 from by simpa using hP.hw_per 0,
                  show w (M + 1) = w 1 from by simpa [Nat.add_comm] using hP.hw_per 1]
                exact hs_seg
            have h1' := hP.hadj (M - 1)
            rw [show M - 1 + 1 = M by omega, show M - 1 + 2 = M + 1 by omega] at h1'
            rw [h1'] at hinter
            have hgs : g s = w 0 := by
              have := Set.mem_singleton_iff.mp hinter
              rwa [show w M = w 0 from by simpa using hP.hw_per 0] at this
            exact hs_ne1 hgs
          · have hE := hP.hdisj r₁ r₂ (by omega) (by omega)
            have hinter : g s ∈ (segment ℝ (w r₁) (w (r₁ + 1))) ∩ (segment ℝ (w r₂) (w (r₂ + 1))) :=
              ⟨hs_seg, heq ▸ ht_seg⟩
            rw [hE] at hinter; exact hinter

lemma smooth_simple_polygon (γ : Circle → Pt) (hγ : IsEmbedding γ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (g gp : ℝ → Pt) (a : ℝ),
      Continuous gp ∧
      (∀ t, g (t + 2 * Real.pi) = g t) ∧
      (∀ t, gp (t + 2 * Real.pi) = gp t) ∧
      (∀ t, HasDerivAt g (gp t) t) ∧
      (∀ t, gp t ≠ 0) ∧
      (∀ s ∈ Set.Ico a (a + 2 * Real.pi), ∀ t ∈ Set.Ico a (a + 2 * Real.pi), g s = g t → s = t) ∧
      (∀ t, dist (g t) (γ (Circle.exp t)) < ε / 2) := by
  obtain ⟨N, M, w, idx, hNpos, hM9, hw_per, hidx_per, hw_ne, hstep_pos, hadj, hdisj, hprox⟩ :=
    minimal_simple_polygon γ hγ ε hε
  have hP : SimplePolyData N M w idx :=
    ⟨hNpos, hM9, hw_per, hidx_per, hw_ne, hstep_pos, hadj, hdisj⟩
  obtain ⟨L_min, V_max, d_sep, hL_min_pos, hV_max_pos, hd_sep_pos, hL_ge, hv_le_Vmax, hd_edge, hd_vert⟩ :=
    poly_min_sep hP
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  let ang : ℕ → ℝ := fun r => 2 * Real.pi * (idx r : ℝ) / (N : ℝ)
  have hang_per : ∀ r, ang (r + M) = ang r + 2 * Real.pi := by
    intro r; simp only [ang, hidx_per]; push_cast; field_simp [hN_pos.ne']
  let L : ℕ → ℝ := fun r => ang (r + 1) - ang r
  have hL_pos : ∀ r, 0 < L r := fun r => lt_of_lt_of_le hL_min_pos (hL_ge r)
  have hL_per : ∀ r, L (r + M) = L r := by
    intro r; simp only [L, show r + M + 1 = r + 1 + M by omega, hang_per]; ring
  let v : ℕ → Pt := fun r => (L r)⁻¹ • (w (r + 1) - w r)
  have hv_per : ∀ r, v (r + M) = v r := by
    intro r; simp only [v, hL_per, show r + M + 1 = r + 1 + M by omega, hw_per]
  have hv_ne : ∀ r, v r ≠ 0 := by
    intro r h; rcases smul_eq_zero.mp h with h1 | h2
    · exact (inv_ne_zero (hL_pos r).ne') h1
    · exact hw_ne r (sub_eq_zero.mp h2).symm
  let vprev : ℕ → Pt := fun r => v (r + M - 1)
  have hno_back : ∀ r, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b →
      a • vprev r + b • v r ≠ 0 := by
    intro r a b ha hb hab
    have h1 := corner_no_backtrack (hw_ne (r + M - 1)) (hw_ne (r + M - 1 + 1)) (hadj (r + M - 1))
      (hL_pos (r + M - 1)) (hL_pos (r + M - 1 + 1)) ha hb hab
    change a • v (r + M - 1) + b • v (r + M - 1 + 1) ≠ 0 at h1
    rw [show r + M - 1 + 1 = r + M by omega, hv_per r] at h1
    exact h1
  let ρ : ℝ := min (L_min / 4) (min (ε / (24 * V_max)) (d_sep / (8 * V_max)))
  have hρ_pos : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hρ_L : ∀ r, 3 * ρ < L r := fun r => by
    have h1 := hL_ge r; have h2 : ρ ≤ L_min / 4 := min_le_left _ _; linarith
  have hρ_eps : 2 * ρ * V_max ≤ ε / 12 := by
    have h1 : ρ ≤ ε / (24 * V_max) := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : 2 * (ε / (24 * V_max)) * V_max = ε / 12 := by field_simp [hV_max_pos.ne']; ring
    nlinarith
  have hρ_sep : 2 * ρ * V_max ≤ d_sep / 4 := by
    have h1 : ρ ≤ d_sep / (8 * V_max) := (min_le_right _ _).trans (min_le_right _ _)
    have h3 : 2 * (d_sep / (8 * V_max)) * V_max = d_sep / 4 := by field_simp [hV_max_pos.ne']; ring
    nlinarith
  obtain ⟨g, gp, hgp_cont, hg_per, hgp_per, hg_deriv, hgp_corner, hgp_straight, hg_corner_eq, hg_straight_eq⟩ :=
    smooth_poly_build hP ρ hρ_pos hρ_L
  let a₀ : ℝ := ang 0 - ρ
  have hlocate : ∀ t ∈ Set.Ico a₀ (a₀ + 2 * Real.pi),
      ∃ r < M, ang r - ρ ≤ t ∧ t < ang (r + 1) - ρ := by
    intro t ⟨ht1, ht2⟩
    have haM : a₀ + 2 * Real.pi = ang M - ρ := by
      have := hang_per 0; simp only [zero_add] at this; simp only [a₀]; linarith
    rw [haM] at ht2
    let S := (Finset.range (M + 1)).filter (fun r => ang r - ρ ≤ t)
    have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht1⟩
    let r := S.max' ⟨0, h0S⟩
    have hrS : r ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hr_le : r < M + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hrS).1
    have htr : ang r - ρ ≤ t := (Finset.mem_filter.mp hrS).2
    have hrM : r < M := by
      by_contra h; have heq : r = M := by omega
      rw [heq] at htr; linarith
    have ht_lt : t < ang (r + 1) - ρ := by
      by_contra h; push Not at h
      have := Finset.le_max' S (r + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
      omega
    exact ⟨r, hrM, htr, ht_lt⟩
  have hgp_ne : ∀ t, gp t ≠ 0 := by
    intro t
    let k : ℤ := ⌊(t - a₀) / (2 * Real.pi)⌋
    let t' := t - (k : ℝ) * (2 * Real.pi)
    have hpi2 : 0 < 2 * Real.pi := by positivity
    have ht'1 : a₀ ≤ t' := by
      have := mul_le_mul_of_nonneg_right (Int.floor_le ((t - a₀) / (2 * Real.pi))) hpi2.le
      rw [div_mul_cancel₀ _ hpi2.ne'] at this; linarith
    have ht'2 : t' < a₀ + 2 * Real.pi := by
      have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((t - a₀) / (2 * Real.pi))) hpi2
      rw [div_mul_cancel₀ _ hpi2.ne'] at this; linarith
    have hsh : gp t' = gp t := by
      have hp := Function.Periodic.int_mul hgp_per (-k) t
      simp only [Int.cast_neg, neg_mul] at hp; simpa [t', sub_eq_add_neg] using hp
    rw [← hsh]
    obtain ⟨r, hrM, htr1, htr2⟩ := hlocate t' ⟨ht'1, ht'2⟩
    by_cases hcor : t' ≤ ang r + ρ
    · rw [hgp_corner r hrM t' ⟨htr1, hcor⟩]
      let s := (t' - (ang r - ρ)) / (2 * ρ)
      have hs0 : 0 ≤ s := div_nonneg (by linarith) (by positivity)
      have hs1 : s ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      exact hno_back r (1 - s) s (by linarith) hs0 (by linarith)
    · push Not at hcor; rw [hgp_straight r hrM t' ⟨hcor.le, htr2.le⟩]; exact hv_ne r
  have hcorner_ball : ∀ r < M, ∀ t ∈ Set.Icc (ang r - ρ) (ang r + ρ),
      dist (g t) (w r) ≤ 2 * ρ * V_max := by
    intro r hr t ⟨ht1, ht2⟩
    have hce : g t = w r - ((1 - (t - (ang r - ρ)) / (2 * ρ)) ^ 2 * ρ) • vprev r +
        (((t - (ang r - ρ)) / (2 * ρ)) ^ 2 * ρ) • v r := hg_corner_eq r hr t ⟨ht1, ht2⟩
    rw [hce]
    let s := (t - (ang r - ρ)) / (2 * ρ)
    have hs0 : 0 ≤ s := div_nonneg (by linarith) (by positivity)
    have hs1 : s ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [dist_eq_norm]
    have hsub : w r - ((1 - s) ^ 2 * ρ) • vprev r + (s ^ 2 * ρ) • v r - w r =
        (-((1 - s) ^ 2 * ρ)) • vprev r + (s ^ 2 * ρ) • v r := by module
    change ‖w r - ((1 - s) ^ 2 * ρ) • vprev r + (s ^ 2 * ρ) • v r - w r‖ ≤ 2 * ρ * V_max
    rw [hsub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul (-((1 - s) ^ 2 * ρ)), norm_smul (s ^ 2 * ρ), Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have h1s : (1 - s) ^ 2 ≤ 1 := by nlinarith
    have h2s : s ^ 2 ≤ 1 := by nlinarith
    have h1 : (1 - s) ^ 2 * ρ ≤ ρ := by nlinarith
    have h2 : s ^ 2 * ρ ≤ ρ := by nlinarith
    have hv1 : ‖vprev r‖ ≤ V_max := hv_le_Vmax (r + M - 1)
    have hv2 : ‖v r‖ ≤ V_max := hv_le_Vmax r
    nlinarith [norm_nonneg (vprev r), norm_nonneg (v r)]
  have hstraight_seg : ∀ r < M, ∀ t ∈ Set.Icc (ang r + ρ) (ang (r + 1) - ρ),
      g t ∈ segment ℝ (w r) (w (r + 1)) := by
    intro r hr t ⟨ht1, ht2⟩
    have hse : g t = w r + (t - ang r) • v r := hg_straight_eq r hr t ⟨ht1, ht2⟩
    rw [hse, segment_eq_image]
    refine ⟨(t - ang r) / L r, ⟨div_nonneg (by linarith) (hL_pos r).le,
      (div_le_one (hL_pos r)).mpr (by simp only [L]; linarith)⟩, ?_⟩
    simp only [v, smul_smul]
    have heq : (t - ang r) * (L r)⁻¹ = (t - ang r) / L r := by ring
    rw [heq]; module
  have hdist_γ : ∀ t, dist (g t) (γ (Circle.exp t)) < ε / 2 := by
    intro t
    let k : ℤ := ⌊(t - a₀) / (2 * Real.pi)⌋
    let t' := t - (k : ℝ) * (2 * Real.pi)
    have hpi2 : 0 < 2 * Real.pi := by positivity
    have ht'1 : a₀ ≤ t' := by
      have := mul_le_mul_of_nonneg_right (Int.floor_le ((t - a₀) / (2 * Real.pi))) hpi2.le
      rw [div_mul_cancel₀ _ hpi2.ne'] at this; linarith
    have ht'2 : t' < a₀ + 2 * Real.pi := by
      have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((t - a₀) / (2 * Real.pi))) hpi2
      rw [div_mul_cancel₀ _ hpi2.ne'] at this; linarith
    have hsh_g : g t' = g t := by
      have hp := Function.Periodic.int_mul hg_per (-k) t
      simp only [Int.cast_neg, neg_mul] at hp; simpa [t', sub_eq_add_neg] using hp
    have hsh_c : Circle.exp t' = Circle.exp t := by
      have h := circle_exp_add_int_mul_two_pi t (-k)
      simp only [Int.cast_neg, neg_mul] at h; simpa [t', sub_eq_add_neg] using h
    rw [← hsh_g, ← hsh_c]
    obtain ⟨r, hrM, htr1, htr2⟩ := hlocate t' ⟨ht'1, ht'2⟩
    by_cases hcor : t' ≤ ang r + ρ
    · have h1 := hcorner_ball r hrM t' ⟨htr1, hcor⟩
      by_cases hge : ang r ≤ t'
      · have h2 := hprox r (w r) (left_mem_segment ℝ _ _) t' hge (by have := hρ_L r; simp only [L] at this; linarith)
        linarith [dist_triangle (g t') (w r) (γ (Circle.exp t'))]
      · push Not at hge
        have h2 : dist (w r) (γ (Circle.exp t')) < ε / 3 := by
          have hr' := hprox (r + M - 1) (w (r + M)) (by
              rw [show r + M - 1 + 1 = r + M by omega]; exact right_mem_segment ℝ _ _)
            (t' + 2 * Real.pi)
            (by
              have hprev : ang (r + M - 1) < ang (r + M) - 3 * ρ := by
                have := hρ_L (r + M - 1); simp only [L, show r + M - 1 + 1 = r + M by omega] at this; linarith
              have := hang_per r; simp only [ang] at hprev this ⊢; linarith)
            (by
              have := hang_per r; rw [show r + M - 1 + 1 = r + M by omega]
              simp only [ang] at this ⊢; linarith)
          rwa [hw_per r, circle_exp_periodic] at hr'
        linarith [dist_triangle (g t') (w r) (γ (Circle.exp t'))]
    · push Not at hcor
      have hseg := hstraight_seg r hrM t' ⟨hcor.le, htr2.le⟩
      have h2 := hprox r (g t') hseg t' (by linarith) (by linarith)
      linarith
  have hinj := smooth_poly_inj hP hρ_pos hρ_L hρ_sep hd_edge hd_vert
    hg_corner_eq hg_straight_eq hcorner_ball hstraight_seg hd_sep_pos
  exact ⟨g, gp, a₀, hgp_cont, hg_per, hgp_per, hg_deriv, hgp_ne, hinj, hdist_γ⟩

/- =========================================================================
   SECTION 5: Bi-Lipschitz Chord Bound & C1 Perturbation Stability
   ========================================================================= -/

lemma bilipschitz_of_C1_embedded (g gp : ℝ → Pt) (a : ℝ)
    (hgp_cont : Continuous gp)
    (hg_per : ∀ t, g (t + 2 * Real.pi) = g t)
    (hderiv : ∀ t, HasDerivAt g (gp t) t)
    (hgp_ne : ∀ t, gp t ≠ 0)
    (hinj : ∀ s ∈ Set.Ico a (a + 2 * Real.pi), ∀ t ∈ Set.Ico a (a + 2 * Real.pi), g s = g t → s = t) :
    ∃ c : ℝ, 0 < c ∧ ∀ s t : ℝ, c * dist (Circle.exp s) (Circle.exp t) ≤ dist (g s) (g t) := by
  by_contra hno
  push Not at hno
  have hpi2 : 0 < 2 * Real.pi := by positivity
  -- For each n, extract s_n ∈ [a, a + 2π] and t_n with |t_n - s_n| ≤ π violating 1/(n+1)
  have hex : ∀ n : ℕ, ∃ p : ℝ × ℝ,
      p.1 ∈ Set.Icc a (a + 2 * Real.pi) ∧ |p.2 - p.1| ≤ Real.pi ∧
      dist (g p.1) (g p.2) < (1 / ((n : ℝ) + 1)) * dist (Circle.exp p.1) (Circle.exp p.2) := by
    intro n
    obtain ⟨s₀, t₀, hbad⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
    let k₁ : ℤ := ⌊(s₀ - a) / (2 * Real.pi)⌋
    let s := s₀ - (k₁ : ℝ) * (2 * Real.pi)
    have hs1 : a ≤ s := by
      have := mul_le_mul_of_nonneg_right (Int.floor_le ((s₀ - a) / (2 * Real.pi))) hpi2.le
      rw [div_mul_cancel₀ _ hpi2.ne'] at this; linarith
    have hs2 : s ≤ a + 2 * Real.pi := by
      have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((s₀ - a) / (2 * Real.pi))) hpi2
      rw [div_mul_cancel₀ _ hpi2.ne'] at this; linarith
    let k₂ : ℤ := ⌊(s - t₀) / (2 * Real.pi) + 1 / 2⌋
    let t := t₀ + (k₂ : ℝ) * (2 * Real.pi)
    have hts : |t - s| ≤ Real.pi := by
      have hk1 : (k₂ : ℝ) ≤ (s - t₀) / (2 * Real.pi) + 1 / 2 := Int.floor_le _
      have hk2 : (s - t₀) / (2 * Real.pi) + 1 / 2 < (k₂ : ℝ) + 1 := Int.lt_floor_add_one _
      have hsimp : ((s - t₀) / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) = s - t₀ + Real.pi := by
        field_simp [hpi2.ne']
      have h1 := mul_le_mul_of_nonneg_right hk1 hpi2.le
      have h2 := mul_le_mul_of_nonneg_right hk2.le hpi2.le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hgs : g s = g s₀ := by
      have hp := Function.Periodic.int_mul hg_per (-k₁) s₀
      simp only [Int.cast_neg, neg_mul] at hp; simpa [s, sub_eq_add_neg] using hp
    have hgt : g t = g t₀ := by
      have hp := Function.Periodic.int_mul hg_per k₂ t₀
      simpa [t, add_comm] using hp
    have hcs : Circle.exp s = Circle.exp s₀ := by
      have h := circle_exp_add_int_mul_two_pi s₀ (-k₁)
      simp only [Int.cast_neg, neg_mul] at h; simpa [s, sub_eq_add_neg] using h
    have hct : Circle.exp t = Circle.exp t₀ := circle_exp_add_int_mul_two_pi t₀ k₂
    exact ⟨(s, t), ⟨hs1, hs2⟩, hts, by rw [hgs, hgt, hcs, hct]; exact hbad⟩
  choose p hp1 hp2 hp_bad using hex
  let K : Set (ℝ × ℝ) := Set.Icc a (a + 2 * Real.pi) ×ˢ Set.Icc (a - Real.pi) (a + 3 * Real.pi)
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hp_mem : ∀ n, p n ∈ K := fun n =>
    ⟨hp1 n, ⟨by linarith [(hp1 n).1, (abs_le.mp (hp2 n)).1],
      by linarith [(hp1 n).2, (abs_le.mp (hp2 n)).2]⟩⟩
  obtain ⟨⟨s₀, t₀⟩, _, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hp_mem
  have hs_lim : Tendsto (fun m => (p (φ m)).1) atTop (𝓝 s₀) := (continuous_fst.tendsto _).comp hφ_lim
  have ht_lim : Tendsto (fun m => (p (φ m)).2) atTop (𝓝 t₀) := (continuous_snd.tendsto _).comp hφ_lim
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hts_lim : |t₀ - s₀| ≤ Real.pi := by
    have hlim : Tendsto (fun m => |(p (φ m)).2 - (p (φ m)).1|) atTop (𝓝 |t₀ - s₀|) :=
      (ht_lim.sub hs_lim).abs
    exact le_of_tendsto' hlim fun m => hp2 (φ m)
  by_cases hst : s₀ = t₀
  · -- Diagonal case s₀ = t₀: use derivative gp s₀ ≠ 0
    subst hst
    have hnorm_pos : 0 < ‖gp s₀‖ := norm_pos_iff.mpr (hgp_ne s₀)
    obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.continuousAt_iff.mp hgp_cont.continuousAt (‖gp s₀‖ / 2) (by positivity)
    have hev_s : ∀ᶠ m in atTop, |(p (φ m)).1 - s₀| < δ := by
      have := Metric.tendsto_atTop.mp hs_lim δ hδ_pos
      filter_upwards [eventually_atTop.mpr this] with m hm; simpa [Real.dist_eq] using hm
    have hev_t : ∀ᶠ m in atTop, |(p (φ m)).2 - s₀| < δ := by
      have := Metric.tendsto_atTop.mp ht_lim δ hδ_pos
      filter_upwards [eventually_atTop.mpr this] with m hm; simpa [Real.dist_eq] using hm
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / ‖gp s₀‖)
    have hev_n : ∀ᶠ m in atTop, N₁ ≤ φ m :=
      hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop N₁)
    obtain ⟨m, hms, hmt, hmn⟩ := (hev_s.and (hev_t.and hev_n)).exists
    let sm := (p (φ m)).1
    let tm := (p (φ m)).2
    have hbad := hp_bad (φ m)
    have hne_st : sm ≠ tm := by
      intro h
      rw [show (p (φ m)).1 = sm from rfl, show (p (φ m)).2 = tm from rfl, h, dist_self, dist_self, mul_zero] at hbad
      exact lt_irrefl 0 hbad
    have hftc : g tm - g sm - (tm - sm) • gp s₀ = ∫ u in sm..tm, (gp u - gp s₀) := by
      have hd : ∀ u, HasDerivAt (fun x => g x - x • gp s₀) (gp u - gp s₀) u := fun u =>
        (hderiv u).sub (by simpa using (hasDerivAt_id u).smul_const (gp s₀))
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
        ((hgp_cont.sub continuous_const).intervalIntegrable sm tm)
      rw [heq]; module
    have hint_le : ‖∫ u in sm..tm, (gp u - gp s₀)‖ ≤ (‖gp s₀‖ / 2) * |tm - sm| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      have hu_close : dist u s₀ < δ := by
        rw [Real.dist_eq]
        rcases le_total sm tm with hle | hle
        · rw [Set.uIoc_of_le hle] at hu
          exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hms).1, hu.1], by linarith [(abs_lt.mp hmt).2, hu.2]⟩
        · rw [Set.uIoc_of_ge hle] at hu
          exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hmt).1, hu.1], by linarith [(abs_lt.mp hms).2, hu.2]⟩
      have h1 := hδ_spec hu_close
      rw [dist_eq_norm] at h1
      exact h1.le
    have hdist_ge : (‖gp s₀‖ / 2) * |tm - sm| ≤ dist (g sm) (g tm) := by
      rw [dist_comm, dist_eq_norm]
      have htri : ‖(tm - sm) • gp s₀‖ ≤ ‖g tm - g sm‖ + ‖g tm - g sm - (tm - sm) • gp s₀‖ := by
        have hdecomp : (tm - sm) • gp s₀ = (g tm - g sm) - (g tm - g sm - (tm - sm) • gp s₀) := by abel
        calc ‖(tm - sm) • gp s₀‖ = ‖(g tm - g sm) - (g tm - g sm - (tm - sm) • gp s₀)‖ := by conv_lhs => rw [hdecomp]
          _ ≤ ‖g tm - g sm‖ + ‖g tm - g sm - (tm - sm) • gp s₀‖ := norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs, hftc] at htri
      linarith
    have hdist_c : dist (Circle.exp sm) (Circle.exp tm) ≤ |tm - sm| := by
      rw [abs_sub_comm]; exact circle_exp_dist_le sm tm
    have hrate : 1 / ((φ m : ℝ) + 1) < ‖gp s₀‖ / 2 := by
      have h1 : 2 / ‖gp s₀‖ < (φ m : ℝ) + 1 := by
        have hle : (N₁ : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast hmn
        linarith
      have h2 : 2 < ((φ m : ℝ) + 1) * ‖gp s₀‖ := (div_lt_iff₀ hnorm_pos).mp h1
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have habs_pos : 0 < |tm - sm| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne_st))
    have hmul : (1 / ((φ m : ℝ) + 1)) * dist (Circle.exp sm) (Circle.exp tm) < (‖gp s₀‖ / 2) * |tm - sm| := by
      calc (1 / ((φ m : ℝ) + 1)) * dist (Circle.exp sm) (Circle.exp tm)
          ≤ (1 / ((φ m : ℝ) + 1)) * |tm - sm| := mul_le_mul_of_nonneg_left hdist_c (by positivity)
        _ < (‖gp s₀‖ / 2) * |tm - sm| := mul_lt_mul_of_pos_right hrate habs_pos
    linarith
  · -- Off-diagonal case s₀ ≠ t₀ with |t₀ - s₀| ≤ π: contradicts injectivity of g on [a, a + 2π)
    have hd_lim : Tendsto (fun m => dist (g (p (φ m)).1) (g (p (φ m)).2)) atTop (𝓝 (dist (g s₀) (g t₀))) :=
      (hg_cont.continuousAt.tendsto.comp hs_lim).dist (hg_cont.continuousAt.tendsto.comp ht_lim)
    have hd_zero : dist (g s₀) (g t₀) ≤ 0 := by
      have hbound : ∀ m, dist (g (p (φ m)).1) (g (p (φ m)).2) ≤ 2 / ((φ m : ℝ) + 1) := by
        intro m
        have h1 := (hp_bad (φ m)).le
        have h2 : dist (Circle.exp (p (φ m)).1) (Circle.exp (p (φ m)).2) ≤ 2 := by
          rw [circle_exp_dist_eq]
          have := Real.abs_sin_le_one (((p (φ m)).1 - (p (φ m)).2) / 2)
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / ((φ m : ℝ) + 1))
        have h4 : 1 / ((φ m : ℝ) + 1) * 2 = 2 / ((φ m : ℝ) + 1) := by ring
        linarith
      have hlim0 : Tendsto (fun m => (2 : ℝ) / ((φ m : ℝ) + 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => (2 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
          simpa [div_eq_mul_inv] using this
        exact h1.comp hφ_mono.tendsto_atTop
      exact le_of_tendsto_of_tendsto' hd_lim hlim0 hbound
    have hge : g s₀ = g t₀ := dist_le_zero.mp hd_zero
    -- Shift s₀ and t₀ into [a, a + 2π)
    let k₁ : ℤ := ⌊(s₀ - a) / (2 * Real.pi)⌋
    let k₂ : ℤ := ⌊(t₀ - a) / (2 * Real.pi)⌋
    let s₁ := s₀ - (k₁ : ℝ) * (2 * Real.pi)
    let t₁ := t₀ - (k₂ : ℝ) * (2 * Real.pi)
    have hs₁_in : s₁ ∈ Set.Ico a (a + 2 * Real.pi) := by
      constructor
      · have := mul_le_mul_of_nonneg_right (Int.floor_le ((s₀ - a) / (2 * Real.pi))) hpi2.le
        rw [div_mul_cancel₀ _ hpi2.ne'] at this; linarith
      · have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((s₀ - a) / (2 * Real.pi))) hpi2
        rw [div_mul_cancel₀ _ hpi2.ne'] at this; linarith
    have ht₁_in : t₁ ∈ Set.Ico a (a + 2 * Real.pi) := by
      constructor
      · have := mul_le_mul_of_nonneg_right (Int.floor_le ((t₀ - a) / (2 * Real.pi))) hpi2.le
        rw [div_mul_cancel₀ _ hpi2.ne'] at this; linarith
      · have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((t₀ - a) / (2 * Real.pi))) hpi2
        rw [div_mul_cancel₀ _ hpi2.ne'] at this; linarith
    have hgs₁ : g s₁ = g s₀ := by
      have hp := Function.Periodic.int_mul hg_per (-k₁) s₀
      simp only [Int.cast_neg, neg_mul] at hp; simpa [s₁, sub_eq_add_neg] using hp
    have hgt₁ : g t₁ = g t₀ := by
      have hp := Function.Periodic.int_mul hg_per (-k₂) t₀
      simp only [Int.cast_neg, neg_mul] at hp; simpa [t₁, sub_eq_add_neg] using hp
    have heq₁ : s₁ = t₁ := hinj s₁ hs₁_in t₁ ht₁_in (by rw [hgs₁, hgt₁, hge])
    have hdiff : t₀ - s₀ = ((k₂ - k₁ : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; simp only [s₁, t₁] at heq₁; linarith
    have hk_ne : k₂ - k₁ ≠ 0 := by
      intro h0; rw [h0] at hdiff; simp only [Int.cast_zero, zero_mul] at hdiff
      exact hst (by linarith)
    have habs_k : (1 : ℝ) ≤ |((k₂ - k₁ : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |k₂ - k₁| := Int.one_le_abs hk_ne
      exact_mod_cast this
    have habs_ts : 2 * Real.pi ≤ |t₀ - s₀| := by
      rw [hdiff, abs_mul, abs_of_pos hpi2]
      nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]

lemma bilipschitz_of_C1_close {g gp h hp : ℝ → Pt} {c : ℝ} (hc : 0 < c)
    (hgp_cont : Continuous gp) (hhp_cont : Continuous hp)
    (hg_deriv : ∀ t, HasDerivAt g (gp t) t) (hh_deriv : ∀ t, HasDerivAt h (hp t) t)
    (hbilip : ∀ s t : ℝ, c * dist (Circle.exp s) (Circle.exp t) ≤ dist (g s) (g t))
    (hclose : ∀ t, ‖hp t - gp t‖ ≤ c / (2 * Real.pi)) :
    ∀ s t : ℝ, |s - t| ≤ Real.pi →
      (c / 2) * dist (Circle.exp s) (Circle.exp t) ≤ dist (h s) (h t) := by
  intro s t hst
  have hftc : (h t - h s) - (g t - g s) = ∫ u in s..t, (hp u - gp u) := by
    have hd : ∀ u, HasDerivAt (fun x => h x - g x) (hp u - gp u) u := fun u =>
      (hh_deriv u).sub (hg_deriv u)
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((hhp_cont.sub hgp_cont).intervalIntegrable s t)
    rw [heq]; abel
  have hint_le : ‖∫ u in s..t, (hp u - gp u)‖ ≤ (c / (2 * Real.pi)) * |t - s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hclose u
  have hge := circle_exp_dist_ge s t hst
  have habs_le : |t - s| ≤ (Real.pi / 2) * dist (Circle.exp s) (Circle.exp t) := by
    rw [abs_sub_comm]
    have h1 := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    have h2 : (Real.pi / 2) * ((2 / Real.pi) * |s - t|) = |s - t| := by
      field_simp [Real.pi_ne_zero]
    linarith
  have herr : ‖(h t - h s) - (g t - g s)‖ ≤ (c / 4) * dist (Circle.exp s) (Circle.exp t) := by
    rw [hftc]
    calc ‖∫ u in s..t, (hp u - gp u)‖ ≤ (c / (2 * Real.pi)) * |t - s| := hint_le
      _ ≤ (c / (2 * Real.pi)) * ((Real.pi / 2) * dist (Circle.exp s) (Circle.exp t)) :=
          mul_le_mul_of_nonneg_left habs_le (by positivity)
      _ = (c / 4) * dist (Circle.exp s) (Circle.exp t) := by field_simp [Real.pi_ne_zero]; ring
  have htri : dist (g s) (g t) ≤ dist (h s) (h t) + ‖(h t - h s) - (g t - g s)‖ := by
    rw [dist_comm (g s), dist_comm (h s), dist_eq_norm, dist_eq_norm]
    have hdecomp : g t - g s = (h t - h s) - ((h t - h s) - (g t - g s)) := by abel
    calc ‖g t - g s‖ = ‖(h t - h s) - ((h t - h s) - (g t - g s))‖ := by conv_lhs => rw [hdecomp]
      _ ≤ ‖h t - h s‖ + ‖(h t - h s) - (g t - g s)‖ := norm_sub_le _ _
  have hbl := hbilip s t
  nlinarith [dist_nonneg (x := Circle.exp s) (y := Circle.exp t)]

/- =========================================================================
   SECTION 6: Final Assembly
   ========================================================================= -/

lemma approx_single_step (γ : Circle → Pt) (hγ : IsEmbedding γ) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Fin 2 → MvPolynomial (Fin 2) ℚ,
      let f (z : Circle) : Pt := WithLp.toLp 2 (fun i : Fin 2 =>
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![(z : ℂ).re, (z : ℂ).im] (P i))
      (∀ z : Circle, dist (f z) (γ z) < ε) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x y : Circle, c * dist x y ≤ dist (f x) (f y) := by
  obtain ⟨g, gp, a, hgp_cont, hg_per, hgp_per, hg_deriv, hgp_ne, hinj, hdist_γ⟩ :=
    smooth_simple_polygon γ hγ ε hε
  obtain ⟨c, hc_pos, hbilip⟩ :=
    bilipschitz_of_C1_embedded g gp a hgp_cont hg_per hg_deriv hgp_ne hinj
  let η : ℝ := min (ε / 2) (c / (2 * Real.pi))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨P, hh_close, hp, hhp_cont, hh_deriv, hhp_close⟩ :=
    rat_C1_approx g gp hg_per hgp_cont hgp_per hg_deriv η hη_pos
  let f (z : Circle) : Pt := WithLp.toLp 2 (fun i : Fin 2 =>
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![(z : ℂ).re, (z : ℂ).im] (P i))
  let h (t : ℝ) : Pt := WithLp.toLp 2 (fun i : Fin 2 =>
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![Real.cos t, Real.sin t] (P i))
  have hfh : ∀ t : ℝ, f (Circle.exp t) = h t := by
    intro t; simp only [f, h, circle_exp_re, circle_exp_im]
  refine ⟨P, fun z => ?_, c / 2, by positivity, fun x y => ?_⟩
  · obtain ⟨t, rfl⟩ := circle_exp_surj z
    change dist (f (Circle.exp t)) (γ (Circle.exp t)) < ε
    rw [hfh t]
    have h1 : dist (h t) (g t) < ε / 2 := by
      rw [dist_eq_norm]; exact (hh_close t).trans_le (min_le_left _ _)
    have h2 : dist (g t) (γ (Circle.exp t)) < ε / 2 := hdist_γ t
    linarith [dist_triangle (h t) (g t) (γ (Circle.exp t))]
  · obtain ⟨s, t, rfl, rfl, hst⟩ := circle_exp_rep_close x y
    change c / 2 * dist (Circle.exp s) (Circle.exp t) ≤ dist (f (Circle.exp s)) (f (Circle.exp t))
    rw [hfh s, hfh t]
    exact bilipschitz_of_C1_close hc_pos hgp_cont hhp_cont hg_deriv hh_deriv hbilip
      (fun u => (hhp_close u).le.trans (min_le_right _ _)) s t hst

theorem h1_proof : OMA.R_InscribedSquare_inscribed_rectangle_problem_R1_H2_R2.H1 := by
  intro γ hγ _ _ _
  have hstep : ∀ n : ℕ, ∃ P : Fin 2 → MvPolynomial (Fin 2) ℚ,
      let f (z : Circle) : Pt := WithLp.toLp 2 (fun i : Fin 2 =>
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![(z : ℂ).re, (z : ℂ).im] (P i))
      (∀ z : Circle, dist (f z) (γ z) < 1 / ((n : ℝ) + 1)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x y : Circle, c * dist x y ≤ dist (f x) (f y) :=
    fun n => approx_single_step γ hγ (1 / ((n : ℝ) + 1)) (by positivity)
  choose P hP_dist hP_chord using hstep
  refine ⟨P, ?_, hP_chord⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop N] with n hn z
  rw [dist_comm]
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  exact ((hP_dist n z).trans_le hle).trans hN

end InscribedSquarePolyApproxH1

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_rectangle_problem_R1_H2_R2.H1 :=
  InscribedSquarePolyApproxH1.h1_proof
