import OMAReductions.R_mo_454107_R1
import Mathlib

-- Credit: @longvvy

-- Credit: @bigdegenenergy

/-!
# Uniform bounds for Laguerre-Gaussian functions (`mo-454107.R1.H2`)

We prove Szegő's inequality `|L_k(u)| * exp(-u/2) ≤ 1` for all `k : ℕ` and
`u ≥ 0` via the Wigner-Hermite integral identity:
  `∫ t, He_k(t + a) * He_k(t - a) * exp(-t²/2) dt = k! * √(2π) * L_k(a²)`,
combined with `|xy| ≤ (x² + y²) / 2` and translation invariance.
Applying the three-term Laguerre recurrence twice then yields
  `u² * |L_k(u)| * exp(-u/2) ≤ 16 * (k + 1)²`.
-/

namespace OMA.P_mo_454107_R1_H2

open MeasureTheory Real Polynomial

noncomputable def laguerre (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)

/-- Real-valued probabilist's Hermite polynomial `He_n`. -/
private noncomputable def Hpoly (n : ℕ) : Polynomial ℝ :=
  (Polynomial.hermite n).map (Int.castRingHom ℝ)

private noncomputable def H (n : ℕ) (x : ℝ) : ℝ :=
  (Hpoly n).eval x

private lemma Hpoly_zero : Hpoly 0 = 1 := by
  simp [Hpoly]

private lemma Hpoly_succ (n : ℕ) :
    Hpoly (n + 1) = Polynomial.X * Hpoly n - (Hpoly n).derivative := by
  simp [Hpoly, Polynomial.hermite_succ, Polynomial.derivative_map]

private lemma H_zero (x : ℝ) : H 0 x = 1 := by
  simp [H, Hpoly_zero]

private lemma H_succ (n : ℕ) (x : ℝ) :
    H (n + 1) x = x * H n x - (Hpoly n).derivative.eval x := by
  simp [H, Hpoly_succ]

private lemma deriv_Hpoly_succ (n : ℕ) :
    (Hpoly (n + 1)).derivative = Polynomial.C ((n + 1 : ℕ) : ℝ) * Hpoly n := by
  induction n with
  | zero =>
    simp [Hpoly_succ, Hpoly_zero]
  | succ n ih =>
    rw [Hpoly_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih]
    rw [derivative_mul, derivative_C, zero_mul, zero_add]
    have hstep :
        Hpoly (n + 1) + Polynomial.X * (Polynomial.C ((n + 1 : ℕ) : ℝ) * Hpoly n) -
          Polynomial.C ((n + 1 : ℕ) : ℝ) * (Hpoly n).derivative =
        Hpoly (n + 1) + Polynomial.C ((n + 1 : ℕ) : ℝ) *
          (Polynomial.X * Hpoly n - (Hpoly n).derivative) := by
      ring
    rw [hstep, ← Hpoly_succ n]
    have hc : (1 : Polynomial ℝ) + Polynomial.C ((n + 1 : ℕ) : ℝ) =
        Polynomial.C ((n + 2 : ℕ) : ℝ) := by
      rw [← map_one Polynomial.C, ← map_add]
      congr 1
      push_cast
      ring
    calc
      Hpoly (n + 1) + Polynomial.C ((n + 1 : ℕ) : ℝ) * Hpoly (n + 1)
          = (1 + Polynomial.C ((n + 1 : ℕ) : ℝ)) * Hpoly (n + 1) := by ring
      _ = Polynomial.C ((n + 2 : ℕ) : ℝ) * Hpoly (n + 1) := by rw [hc]

private lemma hasDerivAt_H_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (H (n + 1)) (((n + 1 : ℕ) : ℝ) * H n x) x := by
  have hd := (Hpoly (n + 1)).hasDerivAt x
  rw [deriv_Hpoly_succ, eval_mul, eval_C] at hd
  exact hd

private lemma hasDerivAt_H_mul_gaussian (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => H n t * Real.exp (-(t ^ 2 / 2)))
      (-H (n + 1) x * Real.exp (-(x ^ 2 / 2))) x := by
  have h1 : HasDerivAt (H n) ((Hpoly n).derivative.eval x) x := (Hpoly n).hasDerivAt x
  have h2 : HasDerivAt (fun t => Real.exp (-(t ^ 2 / 2)))
      (-x * Real.exp (-(x ^ 2 / 2))) x := by
    have hpow : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hneg := (hp.div_const 2).neg
      have hval : -(2 * x / 2) = -x := by ring
      rw [hval] at hneg
      exact hneg
    have hexp := hpow.exp
    rw [mul_comm] at hexp
    exact hexp
  have hmul := h1.fun_mul h2
  have hval : (Hpoly n).derivative.eval x * Real.exp (-(x ^ 2 / 2)) +
      H n x * (-x * Real.exp (-(x ^ 2 / 2))) =
      -H (n + 1) x * Real.exp (-(x ^ 2 / 2)) := by
    rw [H_succ]
    ring
  rw [hval] at hmul
  exact hmul

private lemma H_add_appell (n : ℕ) (t a : ℝ) :
    H n (t + a) = ∑ j ∈ Finset.range (n + 1),
      (Nat.choose n j : ℝ) * a ^ (n - j) * H j t := by
  induction n generalizing a with
  | zero =>
    simp [H_zero]
  | succ n ih =>
    let g : ℝ → ℝ := fun s =>
      H (n + 1) (t + s) - ∑ j ∈ Finset.range (n + 2),
        (Nat.choose (n + 1) j : ℝ) * s ^ (n + 1 - j) * H j t
    have hg0 : g 0 = 0 := by
      dsimp [g]
      rw [add_zero]
      have hsum : ∑ j ∈ Finset.range (n + 2),
          (Nat.choose (n + 1) j : ℝ) * (0 : ℝ) ^ (n + 1 - j) * H j t = H (n + 1) t := by
        rw [Finset.sum_eq_single (n + 1)]
        · simp
        · intro j hj hne
          have hlt : j < n + 1 := by
            have := Finset.mem_range.mp hj
            omega
          have hsub : n + 1 - j ≠ 0 := by omega
          simp [zero_pow hsub]
        · simp
      rw [hsum, sub_self]
    have hderiv : ∀ s : ℝ, HasDerivAt g 0 s := by
      intro s
      have h1 : HasDerivAt (fun u => H (n + 1) (t + u)) (((n + 1 : ℕ) : ℝ) * H n (t + s)) s := by
        have hcomp := (hasDerivAt_H_succ n (t + s)).comp s ((hasDerivAt_id s).const_add t)
        rw [mul_one] at hcomp
        exact hcomp
      have h2 : HasDerivAt (fun u => ∑ j ∈ Finset.range (n + 2),
            (Nat.choose (n + 1) j : ℝ) * u ^ (n + 1 - j) * H j t)
          (∑ j ∈ Finset.range (n + 2),
            (Nat.choose (n + 1) j : ℝ) * (((n + 1 - j : ℕ) : ℝ) * s ^ (n + 1 - j - 1)) * H j t)
          s := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        have hp : HasDerivAt (fun u : ℝ => u ^ (n + 1 - j))
            (((n + 1 - j : ℕ) : ℝ) * s ^ (n + 1 - j - 1)) s :=
          hasDerivAt_pow (n + 1 - j) s
        have hm1 := hp.const_mul (Nat.choose (n + 1) j : ℝ)
        have hm2 := hm1.mul_const (H j t)
        simpa [mul_assoc] using hm2
      have hsub := h1.fun_sub h2
      have hzero_val : ((n + 1 : ℕ) : ℝ) * H n (t + s) -
          ∑ j ∈ Finset.range (n + 2),
            (Nat.choose (n + 1) j : ℝ) * (((n + 1 - j : ℕ) : ℝ) * s ^ (n + 1 - j - 1)) * H j t = 0 := by
        rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
        rw [ih s, Finset.mul_sum]
        have hsum_eq : ∑ j ∈ Finset.range (n + 1),
              ((n + 1 : ℕ) : ℝ) * ((Nat.choose n j : ℝ) * s ^ (n - j) * H j t) =
            ∑ j ∈ Finset.range (n + 1),
              (Nat.choose (n + 1) j : ℝ) * (((n + 1 - j : ℕ) : ℝ) * s ^ (n + 1 - j - 1)) * H j t := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub1 : n + 1 - j - 1 = n - j := by omega
          rw [hsub1]
          have hbinom : (n + 1) * Nat.choose n j = Nat.choose (n + 1) j * (n + 1 - j) := by
            have hstep := Nat.add_one_mul_choose_eq n (n - j)
            rw [Nat.choose_symm_of_eq_add (by omega : n = n - j + j)] at hstep
            have hidx : n - j + 1 = n + 1 - j := by omega
            rw [hidx] at hstep
            rw [Nat.choose_symm_of_eq_add (by omega : n + 1 = n + 1 - j + j)] at hstep
            linarith
          have hbinomR : ((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ) =
              (Nat.choose (n + 1) j : ℝ) * ((n + 1 - j : ℕ) : ℝ) := by
            exact_mod_cast hbinom
          calc
            ((n + 1 : ℕ) : ℝ) * ((Nat.choose n j : ℝ) * s ^ (n - j) * H j t)
                = (((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ)) * s ^ (n - j) * H j t := by ring
            _ = ((Nat.choose (n + 1) j : ℝ) * ((n + 1 - j : ℕ) : ℝ)) * s ^ (n - j) * H j t := by
                  rw [hbinomR]
            _ = (Nat.choose (n + 1) j : ℝ) * (((n + 1 - j : ℕ) : ℝ) * s ^ (n - j)) * H j t := by
                  ring
        rw [hsum_eq, sub_self]
      rw [hzero_val] at hsub
      exact hsub
    have hconst : g a = g 0 :=
      is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
        (fun s => (hderiv s).deriv) a 0
    have hga : g a = 0 := hconst.trans hg0
    dsimp [g] at hga
    linarith

private lemma integrable_pow_mul_gaussian (m : ℕ) :
    Integrable (fun t : ℝ => t ^ m * Real.exp (-(t ^ 2 / 2))) := by
  have hbase : Integrable (fun t : ℝ => Real.exp (-(1 / 4 : ℝ) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  let C : ℝ := 2 * ((4 : ℝ) ^ m * (Nat.factorial m : ℝ)) + 1
  refine (hbase.const_mul C).mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hexp_split : Real.exp (-(t ^ 2 / 2)) =
      Real.exp (-(1 / 4 : ℝ) * t ^ 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_split, ← mul_assoc]
  have hbound : |t| ^ m * Real.exp (-(1 / 4 : ℝ) * t ^ 2) ≤ C := by
    have hle1 : |t| ^ m ≤ (1 + t ^ 2) ^ m := by
      have h1 : |t| ≤ 1 + t ^ 2 := by
        nlinarith [sq_nonneg (|t| - 1), sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg t) h1 m
    have h2 : (1 + t ^ 2) ^ m = ((4 : ℝ) ^ m) * ((1 / 4 : ℝ) * (1 + t ^ 2)) ^ m := by
      rw [← mul_pow]
      congr 1
      ring
    have hterm : ((1 / 4 : ℝ) * (1 + t ^ 2)) ^ m / (Nat.factorial m : ℝ) ≤
        Real.exp ((1 / 4 : ℝ) * (1 + t ^ 2)) := by
      have hnn : 0 ≤ (1 / 4 : ℝ) * (1 + t ^ 2) := by positivity
      have hsum := Real.sum_le_exp_of_nonneg hnn (m + 1)
      have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
      have hsingle := Finset.single_le_sum (f := fun i => ((1 / 4 : ℝ) * (1 + t ^ 2)) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) hmem
      exact hsingle.trans hsum
    have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
    have hpow_le : ((1 / 4 : ℝ) * (1 + t ^ 2)) ^ m ≤
        (Nat.factorial m : ℝ) * Real.exp ((1 / 4 : ℝ) * (1 + t ^ 2)) := by
      have hmul := (div_le_iff₀ hfact_pos).mp hterm
      linarith
    have hexp_mul : Real.exp ((1 / 4 : ℝ) * (1 + t ^ 2)) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) =
        Real.exp (1 / 4 : ℝ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_quarter : Real.exp (1 / 4 : ℝ) ≤ 2 := by
      have h1 := Real.exp_one_lt_d9
      have hsq : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        norm_num
      by_contra hgt
      push Not at hgt
      have hgt2 : (4 : ℝ) < (Real.exp (1 / 4 : ℝ)) ^ 2 := by nlinarith
      have hgt4 : (16 : ℝ) < (Real.exp (1 / 4 : ℝ)) ^ 4 := by nlinarith
      linarith
    calc
      |t| ^ m * Real.exp (-(1 / 4 : ℝ) * t ^ 2)
          ≤ (1 + t ^ 2) ^ m * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
            gcongr
      _ = (4 : ℝ) ^ m * ((1 / 4 : ℝ) * (1 + t ^ 2)) ^ m * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
            rw [h2]
      _ ≤ (4 : ℝ) ^ m * ((Nat.factorial m : ℝ) * Real.exp ((1 / 4 : ℝ) * (1 + t ^ 2))) *
            Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
            gcongr
      _ = (4 : ℝ) ^ m * (Nat.factorial m : ℝ) *
            (Real.exp ((1 / 4 : ℝ) * (1 + t ^ 2)) * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) := by
            ring
      _ = (4 : ℝ) ^ m * (Nat.factorial m : ℝ) * Real.exp (1 / 4 : ℝ) := by
            rw [hexp_mul]
      _ ≤ (4 : ℝ) ^ m * (Nat.factorial m : ℝ) * 2 := by
            gcongr
      _ ≤ C := by
            dsimp [C]
            linarith
  exact mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le

private lemma integrable_poly_mul_gaussian (p : Polynomial ℝ) :
    Integrable (fun t : ℝ => p.eval t * Real.exp (-(t ^ 2 / 2))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hrew : (fun t : ℝ => (p + q).eval t * Real.exp (-(t ^ 2 / 2))) =
        fun t => p.eval t * Real.exp (-(t ^ 2 / 2)) + q.eval t * Real.exp (-(t ^ 2 / 2)) := by
      ext t
      simp [add_mul]
    rw [hrew]
    exact hp.add hq
  | monomial n a =>
    have hrew : (fun t : ℝ => (Polynomial.monomial n a).eval t * Real.exp (-(t ^ 2 / 2))) =
        fun t => a * (t ^ n * Real.exp (-(t ^ 2 / 2))) := by
      ext t
      simp [mul_assoc]
    rw [hrew]
    exact (integrable_pow_mul_gaussian n).const_mul a

private lemma integrable_H_mul_H_gaussian (m n : ℕ) :
    Integrable (fun t : ℝ => H m t * H n t * Real.exp (-(t ^ 2 / 2))) := by
  have hrew : (fun t : ℝ => H m t * H n t * Real.exp (-(t ^ 2 / 2))) =
      fun t => (Hpoly m * Hpoly n).eval t * Real.exp (-(t ^ 2 / 2)) := by
    ext t
    simp [H]
  rw [hrew]
  exact integrable_poly_mul_gaussian (Hpoly m * Hpoly n)

private lemma integral_H_mul_H_gaussian (m n : ℕ) :
    ∫ t : ℝ, H m t * H n t * Real.exp (-(t ^ 2 / 2)) =
      if m = n then (Nat.factorial m : ℝ) * Real.sqrt (2 * Real.pi) else 0 := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp only [↓reduceIte, Nat.factorial_zero, Nat.cast_one, one_mul, H_zero, mul_one]
      have hrew : (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) =
          fun t => Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
        ext t
        congr 1
        ring
      rw [hrew, integral_gaussian]
      congr 1
      ring
    | succ n =>
      simp only [Nat.zero_ne_add_one, ↓reduceIte, H_zero, one_mul]
      have hzero := integral_eq_zero_of_hasDerivAt_of_integrable
        (f := fun t => H n t * Real.exp (-(t ^ 2 / 2)))
        (f' := fun t => -H (n + 1) t * Real.exp (-(t ^ 2 / 2)))
        (fun t => hasDerivAt_H_mul_gaussian n t)
        (by
          have h1 := integrable_H_mul_H_gaussian 0 (n + 1)
          have hrew : (fun t : ℝ => -H (n + 1) t * Real.exp (-(t ^ 2 / 2))) =
              fun t => -(H 0 t * H (n + 1) t * Real.exp (-(t ^ 2 / 2))) := by
            ext t
            simp [H_zero]
          rw [hrew]
          exact h1.neg)
        (by
          have h1 := integrable_H_mul_H_gaussian 0 n
          simpa [H_zero] using h1)
      have hneg : (∫ t : ℝ, -H (n + 1) t * Real.exp (-(t ^ 2 / 2))) =
          -(∫ t : ℝ, H (n + 1) t * Real.exp (-(t ^ 2 / 2))) := by
        simp_rw [neg_mul]
        exact integral_neg _
      linarith
  | succ m ih =>
    cases n with
    | zero =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      have hcomm : (fun t : ℝ => H (m + 1) t * H 0 t * Real.exp (-(t ^ 2 / 2))) =
          fun t => H 0 t * H (m + 1) t * Real.exp (-(t ^ 2 / 2)) := by
        ext t
        ring
      rw [hcomm]
      have hzero := integral_eq_zero_of_hasDerivAt_of_integrable
        (f := fun t => H m t * Real.exp (-(t ^ 2 / 2)))
        (f' := fun t => -H (m + 1) t * Real.exp (-(t ^ 2 / 2)))
        (fun t => hasDerivAt_H_mul_gaussian m t)
        (by
          have h1 := integrable_H_mul_H_gaussian 0 (m + 1)
          have hrew : (fun t : ℝ => -H (m + 1) t * Real.exp (-(t ^ 2 / 2))) =
              fun t => -(H 0 t * H (m + 1) t * Real.exp (-(t ^ 2 / 2))) := by
            ext t
            simp [H_zero]
          rw [hrew]
          exact h1.neg)
        (by
          have h1 := integrable_H_mul_H_gaussian 0 m
          simpa [H_zero] using h1)
      have hneg : (∫ t : ℝ, -H (m + 1) t * Real.exp (-(t ^ 2 / 2))) =
          -(∫ t : ℝ, H 0 t * H (m + 1) t * Real.exp (-(t ^ 2 / 2))) := by
        simp_rw [H_zero, one_mul, neg_mul]
        exact integral_neg _
      linarith
    | succ n =>
      have hzero := integral_eq_zero_of_hasDerivAt_of_integrable
        (f := fun t => H (m + 1) t * (H n t * Real.exp (-(t ^ 2 / 2))))
        (f' := fun t => (((m + 1 : ℕ) : ℝ) * H m t) * (H n t * Real.exp (-(t ^ 2 / 2))) +
          H (m + 1) t * (-H (n + 1) t * Real.exp (-(t ^ 2 / 2))))
        (fun t => (hasDerivAt_H_succ m t).mul (hasDerivAt_H_mul_gaussian n t))
        (by
          have h1 : Integrable (fun t => (((m + 1 : ℕ) : ℝ) * H m t) * (H n t * Real.exp (-(t ^ 2 / 2)))) := by
            have hrew : (fun t => (((m + 1 : ℕ) : ℝ) * H m t) * (H n t * Real.exp (-(t ^ 2 / 2)))) =
                fun t => ((m + 1 : ℕ) : ℝ) * (H m t * H n t * Real.exp (-(t ^ 2 / 2))) := by
              ext t; ring
            rw [hrew]
            exact (integrable_H_mul_H_gaussian m n).const_mul _
          have h2 : Integrable (fun t => H (m + 1) t * (-H (n + 1) t * Real.exp (-(t ^ 2 / 2)))) := by
            have hrew : (fun t => H (m + 1) t * (-H (n + 1) t * Real.exp (-(t ^ 2 / 2)))) =
                fun t => -(H (m + 1) t * H (n + 1) t * Real.exp (-(t ^ 2 / 2))) := by
              ext t; ring
            rw [hrew]
            exact (integrable_H_mul_H_gaussian (m + 1) (n + 1)).neg
          exact h1.add h2)
        (by
          have hrew : (fun t => H (m + 1) t * (H n t * Real.exp (-(t ^ 2 / 2)))) =
              fun t => H (m + 1) t * H n t * Real.exp (-(t ^ 2 / 2)) := by
            ext t; ring
          rw [hrew]
          exact integrable_H_mul_H_gaussian (m + 1) n)
      have h1int : Integrable (fun t => ((m + 1 : ℕ) : ℝ) * (H m t * H n t * Real.exp (-(t ^ 2 / 2)))) :=
        (integrable_H_mul_H_gaussian m n).const_mul _
      have h2int : Integrable (fun t => H (m + 1) t * H (n + 1) t * Real.exp (-(t ^ 2 / 2))) :=
        integrable_H_mul_H_gaussian (m + 1) (n + 1)
      have hsplit : (∫ t : ℝ, (((m + 1 : ℕ) : ℝ) * H m t) * (H n t * Real.exp (-(t ^ 2 / 2))) +
            H (m + 1) t * (-H (n + 1) t * Real.exp (-(t ^ 2 / 2)))) =
          ((m + 1 : ℕ) : ℝ) * (∫ t : ℝ, H m t * H n t * Real.exp (-(t ^ 2 / 2))) -
            ∫ t : ℝ, H (m + 1) t * H (n + 1) t * Real.exp (-(t ^ 2 / 2)) := by
        have hrew : (fun t : ℝ => (((m + 1 : ℕ) : ℝ) * H m t) * (H n t * Real.exp (-(t ^ 2 / 2))) +
              H (m + 1) t * (-H (n + 1) t * Real.exp (-(t ^ 2 / 2)))) =
            fun t => ((m + 1 : ℕ) : ℝ) * (H m t * H n t * Real.exp (-(t ^ 2 / 2))) -
              (H (m + 1) t * H (n + 1) t * Real.exp (-(t ^ 2 / 2))) := by
          ext t; ring
        rw [hrew, integral_sub h1int h2int, integral_const_mul]
      have hrec : ∫ t : ℝ, H (m + 1) t * H (n + 1) t * Real.exp (-(t ^ 2 / 2)) =
          ((m + 1 : ℕ) : ℝ) * ∫ t : ℝ, H m t * H n t * Real.exp (-(t ^ 2 / 2)) := by
        linarith
      rw [hrec, ih n]
      by_cases hmn : m = n
      · subst hmn
        simp [Nat.factorial_succ, mul_assoc]
      · simp [hmn]

private lemma integral_H_shift_eq_laguerre (k : ℕ) (a : ℝ) :
    ∫ t : ℝ, H k (t + a) * H k (t - a) * Real.exp (-(t ^ 2 / 2)) =
      (Nat.factorial k : ℝ) * Real.sqrt (2 * Real.pi) * laguerre k (a ^ 2) := by
  have hexpand : ∀ t : ℝ, H k (t + a) * H k (t - a) * Real.exp (-(t ^ 2 / 2)) =
      ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℝ) * a ^ (k - j) * ((Nat.choose k m : ℝ) * (-a) ^ (k - m))) *
          (H j t * H m t * Real.exp (-(t ^ 2 / 2))) := by
    intro t
    have h1 := H_add_appell k t a
    have h2 := H_add_appell k t (-a)
    rw [show t - a = t + (-a) by ring, h1, h2]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum]
  · have hinner : ∀ j ∈ Finset.range (k + 1),
        (∫ t : ℝ, ∑ m ∈ Finset.range (k + 1),
            ((Nat.choose k j : ℝ) * a ^ (k - j) * ((Nat.choose k m : ℝ) * (-a) ^ (k - m))) *
              (H j t * H m t * Real.exp (-(t ^ 2 / 2)))) =
        (Nat.choose k j : ℝ) ^ 2 * (-1 : ℝ) ^ (k - j) * (a ^ 2) ^ (k - j) *
          ((Nat.factorial j : ℝ) * Real.sqrt (2 * Real.pi)) := by
      intro j hj
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul, integral_H_mul_H_gaussian]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          have hpow : a ^ (k - j) * (-a) ^ (k - j) = (-1 : ℝ) ^ (k - j) * (a ^ 2) ^ (k - j) := by
            rw [neg_eq_neg_one_mul, mul_pow]
            ring
          calc
            (Nat.choose k j : ℝ) * a ^ (k - j) * ((Nat.choose k j : ℝ) * (-a) ^ (k - j)) *
                ((Nat.factorial j : ℝ) * Real.sqrt (2 * Real.pi))
                = (Nat.choose k j : ℝ) ^ 2 * (a ^ (k - j) * (-a) ^ (k - j)) *
                    ((Nat.factorial j : ℝ) * Real.sqrt (2 * Real.pi)) := by ring
            _ = (Nat.choose k j : ℝ) ^ 2 * ((-1 : ℝ) ^ (k - j) * (a ^ 2) ^ (k - j)) *
                    ((Nat.factorial j : ℝ) * Real.sqrt (2 * Real.pi)) := by rw [hpow]
            _ = (Nat.choose k j : ℝ) ^ 2 * (-1 : ℝ) ^ (k - j) * (a ^ 2) ^ (k - j) *
                    ((Nat.factorial j : ℝ) * Real.sqrt (2 * Real.pi)) := by ring
        · intro m _ hmj
          have hne : j ≠ m := hmj.symm
          simp [hne]
        · intro hnot
          exact absurd hj hnot
      · intro m _
        exact (integrable_H_mul_H_gaussian j m).const_mul _
    rw [Finset.sum_congr rfl hinner]
    rw [← Finset.sum_range_reflect]
    unfold laguerre
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsub : k - (k - r) = r := Nat.sub_sub_self hrle
    have hch_symm : Nat.choose k (k - r) = Nat.choose k r := Nat.choose_symm hrle
    have hch_fact : (Nat.choose k r : ℝ) * (Nat.factorial r : ℝ) * (Nat.factorial (k - r) : ℝ) =
        (Nat.factorial k : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hrle
      exact_mod_cast hnat
    have hfact_pos : (Nat.factorial r : ℝ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    rw [hsub, hch_symm]
    field_simp [hfact_pos]
    rw [← hch_fact]
    ring
  · intro j _
    refine integrable_finsetSum _ fun m _ => ?_
    exact (integrable_H_mul_H_gaussian j m).const_mul _

lemma szego_bound (k : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    |laguerre k u| * Real.exp (-(u / 2)) ≤ 1 := by
  let a : ℝ := Real.sqrt u
  have ha2 : a ^ 2 = u := Real.sq_sqrt hu
  have hnorm_pos : 0 < (Nat.factorial k : ℝ) * Real.sqrt (2 * Real.pi) := by positivity
  have hid := integral_H_shift_eq_laguerre k a
  rw [ha2] at hid
  have hmul_eq : (Nat.factorial k : ℝ) * Real.sqrt (2 * Real.pi) *
      (laguerre k u * Real.exp (-(u / 2))) =
      ∫ t : ℝ, (H k (t + a) * Real.exp (-((t + a) ^ 2 / 4))) *
        (H k (t - a) * Real.exp (-((t - a) ^ 2 / 4))) := by
    calc
      (Nat.factorial k : ℝ) * Real.sqrt (2 * Real.pi) * (laguerre k u * Real.exp (-(u / 2)))
          = Real.exp (-(u / 2)) * ((Nat.factorial k : ℝ) * Real.sqrt (2 * Real.pi) * laguerre k u) := by
              ring
      _ = Real.exp (-(u / 2)) * ∫ t : ℝ, H k (t + a) * H k (t - a) * Real.exp (-(t ^ 2 / 2)) := by
              rw [hid]
      _ = ∫ t : ℝ, Real.exp (-(u / 2)) * (H k (t + a) * H k (t - a) * Real.exp (-(t ^ 2 / 2))) := by
              rw [integral_const_mul]
      _ = ∫ t : ℝ, (H k (t + a) * Real.exp (-((t + a) ^ 2 / 4))) *
            (H k (t - a) * Real.exp (-((t - a) ^ 2 / 4))) := by
              congr 1 with t
              have hexp : Real.exp (-(u / 2)) * Real.exp (-(t ^ 2 / 2)) =
                  Real.exp (-((t + a) ^ 2 / 4)) * Real.exp (-((t - a) ^ 2 / 4)) := by
                rw [← Real.exp_add, ← Real.exp_add]
                congr 1
                rw [← ha2]
                ring
              calc
                Real.exp (-(u / 2)) * (H k (t + a) * H k (t - a) * Real.exp (-(t ^ 2 / 2)))
                    = H k (t + a) * H k (t - a) * (Real.exp (-(u / 2)) * Real.exp (-(t ^ 2 / 2))) := by ring
                _ = H k (t + a) * H k (t - a) *
                      (Real.exp (-((t + a) ^ 2 / 4)) * Real.exp (-((t - a) ^ 2 / 4))) := by rw [hexp]
                _ = (H k (t + a) * Real.exp (-((t + a) ^ 2 / 4))) *
                      (H k (t - a) * Real.exp (-((t - a) ^ 2 / 4))) := by ring
  let f1 : ℝ → ℝ := fun t => H k (t + a) * Real.exp (-((t + a) ^ 2 / 4))
  let f2 : ℝ → ℝ := fun t => H k (t - a) * Real.exp (-((t - a) ^ 2 / 4))
  have hf1_sq_int : Integrable (fun t => (f1 t) ^ 2) := by
    have hrew : (fun t => (f1 t) ^ 2) = fun t => (fun s => H k s * H k s * Real.exp (-(s ^ 2 / 2))) (t + a) := by
      ext t
      dsimp [f1]
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 1
      · ring
      · congr 1
        ring
    rw [hrew]
    exact ((measurePreserving_add_right volume a).integrable_comp_emb
      (MeasurableEquiv.addRight a).measurableEmbedding).mpr (integrable_H_mul_H_gaussian k k)
  have hf2_sq_int : Integrable (fun t => (f2 t) ^ 2) := by
    have hrew : (fun t => (f2 t) ^ 2) = fun t => (fun s => H k s * H k s * Real.exp (-(s ^ 2 / 2))) (t + (-a)) := by
      ext t
      dsimp [f2]
      rw [show t - a = t + (-a) by ring, mul_pow, ← Real.exp_nat_mul]
      congr 1
      · ring
      · congr 1
        ring
    rw [hrew]
    exact ((measurePreserving_add_right volume (-a)).integrable_comp_emb
      (MeasurableEquiv.addRight (-a)).measurableEmbedding).mpr (integrable_H_mul_H_gaussian k k)
  have hf12_int : Integrable (fun t => |f1 t * f2 t|) := by
    refine ((hf1_sq_int.add hf2_sq_int).div_const 2).mono' (by
      have hcont : Continuous (fun t => |f1 t * f2 t|) := by
        dsimp [f1, f2, H]
        fun_prop
      exact hcont.aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    simp only [Pi.add_apply]
    have hsq : 0 ≤ (|f1 t| - |f2 t|) ^ 2 := sq_nonneg _
    rw [abs_mul]
    nlinarith [sq_abs (f1 t), sq_abs (f2 t)]
  have hint_f1 : ∫ t : ℝ, (f1 t) ^ 2 = (Nat.factorial k : ℝ) * Real.sqrt (2 * Real.pi) := by
    have hrew : (fun t => (f1 t) ^ 2) = fun t => (fun s => H k s * H k s * Real.exp (-(s ^ 2 / 2))) (t + a) := by
      ext t
      dsimp [f1]
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 1
      · ring
      · congr 1
        ring
    rw [hrew, integral_add_right_eq_self (fun s => H k s * H k s * Real.exp (-(s ^ 2 / 2))) a]
    simpa using integral_H_mul_H_gaussian k k
  have hint_f2 : ∫ t : ℝ, (f2 t) ^ 2 = (Nat.factorial k : ℝ) * Real.sqrt (2 * Real.pi) := by
    have hrew : (fun t => (f2 t) ^ 2) = fun t => (fun s => H k s * H k s * Real.exp (-(s ^ 2 / 2))) (t + (-a)) := by
      ext t
      dsimp [f2]
      rw [show t - a = t + (-a) by ring, mul_pow, ← Real.exp_nat_mul]
      congr 1
      · ring
      · congr 1
        ring
    rw [hrew, integral_add_right_eq_self (fun s => H k s * H k s * Real.exp (-(s ^ 2 / 2))) (-a)]
    simpa using integral_H_mul_H_gaussian k k
  have hle : (Nat.factorial k : ℝ) * Real.sqrt (2 * Real.pi) *
      (|laguerre k u| * Real.exp (-(u / 2))) ≤
      (Nat.factorial k : ℝ) * Real.sqrt (2 * Real.pi) := by
    have habs_lhs : |(Nat.factorial k : ℝ) * Real.sqrt (2 * Real.pi) *
        (laguerre k u * Real.exp (-(u / 2)))| =
        (Nat.factorial k : ℝ) * Real.sqrt (2 * Real.pi) * (|laguerre k u| * Real.exp (-(u / 2))) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
    rw [← habs_lhs, hmul_eq]
    calc
      |∫ t : ℝ, f1 t * f2 t|
          = ‖∫ t : ℝ, f1 t * f2 t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t : ℝ, ‖f1 t * f2 t‖ := norm_integral_le_integral_norm _
      _ = ∫ t : ℝ, |f1 t * f2 t| := by simp only [Real.norm_eq_abs]
      _ ≤ ∫ t : ℝ, ((f1 t) ^ 2 + (f2 t) ^ 2) / 2 := by
            refine integral_mono hf12_int ((hf1_sq_int.add hf2_sq_int).div_const 2) fun t => ?_
            rw [abs_mul]
            nlinarith [sq_nonneg (|f1 t| - |f2 t|), sq_abs (f1 t), sq_abs (f2 t)]
      _ = ((∫ t : ℝ, (f1 t) ^ 2) + ∫ t : ℝ, (f2 t) ^ 2) / 2 := by
            rw [integral_div, integral_add hf1_sq_int hf2_sq_int]
      _ = (Nat.factorial k : ℝ) * Real.sqrt (2 * Real.pi) := by
            rw [hint_f1, hint_f2]
            ring
  nlinarith

private lemma laguerre_zero_mul (u : ℝ) :
    u * laguerre 0 u = laguerre 0 u - laguerre 1 u := by
  simp [laguerre, Finset.sum_range_succ]

private lemma laguerre_recurrence (k : ℕ) (u : ℝ) :
    u * laguerre (k + 1) u =
      (2 * ((k + 1 : ℕ) : ℝ) + 1) * laguerre (k + 1) u -
        ((k + 2 : ℕ) : ℝ) * laguerre (k + 2) u -
        ((k + 1 : ℕ) : ℝ) * laguerre k u := by
  let term : ℕ → ℕ → ℝ := fun n j =>
    (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) * u ^ j / (Nat.factorial j : ℝ)
  have hlag : ∀ n : ℕ, laguerre n u = ∑ j ∈ Finset.range (n + 1), term n j := fun n => rfl
  have hpad : ∀ n m : ℕ, n ≤ m → laguerre n u = ∑ j ∈ Finset.range (m + 1), term n j := by
    intro n m hnm
    rw [hlag n]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnm)) fun j _ hnot => ?_
    have hgt : n < j := by
      have := Finset.mem_range.not.mp hnot
      omega
    simp [term, Nat.choose_eq_zero_of_lt hgt]
  rw [hpad (k + 1) (k + 2) (by omega), hpad (k + 2) (k + 2) le_rfl, hpad k (k + 2) (by omega)]
  have hlhs : u * ∑ j ∈ Finset.range (k + 3), term (k + 1) j =
      ∑ j ∈ Finset.range (k + 3), (if j = 0 then (0 : ℝ) else u * term (k + 1) (j - 1)) := by
    rw [Finset.mul_sum]
    have hlast : u * term (k + 1) (k + 2) = 0 := by
      simp [term]
    rw [Finset.sum_range_succ, hlast, add_zero]
    conv_rhs => rw [Finset.sum_range_succ']
    rw [if_pos rfl, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
  rw [hlhs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases j with
  | zero =>
    simp [term]
    ring
  | succ j =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    dsimp [term]
    have hfact_ne : (Nat.factorial (j + 1) : ℝ) ≠ 0 := by positivity
    have hfact_j_ne : (Nat.factorial j : ℝ) ≠ 0 := by positivity
    have hfact_succ : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
      exact_mod_cast Nat.factorial_succ j
    -- Pure binomial identity:
    -- (2k+3) C(k+1, j+1) - (k+2) C(k+2, j+1) - (k+1) C(k, j+1) = - (j+1) C(k+1, j)
    have hbinom_int :
        ((2 * (k + 1) + 1 : ℤ) * (Nat.choose (k + 1) (j + 1) : ℤ) -
          ((k + 2 : ℕ) : ℤ) * (Nat.choose (k + 2) (j + 1) : ℤ) -
          ((k + 1 : ℕ) : ℤ) * (Nat.choose k (j + 1) : ℤ)) =
        -((j + 1 : ℕ) : ℤ) * (Nat.choose (k + 1) j : ℤ) := by
      have h1 : Nat.choose (k + 2) (j + 1) = Nat.choose (k + 1) j + Nat.choose (k + 1) (j + 1) :=
        Nat.choose_succ_succ (k + 1) j
      have h2 : (j + 1) * Nat.choose (k + 1) (j + 1) = (k + 1) * Nat.choose k j := by
        have := Nat.add_one_mul_choose_eq k j
        linarith
      have h3 : Nat.choose (k + 1) (j + 1) = Nat.choose k j + Nat.choose k (j + 1) :=
        Nat.choose_succ_succ k j
      have h4 : (j + 1) * Nat.choose (k + 2) (j + 1) = (k + 2) * Nat.choose (k + 1) j := by
        have := Nat.add_one_mul_choose_eq (k + 1) j
        linarith
      have h1z : (Nat.choose (k + 2) (j + 1) : ℤ) =
          (Nat.choose (k + 1) j : ℤ) + (Nat.choose (k + 1) (j + 1) : ℤ) := by exact_mod_cast h1
      have h2z : ((j + 1 : ℕ) : ℤ) * (Nat.choose (k + 1) (j + 1) : ℤ) =
          ((k + 1 : ℕ) : ℤ) * (Nat.choose k j : ℤ) := by exact_mod_cast h2
      have h3z : (Nat.choose (k + 1) (j + 1) : ℤ) =
          (Nat.choose k j : ℤ) + (Nat.choose k (j + 1) : ℤ) := by exact_mod_cast h3
      have h4z : ((j + 1 : ℕ) : ℤ) * (Nat.choose (k + 2) (j + 1) : ℤ) =
          ((k + 2 : ℕ) : ℤ) * (Nat.choose (k + 1) j : ℤ) := by exact_mod_cast h4
      have h5 : ((k + 1 : ℕ) : ℤ) * (Nat.choose k (j + 1) : ℤ) =
          ((k + 1 : ℕ) : ℤ) * (Nat.choose (k + 1) (j + 1) : ℤ) -
            ((j + 1 : ℕ) : ℤ) * (Nat.choose (k + 1) (j + 1) : ℤ) := by
        have hmul : ((k + 1 : ℕ) : ℤ) * (Nat.choose (k + 1) (j + 1) : ℤ) =
            ((k + 1 : ℕ) : ℤ) * (Nat.choose k j : ℤ) + ((k + 1 : ℕ) : ℤ) * (Nat.choose k (j + 1) : ℤ) := by
          rw [h3z]; ring
        linarith
      have hmul2 : ((k + 2 : ℕ) : ℤ) * (Nat.choose (k + 2) (j + 1) : ℤ) =
          ((k + 2 : ℕ) : ℤ) * (Nat.choose (k + 1) j : ℤ) +
            ((k + 2 : ℕ) : ℤ) * (Nat.choose (k + 1) (j + 1) : ℤ) := by
        rw [h1z]; ring
      have hmul3 : ((j + 1 : ℕ) : ℤ) * (Nat.choose (k + 2) (j + 1) : ℤ) =
          ((j + 1 : ℕ) : ℤ) * (Nat.choose (k + 1) j : ℤ) +
            ((j + 1 : ℕ) : ℤ) * (Nat.choose (k + 1) (j + 1) : ℤ) := by
        rw [h1z]; ring
      push_cast at h1z h2z h3z h4z h5 hmul2 hmul3 ⊢
      linarith
    have hbinom_real :
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * (Nat.choose (k + 1) (j + 1) : ℝ) -
          ((k + 2 : ℕ) : ℝ) * (Nat.choose (k + 2) (j + 1) : ℝ) -
          ((k + 1 : ℕ) : ℝ) * (Nat.choose k (j + 1) : ℝ) =
        -((j + 1 : ℕ) : ℝ) * (Nat.choose (k + 1) j : ℝ) := by
      exact_mod_cast hbinom_int
    rw [hfact_succ, pow_succ (-1 : ℝ) j, pow_succ u j]
    field_simp [hfact_j_ne]
    calc
      u * (Nat.choose (k + 1) j : ℝ) * u ^ j * ((j + 1 : ℕ) : ℝ)
          = -(u * u ^ j) * (-((j + 1 : ℕ) : ℝ) * (Nat.choose (k + 1) j : ℝ)) := by ring
      _ = -(u * u ^ j) *
            ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (Nat.choose (k + 1) (j + 1) : ℝ) -
              ((k + 2 : ℕ) : ℝ) * (Nat.choose (k + 2) (j + 1) : ℝ) -
              ((k + 1 : ℕ) : ℝ) * (Nat.choose k (j + 1) : ℝ)) := by rw [← hbinom_real]
      _ = _ := by ring

private lemma u_mul_laguerre_bound (k : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    u * |laguerre k u| * Real.exp (-(u / 2)) ≤ 4 * ((k : ℝ) + 1) := by
  cases k with
  | zero =>
    have hrec := laguerre_zero_mul u
    have hb0 := szego_bound 0 u hu
    have hb1 := szego_bound 1 u hu
    have habs : u * |laguerre 0 u| = |u * laguerre 0 u| := by
      rw [abs_mul, abs_of_nonneg hu]
    rw [habs, hrec]
    have htri : |laguerre 0 u - laguerre 1 u| ≤ |laguerre 0 u| + |laguerre 1 u| :=
      abs_sub _ _
    have hexp_pos : 0 < Real.exp (-(u / 2)) := Real.exp_pos _
    calc
      |laguerre 0 u - laguerre 1 u| * Real.exp (-(u / 2))
          ≤ (|laguerre 0 u| + |laguerre 1 u|) * Real.exp (-(u / 2)) := by gcongr
      _ = |laguerre 0 u| * Real.exp (-(u / 2)) + |laguerre 1 u| * Real.exp (-(u / 2)) := by ring
      _ ≤ 1 + 1 := by linarith
      _ ≤ 4 * (((0 : ℕ) : ℝ) + 1) := by norm_num
  | succ k =>
    have hrec := laguerre_recurrence k u
    have hb1 := szego_bound (k + 1) u hu
    have hb2 := szego_bound (k + 2) u hu
    have hb0 := szego_bound k u hu
    have habs : u * |laguerre (k + 1) u| = |u * laguerre (k + 1) u| := by
      rw [abs_mul, abs_of_nonneg hu]
    rw [habs, hrec]
    have htri :
        |(2 * ((k + 1 : ℕ) : ℝ) + 1) * laguerre (k + 1) u -
          ((k + 2 : ℕ) : ℝ) * laguerre (k + 2) u -
          ((k + 1 : ℕ) : ℝ) * laguerre k u| ≤
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * |laguerre (k + 1) u| +
          ((k + 2 : ℕ) : ℝ) * |laguerre (k + 2) u| +
          ((k + 1 : ℕ) : ℝ) * |laguerre k u| := by
      have h1 := abs_sub ((2 * ((k + 1 : ℕ) : ℝ) + 1) * laguerre (k + 1) u -
          ((k + 2 : ℕ) : ℝ) * laguerre (k + 2) u) (((k + 1 : ℕ) : ℝ) * laguerre k u)
      have h2 := abs_sub ((2 * ((k + 1 : ℕ) : ℝ) + 1) * laguerre (k + 1) u)
          (((k + 2 : ℕ) : ℝ) * laguerre (k + 2) u)
      have ha1 : |(2 * ((k + 1 : ℕ) : ℝ) + 1) * laguerre (k + 1) u| =
          (2 * ((k + 1 : ℕ) : ℝ) + 1) * |laguerre (k + 1) u| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      have ha2 : |((k + 2 : ℕ) : ℝ) * laguerre (k + 2) u| =
          ((k + 2 : ℕ) : ℝ) * |laguerre (k + 2) u| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      have ha3 : |((k + 1 : ℕ) : ℝ) * laguerre k u| =
          ((k + 1 : ℕ) : ℝ) * |laguerre k u| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      linarith
    have hexp_pos : 0 < Real.exp (-(u / 2)) := Real.exp_pos _
    calc
      |(2 * ((k + 1 : ℕ) : ℝ) + 1) * laguerre (k + 1) u -
          ((k + 2 : ℕ) : ℝ) * laguerre (k + 2) u -
          ((k + 1 : ℕ) : ℝ) * laguerre k u| * Real.exp (-(u / 2))
          ≤ ((2 * ((k + 1 : ℕ) : ℝ) + 1) * |laguerre (k + 1) u| +
              ((k + 2 : ℕ) : ℝ) * |laguerre (k + 2) u| +
              ((k + 1 : ℕ) : ℝ) * |laguerre k u|) * Real.exp (-(u / 2)) := by gcongr
      _ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * (|laguerre (k + 1) u| * Real.exp (-(u / 2))) +
            ((k + 2 : ℕ) : ℝ) * (|laguerre (k + 2) u| * Real.exp (-(u / 2))) +
            ((k + 1 : ℕ) : ℝ) * (|laguerre k u| * Real.exp (-(u / 2))) := by ring
      _ ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) * 1 + ((k + 2 : ℕ) : ℝ) * 1 + ((k + 1 : ℕ) : ℝ) * 1 := by
            gcongr
      _ ≤ 4 * (((k + 1 : ℕ) : ℝ) + 1) := by
            push_cast
            linarith

lemma u_sq_mul_laguerre_bound (k : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    u ^ 2 * |laguerre k u| * Real.exp (-(u / 2)) ≤ 16 * ((k : ℝ) + 1) ^ 2 := by
  cases k with
  | zero =>
    have hrec := laguerre_zero_mul u
    have hb0 := u_mul_laguerre_bound 0 u hu
    have hb1 := u_mul_laguerre_bound 1 u hu
    have habs : u ^ 2 * |laguerre 0 u| = u * |u * laguerre 0 u| := by
      rw [abs_mul, abs_of_nonneg hu]
      ring
    rw [habs, hrec]
    have htri : |laguerre 0 u - laguerre 1 u| ≤ |laguerre 0 u| + |laguerre 1 u| :=
      abs_sub _ _
    have hexp_pos : 0 < Real.exp (-(u / 2)) := Real.exp_pos _
    calc
      u * |laguerre 0 u - laguerre 1 u| * Real.exp (-(u / 2))
          ≤ u * (|laguerre 0 u| + |laguerre 1 u|) * Real.exp (-(u / 2)) := by gcongr
      _ = u * |laguerre 0 u| * Real.exp (-(u / 2)) + u * |laguerre 1 u| * Real.exp (-(u / 2)) := by
            ring
      _ ≤ 4 * ((0 : ℝ) + 1) + 4 * ((1 : ℝ) + 1) := by
            have hb1' : u * |laguerre 1 u| * Real.exp (-(u / 2)) ≤ 4 * ((1 : ℝ) + 1) := by
              simpa using hb1
            linarith
      _ ≤ 16 * (((0 : ℕ) : ℝ) + 1) ^ 2 := by norm_num
  | succ k =>
    have hrec := laguerre_recurrence k u
    have hb1 := u_mul_laguerre_bound (k + 1) u hu
    have hb2 := u_mul_laguerre_bound (k + 2) u hu
    have hb0 := u_mul_laguerre_bound k u hu
    have habs : u ^ 2 * |laguerre (k + 1) u| = u * |u * laguerre (k + 1) u| := by
      rw [abs_mul, abs_of_nonneg hu]
      ring
    rw [habs, hrec]
    have htri :
        |(2 * ((k + 1 : ℕ) : ℝ) + 1) * laguerre (k + 1) u -
          ((k + 2 : ℕ) : ℝ) * laguerre (k + 2) u -
          ((k + 1 : ℕ) : ℝ) * laguerre k u| ≤
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * |laguerre (k + 1) u| +
          ((k + 2 : ℕ) : ℝ) * |laguerre (k + 2) u| +
          ((k + 1 : ℕ) : ℝ) * |laguerre k u| := by
      have h1 := abs_sub ((2 * ((k + 1 : ℕ) : ℝ) + 1) * laguerre (k + 1) u -
          ((k + 2 : ℕ) : ℝ) * laguerre (k + 2) u) (((k + 1 : ℕ) : ℝ) * laguerre k u)
      have h2 := abs_sub ((2 * ((k + 1 : ℕ) : ℝ) + 1) * laguerre (k + 1) u)
          (((k + 2 : ℕ) : ℝ) * laguerre (k + 2) u)
      have ha1 : |(2 * ((k + 1 : ℕ) : ℝ) + 1) * laguerre (k + 1) u| =
          (2 * ((k + 1 : ℕ) : ℝ) + 1) * |laguerre (k + 1) u| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      have ha2 : |((k + 2 : ℕ) : ℝ) * laguerre (k + 2) u| =
          ((k + 2 : ℕ) : ℝ) * |laguerre (k + 2) u| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      have ha3 : |((k + 1 : ℕ) : ℝ) * laguerre k u| =
          ((k + 1 : ℕ) : ℝ) * |laguerre k u| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      linarith
    calc
      u * |(2 * ((k + 1 : ℕ) : ℝ) + 1) * laguerre (k + 1) u -
          ((k + 2 : ℕ) : ℝ) * laguerre (k + 2) u -
          ((k + 1 : ℕ) : ℝ) * laguerre k u| * Real.exp (-(u / 2))
          ≤ u * ((2 * ((k + 1 : ℕ) : ℝ) + 1) * |laguerre (k + 1) u| +
              ((k + 2 : ℕ) : ℝ) * |laguerre (k + 2) u| +
              ((k + 1 : ℕ) : ℝ) * |laguerre k u|) * Real.exp (-(u / 2)) := by gcongr
      _ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * (u * |laguerre (k + 1) u| * Real.exp (-(u / 2))) +
            ((k + 2 : ℕ) : ℝ) * (u * |laguerre (k + 2) u| * Real.exp (-(u / 2))) +
            ((k + 1 : ℕ) : ℝ) * (u * |laguerre k u| * Real.exp (-(u / 2))) := by ring
      _ ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) * (4 * (((k + 1 : ℕ) : ℝ) + 1)) +
            ((k + 2 : ℕ) : ℝ) * (4 * (((k + 2 : ℕ) : ℝ) + 1)) +
            ((k + 1 : ℕ) : ℝ) * (4 * ((k : ℝ) + 1)) := by
            gcongr
      _ ≤ 16 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
            push_cast
            have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            nlinarith

end OMA.P_mo_454107_R1_H2

theorem OMA.solution : OMA.R_mo_454107_R1.H2 := by
  refine ⟨16, by norm_num, fun k u hu => ⟨?_, ?_⟩⟩
  · exact (OMA.P_mo_454107_R1_H2.szego_bound k u hu).trans (by norm_num)
  · exact OMA.P_mo_454107_R1_H2.u_sq_mul_laguerre_bound k u hu
