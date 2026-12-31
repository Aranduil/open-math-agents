import OMAReductions.R_arxiv_2611_24563_R1_H2_R3
import Mathlib.RingTheory.PowerSeries.Derivative

-- Credit: @GusEllerm

namespace Arxiv261124563H1Aux

open Polynomial
open OMA.S_arxiv_2611_24563 (schurCoefficient)
open OMA.R_arxiv_2611_24563_R1_H2_R3 (base_eval schur_lower same_row scale_properties)

abbrev FPS := PowerSeries (Polynomial ℚ)

noncomputable abbrev tS : FPS := PowerSeries.X
noncomputable abbrev yS : FPS := PowerSeries.C Polynomial.X
noncomputable abbrev cQ (q : ℚ) : FPS := PowerSeries.C (Polynomial.C q)
noncomputable abbrev dt := PowerSeries.derivative (Polynomial ℚ)

noncomputable def dy (f : FPS) : FPS :=
  PowerSeries.mk fun n => (PowerSeries.coeff n f).derivative

/-! ### 1. Formal power series calculus (`dt`, `dy`, ODE uniqueness) -/

lemma fps_coeff_mul_range (f g : FPS) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma poly_coeff_mul_range (P Q : Polynomial ℚ) (n : ℕ) :
    (P * Q).coeff n = ∑ i ∈ Finset.range (n + 1), P.coeff i * Q.coeff (n - i) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma coeff_zero_mul_fps (f g : FPS) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  rw [fps_coeff_mul_range]; simp

lemma dt_coeff (f : FPS) (n : ℕ) :
    PowerSeries.coeff n (dt f) = PowerSeries.coeff (n + 1) f * Polynomial.C ((n : ℚ) + 1) := by
  rw [PowerSeries.coeff_derivative]
  simp only [map_add, map_natCast, map_one]

lemma dt_one : dt 1 = 0 := by
  apply PowerSeries.ext; intro n; rw [dt_coeff]; simp
lemma dt_tS : dt tS = 1 := PowerSeries.derivative_X
lemma dt_C (p : Polynomial ℚ) : dt (PowerSeries.C p) = 0 := PowerSeries.derivative_C
lemma dt_yS : dt yS = 0 := PowerSeries.derivative_C
lemma dt_cQ (q : ℚ) : dt (cQ q) = 0 := PowerSeries.derivative_C

lemma cQ_natCast (m : ℕ) : (m : FPS) = cQ m := by
  induction m with
  | zero => simp [cQ]
  | succ k ih =>
    push_cast
    rw [ih]
    simp [cQ]

lemma dt_mul (f g : FPS) : dt (f * g) = f * dt g + g * dt f := by
  apply PowerSeries.ext; intro n
  rw [map_add, dt_coeff, fps_coeff_mul_range, fps_coeff_mul_range, fps_coeff_mul_range]
  simp only [dt_coeff]
  have h1 : ∑ i ∈ Finset.range (n + 1),
      PowerSeries.coeff i f * (PowerSeries.coeff (n - i + 1) g * Polynomial.C (((n - i : ℕ) : ℚ) + 1)) =
      ∑ i ∈ Finset.range (n + 2),
        PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g *
          Polynomial.C (((n + 1 - i : ℕ) : ℚ)) := by
    symm
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, map_zero, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [show n + 1 - i = n - i + 1 by omega]
    push_cast; ring
  have h2 : ∑ i ∈ Finset.range (n + 1),
      PowerSeries.coeff i g * (PowerSeries.coeff (n - i + 1) f * Polynomial.C (((n - i : ℕ) : ℚ) + 1)) =
      ∑ i ∈ Finset.range (n + 2),
        PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g * Polynomial.C (i : ℚ) := by
    symm
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, map_zero, mul_zero, add_zero]
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [show n + 1 - 1 - i + 1 = n - i + 1 by omega, show n + 1 - (n - i + 1) = i by omega]
    push_cast; ring
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hadd : Polynomial.C (((n + 1 - i : ℕ) : ℚ)) + Polynomial.C (i : ℚ) =
      Polynomial.C ((n : ℚ) + 1) := by
    rw [← map_add, Nat.cast_sub (by omega : i ≤ n + 1)]
    push_cast; ring_nf
  calc PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g * Polynomial.C ((n : ℚ) + 1)
      = PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g *
          (Polynomial.C (((n + 1 - i : ℕ) : ℚ)) + Polynomial.C (i : ℚ)) := by rw [hadd]
    _ = _ := by ring

lemma dt_pow (f : FPS) : ∀ n : ℕ, dt (f ^ n) = (n : FPS) * f ^ (n - 1) * dt f
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, dt_mul, dt_pow f n]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      push_cast
      rw [pow_succ]
      ring

lemma dy_coeff (f : FPS) (n : ℕ) :
    PowerSeries.coeff n (dy f) = (PowerSeries.coeff n f).derivative :=
  PowerSeries.coeff_mk n _

lemma dy_add (f g : FPS) : dy (f + g) = dy f + dy g := by
  apply PowerSeries.ext; intro n; simp [dy_coeff]

lemma dy_sub (f g : FPS) : dy (f - g) = dy f - dy g := by
  apply PowerSeries.ext; intro n; simp [dy_coeff]

lemma dy_neg (f : FPS) : dy (-f) = -dy f := by
  apply PowerSeries.ext; intro n; simp [dy_coeff]

lemma dy_zero : dy 0 = 0 := by
  apply PowerSeries.ext; intro n; simp [dy_coeff]

lemma dy_one : dy 1 = 0 := by
  apply PowerSeries.ext; intro n; cases n <;> simp [dy_coeff]

lemma dy_C (p : Polynomial ℚ) : dy (PowerSeries.C p) = PowerSeries.C p.derivative := by
  apply PowerSeries.ext; intro n; cases n <;> simp [dy_coeff, PowerSeries.coeff_C]

lemma dy_cQ (q : ℚ) : dy (cQ q) = 0 := by
  rw [dy_C, derivative_C, map_zero]

lemma dy_yS : dy yS = 1 := by
  rw [dy_C, derivative_X, map_one]

lemma dy_tS : dy tS = 0 := by
  apply PowerSeries.ext; intro n
  rw [dy_coeff, PowerSeries.coeff_X]
  split_ifs <;> simp

lemma dy_mul (f g : FPS) : dy (f * g) = dy f * g + f * dy g := by
  apply PowerSeries.ext; intro n
  simp only [dy_coeff, map_add, fps_coeff_mul_range, map_sum, derivative_mul,
    Finset.sum_add_distrib]

lemma dy_pow (f : FPS) : ∀ n : ℕ, dy (f ^ n) = (n : FPS) * f ^ (n - 1) * dy f
  | 0 => by simp [dy_one]
  | n + 1 => by
    rw [pow_succ, dy_mul, dy_pow f n]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      push_cast
      rw [pow_succ]
      ring

lemma dt_dy_comm (f : FPS) : dt (dy f) = dy (dt f) := by
  apply PowerSeries.ext; intro n
  simp only [dt_coeff, dy_coeff, derivative_mul, derivative_C, mul_zero, add_zero]

lemma coeff_zero_tS_mul (f : FPS) : PowerSeries.coeff 0 (tS * f) = 0 := by
  rw [coeff_zero_mul_fps]; simp [PowerSeries.coeff_X]

lemma coeff_succ_tS_mul (f : FPS) (k : ℕ) :
    PowerSeries.coeff (k + 1) (tS * f) = PowerSeries.coeff k f := by
  rw [fps_coeff_mul_range, Finset.sum_eq_single 1]
  · simp [PowerSeries.coeff_X]
  · intro b _ hb; simp [PowerSeries.coeff_X, hb]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma coeff_tS_mul (f : FPS) (n : ℕ) :
    PowerSeries.coeff n (tS * f) = match n with | 0 => 0 | k + 1 => PowerSeries.coeff k f := by
  cases n with
  | zero => exact coeff_zero_tS_mul f
  | succ k => exact coeff_succ_tS_mul f k

lemma coeff_yS_mul (f : FPS) (n : ℕ) :
    PowerSeries.coeff n (yS * f) = Polynomial.X * PowerSeries.coeff n f := by
  rw [fps_coeff_mul_range, Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_C]
  · intro b _ hb; simp [PowerSeries.coeff_C, hb]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma coeff_cQ_mul (q : ℚ) (f : FPS) (n : ℕ) :
    PowerSeries.coeff n (cQ q * f) = Polynomial.C q * PowerSeries.coeff n f := by
  rw [fps_coeff_mul_range, Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_C]
  · intro b _ hb; simp [PowerSeries.coeff_C, hb]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma mul_tS_injective {f g : FPS} (h : tS * f = tS * g) : f = g := by
  apply PowerSeries.ext; intro n
  have h1 := congrArg (PowerSeries.coeff (n + 1)) h
  simpa [coeff_tS_mul] using h1

lemma dt_eq_zero_of_coeff_zero {f : FPS} (h0 : PowerSeries.coeff 0 f = 0) (hd : dt f = 0) :
    f = 0 := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero => exact h0
  | succ k =>
    have h1 := congrArg (PowerSeries.coeff k) hd
    rw [dt_coeff, map_zero] at h1
    have hne : Polynomial.C ((k : ℚ) + 1) ≠ 0 := by
      intro hc
      have := congrArg (fun p : Polynomial ℚ => p.coeff 0) hc
      simp at this
      linarith
    exact (mul_eq_zero.mp h1).resolve_right hne

lemma ode_unique (A f : FPS) (h0 : PowerSeries.coeff 0 f = 0) (hd : dt f = A * f) : f = 0 := by
  suffices h : ∀ n, PowerSeries.coeff n f = 0 by
    apply PowerSeries.ext; exact h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ k =>
      have h1 := congrArg (PowerSeries.coeff k) hd
      rw [dt_coeff, fps_coeff_mul_range] at h1
      have hsum : ∑ i ∈ Finset.range (k + 1),
          PowerSeries.coeff i A * PowerSeries.coeff (k - i) f = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [ih (k - i) (by omega), mul_zero]
      rw [hsum] at h1
      have hne : Polynomial.C ((k : ℚ) + 1) ≠ 0 := by
        intro hc
        have := congrArg (fun p : Polynomial ℚ => p.coeff 0) hc
        simp at this
        linarith
      exact (mul_eq_zero.mp h1).resolve_right hne

lemma mul_left_eq_zero_of_coeff_zero_eq_one {G f : FPS}
    (hG : PowerSeries.coeff 0 G = 1) (h : G * f = 0) : f = 0 := by
  suffices hs : ∀ n, PowerSeries.coeff n f = 0 by
    apply PowerSeries.ext; exact hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h1 := congrArg (PowerSeries.coeff n) h
    rw [map_zero, fps_coeff_mul_range] at h1
    rw [Finset.sum_eq_single 0] at h1
    · simpa [hG] using h1
    · intro b hb hb0
      have hlt : n - b < n := by
        have := Finset.mem_range.mp hb
        omega
      rw [ih (n - b) hlt, mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

/-! ### 2. Nonnegativity and degree bounds for bivariate FPS -/

def Nonneg (f : FPS) : Prop :=
  ∀ n p : ℕ, 0 ≤ (PowerSeries.coeff n f).coeff p

def DegBound (f : FPS) : Prop :=
  ∀ n p : ℕ, n < 2 * p → (PowerSeries.coeff n f).coeff p = 0

lemma nonneg_zero : Nonneg 0 := fun _ _ => by simp
lemma nonneg_one : Nonneg 1 := fun n p => by
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_one, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ k => simp

lemma nonneg_add {f g : FPS} (hf : Nonneg f) (hg : Nonneg g) : Nonneg (f + g) := by
  intro n p
  simp only [map_add, Polynomial.coeff_add]
  exact add_nonneg (hf n p) (hg n p)

lemma nonneg_cQ_mul {q : ℚ} (hq : 0 ≤ q) {f : FPS} (hf : Nonneg f) : Nonneg (cQ q * f) := by
  intro n p
  rw [coeff_cQ_mul, Polynomial.coeff_C_mul]
  exact mul_nonneg hq (hf n p)

lemma nonneg_tS_mul {f : FPS} (hf : Nonneg f) : Nonneg (tS * f) := by
  intro n p
  rw [coeff_tS_mul]
  cases n with
  | zero => simp
  | succ k => exact hf k p

lemma nonneg_yS_mul {f : FPS} (hf : Nonneg f) : Nonneg (yS * f) := by
  intro n p
  rw [coeff_yS_mul]
  cases p with
  | zero => rw [Polynomial.coeff_X_mul_zero]
  | succ q => rw [Polynomial.coeff_X_mul]; exact hf n q

lemma nonneg_poly_mul {P Q : Polynomial ℚ}
    (hP : ∀ p, 0 ≤ P.coeff p) (hQ : ∀ p, 0 ≤ Q.coeff p) (p : ℕ) :
    0 ≤ (P * Q).coeff p := by
  rw [poly_coeff_mul_range]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hP i) (hQ (p - i))

lemma nonneg_mul {f g : FPS} (hf : Nonneg f) (hg : Nonneg g) : Nonneg (f * g) := by
  intro n p
  rw [fps_coeff_mul_range, Polynomial.finsetSum_coeff]
  exact Finset.sum_nonneg fun i _ => nonneg_poly_mul (hf i) (hg (n - i)) p

lemma nonneg_pow {f : FPS} (hf : Nonneg f) : ∀ m : ℕ, Nonneg (f ^ m)
  | 0 => nonneg_one
  | m + 1 => by rw [pow_succ]; exact nonneg_mul (nonneg_pow hf m) hf

lemma poly_mul_coeff_ge {P Q : Polynomial ℚ}
    (hP : ∀ p, 0 ≤ P.coeff p) (hQ : ∀ p, 0 ≤ Q.coeff p) (a b : ℕ) :
    P.coeff a * Q.coeff b ≤ (P * Q).coeff (a + b) := by
  rw [poly_coeff_mul_range]
  have hmem : a ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (by omega)
  simpa [Nat.add_sub_cancel_left] using
    Finset.single_le_sum (fun i _ => mul_nonneg (hP i) (hQ (a + b - i))) hmem

lemma fps_mul_coeff_ge {f g : FPS} (hf : Nonneg f) (hg : Nonneg g) (n1 n2 p1 p2 : ℕ) :
    (PowerSeries.coeff n1 f).coeff p1 * (PowerSeries.coeff n2 g).coeff p2 ≤
      (PowerSeries.coeff (n1 + n2) (f * g)).coeff (p1 + p2) := by
  rw [fps_coeff_mul_range, Polynomial.finsetSum_coeff]
  refine le_trans (poly_mul_coeff_ge (hf n1) (hg n2) p1 p2) ?_
  have hmem : n1 ∈ Finset.range (n1 + n2 + 1) := Finset.mem_range.mpr (by omega)
  simpa [Nat.add_sub_cancel_left] using
    Finset.single_le_sum (fun i _ => nonneg_poly_mul (hf i) (hg (n1 + n2 - i)) (p1 + p2)) hmem

lemma degBound_zero : DegBound 0 := fun _ _ _ => by simp
lemma degBound_one : DegBound 1 := fun n p h => by
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_one, Polynomial.coeff_one,
      if_neg (by omega : p ≠ 0)]
  | succ k => simp

lemma degBound_add {f g : FPS} (hf : DegBound f) (hg : DegBound g) : DegBound (f + g) := by
  intro n p h
  simp only [map_add, Polynomial.coeff_add, hf n p h, hg n p h, add_zero]

lemma degBound_mul {f g : FPS} (hf : DegBound f) (hg : DegBound g) : DegBound (f * g) := by
  intro n p h
  rw [fps_coeff_mul_range, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  rw [poly_coeff_mul_range]
  apply Finset.sum_eq_zero
  intro q hq
  have hi' := Finset.mem_range.mp hi
  have hq' := Finset.mem_range.mp hq
  by_cases h1 : i < 2 * q
  · rw [hf i q h1, zero_mul]
  · rw [hg (n - i) (p - q) (by omega), mul_zero]

lemma degBound_pow {f : FPS} (hf : DegBound f) : ∀ m : ℕ, DegBound (f ^ m)
  | 0 => degBound_one
  | m + 1 => by rw [pow_succ]; exact degBound_mul (degBound_pow hf m) hf

lemma coeff_pow_eq_zero_of_coeff_zero_eq_zero {f : FPS} (h0 : PowerSeries.coeff 0 f = 0) :
    ∀ m n : ℕ, n < m → PowerSeries.coeff n (f ^ m) = 0
  | 0, _, h => by omega
  | m + 1, n, h => by
    rw [pow_succ, fps_coeff_mul_range]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases h2 : n - i = 0
    · rw [h2, h0, mul_zero]
    · rw [coeff_pow_eq_zero_of_coeff_zero_eq_zero h0 m i (by omega), zero_mul]

/-! ### 3. Recursive construction of `up`, `u`, `G`, `s0`, `W`, `R`, `lnG`, `expLnG` -/

noncomputable def upCoeff : ℕ → Polynomial ℚ
  | 0 => 1
  | m + 1 =>
    Polynomial.C (((m : ℚ) + 1)⁻¹) *
      ((∑ i ∈ (Finset.range (m + 1)).attach,
          upCoeff i.1 * upCoeff (m - i.1)) +
        match m with
        | 0 => 0
        | k + 1 =>
          Polynomial.X *
            ∑ x ∈ (Finset.range (k + 1)).attach,
              (∑ y ∈ (Finset.range (x.1 + 1)).attach,
                upCoeff y.1 * upCoeff (x.1 - y.1)) * upCoeff (k - x.1))
termination_by n => n
decreasing_by
  · have := Finset.mem_range.mp i.2; omega
  · have := Finset.mem_range.mp i.2; omega
  · have := Finset.mem_range.mp x.2; have := Finset.mem_range.mp y.2; omega
  · have := Finset.mem_range.mp x.2; have := Finset.mem_range.mp y.2; omega
  · have := Finset.mem_range.mp x.2; omega

lemma upCoeff_zero : upCoeff 0 = 1 := by simp [upCoeff]

lemma upCoeff_succ (m : ℕ) :
    upCoeff (m + 1) =
      Polynomial.C (((m : ℚ) + 1)⁻¹) *
        ((∑ i ∈ Finset.range (m + 1), upCoeff i * upCoeff (m - i)) +
          match m with
          | 0 => 0
          | k + 1 =>
            Polynomial.X *
              ∑ x ∈ Finset.range (k + 1),
                (∑ y ∈ Finset.range (x + 1), upCoeff y * upCoeff (x - y)) * upCoeff (k - x)) := by
  conv_lhs => rw [upCoeff.eq_def]
  dsimp only
  congr 1
  congr 1
  · exact Finset.sum_attach (Finset.range (m + 1)) (fun i => upCoeff i * upCoeff (m - i))
  · cases m with
    | zero => rfl
    | succ k =>
      dsimp only
      congr 1
      trans ∑ x ∈ (Finset.range (k + 1)).attach,
          (∑ y ∈ Finset.range (x.1 + 1), upCoeff y * upCoeff (x.1 - y)) * upCoeff (k - x.1)
      · apply Finset.sum_congr rfl
        intro x _
        congr 1
        exact Finset.sum_attach (Finset.range (x.1 + 1)) (fun y => upCoeff y * upCoeff (x.1 - y))
      · exact Finset.sum_attach (Finset.range (k + 1))
          (fun x => (∑ y ∈ Finset.range (x + 1), upCoeff y * upCoeff (x - y)) * upCoeff (k - x))

noncomputable def up : FPS := PowerSeries.mk upCoeff

lemma coeff_up (n : ℕ) : PowerSeries.coeff n up = upCoeff n := PowerSeries.coeff_mk n _
lemma coeff_zero_up : PowerSeries.coeff 0 up = 1 := by rw [coeff_up, upCoeff_zero]

lemma coeff_up_sq (m : ℕ) :
    PowerSeries.coeff m (up ^ 2) = ∑ i ∈ Finset.range (m + 1), upCoeff i * upCoeff (m - i) := by
  rw [sq, fps_coeff_mul_range]
  simp [coeff_up]

lemma coeff_up_cube (k : ℕ) :
    PowerSeries.coeff k (up ^ 3) =
      ∑ x ∈ Finset.range (k + 1),
        (∑ y ∈ Finset.range (x + 1), upCoeff y * upCoeff (x - y)) * upCoeff (k - x) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, fps_coeff_mul_range]
  simp [coeff_up_sq, coeff_up]

lemma dt_up : dt up = up ^ 2 + yS * tS * up ^ 3 := by
  apply PowerSeries.ext; intro m
  rw [map_add, dt_coeff, coeff_up, upCoeff_succ, coeff_up_sq, mul_assoc yS, coeff_yS_mul]
  have hcancel : Polynomial.C (((m : ℚ) + 1)⁻¹) * Polynomial.C ((m : ℚ) + 1) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  cases m with
  | zero =>
    rw [coeff_zero_tS_mul]
    simp only [mul_zero, add_zero]
    rw [mul_right_comm, hcancel, one_mul]
  | succ k =>
    rw [coeff_succ_tS_mul, coeff_up_cube, mul_right_comm, hcancel, one_mul]

lemma nonneg_up : Nonneg up := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      intro p
      rw [coeff_zero_up, Polynomial.coeff_one]
      split_ifs <;> norm_num
    | succ m =>
      intro p
      rw [coeff_up, upCoeff_succ, Polynomial.coeff_C_mul]
      refine mul_nonneg (by positivity) ?_
      rw [Polynomial.coeff_add]
      refine add_nonneg ?_ ?_
      · rw [Polynomial.finsetSum_coeff]
        exact Finset.sum_nonneg fun i hi =>
          nonneg_poly_mul (by simpa [coeff_up] using ih i (by have := Finset.mem_range.mp hi; omega))
            (by simpa [coeff_up] using ih (m - i) (by omega)) p
      · cases m with
        | zero => simp
        | succ k =>
          cases p with
          | zero => rw [Polynomial.coeff_X_mul_zero]
          | succ q =>
            rw [Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff]
            refine Finset.sum_nonneg fun x hx => ?_
            refine nonneg_poly_mul ?_
              (by simpa [coeff_up] using ih (k - x) (by omega)) q
            intro r
            rw [Polynomial.finsetSum_coeff]
            exact Finset.sum_nonneg fun y hy =>
              nonneg_poly_mul
                (by simpa [coeff_up] using ih y (by
                  have hx' := Finset.mem_range.mp hx
                  have hy' := Finset.mem_range.mp hy
                  omega))
                (by simpa [coeff_up] using ih (x - y) (by
                  have hx' := Finset.mem_range.mp hx
                  omega)) r

lemma degBound_up : DegBound up := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      intro p hp
      rw [coeff_zero_up, Polynomial.coeff_one, if_neg (by omega : p ≠ 0)]
    | succ m =>
      intro p hp
      have h1 := congrArg (fun f => (PowerSeries.coeff m f).coeff p) dt_up
      rw [dt_coeff, Polynomial.coeff_mul_C, map_add, Polynomial.coeff_add] at h1
      have hsq : (PowerSeries.coeff m (up ^ 2)).coeff p = 0 := by
        rw [sq, fps_coeff_mul_range, Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro i hi
        rw [poly_coeff_mul_range]
        apply Finset.sum_eq_zero
        intro q hq
        have hi' := Finset.mem_range.mp hi
        have hq' := Finset.mem_range.mp hq
        by_cases hlt : i < 2 * q
        · rw [ih i (by omega) q hlt, zero_mul]
        · rw [ih (m - i) (by omega) (p - q) (by omega), mul_zero]
      have hcb : (PowerSeries.coeff m (yS * tS * up ^ 3)).coeff p = 0 := by
        rw [mul_assoc yS, coeff_yS_mul]
        cases m with
        | zero => rw [coeff_zero_tS_mul]; simp
        | succ k =>
          rw [coeff_succ_tS_mul]
          cases p with
          | zero => rw [Polynomial.coeff_X_mul_zero]
          | succ q =>
            rw [Polynomial.coeff_X_mul, show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq,
              fps_coeff_mul_range, Polynomial.finsetSum_coeff]
            apply Finset.sum_eq_zero
            intro i hi
            rw [poly_coeff_mul_range]
            apply Finset.sum_eq_zero
            intro r hr
            have hi' := Finset.mem_range.mp hi
            have hr' := Finset.mem_range.mp hr
            by_cases hlt2 : k - i < 2 * (q - r)
            · rw [ih (k - i) (by omega) (q - r) hlt2, mul_zero]
            · have h2 : (PowerSeries.coeff i (up * up)).coeff r = 0 := by
                rw [fps_coeff_mul_range, Polynomial.finsetSum_coeff]
                apply Finset.sum_eq_zero
                intro a ha
                rw [poly_coeff_mul_range]
                apply Finset.sum_eq_zero
                intro b hb
                have ha' := Finset.mem_range.mp ha
                have hb' := Finset.mem_range.mp hb
                by_cases hlt1 : a < 2 * b
                · rw [ih a (by omega) b hlt1, zero_mul]
                · rw [ih (i - a) (by omega) (r - b) (by omega), mul_zero]
              rw [h2, zero_mul]
      rw [hsq, hcb, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_right (by positivity)

lemma pos_up : ∀ n p : ℕ, 2 * p ≤ n → 0 < (PowerSeries.coeff n up).coeff p := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hp
    cases n with
    | zero =>
      have : p = 0 := by omega
      subst p
      rw [coeff_zero_up]; simp
    | succ m =>
      have h1 := congrArg (fun f => (PowerSeries.coeff m f).coeff p) dt_up
      rw [dt_coeff, Polynomial.coeff_mul_C, map_add, Polynomial.coeff_add] at h1
      have hpos_rhs : 0 < (PowerSeries.coeff m (up ^ 2)).coeff p +
          (PowerSeries.coeff m (yS * tS * up ^ 3)).coeff p := by
        cases p with
        | zero =>
          refine add_pos_of_pos_of_nonneg ?_
            (by rw [mul_assoc yS]; exact nonneg_yS_mul (nonneg_tS_mul (nonneg_pow nonneg_up 3)) m 0)
          rw [sq]
          have hge := fps_mul_coeff_ge nonneg_up nonneg_up 0 m 0 0
          rw [zero_add, zero_add, coeff_zero_up] at hge
          have hih := ih m (by omega) 0 (by omega)
          have h0 : (1 : Polynomial ℚ).coeff 0 = 1 := by simp
          rw [h0, one_mul] at hge
          linarith
        | succ q =>
          have hm : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
          rcases hm with ⟨k, rfl⟩
          refine add_pos_of_nonneg_of_pos (nonneg_pow nonneg_up 2 (k + 1) (q + 1)) ?_
          rw [mul_assoc yS, coeff_yS_mul, coeff_tS_mul, Polynomial.coeff_X_mul]
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]
          have hge1 := fps_mul_coeff_ge (nonneg_mul nonneg_up nonneg_up) nonneg_up k 0 q 0
          have hge2 := fps_mul_coeff_ge nonneg_up nonneg_up k 0 q 0
          rw [add_zero, add_zero, coeff_zero_up] at hge1 hge2
          have h0 : (1 : Polynomial ℚ).coeff 0 = 1 := by simp
          rw [h0, mul_one] at hge1 hge2
          have hih := ih k (by omega) q (by omega)
          linarith
      nlinarith [show (0 : ℚ) < (m : ℚ) + 1 by positivity]

/-! ### `u` and `G` -/

noncomputable def u : FPS :=
  PowerSeries.mk fun n => match n with
    | 0 => 0
    | k + 1 => Polynomial.C (((k : ℚ) + 1)⁻¹) * PowerSeries.coeff k up

lemma coeff_zero_u : PowerSeries.coeff 0 u = 0 := PowerSeries.coeff_mk 0 _

lemma coeff_succ_u (k : ℕ) :
    PowerSeries.coeff (k + 1) u = Polynomial.C (((k : ℚ) + 1)⁻¹) * PowerSeries.coeff k up :=
  PowerSeries.coeff_mk (k + 1) _

lemma dt_u : dt u = up := by
  apply PowerSeries.ext; intro n
  rw [dt_coeff, coeff_succ_u, mul_right_comm, ← map_mul,
    inv_mul_cancel₀ (by positivity), map_one, one_mul]

lemma nonneg_u : Nonneg u := by
  intro n p
  cases n with
  | zero => rw [coeff_zero_u]; simp
  | succ k =>
    rw [coeff_succ_u, Polynomial.coeff_C_mul]
    exact mul_nonneg (by positivity) (nonneg_up k p)

lemma degBound_u : DegBound u := by
  intro n p hp
  cases n with
  | zero => rw [coeff_zero_u]; simp
  | succ k =>
    rw [coeff_succ_u, Polynomial.coeff_C_mul, degBound_up k p (by omega), mul_zero]

noncomputable def G : FPS :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + 1) u

lemma coeff_G (n : ℕ) : PowerSeries.coeff n G = PowerSeries.coeff (n + 1) u :=
  PowerSeries.coeff_mk n _

lemma tS_mul_G : tS * G = u := by
  apply PowerSeries.ext; intro n
  rw [coeff_tS_mul]
  cases n with
  | zero => exact coeff_zero_u.symm
  | succ k => exact coeff_G k

lemma coeff_zero_G : PowerSeries.coeff 0 G = 1 := by
  rw [coeff_G, coeff_succ_u, coeff_zero_up]
  norm_num

lemma G_add_tS_dt_G : G + tS * dt G = up := by
  have h := congrArg dt tS_mul_G
  rw [dt_mul, dt_tS, mul_one, dt_u, add_comm] at h
  exact h

/-! ### `s0` -/

noncomputable def s0Coeff : ℕ → Polynomial ℚ
  | 0 => 1
  | m + 1 =>
    Polynomial.C (((m : ℚ) + 1)⁻¹) *
      match m with
      | 0 => 0
      | k + 1 =>
        Polynomial.X *
          ∑ i ∈ (Finset.range (k + 1)).attach,
            PowerSeries.coeff i.1 (up ^ 2) * s0Coeff (k - i.1)
termination_by n => n
decreasing_by
  have := Finset.mem_range.mp i.2; omega

lemma s0Coeff_zero : s0Coeff 0 = 1 := by simp [s0Coeff]

lemma s0Coeff_succ (m : ℕ) :
    s0Coeff (m + 1) =
      Polynomial.C (((m : ℚ) + 1)⁻¹) *
        match m with
        | 0 => 0
        | k + 1 =>
          Polynomial.X *
            ∑ i ∈ Finset.range (k + 1),
              PowerSeries.coeff i (up ^ 2) * s0Coeff (k - i) := by
  conv_lhs => rw [s0Coeff.eq_def]
  dsimp only
  congr 1
  cases m with
  | zero => rfl
  | succ k =>
    dsimp only
    congr 1
    exact Finset.sum_attach (Finset.range (k + 1))
      (fun i => PowerSeries.coeff i (up ^ 2) * s0Coeff (k - i))

noncomputable def s0 : FPS := PowerSeries.mk s0Coeff

lemma coeff_s0 (n : ℕ) : PowerSeries.coeff n s0 = s0Coeff n := PowerSeries.coeff_mk n _
lemma coeff_zero_s0 : PowerSeries.coeff 0 s0 = 1 := by rw [coeff_s0, s0Coeff_zero]

lemma dt_s0 : dt s0 = yS * tS * up ^ 2 * s0 := by
  apply PowerSeries.ext; intro m
  rw [dt_coeff, coeff_s0, s0Coeff_succ, mul_assoc yS, mul_assoc yS, coeff_yS_mul, mul_assoc tS]
  have hcancel : Polynomial.C (((m : ℚ) + 1)⁻¹) * Polynomial.C ((m : ℚ) + 1) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  cases m with
  | zero => rw [coeff_zero_tS_mul]; simp
  | succ k =>
    rw [coeff_succ_tS_mul, mul_right_comm, hcancel, one_mul, fps_coeff_mul_range]
    simp [coeff_s0]

lemma nonneg_s0 : Nonneg s0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      intro p; rw [coeff_zero_s0, Polynomial.coeff_one]; split_ifs <;> norm_num
    | succ m =>
      intro p
      rw [coeff_s0, s0Coeff_succ, Polynomial.coeff_C_mul]
      refine mul_nonneg (by positivity) ?_
      cases m with
      | zero => simp
      | succ k =>
        cases p with
        | zero => rw [Polynomial.coeff_X_mul_zero]
        | succ q =>
          rw [Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff]
          exact Finset.sum_nonneg fun i _ =>
            nonneg_poly_mul (nonneg_pow nonneg_up 2 i)
              (by simpa [coeff_s0] using ih (k - i) (by omega)) q

lemma degBound_s0 : DegBound s0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      intro p hp
      rw [coeff_zero_s0, Polynomial.coeff_one, if_neg (by omega : p ≠ 0)]
    | succ m =>
      intro p hp
      rw [coeff_s0, s0Coeff_succ, Polynomial.coeff_C_mul]
      cases m with
      | zero => simp
      | succ k =>
        cases p with
        | zero => rw [Polynomial.coeff_X_mul_zero, mul_zero]
        | succ q =>
          rw [Polynomial.coeff_X_mul]
          have hsum : (∑ i ∈ Finset.range (k + 1),
              PowerSeries.coeff i (up ^ 2) * s0Coeff (k - i)).coeff q = 0 := by
            rw [Polynomial.finsetSum_coeff]
            apply Finset.sum_eq_zero
            intro i hi
            rw [poly_coeff_mul_range]
            apply Finset.sum_eq_zero
            intro r hr
            have hi' := Finset.mem_range.mp hi
            have hr' := Finset.mem_range.mp hr
            by_cases h1 : i < 2 * r
            · rw [degBound_pow degBound_up 2 i r h1, zero_mul]
            · rw [show s0Coeff (k - i) = PowerSeries.coeff (k - i) s0 from (coeff_s0 _).symm,
                ih (k - i) (by omega) (q - r) (by omega), mul_zero]
          rw [hsum, mul_zero]

lemma pos_s0 : ∀ n p : ℕ, 1 ≤ p → 2 * p ≤ n → 0 < (PowerSeries.coeff n s0).coeff p := by
  intro n p hp1 hp2
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [coeff_s0, s0Coeff_succ, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
  refine mul_pos (by positivity) ?_
  rw [Polynomial.finsetSum_coeff]
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hle : (PowerSeries.coeff k (up ^ 2) * s0Coeff (k - k)).coeff q ≤
      ∑ i ∈ Finset.range (k + 1), (PowerSeries.coeff i (up ^ 2) * s0Coeff (k - i)).coeff q :=
    Finset.single_le_sum
      (fun i _ => nonneg_poly_mul (nonneg_pow nonneg_up 2 i)
        (by simpa [coeff_s0] using nonneg_s0 (k - i)) q) hmem
  rw [Nat.sub_self, s0Coeff_zero, mul_one] at hle
  have hup := fps_mul_coeff_ge nonneg_up nonneg_up k 0 q 0
  rw [add_zero, add_zero, coeff_zero_up, ← sq] at hup
  have h0 : (1 : Polynomial ℚ).coeff 0 = 1 := by simp
  rw [h0, mul_one] at hup
  have hpos := pos_up k q (by omega)
  linarith

/-! ### `W`, `R`, `lnG`, `expLnG` -/

noncomputable def W : FPS :=
  PowerSeries.mk fun n =>
    Polynomial.C (((n : ℚ) + 1)⁻¹) * PowerSeries.coeff n (u + yS * tS * u * up)

lemma coeff_W (n : ℕ) :
    PowerSeries.coeff n W =
      Polynomial.C (((n : ℚ) + 1)⁻¹) * PowerSeries.coeff n (u + yS * tS * u * up) :=
  PowerSeries.coeff_mk n _

lemma coeff_zero_W : PowerSeries.coeff 0 W = 0 := by
  rw [coeff_W, map_add, coeff_zero_u, mul_assoc yS, mul_assoc yS, coeff_yS_mul,
    mul_assoc tS, coeff_tS_mul]
  simp

lemma dt_tS_mul_W : dt (tS * W) = u + yS * tS * u * up := by
  apply PowerSeries.ext; intro n
  rw [dt_coeff, coeff_succ_tS_mul, coeff_W, mul_right_comm, ← map_mul,
    inv_mul_cancel₀ (by positivity), map_one, one_mul]

lemma one_sub_W_mul_up : (1 - W) * up = G := by
  apply mul_tS_injective
  rw [tS_mul_G, ← mul_assoc]
  have hH : tS * (1 - W) * up - u = 0 := by
    apply ode_unique (up + yS * tS * up ^ 2)
    · rw [map_sub, coeff_zero_u, sub_zero, mul_assoc tS, coeff_tS_mul]
    · have h1 : dt (tS * (1 - W)) = 1 - u - yS * tS * u * up := by
        rw [mul_sub, mul_one, map_sub, dt_tS, dt_tS_mul_W]
        ring
      rw [map_sub, dt_mul, h1, dt_up, dt_u]
      ring
  exact sub_eq_zero.mp hH

lemma nonneg_W : Nonneg W := by
  intro n p
  rw [coeff_W, Polynomial.coeff_C_mul]
  refine mul_nonneg (by positivity) ?_
  have h2 : Nonneg (yS * (tS * (u * up))) :=
    nonneg_yS_mul (nonneg_tS_mul (nonneg_mul nonneg_u nonneg_up))
  have h2' : yS * tS * u * up = yS * (tS * (u * up)) := by ring
  rw [h2']
  exact nonneg_add nonneg_u h2 n p

lemma degBound_W : DegBound W := by
  intro n p hp
  rw [coeff_W, Polynomial.coeff_C_mul, map_add, Polynomial.coeff_add]
  have h1 : (PowerSeries.coeff n u).coeff p = 0 := degBound_u n p hp
  have h2 : (PowerSeries.coeff n (yS * tS * u * up)).coeff p = 0 := by
    rw [mul_assoc yS, mul_assoc yS, coeff_yS_mul, mul_assoc tS]
    cases n with
    | zero => rw [coeff_zero_tS_mul]; simp
    | succ k =>
      rw [coeff_succ_tS_mul]
      cases p with
      | zero => rw [Polynomial.coeff_X_mul_zero]
      | succ q =>
        rw [Polynomial.coeff_X_mul, fps_coeff_mul_range, Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro i hi
        rw [poly_coeff_mul_range]
        apply Finset.sum_eq_zero
        intro r hr
        have hi' := Finset.mem_range.mp hi
        have hr' := Finset.mem_range.mp hr
        cases i with
        | zero => rw [coeff_zero_u]; simp
        | succ a =>
          by_cases hlt : a < 2 * r
          · rw [coeff_succ_u, Polynomial.coeff_C_mul, degBound_up a r hlt, mul_zero, zero_mul]
          · rw [degBound_up (k - (a + 1)) (q - r) (by omega), mul_zero]
  rw [h1, h2, add_zero, mul_zero]

lemma pos_W_1_0 : 0 < (PowerSeries.coeff 1 W).coeff 0 := by
  rw [coeff_W, Polynomial.coeff_C_mul, map_add, Polynomial.coeff_add]
  refine mul_pos (by positivity) ?_
  have h2 : 0 ≤ (PowerSeries.coeff 1 (yS * tS * u * up)).coeff 0 := by
    have heq : yS * tS * u * up = yS * (tS * (u * up)) := by ring
    rw [heq]
    exact nonneg_yS_mul (nonneg_tS_mul (nonneg_mul nonneg_u nonneg_up)) 1 0
  have h1 : (PowerSeries.coeff 1 u).coeff 0 = 1 := by
    rw [coeff_succ_u, coeff_zero_up]; norm_num
  linarith

lemma pos_W_2_1 : 0 < (PowerSeries.coeff 2 W).coeff 1 := by
  rw [coeff_W, Polynomial.coeff_C_mul, map_add, Polynomial.coeff_add]
  refine mul_pos (by positivity) ?_
  have h1 : 0 ≤ (PowerSeries.coeff 2 u).coeff 1 := nonneg_u 2 1
  have h2 : 0 < (PowerSeries.coeff 2 (yS * tS * u * up)).coeff 1 := by
    rw [mul_assoc yS, mul_assoc yS, coeff_yS_mul, mul_assoc tS, coeff_succ_tS_mul,
      Polynomial.coeff_X_mul]
    have hge := fps_mul_coeff_ge nonneg_u nonneg_up 1 0 0 0
    rw [add_zero, add_zero, coeff_succ_u, coeff_zero_up] at hge
    norm_num at hge
    linarith
  linarith

noncomputable def R : FPS :=
  PowerSeries.mk fun n => ∑ m ∈ Finset.range n, PowerSeries.coeff n (W ^ (m + 1))

lemma coeff_R (n : ℕ) :
    PowerSeries.coeff n R = ∑ m ∈ Finset.range n, PowerSeries.coeff n (W ^ (m + 1)) :=
  PowerSeries.coeff_mk n _

lemma coeff_zero_R : PowerSeries.coeff 0 R = 0 := by rw [coeff_R]; simp

lemma one_sub_W_mul_R : (1 - W) * R = W := by
  apply PowerSeries.ext; intro n
  rw [sub_mul, one_mul, map_sub, coeff_R, fps_coeff_mul_range]
  have hWR : ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i W * PowerSeries.coeff (n - i) R =
      ∑ m ∈ Finset.range n, PowerSeries.coeff n (W ^ (m + 2)) := by
    have hstep (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
        PowerSeries.coeff i W * PowerSeries.coeff (n - i) R =
          ∑ m ∈ Finset.range n, PowerSeries.coeff i W * PowerSeries.coeff (n - i) (W ^ (m + 1)) := by
      have hi' := Finset.mem_range.mp hi
      rw [coeff_R, Finset.mul_sum]
      apply Finset.sum_subset (Finset.range_mono (by omega : n - i ≤ n))
      intro m hm hnot
      simp only [Finset.mem_range] at hm hnot
      rw [coeff_pow_eq_zero_of_coeff_zero_eq_zero coeff_zero_W (m + 1) (n - i) (by omega), mul_zero]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    rw [show W ^ (m + 2) = W * W ^ (m + 1) by ring, fps_coeff_mul_range]
  rw [hWR]
  cases n with
  | zero => simp [coeff_zero_W]
  | succ k =>
    rw [Finset.sum_range_succ' (fun m => PowerSeries.coeff (k + 1) (W ^ (m + 1))) k,
      Finset.sum_range_succ (fun m => PowerSeries.coeff (k + 1) (W ^ (m + 2))) k,
      coeff_pow_eq_zero_of_coeff_zero_eq_zero coeff_zero_W (k + 2) (k + 1) (by omega),
      pow_one, add_zero]
    ring

lemma G_mul_R : G * R = tS * dt G := by
  have h1 : (1 - W) * up * R = W * up := by
    rw [mul_right_comm, one_sub_W_mul_R]
  rw [one_sub_W_mul_up] at h1
  have h2 : W * up = up - G := by
    linear_combination -one_sub_W_mul_up
  linear_combination h1 + h2 - G_add_tS_dt_G

lemma nonneg_R : Nonneg R := by
  intro n p
  rw [coeff_R, Polynomial.finsetSum_coeff]
  exact Finset.sum_nonneg fun m _ => nonneg_pow nonneg_W (m + 1) n p

lemma degBound_R : DegBound R := by
  intro n p hp
  rw [coeff_R, Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun m _ => degBound_pow degBound_W (m + 1) n p hp

noncomputable def lnG : FPS :=
  PowerSeries.mk fun n => if n = 0 then 0 else Polynomial.C ((n : ℚ)⁻¹) * PowerSeries.coeff n R

lemma coeff_lnG (n : ℕ) :
    PowerSeries.coeff n lnG =
      if n = 0 then 0 else Polynomial.C ((n : ℚ)⁻¹) * PowerSeries.coeff n R :=
  PowerSeries.coeff_mk n _

lemma coeff_zero_lnG : PowerSeries.coeff 0 lnG = 0 := by rw [coeff_lnG]; simp

lemma tS_mul_dt_lnG : tS * dt lnG = R := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero => rw [coeff_zero_tS_mul]; exact coeff_zero_R.symm
  | succ k =>
    rw [coeff_succ_tS_mul, dt_coeff, coeff_lnG, if_neg (by omega : k + 1 ≠ 0)]
    push_cast
    rw [mul_right_comm, ← map_mul, inv_mul_cancel₀ (by positivity), map_one, one_mul]

lemma G_mul_dt_lnG : G * dt lnG = dt G := by
  apply mul_tS_injective
  rw [mul_left_comm, tS_mul_dt_lnG, G_mul_R]

lemma G_mul_dy_lnG : G * dy lnG = dy G := by
  have hD : G * dy lnG - dy G = 0 := by
    apply ode_unique (dt lnG)
    · rw [map_sub, coeff_zero_mul_fps, dy_coeff, dy_coeff, coeff_zero_lnG, coeff_zero_G]
      simp
    · have h1 : dy (dt G) = dy G * dt lnG + G * dy (dt lnG) := by
        rw [← G_mul_dt_lnG, dy_mul]
      rw [map_sub, dt_mul, dt_dy_comm, dt_dy_comm, h1, ← G_mul_dt_lnG]
      ring
  exact sub_eq_zero.mp hD

lemma nonneg_lnG : Nonneg lnG := by
  intro n p
  rw [coeff_lnG]
  split_ifs with h
  · simp
  · rw [Polynomial.coeff_C_mul]
    exact mul_nonneg (by positivity) (nonneg_R n p)

lemma degBound_lnG : DegBound lnG := by
  intro n p hp
  rw [coeff_lnG]
  split_ifs with h
  · simp
  · rw [Polynomial.coeff_C_mul, degBound_R n p hp, mul_zero]

lemma pos_lnG_1_0 : 0 < (PowerSeries.coeff 1 lnG).coeff 0 := by
  rw [coeff_lnG, if_neg (by omega : 1 ≠ 0), Polynomial.coeff_C_mul, coeff_R]
  simp only [Nat.cast_one, inv_one, one_mul, Finset.range_one, Finset.sum_singleton, zero_add,
    pow_one]
  exact pos_W_1_0

lemma pos_lnG_2_1 : 0 < (PowerSeries.coeff 2 lnG).coeff 1 := by
  rw [coeff_lnG, if_neg (by omega : 2 ≠ 0), Polynomial.coeff_C_mul, coeff_R,
    Polynomial.finsetSum_coeff]
  refine mul_pos (by positivity) ?_
  have hle : (PowerSeries.coeff 2 (W ^ 1)).coeff 1 ≤
      ∑ m ∈ Finset.range 2, (PowerSeries.coeff 2 (W ^ (m + 1))).coeff 1 :=
    Finset.single_le_sum (fun m _ => nonneg_pow nonneg_W (m + 1) 2 1)
      (Finset.mem_range.mpr (by omega))
  rw [pow_one] at hle
  linarith [pos_W_2_1]

noncomputable def expLnG : FPS :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.range (n + 1), Polynomial.C ((m.factorial : ℚ)⁻¹) * PowerSeries.coeff n (lnG ^ m)

lemma coeff_expLnG (n : ℕ) :
    PowerSeries.coeff n expLnG =
      ∑ m ∈ Finset.range (n + 1), Polynomial.C ((m.factorial : ℚ)⁻¹) * PowerSeries.coeff n (lnG ^ m) :=
  PowerSeries.coeff_mk n _

lemma coeff_zero_expLnG : PowerSeries.coeff 0 expLnG = 1 := by
  rw [coeff_expLnG]; simp

lemma dt_expLnG : dt expLnG = dt lnG * expLnG := by
  apply PowerSeries.ext; intro n
  rw [dt_coeff, coeff_expLnG, Finset.sum_mul, fps_coeff_mul_range]
  have hstep (m : ℕ) :
      Polynomial.C ((m.factorial : ℚ)⁻¹) * PowerSeries.coeff (n + 1) (lnG ^ m) *
        Polynomial.C ((n : ℚ) + 1) =
      if m = 0 then 0 else
        Polynomial.C (((m - 1).factorial : ℚ)⁻¹) * PowerSeries.coeff n (dt lnG * lnG ^ (m - 1)) := by
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hd := congrArg (PowerSeries.coeff n) (dt_pow lnG (k + 1))
      rw [dt_coeff] at hd
      have hcast : ((k + 1 : ℕ) : FPS) = cQ ((k : ℚ) + 1) := by
        apply PowerSeries.ext; intro r
        cases r with
        | zero => simp [cQ]
        | succ s => simp [cQ]
      rw [hcast, Nat.add_sub_cancel, mul_assoc, coeff_cQ_mul] at hd
      rw [mul_assoc, hd, ← mul_assoc, ← map_mul, Nat.factorial_succ]
      push_cast
      rw [mul_inv, mul_comm ((k : ℚ) + 1)⁻¹, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one,
        mul_comm (lnG ^ k) (dt lnG)]
  rw [Finset.sum_congr rfl fun m _ => hstep m, Finset.sum_range_succ']
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel, add_zero]
  have hmul : ∑ i ∈ Finset.range (n + 1),
      PowerSeries.coeff i (dt lnG) * PowerSeries.coeff (n - i) expLnG =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((k.factorial : ℚ)⁻¹) * PowerSeries.coeff n (dt lnG * lnG ^ k) := by
    have h1 (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
        PowerSeries.coeff i (dt lnG) * PowerSeries.coeff (n - i) expLnG =
          ∑ k ∈ Finset.range (n + 1),
            Polynomial.C ((k.factorial : ℚ)⁻¹) *
              (PowerSeries.coeff i (dt lnG) * PowerSeries.coeff (n - i) (lnG ^ k)) := by
      have hi' := Finset.mem_range.mp hi
      rw [coeff_expLnG, Finset.mul_sum]
      symm
      rw [← Finset.sum_subset (Finset.range_mono (by omega : n - i + 1 ≤ n + 1))]
      · apply Finset.sum_congr rfl
        intro k _; ring
      · intro k hk hnot
        simp only [Finset.mem_range] at hk hnot
        rw [coeff_pow_eq_zero_of_coeff_zero_eq_zero coeff_zero_lnG k (n - i) (by omega),
          mul_zero, mul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum, fps_coeff_mul_range]
  exact hmul.symm

lemma G_eq_expLnG : G = expLnG := by
  have h : G - expLnG = 0 := by
    apply ode_unique (dt lnG)
    · rw [map_sub, coeff_zero_G, coeff_zero_expLnG, sub_self]
    · rw [map_sub, ← G_mul_dt_lnG, dt_expLnG]
      ring
  exact sub_eq_zero.mp h

/-! ### 4. Exact PDEs for `u`, `G`, `lnG`, `s0`, and `Fr` -/

lemma dt_ofNat (n : ℕ) : dt (n : FPS) = 0 := by
  induction n with
  | zero => simp
  | succ k ih => push_cast; rw [map_add, ih, dt_one, add_zero]

lemma u_dy_pde : (1 - 4 * yS) * dy u = 2 * u - 2 * tS * up + tS * u * up := by
  set P_u : FPS := 2 * u - 2 * tS * up + tS * u * up
  have hdt_14y : dt (1 - 4 * yS) = 0 := by
    rw [map_sub, dt_one, dt_mul, dt_yS, show (4 : FPS) = ((4 : ℕ) : FPS) by norm_num, dt_ofNat]
    ring
  have hdt2 : dt (2 : FPS) = 0 := by
    rw [show (2 : FPS) = ((2 : ℕ) : FPS) by norm_num, dt_ofNat]
  have hdtP : dt P_u = u * up - tS * up ^ 2 + tS * u * up ^ 2 +
      yS * tS ^ 2 * up ^ 3 * (u - 2) := by
    simp only [P_u, map_add, map_sub, dt_mul, hdt2, dt_tS, dt_u, dt_up]
    ring
  have hw : (1 - 4 * yS) * dy up - dt P_u = 0 := by
    apply ode_unique (2 * up + 3 * yS * tS * up ^ 2)
    · rw [map_sub, coeff_zero_mul_fps, dy_coeff, coeff_zero_up, derivative_one, mul_zero, zero_sub,
        hdtP]
      simp only [map_add, map_sub, coeff_zero_mul_fps, coeff_zero_u, sq, PowerSeries.coeff_X]
      simp
    · have h1 : dt ((1 - 4 * yS) * dy up) =
          (2 * up + 3 * yS * tS * up ^ 2) * ((1 - 4 * yS) * dy up) +
          (1 - 4 * yS) * tS * up ^ 3 := by
        have hdy_dt : dt (dy up) = (2 * up + 3 * yS * tS * up ^ 2) * dy up + tS * up ^ 3 := by
          rw [dt_dy_comm, dt_up, dy_add, dy_pow, dy_mul, dy_mul, dy_yS, dy_tS, dy_pow]
          norm_num
          ring
        rw [dt_mul, hdt_14y, hdy_dt]
        ring
      have h2 : dt (dt P_u) =
          (2 * up + 3 * yS * tS * up ^ 2) * dt P_u + (1 - 4 * yS) * tS * up ^ 3 := by
        rw [hdtP]
        simp only [map_add, map_sub, dt_mul, dt_pow, dt_u, dt_up, dt_tS, dt_yS, hdt2]
        norm_num
        ring
      rw [map_sub, h1, h2]
      ring
  have hv : (1 - 4 * yS) * dy u - P_u = 0 := by
    apply dt_eq_zero_of_coeff_zero
    · rw [map_sub, coeff_zero_mul_fps, dy_coeff, coeff_zero_u, derivative_zero, mul_zero, zero_sub]
      simp only [P_u, map_add, map_sub, coeff_zero_mul_fps, coeff_zero_u, PowerSeries.coeff_X]
      simp
    · rw [map_sub, dt_mul, hdt_14y, dt_dy_comm, dt_u]
      linear_combination hw
  exact sub_eq_zero.mp hv

lemma G_pde : (2 - u) * tS * dt G + (1 - 4 * yS) * dy G = u * G := by
  apply mul_tS_injective
  have h1 : tS * dy G = dy u := by
    have := congrArg dy tS_mul_G
    rw [dy_mul, dy_tS, zero_mul, zero_add] at this
    exact this
  linear_combination (1 - 4 * yS) * h1 + u_dy_pde + (2 - u) * tS * G_add_tS_dt_G -
    (2 - u) * tS_mul_G - u * tS_mul_G

lemma lnG_pde : (2 - u) * tS * dt lnG + (1 - 4 * yS) * dy lnG = u := by
  have h : G * ((2 - u) * tS * dt lnG + (1 - 4 * yS) * dy lnG - u) = 0 := by
    linear_combination G_pde + (2 - u) * tS * G_mul_dt_lnG +
      (1 - 4 * yS) * G_mul_dy_lnG
  exact sub_eq_zero.mp (mul_left_eq_zero_of_coeff_zero_eq_one coeff_zero_G h)

lemma s0_pde : (2 - u) * tS * dt s0 + (1 - 4 * yS) * dy s0 = (tS * up - u) * s0 := by
  set K : FPS := 2 * yS * tS ^ 2 * up ^ 2 - tS * up + u - yS * tS ^ 2 * u * up ^ 2
  have hK : (2 - u) * tS * dt s0 - (tS * up - u) * s0 = K * s0 := by
    rw [dt_s0]
    simp only [K]
    ring
  have hdt_14y : dt (1 - 4 * yS) = 0 := by
    rw [map_sub, dt_one, dt_mul, dt_yS, show (4 : FPS) = ((4 : ℕ) : FPS) by norm_num, dt_ofNat]
    ring
  have hdt2 : dt (2 : FPS) = 0 := by
    rw [show (2 : FPS) = ((2 : ℕ) : FPS) by norm_num, dt_ofNat]
  have hws : (1 - 4 * yS) * dy s0 + K * s0 = 0 := by
    apply ode_unique (yS * tS * up ^ 2)
    · rw [map_add, coeff_zero_mul_fps, dy_coeff, coeff_zero_s0, derivative_one, mul_zero, zero_add,
        coeff_zero_mul_fps]
      have hK0 : PowerSeries.coeff 0 K = 0 := by
        simp only [K, map_add, map_sub, coeff_zero_mul_fps, coeff_zero_u, sq, PowerSeries.coeff_X]
        simp
      rw [hK0, zero_mul]
    · have hdy_up : (1 - 4 * yS) * dy up =
          u * up - tS * up ^ 2 + tS * u * up ^ 2 + yS * tS ^ 2 * up ^ 3 * (u - 2) := by
        have h := congrArg dt u_dy_pde
        rw [dt_mul, hdt_14y, dt_dy_comm, dt_u] at h
        simp only [map_add, map_sub, dt_mul, hdt2, dt_tS, dt_u, dt_up] at h
        linear_combination h
      have h1 : dt ((1 - 4 * yS) * dy s0) =
          (1 - 4 * yS) * tS * up ^ 2 * s0 +
          2 * yS * tS * up * ((1 - 4 * yS) * dy up) * s0 +
          yS * tS * up ^ 2 * ((1 - 4 * yS) * dy s0) := by
        rw [dt_mul, hdt_14y, dt_dy_comm, dt_s0, dy_mul, dy_mul, dy_mul, dy_yS, dy_tS, dy_pow]
        norm_num
        ring
      have h2 : dt (K * s0) = dt K * s0 + K * (yS * tS * up ^ 2 * s0) := by
        rw [dt_mul, dt_s0]; ring
      have hdtK : (1 - 4 * yS) * tS * up ^ 2 +
          2 * yS * tS * up *
            (u * up - tS * up ^ 2 + tS * u * up ^ 2 + yS * tS ^ 2 * up ^ 3 * (u - 2)) +
          dt K = 0 := by
        simp only [K, map_add, map_sub, dt_mul, dt_pow, hdt2, dt_yS, dt_tS, dt_u, dt_up]
        norm_num
        ring
      rw [map_add, h1, h2, hdy_up]
      linear_combination hdtK * s0
  linear_combination hws + hK

/-! ### 5. `Fr`, `Fpoly`, bidiagonal recurrence, and `base_column` -/

noncomputable def Fr (r : ℕ) : FPS :=
  cQ ((r.factorial : ℚ)⁻¹) * s0 * lnG ^ r

lemma Fr_zero : Fr 0 = s0 := by
  simp [Fr, cQ]

lemma Fr_pde_zero :
    2 * tS * dt (Fr 0) + (1 - 4 * yS) * dy (Fr 0) = tS ^ 2 * dt (G * Fr 0) := by
  rw [Fr_zero, dt_mul]
  linear_combination s0_pde - tS * s0 * G_add_tS_dt_G + s0 * tS_mul_G -
    tS * dt s0 * tS_mul_G

lemma Fr_pde_succ (r : ℕ) :
    2 * tS * dt (Fr (r + 1)) + (1 - 4 * yS) * dy (Fr (r + 1)) =
      tS * G * Fr r + tS ^ 2 * dt (G * Fr (r + 1)) := by
  have hfac : cQ (((r + 1).factorial : ℚ)⁻¹) * ((r + 1 : ℕ) : FPS) = cQ ((r.factorial : ℚ)⁻¹) := by
    have hc : ((r + 1 : ℕ) : FPS) = cQ ((r : ℚ) + 1) := by
      apply PowerSeries.ext; intro n; cases n <;> simp [cQ]
    rw [hc, Nat.factorial_succ]
    simp only [cQ, ← map_mul]
    congr 2
    push_cast
    rw [mul_inv, mul_comm ((r : ℚ) + 1)⁻¹, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  have hdtFr : dt (Fr (r + 1)) =
      cQ (((r + 1).factorial : ℚ)⁻¹) * dt s0 * lnG ^ (r + 1) + Fr r * dt lnG := by
    simp only [Fr, dt_mul, dt_cQ, dt_pow, Nat.add_sub_cancel]
    linear_combination s0 * lnG ^ r * dt lnG * hfac
  have hdyFr : dy (Fr (r + 1)) =
      cQ (((r + 1).factorial : ℚ)⁻¹) * dy s0 * lnG ^ (r + 1) + Fr r * dy lnG := by
    simp only [Fr, dy_mul, dy_cQ, dy_pow, Nat.add_sub_cancel]
    linear_combination s0 * lnG ^ r * dy lnG * hfac
  have hL : (2 - u) * tS * dt (Fr (r + 1)) + (1 - 4 * yS) * dy (Fr (r + 1)) =
      (tS * up - u) * Fr (r + 1) + u * Fr r := by
    rw [hdtFr, hdyFr]
    have hFr_def : Fr (r + 1) = cQ (((r + 1).factorial : ℚ)⁻¹) * s0 * lnG ^ (r + 1) := rfl
    linear_combination cQ (((r + 1).factorial : ℚ)⁻¹) * lnG ^ (r + 1) * s0_pde +
      Fr r * lnG_pde - (tS * up - u) * hFr_def
  rw [dt_mul]
  linear_combination hL - tS * Fr (r + 1) * G_add_tS_dt_G + Fr (r + 1) * tS_mul_G -
    tS * dt (Fr (r + 1)) * tS_mul_G - Fr r * tS_mul_G

noncomputable def Fpoly (k p : ℕ) : Polynomial ℚ :=
  ∑ r ∈ Finset.range (k + 1), C ((PowerSeries.coeff k (Fr r)).coeff p) * X ^ r

lemma coeff_Fr_eq_zero_of_lt {k r : ℕ} (h : k < r) : PowerSeries.coeff k (Fr r) = 0 := by
  unfold Fr
  rw [mul_assoc, coeff_cQ_mul, fps_coeff_mul_range]
  have hsum : ∑ i ∈ Finset.range (k + 1),
      PowerSeries.coeff i s0 * PowerSeries.coeff (k - i) (lnG ^ r) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_pow_eq_zero_of_coeff_zero_eq_zero coeff_zero_lnG r (k - i) (by omega), mul_zero]
  rw [hsum, mul_zero]

lemma coeff_Fpoly (k p r : ℕ) :
    (Fpoly k p).coeff r = (PowerSeries.coeff k (Fr r)).coeff p := by
  unfold Fpoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hr : r < k + 1
  · rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hb
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hb), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr hr) h
  · rw [Finset.sum_eq_zero, coeff_Fr_eq_zero_of_lt (by omega), Polynomial.coeff_zero]
    intro b hb
    have hb' := Finset.mem_range.mp hb
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]

lemma coeff_taylor_one_Fpoly (k p r : ℕ) :
    (taylor 1 (Fpoly k p)).coeff r = (PowerSeries.coeff k (G * Fr r)).coeff p := by
  have htaylor_term (a : ℚ) (m : ℕ) :
      (taylor 1 (C a * X ^ m)).coeff r = a * (m.choose r : ℚ) := by
    rw [taylor_apply, mul_comp, C_comp, pow_comp, X_comp, Polynomial.coeff_C_mul,
      add_pow, Polynomial.finsetSum_coeff]
    congr 1
    by_cases hrm : r ≤ m
    · rw [Finset.sum_eq_single r]
      · simp [Polynomial.coeff_X_pow]
      · intro b _ hb
        simp [Polynomial.coeff_X_pow, show r ≠ b by omega]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      apply Finset.sum_eq_zero
      intro b hb
      have hb' := Finset.mem_range.mp hb
      simp [Polynomial.coeff_X_pow, show r ≠ b by omega]
  unfold Fpoly
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp only [htaylor_term]
  rw [G_eq_expLnG, fps_coeff_mul_range, Polynomial.finsetSum_coeff]
  have hRHS : ∑ i ∈ Finset.range (k + 1),
      (PowerSeries.coeff i expLnG * PowerSeries.coeff (k - i) (Fr r)).coeff p =
      ∑ a ∈ Finset.range (k + 1),
        ((a.factorial : ℚ)⁻¹ * (r.factorial : ℚ)⁻¹) *
          (PowerSeries.coeff k (s0 * lnG ^ (r + a))).coeff p := by
    have hstep (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
        (PowerSeries.coeff i expLnG * PowerSeries.coeff (k - i) (Fr r)).coeff p =
        ∑ a ∈ Finset.range (k + 1),
          ((a.factorial : ℚ)⁻¹ * (r.factorial : ℚ)⁻¹) *
            (PowerSeries.coeff i (lnG ^ a) * PowerSeries.coeff (k - i) (s0 * lnG ^ r)).coeff p := by
      have hi' := Finset.mem_range.mp hi
      rw [coeff_expLnG, Finset.sum_mul, Polynomial.finsetSum_coeff]
      symm
      rw [← Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ k + 1))]
      · apply Finset.sum_congr rfl
        intro a _
        simp only [Fr, mul_assoc, coeff_cQ_mul]
        rw [show Polynomial.C ((a.factorial : ℚ)⁻¹) *
              (PowerSeries.coeff i (lnG ^ a) *
                (Polynomial.C ((r.factorial : ℚ)⁻¹) * PowerSeries.coeff (k - i) (s0 * lnG ^ r))) =
            Polynomial.C ((a.factorial : ℚ)⁻¹ * (r.factorial : ℚ)⁻¹) *
              (PowerSeries.coeff i (lnG ^ a) * PowerSeries.coeff (k - i) (s0 * lnG ^ r)) by
          rw [map_mul Polynomial.C]; ring, Polynomial.coeff_C_mul]
        ring
      · intro a ha hnot
        simp only [Finset.mem_range] at ha hnot
        rw [coeff_pow_eq_zero_of_coeff_zero_eq_zero coeff_zero_lnG a i (by omega),
          zero_mul, Polynomial.coeff_zero, mul_zero]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.mul_sum]
    congr 1
    rw [show s0 * lnG ^ (r + a) = lnG ^ a * (s0 * lnG ^ r) by rw [pow_add]; ring,
      fps_coeff_mul_range, Polynomial.finsetSum_coeff]
  rw [hRHS]
  have hreidx : ∑ m ∈ Finset.range (k + 1),
      (PowerSeries.coeff k (Fr m)).coeff p * (m.choose r : ℚ) =
      ∑ a ∈ Finset.range (k + 1),
        (PowerSeries.coeff k (Fr (r + a))).coeff p * ((r + a).choose r : ℚ) := by
    by_cases hr : r ≤ k
    · trans ∑ m ∈ Finset.Ico r (k + 1),
          (PowerSeries.coeff k (Fr m)).coeff p * (m.choose r : ℚ)
      · symm
        apply Finset.sum_subset (fun m hm => Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)
        intro m hm hnot
        simp only [Finset.mem_range, Finset.mem_Ico] at hm hnot
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      · trans ∑ a ∈ Finset.range (k + 1 - r),
            (PowerSeries.coeff k (Fr (r + a))).coeff p * ((r + a).choose r : ℚ)
        · rw [Finset.sum_Ico_eq_sum_range]
        · apply Finset.sum_subset (Finset.range_mono (by omega))
          intro a ha hnot
          simp only [Finset.mem_range] at ha hnot
          rw [coeff_Fr_eq_zero_of_lt (by omega), Polynomial.coeff_zero, zero_mul]
    · have hL : ∑ m ∈ Finset.range (k + 1),
          (PowerSeries.coeff k (Fr m)).coeff p * (m.choose r : ℚ) = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        have hm' := Finset.mem_range.mp hm
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      have hR : ∑ a ∈ Finset.range (k + 1),
          (PowerSeries.coeff k (Fr (r + a))).coeff p * ((r + a).choose r : ℚ) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        rw [coeff_Fr_eq_zero_of_lt (by omega), Polynomial.coeff_zero, zero_mul]
      rw [hL, hR]
  rw [hreidx]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Fr, mul_assoc, coeff_cQ_mul, Polynomial.coeff_C_mul]
  have hch : (((r + a).factorial : ℚ)⁻¹) * ((r + a).choose r : ℚ) =
      (a.factorial : ℚ)⁻¹ * (r.factorial : ℚ)⁻¹ := by
    have hmul : (r + a).choose r * r.factorial * a.factorial = (r + a).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show r ≤ r + a by omega)
      simpa [Nat.add_sub_cancel_left] using this
    have hq : ((r + a).choose r : ℚ) * (r.factorial : ℚ) * (a.factorial : ℚ) =
        ((r + a).factorial : ℚ) := by exact_mod_cast hmul
    have hr' : (r.factorial : ℚ) ≠ 0 := by positivity
    have ha' : (a.factorial : ℚ) ≠ 0 := by positivity
    have hra' : ((r + a).factorial : ℚ) ≠ 0 := by positivity
    field_simp
    linarith
  linear_combination (PowerSeries.coeff k (s0 * lnG ^ (r + a))).coeff p * hch

lemma Fpoly_bidiag (k p : ℕ) (hk : 1 ≤ k) :
    C (2 * ((k : ℚ) - 2 * p)) * Fpoly k p + C ((p : ℚ) + 1) * Fpoly k (p + 1) =
      (X + C ((k : ℚ) - 1)) * taylor 1 (Fpoly (k - 1) p) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  ext r
  have hLHS (f : FPS) :
      (PowerSeries.coeff (n + 1) (2 * tS * dt f + (1 - 4 * yS) * dy f)).coeff p =
      2 * (((n + 1 : ℕ) : ℚ) - 2 * p) * (PowerSeries.coeff (n + 1) f).coeff p +
      ((p : ℚ) + 1) * (PowerSeries.coeff (n + 1) f).coeff (p + 1) := by
    have h2 : (2 : FPS) = cQ 2 := by simpa using cQ_natCast 2
    have h4 : (4 : FPS) = cQ 4 := by simpa using cQ_natCast 4
    rw [h2, h4, map_add, Polynomial.coeff_add, mul_assoc (cQ 2), coeff_cQ_mul, coeff_succ_tS_mul,
      dt_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C,
      sub_mul, one_mul, map_sub, Polynomial.coeff_sub,
      mul_assoc (cQ 4), coeff_cQ_mul, coeff_yS_mul, dy_coeff,
      Polynomial.coeff_derivative, Polynomial.coeff_C_mul]
    cases p with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero]
      simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add, Nat.cast_add, Nat.cast_one]
      ring
    | succ q =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast
      ring
  have hRHS_sq (f : FPS) :
      (PowerSeries.coeff (n + 1) (tS ^ 2 * dt f)).coeff p =
      (n : ℚ) * (PowerSeries.coeff n f).coeff p := by
    rw [sq, mul_assoc, coeff_succ_tS_mul]
    cases n with
    | zero => rw [coeff_zero_tS_mul]; simp
    | succ m =>
      rw [coeff_succ_tS_mul, dt_coeff, Polynomial.coeff_mul_C]
      push_cast
      ring
  rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    coeff_Fpoly, coeff_Fpoly, Nat.add_sub_cancel, coeff_taylor_one_Fpoly]
  cases r with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, zero_add]
    have h := congrArg (fun f => (PowerSeries.coeff (n + 1) f).coeff p) Fr_pde_zero
    rw [hLHS, hRHS_sq] at h
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h ⊢
    exact h
  | succ r =>
    rw [Polynomial.coeff_X_mul, coeff_taylor_one_Fpoly]
    have h := congrArg (fun f => (PowerSeries.coeff (n + 1) f).coeff p) (Fr_pde_succ r)
    rw [hLHS, map_add, Polynomial.coeff_add, hRHS_sq, mul_assoc tS, coeff_succ_tS_mul] at h
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h ⊢
    exact h

/-! ### `base_column` at `p = 0` via `eval0 : FPS →+* PowerSeries ℚ` -/

noncomputable abbrev eval0 : FPS →+* PowerSeries ℚ :=
  PowerSeries.map (Polynomial.evalRingHom 0)

noncomputable abbrev dt0 := PowerSeries.derivative ℚ

lemma eval0_coeff (f : FPS) (n : ℕ) :
    PowerSeries.coeff n (eval0 f) = (PowerSeries.coeff n f).coeff 0 := by
  rw [PowerSeries.coeff_map]
  exact (Polynomial.coeff_zero_eq_eval_zero _).symm

lemma dt0_eval0 (f : FPS) : dt0 (eval0 f) = eval0 (dt f) := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_derivative, eval0_coeff, eval0_coeff, dt_coeff, Polynomial.coeff_mul_C]

lemma ode_unique0 (A f : PowerSeries ℚ) (h0 : PowerSeries.coeff 0 f = 0) (hd : dt0 f = A * f) :
    f = 0 := by
  suffices h : ∀ n, PowerSeries.coeff n f = 0 by apply PowerSeries.ext; exact h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ k =>
      have h1 := congrArg (PowerSeries.coeff k) hd
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
      have hsum : ∑ i ∈ Finset.range (k + 1),
          PowerSeries.coeff i A * PowerSeries.coeff (k - i) f = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [ih (k - i) (by omega), mul_zero]
      rw [hsum] at h1
      exact (mul_eq_zero.mp h1).resolve_right (by positivity)

lemma eval0_yS : eval0 yS = 0 := by
  apply PowerSeries.ext; intro n; rw [eval0_coeff, PowerSeries.coeff_C]; split_ifs <;> simp

lemma eval0_tS : eval0 tS = PowerSeries.X := by
  apply PowerSeries.ext; intro n; rw [eval0_coeff, PowerSeries.coeff_X, PowerSeries.coeff_X]
  split_ifs <;> simp

lemma eval0_s0 : eval0 s0 = 1 := by
  have h : eval0 s0 - 1 = 0 := by
    apply ode_unique0 0
    · rw [map_sub, eval0_coeff, coeff_zero_s0]; simp
    · rw [map_sub, dt0_eval0, dt_s0, map_mul, map_mul, map_mul, eval0_yS, dt0.map_one_eq_zero]
      simp
  exact sub_eq_zero.mp h

lemma one_sub_X_mul_eval0_up : (1 - PowerSeries.X) * eval0 up = 1 := by
  have h : (1 - PowerSeries.X) * eval0 up - 1 = 0 := by
    apply ode_unique0 (eval0 up)
    · rw [map_sub, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [coeff_zero_up]
    · have hd1 : dt0 (1 - PowerSeries.X) = -1 := by
        rw [map_sub, dt0.map_one_eq_zero, PowerSeries.derivative_X]; ring
      have hdup : dt0 (eval0 up) = eval0 up ^ 2 := by
        rw [dt0_eval0, dt_up, map_add, map_pow, map_mul, map_mul, eval0_yS]
        simp
      have hmul : dt0 ((1 - PowerSeries.X) * eval0 up) =
          (1 - PowerSeries.X) * dt0 (eval0 up) + eval0 up * dt0 (1 - PowerSeries.X) := by
        simp [dt0.leibniz]
      rw [map_sub, hmul, hd1, hdup, dt0.map_one_eq_zero]
      ring
  exact sub_eq_zero.mp h

lemma Fpoly_zero_zero : Fpoly 0 0 = 1 := by
  ext r
  rw [coeff_Fpoly]
  cases r with
  | zero => rw [Fr_zero, coeff_zero_s0]
  | succ r =>
    rw [coeff_Fr_eq_zero_of_lt (by omega), Polynomial.coeff_zero, Polynomial.coeff_one,
      if_neg (by omega)]

lemma Fpoly_base_column (n : ℕ) :
    (X + C ((n : ℚ) + 2)) * taylor 1 (Fpoly (n + 1) 0) =
      (X + 1) * Fpoly (n + 1) 0 + (X + C ((n : ℚ) + 1)) * taylor 1 (Fpoly n 0) := by
  have hdt0_mul (a b : PowerSeries ℚ) : dt0 (a * b) = a * dt0 b + b * dt0 a := by
    simp [dt0.leibniz]
  have hu0 : PowerSeries.X * eval0 G = eval0 u := by
    rw [← eval0_tS, ← map_mul, tS_mul_G]
  have hdtu0 : dt0 (eval0 u) = eval0 up := by
    rw [dt0_eval0, dt_u]
  have hGdtlnG0 : eval0 u * dt0 (eval0 lnG) = eval0 up - eval0 G := by
    have h1 := congrArg eval0 G_mul_dt_lnG
    have h2 := congrArg eval0 G_add_tS_dt_G
    rw [map_mul, ← dt0_eval0, ← dt0_eval0] at h1
    rw [map_add, map_mul, eval0_tS, ← dt0_eval0] at h2
    rw [← hu0, mul_assoc, h1]
    linear_combination h2
  have hcoeff_X (f : PowerSeries ℚ) (m : ℕ) :
      PowerSeries.coeff (m + 1) (PowerSeries.X * f) = PowerSeries.coeff m f := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro b _ hb; simp [PowerSeries.coeff_X, hb]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hstep_series (r : ℕ) :
      (1 - PowerSeries.X) * dt0 (PowerSeries.X * eval0 (G * Fr r)) =
        eval0 (Fr r) +
          match r with
          | 0 => 0
          | s + 1 => eval0 (Fr s) - (1 - PowerSeries.X) * eval0 (G * Fr s) := by
    have hXGF : PowerSeries.X * eval0 (G * Fr r) = eval0 u * eval0 (Fr r) := by
      rw [map_mul, ← mul_assoc, hu0]
    rw [hXGF, hdt0_mul, hdtu0]
    cases r with
    | zero =>
      dsimp only
      rw [Fr_zero, eval0_s0, dt0.map_one_eq_zero, mul_zero, zero_add, one_mul,
        one_sub_X_mul_eval0_up, add_zero]
    | succ s =>
      dsimp only
      have hfac : ((s + 1).factorial : ℚ)⁻¹ * ((s : ℚ) + 1) = (s.factorial : ℚ)⁻¹ := by
        rw [Nat.factorial_succ]; push_cast
        rw [mul_inv, mul_comm ((s : ℚ) + 1)⁻¹, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      have hdtFr0 : dt0 (eval0 (Fr (s + 1))) = eval0 (Fr s) * dt0 (eval0 lnG) := by
        rw [dt0_eval0]
        have hdt : dt (Fr (s + 1)) =
            cQ (((s + 1).factorial : ℚ)⁻¹) * dt s0 * lnG ^ (s + 1) + Fr s * dt lnG := by
          have hfac' : cQ (((s + 1).factorial : ℚ)⁻¹) * ((s + 1 : ℕ) : FPS) =
              cQ ((s.factorial : ℚ)⁻¹) := by
            have hc : ((s + 1 : ℕ) : FPS) = cQ ((s : ℚ) + 1) := by
              rw [cQ_natCast]; push_cast; rfl
            rw [hc]
            simp only [cQ, ← map_mul, hfac]
          simp only [Fr, dt_mul, dt_cQ, dt_pow, Nat.add_sub_cancel]
          linear_combination s0 * lnG ^ s * dt lnG * hfac'
        rw [hdt, map_add, map_mul, map_mul, dt_s0, map_mul, map_mul, map_mul, eval0_yS]
        simp [dt0_eval0]
      rw [hdtFr0, map_mul eval0 G (Fr s)]
      have hmul1 : (1 - PowerSeries.X) * (eval0 u * (eval0 (Fr s) * dt0 (eval0 lnG))) =
          (1 - PowerSeries.X) * eval0 (Fr s) * (eval0 up - eval0 G) := by
        linear_combination (1 - PowerSeries.X) * eval0 (Fr s) * hGdtlnG0
      linear_combination hmul1 + eval0 (Fr (s + 1)) * one_sub_X_mul_eval0_up +
        eval0 (Fr s) * one_sub_X_mul_eval0_up
  ext r
  have h1 := congrArg (PowerSeries.coeff (n + 1)) (hstep_series r)
  rw [sub_mul, one_mul, map_sub, hcoeff_X, PowerSeries.coeff_derivative,
    PowerSeries.coeff_derivative, hcoeff_X, hcoeff_X] at h1
  simp only [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  cases r with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul_zero]
    simp only [zero_add, add_zero, coeff_Fpoly, coeff_taylor_one_Fpoly, eval0_coeff,
      Nat.cast_add, Nat.cast_one] at h1 ⊢
    linarith
  | succ s =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
    rw [map_add, map_sub, sub_mul, one_mul, map_sub, hcoeff_X] at h1
    simp only [coeff_Fpoly, coeff_taylor_one_Fpoly, eval0_coeff, Nat.cast_add, Nat.cast_one] at h1 ⊢
    linarith

/-! ### 6. Matrix `M`, equivalence with `schurCoefficient`, and `U p = C (r_const k p) * Fpoly k p` -/

def M (k j p : ℕ) : ℚ :=
  if p ≤ j then
    (((k - 2 * p).choose (j - p) : ℚ) -
      if j = p then 0 else ((k - 2 * p).choose (j - p - 1) : ℚ))
  else 0

lemma M_eq_zero_of_lt {k j p : ℕ} (h : j < p) : M k j p = 0 := by
  simp [M, show ¬ p ≤ j by omega]

lemma M_j_zero (k : ℕ) : M k 0 0 = 1 := by simp [M]

lemma M_bidiag_identity (n j p : ℕ) (hj : 2 * (j + 1) ≤ n + 1) (hp : 2 * p ≤ n + 1) :
    ((n : ℚ) + 2 - j) * M (n + 1) j p + ((j : ℚ) + 1) * M (n + 1) (j + 1) p =
      2 * ((n : ℚ) + 1 - 2 * p) * M n j p +
      (p : ℚ) * (if p = 0 then 0 else M n j (p - 1)) := by
  have hpascal (a b : ℕ) :
      ((a + 1).choose (b + 1) : ℚ) = (a.choose b : ℚ) + (a.choose (b + 1) : ℚ) := by
    exact_mod_cast Nat.choose_succ_succ a b
  have hcomb_right (a b : ℕ) (hb : b ≤ a) :
      ((b : ℚ) + 1) * (a.choose (b + 1) : ℚ) = ((a : ℚ) - b) * (a.choose b : ℚ) := by
    have h : (b + 1) * a.choose (b + 1) = (a - b) * a.choose b := by
      have := Nat.choose_succ_right_eq a b
      linarith
    have hq : ((b : ℚ) + 1) * (a.choose (b + 1) : ℚ) =
        ((a - b : ℕ) : ℚ) * (a.choose b : ℚ) := by exact_mod_cast h
    rw [Nat.cast_sub hb] at hq
    exact hq
  have hcomb_up (a b : ℕ) (hb : b ≤ a) :
      ((a : ℚ) + 1 - b) * ((a + 1).choose b : ℚ) = ((a : ℚ) + 1) * (a.choose b : ℚ) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hb
    have h2 := Nat.choose_mul_factorial_mul_factorial (show b ≤ a + 1 by omega)
    have hsub : a + 1 - b = (a - b) + 1 := by omega
    rw [hsub, Nat.factorial_succ, Nat.factorial_succ] at h2
    have hq1 : (a.choose b : ℚ) * (b.factorial : ℚ) * ((a - b).factorial : ℚ) =
        (a.factorial : ℚ) := by exact_mod_cast h1
    have hq2 : ((a + 1).choose b : ℚ) * (b.factorial : ℚ) *
        ((((a - b : ℕ) : ℚ) + 1) * ((a - b).factorial : ℚ)) =
        (((a : ℚ) + 1) * (a.factorial : ℚ)) := by
      have : (a + 1).choose b * b.factorial * ((a - b + 1) * (a - b).factorial) =
          (a + 1) * a.factorial := h2
      exact_mod_cast this
    rw [Nat.cast_sub hb] at hq2
    have hfac : (b.factorial : ℚ) * ((a - b).factorial : ℚ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hfac
    linear_combination hq2 - ((a : ℚ) + 1) * hq1
  by_cases hpj : j + 1 < p
  · have h1 : M (n + 1) j p = 0 := M_eq_zero_of_lt (by omega)
    have h2 : M (n + 1) (j + 1) p = 0 := M_eq_zero_of_lt (by omega)
    have h3 : M n j p = 0 := M_eq_zero_of_lt (by omega)
    have h4 : M n j (p - 1) = 0 := M_eq_zero_of_lt (by omega)
    rw [h1, h2, h3, if_neg (by omega : p ≠ 0), h4]
    ring
  by_cases hpj1 : p = j + 1
  · subst p
    have h1 : M (n + 1) j (j + 1) = 0 := M_eq_zero_of_lt (by omega)
    have h2 : M (n + 1) (j + 1) (j + 1) = 1 := by simp [M]
    have h3 : M n j (j + 1) = 0 := M_eq_zero_of_lt (by omega)
    have h4 : M n j j = 1 := by simp [M]
    rw [h1, h2, h3, if_neg (by omega : j + 1 ≠ 0), Nat.add_sub_cancel, h4]
    push_cast
    ring
  have hp_le_j : p ≤ j := by omega
  set a : ℕ := n - 2 * p
  have ha1 : n + 1 - 2 * p = a + 1 := by omega
  have ha_cast : (a : ℚ) = (n : ℚ) - 2 * p := by
    have h : a + 2 * p = n := by omega
    have hq : (a : ℚ) + 2 * p = n := by exact_mod_cast h
    linarith
  cases p with
  | zero =>
    rw [if_pos rfl]
    simp only [M, Nat.zero_le, ↓reduceIte, mul_zero, Nat.sub_zero, Nat.cast_zero, add_zero]
    cases j with
    | zero =>
      simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, sub_zero, one_ne_zero,
        Nat.choose_one_right, Nat.cast_add, Nat.cast_zero, zero_add]
      rw [Nat.choose_zero_right]
      push_cast
      ring
    | succ j' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hp1 := hpascal n j'
      have hp2 := hpascal n (j' + 1)
      have hc1 := hcomb_right n j' (by omega)
      have hc2 := hcomb_right n (j' + 1) (by omega)
      have hu1 := hcomb_up n j' (by omega)
      push_cast at hp1 hp2 hc1 hc2 hu1 ⊢
      linear_combination ((n : ℚ) - j' + 1) * hp1 + ((j' : ℚ) + 2) * (hp2 - hp1) -
        hu1 + hc2 - 2 * hc1
  | succ p' =>
    have hprev : n - 2 * p' = a + 2 := by omega
    have hsub1 : j - p' = (j - (p' + 1)) + 1 := by omega
    set b : ℕ := j - (p' + 1)
    have hM_n1_j : M (n + 1) j (p' + 1) =
        ((a + 1).choose b : ℚ) - (if b = 0 then 0 else ((a + 1).choose (b - 1) : ℚ)) := by
      simp only [M, hp_le_j, ↓reduceIte, ha1]
      have hjp : j = p' + 1 ↔ b = 0 := by omega
      simp [b, hjp]
    have hM_n1_j1 : M (n + 1) (j + 1) (p' + 1) =
        ((a + 1).choose (b + 1) : ℚ) - ((a + 1).choose b : ℚ) := by
      simp only [M, show p' + 1 ≤ j + 1 by omega, ↓reduceIte, ha1,
        show j + 1 ≠ p' + 1 by omega, show j + 1 - (p' + 1) = b + 1 by omega, Nat.add_sub_cancel]
    have hM_n_j : M n j (p' + 1) =
        (a.choose b : ℚ) - (if b = 0 then 0 else (a.choose (b - 1) : ℚ)) := by
      simp only [M, hp_le_j, ↓reduceIte]
      have hjp : j = p' + 1 ↔ b = 0 := by omega
      simp [a, b, hjp]
    have hM_n_jp : M n j p' =
        ((a + 2).choose (b + 1) : ℚ) - ((a + 2).choose b : ℚ) := by
      simp only [M, show p' ≤ j by omega, ↓reduceIte, hprev,
        show j ≠ p' by omega, hsub1, Nat.add_sub_cancel]
    rw [if_neg (by omega : p' + 1 ≠ 0), Nat.add_sub_cancel,
      hM_n1_j, hM_n1_j1, hM_n_j, hM_n_jp]
    have hca : (n : ℚ) = (a : ℚ) + 2 * ((p' : ℚ) + 1) := by push_cast at ha_cast ⊢; linarith
    cases hb : b with
    | zero =>
      have hj_eq : (j : ℚ) = (p' : ℚ) + 1 := by
        have : j = p' + 1 := by omega
        exact_mod_cast this
      simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, sub_zero, zero_add,
        Nat.choose_one_right, Nat.cast_add, Nat.cast_ofNat]
      rw [hj_eq, hca]
      ring
    | succ b' =>
      have hj_eq : (j : ℚ) = (b' : ℚ) + (p' : ℚ) + 2 := by
        have : j = b' + p' + 2 := by omega
        exact_mod_cast this
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hp1 := hpascal a b'
      have hp2 := hpascal a (b' + 1)
      have hp3 := hpascal (a + 1) b'
      have hp4 := hpascal (a + 1) (b' + 1)
      have he1 := hcomb_up a b' (by omega)
      have he2 := hcomb_right a b' (by omega)
      have he3 := hcomb_right a (b' + 1) (by omega)
      rw [hj_eq, hca]
      push_cast at hp1 hp2 hp3 hp4 he1 he2 he3 ⊢
      linear_combination
        ((a : ℚ) + p' - b' + 2) * hp1 +
        ((b' : ℚ) + p' + 3) * (hp2 - hp1) -
        ((p' : ℚ) + 1) * (hp4 - hp3) -
        ((p' : ℚ) + 1) * hp2 -
        he1 + he3 - 2 * he2

noncomputable def Qpoly (j k : ℕ) : Polynomial ℚ :=
  ∑ p ∈ Finset.range (k / 2 + 1), C (M k j p) * Fpoly k p

lemma Qpoly_zero_k (k : ℕ) : Qpoly 0 k = Fpoly k 0 := by
  unfold Qpoly
  rw [Finset.sum_eq_single 0]
  · simp [M_j_zero]
  · intro p _ hp
    rw [M_eq_zero_of_lt (by omega), map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma Qpoly_triangle (n j : ℕ) (hj : 2 * (j + 1) ≤ n + 1) :
    C ((n : ℚ) + 2 - j) * Qpoly j (n + 1) + C ((j : ℚ) + 1) * Qpoly (j + 1) (n + 1) =
      (X + C (n : ℚ)) * taylor 1 (Qpoly j n) := by
  unfold Qpoly
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, map_sum, Finset.mul_sum]
  have hLHS : ∑ p ∈ Finset.range ((n + 1) / 2 + 1),
      (C ((n : ℚ) + 2 - j) * (C (M (n + 1) j p) * Fpoly (n + 1) p) +
       C ((j : ℚ) + 1) * (C (M (n + 1) (j + 1) p) * Fpoly (n + 1) p)) =
      ∑ p ∈ Finset.range ((n + 1) / 2 + 1),
        (C (2 * ((n : ℚ) + 1 - 2 * p) * M n j p) * Fpoly (n + 1) p +
         C ((p : ℚ) * (if p = 0 then 0 else M n j (p - 1))) * Fpoly (n + 1) p) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.mem_range.mp hp
    have hid := M_bidiag_identity n j p hj (by omega)
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← add_mul, ← map_add, hid,
      map_add, add_mul]
  rw [hLHS, Finset.sum_add_distrib]
  have hshift : ∑ p ∈ Finset.range ((n + 1) / 2 + 1),
      C ((p : ℚ) * (if p = 0 then 0 else M n j (p - 1))) * Fpoly (n + 1) p =
      ∑ p ∈ Finset.range (n / 2 + 1),
        C (M n j p) * (C ((p : ℚ) + 1) * Fpoly (n + 1) (p + 1)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, map_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hsub : (n + 1) / 2 ≤ n / 2 + 1 := by omega
    rw [← Finset.sum_subset (Finset.range_mono hsub)]
    · apply Finset.sum_congr rfl
      intro p _
      push_cast
      rw [← mul_assoc, ← map_mul, mul_comm (M n j p)]
    · intro p hp hnot
      simp only [Finset.mem_range] at hp hnot
      have hFz : Fpoly (n + 1) (p + 1) = 0 := by
        ext r
        rw [coeff_Fpoly, Polynomial.coeff_zero]
        have hdb : DegBound (Fr r) := by
          unfold Fr
          rw [mul_assoc]
          intro a b hab
          rw [coeff_cQ_mul, Polynomial.coeff_C_mul,
            degBound_mul degBound_s0 (degBound_pow degBound_lnG r) a b hab, mul_zero]
        exact hdb (n + 1) (p + 1) (by omega)
      rw [hFz, mul_zero, mul_zero]
  have hfirst : ∑ p ∈ Finset.range ((n + 1) / 2 + 1),
      C (2 * ((n : ℚ) + 1 - 2 * p) * M n j p) * Fpoly (n + 1) p =
      ∑ p ∈ Finset.range (n / 2 + 1),
        C (M n j p) * (C (2 * (((n + 1 : ℕ) : ℚ) - 2 * p)) * Fpoly (n + 1) p) := by
    have hsub : n / 2 + 1 ≤ (n + 1) / 2 + 1 := by omega
    symm
    rw [← Finset.sum_subset (Finset.range_mono hsub)]
    · apply Finset.sum_congr rfl
      intro p _
      push_cast
      rw [← mul_assoc, ← map_mul, mul_comm (M n j p)]
    · intro p hp hnot
      simp only [Finset.mem_range] at hp hnot
      have h2p : 2 * p = n + 1 := by omega
      have h0 : (n : ℚ) + 1 - 2 * (p : ℚ) = 0 := by
        have hq : (2 : ℚ) * p = n + 1 := by exact_mod_cast h2p
        linarith
      rw [h0, mul_zero, zero_mul, map_zero, zero_mul]
  rw [hfirst, hshift, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← mul_add, Fpoly_bidiag (n + 1) p (by omega)]
  have ht1 : taylor 1 (C (M n j p) * Fpoly n p) = C (M n j p) * taylor 1 (Fpoly n p) := by
    rw [taylor_apply, taylor_apply, mul_comp, C_comp]
  rw [ht1, Nat.add_sub_cancel]
  push_cast
  simp only [add_sub_cancel_right]
  ring

lemma Qpoly_eval (j k : ℕ) (hj : 2 * j ≤ k) (d : ℕ) :
    (schurCoefficient k j d : ℚ) =
      (∏ i ∈ Finset.range k, ((d : ℚ) + 1 - i)) * (Qpoly j k).eval ((d : ℚ) + 1 - k) := by
  induction j generalizing k d with
  | zero =>
    rw [Qpoly_zero_k]
    exact base_eval (fun m => Fpoly m 0) Fpoly_zero_zero Fpoly_base_column k d
  | succ j ih =>
    cases k with
    | zero => omega
    | succ n =>
      have h := congrArg (eval ((d : ℚ) + 1 - ((n + 1 : ℕ) : ℚ))) (Qpoly_triangle n j hj)
      simp only [eval_add, eval_mul, eval_C, eval_X, taylor_apply, eval_comp] at h
      rw [show (d : ℚ) + 1 - ((n + 1 : ℕ) : ℚ) + 1 = d + 1 - n by push_cast; ring,
        show (d : ℚ) + 1 - ((n + 1 : ℕ) : ℚ) + n = d by push_cast; ring] at h
      have e : ((n : ℚ) + 2 - j) * (schurCoefficient (n + 1) j d : ℚ) +
          ((j : ℚ) + 1) * (schurCoefficient (n + 1) (j + 1) d : ℚ) =
          ((d : ℚ) + 1 - n) * d * (schurCoefficient n j d : ℚ) := by
        exact_mod_cast schur_lower n j d
      rw [ih (n + 1) (by omega) d, ih n (by omega) d] at e
      apply mul_left_cancel₀ (show (j : ℚ) + 1 ≠ 0 by positivity)
      rw [Finset.prod_range_succ] at e ⊢
      linear_combination e - ((∏ i ∈ Finset.range n, ((d : ℚ) + 1 - i)) * ((d : ℚ) + 1 - n)) * h

lemma M_eq_c_mul_W_mul_r (k j p : ℕ) (hj : j ≤ k / 2) (hp : p ≤ k / 2) :
    let m := k / 2
    let L := fun i : ℕ => (i : ℚ) * (k + 1 - (i : ℚ))
    let c := fun a : ℕ => (((k + 1).choose a : ℚ) * (k + 1 - 2 * (a : ℚ))) / (k + 1)
    let Wk := fun a q : ℕ =>
      ∏ i ∈ Finset.range q, if i < m then max 0 ((L a - L i) / (L m - L i)) else 0
    let rconst := ((k - 2 * p).factorial : ℚ) / (k.factorial : ℚ) *
      ∏ i ∈ Finset.range p, (L m - L i)
    M k j p = c j * Wk j p * rconst := by
  intro m L c Wk rconst
  have inc (a b : ℕ) (hab : a < b) (hb : b ≤ m) : L a < L b := by
    have h1 : 0 < (k : ℚ) + 1 - b - a := by
      have : (b : ℚ) + a < (k : ℚ) + 1 := by exact_mod_cast (show b + a < k + 1 by omega)
      linarith
    have h2 : (a : ℚ) < b := by exact_mod_cast hab
    dsimp [L]
    nlinarith only [mul_pos (sub_pos.mpr h2) h1]
  by_cases hpj : j < p
  · rw [M_eq_zero_of_lt hpj]
    have hW0 : Wk j p = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_range.mpr hpj)
      rw [if_pos (by omega : j < m), sub_self, zero_div, max_self]
    rw [hW0, mul_zero, zero_mul]
  have hp_le_j : p ≤ j := by omega
  have hprod : Wk j p * ∏ i ∈ Finset.range p, (L m - L i) =
      ∏ i ∈ Finset.range p, (L j - L i) := by
    dsimp [Wk]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have him : i < m := by omega
    have hij : i < j := by omega
    have hpos_num : 0 < L j - L i := sub_pos.mpr (inc i j hij hj)
    have hpos_den : 0 < L m - L i := sub_pos.mpr (inc i m him le_rfl)
    rw [if_pos him, max_eq_right (div_nonneg hpos_num.le hpos_den.le),
      div_mul_cancel₀ _ hpos_den.ne']
  have hprod_fact : ∀ q ≤ j, (∏ i ∈ Finset.range q, (L j - L i)) *
      (((j - q).factorial : ℚ) * ((k + 1 - j - q).factorial : ℚ)) =
      (j.factorial : ℚ) * ((k + 1 - j).factorial : ℚ) := by
    intro q
    induction q with
    | zero => intro _; simp
    | succ q ih =>
      intro hqj
      rw [Finset.prod_range_succ]
      have hL : L j - L q = ((j - q : ℕ) : ℚ) * ((k + 1 - j - q : ℕ) : ℚ) := by
        rw [Nat.cast_sub (by omega : q ≤ j), Nat.cast_sub (by omega : q ≤ k + 1 - j),
          Nat.cast_sub (by omega : j ≤ k + 1)]
        push_cast
        dsimp [L]
        ring
      have hf1 : ((j - q : ℕ) : ℚ) * ((j - (q + 1)).factorial : ℚ) = ((j - q).factorial : ℚ) := by
        have : j - q = (j - (q + 1)) + 1 := by omega
        rw [this, Nat.factorial_succ]
        push_cast
        ring
      have hf2 : ((k + 1 - j - q : ℕ) : ℚ) * ((k + 1 - j - (q + 1)).factorial : ℚ) =
          ((k + 1 - j - q).factorial : ℚ) := by
        have : k + 1 - j - q = (k + 1 - j - (q + 1)) + 1 := by omega
        rw [this, Nat.factorial_succ]
        push_cast
        ring
      have hih := ih (by omega)
      rw [hL]
      calc (∏ i ∈ Finset.range q, (L j - L i)) *
            (((j - q : ℕ) : ℚ) * ((k + 1 - j - q : ℕ) : ℚ)) *
            (((j - (q + 1)).factorial : ℚ) * ((k + 1 - j - (q + 1)).factorial : ℚ))
          = (∏ i ∈ Finset.range q, (L j - L i)) *
            ((((j - q : ℕ) : ℚ) * ((j - (q + 1)).factorial : ℚ)) *
             (((k + 1 - j - q : ℕ) : ℚ) * ((k + 1 - j - (q + 1)).factorial : ℚ))) := by ring
        _ = (∏ i ∈ Finset.range q, (L j - L i)) *
            (((j - q).factorial : ℚ) * ((k + 1 - j - q).factorial : ℚ)) := by rw [hf1, hf2]
        _ = (j.factorial : ℚ) * ((k + 1 - j).factorial : ℚ) := hih
  have hM_fact : M k j p * (((j - p).factorial : ℚ) * ((k + 1 - j - p).factorial : ℚ)) =
      ((k - 2 * p).factorial : ℚ) * ((k : ℚ) + 1 - 2 * j) := by
    simp only [M, hp_le_j, ↓reduceIte]
    have h1 : ((k - 2 * p).choose (j - p) : ℚ) *
        (((j - p).factorial : ℚ) * ((k - j - p).factorial : ℚ)) = ((k - 2 * p).factorial : ℚ) := by
      have := Nat.choose_mul_factorial_mul_factorial (show j - p ≤ k - 2 * p by omega)
      rw [show k - 2 * p - (j - p) = k - j - p by omega] at this
      exact_mod_cast (by linarith : (k - 2 * p).choose (j - p) * ((j - p).factorial * (k - j - p).factorial) = (k - 2 * p).factorial)
    have hkj : ((k + 1 - j - p).factorial : ℚ) =
        ((k + 1 - j - p : ℕ) : ℚ) * ((k - j - p).factorial : ℚ) := by
      have : k + 1 - j - p = (k - j - p) + 1 := by omega
      rw [this, Nat.factorial_succ]; push_cast; ring
    by_cases hjp : j = p
    · subst j
      simp only [↓reduceIte, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, sub_zero,
        Nat.factorial_zero, one_mul]
      rw [show k + 1 - p - p = (k - 2 * p) + 1 by omega, Nat.factorial_succ]
      have hcast : ((k - 2 * p : ℕ) : ℚ) = (k : ℚ) - 2 * p := by
        rw [Nat.cast_sub (by omega : 2 * p ≤ k)]; push_cast; ring
      push_cast; rw [hcast]; ring
    · rw [if_neg hjp]
      have h2 : ((k - 2 * p).choose (j - p - 1) : ℚ) *
          (((j - p - 1).factorial : ℚ) * ((k + 1 - j - p).factorial : ℚ)) =
          ((k - 2 * p).factorial : ℚ) := by
        have := Nat.choose_mul_factorial_mul_factorial (show j - p - 1 ≤ k - 2 * p by omega)
        rw [show k - 2 * p - (j - p - 1) = k + 1 - j - p by omega] at this
        exact_mod_cast (by linarith : (k - 2 * p).choose (j - p - 1) * ((j - p - 1).factorial * (k + 1 - j - p).factorial) = (k - 2 * p).factorial)
      have hjp_f : ((j - p).factorial : ℚ) = ((j - p : ℕ) : ℚ) * ((j - p - 1).factorial : ℚ) := by
        have : j - p = (j - p - 1) + 1 := by omega
        rw [this, Nat.factorial_succ]; push_cast; ring
      have hc1 : ((k + 1 - j - p : ℕ) : ℚ) = (k : ℚ) + 1 - j - p := by
        rw [Nat.cast_sub (by omega : p ≤ k + 1 - j), Nat.cast_sub (by omega : j ≤ k + 1)]
        push_cast; ring
      have hc2 : ((j - p : ℕ) : ℚ) = (j : ℚ) - p := by
        rw [Nat.cast_sub (by omega : p ≤ j)]
      calc (((k - 2 * p).choose (j - p) : ℚ) - ((k - 2 * p).choose (j - p - 1) : ℚ)) *
            (((j - p).factorial : ℚ) * ((k + 1 - j - p).factorial : ℚ))
          = ((k + 1 - j - p : ℕ) : ℚ) * (((k - 2 * p).choose (j - p) : ℚ) *
              (((j - p).factorial : ℚ) * ((k - j - p).factorial : ℚ))) -
            ((j - p : ℕ) : ℚ) * (((k - 2 * p).choose (j - p - 1) : ℚ) *
              (((j - p - 1).factorial : ℚ) * ((k + 1 - j - p).factorial : ℚ))) := by
            rw [hkj, hjp_f]; ring
        _ = ((k + 1 - j - p : ℕ) : ℚ) * ((k - 2 * p).factorial : ℚ) -
            ((j - p : ℕ) : ℚ) * ((k - 2 * p).factorial : ℚ) := by rw [h1, h2]
        _ = ((k - 2 * p).factorial : ℚ) * ((k : ℚ) + 1 - 2 * j) := by rw [hc1, hc2]; ring
  have hc_fact : c j * ((j.factorial : ℚ) * ((k + 1 - j).factorial : ℚ)) =
      (k.factorial : ℚ) * ((k : ℚ) + 1 - 2 * j) := by
    dsimp [c]
    have hch : ((k + 1).choose j : ℚ) * ((j.factorial : ℚ) * ((k + 1 - j).factorial : ℚ)) =
        ((k + 1).factorial : ℚ) := by
      have := Nat.choose_mul_factorial_mul_factorial (show j ≤ k + 1 by omega)
      exact_mod_cast (by linarith : (k + 1).choose j * (j.factorial * (k + 1 - j).factorial) = (k + 1).factorial)
    rw [Nat.factorial_succ] at hch
    push_cast at hch
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    linear_combination ((k : ℚ) + 1 - 2 * j) * hch
  have hden : ((j - p).factorial : ℚ) * ((k + 1 - j - p).factorial : ℚ) ≠ 0 := by positivity
  have hden2 : (k.factorial : ℚ) ≠ 0 := by positivity
  apply mul_right_cancel₀ hden
  apply mul_right_cancel₀ hden2
  dsimp [rconst]
  calc M k j p * (((j - p).factorial : ℚ) * ((k + 1 - j - p).factorial : ℚ)) * (k.factorial : ℚ)
      = ((k - 2 * p).factorial : ℚ) * ((k : ℚ) + 1 - 2 * j) * (k.factorial : ℚ) := by
        rw [hM_fact]
    _ = ((k - 2 * p).factorial : ℚ) *
        (c j * ((j.factorial : ℚ) * ((k + 1 - j).factorial : ℚ))) := by
        rw [hc_fact]; ring
    _ = ((k - 2 * p).factorial : ℚ) *
        (c j * ((∏ i ∈ Finset.range p, (L j - L i)) *
          (((j - p).factorial : ℚ) * ((k + 1 - j - p).factorial : ℚ)))) := by
        rw [← hprod_fact p hp_le_j]
    _ = ((k - 2 * p).factorial : ℚ) *
        (c j * ((Wk j p * ∏ i ∈ Finset.range p, (L m - L i)) *
          (((j - p).factorial : ℚ) * ((k + 1 - j - p).factorial : ℚ)))) := by
        rw [hprod]
    _ = c j * Wk j p *
        (((k - 2 * p).factorial : ℚ) / (k.factorial : ℚ) * ∏ i ∈ Finset.range p, (L m - L i)) *
        (((j - p).factorial : ℚ) * ((k + 1 - j - p).factorial : ℚ)) * (k.factorial : ℚ) := by
        field_simp

/-! ### 7. Exact support of `Fpoly k p` -/

lemma nonneg_Fr (r : ℕ) : Nonneg (Fr r) := by
  unfold Fr
  rw [mul_assoc]
  exact nonneg_cQ_mul (by positivity) (nonneg_mul nonneg_s0 (nonneg_pow nonneg_lnG r))

lemma lnG_sub_bound : ∀ r n p : ℕ, n < p + r → (PowerSeries.coeff n (lnG ^ r)).coeff p = 0 := by
  intro r
  induction r with
  | zero =>
    intro n p hp
    simp only [pow_zero, add_zero] at hp ⊢
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_one, Polynomial.coeff_one,
        if_neg (by omega : p ≠ 0)]
    | succ k => simp
  | succ r ih =>
    intro n p hp
    rw [pow_succ, fps_coeff_mul_range, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    rw [poly_coeff_mul_range]
    apply Finset.sum_eq_zero
    intro q hq
    have hi' := Finset.mem_range.mp hi
    have hq' := Finset.mem_range.mp hq
    by_cases h1 : i < q + r
    · rw [ih i q h1, zero_mul]
    · by_cases hx2 : n - i = 0
      · rw [hx2, coeff_zero_lnG, Polynomial.coeff_zero, mul_zero]
      · have hlt : n - i < 2 * (p - q) := by omega
        rw [degBound_lnG (n - i) (p - q) hlt, mul_zero]

lemma Fr_zero_of_lt_add (r k p : ℕ) (h : k < p + r) :
    (PowerSeries.coeff k (Fr r)).coeff p = 0 := by
  unfold Fr
  rw [mul_assoc, coeff_cQ_mul, Polynomial.coeff_C_mul, fps_coeff_mul_range,
    Polynomial.finsetSum_coeff]
  have hsum : ∑ i ∈ Finset.range (k + 1),
      (PowerSeries.coeff i s0 * PowerSeries.coeff (k - i) (lnG ^ r)).coeff p = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [poly_coeff_mul_range]
    apply Finset.sum_eq_zero
    intro q hq
    have hi' := Finset.mem_range.mp hi
    have hq' := Finset.mem_range.mp hq
    by_cases h1 : i < 2 * q
    · rw [degBound_s0 i q h1, zero_mul]
    · rw [lnG_sub_bound r (k - i) (p - q) (by omega), mul_zero]
  rw [hsum, mul_zero]

lemma pos_lnG_pow : ∀ a b : ℕ, 0 < (PowerSeries.coeff (2 * a + b) (lnG ^ (a + b))).coeff a := by
  intro a
  induction a with
  | zero =>
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      simp only [mul_zero, zero_add] at ih ⊢
      rw [pow_succ]
      have hge := fps_mul_coeff_ge (nonneg_pow nonneg_lnG b) nonneg_lnG b 1 0 0
      rw [add_zero] at hge
      linarith [mul_pos ih pos_lnG_1_0]
  | succ a ih =>
    intro b
    rw [show a + 1 + b = (a + b) + 1 by omega, pow_succ]
    have hge := fps_mul_coeff_ge (nonneg_pow nonneg_lnG (a + b)) nonneg_lnG (2 * a + b) 2 a 1
    rw [show 2 * a + b + 2 = 2 * (a + 1) + b by omega] at hge
    linarith [mul_pos (ih b) pos_lnG_2_1]

lemma pos_Fr (k p r : ℕ) (hp1 : 1 ≤ p) (hp2 : 2 * p ≤ k) (hpr : p + r ≤ k) :
    0 < (PowerSeries.coeff k (Fr r)).coeff p := by
  unfold Fr
  rw [mul_assoc, coeff_cQ_mul, Polynomial.coeff_C_mul]
  refine mul_pos (by positivity) ?_
  by_cases hle : p ≤ r
  · by_cases heq : p + r = k
    · have hge := fps_mul_coeff_ge nonneg_s0 (nonneg_pow nonneg_lnG r) 0 k 0 p
      rw [zero_add, zero_add, coeff_zero_s0] at hge
      have h0 : (1 : Polynomial ℚ).coeff 0 = 1 := by simp
      rw [h0, one_mul] at hge
      have hln := pos_lnG_pow p (r - p)
      rw [show 2 * p + (r - p) = k by omega, show p + (r - p) = r by omega] at hln
      linarith
    · have hge := fps_mul_coeff_ge nonneg_s0 (nonneg_pow nonneg_lnG r)
        (k - (r + p - 1)) (r + p - 1) 1 (p - 1)
      rw [show k - (r + p - 1) + (r + p - 1) = k by omega,
        show 1 + (p - 1) = p by omega] at hge
      have hs := pos_s0 (k - (r + p - 1)) 1 le_rfl (by omega)
      have hln := pos_lnG_pow (p - 1) (r - (p - 1))
      rw [show 2 * (p - 1) + (r - (p - 1)) = r + p - 1 by omega,
        show (p - 1) + (r - (p - 1)) = r by omega] at hln
      linarith [mul_pos hs hln]
  · have hge := fps_mul_coeff_ge nonneg_s0 (nonneg_pow nonneg_lnG r)
      (k - 2 * r) (2 * r) (p - r) r
    rw [show k - 2 * r + 2 * r = k by omega, show p - r + r = p by omega] at hge
    have hs := pos_s0 (k - 2 * r) (p - r) (by omega) (by omega)
    have hln := pos_lnG_pow r 0
    rw [add_zero, add_zero] at hln
    linarith [mul_pos hs hln]

end Arxiv261124563H1Aux

theorem OMA.solution : OMA.R_arxiv_2611_24563_R1_H2_R3.H1 := by
  open Polynomial Arxiv261124563H1Aux OMA.R_arxiv_2611_24563_R1_H2_R3 in
  intro k hk
  dsimp only
  set m := k / 2
  set L : ℕ → ℚ := fun i => (i : ℚ) * (k + 1 - (i : ℚ))
  set c : ℕ → ℚ := fun j => (((k + 1).choose j : ℚ) * (k + 1 - 2 * (j : ℚ))) / (k + 1)
  set Wk : ℕ → ℕ → ℚ := fun j p =>
    ∏ i ∈ Finset.range p, if i < m then max 0 ((L j - L i) / (L m - L i)) else 0
  intro U hpad hrep r hr
  let rconst : ℕ → ℚ := fun p =>
    ((k - 2 * p).factorial : ℚ) / (k.factorial : ℚ) * ∏ i ∈ Finset.range p, (L m - L i)
  have hrconst_pos : ∀ p ≤ m, 0 < rconst p := by
    intro p hp
    dsimp only [rconst]
    refine mul_pos (by positivity) (Finset.prod_pos fun i hi => ?_)
    have hi' := Finset.mem_range.mp hi
    have h1 : 0 < (k : ℚ) + 1 - m - i := by
      have : (m : ℚ) + i < (k : ℚ) + 1 := by exact_mod_cast (show m + i < k + 1 by omega)
      linarith
    have h2 : (i : ℚ) < m := by exact_mod_cast (show i < m by omega)
    dsimp only [L]
    nlinarith only [mul_pos (sub_pos.mpr h2) h1]
  have hU_eq : ∀ p ≤ m, U p = C (rconst p) * Fpoly k p := by
    obtain ⟨hc, hu, _, _⟩ := scale_properties k
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp
      have hQeq : Qpoly p k = C (c p) * ∑ q ∈ Finset.range (m + 1), C (Wk p q) * U q :=
        same_row (Qpoly_eval p k (by omega)) (hrep p hp)
      have hQexpand : Qpoly p k =
          C (c p) * ∑ q ∈ Finset.range (m + 1), C (Wk p q) * (C (rconst q) * Fpoly k q) := by
        unfold Qpoly
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q hq
        have hq' := Finset.mem_range.mp hq
        have hM := M_eq_c_mul_W_mul_r k p q hp (by omega)
        dsimp only at hM
        rw [hM, map_mul, map_mul]
        ring
      have hdiff : ∑ q ∈ Finset.range (m + 1),
          C (Wk p q) * (U q - C (rconst q) * Fpoly k q) = 0 := by
        have h1 : C (c p) * ∑ q ∈ Finset.range (m + 1),
            C (Wk p q) * (U q - C (rconst q) * Fpoly k q) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, mul_sub]
          rw [← hQeq, ← hQexpand, sub_self]
        have hne : C (c p) ≠ (0 : Polynomial ℚ) := by
          intro hz
          have := congrArg (fun P : Polynomial ℚ => P.coeff 0) hz
          simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at this
          linarith [hc p hp]
        exact (mul_eq_zero.mp h1).resolve_left hne
      rw [Finset.sum_eq_single p] at hdiff
      · have hWpos : 0 < Wk p p := Finset.prod_pos fun i hi =>
          hu p hp i (Finset.mem_range.mp hi)
        have hne : C (Wk p p) ≠ (0 : Polynomial ℚ) := by
          intro hz
          have := congrArg (fun P : Polynomial ℚ => P.coeff 0) hz
          simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at this
          linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)
      · intro q hq hqp
        have hq' := Finset.mem_range.mp hq
        by_cases hlt : q < p
        · rw [ih q hlt (by omega), sub_self, mul_zero]
        · have hW0 : Wk p q = 0 := by
            apply Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : p < q))
            rw [if_pos (by omega : p < m), sub_self, zero_div, max_self]
          rw [hW0, map_zero, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hA_nonneg : ∀ p, 0 ≤ (U p).coeff r := by
    intro p
    by_cases hp : p ≤ m
    · rw [hU_eq p hp, Polynomial.coeff_C_mul, coeff_Fpoly]
      exact mul_nonneg (hrconst_pos p hp).le (nonneg_Fr r k p)
    · rw [hpad p (by omega), Polynomial.coeff_zero]
  refine ⟨?_, hA_nonneg, ?_⟩
  · have h1m : 1 ≤ m := by omega
    rw [hU_eq 1 h1m, Polynomial.coeff_C_mul, coeff_Fpoly]
    exact mul_pos (hrconst_pos 1 h1m) (pos_Fr k 1 r le_rfl (by omega) (by omega))
  · intro p hp hAp0 i hi
    have hout : m < p ∨ k < p + r := by
      by_contra h
      push Not at h
      have hpos : 0 < (U p).coeff r := by
        rw [hU_eq p h.1, Polynomial.coeff_C_mul, coeff_Fpoly]
        exact mul_pos (hrconst_pos p h.1) (pos_Fr k p r (by omega) (by omega) h.2)
      linarith
    have hcoeff_zero (s : ℕ) (hs : r ≤ s) : (U i).coeff s = 0 := by
      by_cases him : i ≤ m
      · rw [hU_eq i him, Polynomial.coeff_C_mul, coeff_Fpoly]
        rcases hout with h1 | h2
        · omega
        · rw [Fr_zero_of_lt_add s k i (by omega), mul_zero]
      · rw [hpad i (by omega), Polynomial.coeff_zero]
    exact ⟨hcoeff_zero r le_rfl, by rw [hcoeff_zero (r + 1) (by omega), mul_zero]⟩
