import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly
-- Credit: @bigdegenenergy

/-!
Middle dyadic tails. The two analytic inputs are the local estimate (A.7)
in squared form and the complementary integral in the corrected Appendix A
of Matomäki, Radziwiłł and Tao, arXiv:1503.05121. Both use only the specified
bands with eta = 1/12. The first band error in the second input is
L^(1/3) / (L^480)^(1/12) = L^(-119/3).

We prove the bounded parameter and long interval estimates by Gaussian
smoothing. This also avoids any reliance on the sibling far tail problem.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Finset MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section

/-- Local profile when the minimum is small. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, ∀ X h : ℝ, B ≤ X → B ≤ h → 10 ≤ h →
    h ≤ Real.exp (Real.sqrt (Real.log X)) →
    let L := Real.log h
    let P := fun j : ℕ => if j = 1 then L ^ 480 else
      Real.exp ((j : ℝ) ^ (4*j) * L ^ (j-1) * Real.log (L ^ 480))
    let Q := fun j : ℕ => if j = 1 then h else Real.exp ((j : ℝ) ^ (4*j+2) * L ^ j)
    P 1 ≤ h →
    (∀ j : ℕ, 2 ≤ j →
      48 * (j : ℝ)^2 * Real.log (Real.log (Q j)) ≤ Real.log (P (j-1)) - 1 ∧
      12 * (j : ℝ)^2 * (8 * Real.log (Q (j-1)) + 16 * Real.log j) ≤ Real.log (P j)) →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n, f (m*n) = f m * f n) → (∀ n, ‖f n‖ ≤ 1) →
    let d := fun t : ℝ => ∑ p ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)
    ∀ u : ℝ, |u| ≤ X → (∀ t : ℝ, |t| ≤ X → d u ≤ d t) → 1 ≤ d u →
    let a := fun n : ℕ => @ite ℂ (X ≤ n ∧ (n : ℝ) ≤ 2*X ∧ ∀ j : ℕ, 1 ≤ j →
      Q j ≤ Real.exp (Real.sqrt (Real.log X)) →
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P j ≤ p ∧ (p : ℝ) ≤ Q j)
      (Classical.propDecidable _) (f n) 0
    let D := fun t : ℝ => ∑ n ∈ Icc ⌈X⌉₊ ⌊2*X⌋₊, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    let R := Real.log X ^ (1 / 16 : ℝ)
    d u < Real.log (Real.log X) / 8 →
    ∀ t : ℝ, |t| ≤ X → u-R < t → t ≤ u+R →
      ‖D t‖ ^ 2 ≤ C * (Real.exp (-d u) * d u * (1 + (t-u)^2)⁻¹ + 1 / R^2)

/-- Mean square away from the exceptional window. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, ∀ X h : ℝ, B ≤ X → B ≤ h → 10 ≤ h →
    h ≤ Real.exp (Real.sqrt (Real.log X)) →
    let L := Real.log h
    let P := fun j : ℕ => if j = 1 then L ^ 480 else
      Real.exp ((j : ℝ) ^ (4*j) * L ^ (j-1) * Real.log (L ^ 480))
    let Q := fun j : ℕ => if j = 1 then h else Real.exp ((j : ℝ) ^ (4*j+2) * L ^ j)
    P 1 ≤ h →
    (∀ j : ℕ, 2 ≤ j →
      48 * (j : ℝ)^2 * Real.log (Real.log (Q j)) ≤ Real.log (P (j-1)) - 1 ∧
      12 * (j : ℝ)^2 * (8 * Real.log (Q (j-1)) + 16 * Real.log j) ≤ Real.log (P j)) →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n, f (m*n) = f m * f n) → (∀ n, ‖f n‖ ≤ 1) →
    let d := fun t : ℝ => ∑ p ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)
    ∀ u : ℝ, |u| ≤ X → (∀ t : ℝ, |t| ≤ X → d u ≤ d t) → 1 ≤ d u →
    let a := fun n : ℕ => @ite ℂ (X ≤ n ∧ (n : ℝ) ≤ 2*X ∧ ∀ j : ℕ, 1 ≤ j →
      Q j ≤ Real.exp (Real.sqrt (Real.log X)) →
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P j ≤ p ∧ (p : ℝ) ≤ Q j)
      (Classical.propDecidable _) (f n) 0
    let D := fun t : ℝ => ∑ n ∈ Icc ⌈X⌉₊ ⌊2*X⌋₊, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    let R := Real.log X ^ (1 / 16 : ℝ)
    ∀ Y : ℝ, 2 * (X/h) ≤ Y → Y ≤ X →
      let I := Set.Ioc (-Y) Y
      let S := if d u < Real.log (Real.log X) / 8 then I ∩ Set.Ioc (u-R) (u+R) else ∅
      (∫ t in I \ S, ‖D t‖ ^ 2) ≤ C * (h*Y/X + 1) *
        (1 / L ^ (119/3 : ℝ) + 1 / Real.log X ^ (1/50 : ℝ))

section Helpers

private def lowerBand (h : ℝ) (j : ℕ) : ℝ :=
  if j = 1 then Real.log h ^ 480 else
    Real.exp ((j : ℝ) ^ (4*j) * Real.log h ^ (j-1) * Real.log (Real.log h ^ 480))

private def upperBand (h : ℝ) (j : ℕ) : ℝ :=
  if j = 1 then h else Real.exp ((j : ℝ) ^ (4*j+2) * Real.log h ^ j)

private lemma lower_log (h : ℝ) (j : ℕ) :
    Real.log (lowerBand h j) =
      (j : ℝ) ^ (4*j) * Real.log h ^ (j-1) * (480 * Real.log (Real.log h)) := by
  by_cases hj : j = 1
  · subst j
    norm_num [lowerBand, Real.log_pow]
  · rw [lowerBand, if_neg hj, Real.log_exp, Real.log_pow]
    norm_num

private lemma upper_log (h : ℝ) (j : ℕ) :
    Real.log (upperBand h j) = (j : ℝ) ^ (4*j+2) * Real.log h ^ j := by
  by_cases hj : j = 1
  · subst j
    norm_num [upperBand]
  · rw [upperBand, if_neg hj, Real.log_exp]

private lemma first_band {h : ℝ} (hh : 10 ≤ h) (hb : 2000 ≤ Real.log (Real.log h)) :
    lowerBand h 1 ≤ h := by
  have hp : 0 < h := by linarith
  have hl := Real.log_pos (show 1 < h by linarith)
  have hs := Real.log_le_rpow_div (x := Real.log h) hl.le (ε := 1/2) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at hs
  have hs' : Real.log (Real.log h) ≤ 2 * Real.sqrt (Real.log h) := by linarith
  have hs'' := pow_le_pow_left₀ (show 0 ≤ Real.log (Real.log h) by linarith) hs' 2
  have hsq := Real.sq_sqrt hl.le
  simp only [lowerBand, if_true]
  apply (Real.log_le_log_iff (by positivity) hp).mp
  rw [Real.log_pow]
  norm_num
  nlinarith

private lemma spacing_one {L : ℝ} (hl : 1 ≤ L) (hb : 2000 ≤ Real.log L)
    (k : ℕ) (hk : 1 ≤ k) :
    48 * ((k:ℝ)+1)^2 * (((4*((k:ℝ)+1)+2) * Real.log ((k:ℝ)+1)) +
        ((k:ℝ)+1) * Real.log L) ≤
      (k:ℝ)^(4*k) * L^(k-1) * (480 * Real.log L) - 1 := by
  have hx : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ht := Real.log_le_sub_one_of_pos (show 0 < (k:ℝ)+1 by positivity)
  have hlog : Real.log ((k:ℝ)+1) ≤ k := by linarith
  rcases eq_or_lt_of_le hk with he | hk'
  · subst k
    norm_num at hlog ⊢
    linarith
  have hx2 : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hr : 1 ≤ Real.log L := by linarith
  have ht1 : (k:ℝ)+1 ≤ 2*k := by linarith
  have ht2 : 4*((k:ℝ)+1)+2 ≤ 10*k := by linarith
  have ht3 : 2*(k:ℝ) ≤ 2*(k:ℝ)^2 := by nlinarith
  have h4 : (16:ℝ) ≤ (k:ℝ)^4 := by
    exact (show (16:ℝ) ≤ 2^4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hx2 4)
  have hbig : 16 * (k:ℝ)^4 ≤ (k:ℝ)^(4*k) * L^(k-1) := by
    calc
      _ ≤ (k:ℝ)^4 * (k:ℝ)^4 := by gcongr
      _ = (k:ℝ)^8 := by ring
      _ ≤ (k:ℝ)^(4*k) * L^(k-1) := by
        exact (pow_le_pow_right₀ hx (show 8 ≤ 4*k by omega)).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
  have hm : 10*(k:ℝ)*k ≤ 10*(k:ℝ)*k * Real.log L :=
    le_mul_of_one_le_right (by positivity) hr
  calc
    _ ≤ 48 * (2*(k:ℝ))^2 * ((10*(k:ℝ)*k) + 2*(k:ℝ) * Real.log L) := by
      have := Real.log_nonneg (show 1 ≤ (k:ℝ)+1 by linarith)
      gcongr
    _ ≤ 48 * (2*(k:ℝ))^2 * ((10*(k:ℝ)*k * Real.log L) +
          2*(k:ℝ)^2 * Real.log L) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add hm (mul_le_mul_of_nonneg_right ht3 (by linarith))) (by positivity)
    _ ≤ 16 * (k:ℝ)^4 * (480 * Real.log L) - 1 := by
      have h1 : 1 ≤ (k:ℝ)^4 := one_le_pow₀ hx
      linarith [one_le_mul_of_one_le_of_one_le h1 hr]
    _ ≤ _ := by gcongr

private lemma spacing_two {L : ℝ} (hl : 1 ≤ L) (hb : 2000 ≤ Real.log L)
    (k : ℕ) (hk : 1 ≤ k) :
    12 * ((k:ℝ)+1)^2 * (8 * ((k:ℝ)^(4*k+2) * L^k) + 16 * Real.log ((k:ℝ)+1)) ≤
      ((k:ℝ)+1)^(4*(k+1)) * L^k * (480 * Real.log L) := by
  have hx : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hr : 1 ≤ Real.log L := by linarith
  have ht := Real.log_le_sub_one_of_pos (show 0 < (k:ℝ)+1 by positivity)
  have hlog : Real.log ((k:ℝ)+1) ≤ (k:ℝ)^(4*k+2) * L^k := by
    calc
      _ ≤ (k:ℝ)^1 := by rw [pow_one]; linarith
      _ ≤ (k:ℝ)^(4*k+2) := pow_le_pow_right₀ hx (by omega)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)
  have hc : (288:ℝ) ≤ 480 * Real.log L := by linarith
  calc
    _ ≤ 12 * ((k:ℝ)+1)^2 * (8 * ((k:ℝ)^(4*k+2) * L^k) +
          16 * ((k:ℝ)^(4*k+2) * L^k)) := by gcongr
    _ = ((k:ℝ)+1)^2 * (k:ℝ)^(4*k+2) * L^k * 288 := by ring
    _ ≤ ((k:ℝ)+1)^2 * ((k:ℝ)+1)^(4*k+2) * L^k * (480 * Real.log L) := by
      gcongr
      linarith
    _ = _ := by rw [← pow_add, show 2+(4*k+2) = 4*(k+1) by omega]

private lemma spacing {h : ℝ} (hl : 1 ≤ Real.log h) (hb : 2000 ≤ Real.log (Real.log h))
    (j : ℕ) (hj : 2 ≤ j) :
    48 * (j:ℝ)^2 * Real.log (Real.log (upperBand h j)) ≤
        Real.log (lowerBand h (j-1)) - 1 ∧
    12 * (j:ℝ)^2 * (8 * Real.log (upperBand h (j-1)) + 16 * Real.log j) ≤
        Real.log (lowerBand h j) := by
  cases j with
  | zero => omega
  | succ k =>
    have hk : 1 ≤ k := by omega
    simp only [Nat.add_sub_cancel, upper_log, lower_log]
    constructor
    · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      exact spacing_one hl hb k hk
    · push_cast
      exact spacing_two hl hb k hk

/- Gaussian mean value estimate. The change of variable is t = 4 X x.
The log frequencies then have gaps at least twice the index gaps. -/

private def poly (X : ℝ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc ⌈X⌉₊ ⌊2*X⌋₊, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))

private def wave (b : ℕ → ℂ) (w : ℕ → ℝ) (s : Finset ℕ) (x : ℝ) :=
  ∑ n ∈ s, b n * Complex.exp (Complex.I * w n * x)

private lemma wave_form {X : ℝ} (hp : 0 < X) (a : ℕ → ℂ) (r x : ℝ) :
    poly X a (r*x) = wave (fun n => a n / n)
      (fun n => -(r * Real.log n)) (Icc ⌈X⌉₊ ⌊2*X⌋₊) x := by
  unfold poly wave
  refine sum_congr rfl fun n hn => ?_
  have hn' : 0 < (n:ℝ) := hp.trans_le (Nat.ceil_le.mp (mem_Icc.mp hn).1)
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by exact_mod_cast hn'.ne')
  rw [Complex.cpow_def_of_ne_zero hn0]
  have he : Complex.log n * (-(1 + ((r*x:ℝ):ℂ) * Complex.I)) =
      -Complex.log n + Complex.I * (↑(-(r * Real.log n)) : ℂ) * x := by
    rw [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_log hn'.le, Complex.ofReal_natCast]
    ring
  rw [he, Complex.exp_add, Complex.exp_neg, Complex.exp_log hn0]
  simp only [div_eq_mul_inv]
  ring

private lemma poly_cont {X : ℝ} (hp : 0 < X) (a : ℕ → ℂ) :
    Continuous (poly X a) := by
  have he : poly X a = wave (fun n => a n / n)
      (fun n => -(1 * Real.log n)) (Icc ⌈X⌉₊ ⌊2*X⌋₊) := by
    funext t
    simpa only [one_mul] using wave_form hp a 1 t
  rw [he]
  unfold wave
  fun_prop

private def pairTerm (b : ℕ → ℂ) (w : ℕ → ℝ) (m n : ℕ) (x : ℝ) : ℂ :=
  (b m * conj (b n)) * (Complex.exp (Complex.I * (↑(w m - w n) : ℂ) * x) *
    Complex.exp (-(1:ℂ) * (x:ℂ)^2))

private lemma pair_int (b : ℕ → ℂ) (w : ℕ → ℝ) (m n : ℕ) :
    Integrable (pairTerm b w m n) := by
  have h := (integrable_cexp_quadratic (b := 1) (by norm_num)
    (Complex.I * (↑(w m - w n) : ℂ)) 0).const_mul (b m * conj (b n))
  unfold pairTerm
  simp only [zero_add, add_comm, ← Complex.exp_add] at h ⊢
  exact h

private lemma wave_sq (b : ℕ → ℂ) (w : ℕ → ℝ) (s : Finset ℕ) (x : ℝ) :
    (↑(Real.exp (-x^2) * ‖wave b w s x‖^2) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, pairTerm b w m n x := by
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', wave,
    map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.ofReal_exp, pairTerm,
    Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_pow]
  have he : Complex.I * ((w m : ℂ) - w n) * x =
      Complex.I * w m * x + -Complex.I * w n * x := by ring
  rw [he, Complex.exp_add, neg_one_mul]
  ring

private def gaussConst : ℝ := ‖(Real.pi : ℂ) ^ (1 / 2 : ℂ)‖

private lemma pair_bound (b : ℕ → ℂ) (w : ℕ → ℝ) (m n : ℕ) :
    ‖∫ x, pairTerm b w m n x‖ =
      ‖b m‖ * ‖b n‖ * (gaussConst * Real.exp (-((w m - w n)^2)/4)) := by
  unfold pairTerm gaussConst
  rw [integral_const_mul, fourierIntegral_gaussian (b := 1) (by norm_num),
    div_one, mul_one, norm_mul, norm_mul, Complex.norm_conj, norm_mul, Complex.norm_exp]
  have he : -((↑(w m - w n) : ℂ)^2)/4 = ↑(-((w m - w n)^2)/4 : ℝ) := by
    push_cast
    ring
  rw [he, Complex.ofReal_re]

private def decay (k : ℤ) : ℝ := Real.exp (-|(k:ℝ)|)

private lemma row_sum (s : Finset ℕ) (m : ℕ) :
    ∑ n ∈ s, decay ((m:ℤ) - n) ≤ ∑' k : ℤ, decay k := by
  have hs : Summable decay := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [decay] using Real.summable_exp_neg_nat
  let i := fun n : ℕ => (m:ℤ) - n
  have hi : Set.InjOn i (s : Set ℕ) := by
    intro a _ b _ hab
    dsimp [i] at hab
    omega
  have h := hs.sum_le_tsum (s.image i) (fun k _ => (Real.exp_pos _).le)
  rw [Finset.sum_image hi] at h
  exact h

private lemma log_gap {X a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2*X) :
    b-a ≤ 2*X * (Real.log b - Real.log a) := by
  have hb' := ha.trans_le hab
  have ht := Real.log_le_sub_one_of_pos (div_pos ha hb')
  rw [Real.log_div ha.ne' hb'.ne'] at ht
  have ht' := (le_div_iff₀ hb').mp (show Real.log a - Real.log b + 1 ≤ a/b by linarith)
  have hl := Real.log_le_log ha hab
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hl)]

private lemma kernel_bound {X a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha' : a ≤ 2*X) (hb' : b ≤ 2*X) :
    Real.exp (-((-(4*X * Real.log a) - -(4*X * Real.log b))^2)/4) ≤
      Real.exp 1 * Real.exp (-|a-b|) := by
  have hg : 2 * |a-b| ≤ |-(4*X * Real.log a) - -(4*X * Real.log b)| := by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      exact le_trans (by linarith [log_gap ha h hb'] :
        2 * -(a-b) ≤ -(4*X * Real.log a) - -(4*X * Real.log b)) (le_abs_self _)
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact le_trans (by linarith [log_gap hb h ha'] :
        2 * (a-b) ≤ -(-(4*X * Real.log a) - -(4*X * Real.log b))) (neg_le_abs _)
  have hs := pow_le_pow_left₀ (by positivity) hg 2
  rw [sq_abs] at hs
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [sq_nonneg (|a-b| - 1/2)]

private def mass : ℝ := ∑' k : ℤ, decay k

private lemma mass_nonneg : 0 ≤ mass :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

private lemma gauss_bound (s : Finset ℕ) (b : ℕ → ℂ) (w : ℕ → ℝ) {X : ℝ}
    (hp : 0 < X) (hb : ∀ n ∈ s, ‖b n‖ ≤ 1/X)
    (hw : ∀ m ∈ s, ∀ n ∈ s, Real.exp (-((w m - w n)^2)/4) ≤
      Real.exp 1 * decay ((m:ℤ)-n)) :
    let F := fun x : ℝ => Real.exp (-x^2) * ‖wave b w s x‖^2
    Integrable F ∧ (∫ x, F x) ≤
      (s.card : ℝ) * ((1/X * (1/X) * (gaussConst * Real.exp 1)) * mass) := by
  intro F
  have hrow (m : ℕ) : Integrable (fun x => ∑ n ∈ s, pairTerm b w m n x) :=
    integrable_finsetSum s (fun n _ => pair_int b w m n)
  have hF : (fun x => (F x : ℂ)) = fun x => ∑ m ∈ s, ∑ n ∈ s, pairTerm b w m n x :=
    funext (wave_sq b w s)
  constructor
  · have hc : Integrable (fun x => (F x : ℂ)) := by
      rw [hF]
      exact integrable_finsetSum s (fun m _ => hrow m)
    exact hc.re
  calc
    _ ≤ ‖(↑(∫ x, F x) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    _ = ‖∑ m ∈ s, ∫ x, ∑ n ∈ s, pairTerm b w m n x‖ := by
      rw [← integral_complex_ofReal, hF, integral_finsetSum s (fun m _ => hrow m)]
    _ ≤ ∑ m ∈ s, ‖∫ x, ∑ n ∈ s, pairTerm b w m n x‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ s, (1/X * (1/X) * (gaussConst * Real.exp 1)) * mass := by
      refine sum_le_sum fun m hm => ?_
      rw [integral_finsetSum s (fun n _ => pair_int b w m n)]
      have hg : 0 ≤ gaussConst := norm_nonneg _
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ n ∈ s, (1/X * (1/X) * (gaussConst * Real.exp 1)) * decay ((m:ℤ)-n) := by
          refine sum_le_sum fun n hn => ?_
          rw [pair_bound, mul_assoc (1/X * (1/X)), mul_assoc gaussConst]
          exact mul_le_mul (mul_le_mul (hb m hm) (hb n hn) (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left (hw m hm n hn) hg) (by positivity) (by positivity)
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (row_sum s m) (by positivity)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private def ordinaryConst : ℝ := 1 + 12 * Real.exp 1 * (gaussConst * Real.exp 1) * mass

private lemma ordinary_pos : 0 < ordinaryConst := by
  have hg : 0 ≤ gaussConst := norm_nonneg _
  have hm := mass_nonneg
  unfold ordinaryConst
  positivity

private lemma smooth {X : ℝ} (hp : 0 < X) (F : ℝ → ℝ) (hc : Continuous F)
    (hn : ∀ t, 0 ≤ F t)
    (hi : Integrable (fun x => Real.exp (-x^2) * F (4*X*x))) :
    (∫ t in -(4*X)..4*X, F t) ≤
      4*X * (Real.exp 1 * ∫ x, Real.exp (-x^2) * F (4*X*x)) := by
  have he := intervalIntegral.smul_integral_comp_mul_left F (a := -1) (b := 1) (4*X)
  rw [smul_eq_mul, mul_neg_one, mul_one] at he
  rw [← he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let G := fun x : ℝ => Real.exp (-x^2) * F (4*X*x)
  have hG : Continuous G := by unfold G; fun_prop
  have hl : (-1:ℝ) ≤ 1 := by norm_num
  calc
    _ ≤ ∫ x in (-1:ℝ)..1, Real.exp 1 * G x := by
      apply intervalIntegral.integral_mono_on hl
        ((show Continuous (fun x : ℝ => F (4*X*x)) by fun_prop).intervalIntegrable _ _)
        ((continuous_const.mul hG).intervalIntegrable _ _)
      intro x hx
      have hx' : x^2 ≤ 1 := by nlinarith [hx.1, hx.2]
      dsimp only [G]
      change F (4*X*x) ≤ Real.exp 1 * (Real.exp (-x^2) * F (4*X*x))
      rw [← mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_left (hn _) (Real.one_le_exp_iff.mpr (by linarith))
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hl]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
        (Filter.Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (hn _)))
        (Real.exp_pos _).le

private lemma ordinary {X : ℝ} (hX : 1 ≤ X) (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) :
    (∫ t in -(4*X)..4*X, ‖poly X a t‖^2) ≤ ordinaryConst := by
  have hp : 0 < X := by linarith
  let s := Icc ⌈X⌉₊ ⌊2*X⌋₊
  let b := fun n : ℕ => a n / n
  let w := fun n : ℕ => -(4*X * Real.log n)
  have bounds (n : ℕ) (hn : n ∈ s) : X ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*X :=
    ⟨Nat.ceil_le.mp (mem_Icc.mp hn).1, Nat.le_floor_iff (by positivity) |>.mp (mem_Icc.mp hn).2⟩
  have hb : ∀ n ∈ s, ‖b n‖ ≤ 1/X := by
    intro n hn
    dsimp [b]
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div₀ zero_le_one (ha n) hp (bounds n hn).1
  have hw : ∀ m ∈ s, ∀ n ∈ s, Real.exp (-((w m - w n)^2)/4) ≤
      Real.exp 1 * decay ((m:ℤ)-n) := by
    intro m hm n hn
    obtain ⟨hm1, hm2⟩ := bounds m hm
    obtain ⟨hn1, hn2⟩ := bounds n hn
    simpa only [w, decay, Int.cast_sub, Int.cast_natCast] using
      kernel_bound (hp.trans_le hm1) (hp.trans_le hn1) hm2 hn2
  have hcard : (s.card:ℝ) ≤ 3*X := by
    have h : s.card ≤ ⌊2*X⌋₊ + 1 := by unfold s; rw [Nat.card_Icc]; omega
    have h' : (s.card:ℝ) ≤ (⌊2*X⌋₊:ℝ) + 1 := by exact_mod_cast h
    linarith [Nat.floor_le (show 0 ≤ 2*X by positivity)]
  obtain ⟨hi, hbound⟩ := gauss_bound s b w hp hb hw
  have he : (fun x : ℝ => Real.exp (-x^2) * ‖poly X a (4*X*x)‖^2) =
      fun x : ℝ => Real.exp (-x^2) * ‖wave b w s x‖^2 := by
    funext x
    rw [wave_form hp a (4*X)]
  rw [← he] at hi hbound
  have hg : 0 ≤ gaussConst := norm_nonneg _
  have hm := mass_nonneg
  refine (smooth hp (fun t => ‖poly X a t‖^2) ((poly_cont hp a).norm.fun_pow 2) (fun _ => sq_nonneg _) hi).trans ?_
  calc
    _ ≤ 4*X * (Real.exp 1 * ((3*X) * ((1/X * (1/X) * (gaussConst * Real.exp 1)) * mass))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hbound.trans (mul_le_mul_of_nonneg_right hcard (by positivity))) (by positivity))
        (by positivity)
    _ = 12 * Real.exp 1 * (gaussConst * Real.exp 1) * mass := by
      field_simp
      ring
    _ ≤ ordinaryConst := by unfold ordinaryConst; linarith

/- Integration of the local profile and comparison with the full interval. -/

private lemma tails_le (F : ℝ → ℝ) (hc : Continuous F) (hn : ∀ t, 0 ≤ F t)
    {T Y : ℝ} (ht : 0 < T) (hy : 2*T ≤ Y) :
    ((∫ t in T..2*T, F t) + ∫ t in -(2*T)..(-T), F t) ≤ ∫ t in -Y..Y, F t := by
  have hi (a b : ℝ) := hc.intervalIntegrable a b (μ := volume)
  have h0 := intervalIntegral.integral_nonneg_of_forall
    (show -T ≤ T by linarith) hn (μ := volume)
  have hl := intervalIntegral.integral_add_adjacent_intervals (hi (-(2*T)) (-T)) (hi (-T) T)
  have hr := intervalIntegral.integral_add_adjacent_intervals (hi (-(2*T)) T) (hi T (2*T))
  refine le_trans ?_ (intervalIntegral.integral_mono_interval (neg_le_neg hy)
    (by linarith) hy (Filter.Eventually.of_forall hn) (hi (-Y) Y))
  linarith

private lemma profile_integral {C V R : ℝ} (hc : 0 < C) (hv : 0 ≤ V) (hr : 0 < R)
    (u : ℝ) :
    (∫ t in (u-R)..(u+R), C * (V * (1 + (t-u)^2)⁻¹ + 1 / R^2)) ≤
      C * (V * Real.pi + 2 * (1/R)) := by
  have hinv : Continuous (fun t : ℝ => (1 + (t-u)^2)⁻¹) := by
    apply Continuous.inv₀
    · fun_prop
    · intro t
      nlinarith [sq_nonneg (t-u)]
  have hi : Continuous (fun t : ℝ => V * (1 + (t-u)^2)⁻¹) :=
    continuous_const.mul hinv
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (hi.intervalIntegrable _ _) (intervalIntegrable_const),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ => (1+x^2)⁻¹) u,
    integral_inv_one_add_sq]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hv
    linarith [Real.arctan_lt_pi_div_two (u+R-u), Real.neg_pi_div_two_lt_arctan (u-R-u)]
  · exact le_of_eq (by field_simp; ring)

private def window (X Y u v R : ℝ) : Set ℝ :=
  if v < Real.log (Real.log X) / 8 then Set.Ioc (-Y) Y ∩ Set.Ioc (u-R) (u+R) else ∅

private lemma local_integral {X Y u v R C : ℝ} (hc : 0 < C) (hv : 1 ≤ v) (hr : 0 < R)
    (hy : Y ≤ X) (F : ℝ → ℝ) (hf : Continuous F)
    (h : v < Real.log (Real.log X) / 8 → ∀ t : ℝ, |t| ≤ X → u-R < t → t ≤ u+R →
      F t ≤ C * (Real.exp (-v) * v * (1 + (t-u)^2)⁻¹ + 1/R^2)) :
    (∫ t in window X Y u v R, F t) ≤ C * (Real.exp (-v) * v * Real.pi + 2 * (1/R)) := by
  have hv' : 0 ≤ v := by linarith
  unfold window
  split
  next hs =>
    let G := fun t : ℝ => C * (Real.exp (-v) * v * (1 + (t-u)^2)⁻¹ + 1/R^2)
    have hinv : Continuous (fun t : ℝ => (1 + (t-u)^2)⁻¹) := by
      apply Continuous.inv₀
      · fun_prop
      · intro t
        nlinarith [sq_nonneg (t-u)]
    have hg : Continuous G := by
      unfold G
      exact continuous_const.mul
        (((continuous_const.mul continuous_const).mul hinv).add continuous_const)
    have hi := (hg.intervalIntegrable (u-R) (u+R) (μ := volume)).1
    have hj := (hf.intervalIntegrable (-Y) Y (μ := volume)).1
    have hm := measurableSet_Ioc (a := -Y) (b := Y) |>.inter
      (measurableSet_Ioc (a := u-R) (b := u+R))
    have hk := profile_integral hc (show 0 ≤ Real.exp (-v)*v by positivity) hr u
    rw [intervalIntegral.integral_of_le (by linarith)] at hk
    refine le_trans (setIntegral_mono_on (hj.mono_set Set.inter_subset_left)
      (hi.mono_set Set.inter_subset_right) hm ?_) (le_trans ?_ hk)
    · intro t ht
      exact h hs t (abs_le.mpr ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩) ht.2.1 ht.2.2
    · exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun t => by
        change 0 ≤ G t
        unfold G
        positivity) Set.inter_subset_right.eventuallyLE
  next =>
    rw [setIntegral_empty]
    positivity

private def err (X h M : ℝ) : ℝ :=
  Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h)^2 +
    1 / Real.log X ^ (1/50 : ℝ)

private lemma err_bounds {X h M : ℝ} (hx : 1 ≤ Real.log X) (hm : 1 ≤ M) :
    0 ≤ err X h M ∧ Real.exp (-M) * M ≤ err X h M ∧
      (Real.log (Real.log h) / Real.log h)^2 ≤ err X h M ∧
      1 / Real.log X ^ (1/50 : ℝ) ≤ err X h M := by
  have ha : 0 ≤ Real.exp (-M)*M := by positivity
  have hb := sq_nonneg (Real.log (Real.log h) / Real.log h)
  have hc : 0 ≤ 1 / Real.log X ^ (1/50 : ℝ) := by positivity
  unfold err
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma min_decay {M v : ℝ} (hm : 1 ≤ M) (hv : M ≤ v) :
    Real.exp (-v)*v ≤ Real.exp (-M)*M := by
  have he : v ≤ Real.exp (v-M)*M := by
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (v-M))
      (show 0 ≤ M by linarith), mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hm)]
  calc
    _ ≤ Real.exp (-v) * (Real.exp (v-M)*M) := by gcongr
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, show -v+(v-M) = -M by ring]

private lemma band_error {h : ℝ} (hl : 1 ≤ Real.log h) (hb : 2000 ≤ Real.log (Real.log h)) :
    1 / Real.log h ^ (119/3 : ℝ) ≤ (Real.log (Real.log h) / Real.log h)^2 := by
  rw [div_pow]
  refine div_le_div₀ (sq_nonneg _) (by nlinarith) (by positivity) ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)

private lemma normalize {X h T : ℝ} (hx : 0 < X) (hh : 0 < h) (ht : X/h ≤ T) :
    0 < X/(h*T) ∧ X/(h*T) ≤ 1 ∧ X/(h*T) * (h*(2*T)/X + 1) ≤ 3 := by
  have ht' := (div_pos hx hh).trans_le ht
  have hq : X/(h*T) ≤ 1 := (div_le_one (by positivity)).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hh).mp ht)
  refine ⟨by positivity, hq, ?_⟩
  rw [mul_add, mul_one, show X/(h*T) * (h*(2*T)/X) = 2 by field_simp]
  linarith

private lemma combine {X h T M v u C D : ℝ} (hx : 0 < X) (hh : 0 < h)
    (hl : 1 ≤ Real.log h) (hb : 2000 ≤ Real.log (Real.log h)) (hx' : 1 ≤ Real.log X)
    (ht : X/h ≤ T) (ht' : 2*T ≤ X) (hm : 1 ≤ M) (hv : M ≤ v)
    (hc : 0 < C) (hd : 0 < D) (F : ℝ → ℝ) (hf : Continuous F) (hn : ∀ t, 0 ≤ F t)
    (near : v < Real.log (Real.log X) / 8 →
      ∀ t : ℝ, |t| ≤ X → u-Real.log X ^ (1/16 : ℝ) < t → t ≤ u+Real.log X ^ (1/16 : ℝ) →
      F t ≤ C * (Real.exp (-v)*v * (1+(t-u)^2)⁻¹ + 1/(Real.log X ^ (1/16 : ℝ))^2))
    (far : (∫ t in Set.Ioc (-(2*T)) (2*T) \ window X (2*T) u v (Real.log X ^ (1/16 : ℝ)),
      F t) ≤ D * (h*(2*T)/X + 1) *
        (1 / Real.log h ^ (119/3 : ℝ) + 1 / Real.log X ^ (1/50 : ℝ))) :
    X/(h*T) * ((∫ t in T..2*T, F t) + ∫ t in -(2*T)..(-T), F t) ≤
      (C * (Real.pi + 2) + 6*D) * err X h M := by
  let R := Real.log X ^ (1/16 : ℝ)
  have hr : 0 < R := by unfold R; positivity
  have ht0 := (div_pos hx hh).trans_le ht
  obtain ⟨hq, hq1, hq3⟩ := normalize hx hh ht
  obtain ⟨he, he1, he2, he3⟩ := err_bounds (h := h) hx' hm
  have hr' : 1/R ≤ err X h M :=
    le_trans (one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hx' (show (1/50:ℝ) ≤ 1/16 by norm_num))) he3
  let S := window X (2*T) u v R
  have hs : MeasurableSet S ∧ S ⊆ Set.Ioc (-(2*T)) (2*T) := by
    unfold S window
    split
    · exact ⟨measurableSet_Ioc.inter measurableSet_Ioc, Set.inter_subset_left⟩
    · exact ⟨MeasurableSet.empty, Set.empty_subset _⟩
  have hi := (hf.intervalIntegrable (-(2*T)) (2*T) (μ := volume)).1
  have hsplit := setIntegral_sdiff hs.1 hi hs.2
  have hnear : X/(h*T) * (∫ t in S, F t) ≤ C * (Real.pi+2) * err X h M := by
    have ht1 := local_integral hc (hm.trans hv) hr ht' F hf near
    calc
      _ ≤ 1 * (C * (err X h M * Real.pi + 2 * err X h M)) := by
        exact mul_le_mul hq1 (ht1.trans (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right ((min_decay hm hv).trans he1) Real.pi_pos.le)
            (mul_le_mul_of_nonneg_left hr' (by norm_num))) hc.le))
          (integral_nonneg hn) zero_le_one
      _ = _ := by ring
  have hfar : X/(h*T) * (∫ t in Set.Ioc (-(2*T)) (2*T) \ S, F t) ≤ 6*D * err X h M := by
    have hsum := add_le_add ((band_error hl hb).trans he2) he3
    refine (mul_le_mul_of_nonneg_left far hq.le).trans ?_
    calc
      _ ≤ X/(h*T) * (D * (h*(2*T)/X + 1) * (err X h M + err X h M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) hq.le
      _ = X/(h*T) * (h*(2*T)/X + 1) * (2*D * err X h M) := by ring
      _ ≤ 3 * (2*D * err X h M) := mul_le_mul_of_nonneg_right hq3 (by positivity)
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left (tails_le F hf hn ht0 le_rfl) hq.le).trans ?_
  rw [intervalIntegral.integral_of_le (by linarith), ← sub_add_cancel
    (∫ t in Set.Ioc (-(2*T)) (2*T), F t) (∫ t in S, F t), ← hsplit, mul_add, add_mul]
  exact (add_le_add hfar hnear).trans_eq (add_comm _ _)

private def invConst : ℝ := 4 / Real.log (Real.log 10)^2

private lemma inv_pos_const : 0 < invConst := by
  have := OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1.loglog_ten_pos
  unfold invConst
  positivity

private lemma short_cut {X h T M B : ℝ} (hx : 1 ≤ X) (hh : 10 ≤ h)
    (ht : X/h ≤ T) (ht' : T ≤ X) (hm : 1 ≤ M) (hl : 1 ≤ Real.log X)
    (hb : 10 ≤ B) (caseh : h ≤ B ∨ X ≤ 2*T)
    (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) :
    X/(h*T) * ((∫ t in T..2*T, ‖poly X a t‖^2) +
      ∫ t in -(2*T)..(-T), ‖poly X a t‖^2) ≤
        B * invConst * ordinaryConst * err X h M := by
  have hp : 0 < h := by linarith
  have hx' : 0 < X := by linarith
  have ht0 := (div_pos hx' hp).trans_le ht
  have hq : X/(h*T) ≤ B * (1/h) := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) hp]
    have hxt := (div_le_iff₀ hp).mp ht
    rcases caseh with hh' | hx2
    · have := mul_le_mul_of_nonneg_right (hxt.trans
        (mul_le_mul_of_nonneg_left hh' ht0.le)) hp.le
      linarith
    · have := mul_le_mul_of_nonneg_right (show X ≤ B*T by nlinarith) hp.le
      linarith
  have htail := tails_le (fun t => ‖poly X a t‖^2) ((poly_cont hx' a).norm.fun_pow 2) (fun _ => sq_nonneg _)
    ht0 (show 2*T ≤ 4*X by linarith)
  have hinv := OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1.inv_le_ratio_sq h hh
  have hi : 1/h ≤ invConst * err X h M := hinv.trans
    (mul_le_mul_of_nonneg_left (err_bounds (h := h) hl hm).2.2.1 inv_pos_const.le)
  calc
    _ ≤ X/(h*T) * ordinaryConst :=
      mul_le_mul_of_nonneg_left (htail.trans (ordinary hx a ha)) (by positivity)
    _ ≤ B * (invConst * err X h M) * ordinaryConst :=
      mul_le_mul_of_nonneg_right (hq.trans
        (mul_le_mul_of_nonneg_left hi (by linarith))) ordinary_pos.le
    _ = _ := by ring

private def distanceSq (X : ℝ) (f : ℕ → ℂ) (t : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime,
    (1 - (f p * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)

private lemma minimizing {X : ℝ} (hx : 0 < X) (f : ℕ → ℂ) :
    ∃ u : ℝ, |u| ≤ X ∧ ∀ t : ℝ, |t| ≤ X → distanceSq X f u ≤ distanceSq X f t := by
  have hc : Continuous (distanceSq X f) := by
    unfold distanceSq
    fun_prop
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show -X ≤ X by linarith)) hc.continuousOn
  exact ⟨u, abs_le.mpr hu, fun t ht => hmin (abs_le.mp ht)⟩

end Helpers

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨C, hc, B₁, near⟩ ⟨D, hd, B₂, far⟩
  let B := max (max B₁ B₂) (max 10 (Real.exp (Real.exp 2000)))
  have hb : 10 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hb1 : B₁ ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hb2 : B₂ ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hb3 : Real.exp (Real.exp 2000) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  let A := max (B * invConst * ordinaryConst) (C * (Real.pi + 2) + 6*D)
  have ha : 0 < A := lt_of_lt_of_le (by positivity : 0 < C * (Real.pi + 2) + 6*D)
    (le_max_right _ _)
  unfold OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2
  refine ⟨A, ha, B, ?_⟩
  intro X h hx hh hhX f hf1 hmul hf M hm hdist kept F
  have hx10 := hb.trans hx
  have hx0 : 0 < X := by linarith
  have hp : 0 < h := by linarith
  have hl : 1 ≤ Real.log X := by
    have he := Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ X by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at he
  have hkept : ∀ n, ‖kept n‖ ≤ 1 := by
    intro n
    simp only [kept]
    split_ifs
    · exact hf n
    · simp
  have he := (err_bounds (h := h) hl hm).1
  refine ⟨A * err X h M, mul_nonneg ha.le he, ?_, le_rfl⟩
  intro T ht ht'
  by_cases hcut : h ≤ B ∨ X ≤ 2*T
  · exact (short_cut (by linarith : 1 ≤ X) hh ht ht' hm hl hb hcut kept hkept).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
  push Not at hcut
  have hlarge := hcut.1.le
  have hL : 1 ≤ Real.log h := by
    have he' := Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ h by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at he'
  have hLL : 2000 ≤ Real.log (Real.log h) := by
    have hs := Real.log_le_log (Real.exp_pos _) (hb3.trans hlarge)
    rw [Real.log_exp] at hs
    have hs' := Real.log_le_log (Real.exp_pos _) hs
    rwa [Real.log_exp] at hs'
  obtain ⟨u, hu, hmin⟩ := minimizing hx0 f
  have hv : M ≤ distanceSq X f u := hdist u hu
  have hP := first_band hh hLL
  have hQ := spacing hL hLL
  have hn := near X h (hb1.trans hx) (hb1.trans hlarge) hh hhX hP hQ
    f hf1 hmul hf u hu hmin (hm.trans hv)
  have ho := far X h (hb2.trans hx) (hb2.trans hlarge) hh hhX hP hQ
    f hf1 hmul hf u hu hmin (hm.trans hv) (2*T) (by linarith) hcut.2.le
  exact (combine (u := u) hx0 hp hL hLL hl ht hcut.2.le hm hv hc hd
    (fun t => ‖F t‖^2) ((poly_cont hx0 kept).norm.fun_pow 2) (fun _ => sq_nonneg _) hn ho).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) he)

end
end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
