import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly
-- Credit: @bigdegenenergy

/-!
Low frequencies in the corrected proof of Matomäki–Radziwiłł–Tao,
arXiv:1503.05121, Appendix A, Proposition A.3. Both inputs only concern
large h with a nonempty real first interval. We keep the same minimizing
twist in the two estimates, even if there are ties.

The bounded range is treated by averaging over translates of a longer
interval. The two integrations give a summable square of the inverse gap
between logarithmic frequencies. This part works for arbitrary coefficients.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Finset MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section

/-- The corrected pointwise estimate (A.7) on the short window. -/
def H1 : Prop :=
  ∃ A B : ℝ, 0 < A ∧ ∀ X h : ℝ, B ≤ X → B ≤ h → 10 ≤ h →
    (Real.log h) ^ (480 : ℕ) ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n, f (m * n) = f m * f n) → (∀ n, ‖f n‖ ≤ 1) →
    let d := fun t : ℝ => ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)
    ∀ u : ℝ, |u| ≤ X → (∀ t : ℝ, |t| ≤ X → d u ≤ d t) → 1 ≤ d u →
    let P := Real.log h ^ (480 : ℕ)
    let Q := fun j : ℕ => if j = 1 then h else Real.exp ((j : ℝ) ^ (4*j+2) * Real.log h ^ j)
    let a := fun n : ℕ => @ite ℂ (X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧
      ∀ j : ℕ, 1 ≤ j → Q j ≤ Real.exp (Real.sqrt (Real.log X)) →
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (if j = 1 then P else
          Real.exp ((j : ℝ) ^ (4*j) * Real.log h ^ (j-1) * Real.log P)) ≤ p ∧
          (p : ℝ) ≤ Q j) (Classical.propDecidable _) (f n) 0
    let D := fun t : ℝ => ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
      a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    let R := Real.log X ^ (1 / 16 : ℝ)
    let T := X / h
    d u < Real.log (Real.log X) / 8 →
    ∀ t : ℝ, |t| ≤ T → |t - u| ≤ R →
      ‖D t‖ ≤ A * (Real.exp (-(d u) / 2) / (1 + |t - u|) + 1 / R)

/-- Multiscale estimate on the complementary frequencies, with η = 1/12.
When the minimum is large, the exceptional window is empty. -/
def H2 : Prop :=
  ∃ A B : ℝ, 0 < A ∧ ∀ X h : ℝ, B ≤ X → B ≤ h → 10 ≤ h →
    (Real.log h) ^ (480 : ℕ) ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n, f (m * n) = f m * f n) → (∀ n, ‖f n‖ ≤ 1) →
    let d := fun t : ℝ => ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)
    ∀ u : ℝ, |u| ≤ X → (∀ t : ℝ, |t| ≤ X → d u ≤ d t) → 1 ≤ d u →
    let P := Real.log h ^ (480 : ℕ)
    let Q := fun j : ℕ => if j = 1 then h else Real.exp ((j : ℝ) ^ (4*j+2) * Real.log h ^ j)
    let a := fun n : ℕ => @ite ℂ (X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧
      ∀ j : ℕ, 1 ≤ j → Q j ≤ Real.exp (Real.sqrt (Real.log X)) →
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (if j = 1 then P else
          Real.exp ((j : ℝ) ^ (4*j) * Real.log h ^ (j-1) * Real.log P)) ≤ p ∧
          (p : ℝ) ≤ Q j) (Classical.propDecidable _) (f n) 0
    let D := fun t : ℝ => ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
      a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    let R := Real.log X ^ (1 / 16 : ℝ)
    let T := X / h
    let W := if d u < Real.log (Real.log X) / 8 then Set.Icc (u-R) (u+R) else ∅
    (∫ t in Set.Ioc (-T) T \ W, ‖D t‖ ^ 2) ≤ A * (1 + T * h / X) *
      (Real.log h ^ (1 / 3 : ℝ) / P ^ (1 / 6 - 1 / 12 : ℝ) +
        1 / Real.log X ^ (1 / 50 : ℝ))

section Helpers

-- ### A twofold average for logarithmically spaced frequencies

private def shiftBox (X : ℝ) (F : ℝ → ℂ) : ℂ :=
  ∫ s in (-X)..X, ∫ t in (-(2*X))..(2*X), F (t + s)

private lemma shift_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} (hc : Continuous F) (a b : ℝ) :
    Continuous fun s : ℝ => ∫ t in a..b, F (t + s) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s t : ℝ => F (t + s))
  change Continuous (fun p : ℝ × ℝ => F (p.2 + p.1))
  exact hc.comp (continuous_snd.add continuous_fst)

private lemma box_sum (X : ℝ) (S : Finset ℕ) (g : ℕ → ℝ → ℂ)
    (hg : ∀ i ∈ S, Continuous (g i)) :
    shiftBox X (fun t => ∑ i ∈ S, g i t) = ∑ i ∈ S, shiftBox X (g i) := by
  have h (s : ℝ) :
      (∫ t in (-(2*X))..(2*X), ∑ i ∈ S, g i (t + s)) =
        ∑ i ∈ S, ∫ t in (-(2*X))..(2*X), g i (t + s) :=
    intervalIntegral.integral_finsetSum (f := fun i t => g i (t + s))
      fun i hi => ((hg i hi).comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  unfold shiftBox
  simp_rw [h]
  exact intervalIntegral.integral_finsetSum
    (f := fun i s => ∫ t in (-(2*X))..(2*X), g i (t + s))
    fun i hi => (shift_cont (hg i hi) _ _).intervalIntegrable _ _

private lemma box_lower {X T : ℝ} (hx : 0 < X) (ht : 0 ≤ T) (htx : T ≤ X)
    {F : ℝ → ℝ} (hc : Continuous F) (hp : ∀ t, 0 ≤ F t) :
    2 * X * (∫ t in (-T)..T, F t) ≤ ‖shiftBox X (fun t => (F t : ℂ))‖ := by
  have h := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun _ => ∫ t in (-T)..T, F t)
    (g := fun s => ∫ t in (-(2*X))..(2*X), F (t + s))
    (show -X ≤ X by linarith) intervalIntegrable_const
    ((shift_cont hc _ _).intervalIntegrable _ _) (by
      intro s hs
      rw [intervalIntegral.integral_comp_add_right F s]
      exact intervalIntegral.integral_mono_interval (by linarith [hs.2]) (by linarith)
        (by linarith [hs.1]) (Filter.Eventually.of_forall hp) (hc.intervalIntegrable _ _))
  rw [intervalIntegral.integral_const, smul_eq_mul, show X - -X = 2*X by ring] at h
  unfold shiftBox
  simp only [intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact h.trans (le_abs_self _)

private def wave (d t : ℝ) := Complex.exp (((d : ℂ) * Complex.I) * (t : ℂ))

private lemma wave_norm (d t : ℝ) : ‖wave d t‖ = 1 := by
  unfold wave
  rw [mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

private lemma box_wave (X d : ℝ) (c : ℂ) :
    shiftBox X (fun t => c * wave d t) =
      c * (∫ t in (-(2*X))..(2*X), wave d t) * (∫ s in (-X)..X, wave d s) := by
  have ha (t s : ℝ) : c * wave d (t + s) = (c * wave d t) * wave d s := by
    simp only [wave, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]
  unfold shiftBox
  simp_rw [ha]
  rw [show (fun s : ℝ => ∫ t in (-(2*X))..(2*X), c * wave d t * wave d s) =
      fun s => (c * (∫ t in (-(2*X))..(2*X), wave d t)) * wave d s by
        funext s
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]]
  exact intervalIntegral.integral_const_mul _ _

private lemma wave_short (d Y : ℝ) (hy : 0 ≤ Y) :
    ‖∫ t in (-Y)..Y, wave d t‖ ≤ 2*Y := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Y) (b := Y)
    (f := wave d) (C := 1) (fun t _ => (wave_norm d t).le)
  rw [abs_of_nonneg (by linarith : 0 ≤ Y - -Y)] at h
  linarith

private lemma wave_gap {d : ℝ} (hd : d ≠ 0) (Y : ℝ) :
    ‖∫ t in (-Y)..Y, wave d t‖ ≤ 2 / |d| := by
  have hne : (d : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hd) Complex.I_ne_zero
  unfold wave
  rw [integral_exp_mul_complex hne, norm_div, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  exact (norm_sub_le (wave d Y) (wave d (-Y))).trans (by rw [wave_norm, wave_norm]; norm_num)

private lemma log_spacing_aux {a b X : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2*X) :
    b - a ≤ 2*X * (Real.log b - Real.log a) := by
  have bp := ha.trans_le hab
  have hl := Real.one_sub_inv_le_log_of_pos (div_pos bp ha)
  rw [Real.log_div bp.ne' ha.ne', inv_div] at hl
  calc
    b - a = b * (1 - a / b) := by field_simp
    _ ≤ b * (Real.log b - Real.log a) := mul_le_mul_of_nonneg_left hl bp.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (Real.log_le_log ha hab))

private lemma log_spacing {a b X : ℝ} (ha : 0 < a) (ha' : a ≤ 2*X)
    (hb : 0 < b) (hb' : b ≤ 2*X) :
    |a - b| ≤ 2*X * |Real.log b - Real.log a| := by
  rcases le_total a b with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha h))]
    exact log_spacing_aux ha h hb'
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm (Real.log b),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb h))]
    exact log_spacing_aux hb h ha'

private def weight (k : ℤ) : ℝ := (if k = 0 then 1 else 0) + 1 / (k : ℝ)^2

private lemma weight_nonneg (k : ℤ) : 0 ≤ weight k := by
  unfold weight
  split <;> positivity

private def mass : ℝ := ∑' k : ℤ, weight k

private lemma mass_nonneg : 0 ≤ mass := tsum_nonneg weight_nonneg

private lemma row_bound (S : Finset ℕ) (n : ℕ) :
    (∑ m ∈ S, weight ((n : ℤ) - m)) ≤ mass := by
  have h0 : Summable (fun k : ℤ => if k = 0 then (1 : ℝ) else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    simp only [mem_singleton] at hk
    exact if_neg hk
  have hw : Summable weight := h0.add (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2))
  let g : ℕ → ℤ := fun m => (n : ℤ) - m
  have hi : Set.InjOn g (S : Set ℕ) := by
    intro i _ j _ he
    dsimp [g] at he
    omega
  have h := hw.sum_le_tsum (S.image g) (fun k _ => weight_nonneg k)
  rw [Finset.sum_image hi] at h
  exact h

private lemma single_wave_bound {X Y d : ℝ} (_hx : 0 < X) (hy : 0 ≤ Y) (hy' : Y ≤ 2*X)
    (k : ℤ) (hk : |(k : ℝ)| ≤ 2*X * |d|) :
    ‖∫ t in (-Y)..Y, wave d t‖ ≤ 4*X / (if k = 0 then 1 else |(k : ℝ)|) := by
  by_cases he : k = 0
  · rw [if_pos he, div_one]
    exact (wave_short d Y hy).trans (by linarith)
  rw [if_neg he]
  have hp : 0 < |(k : ℝ)| := abs_pos.mpr (by exact_mod_cast he)
  have hd : d ≠ 0 := by
    intro h
    rw [h, abs_zero, mul_zero] at hk
    exact hp.not_ge hk
  refine (wave_gap hd Y).trans ?_
  rw [div_le_div_iff₀ (abs_pos.mpr hd) hp]
  linarith

private lemma pair_bound {X : ℝ} (hx : 0 < X) (n m : ℕ)
    (hn : X ≤ n) (hn' : (n : ℝ) ≤ 2*X) (hm : X ≤ m) (hm' : (m : ℝ) ≤ 2*X)
    (c : ℂ) (hc : ‖c‖ ≤ (1 / X) * (1 / X)) :
    ‖shiftBox X (fun t => c * wave (Real.log m - Real.log n) t)‖ ≤
      16 * weight ((n : ℤ) - m) := by
  let k : ℤ := (n : ℤ) - m
  let d := Real.log m - Real.log n
  have hk : |(k : ℝ)| ≤ 2*X * |d| := by
    simp only [k, Int.cast_sub, Int.cast_natCast]
    exact log_spacing (hx.trans_le hn) hn' (hx.trans_le hm) hm'
  have h1 := single_wave_bound hx (show 0 ≤ 2*X by positivity) le_rfl k hk
  have h2 := single_wave_bound hx hx.le (by linarith) k hk
  have hk0 : 0 ≤ (if k = 0 then (1 : ℝ) else |(k : ℝ)|) := by
    split <;> positivity
  rw [box_wave, norm_mul, norm_mul]
  refine (mul_le_mul (mul_le_mul hc h1 (norm_nonneg _) (by positivity)) h2
    (norm_nonneg _) (mul_nonneg (by positivity) (div_nonneg (by positivity) hk0))).trans ?_
  change (1/X * (1/X)) * (4*X / (if k = 0 then 1 else |(k : ℝ)|)) *
    (4*X / (if k = 0 then 1 else |(k : ℝ)|)) ≤ 16 * weight k
  by_cases he : k = 0
  · simp [he, weight]
    apply le_of_eq
    field_simp
    ring
  · have hnz : (k : ℝ) ≠ 0 := by exact_mod_cast he
    have hab := abs_pos.mpr hnz
    simp only [weight, if_neg he, zero_add]
    apply le_of_eq
    calc
      _ = 16 / |(k : ℝ)|^2 := by field_simp; ring
      _ = _ := by rw [sq_abs]; ring

private def poly (X : ℝ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2*X⌋₊, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))

private def term (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :=
  (a n / (n : ℂ)) * wave (-Real.log n) t

private lemma term_cont (a : ℕ → ℂ) (n : ℕ) : Continuous (term a n) := by
  unfold term wave
  fun_prop

private lemma mem_block {X : ℝ} (hx : 0 < X) {n : ℕ}
    (hn : n ∈ Finset.Icc ⌈X⌉₊ ⌊2*X⌋₊) : X ≤ n ∧ (n : ℝ) ≤ 2*X := by
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  exact ⟨(Nat.le_ceil X).trans (Nat.cast_le.mpr hl),
    (Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))⟩

private lemma poly_terms {X : ℝ} (hx : 0 < X) (a : ℕ → ℂ) :
    poly X a = fun t => ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2*X⌋₊, term a n t := by
  funext t
  unfold poly
  apply Finset.sum_congr rfl
  intro n hn
  have hpos := hx.trans_le (mem_block hx hn).1
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hlog : (Real.log n : ℂ) = Complex.log n := Complex.ofReal_log hpos.le
  unfold term wave
  rw [Complex.cpow_def_of_ne_zero hne, Complex.ofReal_neg, hlog,
    show Complex.log n * (-(1 + (t : ℂ) * Complex.I)) =
      -Complex.log n + (-Complex.log n * Complex.I) * (t : ℂ) by ring,
    Complex.exp_add, Complex.exp_neg, Complex.exp_log hne, div_eq_mul_inv, mul_assoc (a n)]

private lemma poly_cont {X : ℝ} (hx : 0 < X) (a : ℕ → ℂ) : Continuous (poly X a) := by
  rw [poly_terms hx]
  exact continuous_finsetSum _ fun n _ => term_cont a n

private lemma term_pair (a : ℕ → ℂ) (n m : ℕ) :
    (fun t => term a n t * conj (term a m t)) =
      fun t => (a n / n * conj (a m / m)) * wave (Real.log m - Real.log n) t := by
  funext t
  unfold term wave
  rw [map_mul, ← Complex.exp_conj, mul_mul_mul_comm, ← Complex.exp_add]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, Complex.ofReal_sub]
  congr 2
  ring

private lemma box_expand (X : ℝ) (a : ℕ → ℂ) (S : Finset ℕ) :
    shiftBox X (fun t => ((‖∑ n ∈ S, term a n t‖ ^ 2 : ℝ) : ℂ)) =
      ∑ n ∈ S, ∑ m ∈ S, shiftBox X (fun t => term a n t * conj (term a m t)) := by
  have h (t : ℝ) : ((‖∑ n ∈ S, term a n t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ S, ∑ m ∈ S, term a n t * conj (term a m t) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hc (n m : ℕ) : Continuous (fun t => term a n t * conj (term a m t)) := by
    exact (term_cont a n).mul (Complex.continuous_conj.comp (term_cont a m))
  simp_rw [h]
  rw [box_sum X S (fun n t => ∑ m ∈ S, term a n t * conj (term a m t))
    (fun n _ => continuous_finsetSum S fun m _ => hc n m)]
  exact Finset.sum_congr rfl fun n _ =>
    box_sum X S (fun m t => term a n t * conj (term a m t)) (fun m _ => hc n m)

private lemma ordinary_bound {X T : ℝ} (hx : 1 ≤ X) (ht : 0 ≤ T) (htx : T ≤ X)
    (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) :
    (∫ t in (-T)..T, ‖poly X a t‖ ^ 2) ≤ 24 * mass := by
  have xp : 0 < X := by linarith
  let S := Finset.Icc ⌈X⌉₊ ⌊2*X⌋₊
  have card : (S.card : ℝ) ≤ 3*X := by
    have hh : S.card ≤ ⌊2*X⌋₊ + 1 := by
      unfold S
      rw [Nat.card_Icc]
      exact Nat.sub_le _ _
    have ht' : (S.card : ℝ) ≤ (⌊2*X⌋₊ : ℝ) + 1 := by exact_mod_cast hh
    linarith [Nat.floor_le (show 0 ≤ 2*X by positivity)]
  have hb (n : ℕ) (hn : n ∈ S) : ‖a n / (n : ℂ)‖ ≤ 1 / X := by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div₀ zero_le_one (ha n) xp (mem_block xp hn).1
  have hc : Continuous (fun t => ‖poly X a t‖ ^ 2) := by
    have hp := poly_cont xp a
    fun_prop
  have h := box_lower xp ht htx hc (fun t => sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < 2*X by positivity)
  refine h.trans ?_
  rw [poly_terms xp, box_expand]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _n ∈ S, 16 * mass := by
      apply Finset.sum_le_sum
      intro n hn
      apply (norm_sum_le _ _).trans
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (row_bound S n) (by norm_num : (0:ℝ) ≤ 16))
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m hm
      rw [term_pair]
      obtain ⟨hn1, hn2⟩ := mem_block xp hn
      obtain ⟨hm1, hm2⟩ := mem_block xp hm
      apply pair_bound xp n m hn1 hn2 hm1 hm2
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hb n hn) (hb m hm) (norm_nonneg _) (by positivity)
    _ = (S.card : ℝ) * (16 * mass) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3*X * (16 * mass) :=
      mul_le_mul_of_nonneg_right card (mul_nonneg (by norm_num) mass_nonneg)
    _ = _ := by ring

-- ### Integrating the corrected local estimate

private def profile (A m u R t : ℝ) : ℝ :=
  2*A^2 * (Real.exp (-m) * (1 + (t-u)^2)⁻¹ + (1/R)^2)

private lemma profile_cont (A m u R : ℝ) : Continuous (profile A m u R) := by
  have hc : Continuous (fun t : ℝ => 1 + (t-u)^2) := by fun_prop
  have hi : Continuous (fun t : ℝ => (1 + (t-u)^2)⁻¹) :=
    hc.inv₀ (fun t => by positivity)
  unfold profile
  exact continuous_const.mul ((continuous_const.mul hi).add continuous_const)

private lemma profile_nonneg (A m u R t : ℝ) : 0 ≤ profile A m u R t := by
  unfold profile
  positivity

private lemma profile_majorant {A m u R t : ℝ} {z : ℂ}
    (h : ‖z‖ ≤ A * (Real.exp (-m / 2) / (1 + |t-u|) + 1 / R)) :
    ‖z‖ ^ 2 ≤ profile A m u R t := by
  let v := Real.exp (-m / 2) / (1 + |t-u|)
  have he : Real.exp (-m / 2) ^ 2 = Real.exp (-m) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hd : 1 + (t-u)^2 ≤ (1 + |t-u|)^2 := by
    nlinarith [sq_abs (t-u), abs_nonneg (t-u)]
  have hv : v^2 ≤ Real.exp (-m) * (1 + (t-u)^2)⁻¹ := by
    unfold v
    rw [div_pow, he, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hd
  calc
    ‖z‖^2 ≤ (A * (v + 1/R))^2 := pow_le_pow_left₀ (norm_nonneg z) h 2
    _ = A^2 * (v + 1/R)^2 := mul_pow _ _ _
    _ ≤ A^2 * (2 * (Real.exp (-m) * (1 + (t-u)^2)⁻¹ + (1/R)^2)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith only [hv, sq_nonneg (v - 1/R)]
    _ = _ := by unfold profile; ring

private lemma profile_integral (A m u R : ℝ) (hr : 0 < R) :
    (∫ t in (u-R)..(u+R), profile A m u R t) ≤
      2*A^2 * (Real.exp (-m) * Real.pi + 2 * (1/R)) := by
  let g := fun t : ℝ => (1 + (t-u)^2)⁻¹
  have gc : Continuous g := by
    have hc : Continuous (fun t : ℝ => 1 + (t-u)^2) := by fun_prop
    exact hc.inv₀ (fun t => by positivity)
  have hker : (∫ t in (u-R)..(u+R), g t) ≤ Real.pi := by
    unfold g
    rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => (1 + x^2)⁻¹) u,
      integral_inv_one_add_sq]
    linarith [Real.arctan_lt_pi_div_two (u+R-u), Real.neg_pi_div_two_lt_arctan (u-R-u)]
  have hgc : Continuous (fun t => Real.exp (-m) * g t) := continuous_const.mul gc
  change (∫ t in (u-R)..(u+R), 2*A^2 * (Real.exp (-m) * g t + (1/R)^2)) ≤ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hgc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add (mul_le_mul_of_nonneg_left hker (Real.exp_pos _).le)
  exact le_of_eq (by field_simp; ring)

private lemma integrate_window {A m u R T L : ℝ} {D : ℝ → ℂ}
    (hc : Continuous D) (hr : 0 < R)
    (h : m < L → ∀ t : ℝ, |t| ≤ T → |t-u| ≤ R →
      ‖D t‖ ≤ A * (Real.exp (-m / 2) / (1 + |t-u|) + 1/R)) :
    (∫ t in Set.Ioc (-T) T ∩ (if m < L then Set.Icc (u-R) (u+R) else ∅), ‖D t‖^2) ≤
      2*A^2 * (Real.exp (-m) * Real.pi + 2 * (1/R)) := by
  by_cases hl : m < L
  · rw [if_pos hl]
    have hs : Set.Ioc (-T) T ∩ Set.Icc (u-R) (u+R) ⊆ Set.Icc (u-R) (u+R) :=
      Set.inter_subset_right
    have hd : Continuous (fun t => ‖D t‖^2) := by fun_prop
    have hp : IntegrableOn (profile A m u R) (Set.Icc (u-R) (u+R)) volume :=
      (profile_cont A m u R).integrableOn_Icc
    refine (setIntegral_mono_on (hd.integrableOn_Icc.mono_set hs) (hp.mono_set hs)
      (measurableSet_Ioc.inter measurableSet_Icc) ?_).trans ?_
    · intro t ht
      apply profile_majorant
      exact h hl t (abs_le.mpr ⟨ht.1.1.le, ht.1.2⟩)
        (abs_le.mpr ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩)
    · refine (setIntegral_mono_set hp
        (Filter.Eventually.of_forall (profile_nonneg A m u R)) hs.eventuallyLE).trans ?_
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (show u-R ≤ u+R by linarith)]
      exact profile_integral A m u R hr
  · simp only [if_neg hl, Set.inter_empty, setIntegral_empty]
    positivity

-- ### The minimizing twist and the specialized error terms

private lemma minimum_twist (X : ℝ) (hx : 0 ≤ X) (f : ℕ → ℂ) :
    let d := fun t : ℝ => ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)
    ∃ u : ℝ, |u| ≤ X ∧ ∀ t : ℝ, |t| ≤ X → d u ≤ d t := by
  intro d
  have hc : Continuous d := by
    unfold d
    apply continuous_finsetSum
    intro p _
    apply Continuous.div_const
    fun_prop
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show -X ≤ X by linarith)) hc.continuousOn
  exact ⟨u, abs_le.mpr hu, fun t ht => hmin (abs_le.mp ht)⟩

private lemma distance_decay {M m : ℝ} (hm : 1 ≤ M) (hle : M ≤ m) :
    Real.exp (-m) * m ≤ Real.exp (-M) * M := by
  have h : m ≤ Real.exp (m-M) * M := by
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (m-M))
      (show 0 ≤ M by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hm)]
  calc
    _ ≤ Real.exp (-m) * (Real.exp (m-M) * M) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, show -m + (m-M) = -M by ring]

private lemma prime_power (y : ℝ) (hy : 0 < y) :
    y ^ (1 / 3 : ℝ) / (y ^ (480 : ℕ)) ^ (1 / 6 - 1 / 12 : ℝ) =
      y ^ (-(119 / 3) : ℝ) := by
  rw [← Real.rpow_natCast_mul hy.le, ← Real.rpow_sub hy]
  congr 1
  norm_num

private lemma prime_absorption {h : ℝ} (hh : Real.exp (Real.exp 1) ≤ h) :
    Real.log h ^ (1 / 3 : ℝ) / (Real.log h ^ (480 : ℕ)) ^ (1 / 6 - 1 / 12 : ℝ) ≤
      (Real.log (Real.log h) / Real.log h)^2 := by
  have he := Real.log_le_log (Real.exp_pos _) hh
  rw [Real.log_exp] at he
  have hy : 1 ≤ Real.log h := by linarith [Real.add_one_le_exp 1]
  have hp : 0 < Real.log h := by linarith
  have hz := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp] at hz
  rw [prime_power _ hp, div_pow]
  calc
    _ ≤ Real.log h ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
    _ = 1 / Real.log h ^ (2 : ℕ) := by rw [Real.rpow_neg hp.le, Real.rpow_two, one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)

private lemma radius_absorption {x : ℝ} (hx : 1 ≤ x) :
    1 / x ^ (1 / 16 : ℝ) ≤ 1 / x ^ (1 / 50 : ℝ) := by
  have hp : 0 < x := by linarith
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp _)
    (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))

private def error (X h M : ℝ) :=
  Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h)^2 +
    1 / Real.log X ^ (1 / 50 : ℝ)

private lemma error_parts {X h M : ℝ} (hx : 1 ≤ Real.log X) (hm : 1 ≤ M) :
    Real.exp (-M) * M ≤ error X h M ∧
    (Real.log (Real.log h) / Real.log h)^2 + 1 / Real.log X ^ (1 / 50 : ℝ) ≤ error X h M ∧
    0 ≤ error X h M := by
  have hp : 0 < Real.log X := by linarith
  have mp : 0 < M := by linarith
  have h1 : 0 ≤ Real.exp (-M) * M := by positivity
  have h2 : 0 ≤ (Real.log (Real.log h) / Real.log h)^2 := sq_nonneg _
  have h3 : 0 ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by positivity
  unfold error
  constructor
  · linarith
  constructor <;> linarith

private lemma large_bound {X h M m u A C : ℝ} {D : ℝ → ℂ}
    (hx : 0 < X) (hl : 1 ≤ Real.log X) (hh : Real.exp (Real.exp 1) ≤ h)
    (hm : 1 ≤ M) (hd : M ≤ m) (hc : 0 < C) (hD : Continuous D)
    (near : m < Real.log (Real.log X) / 8 →
      ∀ t : ℝ, |t| ≤ X / h → |t-u| ≤ Real.log X ^ (1 / 16 : ℝ) →
      ‖D t‖ ≤ A * (Real.exp (-m / 2) / (1 + |t-u|) + 1 / Real.log X ^ (1 / 16 : ℝ)))
    (far : let R := Real.log X ^ (1 / 16 : ℝ)
           let T := X / h
           let W := if m < Real.log (Real.log X) / 8 then Set.Icc (u-R) (u+R) else ∅
           (∫ t in Set.Ioc (-T) T \ W, ‖D t‖ ^ 2) ≤ C * (1 + T * h / X) *
             (Real.log h ^ (1 / 3 : ℝ) / (Real.log h ^ (480 : ℕ)) ^ (1 / 6 - 1 / 12 : ℝ) +
               1 / Real.log X ^ (1 / 50 : ℝ))) :
    (∫ t in (-(X/h))..(X/h), ‖D t‖^2) ≤
      (2*A^2 * (Real.pi + 2) + C*2) * error X h M := by
  let R := Real.log X ^ (1 / 16 : ℝ)
  let T := X/h
  let W := if m < Real.log (Real.log X) / 8 then Set.Icc (u-R) (u+R) else ∅
  have hr : 0 < R := Real.rpow_pos_of_pos (by linarith) _
  have hp := (Real.exp_pos _).trans_le hh
  have ht : 0 < T := div_pos hx hp
  have hw : MeasurableSet W := by
    unfold W
    split
    · exact measurableSet_Icc
    · exact MeasurableSet.empty
  have hF : Continuous (fun t => ‖D t‖^2) := by fun_prop
  have hi : IntegrableOn (fun t => ‖D t‖^2) (Set.Ioc (-T) T) volume :=
    hF.integrableOn_Ioc
  obtain ⟨e1, e2, _⟩ := error_parts (h := h) hl hm
  have hsmall : Real.exp (-m) ≤ error X h M :=
    (le_mul_of_one_le_right (Real.exp_pos _).le (hm.trans hd)).trans
      ((distance_decay hm hd).trans e1)
  have hr' : 1/R ≤ error X h M :=
    (radius_absorption hl).trans ((le_add_of_nonneg_left (sq_nonneg _)).trans e2)
  have hnear : (∫ t in Set.Ioc (-T) T ∩ W, ‖D t‖^2) ≤
      2*A^2 * (Real.pi + 2) * error X h M := by
    refine (integrate_window hD hr near).trans ?_
    rw [mul_assoc (2*A^2) (Real.pi + 2), add_mul Real.pi, mul_comm Real.pi]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right hsmall Real.pi_pos.le)
      (mul_le_mul_of_nonneg_left hr' (by norm_num))) (by positivity)
  have hfar : (∫ t in Set.Ioc (-T) T \ W, ‖D t‖^2) ≤ C*2 * error X h M := by
    refine far.trans ?_
    rw [show 1 + X/h * h / X = 2 by rw [div_mul_cancel₀ _ hp.ne', div_self hx.ne']; norm_num]
    exact mul_le_mul_of_nonneg_left ((add_le_add (prime_absorption hh) le_rfl).trans e2)
      (by positivity)
  rw [intervalIntegral.integral_of_le (show -T ≤ T by linarith),
    ← integral_inter_add_sdiff hw hi, add_mul]
  exact add_le_add hnear hfar

private def boundedCost (B : ℝ) : ℝ :=
  24 * mass * B * (4 / Real.log (Real.log 10)^2)

private lemma boundedCost_nonneg {B : ℝ} (hb : 0 ≤ B) : 0 ≤ boundedCost B := by
  have hm := mass_nonneg
  unfold boundedCost
  positivity

private lemma bounded_h {B X h M : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X)
    (hh : 10 ≤ h) (hb : h ≤ B) (hm : 1 ≤ M) (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) :
    (∫ t in (-(X/h))..(X/h), ‖poly X a t‖^2) ≤ boundedCost B * error X h M := by
  have xp : 0 < X := by linarith
  have hp : 0 < h := by linarith
  have bp := hp.trans_le hb
  have htx : X / h ≤ X := div_le_self xp.le (by linarith)
  have hi := OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1.inv_le_ratio_sq h hh
  have he := (error_parts (h := h) hl hm).2.1
  have hlp : 0 < Real.log X := by linarith
  have hr : (Real.log (Real.log h) / Real.log h)^2 ≤ error X h M :=
    (le_add_of_nonneg_right (by positivity)).trans he
  have hm0 := mass_nonneg
  refine (ordinary_bound hx (div_pos xp hp).le htx a ha).trans ?_
  unfold boundedCost
  calc
    24 * mass = 24 * mass * B * (1/B) := by field_simp
    _ ≤ 24 * mass * B * (4 / Real.log (Real.log 10)^2 *
        (Real.log (Real.log h) / Real.log h)^2) :=
      mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le hp hb).trans hi) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hr (by positivity)

private lemma first_interval_empty {X h : ℝ}
    (hhX : h ≤ Real.exp (Real.sqrt (Real.log X))) (he : h < Real.log h ^ (480 : ℕ))
    (n : ℕ) (hcond : ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then h else Real.exp ((j : ℝ) ^ (4*j+2) * Real.log h ^ j)) ≤
        Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (if j = 1 then Real.log h ^ (480 : ℕ) else
        Real.exp ((j : ℝ) ^ (4*j) * Real.log h ^ (j-1) *
          Real.log (Real.log h ^ (480 : ℕ)))) ≤ p ∧
        (p : ℝ) ≤ (if j = 1 then h else Real.exp ((j : ℝ) ^ (4*j+2) * Real.log h ^ j))) :
    False := by
  obtain ⟨p, _, _, hlo, hhi⟩ := hcond 1 le_rfl (by rw [if_pos rfl]; exact hhX)
  rw [if_pos rfl] at hlo hhi
  exact he.not_ge (hlo.trans hhi)

end Helpers

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨A, U, hA, ha⟩ ⟨C, V, hC, hc⟩
  let B := max (max U V) (Real.exp (Real.exp 1))
  have hu : U ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hv : V ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have he : Real.exp (Real.exp 1) ≤ B := le_max_right _ _
  have hb := boundedCost_nonneg ((Real.exp_pos _).le.trans he)
  let K := 2*A^2 * (Real.pi + 2) + C*2
  have hk : 0 < K := by unfold K; positivity
  unfold OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1
  refine ⟨K + boundedCost B, add_pos_of_pos_of_nonneg hk hb, max B 10, ?_⟩
  intro X h hX hh hhX f hf1 hmul hf M hM hd kept D
  have hbx : B ≤ X := (le_max_left _ _).trans hX
  have h10 : (10 : ℝ) ≤ X := (le_max_right _ _).trans hX
  have xp : 0 < X := by linarith
  have hl : 1 ≤ Real.log X := by
    have hl' := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ X by
      linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at hl'
  have herr := (error_parts (h := h) hl hM).2.2
  change (∫ t in (-(X/h))..(X/h), ‖D t‖^2) ≤ (K + boundedCost B) * error X h M
  by_cases hP : Real.log h ^ (480 : ℕ) ≤ h
  · by_cases hbig : B ≤ h
    · obtain ⟨u, huX, hmin⟩ := minimum_twist X xp.le f
      have hdu := hd u huX
      have h1 := ha X h (hu.trans hbx) (hu.trans hbig) hh hP hhX f hf1 hmul hf
        u huX hmin (hM.trans hdu)
      have h2 := hc X h (hv.trans hbx) (hv.trans hbig) hh hP hhX f hf1 hmul hf
        u huX hmin (hM.trans hdu)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) herr)
      exact large_bound (A := A) (u := u) (D := D) xp hl (he.trans hbig)
        hM hdu hC (poly_cont xp kept) h1 h2
    · have hkept : ∀ n, ‖kept n‖ ≤ 1 := by
        intro n
        unfold kept
        split_ifs
        · exact hf n
        · simp
      exact (bounded_h (by linarith) hl hh (le_of_not_ge hbig) hM kept hkept).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hk.le) herr)
  · have hz : ∀ n, kept n = 0 := by
      intro n
      unfold kept
      split_ifs with hn
      · exact (first_interval_empty hhX (lt_of_not_ge hP) n hn.2.2).elim
      · rfl
    have hzero : ∀ t, D t = 0 := by
      intro t
      simp only [D, hz, zero_mul, Finset.sum_const_zero]
    simp only [hzero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      intervalIntegral.integral_zero]
    exact mul_nonneg (add_nonneg hk.le hb) herr

end
end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
