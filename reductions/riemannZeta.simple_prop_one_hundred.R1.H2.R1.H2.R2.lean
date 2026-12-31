import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Reduction riemannZeta.simple_prop_one_hundred.R1.H2.R1.H2.R2 of step riemannZeta.simple_prop_one_hundred.R1.H2.R1.H2
-- Credit: @zainhash

/-!
# Distinct zeta zeros from short-interval factorial moments

Count all zeros in a fixed dyadic set as a translated interval of length
a divided by the local logarithmic density passes over it. Integrate starts
over the whole real line with the zero set truncated to the dyadic window.
Each copy contributes one interval. A pair contributes the overlap length,
a triangular weight. Integrating the singleton bound gives a
lower bound for simple zeros on the critical line: an off-line zero has a
different reflected zero at the same ordinate and cannot be a singleton.
-/

open Set MeasureTheory ZetaZeros Filter
open scoped Classical Topology ComplexConjugate

namespace OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R2

/-- A lower bound from the dyadic Riemann–von Mangoldt asymptotic. -/
def H1 : Prop :=
  ∀ᶠ T : ℝ in atTop,
    T * (Real.log T / (2 * Real.pi)) ≤ 2 * (N riemannZeta T (2 * T) : ℝ)

/-- The short-window second factorial moment can be made small relative to the first
moment scale. The sum counts ordered pairs, retaining equal ordinates and repeated
zeros, and the subtracted first moment removes only the identical copies. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a ∈ Ioo (0 : ℝ) 1,
    ∀ᶠ T : ℝ in atTop, ∀ Z : Finset ℂ,
      (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T) →
      let m := analyticOrderNatAt riemannZeta
      let h := a / (Real.log T / (2 * Real.pi))
      (∑ z ∈ Z, ∑ w ∈ Z, (m z : ℝ) * m w * max (h - |w.im - z.im|) 0) ≤
        h * (N riemannZeta T (2 * T) : ℝ) + ε * a * T

lemma start_inter {a b h : ℝ} :
    Ioc (a - h) a ∩ Ioc (b - h) b = Ioc ((max a b) - h) (min a b) := by
  ext t
  rcases le_total a b with hab | hba
  · simp only [mem_inter_iff, mem_Ioc, max_eq_right hab, min_eq_left hab]
    constructor
    · exact fun ⟨⟨_, ha⟩, hb, _⟩ => ⟨hb, ha⟩
    · exact fun ⟨hb, ha⟩ => ⟨⟨by linarith, ha⟩, hb, ha.trans hab⟩
  · simp only [mem_inter_iff, mem_Ioc, max_eq_left hba, min_eq_right hba]
    constructor
    · exact fun ⟨⟨ha, _⟩, _, hb⟩ => ⟨ha, hb⟩
    · exact fun ⟨ha, hb⟩ => ⟨⟨ha, hb.trans hba⟩, by linarith, hb⟩

lemma start_inter_length (a b h : ℝ) :
    volume.real (Ioc (a - h) a ∩ Ioc (b - h) b) = max (h - |b - a|) 0 := by
  rw [start_inter, Real.volume_real_Ioc]
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, min_eq_left hab, abs_of_nonneg (sub_nonneg.mpr hab)]
    ring_nf
  · rw [max_eq_left hba, min_eq_right hba, abs_of_nonpos (sub_nonpos.mpr hba)]
    ring_nf

lemma integrable_start (a b c : ℝ) :
    Integrable ((Ioc a b).indicator fun _ : ℝ => c) := by
  apply (integrable_indicator_iff measurableSet_Ioc).2
  exact integrableOn_const measure_Ioc_lt_top.ne

lemma window_moments {ι : Type*} (S : Finset ι) (γ : ι → ℝ)
    (m : ι → ℕ) {h : ℝ} (hh : 0 < h) :
    let q (t : ℝ) := ∑ z ∈ S, (Ioc (γ z - h) (γ z)).indicator (fun _ => (m z : ℝ)) t
    Integrable q ∧ Integrable (fun t => q t ^ 2) ∧
      (∫ t, q t) = h * ∑ z ∈ S, (m z : ℝ) ∧
      (∫ t, q t ^ 2) =
        ∑ z ∈ S, ∑ w ∈ S, (m z : ℝ) * m w * max (h - |γ w - γ z|) 0 := by
  classical
  let A (z : ι) := Ioc (γ z - h) (γ z)
  let f (z : ι) : ℝ → ℝ := (A z).indicator fun _ => (m z : ℝ)
  let q (t : ℝ) := ∑ z ∈ S, f z t
  change Integrable q ∧ Integrable (fun t => q t ^ 2) ∧ _ ∧ _
  have hf (z : ι) : Integrable (f z) := integrable_start ..
  have hf_mul (z w : ι) :
      (fun t => f z t * f w t) = (A z ∩ A w).indicator (fun _ => (m z : ℝ) * m w) := by
    funext t
    by_cases hz : t ∈ A z <;> by_cases hw : t ∈ A w <;>
      simp [f, Set.indicator, hz, hw]
  have hfg (z w : ι) : Integrable (fun t => f z t * f w t) := by
    rw [hf_mul]
    dsimp [A]
    rw [start_inter]
    exact integrable_start ..
  have hq (t : ℝ) : q t ^ 2 = ∑ z ∈ S, ∑ w ∈ S, f z t * f w t := by
    simp only [q, pow_two, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have hsum : Integrable q := integrable_finsetSum S (fun z _ => hf z)
  have hsquare : Integrable (fun t => q t ^ 2) := by
    simp only [hq]
    exact integrable_finsetSum S (fun z _ => integrable_finsetSum S (fun w _ => hfg z w))
  refine ⟨hsum, hsquare, ?_, ?_⟩
  · change (∫ t, ∑ z ∈ S, f z t) = _
    rw [integral_finsetSum S (fun z _ => hf z), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    rw [show f z = (A z).indicator (fun _ => (m z : ℝ)) from rfl,
      integral_indicator_const _ measurableSet_Ioc]
    simp [smul_eq_mul, Real.volume_real_Ioc, hh.le]
  · change (∫ t, q t ^ 2) = _
    simp only [hq]
    rw [integral_finsetSum S (fun z _ => integrable_finsetSum S (fun w _ => hfg z w))]
    apply Finset.sum_congr rfl
    intro z hz
    rw [integral_finsetSum S (fun w _ => hfg z w)]
    apply Finset.sum_congr rfl
    intro w hw
    rw [hf_mul, integral_indicator_const _ (measurableSet_Ioc.inter measurableSet_Ioc)]
    rw [start_inter_length, smul_eq_mul, mul_comm]

lemma singleton_bound {ι : Type*} (S : Finset ι) (γ : ι → ℝ)
    (m : ι → ℕ) (hmpos : ∀ z ∈ S, 0 < m z) {h : ℝ} (hh : 0 < h) :
    2 * (h * ∑ z ∈ S, (m z : ℝ)) -
      (∑ z ∈ S, ∑ w ∈ S, (m z : ℝ) * m w * max (h - |γ w - γ z|) 0) ≤
      h * ((S.filter fun z => m z = 1 ∧ ∀ w ∈ S, γ w = γ z → w = z).card : ℝ) := by
  classical
  let A (z : ι) := Ioc (γ z - h) (γ z)
  let F (t : ℝ) := S.filter fun z => t ∈ A z
  let q (t : ℝ) := ∑ z ∈ S, (A z).indicator (fun _ => (m z : ℝ)) t
  let simple := S.filter fun z => m z = 1 ∧ ∀ w ∈ S, γ w = γ z → w = z
  let r (t : ℝ) := ∑ z ∈ simple, (A z).indicator (fun _ => (1 : ℝ)) t
  have hq (t : ℝ) : q t = (∑ z ∈ F t, m z : ℕ) := by simp [q, F, Finset.sum_filter, Set.indicator]
  obtain ⟨hi, hi₂, h₁, h₂⟩ := window_moments S γ m hh
  change Integrable q at hi
  change Integrable (fun t => q t ^ 2) at hi₂
  change (∫ t, q t) = _ at h₁
  change (∫ t, q t ^ 2) = _ at h₂
  have hr : Integrable r := integrable_finsetSum simple (fun _ _ => integrable_start ..)
  have hle (t : ℝ) : 2 * q t - q t ^ 2 ≤ r t := by
    have hnonneg : 0 ≤ r t := by
      apply Finset.sum_nonneg
      intro z hz
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    let n := ∑ z ∈ F t, m z
    have hqn : q t = (n : ℝ) := hq t
    by_cases hn : n = 1
    · have hnr : 1 ≤ r t := by
        have hex : ∃ z ∈ F t, 0 < m z := by
          by_contra! hz
          have : n = 0 := Finset.sum_eq_zero (fun z hzmem => Nat.eq_zero_of_le_zero (hz z hzmem))
          omega
        obtain ⟨z, hzF, hzm⟩ := hex
        have hmle : m z ≤ n := Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) hzF
        have hm : m z = 1 := by omega
        obtain ⟨hzS, hzt⟩ := Finset.mem_filter.mp hzF
        have hsole (w : ι) (hwS : w ∈ S) (hγ : γ w = γ z) : w = z := by
          by_contra hne
          have hwF : w ∈ F t := Finset.mem_filter.mpr ⟨hwS, by simpa [A, hγ] using hzt⟩
          have hwerase : w ∈ (F t).erase z := Finset.mem_erase.mpr ⟨hne, hwF⟩
          have hsum := Finset.sum_erase_add (F t) m hzF
          have hle := Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) hwerase
          have hpos := hmpos w hwS
          change _ + m z = n at hsum
          omega
        have hz' : z ∈ simple := Finset.mem_filter.mpr ⟨hzS, hm, hsole⟩
        have hs : (A z).indicator (fun _ => (1 : ℝ)) t ≤ r t :=
          Finset.single_le_sum (fun w _ => Set.indicator_nonneg (fun _ _ => zero_le_one) t) hz'
        simpa [Set.indicator_of_mem hzt] using hs
      rw [hqn, hn]
      norm_num
      exact hnr
    · have hzero : 2 * q t - q t ^ 2 ≤ 0 := by
        rcases (show n = 0 ∨ 2 ≤ n by omega) with hn0 | hn2
        · simp [hqn, hn0]
        · have hq2 : 2 ≤ q t := by rw [hqn]; exact_mod_cast hn2
          nlinarith [mul_nonneg (show 0 ≤ q t by linarith) (sub_nonneg.mpr hq2)]
      exact hzero.trans hnonneg
  have hr' : (∫ t, r t) = h * (simple.card : ℝ) := by
    change (∫ t, ∑ z ∈ simple, (A z).indicator _ t) = _
    rw [integral_finsetSum simple (fun _ _ => integrable_start ..)]
    simp [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, hh.le, mul_comm]
  have hi' := integral_mono ((hi.const_mul (2 : ℝ)).sub hi₂) hr hle
  change (∫ t, 2 * q t - q t ^ 2) ≤ (∫ t, r t) at hi'
  rw [integral_sub (hi.const_mul _) hi₂, integral_const_mul, h₁, h₂, hr'] at hi'
  exact hi'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b48f78438221c0ff052643f061aa2cc05349cdc1/reductions/riemannZeta.distinct_prop_lt.R1.H1.R1.H2.R1.lean#L206-L219 (via LTS Wiki)
lemma reflect_mem {T₁ T₂ : ℝ} {z : ℂ} (hz : z ∈ nontrivialZeros riemannZeta T₁ T₂) :
    1 - star z ∈ nontrivialZeros riemannZeta T₁ T₂ := by
  obtain ⟨h0, hre0, hre1, him0, him1⟩ := hz
  have hzne : ∀ n : ℕ, z ≠ -n := fun n h => by
    rw [h] at hre0
    simp at hre0
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hzne1 : z ≠ 1 := fun h => by rw [h] at hre1; simp at hre1
  have hstar : 1 - star z = conj (1 - z) := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hstar, riemannZeta_conj, riemannZeta_one_sub hzne hzne1, h0]
    simp
  · simp; linarith
  · simp; linarith
  · simpa using him0
  · simpa using him1

lemma window_critical_count {T h : ℝ} (hh : 0 < h) {Z : Finset ℂ}
    (hZ : (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T)) :
    let m := analyticOrderNatAt riemannZeta
    2 * (h * (N riemannZeta T (2 * T) : ℝ)) -
      (∑ z ∈ Z, ∑ w ∈ Z, (m z : ℝ) * m w * max (h - |w.im - z.im|) 0) ≤
      h * (Ns riemannZeta T (2 * T) : ℝ) := by
  let m := analyticOrderNatAt riemannZeta
  have hmpos (z : ℂ) (hz : z ∈ Z) : 0 < m z := by
    have hw : z ∈ nontrivialZeros riemannZeta T (2 * T) := hZ ▸ (show z ∈ (Z : Set ℂ) from hz)
    apply OMA.R_riemannZeta_simple_prop_one_hundred_R1.one_le_mult_zeta hw.1
    intro he
    have hcrit := hw.2.2.1
    simp [he] at hcrit
  have hN : (N riemannZeta T (2 * T) : ℝ) = ∑ z ∈ Z, (m z : ℝ) := by
    unfold N Complex.zeroCountOn
    rw [← hZ, finsum_mem_coe_finset, Nat.cast_sum]
  let S := Z.filter fun z => m z = 1 ∧ ∀ w ∈ Z, w.im = z.im → w = z
  let C := Z.filter fun z => z.re = 1 / 2 ∧ analyticOrderAt riemannZeta z = 1
  have hC : (C : Set ℂ) = {z ∈ nontrivialZeros riemannZeta T (2 * T) |
      z.re = 1 / 2 ∧ analyticOrderAt riemannZeta z = 1} := by
    ext z
    simp [C, ← hZ]
  have incl : S ⊆ C := by
    intro z hz
    obtain ⟨hzZ, hz1, hzunique⟩ := Finset.mem_filter.mp hz
    have hz' : z ∈ nontrivialZeros riemannZeta T (2 * T) := hZ ▸ (show z ∈ (Z : Set ℂ) from hzZ)
    have hreflect : 1 - star z ∈ Z := by
      change 1 - star z ∈ (Z : Set ℂ)
      rw [hZ]
      exact reflect_mem hz'
    have hzreflect := hzunique (1 - star z) hreflect (by simp)
    have hzre := congrArg Complex.re hzreflect
    simp at hzre
    refine Finset.mem_filter.mpr ⟨hzZ, by linarith, ?_⟩
    exact (OMA.R_riemannZeta_simple_prop_one_hundred_R1.toNat_eq_one_iff _).1 hz1
  have hNs : Ns riemannZeta T (2 * T) = C.card := by
    unfold Ns
    rw [← hC, Set.ncard_coe_finset]
  change 2 * (h * (N riemannZeta T (2 * T) : ℝ)) - _ ≤ _
  rw [hN, hNs]
  exact (singleton_bound Z Complex.im m hmpos hh).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card incl) hh.le)

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1.H2 := by
  intro hlower hmoment k hk
  let ε : ℝ := 1 / (2 * ((k : ℝ) + 1))
  have hden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨a, ha, hmoment⟩ := hmoment ε hε
  have hgoal : ∀ᶠ T : ℝ in atTop,
      k * N riemannZeta T (2 * T) ≤ (k + 1) * Nd riemannZeta T (2 * T) := by
    filter_upwards [hlower, hmoment, eventually_gt_atTop (1 : ℝ)] with T hl hpair hT
    have hT₀ : 0 < T := by linarith
    let Z := (OMA.R_riemannZeta_simple_prop_one_hundred_R1.finite_window hT₀).toFinset
    have hZ : (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T) := Set.Finite.coe_toFinset _
    let L := Real.log T / (2 * Real.pi)
    let h := a / L
    have hL : 0 < L := div_pos (Real.log_pos hT) (by positivity)
    have hh : 0 < h := div_pos ha.1 hL
    have hp := hpair Z hZ
    have hs := window_critical_count hh hZ
    have hdiff : h * ((N riemannZeta T (2 * T) : ℝ) - (Ns riemannZeta T (2 * T) : ℝ)) ≤
        ε * a * T := by dsimp [h, L] at hs ⊢; linarith
    have hcancel : h * (T * L) = a * T := by
      dsimp [h]
      field_simp [hL.ne']
    have hrelative : (N riemannZeta T (2 * T) : ℝ) - (Ns riemannZeta T (2 * T) : ℝ) ≤
        (2 * ε) * (N riemannZeta T (2 * T) : ℝ) := by
      apply le_of_mul_le_mul_left _ hh
      calc
        _ ≤ ε * a * T := hdiff
        _ = (ε * h) * (T * L) := by rw [mul_assoc ε h, hcancel]; ring
        _ ≤ (ε * h) * (2 * (N riemannZeta T (2 * T) : ℝ)) :=
          mul_le_mul_of_nonneg_left hl (mul_nonneg hε.le hh.le)
        _ = _ := by ring
    have hone : ((k : ℝ) + 1) * (2 * ε) = 1 := by
      dsimp [ε]
      field_simp [hden.ne']
    have hratio := mul_le_mul_of_nonneg_left hrelative hden.le
    rw [← mul_assoc, hone, one_mul] at hratio
    have hNs (hT : 0 < T) : Ns riemannZeta T (2 * T) ≤ Nd riemannZeta T (2 * T) :=
      Set.ncard_le_ncard (by intro z hz; exact hz.1)
        (OMA.R_riemannZeta_simple_prop_one_hundred_R1.finite_window hT)
    have ht : (Ns riemannZeta T (2 * T) : ℝ) ≤ Nd riemannZeta T (2 * T) := by
      exact_mod_cast hNs hT₀
    have hreal : (k : ℝ) * N riemannZeta T (2 * T) ≤
        ((k : ℝ) + 1) * Nd riemannZeta T (2 * T) := by
      linarith [mul_le_mul_of_nonneg_left ht hden.le]
    exact_mod_cast hreal
  exact eventually_atTop.mp hgoal

end OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R2
