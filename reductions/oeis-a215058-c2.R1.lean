import OMAStatements.S_oeis_a215058_c2

/-!
# The Bateman-Horn coefficient for primes of the form 1 + b^128

Source: https://oeis.org/A215058
Credit: @winsid96

Lean proves the local root counts and bounds the total change in the
logarithmic integral by 1/2 after scaling by the degree. H1 is the
open prime-counting problem. Here is a computational argument for H2,
outside Lean, following the suggestion by @perturbedmuffin to use
Dirichlet L-values.

For characters modulo 256 put D1 = product of L(1,χ) for χ nonprincipal,
D2 = product of all L(2,χ), E = square of the product of L(2,ψ) over
distinct square characters ψ. With f the order of p modulo 256,

  B = E / (D1 D2^64) times the product over odd primes of F(p),
  F(p) = (1-128/p) (1-1/p)^(-128) (1-1/p^2)^(-8128)  if f = 1,
  F(p) = (1-1/p^(2f))^(-8192/f)                     otherwise.

Indeed the multiset of χ(p) has each f-th root 128/f times, and
squaring characters is four to one. At s = 1 the Euler products for
nonprincipal characters converge in prime order by Mertens' theorem
for progressions and Abel's theorem. For p > X >= 10^6 the absolute
logarithms of F(p) are bounded by 710000/p^3 and 4100/p^4 respectively,
by the log series. The first two coefficients cancel when f = 1.
Thus the log tail is bounded by
  710000 (1/X^3 + 1/(512 X^2)) + 4100/(3 X^3)
using spacing 256 in the first case.

To reproduce the L-products, sum (256k+a)^(-s) over k >= 0 for each
odd a in [1,255], subtracting (256k+256)^(-1) termwise at s = 1.
Use Euler-Maclaurin from k = 64 through B36, bounding each remainder
by the magnitude of its last correction. Denote the results by H(a).
Take polynomials with coefficients H(5^i) ± H(-5^i) for 0 <= i < 64,
reducing residues modulo 256. Multiply values at all 64th roots of
unity by repeated pairing P(x)P(-x) as a polynomial in x^2.
For D1 first replace the plus polynomial's value at 1 by 1 by adding
the same constant to all 64 coefficients. For E use only the plus
polynomial at the 32nd roots, then square. With outward rounding at
65 decimal places and X = 2^23 this gives
  3.10896458146 < B < 3.10896458159.
-/

namespace OMA.R_oeis_a215058_c2_R1

open Filter Topology

section

/-- The correction from using the exact polynomial in the logarithm is integrable. -/
lemma logGap {t : ℝ} (ht : 2 ≤ t) :
    128 * (1 / Real.log (1 + t ^ 128)) ≤ 1 / Real.log t ∧
    1 / Real.log t - 128 * (1 / Real.log (1 + t ^ 128)) ≤ 1 / t ^ 2 := by
  have ht' : 0 < t := by linarith
  have hp : 0 < t ^ 128 := by positivity
  have hl : 1 / 2 ≤ Real.log t := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) ht]
  have hpow : Real.log (t ^ 128) = 128 * Real.log t := by
    rw [Real.log_pow]
    norm_num
  have hlow : 128 * Real.log t ≤ Real.log (1 + t ^ 128) := by
    rw [← hpow]
    exact Real.log_le_log hp (by linarith)
  have hhigh : Real.log (1 + t ^ 128) - 128 * Real.log t ≤ 1 / t ^ 2 := by
    rw [← hpow, ← Real.log_div (by positivity) hp.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_div, div_self hp.ne', add_sub_cancel_right]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith : 1 ≤ t) (by decide))
  have ha : 0 < Real.log t := by linarith
  have hb : 0 < Real.log (1 + t ^ 128) := by linarith
  have hm : 1 ≤ Real.log t * Real.log (1 + t ^ 128) := by
    have := mul_le_mul hl (show 64 ≤ Real.log (1 + t ^ 128) by linarith)
      (by norm_num) ha.le
    linarith
  rw [← mul_div_assoc, mul_one]
  constructor
  · exact (div_le_div_iff₀ hb ha).2 (by linarith)
  · rw [div_sub_div _ _ ha.ne' hb.ne', one_mul, mul_comm (Real.log t) 128]
    exact (div_le_self (by linarith) hm).trans hhigh

end

section

/-- Uniform additive error, including the lower endpoint. -/
lemma compareIntegrals {x : ℝ} (hx : 2 ≤ x) :
    Real.log (x / 2) ≤ (∫ t in (2 : ℝ)..x, 1 / Real.log t) ∧
    128 * (∫ t in (2 : ℝ)..x, 1 / Real.log (1 + t ^ 128)) ≤
      (∫ t in (2 : ℝ)..x, 1 / Real.log t) ∧
    (∫ t in (2 : ℝ)..x, 1 / Real.log t) -
      128 * (∫ t in (2 : ℝ)..x, 1 / Real.log (1 + t ^ 128)) ≤ 1 / 2 := by
  have hpos : ∀ t ∈ Set.Icc (2 : ℝ) x, 0 < t :=
    fun t ht => lt_of_lt_of_le (by norm_num) ht.1
  have hi : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume 2 x := by
    refine ContinuousOn.intervalIntegrable_of_Icc hx
      (continuousOn_const.div (continuousOn_id.log (fun t ht => (hpos t ht).ne')) ?_)
    exact fun t ht => (Real.log_pos (lt_of_lt_of_le (by norm_num) ht.1)).ne'
  have hj : IntervalIntegrable (fun t : ℝ => 128 * (1 / Real.log (1 + t ^ 128)))
      MeasureTheory.volume 2 x := by
    refine ContinuousOn.intervalIntegrable_of_Icc hx (continuousOn_const.mul
      (continuousOn_const.div ((continuousOn_const.add (continuousOn_id.pow 128)).log ?_) ?_))
    · intro t ht
      have := hpos t ht
      change 1 + t ^ 128 ≠ 0
      positivity
    · intro t ht
      have := hpos t ht
      exact (Real.log_pos (lt_add_of_pos_right 1 (pow_pos this 128))).ne'
  have hk : IntervalIntegrable (fun t : ℝ => 1 / t ^ 2) MeasureTheory.volume 2 x :=
    ContinuousOn.intervalIntegrable_of_Icc hx (continuousOn_const.div
      (continuousOn_id.pow 2) (fun t ht => (pow_pos (hpos t ht) 2).ne'))
  rw [← intervalIntegral.integral_const_mul]
  refine ⟨?_, intervalIntegral.integral_mono_on hx hj hi (fun t ht => (logGap ht.1).1), ?_⟩
  · rw [← integral_one_div_of_pos (by norm_num) (hpos x ⟨hx, le_rfl⟩)]
    refine intervalIntegral.integral_mono_on hx
      (ContinuousOn.intervalIntegrable_of_Icc hx
        (continuousOn_const.div continuousOn_id (fun t ht => (hpos t ht).ne'))) hi ?_
    intro t ht
    exact one_div_le_one_div_of_le (Real.log_pos (lt_of_lt_of_le (by norm_num) ht.1))
      ((Real.log_le_sub_one_of_pos (hpos t ht)).trans (by linarith))
  · rw [← intervalIntegral.integral_sub hi hj]
    refine (intervalIntegral.integral_mono_on hx (hi.sub hj) hk
      (fun t ht => (logGap ht.1).2)).trans ?_
    have hz : (0 : ℝ) ∉ Set.uIcc 2 x := by
      rw [Set.uIcc_of_le hx]
      exact fun h => lt_irrefl _ (hpos 0 h)
    have hval : (∫ t in (2 : ℝ)..x, 1 / t ^ 2) = 1 / 2 - 1 / x := by
      have h := integral_zpow (n := -2) (Or.inr ⟨by decide, hz⟩)
      norm_num [zpow_neg, one_div] at h ⊢
      linarith
    rw [hval]
    exact sub_le_self _ (by have := hpos x ⟨hx, le_rfl⟩; positivity)

end

section

/-- The logarithmic integral goes to infinity. -/
lemma grows :
    Tendsto (fun x : ℝ => (∫ t in (2 : ℝ)..x, 1 / Real.log t)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  exact (compareIntegrals hx).1

/-- The logarithmic integral and the Bateman-Horn integral differ by a factor
tending to the degree of the polynomial. -/
lemma integralRatio :
    Tendsto (fun x : ℝ => (∫ t in (2 : ℝ)..x, 1 / Real.log (1 + t ^ 128)) /
      (∫ t in (2 : ℝ)..x, 1 / Real.log t)) atTop (𝓝 (1 / 128)) := by
  have hlo := (tendsto_const_nhds (x := (1 : ℝ))).sub (grows.const_div_atTop (1 / 2))
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo.div_const 128)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ), grows.eventually (eventually_gt_atTop 0)]
      with x hx hl
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 128), div_mul_eq_mul_div,
      sub_le_iff_le_add, ← add_div, le_div_iff₀ hl]
    linarith [(compareIntegrals hx).2.2]
  · filter_upwards [eventually_ge_atTop (2 : ℝ), grows.eventually (eventually_gt_atTop 0)]
      with x hx hl
    exact (div_le_div_iff₀ hl (by norm_num : (0 : ℝ) < 128)).2
      (by linarith [(compareIntegrals hx).2.1])

end

section

/-- At odd primes the roots are exactly the units of order 256. -/
lemma rootIff {p : ℕ} [Fact p.Prime] (hp : 2 < p) (u : (ZMod p)ˣ) :
    1 + (u : ZMod p) ^ 128 = 0 ↔ orderOf u = 256 := by
  have : Fact (2 < p) := ⟨hp⟩
  have lift (k : ℕ) : u ^ k = 1 ↔ (u : ZMod p) ^ k = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_one (α := ZMod p)]
    exact Units.val_injective.eq_iff.symm
  have sq : (u : ZMod p) ^ 256 = ((u : ZMod p) ^ 128) ^ 2 := pow_mul _ 128 2
  rw [add_comm, ← eq_neg_iff_add_eq_zero]
  constructor
  · intro h
    apply orderOf_eq_prime_pow (p := 2) (n := 7)
    · change u ^ 128 ≠ 1
      rw [Ne, lift, h]
      exact ZMod.neg_one_ne_one
    · change u ^ 256 = 1
      rw [lift, sq, h]
      norm_num
  · intro h
    have hsq := (lift 256).mp (orderOf_dvd_iff_pow_eq_one.mp (by rw [h]))
    rw [sq, sq_eq_one_iff] at hsq
    refine hsq.resolve_left fun he => ?_
    have hdiv := orderOf_dvd_iff_pow_eq_one.mpr ((lift 128).mpr he)
    rw [h] at hdiv
    exact (by decide : ¬256 ∣ 128) hdiv

/-- Local root counts in the Bateman-Horn product. -/
lemma rootCount {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    Nat.card {u : (ZMod p)ˣ // 1 + (u : ZMod p) ^ 128 = 0} =
      if p % 256 = 1 then 128 else 0 := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight (rootIff hp)),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hd : 256 ∣ Fintype.card (ZMod p)ˣ ↔ p % 256 = 1 := by
    rw [ZMod.card_units, Nat.dvd_iff_mod_eq_zero]
    omega
  split
  · rename_i h
    rw [IsCyclic.card_orderOf_eq_totient (hd.mpr h)]
    change Nat.totient (2 ^ 8) = 128
    rw [Nat.totient_prime_pow Nat.prime_two (by decide)]
    norm_num
  · rename_i h
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_of_forall_notMem fun u hu =>
      h (hd.mp ((Finset.mem_filter.mp hu).2 ▸ orderOf_dvd_card (x := u)))

end

open OMA.S_oeis_a215058_c2

/-- Bateman-Horn for the polynomial along powers of ten. The constant term is
one, so all roots are units. The local factor at two is one. -/
def H1 : Prop :=
  ∀ B : ℝ, 0 < B →
    Tendsto (fun n : ℕ => ∏ p ∈ (Finset.Icc 3 n).filter Nat.Prime,
      ((p : ℝ) - (Nat.card {u : (ZMod p)ˣ // 1 + (u : ZMod p) ^ 128 = 0} : ℝ)) /
        (p - 1)) atTop (𝓝 B) →
    Tendsto (fun n : ℕ => (a n : ℝ) /
      (∫ t in (2 : ℝ)..(10 : ℝ) ^ n, 1 / Real.log (1 + t ^ 128))) atTop (𝓝 B)

/-- Convergence and numerical enclosure of an explicit product over two
kinds of primes. No polynomial prime counts occur in this hypothesis. -/
def H2 : Prop :=
  ∃ B : ℝ, 3108964 / 10 ^ 6 ≤ B ∧ B ≤ 3108965 / 10 ^ 6 ∧
    Tendsto (fun n : ℕ => ∏ p ∈ (Finset.Icc 3 n).filter Nat.Prime,
      ((p : ℝ) - (if p % 256 = 1 then 128 else 0)) / (p - 1)) atTop (𝓝 B)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a215058_c2.main := by
  rintro bh ⟨B, blo, bhi, hprod⟩
  have hcount := bh B (by linarith) (by
    refine hprod.congr' (Eventually.of_forall fun n => ?_)
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hmem, hprime⟩ := Finset.mem_filter.mp hp
    have : Fact p.Prime := ⟨hprime⟩
    have hp3 := (Finset.mem_Icc.mp hmem).1
    rw [rootCount (p := p) (by omega), apply_ite Nat.cast]
    norm_num)
  refine ⟨B * (1 / 128), abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 10)
  refine (hcount.mul (integralRatio.comp hpow)).congr' ?_
  filter_upwards [hpow.eventually (eventually_ge_atTop 2),
    (grows.comp hpow).eventually (eventually_gt_atTop 1)] with n hn hl
  have hcomp := (compareIntegrals hn).2.2
  have hne : (∫ t in (2 : ℝ)..(10 : ℝ) ^ n, 1 / Real.log (1 + t ^ 128)) ≠ 0 := by
    dsimp only [Function.comp_apply] at hl
    linarith
  dsimp only [Function.comp_apply, li]
  rw [← mul_div_assoc, div_mul_cancel₀ _ hne]

end OMA.R_oeis_a215058_c2_R1
