import OMAReductions.R_mo_121104_R2
import Mathlib

-- Problem: Soluble affine twists of an irreducible polynomial, MO 121104
-- Source: https://mathoverflow.net/questions/121104 (Vesselin Dimitrov's explicit variant)
-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- The height input follows the Belyi argument of Langevin and Elkies.
-- The rational Belyi construction adapts constantterm/gln (Apache-2.0).
-- The elementary crossing form of abc follows OpenAI, Apache-2.0,
-- https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI
-- via @laurilehtinen and @ddanila in ABC.abc.variants.lt_constant_mul.R3.

/- For an odd-degree form use the height bound proved below, including the
extra linear factor at infinity. It bounds the height of a rational point
on a squarefree twist d by a constant times d^(1/2+epsilon) in degree five.
The last step uses an elementary estimate for integers with a divisor
near the square root to recover a strict density saving there. In even
degree a local obstruction at primes without a root suffices. -/

/-
Adapted from constantterm/gln, commit 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache-2.0), in ForMathlib/NumberTheory/
  NumberField/IdealCount.lean
  NumberField/Primes.lean
  LSeries/EulerProductMonomials.lean
  ClassFieldTheory/RayLSeries/EulerProduct.lean
  ClassFieldTheory/Density/Basic.lean
The ideal count also follows Mathlib/NumberTheory/NumberField/DedekindZeta.lean
Copyright (c) 2025 Xavier Roblot. All rights reserved. Released under Apache-2.0.
Here we use real logarithms and sieve the ideal sum directly by finite sets of primes.
-/

namespace GLNTwists
open NumberField IsDedekindDomain Filter Topology

/-- The Dirichlet series for the ideal counts converges to the right of 1. -/
lemma nr_ideal_count_summable (K : Type) [Field K] [NumberField K] (s : ℝ) (hs : 1 < s) :
    LSeriesSummable (fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s := by
  classical
  let a (n : ℕ) := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}
  have hlim : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (a k : ℝ)) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum, a]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (a k : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
      (a := dedekindZeta_residue K) (by simpa using hlim)
  simpa [a] using LSeriesSummable_of_sum_norm_bigO_and_nonneg hO (fun n => Nat.cast_nonneg _)
    zero_le_one (s := (s : ℂ)) (by simpa using hs)

/-- Group the ideal sum by absolute norm. The zero ideal contributes zero. -/
lemma nr_ideal_sum (K : Type) [Field K] [NumberField K] (s : ℝ) (hs : 1 < s) :
    HasSum (fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s)) (dedekindZeta K s).re := by
  classical
  let a (n : ℕ) := (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)
  let F (I : Ideal (𝓞 K)) := (Ideal.absNorm I : ℝ) ^ (-s)
  let e := Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) => Ideal.absNorm I)
  have hfin (n : ℕ) : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
  have hfib (n : ℕ) : (∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, F I.1) =
      (LSeries.term a s n).re := by
    let _ := Fintype.ofFinite {I : Ideal (𝓞 K) // Ideal.absNorm I = n}
    rw [tsum_fintype, Finset.sum_congr rfl (g := fun _ => (n : ℝ) ^ (-s))
      fun I _ => by simp [F, I.2], Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (by linarith : -s ≠ 0)]
    · unfold a
      rw [LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow n.cast_nonneg, ← Complex.ofReal_div, Complex.ofReal_re,
        Real.rpow_neg n.cast_nonneg, div_eq_mul_inv]
  have hreal : HasSum (fun n => (LSeries.term a s n).re) (dedekindZeta K s).re :=
    Complex.reCLM.hasSum (nr_ideal_count_summable K s hs).hasSum
  have hS : Summable (F ∘ e) := by
    refine (summable_sigma_of_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _).2
      ⟨fun n => Summable.of_finite, ?_⟩
    exact hreal.summable.congr fun n => (hfib n).symm
  refine e.hasSum_iff.mp ?_
  change HasSum (F ∘ e) _
  have heq : (∑' b, (F ∘ e) b) = (dedekindZeta K s).re :=
    (hS.tsum_sigma' (fun n => Summable.of_finite)).trans ((tsum_congr hfib).trans hreal.tsum_eq)
  rw [← heq]
  exact hS.hasSum

section Sieve
variable {R : Type} [CommRing R] [IsDedekindDomain R]

/-- Removing multiples of each prime in a finite set gives the corresponding Euler factors. -/
lemma nr_sieve_finite (f : Ideal R → ℝ) (hf : Summable f)
    (hm : ∀ I J, f (I * J) = f I * f J) (S : Finset (HeightOneSpectrum R)) :
    (∑' I, {I : Ideal R | ∀ v ∈ S, ¬ v.asIdeal ∣ I}.indicator f I) =
      (∏ v ∈ S, (1 - f v.asIdeal)) * ∑' I, f I := by
  classical
  let A (T : Finset (HeightOneSpectrum R)) : Set (Ideal R) := {I | ∀ v ∈ T, ¬ v.asIdeal ∣ I}
  change (∑' I, (A S).indicator f I) = _
  induction S using Finset.induction with
  | empty => simp [A]
  | insert v S hv ih =>
    have hsub : Function.support (fun I =>
        (A S).indicator f I - (A (insert v S)).indicator f I) ⊆ Set.range (v.asIdeal * ·) := by
      intro I hI
      by_cases h : v.asIdeal ∣ I
      · obtain ⟨J, rfl⟩ := h
        exact ⟨J, rfl⟩
      · have he : I ∈ A (insert v S) ↔ I ∈ A S := by simp [A, h]
        exfalso
        apply hI
        by_cases hmem : I ∈ A S <;> simp [Set.indicator, he, hmem]
    have hmul (I : Ideal R) : v.asIdeal * I ∈ A S ↔ I ∈ A S := by
      constructor
      · exact fun h w hw hd => h w hw (hd.mul_left _)
      · intro h w hw hd
        rcases w.prime.dvd_mul.mp hd with h' | h'
        · have hwv := HeightOneSpectrum.ext ((prime_dvd_prime_iff_eq w.prime v.prime).mp h')
          exact hv (hwv ▸ hw)
        · exact h w hw h'
    have hdiff : (∑' I, (A S).indicator f I) - (∑' I, (A (insert v S)).indicator f I) =
        f v.asIdeal * ∑' I, (A S).indicator f I := by
      rw [← (hf.indicator _).tsum_sub (hf.indicator _),
        ← (mul_right_injective₀ v.prime.ne_zero).tsum_eq hsub, ← tsum_mul_left]
      refine tsum_congr fun I => ?_
      have hout : v.asIdeal * I ∉ A (insert v S) :=
        fun h => h v (Finset.mem_insert_self ..) (dvd_mul_right _ _)
      rw [Set.indicator_of_notMem hout, sub_zero]
      simp only [Set.indicator, hmul I, hm, mul_ite, mul_zero]
    rw [Finset.prod_insert hv, mul_assoc, ← ih, sub_mul, one_mul]
    rw [← hdiff, sub_sub_cancel]

/-- In the limit, the unit ideal is the only ideal left in the sieve. -/
lemma nr_sieve_limit (hR : ¬IsField R) (f : Ideal R → ℝ) (hf : Summable f)
    (h1 : f 1 = 1) (hm : ∀ I J, f (I * J) = f I * f J) :
    Tendsto (fun S : Finset (HeightOneSpectrum R) =>
      (∏ v ∈ S, (1 - f v.asIdeal)) * ∑' I, f I) atTop (𝓝 1) := by
  classical
  let A (S : Finset (HeightOneSpectrum R)) : Set (Ideal R) := {I | ∀ v ∈ S, ¬ v.asIdeal ∣ I}
  have ht (I : Ideal R) : Tendsto (fun S => (A S).indicator f I) atTop
      (𝓝 (if I = 1 then f I else 0)) := by
    refine tendsto_const_nhds.congr' ?_
    by_cases hI : I = 1
    · subst I
      exact Eventually.of_forall fun S => by
        dsimp only
        rw [if_pos rfl, Set.indicator_of_mem (show (1 : Ideal R) ∈ A S from
          fun v _ => v.prime.not_dvd_one)]
    · obtain ⟨v, hv⟩ := (HeightOneSpectrum.ideal_ne_top_iff_exists hR I).mp
        (by rwa [← Ideal.one_eq_top])
      filter_upwards [eventually_ge_atTop ({v} : Finset (HeightOneSpectrum R))] with S hS
      have hnot : I ∉ A S := fun h =>
        h v (Finset.singleton_subset_iff.mp hS) (Ideal.dvd_iff_le.mpr hv)
      rw [if_neg hI, Set.indicator_of_notMem hnot]
  have ht' := tendsto_tsum_of_dominated_convergence (f := fun S => (A S).indicator f)
    (g := fun I => if I = 1 then f I else 0) hf.norm ht
    (Eventually.of_forall fun S I => norm_indicator_le_norm_self _ _)
  rw [tsum_ite_eq, h1] at ht'
  exact ht'.congr fun S => nr_sieve_finite f hf hm S

/-- The logarithm of the ideal sum is the sum of the negative logarithms of the Euler factors. -/
lemma nr_log_euler (hR : ¬IsField R) (f : Ideal R → ℝ) (hf : Summable f)
    (h1 : f 1 = 1) (hm : ∀ I J, f (I * J) = f I * f J)
    (hlt : ∀ v : HeightOneSpectrum R, f v.asIdeal < 1) :
    HasSum (fun v : HeightOneSpectrum R => -Real.log (1 - f v.asIdeal))
      (Real.log (∑' I, f I)) := by
  have hp : Summable (fun v : HeightOneSpectrum R => f v.asIdeal) :=
    hf.comp_injective HeightOneSpectrum.asIdeal_injective
  have hl : Summable (fun v : HeightOneSpectrum R => Real.log (1 - f v.asIdeal)) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hp.neg
  have he : Tendsto (fun S : Finset (HeightOneSpectrum R) => ∏ v ∈ S, (1 - f v.asIdeal))
      atTop (𝓝 (Real.exp (∑' v : HeightOneSpectrum R, Real.log (1 - f v.asIdeal)))) :=
    Real.hasProd_of_hasSum_log (fun v => sub_pos.mpr (hlt v)) hl.hasSum
  have hmul := tendsto_nhds_unique (he.mul_const (∑' I, f I)) (nr_sieve_limit hR f hf h1 hm)
  rw [← (mul_eq_one_iff_inv_eq₀ (Real.exp_pos _).ne').mp hmul, Real.log_inv, Real.log_exp]
  exact hl.hasSum.neg

end Sieve

/-- An elementary uniform bound on the quadratic remainder in each logarithm. -/
lemma nr_log_error {x : ℝ} (hx : x ≤ 1 / 2) :
    ‖x - -Real.log (1 - x)‖ ≤ 2 * x ^ 2 := by
  have h : 0 < 1 - x := sub_pos.mpr (hx.trans_lt one_half_lt_one)
  rw [Real.norm_eq_abs, sub_neg_eq_add, abs_of_nonpos (by
    linarith only [Real.log_le_sub_one_of_pos h] : x + Real.log (1 - x) ≤ 0)]
  calc
    _ ≤ (1 - x)⁻¹ - 1 - x := by linarith only [Real.one_sub_inv_le_log_of_pos h]
    _ = x ^ 2 / (1 - x) := by field_simp; ring
    _ ≤ 2 * x ^ 2 := by
      rw [div_le_iff₀ h]
      linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]

/-- The sum of the quadratic errors is bounded independently of the exponent above 1. -/
lemma nr_prime_sum_log_zeta (K : Type) [Field K] [NumberField K] (s : ℝ) (hs : 1 < s) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) ∧
    |(∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) -
      Real.log (dedekindZeta K s).re| ≤
      2 * ∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
  let f (I : Ideal (𝓞 K)) := (Ideal.absNorm I : ℝ) ^ (-s)
  have hf : HasSum f (dedekindZeta K s).re := nr_ideal_sum K s hs
  have hp : Summable (fun v : HeightOneSpectrum (𝓞 K) => f v.asIdeal) :=
    hf.summable.comp_injective HeightOneSpectrum.asIdeal_injective
  have hp2 : Summable (fun v : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ))) :=
    (nr_ideal_sum K 2 one_lt_two).summable.comp_injective HeightOneSpectrum.asIdeal_injective
  have hN (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ (Ideal.absNorm v.asIdeal : ℝ) :=
    Nat.ofNat_le_cast.mpr (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have hhalf (v : HeightOneSpectrum (𝓞 K)) : f v.asIdeal ≤ 1 / 2 := by
    calc
      _ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_two.trans (hN v)) (neg_le_neg hs.le)
      _ = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos (hN v)
  have hm (I J : Ideal (𝓞 K)) : f (I * J) = f I * f J := by
    simp only [f, map_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have hl := nr_log_euler (RingOfIntegers.not_isField K) f hf.summable (by simp [f]) hm
    (fun v => (hhalf v).trans_lt one_half_lt_one)
  rw [hf.tsum_eq] at hl
  refine ⟨hp, ?_⟩
  change |(∑' v : HeightOneSpectrum (𝓞 K), f v.asIdeal) - _| ≤ _
  rw [← hl.tsum_eq, ← hp.tsum_sub hl.summable, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (hp2.hasSum.mul_left 2) fun v => (nr_log_error (hhalf v)).trans ?_
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  unfold f
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  apply Real.rpow_le_rpow_of_exponent_le (one_le_two.trans (hN v))
  push_cast
  linarith only [hs]

/-- Near 1 from the right, the prime-ideal sum differs from the logarithmic pole by
a bounded quantity. -/
lemma nr_prime_asymp (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      Summable (fun v : HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) ∧
      |(∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) -
        Real.log (1 / (s - 1))| ≤ C := by
  have hres : Tendsto (fun s : ℝ => (s - 1) * (dedekindZeta K s).re) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K)) := by
    simpa only [Function.comp_def, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.one_re, Complex.sub_im, Complex.ofReal_im, Complex.one_im, sub_zero, zero_mul]
      using (Complex.continuous_re.tendsto _).comp (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  have hne := dedekindZeta_residue_ne_zero K
  have hl := (Real.continuousAt_log hne).tendsto.comp hres
  refine ⟨2 * (∑' v : HeightOneSpectrum (𝓞 K),
    (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ))) + (|Real.log (dedekindZeta_residue K)| + 1), ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, hres.eventually_ne hne,
    hl.abs.eventually (eventually_le_nhds (lt_add_one _))] with s (hs : 1 < s) hn hb
  obtain ⟨hp, he⟩ := nr_prime_sum_log_zeta K s hs
  refine ⟨hp, (abs_sub_le _ (Real.log (dedekindZeta K s).re) _).trans (add_le_add he ?_)⟩
  have hz : (dedekindZeta K s).re ≠ 0 := fun e => hn (by simp [e])
  rw [Function.comp_apply, Real.log_mul (sub_pos.mpr hs).ne' hz] at hb
  rw [one_div, Real.log_inv, sub_neg_eq_add, add_comm]
  exact hb

end GLNTwists

/-
The prime-ideal comparison below adapts parts of constantterm/gln, commit
9924a353b78b2920c20fdf585ae0e302d6206451 (Apache-2.0), in ForMathlib/NumberTheory/
  NumberField/PrimesAbove.lean (card_under_eq_le_finrank)
  ClassFieldTheory/Density/PrimeSums.lean (grouping by the underlying prime)
  ClassFieldTheory/Density/Defs.lean (tendsto_logPole)
We use only the simple-pole argument and compare the series for ℚ, a root
field, and its normal closure. The comparison avoids the general Chebotarev theorem.
-/

namespace GLNTwists
open Polynomial NumberField IsDedekindDomain Filter Topology
open scoped nonZeroDivisors

section
variable (K : Type) [Field K]

lemma nr_under_prime (v : HeightOneSpectrum (𝓞 K)) :
    (Ideal.absNorm (v.asIdeal.under ℤ)).Prime := by
  have : NeZero v.asIdeal := ⟨v.ne_bot⟩
  exact Nat.absNorm_under_prime v.asIdeal

variable [NumberField K]

lemma nr_card (p : ℕ) :
    Finite {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm (v.asIdeal.under ℤ) = p} ∧
    Nat.card {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm (v.asIdeal.under ℤ) = p}
      ≤ Module.finrank ℚ K := by
  let T := {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm (v.asIdeal.under ℤ) = p}
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    let P : Ideal ℤ := Ideal.span {(p : ℤ)}
    have : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
    let S := P.primesOver (𝓞 K)
    have hf : S.Finite := IsDedekindDomain.primesOver_finite P (𝓞 K)
    let _ := hf.fintype
    let g : T → S := fun v => ⟨v.val.asIdeal, v.val.isPrime, ⟨by
      change Ideal.span {(p : ℤ)} = v.val.asIdeal.under ℤ
      exact (congrArg (fun n : ℕ => Ideal.span {(n : ℤ)}) v.property.symm).trans
        (Int.ideal_span_absNorm_eq_self _)⟩⟩
    have hg : Function.Injective g := fun _ _ h =>
      Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h))
    refine ⟨Finite.of_injective g hg, (Nat.card_le_card_of_injective g hg).trans ?_⟩
    rw [← RingOfIntegers.rank, ← Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K)]
    calc Nat.card S = ∑ _q : S, (1 : ℕ) := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := Finset.sum_le_sum fun q _ => by
        have := q.property.1
        exact Nat.mul_pos (q.val.ramificationIdx_pos ℤ) (q.val.inertiaDeg_pos ℤ)
  · have : IsEmpty T := ⟨fun v => hp (v.property ▸ nr_under_prime K v.val)⟩
    exact ⟨inferInstanceAs (Finite T), by change Nat.card T ≤ _; simp⟩

lemma nr_norm_eq_power (p : ℕ)
    (v : {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm (v.asIdeal.under ℤ) = p}) :
    ∃ n : ℕ, 0 < n ∧ Ideal.absNorm v.val.asIdeal = p ^ n := by
  have : v.val.asIdeal.LiesOver (v.val.asIdeal.under ℤ) := ⟨rfl⟩
  refine ⟨_, v.val.asIdeal.inertiaDeg_pos ℤ, ?_⟩
  simpa only [v.property] using
    (Ideal.absNorm_pow_inertiaDeg (v.val.asIdeal.under ℤ) v.val.asIdeal).symm

lemma nr_sum_upper (p : ℕ) (s b : ℝ) (hb : 0 ≤ b)
    (h : ∀ v : {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm (v.asIdeal.under ℤ) = p},
      (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-s) ≤ b) :
    (∑' v : {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm (v.asIdeal.under ℤ) = p},
      (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-s)) ≤ Module.finrank ℚ K * b := by
  have := (nr_card K p).1
  let T := {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm (v.asIdeal.under ℤ) = p}
  let := Fintype.ofFinite T
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (fun v _ => h v)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (nr_card K p).2) hb

lemma nr_sum_le (p : ℕ) (hp : p.Prime) (s : ℝ) (hs : 1 < s) :
    (∑' v : {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm (v.asIdeal.under ℤ) = p},
      (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-s))
      ≤ Module.finrank ℚ K * (p : ℝ) ^ (-s) := by
  refine nr_sum_upper K p s _ (by positivity) fun v => ?_
  obtain ⟨n, hn, he⟩ := nr_norm_eq_power K p v
  rw [he]
  refine Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hp.pos) ?_ (by linarith)
  exact Nat.cast_le.mpr (Nat.le_self_pow (by omega) _)

lemma nr_sum_le_sq (p : ℕ) (hp : p.Prime) (s : ℝ) (hs : 1 < s)
    (hnone : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≠ p) :
    (∑' v : {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm (v.asIdeal.under ℤ) = p},
      (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-s))
      ≤ Module.finrank ℚ K * (p : ℝ) ^ (-(2 : ℝ)) := by
  refine nr_sum_upper K p s _ (by positivity) fun v => ?_
  obtain ⟨n, hn, he⟩ := nr_norm_eq_power K p v
  have hn' : n ≠ 1 := fun h => hnone v.val (by rw [he, h, pow_one])
  rw [he, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
  refine Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp.one_lt.le) ?_
  have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  nlinarith

end

section
variable {K : Type} [Field K] {p : ℕ}

lemma nr_ker_inj (hp : p.Prime) (φ ψ : 𝓞 K →+* ZMod p)
    (he : RingHom.ker φ = RingHom.ker ψ) : φ = ψ := by
  have : Fact p.Prime := ⟨hp⟩
  ext x
  have hx : x - ((φ x).val : 𝓞 K) ∈ RingHom.ker ψ := by
    rw [← he, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] at hx
  exact hx.symm

variable [NumberField K]

lemma nr_norm_ker (hp : p.Prime) (φ : 𝓞 K →+* ZMod p) :
    Ideal.absNorm (RingHom.ker φ) = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hφ : Function.Surjective φ := fun x =>
    ⟨(x.val : 𝓞 K), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective hφ).toEquiv, Nat.card_zmod]

lemma nr_ideal_of_hom (hp : p.Prime) (φ : 𝓞 K →+* ZMod p) :
    ∃ v : {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm (v.asIdeal.under ℤ) = p},
      v.val.asIdeal = RingHom.ker φ ∧ Ideal.absNorm v.val.asIdeal = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hφ := nr_norm_ker hp φ
  let v : HeightOneSpectrum (𝓞 K) := ⟨RingHom.ker φ, RingHom.ker_isPrime φ,
    Ideal.absNorm_eq_zero_iff.not.mp (by rw [hφ]; exact hp.ne_zero)⟩
  refine ⟨⟨v, (Nat.prime_dvd_prime_iff_eq (nr_under_prime K v) hp).mp ?_⟩, rfl, hφ⟩
  exact (Int.absNorm_under_dvd_absNorm _).trans hφ.dvd

lemma nr_hom_of_norm (hp : p.Prime) (v : HeightOneSpectrum (𝓞 K))
    (h : Ideal.absNorm v.asIdeal = p) : Nonempty (𝓞 K →+* ZMod p) := by
  let _ := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at h
  exact ⟨(ZMod.ringEquivOfPrime _ hp h).symm.toRingHom.comp (Ideal.Quotient.mk _)⟩

lemma nr_sum_one (hp : p.Prime) (s : ℝ) (φ : 𝓞 K →+* ZMod p) :
    (p : ℝ) ^ (-s) ≤
    ∑' v : {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm (v.asIdeal.under ℤ) = p},
      (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-s) := by
  obtain ⟨v, -, hv⟩ := nr_ideal_of_hom hp φ
  have := (nr_card K p).1
  have hS : Summable (fun v : {v : HeightOneSpectrum (𝓞 K) //
    Ideal.absNorm (v.asIdeal.under ℤ) = p} => (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-s)) := Summable.of_finite
  have h := hS.sum_le_tsum {v} (fun _ _ => by positivity)
  simpa only [Finset.sum_singleton, hv] using h

lemma nr_sum_two (hp : p.Prime) (s : ℝ) (φ ψ : 𝓞 K →+* ZMod p) (hne : φ ≠ ψ) :
    2 * (p : ℝ) ^ (-s) ≤
    ∑' v : {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm (v.asIdeal.under ℤ) = p},
      (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-s) := by
  classical
  obtain ⟨v, hkv, hv⟩ := nr_ideal_of_hom hp φ
  obtain ⟨w, hkw, hw⟩ := nr_ideal_of_hom hp ψ
  have hne' : v ≠ w := fun h => hne (nr_ker_inj hp φ ψ (hkv.symm.trans (h ▸ hkw)))
  have := (nr_card K p).1
  have hS : Summable (fun v : {v : HeightOneSpectrum (𝓞 K) //
    Ideal.absNorm (v.asIdeal.under ℤ) = p} => (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-s)) := Summable.of_finite
  have h := hS.sum_le_tsum {v, w} (fun _ _ => by positivity)
  simpa only [Finset.sum_pair hne', hv, hw, two_mul] using h

end

/-- Group the prime ideal series by the rational prime below each ideal. -/
lemma nr_group (K : Type) [Field K] [NumberField K] (s : ℝ)
    (h : Summable (fun v : HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))) :
    Summable (fun p : ℕ => ∑' v : {v : HeightOneSpectrum (𝓞 K) //
      Ideal.absNorm (v.asIdeal.under ℤ) = p}, (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-s)) ∧
      (∑' p : ℕ, ∑' v : {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm (v.asIdeal.under ℤ) = p},
        (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-s)) =
      ∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := by
  let e := Equiv.sigmaFiberEquiv fun v : HeightOneSpectrum (𝓞 K) =>
    Ideal.absNorm (v.asIdeal.under ℤ)
  let f := fun v : HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)
  have h' : Summable (f ∘ e) := e.summable_iff.mpr h
  have hs := (summable_sigma_of_nonneg (f := f ∘ e)
    (fun x => Real.rpow_nonneg (Nat.cast_nonneg _) _)).mp h'
  exact ⟨hs.2, (h'.tsum_sigma' hs.1).symm.trans (e.tsum_eq f)⟩

/-- The normal closure contains two different embeddings of a nontrivial number field. -/
lemma nr_two_embeddings (K : Type) [Field K] [NumberField K] (hK : 1 < Module.finrank ℚ K) :
    ∃ σ τ : K →ₐ[ℚ] IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ), σ ≠ τ := by
  rw [← AlgHom.card ℚ K (AlgebraicClosure ℚ)] at hK
  obtain ⟨σ, τ, h⟩ := Fintype.exists_pair_of_one_lt_card hK
  let e := (normalClosure.algHomEquiv ℚ K (AlgebraicClosure ℚ)).symm
  exact ⟨e σ, e τ, fun he => h (e.injective he)⟩

/-- A nonzero difference of algebraic integers stays nonzero in every residue field
of sufficiently large prime cardinality. -/
lemma nr_two_maps {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (σ τ : K →ₐ[ℚ] L) (hστ : σ ≠ τ) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → (𝓞 L →+* ZMod p) →
      ∃ φ ψ : 𝓞 K →+* ZMod p, φ ≠ ψ := by
  let f := RingOfIntegers.mapRingHom σ.toRingHom
  let g := RingOfIntegers.mapRingHom τ.toRingHom
  have hfg : ∃ x : 𝓞 K, f x ≠ g x := by
    by_contra! h
    apply hστ
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 K))
    exact RingHom.ext fun x => congrArg (algebraMap (𝓞 L) L) (h x)
  obtain ⟨x, hx⟩ := hfg
  let I : Ideal (𝓞 L) := Ideal.span {f x - g x}
  have hI : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
    (by simpa only [I, Ideal.span_singleton_eq_bot, sub_eq_zero] using hx))
  refine ⟨Ideal.absNorm I, fun p hp hB ρ => ⟨ρ.comp f, ρ.comp g, ?_⟩⟩
  intro h
  have hsub : I ≤ RingHom.ker ρ := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact DFunLike.congr_fun h x
  have hd := Ideal.absNorm_dvd_absNorm_of_le hsub
  rw [nr_norm_ker hp ρ] at hd
  exact (Nat.le_of_dvd hI hd).not_gt hB

section
variable {K : Type} [Field K] [NumberField K]

/-- An integral primitive element has nonzero exponent. Clear the denominators of
the finitely many polynomials expressing an integral basis in terms of it. -/
lemma nr_exponent (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    RingOfIntegers.exponent θ ≠ 0 := by
  classical
  have hc (y : 𝓞 K) : ∃ n : ℤ, n ≠ 0 ∧ n • y ∈ Algebra.adjoin ℤ {θ} := by
    obtain ⟨q, hq⟩ := Algebra.adjoin_mem_exists_aeval ℚ (θ : K)
      (a := (y : K)) (by rw [hθ]; trivial)
    obtain ⟨n, hn, hq'⟩ := IsLocalization.integerNormalization_spec ℤ⁰ q
    refine ⟨n, nonZeroDivisors.ne_zero hn, ?_⟩
    have he : aeval θ (IsLocalization.integerNormalization ℤ⁰ q) = n • y := by
      apply RingOfIntegers.ext
      rw [RingOfIntegers.coe_eq_algebraMap, ← aeval_algebraMap_apply,
        ← aeval_map_algebraMap ℚ, hq', AlgHom.map_smul_of_tower, hq]
      simp only [RingOfIntegers.coe_eq_algebraMap, map_zsmul]
    rw [← he]
    exact aeval_mem_adjoin_singleton ℤ θ
  let b := RingOfIntegers.basis K
  choose n hn hmem using fun i => hc (b i)
  let N := ∏ i, n i
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hn i
  have hNmem : N ∈ (conductor ℤ θ).under ℤ := by
    rw [Ideal.mem_under, mem_conductor_iff]
    intro y
    rw [← Algebra.smul_def, ← b.sum_repr y, Finset.smul_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [smul_comm N]
    refine Subalgebra.smul_mem _ ?_ _
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    rw [show N = n i * m from hm, mul_comm, mul_smul]
    exact Subalgebra.smul_mem _ (hmem i) _
  rw [RingOfIntegers.exponent, Ne, Ideal.absNorm_eq_zero_iff]
  exact fun h => hN (Ideal.mem_bot.mp (h ▸ hNmem))

/-- A root of the minimal polynomial modulo a prime outside the conductor
gives an evaluation homomorphism on the full ring of integers. -/
lemma nr_hom_of_minpoly (θ : 𝓞 K) (p : ℕ) (hp : p.Prime)
    (he : ¬p ∣ RingOfIntegers.exponent θ) (y : ℤ) (hy : (p : ℤ) ∣ (minpoly ℤ θ).eval y) :
    Nonempty (𝓞 K →+* ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  let r := Int.castRingHom (ZMod p)
  let g := (minpoly ℤ θ).map r
  let J := Ideal.span ({g} : Set (ZMod p)[X])
  let φ := evalRingHom (r y)
  have hj : J ≤ RingHom.ker φ := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change eval (r y) ((minpoly ℤ θ).map r) = 0
    rw [eval_map, eval₂_at_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hy
  let φ' := Ideal.Quotient.lift J φ (fun _ ha => RingHom.mem_ker.mp (hj ha))
  let e := RingOfIntegers.ZModXQuotSpanEquivQuotSpan he
  exact ⟨φ'.comp (e.symm.toRingHom.comp (Ideal.Quotient.mk _))⟩

end

/-- A root of an irreducible polynomial modulo a large prime yields a degree-one
prime of the root field. Multiplication by the leading coefficient provides an
integral generator even when the original polynomial is not monic. -/
lemma nr_root_field (f : Polynomial ℤ) (hi : Irreducible f) (hdeg : 1 < f.natDegree) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), 1 < Module.finrank ℚ K ∧
      ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → ∀ x : ℤ, (p : ℤ) ∣ f.eval x →
        Nonempty (𝓞 K →+* ZMod p) := by
  have hf := hi.isPrimitive (by omega)
  let g := f.map (algebraMap ℤ ℚ)
  have hg : Irreducible g :=
    (hf.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hi
  have : Fact (Irreducible g) := ⟨hg⟩
  let K := AdjoinRoot g
  let α : K := AdjoinRoot.root g
  have ha : aeval α f = 0 := by
    rw [AdjoinRoot.aeval_eq_of_algebra]
    exact AdjoinRoot.mk_self
  let θ : 𝓞 K := ⟨_, isIntegral_leadingCoeff_smul f α ha⟩
  have hθ : (θ : K) = f.leadingCoeff • α := rfl
  have hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
    have hc : (f.leadingCoeff : ℚ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hi.ne_zero
    have ha' : Algebra.adjoin ℚ {α} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    apply top_unique
    rw [← ha']
    apply Algebra.adjoin_singleton_le
    have hm := (Algebra.adjoin ℚ {(θ : K)}).smul_mem
      (Algebra.self_mem_adjoin_singleton ℚ (θ : K)) (f.leadingCoeff : ℚ)⁻¹
    have hscale : (f.leadingCoeff : ℚ)⁻¹ • (θ : K) = α := by
      rw [hθ, ← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ hc]
    rwa [hscale] at hm
  have hdiv : f ∣ (minpoly ℤ θ).comp (C f.leadingCoeff * X) := by
    apply (hf.dvd_iff_fraction_map_dvd_fraction_map ℚ).mpr
    apply AdjoinRoot.mk_eq_zero.mp
    rw [← AdjoinRoot.aeval_eq_of_algebra, aeval_comp, map_mul, aeval_C, aeval_X,
      ← Algebra.smul_def, ← RingOfIntegers.minpoly_coe θ]
    exact minpoly.aeval ℤ (θ : K)
  refine ⟨K, inferInstance, inferInstance, ?_, RingOfIntegers.exponent θ, ?_⟩
  · rw [(AdjoinRoot.powerBasis hg.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ)]
    exact hdeg
  · intro p hp hB x hx
    have hne : ¬p ∣ RingOfIntegers.exponent θ :=
      fun h => hB.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero (nr_exponent θ hgen)) h)
    apply nr_hom_of_minpoly θ p hp hne (f.leadingCoeff * x)
    have hd := hx.trans (map_dvd (evalRingHom x) hdiv)
    simpa only [coe_evalRingHom, eval_comp, eval_mul, eval_C, eval_X] using hd

/-- Compare all three fields at the same rational prime. A degree-one prime in
the normal closure supplies two terms in the root field. Away from the exceptional
set, one term is available even without a degree-one prime in the normal closure. -/
lemma nr_compare (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (s : ℝ) (hs : 1 < s) (p : ℕ) (e : ℝ) (he : 0 ≤ e)
    (h1 : p.Prime → e < 1 / (p : ℝ) → Nonempty (𝓞 K →+* ZMod p))
    (h2 : p.Prime → e < 1 / (p : ℝ) → (𝓞 L →+* ZMod p) →
      ∃ φ ψ : 𝓞 K →+* ZMod p, φ ≠ ψ) :
    (Module.finrank ℚ L : ℝ) *
      (∑' v : {v : HeightOneSpectrum (𝓞 ℚ) // Ideal.absNorm (v.asIdeal.under ℤ) = p},
        (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-s)) +
      (∑' v : {v : HeightOneSpectrum (𝓞 L) // Ideal.absNorm (v.asIdeal.under ℤ) = p},
        (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-s)) ≤
    (Module.finrank ℚ L : ℝ) *
      (∑' v : {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm (v.asIdeal.under ℤ) = p},
        (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-s)) +
      (Module.finrank ℚ L : ℝ) * ((p : ℝ) ^ (-(2 : ℝ)) + 2 * e) := by
  let F (T : Type) [Field T] [NumberField T] := ∑' v : {v : HeightOneSpectrum (𝓞 T) //
    Ideal.absNorm (v.asIdeal.under ℤ) = p}, (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-s)
  let d : ℝ := Module.finrank ℚ L
  change d * F ℚ + F L ≤ d * F K + d * ((p : ℝ) ^ (-(2 : ℝ)) + 2 * e)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hK : 0 ≤ F K := tsum_nonneg fun _ => by positivity
  have hb : 0 ≤ (p : ℝ) ^ (-(2 : ℝ)) := by positivity
  by_cases hp : p.Prime
  · have hQ : F ℚ ≤ (p : ℝ) ^ (-s) := by simpa only [Module.finrank_self,
      Nat.cast_one, one_mul] using nr_sum_le ℚ p hp s hs
    have hQ' := mul_le_mul_of_nonneg_left hQ hd
    have hL : F L ≤ d * (p : ℝ) ^ (-s) := nr_sum_le L p hp s hs
    rcases lt_or_ge e (1 / (p : ℝ)) with h | h
    · by_cases hl : Nonempty (𝓞 L →+* ZMod p)
      · obtain ⟨φ, ψ, hne⟩ := h2 hp h hl.some
        have hk : 2 * (p : ℝ) ^ (-s) ≤ F K := nr_sum_two hp s φ ψ hne
        exact le_add_of_le_of_nonneg
          ((add_le_add hQ' hL).trans (by rw [← two_mul, mul_left_comm]
                                         exact mul_le_mul_of_nonneg_left hk hd))
          (by positivity)
      · obtain ⟨φ⟩ := h1 hp h
        have hk : (p : ℝ) ^ (-s) ≤ F K := nr_sum_one hp s φ
        have hL' : F L ≤ d * (p : ℝ) ^ (-(2 : ℝ)) :=
          nr_sum_le_sq L p hp s hs (fun v hv => hl (nr_hom_of_norm hp v hv))
        exact add_le_add (hQ'.trans (mul_le_mul_of_nonneg_left hk hd))
          (hL'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hd))
    · have hw : (p : ℝ) ^ (-s) ≤ e := calc
        _ ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp.one_lt.le) (neg_le_neg hs.le)
        _ ≤ e := by rwa [Real.rpow_neg_one, ← one_div]
      refine (add_le_add hQ' hL).trans (le_add_of_nonneg_of_le (by positivity) ?_)
      rw [← two_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_of_le hb (mul_le_mul_of_nonneg_left hw two_pos.le)) hd
  · have hzero (T : Type) [Field T] [NumberField T] : F T = 0 := by
      have : IsEmpty {v : HeightOneSpectrum (𝓞 T) // Ideal.absNorm (v.asIdeal.under ℤ) = p} :=
        ⟨fun v => hp (v.property ▸ nr_under_prime T v.val)⟩
      simp [F]
    rw [hzero ℚ, hzero L, mul_zero, add_zero]
    positivity

lemma nr_tendsto_log :
    Tendsto (fun s : ℝ => Real.log (1 / (s - 1))) (𝓝[>] (1 : ℝ)) atTop := by
  refine Real.tendsto_log_atTop.comp ?_
  have h0 : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_mem_nhdsWithin.mono fun s (h : 1 < s) => show (0 : ℝ) < s - 1 from sub_pos.mpr h)
    exact ((continuous_id.sub continuous_const).tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds
  simpa [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h0

/-- The residue-one logarithmic terms for the base and root fields cancel.
The term for the normal closure then forces an unbounded contribution from
the exceptional primes. -/
lemma nr_not_summable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (e : ℕ → ℝ) (he : ∀ p, 0 ≤ e p)
    (h1 : ∀ p : ℕ, p.Prime → e p < 1 / (p : ℝ) → Nonempty (𝓞 K →+* ZMod p))
    (h2 : ∀ p : ℕ, p.Prime → e p < 1 / (p : ℝ) → (𝓞 L →+* ZMod p) →
      ∃ φ ψ : 𝓞 K →+* ZMod p, φ ≠ ψ) : ¬Summable e := by
  intro hsum
  let d : ℝ := Module.finrank ℚ L
  have hd : 0 ≤ d := Nat.cast_nonneg _
  let b := fun p : ℕ => d * ((p : ℝ) ^ (-(2 : ℝ)) + 2 * e p)
  have hb : Summable b :=
    ((Real.summable_nat_rpow.mpr (by norm_num : -(2 : ℝ) < -1)).add
      (hsum.mul_left 2)).mul_left d
  obtain ⟨CQ, hQ⟩ := nr_prime_asymp ℚ
  obtain ⟨CK, hK⟩ := nr_prime_asymp K
  obtain ⟨CL, hL⟩ := nr_prime_asymp L
  have hlarge := nr_tendsto_log.eventually_gt_atTop (d * CQ + d * CK + CL + ∑' p, b p)
  obtain ⟨s, hq, hk, hl, hs, hgt⟩ :=
    (hQ.and (hK.and (hL.and (eventually_mem_nhdsWithin.and hlarge)))).exists
  obtain ⟨sq, eqQ⟩ := nr_group ℚ s hq.1
  obtain ⟨sk, eqK⟩ := nr_group K s hk.1
  obtain ⟨sl, eqL⟩ := nr_group L s hl.1
  have hi := Summable.tsum_le_tsum (fun p => nr_compare K L s hs p (e p) (he p) (h1 p) (h2 p))
    ((sq.mul_left d).add sl) ((sk.mul_left d).add hb)
  rw [(sq.mul_left d).tsum_add sl, (sk.mul_left d).tsum_add hb,
    tsum_mul_left, tsum_mul_left, eqQ, eqK, eqL] at hi
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp hk.2).2 hd
  have hv := mul_le_mul_of_nonneg_left (abs_le.mp hq.2).1 hd
  linarith only [hi, hu, hv, (abs_le.mp hl.2).1, hgt]

/-- The primes where an irreducible polynomial of degree greater than one has
no root have divergent reciprocal sum, even after excluding divisors of the
leading coefficient. -/
lemma no_root_primes (f : Polynomial ℤ) (hi : Irreducible f) (hdeg : 1 < f.natDegree) :
    ∀ A : ℝ, ∃ S : Finset ℕ,
      (∀ p ∈ S, Nat.Prime p ∧ ¬p ∣ f.leadingCoeff.natAbs ∧ ∀ x : ℤ, ¬(p : ℤ) ∣ f.eval x) ∧
      A < ∑ p ∈ S, (1 : ℝ) / p := by
  classical
  obtain ⟨K, instK, nfK, hK, B, hB⟩ := nr_root_field f hi hdeg
  let L := IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ)
  have : NumberField L := NumberField.of_module_finite ℚ L
  obtain ⟨σ, τ, hστ⟩ := nr_two_embeddings K hK
  obtain ⟨C, hC⟩ := nr_two_maps σ τ hστ
  intro A
  by_contra! h
  let P (p : ℕ) := p.Prime ∧ ¬p ∣ f.leadingCoeff.natAbs ∧ ∀ x : ℤ, ¬(p : ℤ) ∣ f.eval x
  let a (p : ℕ) : ℝ := if P p then 1 / (p : ℝ) else 0
  have ha (p : ℕ) : 0 ≤ a p := by unfold a; split <;> positivity
  have hsa : Summable a := by
    refine summable_of_sum_le (c := A) ha fun S => ?_
    simpa only [a, Finset.sum_filter] using
      h (S.filter P) (fun p hp => (Finset.mem_filter.mp hp).2)
  let D := B + C + f.leadingCoeff.natAbs
  let b (p : ℕ) : ℝ := if p ≤ D then 1 / (p : ℝ) else 0
  have hb (p : ℕ) : 0 ≤ b p := by unfold b; split <;> positivity
  have hsb : Summable b := summable_of_ne_finset_zero (s := Finset.Iic D)
    fun p hp => if_neg (fun hle => hp (Finset.mem_Iic.mpr hle))
  let e := fun p => a p + b p
  have hlarge (p : ℕ) (he : e p < 1 / (p : ℝ)) : D < p := by
    by_contra! hle
    exact he.not_ge (le_add_of_nonneg_of_le (ha p) (by simp only [b, if_pos hle, le_refl]))
  refine nr_not_summable K L e (fun p => add_nonneg (ha p) (hb p)) ?_ ?_ (hsa.add hsb)
  · intro p hp he
    have hD := hlarge p he
    have hc : ¬p ∣ f.leadingCoeff.natAbs := fun hd =>
      (show f.leadingCoeff.natAbs < p by omega).not_ge (Nat.le_of_dvd
        (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hi.ne_zero))) hd)
    have hP : ¬P p := fun hP =>
      he.not_ge (le_add_of_le_of_nonneg (by simp only [a, if_pos hP, le_refl]) (hb p))
    have hx : ∃ x : ℤ, (p : ℤ) ∣ f.eval x := by
      by_contra! hnone
      exact hP ⟨hp, hc, hnone⟩
    obtain ⟨x, hx⟩ := hx
    exact hB p hp (by omega) x hx
  · intro p hp he
    have hD := hlarge p he
    exact hC p hp (by omega)

end GLNTwists

/- Prime sums by partial summation from Chebyshev’s estimates -/
namespace GLNTwists
open Real Filter Finset Topology MeasureTheory
noncomputable section

/-- Primes whose logarithms lie in the half-open interval (A,B]. -/
def psIn (A B : ℝ) : Finset ℕ :=
  (Ioc ⌊exp A⌋₊ ⌊exp B⌋₊).filter Nat.Prime

theorem mem_psIn {A B : ℝ} {p : ℕ} :
    p ∈ psIn A B ↔ p.Prime ∧ A < log p ∧ log p ≤ B := by
  unfold psIn
  rw [mem_filter, mem_Ioc, Nat.floor_lt (exp_pos _).le, Nat.le_floor_iff (exp_pos _).le]
  constructor
  · rintro ⟨⟨h, k⟩, hp⟩
    have ht : (0:ℝ) < p := by exact_mod_cast hp.pos
    exact ⟨hp, (Real.lt_log_iff_exp_lt ht).mpr h, (Real.log_le_iff_le_exp ht).mpr k⟩
  · rintro ⟨hp, h, k⟩
    have ht : (0:ℝ) < p := by exact_mod_cast hp.pos
    exact ⟨⟨(Real.lt_log_iff_exp_lt ht).mp h, (Real.log_le_iff_le_exp ht).mp k⟩, hp⟩

theorem log_four_lt : log 4 < 139 / 100 := by
  rw [show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]
  push_cast
  linarith [log_two_lt_d9]

private lemma abel (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (F G : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hg : ContinuousOn G (Set.Icc a b))
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (G x) x)
    (hle : ∀ x ∈ Set.Icc a b, (∑ n ∈ Icc 0 ⌊x⌋₊, w n) ≤ x ^ 2 * G x) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (n : ℝ)⁻¹ * w n) ≤
      b⁻¹ * (∑ n ∈ Icc 0 ⌊b⌋₊, w n) + (F b - F a) := by
  have hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun x : ℝ => x⁻¹) t := by
    intro t ht
    exact (hasDerivAt_inv (ha.trans_le ht.1).ne').differentiableAt
  have hint : IntegrableOn (deriv (fun x : ℝ => x⁻¹)) (Set.Icc a b) volume := by
    rw [show deriv (fun x : ℝ => x⁻¹) = fun x => -(x ^ 2)⁻¹ from funext fun _ => deriv_inv]
    exact ContinuousOn.integrableOn_Icc (by
      intro t ht
      have ht0 : 0 < t := ha.trans_le ht.1
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity)))
  rw [sum_mul_eq_sub_sub_integral_mul w ha.le hab hdiff hint,
    ← intervalIntegral.integral_of_le hab, sub_eq_add_neg _ (∫ _ in _.._, _),
    ← intervalIntegral.integral_neg]
  refine add_le_add (sub_le_self _ (mul_nonneg (by positivity) (sum_nonneg fun i _ => hw i))) ?_
  have gi : IntervalIntegrable G volume a b := hg.intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := G) (a := a) (b := b) (by rw [Set.uIcc_of_le hab]; exact hF) gi]
  refine intervalIntegral.integral_mono_on hab ?_ gi ?_
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact (integrableOn_mul_sum_Icc w (m := 0) ha.le hint).neg
  · intro t ht
    have ht0 : 0 < t := ha.trans_le ht.1
    rw [deriv_inv, neg_mul, neg_neg, inv_mul_le_iff₀ (by positivity : 0 < t ^ 2)]
    exact hle t ht

theorem sum_log_div_prime (A B : ℝ) (hAB : A ≤ B) :
    (∑ p ∈ psIn A B, log (p : ℝ) / p) ≤ 2 * (1 + B - A) := by
  let w (n : ℕ) := if n.Prime then log (n : ℝ) else 0
  have hn : ∀ n, 0 ≤ w n := by
    intro n
    simp only [w]
    split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    · exact le_rfl
  have hw (x : ℝ) (hx : 0 ≤ x) : (∑ n ∈ Icc 0 ⌊x⌋₊, w n) ≤ 2 * x := by
    simp only [w, ← sum_filter, ← Chebyshev.theta_eq_sum_Icc]
    exact (Chebyshev.theta_le_log4_mul_x hx).trans
      (mul_le_mul_of_nonneg_right (by linarith [log_four_lt]) hx)
  have hab := Real.exp_le_exp.mpr hAB
  have h := abel w hn (fun x => 2 * log x) (fun x => 2 * x⁻¹)
    (Real.exp_pos A) hab (by
      intro t ht
      have ht0 := (exp_pos A).trans_le ht.1
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))) (by
      intro t ht
      exact (Real.hasDerivAt_log ((exp_pos A).trans_le ht.1).ne').const_mul 2)
    (by
      intro t ht
      have ht0 := (exp_pos A).trans_le ht.1
      exact (hw t ht0.le).trans_eq (by field_simp))
  have hb : (exp B)⁻¹ * (∑ n ∈ Icc 0 ⌊exp B⌋₊, w n) ≤ 2 := by
    rw [inv_mul_le_iff₀ (exp_pos B), mul_comm]
    exact hw _ (exp_pos B).le
  have he : (∑ p ∈ psIn A B, log (p : ℝ) / p) =
      ∑ n ∈ Ioc ⌊exp A⌋₊ ⌊exp B⌋₊, (n : ℝ)⁻¹ * w n := by
    unfold psIn
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    simp only [w, div_eq_mul_inv]
    split_ifs <;> ring
  rw [he]
  simp only [log_exp] at h
  linarith

theorem reciprocal_primes :
    ∃ L : ℝ, 0 < L ∧ ∀ A B : ℝ, L ≤ A → A ≤ B →
      (∑ p ∈ psIn A B, (1 : ℝ) / p) ≤ (139 / 100) * (B⁻¹ + (log B - log A)) := by
  let c : ℝ := 139 / 100
  obtain ⟨x₀, hπ⟩ := eventually_atTop.1
    (Chebyshev.eventually_primeCounting_le (sub_pos.mpr log_four_lt))
  let L := max x₀ 1
  have hL : 0 < L := one_pos.trans_le (le_max_right _ _)
  refine ⟨L, hL, ?_⟩
  intro A B hLA hAB
  have hA := hL.trans_le hLA
  have hab := Real.exp_le_exp.mpr hAB
  let w (n : ℕ) : ℝ := if n.Prime then 1 else 0
  have hn : ∀ n, 0 ≤ w n := by intro n; unfold w; split <;> norm_num
  have hw (x : ℝ) (hx : exp A ≤ x) : (∑ n ∈ Icc 0 ⌊x⌋₊, w n) ≤ c * x / log x := by
    have he := hπ x (calc
      x₀ ≤ L := le_max_left _ _
      _ ≤ A := hLA
      _ ≤ exp A := by linarith [Real.add_one_le_exp A]
      _ ≤ x := hx)
    rw [add_sub_cancel] at he
    simp only [w, ← sum_filter, ← Nat.primesLE_eq_filter_Icc_zero, sum_const, nsmul_eq_mul,
      mul_one, Nat.primesLE_card_eq_primeCounting]
    exact he
  have hlog (t : ℝ) (ht : exp A ≤ t) : 0 < log t :=
    Real.log_pos ((Real.one_lt_exp_iff.mpr hA).trans_le ht)
  have h := abel w hn (fun x => c * log (log x)) (fun x => c * (x⁻¹ / log x))
    (Real.exp_pos A) hab (by
      intro t ht
      have ht0 := (exp_pos A).trans_le ht.1
      have hl := hlog t ht.1
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))) (by
      intro t ht
      exact ((Real.hasDerivAt_log ((exp_pos A).trans_le ht.1).ne').log
        (hlog t ht.1).ne').const_mul c)
    (by
      intro t ht
      have ht0 := (exp_pos A).trans_le ht.1
      have hl := hlog t ht.1
      exact (hw t ht.1).trans_eq (by field_simp))
  have hb : (exp B)⁻¹ * (∑ n ∈ Icc 0 ⌊exp B⌋₊, w n) ≤ c * B⁻¹ := by
    rw [inv_mul_le_iff₀ (exp_pos B)]
    refine (hw _ hab).trans_eq ?_
    rw [log_exp]
    ring
  have he : (∑ p ∈ psIn A B, (1:ℝ) / p) =
      ∑ n ∈ Ioc ⌊exp A⌋₊ ⌊exp B⌋₊, (n : ℝ)⁻¹ * w n := by
    unfold psIn
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    simp only [w, div_eq_mul_inv]
    split_ifs <;> ring
  rw [he]
  simp only [log_exp] at h
  change _ ≤ c * _
  linarith

end
end GLNTwists

/- A finite second moment for the count of prime factors -/
namespace GLNTwists
open Real Filter Finset Topology
noncomputable section

def hits (P : Finset ℕ) (d : ℕ) := P.filter (· ∣ d)

def mass (P : Finset ℕ) := ∑ p ∈ P, (1 : ℝ) / p

theorem hit_mono {P : Finset ℕ} {a b : ℕ} (h : a ∣ b) : hits P a ⊆ hits P b := by
  intro p hp
  obtain ⟨hP, hp⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hP, hp.trans h⟩

theorem multiples_card (h n : ℕ) :
    ((Icc 1 h).filter (n ∣ ·)).card = h / n := by
  rw [← Nat.card_multiples']
  congr 1
  ext d
  simp [mem_filter, mem_Icc, mem_range]
  omega

private lemma sum_hits (h : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) :
    (∑ d ∈ Icc 1 h, ∑ p ∈ hits P d, w p) =
      ∑ p ∈ P, ((h / p : ℕ) : ℝ) * w p := by
  simp only [hits, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => by
    rw [← sum_filter, sum_const, nsmul_eq_mul, multiples_card]

private lemma sum_hits_lo (h : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    h * mass P - P.card ≤ ∑ d ∈ Icc 1 h, ((hits P d).card : ℝ) := by
  have hw : (P.card : ℝ) = ∑ _p ∈ P, (1:ℝ) := by simp
  rw [hw, mass, mul_sum, ← sum_sub_distrib]
  have hw' (d : ℕ) : ((hits P d).card : ℝ) = ∑ _p ∈ hits P d, (1:ℝ) := by simp
  simp_rw [hw']
  rw [sum_hits]
  refine sum_le_sum fun p hp => ?_
  have hp0 := (hP p hp).pos
  rw [mul_one, sub_le_iff_le_add, mul_one_div, div_le_iff₀ (by positivity : (0:ℝ) < p)]
  have ht := (Nat.div_lt_iff_lt_mul hp0).mp (Nat.lt_succ_self (h / p))
  exact_mod_cast ht.le

private lemma pair_sum (h p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (∑ d ∈ Icc 1 h, (if p ∣ d then (1:ℝ) else 0) * (if q ∣ d then 1 else 0)) ≤
      h * ((1:ℝ) / p) * (1 / q) + (if p = q then h * (1 / (p:ℝ)) else 0) := by
  by_cases he : p = q
  · subst q
    rw [if_pos rfl]
    have he (d : ℕ) :
        (if p ∣ d then (1:ℝ) else 0) * (if p ∣ d then 1 else 0) =
        (if p ∣ d then (1:ℝ) else 0) := by split_ifs <;> norm_num
    simp_rw [he]
    rw [← sum_filter, sum_const, nsmul_eq_mul, multiples_card, mul_one,
      mul_one_div (h:ℝ) p]
    exact Nat.cast_div_le.trans (le_add_of_nonneg_left (by positivity))
  · have he' (d : ℕ) :
        (if p ∣ d then (1:ℝ) else 0) * (if q ∣ d then 1 else 0) =
        (if p * q ∣ d then (1:ℝ) else 0) := by
      have hh : p * q ∣ d ↔ p ∣ d ∧ q ∣ d :=
        ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
          fun h => ((Nat.coprime_primes hp hq).mpr he).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      simp only [hh]
      by_cases hp : p ∣ d <;> by_cases hq : q ∣ d <;> simp [hp, hq]
    simp_rw [he']
    rw [← sum_filter, sum_const, nsmul_eq_mul, multiples_card, mul_one, if_neg he, add_zero]
    exact Nat.cast_div_le.trans_eq (by push_cast; ring)

private lemma sum_hits_sq (h : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    (∑ d ∈ Icc 1 h, ((hits P d).card : ℝ) ^ 2) ≤ h * mass P ^ 2 + h * mass P := by
  have he (d : ℕ) :
      ((hits P d).card : ℝ) = ∑ p ∈ P, (if p ∣ d then (1:ℝ) else 0) := by
    rw [← sum_filter]
    simp [hits]
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ d ∈ Icc 1 h,
        (if p ∣ d then (1:ℝ) else 0) * (if q ∣ d then 1 else 0) := by
      simp_rw [he, pow_two, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ p ∈ P, ∑ q ∈ P,
        ((h:ℝ) * (1 / p) * (1 / q) + if p = q then h * (1 / (p:ℝ)) else 0) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => pair_sum h p q (hP p hp) (hP q hq)
    _ = _ := by
      simp_rw [sum_add_distrib, ← mul_sum, sum_ite_eq]
      rw [← sum_mul, ← mul_sum]
      have he : (∑ p ∈ P, if p ∈ P then (h:ℝ) * (1 / p) else 0) = h * mass P := by
        unfold mass
        rw [mul_sum]
        exact sum_congr rfl fun _ hp => if_pos hp
      rw [he]
      unfold mass
      ring

/-- A finite second moment estimate, using one unit of error per prime for the first moment. -/
theorem variance {h : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hc : P.card ≤ h) :
    (∑ d ∈ Icc 1 h, (((hits P d).card : ℝ) - mass P)^2) ≤ 3 * h * mass P := by
  have hm : 0 ≤ mass P := by unfold mass; positivity
  have hlo := sum_hits_lo h P hP
  have hu := sum_hits_sq h P hP
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hh : (P.card : ℝ) ≤ h := by exact_mod_cast hc
  nlinarith [mul_le_mul_of_nonneg_right hh hm, mul_le_mul_of_nonneg_right hlo hm]

theorem small_mass_sum (h : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    (∑ d ∈ Icc 1 h, ∑ p ∈ hits (psIn 0 A) d, log (p:ℝ)) ≤ (h:ℝ) * (2 * (1 + A)) := by
  rw [sum_hits]
  have he := sum_log_div_prime 0 A hA
  rw [sub_zero] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg h))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hp0 := (mem_psIn.mp hp).2.1
  exact (mul_le_mul_of_nonneg_right Nat.cast_div_le hp0.le).trans_eq (by ring)

end
end GLNTwists

/- Counting choices for a prime in a short logarithmic interval and a second large prime -/
namespace GLNTwists
open Real Filter Finset Topology
noncomputable section

lemma union_bound {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {u : α → ℝ} (H : ∀ i ∈ s, ((t i).card : ℝ) ≤ u i) :
    ((s.biUnion t).card : ℝ) ≤ ∑ i ∈ s, u i :=
  le_trans (by exact_mod_cast (card_biUnion_le (s := s) (t := t))) (sum_le_sum H)

lemma uniform_bound {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {v : ℝ} (H : ∀ i ∈ s, ((t i).card : ℝ) ≤ v) :
    ((s.biUnion t).card : ℝ) ≤ s.card * v := by
  simpa using union_bound (u := fun _ => v) H

def pWindow (L A η : ℝ) (r : ℕ) : Finset ℕ :=
  (psIn A (A + 4 * η * L)).filter fun p => L / (4*r) < log p

def qWindow (L : ℝ) (r h m p : ℕ) : Finset ℕ :=
  (h / (m*p)).primesLE.filter fun q => L / (4*r) < log q

def pairs (L A η : ℝ) (r h m : ℕ) : Finset ℕ :=
  (pWindow L A η r).biUnion fun p =>
    (qWindow L r h m p).image fun q => m * p * q

theorem pWindow_sum {L A η : ℝ} {r : ℕ} (hL : 0 < L) (hr : 0 < r)
    (het : 0 < η) (hη : 1 ≤ η * L) :
    (∑ p ∈ pWindow L A η r, (1:ℝ) / p) ≤ 40 * r * η := by
  have h1 : 0 < L / (4*r) := by positivity
  apply le_of_mul_le_mul_left _ h1
  let s := psIn A (A + 4 * η * L)
  calc
    _ ≤ ∑ p ∈ pWindow L A η r, log (p:ℝ) / p := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (mem_filter.mp hp).2.le (by positivity)
    _ ≤ ∑ p ∈ s, log (p : ℝ) / p := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro p hp _
      have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast (mem_psIn.mp hp).1.one_lt.le
      exact div_nonneg (log_nonneg hp1) (by positivity)
    _ ≤ 2 * (1 + (A + 4*η*L) - A) := sum_log_div_prime _ _ (le_add_of_nonneg_right (by positivity))
    _ ≤ 10 * η * L := by linarith
    _ = _ := by field_simp; ring

theorem qWindow_card {L : ℝ} {r h m p : ℕ} (hL : 0 < L) (hr : 0 < r)
    (hm : 0 < m) (hp : 0 < p) :
    ((qWindow L r h m p).card : ℝ) ≤ (8 * r * h / (m * L)) * (1 / p) := by
  let n := h / (m * p)
  have h1 : 0 < L / (4*r) := by positivity
  apply le_of_mul_le_mul_left _ h1
  calc
    _ = (∑ _ ∈ qWindow L r h m p, L / (4*r)) := by simp [mul_comm]
    _ ≤ ∑ q ∈ qWindow L r h m p, log q :=
      sum_le_sum fun _ hq => (mem_filter.mp hq).2.le
    _ ≤ ∑ q ∈ n.primesLE, log q := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro q hq _
      exact log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hq).2.one_lt.le)
    _ ≤ 2 * n := by
      rw [← Chebyshev.theta_eq_sum_primesLE_log]
      exact (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith [log_four_lt]) (by positivity))
    _ ≤ 2 * (h / ((m * p : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)
    _ = _ := by push_cast; field_simp; ring

theorem pairs_card {L A η : ℝ} {r h m : ℕ} (hL : 0 < L) (hr : 0 < r)
    (het : 0 < η) (hη : 1 ≤ η * L) (hm : 0 < m) :
    ((pairs L A η r h m).card : ℝ) ≤
      (320 * (r:ℝ)^2 * η * h / L) * (1 / m) := by
  unfold pairs
  refine le_trans (union_bound (u := fun (p : ℕ) => (8 * r * h / (m * L)) * (1 / (p:ℝ))) ?_) ?_
  · intro p hp
    have hp0 := (mem_psIn.mp (mem_filter.mp hp).1).1.pos
    exact le_trans (Nat.cast_le.mpr card_image_le) (qWindow_card hL hr hm hp0)
  · rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (pWindow_sum (A := A) hL hr het hη)
      (by positivity : 0 ≤ (8 * r * h / (m * L)))).trans_eq (by ring)

end
end GLNTwists

/- Summing over the remaining factor and its subsets of large primes -/
namespace GLNTwists
open Real Filter Finset Topology
noncomputable section

def lowerEnd (L η : ℝ) (T : Finset ℕ) : ℝ :=
  (1 / 2 - 3 * η) * L - ∑ p ∈ T, log (p:ℝ)

def choices (L η : ℝ) (r h m : ℕ) (P : Finset ℕ) :=
  (hits P m).powerset.biUnion fun T => pairs L (lowerEnd L η T) η r h m

def gathered (L η : ℝ) (r h : ℕ) (P : Finset ℕ) :=
  ((Icc 1 h).filter fun m => (hits P m).card ≤ r).biUnion fun m => choices L η r h m P

theorem choices_card {L η : ℝ} {r h m : ℕ} {P : Finset ℕ} (hL : 0 < L) (hr : 0 < r)
    (het : 0 < η) (hη : 1 ≤ η * L) (hm : 0 < m) (hc : (hits P m).card ≤ r) :
    ((choices L η r h m P).card : ℝ) ≤
      (320 * (r:ℝ)^2 * 2^r * η * h / L) * (1 / m) := by
  let a := (320 * (r:ℝ)^2 * η * h / L) * (1 / m)
  unfold choices
  refine le_trans (uniform_bound (v := a) (fun _ _ => pairs_card hL hr het hη hm)) ?_
  have hp : (((hits P m).powerset.card) : ℝ) ≤ 2^r := by
    rw [card_powerset]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hc
  exact (mul_le_mul_of_nonneg_right hp (by unfold a; positivity : 0 ≤ a)).trans_eq
    (by unfold a; ring)

theorem gathered_card {L η : ℝ} {r h : ℕ} {P : Finset ℕ} (hL : 1 ≤ L) (hlog : log h ≤ L)
    (hr : 0 < r) (het : 0 < η) (hη : 1 ≤ η * L) :
    ((gathered L η r h P).card : ℝ) ≤ 640 * (r:ℝ)^2 * 2^r * η * h := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  let W := (320 * (r:ℝ)^2 * 2^r * η * h / L)
  have hW : 0 ≤ W := by unfold W; positivity
  unfold gathered
  refine le_trans (union_bound (u := fun (m:ℕ) => W * (1 / m)) ?_) ?_
  · intro m hm
    obtain ⟨ht, hc⟩ := mem_filter.mp hm
    exact choices_card hL0 hr het hη (mem_Icc.mp ht).1 hc
  · rw [← mul_sum]
    have harmonic_bound : (∑ m ∈ Icc 1 h, (1:ℝ) / m) ≤ 2 * L := by
      have hh := harmonic_le_one_add_log h
      rw [harmonic_eq_sum_Icc] at hh
      push_cast at hh
      simp only [one_div]
      linarith
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ harmonic_bound) hW) ?_
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    · unfold W
      apply le_of_eq
      field_simp
      ring

end
end GLNTwists

/- Selecting two large prime factors of a balanced product -/
namespace GLNTwists
open Real Filter Finset Topology
noncomputable section

def Bal (L η : ℝ) (d : ℕ) : Prop :=
  ∃ u v : ℕ, d = u * v ∧
    (1 / 2 - η) * L ≤ log u ∧ (1 / 2 - η) * L ≤ log v

def logMass (P : Finset ℕ) (d : ℕ) : ℝ := ∑ p ∈ hits P d, log (p:ℝ)

theorem logMass_mono {a b : ℕ} {A B : ℝ} (hab : a ∣ b) :
    logMass (psIn A B) a ≤ logMass (psIn A B) b := by
  apply sum_le_sum_of_subset_of_nonneg (hit_mono hab)
  intro p hp _
  exact log_nonneg (by exact_mod_cast (mem_psIn.mp (mem_filter.mp hp).1).1.one_lt.le)

theorem logMass_split {A L : ℝ}
    {u : ℕ} (hu : Squarefree u) (huL : log u ≤ L) :
    logMass (psIn 0 A) u + logMass (psIn A L) u = log u := by
  have hu0 := hu.ne_zero
  have he : hits (psIn 0 A) u ∪ hits (psIn A L) u = u.primeFactors := by
    ext p
    simp only [hits, mem_union, mem_filter, mem_psIn, Nat.mem_primeFactors]
    constructor
    · rintro (⟨⟨hp, _⟩, hd⟩ | ⟨⟨hp, _⟩, hd⟩) <;> exact ⟨hp, hd, hu0⟩
    · rintro ⟨hp, hd, _⟩
      have hp0 := log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < p)
      by_cases hh : log p ≤ A
      · exact Or.inl ⟨⟨hp, hp0, hh⟩, hd⟩
      · have hpu := Real.log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < p)
          (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hd : (p:ℝ) ≤ u)
        exact Or.inr ⟨⟨hp, lt_of_not_ge hh, hpu.trans huL⟩, hd⟩
  have hd : Disjoint (hits (psIn 0 A) u) (hits (psIn A L) u) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (mem_psIn.mp (mem_filter.mp hq).1).2.1.not_ge (mem_psIn.mp (mem_filter.mp hp).1).2.2
  unfold logMass
  rw [← sum_union hd, he, ← Real.log_prod (f := fun p : ℕ => (p:ℝ)) (by
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hu]

theorem large_factor {A L η : ℝ} {r d u : ℕ}
    (hL : 0 < L) (heta : 0 < η) (hη : η ≤ 1 / 20) (hr : 0 < r)
    (hu : Squarefree u) (hdu : u ∣ d)
    (hu1 : (1 / 2 - η) * L ≤ log u) (hu2 : log u ≤ (1 / 2 + η) * L)
    (hsmall : logMass (psIn 0 A) d ≤ η * L)
    (hcount : (hits (psIn A L) d).card ≤ r) :
    ∃ p ∈ hits (psIn A L) u, L / (4 * r) < log p ∧
      p ∈ pWindow L (lowerEnd L η ((hits (psIn A L) u).erase p)) η r := by
  let P := psIn A L
  have huL := hu2.trans (mul_le_of_le_one_left hL.le (by linarith))
  have hs := (logMass_mono hdu).trans hsmall
  have he := logMass_split (A := A) hu huL
  have hlo : (1 / 2 - 2 * η) * L ≤ logMass P u := by unfold P; linarith
  have hex : ∃ p ∈ hits P u, L / (4 * r) < log p := by
    by_contra! hb
    have hb' := sum_le_card_nsmul (hits P u) (fun p => log (p:ℝ)) _ hb
    rw [nsmul_eq_mul] at hb'
    have hc := (card_le_card (hit_mono hdu)).trans hcount
    have hc' : ((hits P u).card : ℝ) ≤ r := by exact_mod_cast hc
    have hsum : logMass P u ≤ L / 4 := by
      exact (hb'.trans (mul_le_mul_of_nonneg_right hc' (by positivity))).trans_eq (by field_simp)
    nlinarith
  obtain ⟨p, hp, hbig⟩ := hex
  refine ⟨p, hp, hbig, mem_filter.mpr ⟨mem_psIn.mpr ⟨(mem_psIn.mp (mem_filter.mp hp).1).1,
    ?_, ?_⟩, hbig⟩⟩
  · have hsum := sum_erase_add (hits P u) (fun p => log (p:ℝ)) hp
    change (1/2 - 3*η) * L - (∑ q ∈ (hits P u).erase p, log (q:ℝ)) < _
    unfold logMass at hlo
    linarith [mul_pos heta hL]
  · have hsum := sum_erase_add (hits P u) (fun p => log (p:ℝ)) hp
    have hl : 0 ≤ logMass (psIn 0 A) u :=
      sum_nonneg fun q hq => (mem_psIn.mp (mem_filter.mp hq).1).2.1.le
    change _ ≤ (1/2 - 3*η) * L - (∑ q ∈ (hits P u).erase p, log (q:ℝ)) + _
    change _ + logMass P u = _ at he
    unfold logMass at he hl
    linarith

theorem in_gathered {A L η : ℝ} {r h d : ℕ} (hL : 0 < L) (hhL : log h ≤ L)
    (heta : 0 < η) (hη : η ≤ 1 / 20) (hr : 0 < r) (hd : d ≤ h)
    (hsq : Squarefree d) (hbal : Bal L η d)
    (hsmall : logMass (psIn 0 A) d ≤ η * L)
    (hcount : (hits (psIn A L) d).card ≤ r) :
    d ∈ gathered L η r h (psIn A L) := by
  let P := psIn A L
  obtain ⟨u, v, huv, hu, hv⟩ := hbal
  have hdu : u ∣ d := huv.symm ▸ dvd_mul_right _ _
  have hdv : v ∣ d := huv.symm ▸ dvd_mul_left _ _
  have hu' := hsq.squarefree_of_dvd hdu
  have hv' := hsq.squarefree_of_dvd hdv
  have hu0 : 0 < (u:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hu'.ne_zero
  have hv0 : 0 < (v:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hv'.ne_zero
  have huvL : log u + log v ≤ L := by
    rw [← Real.log_mul hu0.ne' hv0.ne', ← Nat.cast_mul, ← huv]
    exact (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hsq.ne_zero)
      (by exact_mod_cast hd)).trans hhL
  obtain ⟨p, hp, _, hpW⟩ := large_factor hL heta hη hr hu' hdu hu (by linarith) hsmall hcount
  obtain ⟨q, hq, hqW, _⟩ := large_factor hL heta hη hr hv' hdv hv (by linarith) hsmall hcount
  obtain ⟨hpP, hpu⟩ := mem_filter.mp hp
  obtain ⟨hqP, hqv⟩ := mem_filter.mp hq
  have pp := (mem_psIn.mp hpP).1
  have pq := (mem_psIn.mp hqP).1
  let m := u / p * (v / q)
  have he : m * p * q = d := by
    calc
      _ = (u / p * p) * (v / q * q) := by unfold m; ring
      _ = _ := by rw [Nat.div_mul_cancel hpu, Nat.div_mul_cancel hqv, huv]
  have hm : m ∣ d := he ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (Nat.pos_of_ne_zero hsq.ne_zero)
  have hm1 := (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hm).trans hd
  have hT : (hits P u).erase p ⊆ hits P m := by
    intro t ht
    obtain ⟨htp, ht⟩ := mem_erase.mp ht
    obtain ⟨htP, htu⟩ := mem_filter.mp ht
    have ht' := (Nat.coprime_primes (mem_psIn.mp htP).1 pp).mpr htp
    have ht'' : t ∣ u / p :=
      ht'.dvd_mul_right.mp (by rw [Nat.div_mul_cancel hpu]; exact htu)
    exact mem_filter.mpr ⟨htP, dvd_mul_of_dvd_left ht'' _⟩
  refine mem_biUnion.mpr ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨hm0, hm1⟩,
    (card_le_card (hit_mono hm)).trans hcount⟩, ?_⟩
  refine mem_biUnion.mpr ⟨(hits P u).erase p, mem_powerset.mpr hT, ?_⟩
  refine mem_biUnion.mpr ⟨p, hpW, mem_image.mpr ⟨q, mem_filter.mpr ⟨?_, hqW⟩, he⟩⟩
  refine Nat.mem_primesLE.mpr ⟨?_, pq⟩
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos hm0 pp.pos)).mpr (by
    rw [mul_comm, he]
    exact hd)

end
end GLNTwists

/- The two exceptional sets in the divisor estimate -/
namespace GLNTwists
open Real Filter Finset Topology
noncomputable section

theorem markov_count {h : ℕ} (S : Finset ℕ) (w : ℕ → ℝ) (c : ℝ)
    (hs : S ⊆ Icc 1 h) (hw : ∀ d, 0 ≤ w d) (hc : ∀ d ∈ S, c ≤ w d) :
    S.card * c ≤ ∑ d ∈ Icc 1 h, w d := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum hc).trans (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => hw d))

theorem small_exceptional {h : ℕ} {L η θ : ℝ} (hL : 0 < L)
    (het : 0 < η) (hθ : 0 < θ) (hA : 1 ≤ θ*L) :
    (((Icc 1 h).filter fun d => η*L < logMass (psIn 0 (θ*L)) d).card : ℝ) ≤
      4 * (θ / η) * h := by
  let w := logMass (psIn 0 (θ*L))
  have hw (d : ℕ) : 0 ≤ w d := by
    apply sum_nonneg
    exact fun p hp => (mem_psIn.mp (mem_filter.mp hp).1).2.1.le
  apply le_of_mul_le_mul_right _ (mul_pos het hL)
  refine le_trans (markov_count _ w _ (filter_subset _ _) hw
    (fun _ hd => (mem_filter.mp hd).2.le)) ?_
  refine le_trans (small_mass_sum h _ (mul_pos hθ hL).le) ?_
  calc
    _ ≤ (h:ℝ) * (4 * (θ * L)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp

theorem many_exceptional {h r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hPh : P.card ≤ h)
    (hm : mass P ≤ 99/100 * r) (hr : 0 < r) :
    (((Icc 1 h).filter fun d => r < (hits P d).card).card : ℝ) ≤
      30000 / r * h := by
  let w (d : ℕ) := (((hits P d).card : ℝ) - mass P)^2
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (r / 100:ℝ)^2)
  refine le_trans (markov_count _ w _ (filter_subset _ _) (fun d => sq_nonneg _) ?_) ?_
  · intro d hd
    have hrd : (r:ℝ) < (hits P d).card := by exact_mod_cast (mem_filter.mp hd).2
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  · refine le_trans (variance hP hPh) ?_
    have hm' : mass P ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) r]
    exact (mul_le_mul_of_nonneg_left hm' (by positivity : (0:ℝ) ≤ 3*h)).trans_eq
      (by field_simp; ring)

theorem psIn_mass {r h : ℕ} (hr : 0 < r)
    (hL : 200 ≤ log h)
    (hb : (∑ p ∈ psIn ((100/202)^r * log h) (log h), (1:ℝ) / p) ≤
      (139 / 100) * ((log h)⁻¹ + (log (log h) - log ((100/202)^r * log h)))) :
    mass (psIn ((100/202)^r * log h) (log h)) ≤ 99 / 100 * r := by
  refine hb.trans ?_
  have h0 : 0 < log h := by linarith
  rw [log_mul (by positivity) h0.ne', log_pow, log_div (by norm_num) (by norm_num)]
  have he : log 202 = log 2 + log (101/100) + log 100 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h1 : log 202 - log 100 ≤ 704 / 1000 := by
    linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (by norm_num : 0 < (101:ℝ)/100)]
  have hi : (log h)⁻¹ ≤ 1/200 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hL
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg r)]

theorem psIn_card_le {h : ℕ} (hh : 0 < h) (A : ℝ) :
    (psIn A (log h)).card ≤ h := by
  have hs : psIn A (log h) ⊆ Icc 1 h := by
    intro p hp
    obtain ⟨hp, _, hle⟩ := mem_psIn.mp hp
    refine mem_Icc.mpr ⟨hp.pos, ?_⟩
    have he := (Real.log_le_iff_le_exp (by exact_mod_cast hp.pos : 0 < (p:ℝ))).mp hle
    rw [Real.exp_log (by exact_mod_cast hh : 0 < (h:ℝ))] at he
    exact_mod_cast he
  simpa [Nat.card_Icc] using card_le_card hs

end
end GLNTwists

/- Sparsity of squarefree integers with nearly equal complementary divisors -/
namespace GLNTwists
open Real Filter Finset Topology
noncomputable section

theorem triple_cover {α : Type*} [DecidableEq α] {S E F G : Finset α}
    (hc : ∀ d ∈ S, d ∈ E ∨ d ∈ F ∨ d ∈ G) :
    (S.card : ℝ) ≤ E.card + (F.card + (G.card:ℝ)) := by
  have hs : S ⊆ E ∪ (F ∪ G) :=
    fun d hd => by simpa only [mem_union] using hc d hd
  exact_mod_cast (card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le F G) _))

private lemma choose_r {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ ((100:ℝ)/201)^r ≤ 1/20 ∧
      4 * (((100:ℝ)/202)^r / ((100:ℝ)/201)^r) ≤ ε/3 ∧
      (30000:ℝ) / r ≤ ε/3 ∧
      640 * (r:ℝ)^2 * 2^r * ((100:ℝ)/201)^r ≤ ε/3 := by
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 100/201) (by norm_num)
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ (100/202)/(100/201)) (by norm_num)
  have h2 := tendsto_const_div_atTop_nhds_zero_nat (30000:ℝ)
  have h3 := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0:ℝ) ≤ 2 * (100/201)) (by norm_num)
  have he : ∀ᶠ r : ℕ in atTop, 0 < r ∧ ((100:ℝ)/201)^r ≤ 1/20 ∧
      4 * (((100:ℝ)/202)^r / ((100:ℝ)/201)^r) ≤ ε/3 ∧
      (30000:ℝ) / r ≤ ε/3 ∧
      640 * (r:ℝ)^2 * 2^r * ((100:ℝ)/201)^r ≤ ε/3 := by
    filter_upwards [eventually_gt_atTop 0, h0.eventually_le_const (by norm_num : (0:ℝ) < 1/20),
      h1.eventually_le_const (by positivity : 0 < ε/12),
      h2.eventually_le_const (by positivity : 0 < ε/3),
      h3.eventually_le_const (by positivity : 0 < ε / (640*3))] with r hr h0 h1 h2 h3
    rw [div_pow] at h1
    rw [mul_pow] at h3
    exact ⟨hr, h0, by linarith, h2, by linarith⟩
  exact he.exists

/-- Squarefree integers possessing a divisor and complementary divisor of almost equal
logarithmic size form a set of arbitrarily small upper density as the tolerance shrinks. -/
theorem balanced_sparse {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/20 ∧
      ∀ᶠ h : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Icc 1 h →
        (∀ d ∈ S, Squarefree d ∧ Bal (log h) η d) → (S.card : ℝ) ≤ ε * h := by
  obtain ⟨r, hr, hη, h1, h2, h3⟩ := choose_r hε
  let η := ((100:ℝ)/201)^r
  let θ := ((100:ℝ)/202)^r
  have heta : 0 < η := by unfold η; positivity
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ1 : θ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨η, heta, hη, ?_⟩
  obtain ⟨L₀, _, hp⟩ := reciprocal_primes
  have hlog : Tendsto (fun h : ℕ => log h) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hlog.eventually (eventually_ge_atTop 200),
    (hlog.const_mul_atTop heta).eventually (eventually_ge_atTop 1),
    (hlog.const_mul_atTop hθ).eventually (eventually_ge_atTop 1),
    (hlog.const_mul_atTop hθ).eventually (eventually_ge_atTop L₀)]
    with h hh hL hηL hθL hA
  intro S hS hcond
  let L := log h
  let P := psIn (θ*L) L
  have hL0 : 0 < L := by unfold L; linarith
  have hL1 : 1 ≤ L := by unfold L; linarith
  have hm : mass P ≤ 99 / 100 * r :=
    psIn_mass hr hL (hp _ _ hA (mul_le_of_le_one_left hL0.le hθ1))
  have hsmall := small_exceptional (h := h) hL0 heta hθ hθL
  have hmany := many_exceptional (P := P) (fun _ hp => (mem_psIn.mp hp).1)
    (psIn_card_le hh _) hm hr
  have hgood := gathered_card (P := P) hL1 (le_refl (log h)) hr heta hηL
  refine le_trans (triple_cover ?_) (le_trans (add_le_add hsmall (add_le_add hmany hgood)) ?_)
  · intro d hd
    have ⟨hsq, hbal⟩ := hcond d hd
    by_cases hsm : logMass (psIn 0 (θ*L)) d ≤ η * L
    · by_cases hma : (hits P d).card ≤ r
      · exact Or.inr (Or.inr (in_gathered hL0 le_rfl heta hη hr
          (mem_Icc.mp (hS hd)).2 hsq hbal hsm hma))
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨hS hd, lt_of_not_ge hma⟩))
    · exact Or.inl (mem_filter.mpr ⟨hS hd, lt_of_not_ge hsm⟩)
  · rw [← add_mul, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold θ η
    linarith

end
end GLNTwists

/- Clearing denominators of points on the affine curve -/
namespace GLNTwists.MO
open Polynomial Finset
noncomputable section

def hom (f : Polynomial ℤ) (x : ℚ) : ℤ :=
  ∑ i ∈ range (f.natDegree + 1), f.coeff i * x.num^i * (x.den:ℤ)^(f.natDegree-i)

def height (x : ℚ) := max x.num.natAbs x.den

def weight (f : Polynomial ℤ) : ℕ :=
  ∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs

theorem hom_eq (f : Polynomial ℤ) (x : ℚ) :
    (hom f x : ℚ) = (x.den:ℚ)^f.natDegree * Polynomial.aeval x f := by
  rw [hom, aeval_def, eval₂_eq_sum_range, mul_sum, Int.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, algebraMap_int_eq, Int.coe_castRingHom]
  rw [← Rat.mul_den_eq_num x, mul_pow]
  have he : (x.den:ℚ)^i * (x.den:ℚ)^(f.natDegree-i) = (x.den:ℚ)^f.natDegree := by
    rw [← pow_add, Nat.add_sub_of_le hi']
  calc
    _ = (f.coeff i : ℚ) * x^i * ((x.den:ℚ)^i * (x.den:ℚ)^(f.natDegree-i)) := by ring
    _ = _ := by rw [he]; ring

theorem nonroot {f : Polynomial ℤ} (hi : Irreducible f) (hdeg : 1 < f.natDegree) (x : ℚ) :
    Polynomial.aeval x f ≠ 0 := by
  have hm : Irreducible (f.map (algebraMap ℤ ℚ)) :=
    (hi.isPrimitive (by omega)).irreducible_iff_irreducible_map_fraction_map.mp hi
  have hd : (f.map (algebraMap ℤ ℚ)).natDegree ≠ 1 := by
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ)]
    omega
  intro hr
  have hx : x ∈ (f.map (algebraMap ℤ ℚ)).roots := by
    rw [mem_roots hm.ne_zero, IsRoot, eval_map]
    exact hr
  rw [roots_eq_zero_of_irreducible_of_natDegree_ne_one hm hd] at hx
  simp at hx

theorem hom_ne_zero {f : Polynomial ℤ} (hi : Irreducible f) (hdeg : 1 < f.natDegree) (x : ℚ) :
    hom f x ≠ 0 := by
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have he : (hom f x : ℚ) ≠ 0 := (hom_eq _ _).trans_ne
    (mul_ne_zero (pow_ne_zero _ hd) (nonroot hi hdeg x))
  exact_mod_cast he

theorem hom_bound (f : Polynomial ℤ) (x : ℚ) :
    (hom f x).natAbs ≤ weight f * height x ^ f.natDegree := by
  rw [hom, weight, sum_mul]
  refine (Int.natAbs_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ height x ^ i * height x ^ (f.natDegree - i) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
        (Nat.pow_le_pow_left (le_max_right _ _) _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hi']

theorem denom_obstruction {f : Polynomial ℤ} {x : ℚ} {p : ℕ}
    (hpd : p ∣ x.den) (hph : p ∣ (hom f x).natAbs) :
    p ∣ f.leadingCoeff.natAbs := by
  rw [← Int.natCast_dvd, hom, sum_range_succ, tsub_self, pow_zero, mul_one] at hph
  have hlow : (p:ℤ) ∣ ∑ i ∈ range f.natDegree, f.coeff i * x.num^i * (x.den:ℤ)^(f.natDegree-i) := by
    apply Finset.dvd_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hd : (p:ℤ) ∣ (x.den:ℤ) := by exact_mod_cast hpd
    exact dvd_mul_of_dvd_right (dvd_pow hd (by omega)) _
  have hp : (p:ℤ) ∣ f.leadingCoeff * x.num^f.natDegree := (dvd_add_right hlow).mp hph
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_pow] at hp
  have hc := (Nat.Coprime.of_dvd_left hpd x.reduced.symm).pow_right f.natDegree
  exact hc.dvd_of_dvd_mul_right hp

end
end GLNTwists.MO

/- A prime outside the leading coefficient dividing the binary form gives a root -/
namespace GLNTwists.MO

open Polynomial Finset

theorem even_local {f : Polynomial ℤ} {x : ℚ} {p : ℕ}
    (hp : p.Prime) (hl : ¬ p ∣ f.leadingCoeff.natAbs) (hd : p ∣ (hom f x).natAbs) :
    ∃ n : ℤ, (p : ℤ) ∣ f.eval n := by
  let : Fact p.Prime := ⟨hp⟩
  have hden : (x.den : ZMod p) ≠ 0 := fun h =>
    hl (denom_obstruction ((ZMod.natCast_eq_zero_iff _ _).mp h) hd)
  let n : ℤ := ((x.num : ZMod p) / x.den).val
  have hn : (n : ZMod p) * x.den = x.num := by
    unfold n
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hden]
  refine ⟨n, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  have hz : (hom f x : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hd)
  have he : ((f.eval n : ℤ) : ZMod p) * (x.den : ZMod p)^f.natDegree = (hom f x : ZMod p) := by
    rw [eval_eq_sum_range, hom, Int.cast_sum, Int.cast_sum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rw [← hn, mul_pow]
    simp only [mul_assoc, ← pow_add, Nat.add_sub_of_le hi']
  exact (mul_eq_zero.mp (he.trans hz)).resolve_right (pow_ne_zero _ hden)

end GLNTwists.MO

/- Squarefree twists and the integral binary form -/
namespace GLNTwists.MO
open Polynomial Finset
noncomputable section

/-- On either side of the origin, write d for the absolute value of the twist. -/
def SignedSol (f : Polynomial ℤ) (d : ℕ) (x : ℚ) : Prop :=
  ∃ y : ℚ, f.aeval x = (d:ℚ) * y^2 ∨ f.aeval x = -(d:ℚ) * y^2

theorem rational_squarefree_int {z : ℤ} {d : ℕ} (hd : Squarefree d) (t : ℚ)
    (hz : (z:ℚ) = d * t^2 ∨ (z:ℚ) = -(d:ℚ) * t^2) :
    ∃ v : ℕ, z.natAbs = d * v^2 := by
  have he : z.natAbs * t.den^2 = d * t.num.natAbs^2 := by
    rcases hz with he | he
    · have ht : z * (t.den:ℤ)^2 = (d:ℤ) * t.num^2 := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        rw [he, ← Rat.mul_den_eq_num t]
        ring
      simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs ht
    · have ht : z * (t.den:ℤ)^2 = -(d:ℤ) * t.num^2 := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        rw [he, ← Rat.mul_den_eq_num t]
        ring
      simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs ht
  have hdvd : t.den^2 ∣ d := by
    apply ((t.reduced.symm.pow_left 2).pow_right 2).dvd_of_dvd_mul_right
    rw [← he]
    exact dvd_mul_left _ _
  have hone := Nat.isUnit_iff.mp (hd t.den (by simpa [pow_two] using hdvd))
  exact ⟨t.num.natAbs, by simpa [hone] using he⟩

theorem twist_integral {d : ℕ} {f : Polynomial ℤ} {x : ℚ} {z : ℤ} {n : ℕ}
    (hd : Squarefree d) (hs : SignedSol f d x) (hn : Even n)
    (he : (z:ℚ) = (x.den:ℚ)^n * f.aeval x) :
    ∃ t : ℕ, z.natAbs = d*t^2 := by
  obtain ⟨y, hy⟩ := hs
  obtain ⟨k, hk⟩ := hn
  apply rational_squarefree_int hd ((x.den:ℚ)^k * y)
  rw [he, hk, pow_add]
  rcases hy with hy | hy
  · left; rw [hy]; ring
  · right; rw [hy]; ring

def oddForm (f : Polynomial ℤ) (x : ℚ) : ℤ := (x.den:ℤ) * hom f x

theorem oddForm_eq (f : Polynomial ℤ) (x : ℚ) :
    (oddForm f x : ℚ) = (x.den:ℚ)^(f.natDegree+1) * f.aeval x := by
  rw [oddForm, Int.cast_mul, Int.cast_natCast, hom_eq, pow_succ]
  ring

theorem oddForm_nezero {f : Polynomial ℤ} (hi : Irreducible f) (hdeg : 1 < f.natDegree) (x : ℚ) :
    oddForm f x ≠ 0 := by
  exact mul_ne_zero (by exact_mod_cast x.den_nz) (hom_ne_zero hi hdeg x)

theorem oddForm_bound (f : Polynomial ℤ) (x : ℚ) :
    (oddForm f x).natAbs ≤ weight f * height x^(f.natDegree+1) := by
  rw [oddForm, Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
  refine (Nat.mul_le_mul (le_max_right _ _ : x.den ≤ height x) (hom_bound f x)).trans_eq ?_
  unfold height; ring

theorem oddForm_square {f : Polynomial ℤ} {x : ℚ} {d : ℕ} (ho : Odd f.natDegree)
    (hd : Squarefree d) (hs : SignedSol f d x) :
    ∃ t : ℕ, (oddForm f x).natAbs = d*t^2 := by
  obtain ⟨k, hk⟩ := ho
  apply twist_integral hd hs _ (oddForm_eq f x)
  exact ⟨k+1, by omega⟩

theorem squarefree_unique {d e t v : ℕ} (hd : Squarefree d) (he : Squarefree e)
    (ht : t ≠ 0) (hv : v ≠ 0) (h : d*t^2 = e*v^2) : d = e := by
  apply Nat.factorization_inj hd.ne_zero he.ne_zero
  apply Finsupp.ext
  intro p
  have hd' := (Nat.squarefree_iff_factorization_le_one hd.ne_zero).mp hd p
  have he' := (Nat.squarefree_iff_factorization_le_one he.ne_zero).mp he p
  have ha := congrArg (fun n : ℕ => n.factorization p) h
  simp only [Nat.factorization_mul hd.ne_zero (pow_ne_zero _ ht),
    Nat.factorization_mul he.ne_zero (pow_ne_zero _ hv), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at ha
  omega

theorem signed_unique {f : Polynomial ℤ} {x : ℚ} {d e : ℕ}
    (hi : Irreducible f) (hdeg : 1 < f.natDegree) (ho : Odd f.natDegree)
    (hd : Squarefree d) (he : Squarefree e)
    (hs : SignedSol f d x) (hs' : SignedSol f e x) : d = e := by
  obtain ⟨t, ht⟩ := oddForm_square ho hd hs
  obtain ⟨v, hv⟩ := oddForm_square ho he hs'
  have hne : (oddForm f x).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (oddForm_nezero hi hdeg x)
  have ht' : t ≠ 0 := by intro he; apply hne; rw [ht,he]; simp
  have hv' : v ≠ 0 := by intro he; apply hne; rw [hv,he]; simp
  exact squarefree_unique hd he ht' hv' (ht.symm.trans hv)

end
end GLNTwists.MO

/- Squarefree decomposition and the tail of large square divisors -/
namespace GLNTwists.MO
open Finset
open scoped Classical
noncomputable section

-- The next two lemmas are from @malexbrunken's reduction to squarefree twists.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-121104.R1.lean#L21-L54 (via LTS Wiki)
-- Credit: @malexbrunken
lemma exists_squarefree_mul_sq :
    ∀ m : ℕ, 0 < m → ∃ d k : ℕ, 0 < d ∧ 0 < k ∧ Squarefree d ∧ m = d * k ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hsf : Squarefree m
    · exact ⟨m, 1, hm, by decide, hsf, by ring⟩
    · rw [Squarefree] at hsf
      push Not at hsf
      obtain ⟨r, hr, hnu⟩ := hsf
      have hr_ne0 : r ≠ 0 := by
        intro h0
        subst h0
        simp only [mul_zero, zero_dvd_iff] at hr
        omega
      have hr_gt1 : 1 < r := by
        have hne1 : r ≠ 1 := fun h1 => hnu (h1 ▸ isUnit_one)
        omega
      obtain ⟨q, hq⟩ := hr
      have hq_pos : 0 < q := by
        by_contra h0
        have : q = 0 := by omega
        subst this
        simp at hq
        omega
      have hq_lt : q < m := by
        have hr2 : 2 ≤ r * r := by nlinarith
        nlinarith
      obtain ⟨d, k, hd, hk, hdsf, hqeq⟩ := ih q hq_lt hq_pos
      refine ⟨d, r * k, hd, Nat.mul_pos (by omega) hk, hdsf, ?_⟩
      rw [hq, hqeq]
      ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-121104.R1.lean#L55-L93 (via LTS Wiki)
-- Credit: @malexbrunken
private lemma telescoping_inv_sq_le (K h : ℕ) (hK : 1 ≤ K) :
    (∑ k ∈ Finset.Icc (K + 1) h, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 1 / (K : ℝ) := by
  by_cases hle : h < K + 1
  · have hemp : Finset.Icc (K + 1) h = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hstep : ∀ k ∈ Finset.Icc (K + 1) h,
        (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := by
        have := (Finset.mem_Icc.mp hk).1
        omega
      have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkm : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      rw [div_sub_div _ _ hkm.ne' hkr.ne']
      rw [show (1 : ℝ) * (k : ℝ) - ((k : ℝ) - 1) * 1 = 1 by ring]
      rw [div_le_div_iff₀ (sq_pos_of_pos hkr) (mul_pos hkm hkr)]
      nlinarith
    calc
      (∑ k ∈ Finset.Icc (K + 1) h, (1 : ℝ) / ((k : ℝ) ^ 2))
        ≤ ∑ k ∈ Finset.Icc (K + 1) h, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = 1 / (K : ℝ) - 1 / (h : ℝ) := by
          have hKh : K + 1 ≤ h := by omega
          clear hle hstep
          induction h, hKh using Nat.le_induction with
          | base =>
            simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_add, Nat.cast_one,
              add_sub_cancel_right]
          | succ n hn ih =>
            rw [Finset.sum_Icc_succ_top (by omega : K + 1 ≤ n + 1), ih]
            simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
            ring
      _ ≤ 1 / (K : ℝ) := by
          have hh : (0 : ℝ) ≤ 1 / (h : ℝ) := by positivity
          linarith

def largeSquare (h K : ℕ) : Finset ℕ :=
  (Icc 1 h).filter fun m => ∃ k : ℕ, K < k ∧ k ^ 2 ∣ m

lemma largeSquare_card (h K : ℕ) (hK : 1 ≤ K) :
    ((largeSquare h K).card : ℝ) ≤ (h:ℝ) / K := by
  let A (k : ℕ) := (Icc 1 h).filter (k^2 ∣ ·)
  have hs : largeSquare h K ⊆ (Icc (K+1) h).biUnion A := by
    intro m hm
    obtain ⟨hm, k, hk, hd⟩ := mem_filter.mp hm
    obtain ⟨hm1, hmh⟩ := mem_Icc.mp hm
    have hkh := (Nat.le_of_dvd hm1 hd).trans hmh
    have hkle : k ≤ h := by nlinarith
    exact mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk, hkle⟩, mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hmh⟩, hd⟩⟩
  refine le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum, div_eq_mul_one_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (telescoping_inv_sq_le K h hK) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [show (A k).card = h / k^2 from multiples_card _ _, mul_one_div]
  exact Nat.cast_div_le.trans_eq (by push_cast; rfl)

end
end GLNTwists.MO

/- Forcing a nearly balanced divisor from the reduced denominator -/
namespace GLNTwists.MO
open Real Polynomial Finset
noncomputable section

/-- A prime dividing the squarefree part of the denominator occurs with odd exponent.
If it does not divide the twist then it divides the leading coefficient. -/
theorem part_dvd {f : Polynomial ℤ} {x : ℚ} {d u v : ℕ} (hi : Irreducible f)
    (hdeg : 1 < f.natDegree) (ho : Odd f.natDegree) (hd : Squarefree d)
    (hs : SignedSol f d x) (hu : Squarefree u) (he : x.den = u * v^2) :
    u ∣ d * f.leadingCoeff.natAbs := by
  obtain ⟨t, ht⟩ := oddForm_square ho hd hs
  have ht0 : t ≠ 0 := by
    intro ht0
    apply Int.natAbs_ne_zero.mpr (oddForm_nezero hi hdeg x)
    simp only [ht, ht0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  have hv0 : v ≠ 0 := by
    intro hv0
    apply x.den_nz
    simp [he, hv0]
  have hF0 := Int.natAbs_ne_zero.mpr (hom_ne_zero hi hdeg x)
  have hl0 := Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hi.ne_zero)
  rw [oddForm, Int.natAbs_mul, Int.natAbs_natCast, he] at ht
  apply (Nat.factorization_le_iff_dvd hu.ne_zero (mul_ne_zero hd.ne_zero hl0)).mp
  intro p
  by_cases h0 : u.factorization p = 0
  · rw [h0]; exact Nat.zero_le _
  have hpu := Nat.dvd_of_factorization_pos h0
  have hpr : p.Prime := by
    by_contra hn
    exact h0 (Nat.factorization_eq_zero_of_not_prime _ hn)
  have h1 := (Nat.squarefree_iff_factorization_le_one hu.ne_zero).mp hu p
  refine h1.trans (hpr.factorization_pos_of_dvd (mul_ne_zero hd.ne_zero hl0) ?_)
  by_cases hpd : p ∣ d
  · exact dvd_mul_of_dvd_left hpd _
  apply dvd_mul_of_dvd_right
  apply denom_obstruction (x := x) (he ▸ dvd_mul_of_dvd_left hpu _)
  by_contra hpF
  have ha := congrArg (fun n : ℕ => n.factorization p) ht
  simp only [Nat.factorization_mul (mul_ne_zero hu.ne_zero (pow_ne_zero _ hv0)) hF0,
    Nat.factorization_mul hu.ne_zero (pow_ne_zero _ hv0),
    Nat.factorization_mul hd.ne_zero (pow_ne_zero _ ht0), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hpF,
    Nat.factorization_eq_zero_of_not_dvd hpd] at ha
  omega

theorem near_factor {f : Polynomial ℤ} {x : ℚ} {d : ℕ} (hi : Irreducible f)
    (hdeg : 1 < f.natDegree) (ho : Odd f.natDegree) (hd : Squarefree d)
    (hs : SignedSol f d x) :
    ∃ a b s v : ℕ, d = a * b ∧ x.den = a * s * v^2 ∧ s ≤ f.leadingCoeff.natAbs := by
  obtain ⟨u, v, _, _, hu, he⟩ := exists_squarefree_mul_sq _ x.den_pos
  obtain ⟨a, s, ha, hs', has⟩ := Nat.dvd_mul.mp (part_dvd hi hdeg ho hd hs hu he)
  obtain ⟨b, hb⟩ := ha
  have hl0 := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hi.ne_zero)
  exact ⟨a, b, s, v, hb, by rw [has, he], Nat.le_of_dvd hl0 hs'⟩

theorem balanced_of_typical {f : Polynomial ℤ} {x : ℚ} {d : ℕ} (hi : Irreducible f)
    (hdeg : 1 < f.natDegree) (ho : Odd f.natDegree) (hd : Squarefree d)
    (hs : SignedSol f d x) {η L : ℝ}
    (hd' : (1 - η/10)*L ≤ log d)
    (hden : (1/2 - η/10)*L ≤ log x.den)
    (hheight : log (height x) ≤ (1/2 + η/20)*L)
    (hlc : log f.leadingCoeff.natAbs ≤ (η/20)*L)
    (hsq : ∀ v : ℕ, v^2 ∣ x.den → log v ≤ (η/5)*L) :
    Bal L η d := by
  obtain ⟨a, b, s, v, hab, hden', hsl⟩ := near_factor hi hdeg ho hd hs
  have ha : a ≠ 0 := by intro h; exact hd.ne_zero (by rw [hab,h,zero_mul])
  have hb : b ≠ 0 := by intro h; exact hd.ne_zero (by rw [hab,h,mul_zero])
  have hsp : s ≠ 0 := by intro h; exact x.den_nz (by simp [hden',h])
  have hv : v ≠ 0 := by intro h; exact x.den_nz (by simp [hden',h])
  have ha0 : 0 < (a:ℝ) := by positivity
  have hb0 : 0 < (b:ℝ) := by positivity
  have hs0 : 0 < (s:ℝ) := by positivity
  have he := (Real.log_le_log hs0 (by exact_mod_cast hsl : (s:ℝ) ≤ f.leadingCoeff.natAbs)).trans hlc
  have hv' := hsq v (by rw [hden']; exact dvd_mul_left _ _)
  have hha : a ≤ height x := by
    refine le_trans ?_ (le_max_right _ _ : x.den ≤ height x)
    apply Nat.le_of_dvd x.den_pos
    rw [hden']
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hla := (Real.log_le_log ha0 (by exact_mod_cast hha : (a:ℝ) ≤ height x)).trans hheight
  rw [hab, Nat.cast_mul, Real.log_mul ha0.ne' hb0.ne'] at hd'
  rw [hden', Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul ha0.ne' hs0.ne', Real.log_pow] at hden
  push_cast at hden
  exact ⟨a, b, hab, by linarith, by linarith⟩

end
end GLNTwists.MO

/- The odd-degree height bound from the polynomial radical estimate -/
namespace GLNTwists.MO
open Polynomial Finset Real Filter Topology
noncomputable section

def OddHeightBound : Prop :=
  ∀ f : Polynomial ℤ, Irreducible f → 4 < f.natDegree → Odd f.natDegree →
      ∀ r : ℕ, 0 < r → ∃ C : ℕ, ∀ x : ℚ, ∀ z : ℤ, z ≠ 0 →
        (z : ℚ) = (x.den : ℚ)^(f.natDegree+1) * Polynomial.aeval x f →
        (max x.num.natAbs x.den)^((f.natDegree-1)*r) ≤ C * (∏ p ∈ z.natAbs.primeFactors, p)^(r+1)

theorem rad_square_le {z d t : ℕ} (hz : z ≠ 0) (he : z = d * t^2) :
    (∏ p ∈ z.primeFactors, p) ^ 2 ≤ d * z := by
  have hd : d ≠ 0 := fun h => hz (by simp [he,h])
  have ht : t ≠ 0 := fun h => hz (by simp [he,h])
  have hp : z.primeFactors = (d*t).primeFactors := by
    rw [he, Nat.primeFactors_mul hd (pow_ne_zero _ ht), Nat.primeFactors_pow t (by decide),
      Nat.primeFactors_mul hd ht]
  rw [hp]
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hd)
    (Nat.pos_of_ne_zero ht)) (Nat.prod_primeFactors_dvd _)) 2).trans_eq (by rw [he]; ring)

theorem height_power (heightBound : OddHeightBound) {f : Polynomial ℤ} (hi : Irreducible f)
    (hdeg : 4 < f.natDegree) (ho : Odd f.natDegree) (r : ℕ) (hr : 0 < r) :
    ∃ K : ℕ, 0 < K ∧ ∀ (h d : ℕ) (x : ℚ), d ≤ h → Squarefree d → SignedSol f d x →
      height x^((f.natDegree-1)*r*2) ≤ K * (h * height x^(f.natDegree+1))^(r+1) := by
  obtain ⟨C, hc⟩ := heightBound f hi hdeg ho r hr
  refine ⟨C^2 * weight f^(r+1) + 1, by omega, ?_⟩
  intro h d x hdh hd hs
  have hz := oddForm_nezero hi (by omega) x
  have he := hc x (oddForm f x) hz (oddForm_eq f x)
  obtain ⟨t, ht⟩ := oddForm_square ho hd hs
  have hrad := rad_square_le (Int.natAbs_ne_zero.mpr hz) ht
  have ht' := hrad.trans (Nat.mul_le_mul hdh (oddForm_bound f x))
  let R := ∏ p ∈ (oddForm f x).natAbs.primeFactors, p
  calc
    _ = (height x^((f.natDegree-1)*r))^2 := by rw [pow_mul]
    _ ≤ (C * R^(r+1))^2 := Nat.pow_le_pow_left he 2
    _ = C^2 * (R^2)^(r+1) := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (r+1)]
    _ ≤ C^2 * (h * (weight f * height x ^ (f.natDegree+1)))^(r+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht' _)
    _ = C^2 * weight f^(r+1) * (h * height x^(f.natDegree+1))^(r+1) := by
      rw [mul_left_comm h, mul_pow (weight f), mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

lemma height_log_arith {n r : ℕ} {η X L : ℝ} (hn : 4 < n)
    (hr : 3 + 50 / η < r) (hη : 0 < η) (hx : 0 ≤ X) (hL : 0 ≤ L)
    (he : (((n : ℝ) - 1) * r * 2) * X ≤ L + (r+1) * (L + (n+1) * X)) :
    X ≤ (1/2 + η/20) * L := by
  have hr' : (3:ℝ) < r := by linarith [show 0 < 50 / η by positivity]
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hk : 0 ≤ ((n:ℝ) - 5) * (r - 1 : ℝ) := mul_nonneg (by linarith) (by linarith)
  have h1 : (2*r-6) * X ≤ (r+2) * L := by linarith [mul_nonneg hk hx]
  have h2 : (50:ℝ) ≤ (r-3) * η := by
    apply le_of_lt
    exact (div_lt_iff₀ hη).mp (by linarith)
  have h3 : (r+2:ℝ) ≤ (2*r-6) * (1/2 + η/20) := by linarith
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 2*(r:ℝ)-6)
  linarith [mul_le_mul_of_nonneg_right h3 hL]

lemma log_height (heightBound : OddHeightBound) {f : Polynomial ℤ} (hi : Irreducible f)
    (hdeg : 4 < f.natDegree) (ho : Odd f.natDegree) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ h : ℕ in atTop, ∀ (d : ℕ) (x : ℚ), d ≤ h → Squarefree d → SignedSol f d x →
      log (height x) ≤ (1/2 + η/20) * log h := by
  obtain ⟨r, hr⟩ := exists_nat_gt (3 + 50 / η)
  have hr0 : 0 < r := by exact_mod_cast (show 0 < 3 + 50 / η by positivity).trans hr
  obtain ⟨K, hK, hpow⟩ := height_power heightBound hi hdeg ho r hr0
  filter_upwards [eventually_ge_atTop K] with h hh
  intro d x hd hsq hs
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hK.trans_le hh
  have hx1 : (1:ℝ) ≤ height x := by
    exact_mod_cast x.den_pos.trans_le (le_max_right _ _)
  have hhr : (0:ℝ) < h := by linarith
  have hxr : (0:ℝ) < height x := by linarith
  have hl := (hpow h d x hd hsq hs).trans (Nat.mul_le_mul_right _ hh)
  have h1 := Real.log_le_log
    (by positivity : (0:ℝ) < (height x:ℝ)^((f.natDegree-1)*r*2))
    (by exact_mod_cast hl :
       (height x:ℝ)^((f.natDegree-1)*r*2) ≤ h * (h * (height x:ℝ)^(f.natDegree+1))^(r+1))
  rw [log_mul hhr.ne' (by positivity), log_pow, log_pow, log_mul hhr.ne' (by positivity), log_pow,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ f.natDegree)] at h1
  push_cast at h1
  exact height_log_arith hdeg hr hη (log_nonneg hx1) (log_nonneg hh1) h1

end
end GLNTwists.MO

/- The even-degree case by local obstructions and the second moment -/
namespace GLNTwists.MO
open Polynomial Finset Real Filter Topology
open scoped Classical
noncomputable section

def sfTwists (f : Polynomial ℤ) (h : ℕ) :=
  (Icc 1 h).filter fun d => Squarefree d ∧ ∃ x : ℚ, SignedSol f d x

theorem no_hit {f : Polynomial ℤ} (he : Even f.natDegree)
    {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ ¬ p ∣ f.leadingCoeff.natAbs ∧
      ∀ x : ℤ, ¬ (p:ℤ) ∣ f.eval x)
    {d h : ℕ} (hd : d ∈ sfTwists f h) :
    hits P d = ∅ := by
  obtain ⟨_, hsq, x, hx⟩ := mem_filter.mp hd
  obtain ⟨t, ht⟩ := twist_integral hsq hx he (hom_eq f x)
  apply eq_empty_iff_forall_notMem.mpr
  intro p hpd
  obtain ⟨hpP, hpd⟩ := mem_filter.mp hpd
  obtain ⟨hp, hl, hno⟩ := hP p hpP
  have hdvd : p ∣ (hom f x).natAbs := by rw [ht]; exact dvd_mul_of_dvd_left hpd _
  obtain ⟨n, hn⟩ := even_local hp hl hdvd
  exact hno n hn

theorem even_sparse {f : Polynomial ℤ} (hi : Irreducible f) (hdeg : 1 < f.natDegree)
    (he : Even f.natDegree) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ((sfTwists f h).card:ℝ) ≤ ε * h := by
  obtain ⟨P, hP, hp⟩ := no_root_primes f hi hdeg (3/ε)
  change 3 / ε < mass P at hp
  have hm : 0 < mass P := (by positivity : 0 < 3/ε).trans hp
  filter_upwards [eventually_ge_atTop P.card] with h hh
  let w (d : ℕ) := (((hits P d).card : ℝ) - mass P)^2
  have hw (d : ℕ) (hd : d ∈ sfTwists f h) : mass P^2 ≤ w d := by
    simp [w, no_hit he hP hd]
  have hvar := variance (fun p hp => (hP p hp).1) hh
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hm)
  refine (markov_count _ w _ (filter_subset _ _) (fun _ => sq_nonneg _) hw).trans (hvar.trans ?_)
  have ht : 3 ≤ mass P * ε := ((div_lt_iff₀ hε).mp hp).le
  calc
    _ = 3 * ((h:ℝ) * mass P) := by ring
    _ ≤ (mass P * ε) * (h * mass P) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring

end
end GLNTwists.MO

/- Counting small denominators and large square divisors of denominators -/
namespace GLNTwists.MO
open Polynomial Finset Real Filter Topology
open scoped Classical
noncomputable section

def inBox (f : Polynomial ℤ) (h N : ℕ) (D : Finset ℕ) :=
  (sfTwists f h).filter fun d =>
    ∃ x : ℚ, SignedSol f d x ∧ x.num.natAbs ≤ N ∧ x.den ∈ D

theorem inBox_card {f : Polynomial ℤ} (hi : Irreducible f)
    (hdeg : 1 < f.natDegree) (ho : Odd f.natDegree)
    (h N : ℕ) (D : Finset ℕ) :
    ((inBox f h N D).card : ℝ) ≤ (2 * N + 1) * (D.card:ℝ) := by
  let S := inBox f h N D
  have hex : ∀ d ∈ S, ∃ x : ℚ, SignedSol f d x ∧ x.num.natAbs ≤ N ∧ x.den ∈ D :=
    fun _ hd => (mem_filter.mp hd).2
  choose! x hx hn hd using hex
  have hsf {d : ℕ} (hd : d ∈ S) : Squarefree d :=
    (mem_filter.mp (mem_filter.mp hd).1).2.1
  let F (d : ℕ) := ((x d).num, (x d).den)
  let I := Icc (-(N:ℤ)) (N:ℤ)
  have hmap : Set.MapsTo F S ↑(I ×ˢ D : Finset (ℤ × ℕ)) := by
    intro d hd'
    have hb := hn d hd'
    change ((x d).num, (x d).den) ∈ I ×ˢ D
    exact mem_product.mpr ⟨mem_Icc.mpr (by omega), hd d hd'⟩
  have hinj : Set.InjOn F S := by
    intro d hd e he hde
    have heq : x d = x e := Rat.ext (congrArg Prod.fst hde) (congrArg Prod.snd hde)
    exact signed_unique hi hdeg ho (hsf hd) (hsf he) (hx d hd) (by rw [heq]; exact hx e he)
  have hcard := card_le_card_of_injOn F hmap hinj
  have hnI : I.card = 2 * N + 1 := by
    rw [show I = Icc (-(N:ℤ)) (N:ℤ) from rfl, Int.card_Icc]
    omega
  rw [card_product, hnI] at hcard
  exact_mod_cast hcard

def badDen (H T h : ℝ) :=
  (Icc 1 ⌊h / (H*T)⌋₊) ∪ largeSquare ⌊H⌋₊ ⌊T^4⌋₊

theorem badDen_card {H T h : ℝ} (hH : 1 ≤ H) (hT : 2 ≤ T)
    (hh : 0 < h) (he : H^2 = h*T^2) :
    ((badDen H T h).card : ℝ) ≤ 2 * h / (H*T) := by
  have hH0 := one_pos.trans_le hH
  have hT0 : 0 < T := by linarith
  have ht1 : 1 ≤ T^3 := one_le_pow₀ (by linarith)
  have ht2 : T^3 ≤ (⌊T^4⌋₊:ℝ) := by
    have ha := mul_le_mul_of_nonneg_left hT (show 0 ≤ T^3 by positivity)
    linarith [Nat.lt_floor_add_one (T^4)]
  have ht3 : 1 ≤ ⌊T^4⌋₊ := by exact_mod_cast ht1.trans ht2
  unfold badDen
  refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
  rw [Nat.cast_add, Nat.card_Icc, Nat.add_sub_cancel]
  have hlarge : ((largeSquare ⌊H⌋₊ ⌊T^4⌋₊).card : ℝ) ≤ h / (H*T) := by
    refine (largeSquare_card _ _ ht3).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) ht2).trans ?_
    refine (div_le_div_of_nonneg_right (Nat.floor_le hH0.le) (by positivity)).trans_eq ?_
    field_simp
    rw [he, mul_comm]
  rw [mul_div_assoc]
  linarith [Nat.floor_le (show 0 ≤ h / (H*T) by positivity)]

theorem badBox_card {f : Polynomial ℤ} (hi : Irreducible f)
    (hdeg : 1 < f.natDegree) (ho : Odd f.natDegree)
    {H T : ℝ} {h : ℕ} (hH : 1 ≤ H) (hT : 2 ≤ T)
    (hh : 0 < (h:ℝ)) (he : H^2 = (h:ℝ)*T^2) :
    ((inBox f h ⌊H⌋₊ (badDen H T h)).card : ℝ) ≤ 6 * h / T := by
  have hH0 := one_pos.trans_le hH
  have hT0 : 0 < T := by linarith
  refine (inBox_card hi hdeg ho _ _ _).trans ?_
  have hb : 2 * (⌊H⌋₊:ℝ) + 1 ≤ 3*H := by linarith [Nat.floor_le hH0.le]
  refine (mul_le_mul hb (badDen_card hH hT hh he) (by positivity) (by positivity)).trans_eq ?_
  field_simp
  ring

end
end GLNTwists.MO

/- The odd-degree case and the resulting estimate for squarefree twists -/
namespace GLNTwists.MO
open Polynomial Finset Real Filter Topology
open scoped Classical
noncomputable section

private lemma outside_box {f : Polynomial ℤ} {h d : ℕ} {H T η : ℝ}
    (hi : Irreducible f) (hdeg : 1 < f.natDegree) (ho : Odd f.natDegree)
    (hη : 0 < η) (hT : 0 < T) (hH : 0 < H) (hh : 1 ≤ (h:ℝ))
    (hH' : log H = (1/2 + η/20)*log h) (hT' : log T = (η/20)*log h)
    (hlc : log f.leadingCoeff.natAbs ≤ η/20*log h)
    (hheight : ∀ (d : ℕ) (x : ℚ), d ≤ h → Squarefree d → SignedSol f d x →
      log (height x) ≤ (1/2 + η/20) * log h)
    (hs : d ∈ sfTwists f h) (hd : h / T < d)
    (hbox : d ∉ inBox f h ⌊H⌋₊ (badDen H T h)) : Bal (log h) η d := by
  obtain ⟨hme, hsq, x, hx⟩ := mem_filter.mp hs
  have hht := hheight d x (mem_Icc.mp hme).2 hsq hx
  have hh0 := one_pos.trans_le hh
  have h1 : height x ≤ ⌊H⌋₊ := by
    have hpos : 0 < (height x:ℝ) := by exact_mod_cast x.den_pos.trans_le (le_max_right _ _)
    exact (Nat.le_floor_iff hH.le).mpr
      ((Real.log_le_log_iff hpos hH).mp (hht.trans_eq hH'.symm))
  have hv : x.den ∉ badDen H T h := by
    intro hv
    exact hbox (mem_filter.mpr ⟨hs, x, hx, (le_max_left _ _).trans h1, hv⟩)
  rw [badDen, mem_union, not_or] at hv
  refine balanced_of_typical hi hdeg ho hsq hx ?_ ?_ hht hlc ?_
  · have hd' := Real.log_le_log (by positivity : 0 < h / T) hd.le
    rw [log_div hh0.ne' hT.ne', hT'] at hd'
    linarith [mul_nonneg hη.le (Real.log_nonneg hh)]
  · have he : ⌊h/(H*T)⌋₊ < x.den := by
      by_contra! hle
      exact hv.1 (mem_Icc.mpr ⟨x.den_pos, hle⟩)
    have hb := (Nat.floor_lt (by positivity : 0 ≤ h/(H*T))).mp he
    have hl := Real.log_le_log (by positivity : 0 < h/(H*T)) hb.le
    rw [log_div hh0.ne' (by positivity), log_mul hH.ne' hT.ne', hH', hT'] at hl
    linarith
  · intro v hdv
    have hv0 : v ≠ 0 := by
      intro hv0
      simp [hv0, x.den_nz] at hdv
    have hv1 : v ≤ ⌊T^4⌋₊ := by
      by_contra! hgt
      exact hv.2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨x.den_pos, (le_max_right _ _).trans h1⟩, v, hgt, hdv⟩)
    have hl := Real.log_le_log (by positivity : 0 < (v:ℝ))
      ((Nat.le_floor_iff (by positivity : 0 ≤ T^4)).mp hv1)
    rw [log_pow, hT'] at hl
    push_cast at hl
    linarith

private lemma odd_sparse_at {f : Polynomial ℤ} {h : ℕ} {η ε : ℝ}
    (hi : Irreducible f) (hdeg : 1 < f.natDegree) (ho : Odd f.natDegree)
    (hη : 0 < η) (hε : 0 < ε) (hh : 1 ≤ (h:ℝ))
    (hT : 2 ≤ exp ((η/20)*log h)) (hT' : 14/ε ≤ exp ((η/20)*log h))
    (hlc : log f.leadingCoeff.natAbs ≤ η/20*log h)
    (hheight : ∀ (d : ℕ) (x : ℚ), d ≤ h → Squarefree d → SignedSol f d x →
      log (height x) ≤ (1/2 + η/20) * log h)
    (hbal : ∀ S : Finset ℕ, S ⊆ Icc 1 h →
      (∀ d ∈ S, Squarefree d ∧ Bal (log h) η d) → (S.card : ℝ) ≤ ε/2 * h) :
    ((sfTwists f h).card:ℝ) ≤ ε * h := by
  let H := exp ((1/2 + η/20)*log h)
  let T := exp ((η/20)*log h)
  have hT0 : 0 < T := exp_pos _
  have hH0 : 0 < H := exp_pos _
  have hH : 1 ≤ H :=
    Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (Real.log_nonneg hh))
  have hh0 := one_pos.trans_le hh
  have he : H^2 = (h:ℝ)*T^2 := by
    unfold H T
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    conv_rhs => lhs; rw [← Real.exp_log hh0]
    rw [← exp_add]
    congr 1
    push_cast
    ring
  have hbad := badBox_card hi hdeg ho hH hT hh0 he
  let B := (sfTwists f h).filter (Bal (log h) η)
  have hb : (B.card : ℝ) ≤ ε/2*h := hbal B
    ((filter_subset _ _).trans (filter_subset _ _))
    (fun _ hd => ⟨(mem_filter.mp (mem_filter.mp hd).1).2.1, (mem_filter.mp hd).2⟩)
  have hs : ((Icc 1 ⌊h / T⌋₊).card:ℝ) ≤ h / T := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  refine le_trans (triple_cover ?_) (le_trans (add_le_add hs (add_le_add hbad hb)) ?_)
  · intro d hd
    by_cases hd' : (d:ℝ) ≤ h / T
    · exact Or.inl (mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,
        (Nat.le_floor_iff (by positivity)).mpr hd'⟩)
    by_cases hbox : d ∈ inBox f h ⌊H⌋₊ (badDen H T h)
    · exact Or.inr (Or.inl hbox)
    exact Or.inr (Or.inr (mem_filter.mpr ⟨hd,
      outside_box hi hdeg ho hη hT0 hH0 hh (log_exp _) (log_exp _)
        hlc hheight hd (lt_of_not_ge hd') hbox⟩))
  · have h14 : 14 ≤ T * ε := (div_le_iff₀ hε).mp hT'
    apply le_of_mul_le_mul_right _ hT0
    rw [add_mul, add_mul, div_mul_cancel₀ _ hT0.ne', div_mul_cancel₀ _ hT0.ne']
    linarith [mul_le_mul_of_nonneg_right h14 hh0.le]

/-- The degree-five case needs both the ABC height estimate and the fact that,
outside a small set of rationals, the denominator forces a nearly balanced divisor. -/
theorem odd_sparse (heightBound : OddHeightBound) {f : Polynomial ℤ} (hi : Irreducible f)
    (hdeg : 4 < f.natDegree) (ho : Odd f.natDegree) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ((sfTwists f h).card:ℝ) ≤ ε * h := by
  obtain ⟨η, heta, _, hbal⟩ := balanced_sparse (by positivity : 0 < ε/2)
  have hlog : Tendsto (fun h : ℕ => log h) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL := hlog.const_mul_atTop (by positivity : 0 < η/20)
  have hT := Real.tendsto_exp_atTop.comp hL
  filter_upwards [eventually_ge_atTop 1, hL.eventually (eventually_ge_atTop (log f.leadingCoeff.natAbs)),
    hT.eventually (eventually_ge_atTop 2), hT.eventually (eventually_ge_atTop (14/ε)),
    log_height heightBound hi hdeg ho heta, hbal] with h hh hlc ht ht' hheight hb
  exact odd_sparse_at hi (by omega) ho heta hε (by exact_mod_cast hh) ht ht' hlc hheight hb

theorem sf_sparse (heightBound : OddHeightBound) {f : Polynomial ℤ} (hi : Irreducible f)
    (hdeg : 4 < f.natDegree) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ((sfTwists f h).card:ℝ) ≤ ε * h := by
  rcases Nat.even_or_odd f.natDegree with he | ho
  · exact even_sparse hi (by omega) he hε
  · exact odd_sparse heightBound hi hdeg ho hε

end
end GLNTwists.MO

/- Passage to all signed integral twists -/
namespace GLNTwists.MO
open Polynomial Finset Real Filter Topology
open OMA.S_mo_121104 (solubleTwists)
open scoped Classical
noncomputable section

def unsignedCover (f : Polynomial ℤ) (h K : ℕ) :=
  ((Icc 1 K ×ˢ sfTwists f h).image fun kd => kd.2 * kd.1^2) ∪ largeSquare h K

theorem abs_in_cover {f : Polynomial ℤ} {h : ℕ} {n : ℤ}
    (hn : n ∈ solubleTwists f h) (hn0 : n ≠ 0) (K : ℕ) :
    n.natAbs ∈ unsignedCover f h K := by
  obtain ⟨hnh, x, y, hy⟩ := mem_filter.mp hn
  obtain ⟨hmin, hmax⟩ := mem_Icc.mp hnh
  have hm : n.natAbs ≤ h := by omega
  have hpos := Int.natAbs_pos.mpr hn0
  obtain ⟨d, k, hd, hk, hsf, hdke⟩ := exists_squarefree_mul_sq _ hpos
  by_cases hK : k ≤ K
  · apply mem_union.mpr
    left
    refine mem_image.mpr ⟨(k,d), mem_product.mpr ⟨mem_Icc.mpr ⟨hk,hK⟩, ?_⟩, hdke.symm⟩
    have hdh := (Nat.le_of_dvd hpos (by rw [hdke]; exact dvd_mul_right d _) : d ≤ n.natAbs).trans hm
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, hdh⟩, hsf, x, (k:ℚ)*y, ?_⟩
    rcases Int.natAbs_eq_iff.mp hdke with he | he
    · left
      rw [hy, he]
      push_cast
      ring
    · right
      rw [hy, he]
      push_cast
      ring
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, hm⟩,
      k, lt_of_not_ge hK, by rw [hdke]; exact dvd_mul_left _ _⟩))

theorem soluble_card (f : Polynomial ℤ) (h K : ℕ) (hK : 1 ≤ K) :
    ((solubleTwists f h).card:ℝ) ≤
      1 + 2 * (K * ((sfTwists f h).card:ℝ) + h / (K:ℝ)) := by
  let U := unsignedCover f h K
  let P := U.image fun (n:ℕ) => (n:ℤ)
  let N := U.image fun (n:ℕ) => -(n:ℤ)
  have hc : ((solubleTwists f h).card:ℝ) ≤ ({0}:Finset ℤ).card + (P.card + (N.card:ℝ)) := by
    apply triple_cover
    intro n hn
    by_cases hn0 : n = 0
    · left; simp [hn0]
    have hu := abs_in_cover hn hn0 K
    rcases Int.natAbs_eq_iff.mp (rfl : n.natAbs = n.natAbs) with he | he
    · exact Or.inr (Or.inl (mem_image.mpr ⟨_, hu, he.symm⟩))
    · exact Or.inr (Or.inr (mem_image.mpr ⟨_, hu, he.symm⟩))
  have hU : (U.card:ℝ) ≤ K * ((sfTwists f h).card:ℝ) + h / (K:ℝ) := by
    refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
    rw [Nat.cast_add]
    refine add_le_add ?_ (largeSquare_card h K hK)
    refine le_trans (Nat.cast_le.mpr card_image_le) ?_
    rw [card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul]
  have hP : (P.card:ℝ) ≤ U.card := Nat.cast_le.mpr card_image_le
  have hN : (N.card:ℝ) ≤ U.card := Nat.cast_le.mpr card_image_le
  rw [card_singleton, Nat.cast_one] at hc
  linarith

theorem twists_sparse (heightBound : OddHeightBound) :
    ∀ f : Polynomial ℤ, Irreducible f → 4 < f.natDegree →
      Tendsto (fun h : ℕ => ((solubleTwists f h).card : ℝ) / (2 * (h : ℝ) + 1))
        atTop (𝓝 0) := by
  intro f hi hdeg
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (8/ε)
  have hK0 := (by positivity : 0 < 8/ε).trans hK
  have hK1 : 1 ≤ K := Nat.cast_pos.mp hK0
  have hKε := (div_lt_iff₀ hε).mp hK
  filter_upwards [eventually_ge_atTop K, sf_sparse heightBound hi hdeg (by positivity : 0 < ε / (8*K))]
    with h hh hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
  have h₀ := soluble_card f h K hK1
  have h₁ : K * ((sfTwists f h).card:ℝ) ≤ ε * h / 8 := by
    exact (mul_le_mul_of_nonneg_left hs hK0.le).trans_eq (by field_simp)
  have h₂ : (h:ℝ) / K ≤ ε * h / 8 := by
    rw [div_le_div_iff₀ hK0 (by norm_num : (0:ℝ) < 8)]
    linarith [mul_le_mul_of_nonneg_right hKε.le (Nat.cast_nonneg h)]
  have h₃ : (K:ℝ) ≤ h := by exact_mod_cast hh
  linarith [mul_le_mul_of_nonneg_right h₃ hε.le]

end
end GLNTwists.MO


open Filter Topology

theorem OMA.solution : OMA.R_mo_121104_R2.H3 := by
  intro heights f hi hd ε hε
  have hs := GLNTwists.MO.twists_sparse heights f hi hd
  rw [Metric.tendsto_nhds] at hs
  filter_upwards [hs ε hε] with h hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)] at hh
  exact hh
