import OMAReductions.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R2_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree

/-
Proof of `PrimesAndPerfectSquares.infinite_prime_sq_add_one.R2.H1.R1.H2`.
Author: Xavier Butler (with AI research assistance).

Let `ρ(d) = d.count (fun n => d ∣ n^2 + 1)` and `a(d) = μ(d) * ρ(d)`.
We prove that the Dirichlet series `F_a(t) = ∑'_{d ≥ 1} a(d) d^{-(1+t)}` satisfies
`F_a(t) / t → c` as `t → 0^+` for an explicit constant `c ≥ 3 / 4`:
1. Via the Chinese Remainder Theorem (`ZMod.chineseRemainder`) and quadratic reciprocity for `-1`
   (`ZMod.exists_sq_eq_neg_one_iff`), `ρ` is multiplicative with `ρ(2) = 1`, `ρ(p) = 2` for
   `p ≡ 1 (mod 4)`, and `ρ(p) = 0` for `p ≡ 3 (mod 4)`.
2. Let `χ₄` be the primitive character mod `4`, `r₂ = 1 * χ₄`, and `b = a * r₂` (Dirichlet
   convolution). Then `b` is multiplicative, vanishes on `2^k` (`k ≥ 1`) and on every prime `p`,
   equals `1 - k` on `p^k` (`p ≡ 1 (mod 4), k ≥ 1`), and equals `[Even k]` on `p^k`
   (`p ≡ 3 (mod 4)`).
3. A finite-prime Euler product bound gives `∑'_{n ≥ 1} |b(n)| / n ≤ (9/8)*(17/16)*(8/7) = 153/112`,
   hence `B(0) := ∑'_{n ≥ 1} b(n) / n ≥ 2 * (1 + 1/9) - 153/112 = 863/1008` and `B(t) → B(0)` as
   `t → 0^+` by dominated convergence.
4. For every `t > 0`, absolute convergence of Dirichlet convolutions yields
   `F_a(t) * ζ(1 + t) * L(1 + t, χ₄) = B(t)`. Elementary telescoping bounds give
   `1 ≤ t * ζ(1 + t) ≤ 1 + t`, while pairing consecutive odd terms gives
   `L(1 + t, χ₄) → L(1, χ₄) ∈ [2/3, 13/15]`. Thus
   `F_a(t) / t → c := B(0) / L(1, χ₄) ≥ (863/1008) / (13/15) = 4315/4368 ≥ 3/4`.
-/

namespace Landau4DirichletH2

open Finset ArithmeticFunction Filter
open scoped Topology

/-
Part 1: Multiplicativity and prime values of `ρ`, `a`, `χ₄`, `r₂`, `b`.
-/

private def rho (d : ℕ) : ℕ :=
  d.count (fun n => d ∣ n ^ 2 + 1)

private lemma rho_zero : rho 0 = 0 := by
  simp [rho]

private lemma rho_one : rho 1 = 1 := by
  decide

private lemma rho_two : rho 2 = 1 := by
  decide

private lemma rho_eq_zmod_card (d : ℕ) [NeZero d] :
    rho d = (Finset.univ.filter (fun x : ZMod d => x ^ 2 + 1 = 0)).card := by
  unfold rho
  rw [Nat.count_eq_card_filter_range]
  refine Finset.card_bij (fun n _ => (n : ZMod d)) ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcast : ((n ^ 2 + 1 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hn.2
    push_cast at hcast
    exact hcast
  · intro n₁ hn₁ n₂ hn₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hn₁ hn₂
    have h1 : (n₁ : ZMod d).val = n₁ := ZMod.val_natCast_of_lt hn₁.1
    have h2 : (n₂ : ZMod d).val = n₂ := ZMod.val_natCast_of_lt hn₂.1
    rw [← h1, ← h2, heq]
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt x, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hx.2

private lemma rho_mul_coprime {m n : ℕ} (hcop : m.Coprime n) :
    rho (m * n) = rho m * rho n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [rho_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [rho_zero]
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero hm hn⟩
  rw [rho_eq_zmod_card (m * n), rho_eq_zmod_card m, rho_eq_zmod_card n, ← Finset.card_product]
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    have h0 : e (x ^ 2 + 1) = 0 := by rw [hx.2, _root_.map_zero]
    rw [map_add, map_pow, map_one] at h0
    exact ⟨⟨Finset.mem_univ _, congrArg Prod.fst h0⟩, ⟨Finset.mem_univ _, congrArg Prod.snd h0⟩⟩
  · intro x₁ _ x₂ _ h
    exact e.injective h
  · intro p hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, e.injective ?_⟩
    rw [map_add, map_pow, map_one, _root_.map_zero, e.apply_symm_apply]
    exact Prod.ext hp.1.2 hp.2.2

private lemma rho_prime_mod_three {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) : rho p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [rho_eq_zmod_card p, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  have hsq : IsSquare (-1 : ZMod p) := ⟨x, by rw [← sq]; exact (eq_neg_of_add_eq_zero_left hx).symm⟩
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) h3

private lemma rho_prime_mod_one {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) : rho p = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [rho_eq_zmod_card p]
  have hne3 : p % 4 ≠ 3 := by omega
  obtain ⟨r, hr⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr hne3
  have hr2 : r ^ 2 = -1 := by rw [sq]; exact hr.symm
  have hrne : r ≠ -r := by
    intro h
    have h2r : (2 : ZMod p) * r = 0 := by linear_combination h
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
      have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
      have hp2 : 2 ≤ p := hp.two_le
      omega
    have hr0 : r = 0 := (mul_eq_zero.mp h2r).resolve_left h2ne
    rw [hr0, zero_pow (by omega)] at hr2
    exact one_ne_zero (neg_eq_zero.mp hr2.symm)
  have hset : Finset.univ.filter (fun x : ZMod p => x ^ 2 + 1 = 0) = {r, -r} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      have hdiff : (x - r) * (x + r) = 0 := by
        calc (x - r) * (x + r) = x ^ 2 - r ^ 2 := by ring
          _ = x ^ 2 + 1 := by rw [hr2]; ring
          _ = 0 := hx
      rcases mul_eq_zero.mp hdiff with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    · rintro (rfl | rfl)
      · rw [hr2]; ring
      · rw [neg_sq, hr2]; ring
  rw [hset, Finset.card_pair hrne]

private lemma rho_prime_le_two {p : ℕ} (hp : p.Prime) : rho p ≤ 2 := by
  by_cases h2 : p = 2
  · subst h2; rw [rho_two]; omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod4 with h1 | h3
  · rw [rho_prime_mod_one hp h1]
  · rw [rho_prime_mod_three hp h3]; omega

private def aAF : ArithmeticFunction ℝ :=
  ⟨fun d => (moebius d : ℝ) * (rho d : ℝ), by simp [rho_zero]⟩

private lemma aAF_apply (d : ℕ) : aAF d = (moebius d : ℝ) * (rho d : ℝ) := rfl

private lemma aAF_isMult : aAF.IsMultiplicative := by
  refine ⟨by simp [aAF, rho_one], fun {m n} hcop => ?_⟩
  simp only [aAF_apply]
  have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  have hr := rho_mul_coprime hcop
  rw [hm, hr]
  push_cast
  ring

private lemma abs_aAF_le_card_divisors (d : ℕ) : |aAF d| ≤ (d.divisors.card : ℝ) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  by_cases hsf : Squarefree d
  · have hrho : rho d ≤ d.divisors.card := by
      have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
          rho (∏ p ∈ S, p) ≤ (∏ p ∈ S, p).divisors.card := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp [rho_one]
        | @insert p s hps ih =>
          intro hpr
          have hp : p.Prime := hpr p (Finset.mem_insert_self p s)
          have hs : ∀ q ∈ s, q.Prime := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
          have hcop : p.Coprime (∏ q ∈ s, q) := by
            refine Nat.Coprime.prod_right fun q hq => ?_
            exact hp.coprime_iff_not_dvd.mpr fun hdvd =>
              hps ((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hdvd ▸ hq)
          rw [Finset.prod_insert hps, rho_mul_coprime hcop,
              hcop.card_divisors_mul, hp.divisors, Finset.card_pair hp.ne_one.symm]
          exact Nat.mul_le_mul (rho_prime_le_two hp) (ih hs)
      have heq : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsf
      rw [← heq]
      exact hprod d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rw [aAF_apply, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (rho d : ℝ) from Nat.cast_nonneg _)]
    have hmu : |(moebius d : ℝ)| ≤ 1 := by
      rw [moebius_apply_of_squarefree hsf]
      simp
    calc |(moebius d : ℝ)| * (rho d : ℝ) ≤ 1 * (rho d : ℝ) :=
          mul_le_mul_of_nonneg_right hmu (Nat.cast_nonneg _)
      _ = (rho d : ℝ) := one_mul _
      _ ≤ (d.divisors.card : ℝ) := by exact_mod_cast hrho
  · rw [aAF_apply, moebius_eq_zero_of_not_squarefree hsf]
    simp only [Int.cast_zero, zero_mul, abs_zero]
    exact Nat.cast_nonneg _

private def oneAF : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else 1, rfl⟩

private lemma oneAF_isMult : oneAF.IsMultiplicative := by
  refine ⟨by simp [oneAF], fun {m n} _ => ?_⟩
  by_cases hm : m = 0
  · subst hm; simp [oneAF]
  by_cases hn : n = 0
  · subst hn; simp [oneAF]
  simp [oneAF, hm, hn]

private def chi4 (n : ℕ) : ℝ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

private lemma chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  unfold chi4
  have h : (m * n) % 4 = (m % 4 * (n % 4)) % 4 := Nat.mul_mod m n 4
  rw [h]
  have hm : m % 4 < 4 := Nat.mod_lt m (by omega)
  have hn : n % 4 < 4 := Nat.mod_lt n (by omega)
  interval_cases (m % 4) <;> interval_cases (n % 4) <;> norm_num

private lemma abs_chi4_le_one (n : ℕ) : |chi4 n| ≤ 1 := by
  unfold chi4
  by_cases h1 : n % 4 = 1
  · rw [if_pos h1]; norm_num
  rw [if_neg h1]
  by_cases h3 : n % 4 = 3
  · rw [if_pos h3]; norm_num
  rw [if_neg h3]; norm_num

private def chi4AF : ArithmeticFunction ℝ :=
  ⟨chi4, by simp [chi4]⟩

private lemma chi4AF_isMult : chi4AF.IsMultiplicative := by
  refine ⟨by simp [chi4AF, chi4], fun {m n} _ => chi4_mul m n⟩

private def r2AF : ArithmeticFunction ℝ := oneAF * chi4AF

private lemma r2AF_isMult : r2AF.IsMultiplicative :=
  oneAF_isMult.mul chi4AF_isMult

private lemma r2AF_apply (n : ℕ) : r2AF n = ∑ d ∈ n.divisors, chi4 (n / d) := by
  rw [r2AF, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun d q => oneAF d * chi4AF q)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  rw [show oneAF d = 1 from if_neg hd0, one_mul]
  rfl

private lemma abs_r2AF_le_card_divisors (n : ℕ) : |r2AF n| ≤ (n.divisors.card : ℝ) := by
  rw [r2AF_apply]
  calc |∑ d ∈ n.divisors, chi4 (n / d)|
      ≤ ∑ d ∈ n.divisors, |chi4 (n / d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := Finset.sum_le_sum fun d _ => abs_chi4_le_one _
    _ = (n.divisors.card : ℝ) := by simp

private lemma r2AF_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    r2AF (p ^ k) =
      if p = 2 then 1
      else if p % 4 = 1 then (k : ℝ) + 1
      else if Even k then 1 else 0 := by
  rw [r2AF_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      chi4 (p ^ k / p ^ i) = chi4 p ^ (k - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.pow_div (by omega) hp.pos]
    clear hi
    induction (k - i) with
    | zero => simp [chi4]
    | succ m ih => rw [pow_succ, chi4_mul, ih, pow_succ]
  change (∑ i ∈ Finset.range (k + 1), chi4 (p ^ k / p ^ i)) = _
  rw [Finset.sum_congr rfl hterm]
  have hrev : ∑ i ∈ Finset.range (k + 1), chi4 p ^ (k - i) =
      ∑ j ∈ Finset.range (k + 1), chi4 p ^ j := by
    refine Finset.sum_bij (fun i _ => k - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rw [hrev]
  by_cases h2 : p = 2
  · subst h2
    rw [if_pos rfl]
    have hc2 : chi4 2 = 0 := by simp [chi4]
    rw [hc2, Finset.sum_range_succ']
    simp [zero_pow]
  rw [if_neg h2]
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  by_cases h1 : p % 4 = 1
  · rw [if_pos h1]
    have hc : chi4 p = 1 := by simp [chi4, h1]
    rw [hc]; simp
  · rw [if_neg h1]
    have h3 : p % 4 = 3 := by omega
    have hc : chi4 p = -1 := by simp [chi4, h3]
    rw [hc]
    clear hterm hrev
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hm : Even m
      · rw [if_pos hm, if_neg (by intro h; obtain ⟨a, ha⟩ := hm; obtain ⟨b, hb⟩ := h; omega),
            pow_succ, hm.neg_one_pow]; ring
      · have hms : Even (m + 1) := by
          rcases Nat.even_or_odd m with h | ⟨a, rfl⟩
          · exact (hm h).elim
          · exact ⟨a + 1, by omega⟩
        rw [if_neg hm, if_pos hms]
        have hodd_m : Odd m := Nat.not_even_iff_odd.mp hm
        rw [pow_succ, hodd_m.neg_one_pow]; ring

private def bAF : ArithmeticFunction ℝ := aAF * r2AF

private lemma bAF_isMult : bAF.IsMultiplicative :=
  aAF_isMult.mul r2AF_isMult

private lemma bAF_apply (n : ℕ) : bAF n = ∑ d ∈ n.divisors, aAF d * r2AF (n / d) := by
  rw [bAF, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun d q => aAF d * r2AF q)]

private lemma bAF_prime_pow {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    bAF (p ^ k) =
      if p = 2 then 0
      else if p % 4 = 1 then 1 - (k : ℝ)
      else if Even k then 1 else 0 := by
  rw [bAF_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  change ∑ i ∈ Finset.range (k + 1), aAF (p ^ i) * r2AF (p ^ k / p ^ i) = _
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero :
      ∑ i ∈ Finset.range m, aAF (p ^ (i + 1 + 1)) * r2AF (p ^ (m + 1) / p ^ (i + 1 + 1)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [aAF_apply, ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
    simp
  rw [hzero, zero_add]
  have h0 : aAF (p ^ 0) = 1 := by simp [aAF_apply, rho_one]
  have h1 : aAF (p ^ 1) = -(rho p : ℝ) := by
    rw [pow_one, aAF_apply, ArithmeticFunction.moebius_apply_prime hp]
    simp
  have hdiv0 : p ^ (m + 1) / p ^ 0 = p ^ (m + 1) := by simp
  have hdiv1 : p ^ (m + 1) / p ^ 1 = p ^ m := by
    rw [Nat.pow_div (by omega) hp.pos]; simp
  rw [h0, h1, hdiv0, hdiv1, one_mul, r2AF_prime_pow hp (m + 1), r2AF_prime_pow hp m]
  by_cases h2 : p = 2
  · subst h2; simp only [rho_two]; norm_num
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  by_cases h1m : p % 4 = 1
  · simp only [if_neg h2, if_pos h1m, rho_prime_mod_one hp h1m]; push_cast; ring
  · have h3m : p % 4 = 3 := by omega
    simp only [if_neg h2, if_neg h1m, rho_prime_mod_three hp h3m]; ring

private lemma bAF_one : bAF 1 = 1 := bAF_isMult.map_one

private lemma bAF_nine : bAF 9 = 1 := by
  have h := bAF_prime_pow (p := 3) (by decide) (k := 2) (by omega)
  norm_num at h
  exact h

/-
Part 2: Finite Euler product upper bound for `∑ |bAF n| / n` and lower bound for `∑ bAF n / n`.
-/

private noncomputable def factorAbs (p : ℕ) : ℝ :=
  if p = 2 then 1
  else if p % 4 = 3 then 1 / (1 - (1 : ℝ) / (p : ℝ) ^ 2)
  else 1 + 1 / ((p : ℝ) - 1) ^ 2

private lemma factorAbs_ge_one {p : ℕ} (hp : p.Prime) : 1 ≤ factorAbs p := by
  unfold factorAbs
  by_cases h2 : p = 2
  · rw [if_pos h2]
  rw [if_neg h2]
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    have := hp.two_le; exact_mod_cast (show 3 ≤ p by omega)
  by_cases h3 : p % 4 = 3
  · rw [if_pos h3]
    have hsq : (1 : ℝ) / (p : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    rw [one_le_div (by linarith)]
    have : 0 ≤ (1 : ℝ) / (p : ℝ) ^ 2 := by positivity
    linarith
  · rw [if_neg h3]
    have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith

private lemma sum_linear_pow_aux (p : ℝ) (hp : 1 < p) (M : ℕ) :
    (∑ j ∈ Finset.range M, ((j : ℝ) + 1) / p ^ (j + 2)) +
      (((M : ℝ) + 1) * p - (M : ℝ)) / ((p - 1) ^ 2 * p ^ (M + 1)) =
      1 / (p - 1) ^ 2 := by
  have hp0 : p ≠ 0 := by linarith
  have hpm1 : p - 1 ≠ 0 := by linarith
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, sub_zero, one_mul,
      pow_one]
    field_simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep :
        ((m : ℝ) + 1) / p ^ (m + 2) +
          ((((m + 1 : ℕ) : ℝ) + 1) * p - ((m + 1 : ℕ) : ℝ)) /
            ((p - 1) ^ 2 * p ^ (m + 1 + 1)) =
        (((m : ℝ) + 1) * p - (m : ℝ)) / ((p - 1) ^ 2 * p ^ (m + 1)) := by
      push_cast
      have hp1 : p ^ (m + 1) ≠ 0 := pow_ne_zero _ hp0
      have hp2 : p ^ (m + 2) = p ^ (m + 1) * p := pow_succ p (m + 1)
      rw [hp2]
      field_simp
      ring
    rw [hstep, ih]

private lemma sum_abs_bAF_prime_pow_mod3 {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (M : ℕ) :
    ∑ k ∈ Finset.range (2 * M), |bAF (p ^ k)| / (p : ℝ) ^ k =
      ∑ j ∈ Finset.range M, ((1 : ℝ) / (p : ℝ) ^ 2) ^ j := by
  have h2 : p ≠ 2 := by omega
  have h1 : p % 4 ≠ 1 := by omega
  induction M with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    have hodd_term : |bAF (p ^ (2 * m + 1))| / (p : ℝ) ^ (2 * m + 1) = 0 := by
      rw [bAF_prime_pow hp (by omega), if_neg h2, if_neg h1,
          if_neg (by intro h; obtain ⟨a, ha⟩ := h; omega)]
      simp
    have heven_term : |bAF (p ^ (2 * m))| / (p : ℝ) ^ (2 * m) = ((1 : ℝ) / (p : ℝ) ^ 2) ^ m := by
      rcases m with _ | m'
      · simp [bAF_one]
      · rw [bAF_prime_pow hp (by omega), if_neg h2, if_neg h1, if_pos ⟨m' + 1, by omega⟩,
            abs_one, pow_mul, one_div, ← inv_pow, one_div]
    rw [hodd_term, heven_term, add_zero]

private lemma sum_abs_bAF_prime_pow_le {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ k ∈ Finset.range K, |bAF (p ^ k)| / (p : ℝ) ^ k ≤ factorAbs p := by
  unfold factorAbs
  by_cases h2 : p = 2
  · subst h2
    rw [if_pos rfl]
    rcases K with _ | K
    · norm_num
    rw [Finset.sum_range_succ']
    have h0 : ∑ k ∈ Finset.range K, |bAF (2 ^ (k + 1))| / ((2 : ℕ) : ℝ) ^ (k + 1) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [bAF_prime_pow (by decide) (by omega), if_pos rfl]; simp
    rw [h0]; simp [bAF_one]
  rw [if_neg h2]
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    have := hp.two_le; exact_mod_cast (show 3 ≤ p by omega)
  by_cases h3 : p % 4 = 3
  · rw [if_pos h3]
    have hsub : Finset.range K ⊆ Finset.range (2 * K) := Finset.range_mono (by omega)
    have hle1 : ∑ k ∈ Finset.range K, |bAF (p ^ k)| / (p : ℝ) ^ k ≤
        ∑ k ∈ Finset.range (2 * K), |bAF (p ^ k)| / (p : ℝ) ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    rw [sum_abs_bAF_prime_pow_mod3 hp h3 K] at hle1
    have hr : (1 : ℝ) / (p : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    have hgeom : ∑ j ∈ Finset.range K, ((1 : ℝ) / (p : ℝ) ^ 2) ^ j ≤
        1 / (1 - (1 : ℝ) / (p : ℝ) ^ 2) := by
      rw [geom_sum_eq (ne_of_lt hr)]
      have hden : 1 - (1 : ℝ) / (p : ℝ) ^ 2 > 0 := by linarith
      have hpow : 0 ≤ ((1 : ℝ) / (p : ℝ) ^ 2) ^ K := by positivity
      have heq : (((1 : ℝ) / (p : ℝ) ^ 2) ^ K - 1) / ((1 : ℝ) / (p : ℝ) ^ 2 - 1) =
          (1 - ((1 : ℝ) / (p : ℝ) ^ 2) ^ K) / (1 - (1 : ℝ) / (p : ℝ) ^ 2) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
    exact le_trans hle1 hgeom
  · rw [if_neg h3]
    have h1 : p % 4 = 1 := by omega
    rcases K with _ | K
    · simp; positivity
    rw [Finset.sum_range_succ']
    simp only [pow_zero, bAF_one, abs_one, div_one]
    rcases K with _ | M
    · simp; positivity
    rw [Finset.sum_range_succ']
    have hk1 : |bAF (p ^ 1)| / (p : ℝ) ^ 1 = 0 := by
      rw [bAF_prime_pow hp (by omega), if_neg h2, if_pos h1]; simp
    rw [hk1, add_zero]
    have hterms : ∀ j ∈ Finset.range M,
        |bAF (p ^ (j + 1 + 1))| / (p : ℝ) ^ (j + 1 + 1) = ((j : ℝ) + 1) / (p : ℝ) ^ (j + 2) := by
      intro j _
      rw [bAF_prime_pow hp (by omega), if_neg h2, if_pos h1]
      have hneg : 1 - ((j + 1 + 1 : ℕ) : ℝ) = -((j : ℝ) + 1) := by push_cast; ring
      rw [hneg, abs_neg, abs_of_nonneg (by positivity)]
    rw [Finset.sum_congr rfl hterms]
    have haux := sum_linear_pow_aux (p : ℝ) (by linarith) M
    have hrem : 0 ≤ (((M : ℝ) + 1) * (p : ℝ) - (M : ℝ)) /
        (((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ (M + 1)) := by
      refine div_nonneg ?_ (by positivity)
      nlinarith
    linarith

private lemma sum_abs_bAF_smooth_le (N : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ S),
      |bAF n| / (n : ℝ) ≤ ∏ p ∈ S, factorAbs p := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ (∅ : Finset ℕ)) ⊆
        {1} := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_singleton]
      by_contra hne
      have h2 : 2 ≤ n := by omega
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      exact Finset.notMem_empty p (hn.2 p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩))
    calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ (∅ : Finset ℕ)),
          |bAF n| / (n : ℝ)
        ≤ ∑ n ∈ ({1} : Finset ℕ), |bAF n| / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp [bAF_one]
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps]
    let A := (Finset.Icc 1 N).filter (fun n => ∀ q ∈ n.primeFactors, q ∈ insert p s)
    let B := (Finset.Icc 1 N).filter (fun n => ∀ q ∈ n.primeFactors, q ∈ s)
    let f : ℕ → ℕ × ℕ := fun n => (n.factorization p, n / p ^ (n.factorization p))
    have hmap : ∀ n ∈ A, f n ∈ Finset.range (N + 1) ×ˢ B := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
      have hdvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
      have hpow_le : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd (by omega) hdvd
      have hk_lt : n.factorization p < N + 1 := by
        have hlt : n.factorization p < p ^ (n.factorization p) :=
          Nat.lt_pow_self hp.one_lt
        omega
      have hm_pos : 1 ≤ n / p ^ (n.factorization p) :=
        Nat.div_pos hpow_le (pow_pos hp.pos _)
      have hm_le : n / p ^ (n.factorization p) ≤ N :=
        le_trans (Nat.div_le_self _ _) hn.1.2
      refine ⟨hk_lt, ⟨hm_pos, hm_le⟩, fun q hq => ?_⟩
      have hq_mem : q ∈ n.primeFactors := by
        rw [Nat.mem_primeFactors] at hq ⊢
        exact ⟨hq.1, dvd_trans hq.2.1 (Nat.div_dvd_of_dvd hdvd), hn0⟩
      have hq_ne : q ≠ p := by
        intro hqp
        subst hqp
        have hq_dvd : q ∣ n / q ^ (n.factorization q) := (Nat.mem_primeFactors.mp hq).2.1
        have hnot : ¬ q ∣ n / q ^ (n.factorization q) :=
          Nat.not_dvd_ordCompl hp hn0
        exact hnot hq_dvd
      exact (Finset.mem_insert.mp (hn.2 q hq_mem)).resolve_left hq_ne
    have hinj : Set.InjOn f (A : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 : p ^ (n₁.factorization p) * (n₁ / p ^ (n₁.factorization p)) = n₁ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ p)
      have h2 : p ^ (n₂.factorization p) * (n₂ / p ^ (n₂.factorization p)) = n₂ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ p)
      have hf1 : n₁.factorization p = n₂.factorization p := congrArg Prod.fst heq
      have hf2 : n₁ / p ^ (n₁.factorization p) = n₂ / p ^ (n₂.factorization p) := congrArg Prod.snd heq
      rw [← h1, ← h2, hf2, hf1]
    have hval : ∀ n ∈ A, |bAF n| / (n : ℝ) =
        (|bAF (p ^ (f n).1)| / (p : ℝ) ^ (f n).1) * (|bAF (f n).2| / ((f n).2 : ℝ)) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      have hmul : p ^ (n.factorization p) * (n / p ^ (n.factorization p)) = n :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hcop : (p ^ (n.factorization p)).Coprime (n / p ^ (n.factorization p)) :=
        (Nat.coprime_ordCompl hp hn0).pow_left _
      dsimp only [f]
      conv_lhs => rw [← hmul]
      rw [bAF_isMult.map_mul_of_coprime hcop, abs_mul, Nat.cast_mul, Nat.cast_pow,
          mul_div_mul_comm]
    calc ∑ n ∈ A, |bAF n| / (n : ℝ)
        = ∑ n ∈ A, (|bAF (p ^ (f n).1)| / (p : ℝ) ^ (f n).1) * (|bAF (f n).2| / ((f n).2 : ℝ)) :=
          Finset.sum_congr rfl hval
      _ = ∑ x ∈ A.image f,
            (|bAF (p ^ x.1)| / (p : ℝ) ^ x.1) * (|bAF x.2| / (x.2 : ℝ)) :=
          (Finset.sum_image (f := fun x : ℕ × ℕ =>
            (|bAF (p ^ x.1)| / (p : ℝ) ^ x.1) * (|bAF x.2| / (x.2 : ℝ)))
            (fun n₁ hn₁ n₂ hn₂ h => hinj hn₁ hn₂ h)).symm
      _ ≤ ∑ x ∈ Finset.range (N + 1) ×ˢ B,
            (|bAF (p ^ x.1)| / (p : ℝ) ^ x.1) * (|bAF x.2| / (x.2 : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro x hx
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
          exact hmap n hn
      _ = (∑ k ∈ Finset.range (N + 1), |bAF (p ^ k)| / (p : ℝ) ^ k) *
            (∑ m ∈ B, |bAF m| / (m : ℝ)) := by
          rw [Finset.sum_product]
          dsimp only
          rw [← Finset.sum_mul_sum]
      _ ≤ factorAbs p * ∏ q ∈ s, factorAbs q := by
          exact mul_le_mul (sum_abs_bAF_prime_pow_le hp (N + 1)) (ih hs)
            (Finset.sum_nonneg fun _ _ => by positivity)
            (le_trans zero_le_one (factorAbs_ge_one hp))

private lemma sum_inv_sq_even_ge_six (M : ℕ) :
    ∑ j ∈ Finset.Icc 3 (M + 3), (1 : ℝ) / ((2 * j : ℕ) : ℝ) ^ 2 ≤ 1 / 8 := by
  have hterm : ∀ j ∈ Finset.Icc 3 (M + 3),
      (1 : ℝ) / ((2 * j : ℕ) : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj3 : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
    have hdiff : (1 : ℝ) / ((j : ℝ) - 1) - 1 / (j : ℝ) = 1 / (((j : ℝ) - 1) * (j : ℝ)) := by
      have h1 : (j : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (j : ℝ) ≠ 0 := by linarith
      field_simp; ring
    rw [hdiff]
    have hcast : ((2 * j : ℕ) : ℝ) ^ 2 = 4 * (j : ℝ) ^ 2 := by push_cast; ring
    rw [hcast]
    have hle : ((j : ℝ) - 1) * (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
    have hpos : 0 < ((j : ℝ) - 1) * (j : ℝ) := by nlinarith
    have hinv : 1 / (j : ℝ) ^ 2 ≤ 1 / (((j : ℝ) - 1) * (j : ℝ)) :=
      one_div_le_one_div_of_le hpos hle
    have h4 : (1 : ℝ) / (4 * (j : ℝ) ^ 2) = (1 / 4 : ℝ) * (1 / (j : ℝ) ^ 2) := by ring
    linarith
  have h1 := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at h1
  have htele : ∑ j ∈ Finset.Icc 3 (M + 3), (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) =
      1 / 2 - 1 / ((M + 3 : ℕ) : ℝ) := by
    clear hterm h1
    induction M with
    | zero =>
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_ofNat]
      norm_num
    | succ m ih =>
      rw [show m + 1 + 3 = (m + 3) + 1 by omega,
          Finset.sum_Icc_succ_top (by omega : 3 ≤ m + 3 + 1), ih]
      push_cast
      ring
  rw [htele] at h1
  have hpos : (0 : ℝ) ≤ 1 / ((M + 3 : ℕ) : ℝ) := by positivity
  linarith

private lemma prod_factorAbs_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, factorAbs p ≤ 153 / 112 := by
  let small : Finset ℕ := {2, 3, 5}
  have hdisj_sm : Disjoint (S ∩ small) (S \ small) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hsplit : ∏ p ∈ S, factorAbs p =
      (∏ p ∈ S ∩ small, factorAbs p) * (∏ p ∈ S \ small, factorAbs p) := by
    rw [← Finset.prod_union hdisj_sm]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [hsplit]
  have hsmall_le : ∏ p ∈ S ∩ small, factorAbs p ≤ 153 / 128 := by
    have hsub : S ∩ small ⊆ small := Finset.inter_subset_right
    have hge : ∀ p ∈ small, 1 ≤ factorAbs p := by
      intro p hp
      simp only [small, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact factorAbs_ge_one (by decide)
      · exact factorAbs_ge_one (by decide)
      · exact factorAbs_ge_one (by decide)
    have hsplit2 : ∏ p ∈ small, factorAbs p =
        (∏ p ∈ S ∩ small, factorAbs p) * (∏ p ∈ small \ (S ∩ small), factorAbs p) := by
      have hd : Disjoint (S ∩ small) (small \ (S ∩ small)) :=
        Finset.disjoint_sdiff
      rw [← Finset.prod_union hd, Finset.union_sdiff_of_subset hsub]
    have hrest_ge : 1 ≤ ∏ p ∈ small \ (S ∩ small), factorAbs p := by
      have haux : ∀ T : Finset ℕ, (∀ p ∈ T, 1 ≤ factorAbs p) → 1 ≤ ∏ p ∈ T, factorAbs p := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert x s hxs ih =>
          intro h
          rw [Finset.prod_insert hxs]
          have h1 := h x (Finset.mem_insert_self x s)
          have h2 := ih fun y hy => h y (Finset.mem_insert_of_mem hy)
          nlinarith
      exact haux _ fun p hp => hge p (Finset.mem_sdiff.mp hp).1
    have hpart_nn : 0 ≤ ∏ p ∈ S ∩ small, factorAbs p :=
      Finset.prod_nonneg fun p hp => le_trans zero_le_one (hge p (hsub hp))
    have hle : ∏ p ∈ S ∩ small, factorAbs p ≤ ∏ p ∈ small, factorAbs p := by
      rw [hsplit2]; nlinarith
    have hval : ∏ p ∈ small, factorAbs p = 153 / 128 := by
      simp only [small, Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 5} : Finset ℕ)),
        Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5} : Finset ℕ)),
        Finset.prod_singleton, factorAbs]
      norm_num
    linarith
  have hbig_le : ∏ p ∈ S \ small, factorAbs p ≤ 8 / 7 := by
    let S' := S \ small
    have hbig_p : ∀ p ∈ S', p.Prime ∧ 7 ≤ p ∧ p % 2 = 1 := by
      intro p hp
      rw [Finset.mem_sdiff] at hp
      have hpr := hS p hp.1
      have h2 : p ≠ 2 := fun h => hp.2 (by simp [small, h])
      have h3 : p ≠ 3 := fun h => hp.2 (by simp [small, h])
      have h5 : p ≠ 5 := fun h => hp.2 (by simp [small, h])
      have hodd : p % 2 = 1 := hpr.eq_two_or_odd.resolve_left h2
      have h7 : 7 ≤ p := by
        have := hpr.two_le
        have : p ≠ 4 := fun h => by subst h; norm_num at hodd
        have : p ≠ 6 := fun h => by subst h; norm_num at hodd
        omega
      exact ⟨hpr, h7, hodd⟩
    have hexp_step : ∀ p ∈ S', factorAbs p ≤ Real.exp (1 / ((p : ℝ) - 1) ^ 2) := by
      intro p hp
      have ⟨hpr, h7, _⟩ := hbig_p p hp
      have hp7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h7
      have hle1 : factorAbs p ≤ 1 + 1 / ((p : ℝ) - 1) ^ 2 := by
        unfold factorAbs
        rw [if_neg (by omega : p ≠ 2)]
        by_cases h3 : p % 4 = 3
        · rw [if_pos h3]
          have h1 : 1 / (1 - (1 : ℝ) / (p : ℝ) ^ 2) = 1 + 1 / ((p : ℝ) ^ 2 - 1) := by
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hp2 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
            field_simp; ring
          rw [h1]
          have hle_den : ((p : ℝ) - 1) ^ 2 ≤ (p : ℝ) ^ 2 - 1 := by nlinarith
          have hpos_den : 0 < ((p : ℝ) - 1) ^ 2 := by nlinarith
          linarith [one_div_le_one_div_of_le hpos_den hle_den]
        · rw [if_neg h3]
      have hexp := Real.add_one_le_exp (1 / ((p : ℝ) - 1) ^ 2)
      linarith
    have hprod_exp : ∏ p ∈ S', factorAbs p ≤ Real.exp (∑ p ∈ S', 1 / ((p : ℝ) - 1) ^ 2) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod (fun p hp => le_trans zero_le_one (factorAbs_ge_one (hbig_p p hp).1))
        hexp_step
    let M := S'.sup id
    have hsum_le : ∑ p ∈ S', 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 8 := by
      let g : ℕ → ℕ := fun p => (p - 1) / 2
      have hmap : ∀ p ∈ S', g p ∈ Finset.Icc 3 (M + 3) := by
        intro p hp
        have ⟨_, h7, hodd⟩ := hbig_p p hp
        have hleM : p ≤ M := Finset.le_sup (f := id) hp
        rw [Finset.mem_Icc]
        dsimp only [g]
        omega
      have hinj : Set.InjOn g (S' : Set ℕ) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (hbig_p p₁ hp₁).2.2
        have h2 := (hbig_p p₂ hp₂).2.2
        dsimp only [g] at heq
        omega
      have hrewrite : ∑ p ∈ S', (1 : ℝ) / ((p : ℝ) - 1) ^ 2 =
          ∑ p ∈ S', (1 : ℝ) / ((2 * g p : ℕ) : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have ⟨_, h7, hodd⟩ := hbig_p p hp
        have heq : 2 * g p = p - 1 := by dsimp only [g]; omega
        rw [heq, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      rw [hrewrite, ← Finset.sum_image (f := fun j : ℕ => (1 : ℝ) / ((2 * j : ℕ) : ℝ) ^ 2)
          (fun a ha b hb h => hinj ha hb h)]
      have hsub : S'.image g ⊆ Finset.Icc 3 (M + 3) := by
        intro j hj
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
        exact hmap p hp
      exact le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
        (sum_inv_sq_even_ge_six M)
    have hexp_18 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
      have hneg := Real.add_one_le_exp (-(1 / 8 : ℝ))
      rw [Real.exp_neg] at hneg
      have hpos : 0 < Real.exp (1 / 8 : ℝ) := Real.exp_pos _
      have h78 : (7 / 8 : ℝ) ≤ (Real.exp (1 / 8 : ℝ))⁻¹ := by linarith
      rw [le_inv_comm₀ (by norm_num) hpos] at h78
      linarith
    exact le_trans hprod_exp (le_trans (Real.exp_le_exp.mpr hsum_le) hexp_18)
  have hsmall_nn : 0 ≤ ∏ p ∈ S ∩ small, factorAbs p :=
    Finset.prod_nonneg fun p hp => le_trans zero_le_one (factorAbs_ge_one (hS p (Finset.mem_inter.mp hp).1))
  have hbig_nn : 0 ≤ ∏ p ∈ S \ small, factorAbs p :=
    Finset.prod_nonneg fun p hp => le_trans zero_le_one (factorAbs_ge_one (hS p (Finset.mem_sdiff.mp hp).1))
  nlinarith

private lemma sum_range_abs_bAF_div_le (N : ℕ) :
    ∑ n ∈ Finset.range N, |bAF n| / (n : ℝ) ≤ 153 / 112 := by
  rcases N with _ | N
  · norm_num
  have h0 : |bAF 0| / ((0 : ℕ) : ℝ) = 0 := by simp
  have hsplit : ∑ n ∈ Finset.range (N + 1), |bAF n| / (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, |bAF n| / (n : ℝ) := by
    rw [Finset.sum_range_succ', h0, add_zero]
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro k₁ _ k₂ _ h; omega
    · intro n hn; rw [Finset.mem_Icc] at hn
      exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rw [hsplit]
  let S := (Finset.Icc 1 N).filter Nat.Prime
  have hfilt : (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ S) = Finset.Icc 1 N := by
    rw [Finset.filter_eq_self]
    intro n hn p hp
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_le : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨⟨hp_pr.one_lt.le, le_trans hp_le hn.2⟩, hp_pr⟩
  rw [← hfilt]
  exact le_trans
    (sum_abs_bAF_smooth_le N S fun p hp => (Finset.mem_filter.mp hp).2)
    (prod_factorAbs_le S fun p hp => (Finset.mem_filter.mp hp).2)

private lemma summable_abs_bAF_div : Summable (fun n : ℕ => |bAF n| / (n : ℝ)) :=
  summable_of_sum_range_le (fun _ => by positivity) sum_range_abs_bAF_div_le

private lemma summable_bAF_div : Summable (fun n : ℕ => bAF n / (n : ℝ)) := by
  refine Summable.of_norm ?_
  have heq : (fun n : ℕ => ‖bAF n / (n : ℝ)‖) = (fun n : ℕ => |bAF n| / (n : ℝ)) := by
    funext n
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
  rw [heq]
  exact summable_abs_bAF_div

private lemma tsum_abs_bAF_div_le : ∑' n : ℕ, |bAF n| / (n : ℝ) ≤ 153 / 112 :=
  Real.tsum_le_of_sum_range_le (fun _ => by positivity) sum_range_abs_bAF_div_le

private lemma tsum_bAF_div_ge : (863 : ℝ) / 1008 ≤ ∑' n : ℕ, bAF n / (n : ℝ) := by
  have h1 : ∀ n : ℕ,
      (if n = 1 then (2 : ℝ) else if n = 9 then (2 : ℝ) / 9 else 0) - |bAF n| / (n : ℝ) ≤
        bAF n / (n : ℝ) := by
    intro n
    by_cases hn1 : n = 1
    · subst hn1; simp [bAF_one]; norm_num
    rw [if_neg hn1]
    by_cases hn9 : n = 9
    · subst hn9; simp [bAF_nine]; norm_num
    rw [if_neg hn9, zero_sub]
    have hle : -|bAF n| ≤ bAF n := neg_abs_le (bAF n)
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [← neg_div]
    exact div_le_div_of_nonneg_right hle hnn
  let bonus : ℕ → ℝ := fun n => if n = 1 then 2 else if n = 9 then 2 / 9 else 0
  have hbon_sum : HasSum bonus (20 / 9 : ℝ) := by
    have h1 := hasSum_ite_eq (1 : ℕ) (2 : ℝ)
    have h2 := hasSum_ite_eq (9 : ℕ) ((2 : ℝ) / 9)
    have hadd := h1.add h2
    have hfun : (fun n : ℕ => (if n = 1 then (2 : ℝ) else 0) + (if n = 9 then (2 : ℝ) / 9 else 0)) =
        bonus := by
      funext n
      dsimp only [bonus]
      by_cases hn1 : n = 1
      · subst hn1; norm_num
      · by_cases hn9 : n = 9
        · subst hn9; norm_num
        · simp [hn1, hn9]
    rw [hfun, show (2 : ℝ) + 2 / 9 = 20 / 9 by norm_num] at hadd
    exact hadd
  have hsub_summable : Summable (fun n : ℕ => bonus n - |bAF n| / (n : ℝ)) :=
    hbon_sum.summable.sub summable_abs_bAF_div
  have hle := Summable.tsum_le_tsum h1 hsub_summable summable_bAF_div
  rw [Summable.tsum_sub hbon_sum.summable summable_abs_bAF_div, hbon_sum.tsum_eq] at hle
  linarith [tsum_abs_bAF_div_le]

/-
Part 3: Generic Dirichlet convolution product theorem and dominated convergence for `tsum`.
-/

private lemma sum_Icc_divisors_eq (N : ℕ) (f g : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f d * g (n / d) =
      ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N),
        f p.1 * g p.2 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => (x.2, x.1 / x.2)) ?_ ?_ ?_ ?_
  · intro ⟨n, d⟩ hx
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
    dsimp only at hx ⊢
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hx.2.1 (by omega)
    have hdn : d ≤ n := Nat.le_of_dvd (by omega) hx.2.1
    have hq1 : 1 ≤ n / d := Nat.div_pos hdn (by omega)
    have hqn : n / d ≤ N := le_trans (Nat.div_le_self n d) hx.1.2
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hx.2.1
    exact ⟨⟨⟨hd1, le_trans hdn hx.1.2⟩, ⟨hq1, hqn⟩⟩, by dsimp only; omega⟩
  · intro ⟨n₁, d₁⟩ hx₁ ⟨n₂, d₂⟩ hx₂ h
    rw [Finset.mem_sigma, Nat.mem_divisors] at hx₁ hx₂
    dsimp only at hx₁ hx₂ h
    have hd : d₁ = d₂ := congrArg Prod.fst h
    have hq : n₁ / d₁ = n₂ / d₂ := congrArg Prod.snd h
    have hn : n₁ = n₂ := by
      rw [← Nat.mul_div_cancel' hx₁.2.1, ← Nat.mul_div_cancel' hx₂.2.1, hq, hd]
    subst hn hd; rfl
  · intro ⟨d, m⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    refine ⟨⟨d * m, d⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      refine ⟨⟨by nlinarith, hp.2⟩, ⟨dvd_mul_right d m, by nlinarith⟩⟩
    · simp only [Prod.mk.injEq, true_and]
      exact Nat.mul_div_cancel_left m (by omega)
  · intro _ _; rfl

private lemma summable_dirichlet_conv {f g : ℕ → ℝ}
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf : Summable (fun n => |f n|)) (hg : Summable (fun n => |g n|)) :
    Summable (fun n => |∑ d ∈ n.divisors, f d * g (n / d)|) := by
  refine summable_of_sum_range_le (fun _ => abs_nonneg _) (c := (∑' d, |f d|) * (∑' m, |g m|)) ?_
  intro N
  rcases N with _ | N
  · simp; exact mul_nonneg (tsum_nonneg fun _ => abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _)
  have hzero : |∑ d ∈ (0 : ℕ).divisors, f d * g (0 / d)| = 0 := by simp
  have hshift : ∑ n ∈ Finset.range (N + 1), |∑ d ∈ n.divisors, f d * g (n / d)| =
      ∑ n ∈ Finset.Icc 1 N, |∑ d ∈ n.divisors, f d * g (n / d)| := by
    rw [Finset.sum_range_succ', hzero, add_zero]
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro k₁ _ k₂ _ h; omega
    · intro n hn; rw [Finset.mem_Icc] at hn
      exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rw [hshift]
  have h1 : ∑ n ∈ Finset.Icc 1 N, |∑ d ∈ n.divisors, f d * g (n / d)| ≤
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, |f d| * |g (n / d)| := by
    refine Finset.sum_le_sum fun n _ => ?_
    calc |∑ d ∈ n.divisors, f d * g (n / d)|
        ≤ ∑ d ∈ n.divisors, |f d * g (n / d)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ d ∈ n.divisors, |f d| * |g (n / d)| := by simp_rw [abs_mul]
  rw [sum_Icc_divisors_eq N (fun d => |f d|) (fun m => |g m|)] at h1
  have h2 : ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N),
        |f p.1| * |g p.2| ≤
      (∑ d ∈ Finset.Icc 1 N, |f d|) * (∑ m ∈ Finset.Icc 1 N, |g m|) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hf_le : ∑ d ∈ Finset.Icc 1 N, |f d| ≤ ∑' d, |f d| :=
    hf.sum_le_tsum (Finset.Icc 1 N) fun _ _ => abs_nonneg _
  have hg_le : ∑ m ∈ Finset.Icc 1 N, |g m| ≤ ∑' m, |g m| :=
    hg.sum_le_tsum (Finset.Icc 1 N) fun _ _ => abs_nonneg _
  have _ := hf0; have _ := hg0
  exact le_trans h1 (le_trans h2 (mul_le_mul hf_le hg_le
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _)))

private lemma tsum_dirichlet_mul {f g : ℕ → ℝ}
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf : Summable (fun n => |f n|)) (hg : Summable (fun n => |g n|)) :
    (∑' d, f d) * (∑' m, g m) = ∑' n, ∑ d ∈ n.divisors, f d * g (n / d) := by
  have hfs : Summable f := Summable.of_norm (by simpa [Real.norm_eq_abs] using hf)
  have hgs : Summable g := Summable.of_norm (by simpa [Real.norm_eq_abs] using hg)
  have hcs_abs := summable_dirichlet_conv hf0 hg0 hf hg
  have hcs : Summable (fun n => ∑ d ∈ n.divisors, f d * g (n / d)) :=
    Summable.of_norm (by simpa [Real.norm_eq_abs] using hcs_abs)
  have hIcc_eq : ∀ (h : ℕ → ℝ), h 0 = 0 → ∀ N : ℕ,
      ∑ n ∈ Finset.Icc 1 N, h n = ∑ n ∈ Finset.range (N + 1), h n := by
    intro h h0 N
    rw [Finset.sum_range_succ', h0, add_zero]
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ heq; rw [Finset.mem_Icc] at hn₁ hn₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro n hn; rw [Finset.mem_Icc] at hn; congr 1; omega
  have ht_prod : Tendsto
      (fun N => (∑ d ∈ Finset.Icc 1 N, f d) * (∑ m ∈ Finset.Icc 1 N, g m))
      atTop (𝓝 ((∑' d, f d) * (∑' m, g m))) := by
    have h1 : Tendsto (fun N => ∑ d ∈ Finset.Icc 1 N, f d) atTop (𝓝 (∑' d, f d)) := by
      simp_rw [hIcc_eq f hf0]
      exact hfs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun N => ∑ m ∈ Finset.Icc 1 N, g m) atTop (𝓝 (∑' m, g m)) := by
      simp_rw [hIcc_eq g hg0]
      exact hgs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact h1.mul h2
  have ht_conv : Tendsto
      (fun N => ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f d * g (n / d))
      atTop (𝓝 (∑' n, ∑ d ∈ n.divisors, f d * g (n / d))) := by
    simp_rw [hIcc_eq (fun n => ∑ d ∈ n.divisors, f d * g (n / d))
      (by simp only [Nat.divisors_zero, Finset.sum_empty])]
    exact hcs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have ht_diff : Tendsto
      (fun N => (∑ d ∈ Finset.Icc 1 N, f d) * (∑ m ∈ Finset.Icc 1 N, g m) -
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f d * g (n / d))
      atTop (𝓝 0) := by
    have hbound : ∀ N : ℕ,
        |(∑ d ∈ Finset.Icc 1 N, f d) * (∑ m ∈ Finset.Icc 1 N, g m) -
          ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f d * g (n / d)| ≤
        ((∑' d, |f d|) - ∑ d ∈ Finset.range (Nat.sqrt N + 1), |f d|) * (∑' m, |g m|) +
        (∑' d, |f d|) * ((∑' m, |g m|) - ∑ m ∈ Finset.range (Nat.sqrt N + 1), |g m|) := by
      intro N
      rw [Finset.sum_mul_sum, ← Finset.sum_product', sum_Icc_divisors_eq]
      let U := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
      let A := U.filter (fun p => p.1 * p.2 ≤ N)
      let B := U.filter (fun p => ¬ p.1 * p.2 ≤ N)
      have hpart : ∑ p ∈ U, f p.1 * g p.2 =
          (∑ p ∈ A, f p.1 * g p.2) + ∑ p ∈ B, f p.1 * g p.2 :=
        (Finset.sum_filter_add_sum_filter_not U (fun p => p.1 * p.2 ≤ N) _).symm
      rw [hpart, add_sub_cancel_left]
      have hsub : B ⊆ (Finset.Icc (Nat.sqrt N + 1) N ×ˢ Finset.Icc 1 N) ∪
          (Finset.Icc 1 N ×ˢ Finset.Icc (Nat.sqrt N + 1) N) := by
        intro ⟨d, m⟩ hp
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
        dsimp only at hp
        rw [Finset.mem_union, Finset.mem_product, Finset.mem_product,
            Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
        dsimp only
        by_contra h
        have hd : d ≤ Nat.sqrt N := by
          by_contra hgt
          exact h (Or.inl ⟨⟨by omega, hp.1.1.2⟩, hp.1.2⟩)
        have hm : m ≤ Nat.sqrt N := by
          by_contra hgt
          exact h (Or.inr ⟨hp.1.1, ⟨by omega, hp.1.2.2⟩⟩)
        have hsq : d * m ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul hd hm
        have hle : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
        omega
      have h1 : |∑ p ∈ B, f p.1 * g p.2| ≤ ∑ p ∈ B, |f p.1| * |g p.2| := by
        calc |∑ p ∈ B, f p.1 * g p.2|
            ≤ ∑ p ∈ B, |f p.1 * g p.2| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ p ∈ B, |f p.1| * |g p.2| := by simp_rw [abs_mul]
      have hunion_le :
          ∑ p ∈ (Finset.Icc (Nat.sqrt N + 1) N ×ˢ Finset.Icc 1 N) ∪
            (Finset.Icc 1 N ×ˢ Finset.Icc (Nat.sqrt N + 1) N), |f p.1| * |g p.2| ≤
          (∑ p ∈ Finset.Icc (Nat.sqrt N + 1) N ×ˢ Finset.Icc 1 N, |f p.1| * |g p.2|) +
          (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc (Nat.sqrt N + 1) N, |f p.1| * |g p.2|) := by
        have h := Finset.sum_union_inter
          (s₁ := Finset.Icc (Nat.sqrt N + 1) N ×ˢ Finset.Icc 1 N)
          (s₂ := Finset.Icc 1 N ×ˢ Finset.Icc (Nat.sqrt N + 1) N)
          (f := fun p : ℕ × ℕ => |f p.1| * |g p.2|)
        have hnn : 0 ≤ ∑ p ∈ (Finset.Icc (Nat.sqrt N + 1) N ×ˢ Finset.Icc 1 N) ∩
            (Finset.Icc 1 N ×ˢ Finset.Icc (Nat.sqrt N + 1) N), |f p.1| * |g p.2| :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
        linarith
      have h2 : ∑ p ∈ B, |f p.1| * |g p.2| ≤
          (∑ p ∈ Finset.Icc (Nat.sqrt N + 1) N ×ˢ Finset.Icc 1 N, |f p.1| * |g p.2|) +
          (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc (Nat.sqrt N + 1) N, |f p.1| * |g p.2|) :=
        le_trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
          hunion_le
      have htail_le : ∀ (h : ℕ → ℝ), Summable (fun n => |h n|) →
          ∑ n ∈ Finset.Icc (Nat.sqrt N + 1) N, |h n| ≤
            (∑' n, |h n|) - ∑ n ∈ Finset.range (Nat.sqrt N + 1), |h n| := by
        intro h hh
        have hdisj : Disjoint (Finset.range (Nat.sqrt N + 1)) (Finset.Icc (Nat.sqrt N + 1) N) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_range] at hx1; rw [Finset.mem_Icc] at hx2; omega
        have hsum_le := hh.sum_le_tsum
          (Finset.range (Nat.sqrt N + 1) ∪ Finset.Icc (Nat.sqrt N + 1) N)
          fun _ _ => abs_nonneg _
        rw [Finset.sum_union hdisj] at hsum_le
        linarith
      have hprod_eq1 : ∑ p ∈ Finset.Icc (Nat.sqrt N + 1) N ×ˢ Finset.Icc 1 N, |f p.1| * |g p.2| =
          (∑ d ∈ Finset.Icc (Nat.sqrt N + 1) N, |f d|) * (∑ m ∈ Finset.Icc 1 N, |g m|) := by
        rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
      have hprod_eq2 : ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc (Nat.sqrt N + 1) N, |f p.1| * |g p.2| =
          (∑ d ∈ Finset.Icc 1 N, |f d|) * (∑ m ∈ Finset.Icc (Nat.sqrt N + 1) N, |g m|) := by
        rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
      rw [hprod_eq1, hprod_eq2] at h2
      have hfa := htail_le f hf
      have hga := htail_le g hg
      have hfb : ∑ d ∈ Finset.Icc 1 N, |f d| ≤ ∑' d, |f d| :=
        hf.sum_le_tsum _ fun _ _ => abs_nonneg _
      have hgb : ∑ m ∈ Finset.Icc 1 N, |g m| ≤ ∑' m, |g m| :=
        hg.sum_le_tsum _ fun _ _ => abs_nonneg _
      have hm1 := mul_le_mul hfa hgb (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (sub_nonneg.mpr (hf.sum_le_tsum _ fun _ _ => abs_nonneg _))
      have hm2 := mul_le_mul hfb hga (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (tsum_nonneg fun _ => abs_nonneg _)
      linarith
    have hsqrt_top : Tendsto Nat.sqrt atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      exact ⟨b * b, fun n hn => Nat.le_sqrt.mpr hn⟩
    have htop : Tendsto (fun N =>
        ((∑' d, |f d|) - ∑ d ∈ Finset.range (Nat.sqrt N + 1), |f d|) * (∑' m, |g m|) +
        (∑' d, |f d|) * ((∑' m, |g m|) - ∑ m ∈ Finset.range (Nat.sqrt N + 1), |g m|))
        atTop (𝓝 0) := by
      have hf_t : Tendsto (fun N => (∑' d, |f d|) - ∑ d ∈ Finset.range (Nat.sqrt N + 1), |f d|)
          atTop (𝓝 0) := by
        have h1 := (hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).comp hsqrt_top
        have h2 := (tendsto_const_nhds (x := ∑' d, |f d|)).sub h1
        simpa [sub_self] using h2
      have hg_t : Tendsto (fun N => (∑' m, |g m|) - ∑ m ∈ Finset.range (Nat.sqrt N + 1), |g m|)
          atTop (𝓝 0) := by
        have h1 := (hg.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).comp hsqrt_top
        have h2 := (tendsto_const_nhds (x := ∑' m, |g m|)).sub h1
        simpa [sub_self] using h2
      simpa using (hf_t.mul tendsto_const_nhds).add (tendsto_const_nhds.mul hg_t)
    exact squeeze_zero_norm (fun N => by simpa [Real.norm_eq_abs] using hbound N) htop
  have ht_sub := ht_prod.sub ht_conv
  have h0 := tendsto_nhds_unique ht_sub ht_diff
  linarith

private lemma tendsto_tsum_dom {f : ℝ → ℕ → ℝ} {g bound : ℕ → ℝ}
    (hb : Summable bound)
    (hdom : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ, |f t n| ≤ bound n)
    (hlim : ∀ n : ℕ, Tendsto (fun t => f t n) (𝓝[>] 0) (𝓝 (g n))) :
    Tendsto (fun t => ∑' n, f t n) (𝓝[>] 0) (𝓝 (∑' n, g n)) := by
  have hgn : ∀ n : ℕ, |g n| ≤ bound n := by
    intro n
    have h1 : Tendsto (fun t => |f t n|) (𝓝[>] 0) (𝓝 |g n|) := (hlim n).abs
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hdom t ht.1 ht.2.le n
  have hgs : Summable g := Summable.of_norm_bounded hb (fun n => by simpa [Real.norm_eq_abs] using hgn n)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htail : Tendsto (fun M => (∑' n, bound n) - ∑ n ∈ Finset.range M, bound n) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∑' n, bound n)).sub hb.hasSum.tendsto_sum_nat
    simpa [sub_self] using h
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp htail (ε / 3) (by linarith))
  have hM_bound : ∑' i : ℕ, bound (i + M) < ε / 3 := by
    have h0 := hM M le_rfl
    rw [Real.dist_eq, sub_zero] at h0
    have hsplit := hb.sum_add_tsum_nat_add M
    have hnn : 0 ≤ ∑' i : ℕ, bound (i + M) :=
      tsum_nonneg fun i => le_trans (abs_nonneg (g (i + M))) (hgn (i + M))
    have heq : (∑' n, bound n) - ∑ n ∈ Finset.range M, bound n = ∑' i : ℕ, bound (i + M) := by
      linarith
    rw [heq, abs_of_nonneg hnn] at h0
    exact h0
  have hfin : Tendsto (fun t => ∑ n ∈ Finset.range M, f t n) (𝓝[>] 0)
      (𝓝 (∑ n ∈ Finset.range M, g n)) :=
    tendsto_finsetSum _ fun n _ => hlim n
  have hfin_ev := Metric.tendsto_nhds.mp hfin (ε / 3) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hfin_ev] with t ht hft
  rw [Real.dist_eq] at hft ⊢
  have hfs : Summable (f t) :=
    Summable.of_norm_bounded hb (fun n => by simpa [Real.norm_eq_abs] using hdom t ht.1 ht.2.le n)
  rw [← hfs.sum_add_tsum_nat_add M, ← hgs.sum_add_tsum_nat_add M]
  have htr : |(∑ n ∈ Finset.range M, f t n + ∑' i, f t (i + M)) -
      (∑ n ∈ Finset.range M, g n + ∑' i, g (i + M))| ≤
      |∑ n ∈ Finset.range M, f t n - ∑ n ∈ Finset.range M, g n| +
      |∑' i, f t (i + M)| + |∑' i, g (i + M)| := by
    have : (∑ n ∈ Finset.range M, f t n + ∑' i, f t (i + M)) -
        (∑ n ∈ Finset.range M, g n + ∑' i, g (i + M)) =
        (∑ n ∈ Finset.range M, f t n - ∑ n ∈ Finset.range M, g n) +
        (∑' i, f t (i + M) - ∑' i, g (i + M)) := by ring
    rw [this]
    have h1 := abs_add_le (∑ n ∈ Finset.range M, f t n - ∑ n ∈ Finset.range M, g n)
      (∑' i, f t (i + M) - ∑' i, g (i + M))
    have h2 := abs_sub (∑' i, f t (i + M)) (∑' i, g (i + M))
    linarith
  have hb_shift : Summable (fun i => bound (i + M)) :=
    hb.comp_injective (add_left_injective M)
  have hfs_shift : Summable (fun i => |f t (i + M)|) :=
    hb_shift.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun i => hdom t ht.1 ht.2.le (i + M))
  have hgs_shift : Summable (fun i => |g (i + M)|) :=
    hb_shift.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun i => hgn (i + M))
  have hfs_norm : Summable (fun i => ‖f t (i + M)‖) :=
    hfs_shift.congr fun i => (Real.norm_eq_abs _).symm
  have hgs_norm : Summable (fun i => ‖g (i + M)‖) :=
    hgs_shift.congr fun i => (Real.norm_eq_abs _).symm
  have hf_tail : |∑' i, f t (i + M)| ≤ ∑' i, bound (i + M) := by
    have h1 : |∑' i, f t (i + M)| ≤ ∑' i, |f t (i + M)| := by
      have h0 := norm_tsum_le_tsum_norm hfs_norm
      rw [Real.norm_eq_abs] at h0
      simp_rw [Real.norm_eq_abs] at h0
      exact h0
    exact le_trans h1 (Summable.tsum_le_tsum (fun i => hdom t ht.1 ht.2.le (i + M)) hfs_shift hb_shift)
  have hg_tail : |∑' i, g (i + M)| ≤ ∑' i, bound (i + M) := by
    have h1 : |∑' i, g (i + M)| ≤ ∑' i, |g (i + M)| := by
      have h0 := norm_tsum_le_tsum_norm hgs_norm
      rw [Real.norm_eq_abs] at h0
      simp_rw [Real.norm_eq_abs] at h0
      exact h0
    exact le_trans h1 (Summable.tsum_le_tsum (fun i => hgn (i + M)) hgs_shift hb_shift)
  linarith

/-
Part 4: Elementary `t → 0^+` limits for `t * ζ(1 + t)`, `L(1 + t, χ₄)`, and `B(t)`.
-/

private noncomputable def zetaTerm (t : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n : ℝ) ^ (-(1 + t))

private lemma summable_zetaTerm {t : ℝ} (ht : 0 < t) : Summable (zetaTerm t) := by
  have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + t))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  refine h0.congr fun n => ?_
  unfold zetaTerm
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith : (1 + t) ≠ 0)]
  · rw [if_neg hn, Real.rpow_neg (Nat.cast_nonneg n)]

private lemma zetaTerm_nonneg (t : ℝ) (n : ℕ) : 0 ≤ zetaTerm t n := by
  unfold zetaTerm
  split_ifs
  · exact le_rfl
  · positivity

private lemma zeta_mul_t_bounds {t : ℝ} (ht : 0 < t) :
    1 ≤ t * (∑' n, zetaTerm t n) ∧ t * (∑' n, zetaTerm t n) ≤ 1 + t := by
  have hs := summable_zetaTerm ht
  constructor
  · have hstep : ∀ n : ℕ, 1 ≤ n →
        (n : ℝ) ^ (-t) - ((n + 1 : ℕ) : ℝ) ^ (-t) ≤ t * zetaTerm t n := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
        have hsub : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have hexp : 1 - t / (n : ℝ) ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ t := by
        rw [Real.rpow_def_of_pos (div_pos hn_pos hn1_pos)]
        have hlog_inv : Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) =
            -Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        rw [hlog_inv]
        have h1 : 1 - t / (n : ℝ) ≤ 1 + (-Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * t) := by
          have : t * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ t / (n : ℝ) := by
            calc t * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ))
                ≤ t * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hlog ht.le
              _ = t / (n : ℝ) := by ring
          linarith
        exact le_trans h1 (by linarith [Real.add_one_le_exp (-Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * t)])
      have hmul := mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hn_pos.le (-t))
      have hrhs : (n : ℝ) ^ (-t) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ t =
          ((n + 1 : ℕ) : ℝ) ^ (-t) := by
        rw [Real.div_rpow hn_pos.le hn1_pos.le, Real.rpow_neg hn_pos.le, Real.rpow_neg hn1_pos.le]
        have hne : (n : ℝ) ^ t ≠ 0 := (Real.rpow_pos_of_pos hn_pos t).ne'
        field_simp
      have hlhs : (n : ℝ) ^ (-t) * (1 - t / (n : ℝ)) = (n : ℝ) ^ (-t) - t * zetaTerm t n := by
        rw [zetaTerm, if_neg (by omega : n ≠ 0)]
        have hpow : (n : ℝ) ^ (-(1 + t)) = (n : ℝ) ^ (-t) / (n : ℝ) := by
          rw [show -(1 + t) = -t + (-1) by ring, Real.rpow_add hn_pos, Real.rpow_neg_one, div_eq_mul_inv]
        rw [hpow]; ring
      linarith
    have hsum_ge : ∀ N : ℕ, 1 - ((N + 1 : ℕ) : ℝ) ^ (-t) ≤
        t * ∑ n ∈ Finset.range (N + 1), zetaTerm t n := by
      intro N
      rw [Finset.sum_range_succ', show zetaTerm t 0 = 0 from if_pos rfl, add_zero, Finset.mul_sum]
      have htele : ∑ k ∈ Finset.range N,
          (((k + 1 : ℕ) : ℝ) ^ (-t) - ((k + 2 : ℕ) : ℝ) ^ (-t)) =
          1 - ((N + 1 : ℕ) : ℝ) ^ (-t) := by
        induction N with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          ring
      rw [← htele]
      exact Finset.sum_le_sum fun k _ => hstep (k + 1) (by omega)
    have ht_lim : Tendsto (fun N : ℕ => 1 - ((N + 1 : ℕ) : ℝ) ^ (-t)) atTop (𝓝 1) := by
      have hpow : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-t)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop ht).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using tendsto_const_nhds.sub hpow
    have hr_lim : Tendsto (fun N : ℕ => t * ∑ n ∈ Finset.range (N + 1), zetaTerm t n)
        atTop (𝓝 (t * ∑' n, zetaTerm t n)) :=
      tendsto_const_nhds.mul (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    exact le_of_tendsto_of_tendsto ht_lim hr_lim (Eventually.of_forall hsum_ge)
  · have hstep : ∀ n : ℕ, 1 ≤ n →
        t * zetaTerm t (n + 1) ≤ (n : ℝ) ^ (-t) - ((n + 1 : ℕ) : ℝ) ^ (-t) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog : 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        have h := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
        have hsub : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = 1 / ((n + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have hexp : 1 + t / ((n + 1 : ℕ) : ℝ) ≤ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ t := by
        rw [Real.rpow_def_of_pos (div_pos hn1_pos hn_pos)]
        have h1 : 1 + t / ((n + 1 : ℕ) : ℝ) ≤ Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * t + 1 := by
          have : t / ((n + 1 : ℕ) : ℝ) ≤ t * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
            calc t / ((n + 1 : ℕ) : ℝ) = t * (1 / ((n + 1 : ℕ) : ℝ)) := by ring
              _ ≤ t * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left hlog ht.le
          linarith
        exact le_trans h1 (Real.add_one_le_exp _)
      have hmul := mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hn1_pos.le (-t))
      have hrhs : ((n + 1 : ℕ) : ℝ) ^ (-t) * (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ t = (n : ℝ) ^ (-t) := by
        rw [Real.div_rpow hn1_pos.le hn_pos.le, Real.rpow_neg hn1_pos.le, Real.rpow_neg hn_pos.le]
        have hne : ((n + 1 : ℕ) : ℝ) ^ t ≠ 0 := (Real.rpow_pos_of_pos hn1_pos t).ne'
        field_simp
      have hlhs : ((n + 1 : ℕ) : ℝ) ^ (-t) * (1 + t / ((n + 1 : ℕ) : ℝ)) =
          ((n + 1 : ℕ) : ℝ) ^ (-t) + t * zetaTerm t (n + 1) := by
        rw [zetaTerm, if_neg (by omega : n + 1 ≠ 0)]
        have hpow : ((n + 1 : ℕ) : ℝ) ^ (-(1 + t)) = ((n + 1 : ℕ) : ℝ) ^ (-t) / ((n + 1 : ℕ) : ℝ) := by
          rw [show -(1 + t) = -t + (-1) by ring, Real.rpow_add hn1_pos, Real.rpow_neg_one, div_eq_mul_inv]
        rw [hpow]; ring
      linarith
    have hsum_le : ∀ N : ℕ, t * ∑ n ∈ Finset.range (N + 2), zetaTerm t n ≤ 1 + t := by
      intro N
      rw [Finset.sum_range_succ', show zetaTerm t 0 = 0 from if_pos rfl, add_zero,
          Finset.sum_range_succ', show zetaTerm t 1 = 1 by simp [zetaTerm],
          mul_add, mul_one, Finset.mul_sum]
      have htele : ∑ k ∈ Finset.range N,
          (((k + 1 : ℕ) : ℝ) ^ (-t) - ((k + 2 : ℕ) : ℝ) ^ (-t)) =
          1 - ((N + 1 : ℕ) : ℝ) ^ (-t) := by
        induction N with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) => hstep (k + 1) (by omega)
      rw [htele] at hsum
      have hnn : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ (-t) := Real.rpow_nonneg (by positivity) _
      linarith
    have hr_lim : Tendsto (fun N : ℕ => t * ∑ n ∈ Finset.range (N + 2), zetaTerm t n)
        atTop (𝓝 (t * ∑' n, zetaTerm t n)) :=
      tendsto_const_nhds.mul (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2))
    exact le_of_tendsto hr_lim (Eventually.of_forall hsum_le)

private lemma tendsto_t_mul_zeta :
    Tendsto (fun t : ℝ => t * ∑' n, zetaTerm t n) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (continuousWithinAt_id (s := Set.Ioi 0) (x := 0))) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (zeta_mul_t_bounds ht).1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (zeta_mul_t_bounds ht).2

private noncomputable def LchiTerm (t : ℝ) (n : ℕ) : ℝ :=
  chi4 n * (n : ℝ) ^ (-(1 + t))

private lemma summable_abs_LchiTerm {t : ℝ} (ht : 0 < t) :
    Summable (fun n => |LchiTerm t n|) := by
  refine (summable_zetaTerm ht).of_nonneg_of_le (fun _ => abs_nonneg _) fun n => ?_
  unfold LchiTerm zetaTerm
  rcases eq_or_ne n 0 with rfl | hn
  · simp [chi4]
  rw [if_neg hn, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  calc |chi4 n| * (n : ℝ) ^ (-(1 + t))
      ≤ 1 * (n : ℝ) ^ (-(1 + t)) :=
        mul_le_mul_of_nonneg_right (abs_chi4_le_one n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ = (n : ℝ) ^ (-(1 + t)) := one_mul _

private noncomputable def Lpair (t : ℝ) (k : ℕ) : ℝ :=
  ((4 * k + 1 : ℕ) : ℝ) ^ (-(1 + t)) - ((4 * k + 3 : ℕ) : ℝ) ^ (-(1 + t))

private lemma Lpair_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    0 ≤ Lpair t k ∧ Lpair t k ≤ 4 / ((4 * k + 1 : ℕ) : ℝ) ^ 2 := by
  unfold Lpair
  set u : ℝ := ((4 * k + 1 : ℕ) : ℝ)
  set v : ℝ := ((4 * k + 3 : ℕ) : ℝ)
  have hu : 1 ≤ u := by dsimp only [u]; exact_mod_cast (show 1 ≤ 4 * k + 1 by omega)
  have huv : u ≤ v := by dsimp only [u, v]; exact_mod_cast (show 4 * k + 1 ≤ 4 * k + 3 by omega)
  have hv_eq : v = u + 2 := by dsimp only [u, v]; push_cast; ring
  have hpos_u : 0 < u := by linarith
  have hpos_v : 0 < v := by linarith
  constructor
  · rw [sub_nonneg, Real.rpow_neg hpos_u.le, Real.rpow_neg hpos_v.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hpos_u _) (Real.rpow_le_rpow hpos_u.le huv (by linarith))
  · have hratio_le : u / v ≤ 1 := (div_le_one hpos_v).mpr huv
    have hratio_pos : 0 < u / v := div_pos hpos_u hpos_v
    have hpow_ge : (u / v) ^ (2 : ℝ) ≤ (u / v) ^ (1 + t) :=
      Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le (by linarith)
    have hsq : (u / v) ^ (2 : ℝ) = (u / v) ^ 2 := Real.rpow_two (u / v)
    rw [hsq] at hpow_ge
    have hfact : u ^ (-(1 + t)) - v ^ (-(1 + t)) = u ^ (-(1 + t)) * (1 - (u / v) ^ (1 + t)) := by
      rw [Real.div_rpow hpos_u.le hpos_v.le, Real.rpow_neg hpos_u.le, Real.rpow_neg hpos_v.le]
      have hu0 : u ^ (1 + t) ≠ 0 := (Real.rpow_pos_of_pos hpos_u _).ne'
      field_simp
    rw [hfact]
    have h1 : 1 - (u / v) ^ (1 + t) ≤ 1 - (u / v) ^ 2 := by linarith
    have h2 : 1 - (u / v) ^ 2 ≤ 4 / u := by
      rw [hv_eq]
      have hden : (u + 2) ^ 2 > 0 := by positivity
      rw [div_pow, show 1 - u ^ 2 / (u + 2) ^ 2 = (4 * u + 4) / (u + 2) ^ 2 by field_simp; ring]
      rw [div_le_div_iff₀ hden hpos_u]
      nlinarith
    have hu_inv : u ^ (-(1 + t)) ≤ 1 / u := by
      rw [Real.rpow_neg hpos_u.le, one_div]
      have hge : u ^ (1 : ℝ) ≤ u ^ (1 + t) :=
        Real.rpow_le_rpow_of_exponent_le hu (by linarith)
      rw [Real.rpow_one] at hge
      exact inv_anti₀ hpos_u hge
    calc u ^ (-(1 + t)) * (1 - (u / v) ^ (1 + t))
        ≤ (1 / u) * (4 / u) :=
          mul_le_mul hu_inv (le_trans h1 h2) (sub_nonneg.mpr (Real.rpow_le_one hratio_pos.le hratio_le (by linarith)))
            (by positivity)
      _ = 4 / u ^ 2 := by ring

private lemma summable_four_div_sq :
    Summable (fun k : ℕ => (4 : ℝ) / ((4 * k + 1 : ℕ) : ℝ) ^ 2) := by
  have h1 : Summable (fun n : ℕ => (4 : ℝ) * ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).mul_left 4
  have hcomp : Summable (fun k : ℕ => (4 : ℝ) * (((4 * k + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
    h1.comp_injective (fun a b h => by omega)
  refine hcomp.congr fun k => ?_
  rw [Real.rpow_two, div_eq_mul_inv]

private lemma Lchi_eq_tsum_Lpair {t : ℝ} (ht : 0 < t) :
    ∑' n, LchiTerm t n = ∑' k, Lpair t k := by
  have hLs : Summable (LchiTerm t) :=
    Summable.of_norm (by simpa [Real.norm_eq_abs] using summable_abs_LchiTerm ht)
  have hPs : Summable (Lpair t) := by
    have hdom : Summable (fun k : ℕ => ((4 * k + 1 : ℕ) : ℝ) ^ (-(1 + t)) +
        ((4 * k + 3 : ℕ) : ℝ) ^ (-(1 + t))) := by
      have hz := summable_zetaTerm ht
      have h1 : Summable (fun k : ℕ => zetaTerm t (4 * k + 1)) :=
        hz.comp_injective (fun a b h => by omega)
      have h2 : Summable (fun k : ℕ => zetaTerm t (4 * k + 3)) :=
        hz.comp_injective (fun a b h => by omega)
      exact (h1.add h2).congr fun k => by simp [zetaTerm]
    exact Summable.of_norm_bounded hdom fun k => by
      rw [Real.norm_eq_abs]
      have h1 : 0 ≤ ((4 * k + 1 : ℕ) : ℝ) ^ (-(1 + t)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have h2 : 0 ≤ ((4 * k + 3 : ℕ) : ℝ) ^ (-(1 + t)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have h3 := abs_sub (((4 * k + 1 : ℕ) : ℝ) ^ (-(1 + t))) (((4 * k + 3 : ℕ) : ℝ) ^ (-(1 + t)))
      rw [abs_of_nonneg h1, abs_of_nonneg h2] at h3
      exact h3
  have hpartial : ∀ K : ℕ,
      ∑ n ∈ Finset.range (4 * K), LchiTerm t n = ∑ k ∈ Finset.range K, Lpair t k := by
    intro K
    induction K with
    | zero => simp
    | succ m ih =>
      rw [show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have h0 : LchiTerm t (4 * m) = 0 := by simp [LchiTerm, chi4]
      have h1 : LchiTerm t (4 * m + 1) = ((4 * m + 1 : ℕ) : ℝ) ^ (-(1 + t)) := by
        simp [LchiTerm, chi4, show (4 * m + 1) % 4 = 1 by omega]
      have h2 : LchiTerm t (4 * m + 1 + 1) = 0 := by
        simp [LchiTerm, chi4, show (4 * m + 1 + 1) % 4 = 2 by omega]
      have h3 : LchiTerm t (4 * m + 1 + 1 + 1) = -((4 * m + 3 : ℕ) : ℝ) ^ (-(1 + t)) := by
        simp [LchiTerm, chi4, show (4 * m + 1 + 1 + 1) % 4 = 3 by omega,
          show 4 * m + 1 + 1 + 1 = 4 * m + 3 by omega]
      rw [h0, h1, h2, h3]
      unfold Lpair
      ring
  have hL_lim : Tendsto (fun K => ∑ n ∈ Finset.range (4 * K), LchiTerm t n)
      atTop (𝓝 (∑' n, LchiTerm t n)) := by
    refine hLs.hasSum.tendsto_sum_nat.comp ?_
    rw [Filter.tendsto_atTop_atTop]
    exact fun b => ⟨b, fun K hK => by omega⟩
  have hP_lim : Tendsto (fun K => ∑ k ∈ Finset.range K, Lpair t k)
      atTop (𝓝 (∑' k, Lpair t k)) := hPs.hasSum.tendsto_sum_nat
  simp_rw [hpartial] at hL_lim
  exact tendsto_nhds_unique hL_lim hP_lim

private noncomputable def L1Val : ℝ := ∑' k : ℕ, Lpair 0 k

private lemma summable_Lpair_zero : Summable (Lpair 0) :=
  summable_four_div_sq.of_nonneg_of_le
    (fun k => (Lpair_bounds le_rfl zero_le_one k).1)
    (fun k => (Lpair_bounds le_rfl zero_le_one k).2)

private lemma tendsto_Lchi :
    Tendsto (fun t => ∑' n, LchiTerm t n) (𝓝[>] 0) (𝓝 L1Val) := by
  have hpair : Tendsto (fun t => ∑' k, Lpair t k) (𝓝[>] 0) (𝓝 L1Val) := by
    refine tendsto_tsum_dom summable_four_div_sq ?_ ?_
    · intro t ht0 ht1 k
      have hb := Lpair_bounds ht0.le ht1 k
      rw [abs_of_nonneg hb.1]
      exact hb.2
    · intro k
      unfold Lpair
      have h1 : ContinuousAt (fun t : ℝ => ((4 * k + 1 : ℕ) : ℝ) ^ (-(1 + t))) 0 := by
        have hpos : (0 : ℝ) < ((4 * k + 1 : ℕ) : ℝ) := by positivity
        exact (Real.continuousAt_const_rpow hpos.ne').comp
          (continuousAt_const.add continuousAt_id).neg
      have h2 : ContinuousAt (fun t : ℝ => ((4 * k + 3 : ℕ) : ℝ) ^ (-(1 + t))) 0 := by
        have hpos : (0 : ℝ) < ((4 * k + 3 : ℕ) : ℝ) := by positivity
        exact (Real.continuousAt_const_rpow hpos.ne').comp
          (continuousAt_const.add continuousAt_id).neg
      exact (h1.sub h2).tendsto.mono_left nhdsWithin_le_nhds
  refine hpair.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (Lchi_eq_tsum_Lpair ht).symm

private lemma L1Val_bounds : (2 : ℝ) / 3 ≤ L1Val ∧ L1Val ≤ 13 / 15 := by
  unfold L1Val
  constructor
  · have hle := summable_Lpair_zero.sum_le_tsum (Finset.range 1)
      (fun k _ => (Lpair_bounds le_rfl zero_le_one k).1)
    have hv : ∑ k ∈ Finset.range 1, Lpair 0 k = 2 / 3 := by
      simp only [Finset.sum_range_one, Lpair]
      norm_num
    linarith
  · have hpartial : ∀ K : ℕ, 1 ≤ K → ∑ k ∈ Finset.range K, Lpair 0 k ≤ 13 / 15 := by
      intro K hK
      have hrec : ∀ m : ℕ,
          ∑ k ∈ Finset.range (m + 1), Lpair 0 k =
            1 - (∑ j ∈ Finset.range m,
              (((4 * j + 3 : ℕ) : ℝ)⁻¹ - ((4 * j + 5 : ℕ) : ℝ)⁻¹)) -
              ((4 * m + 3 : ℕ) : ℝ)⁻¹ := by
        intro m
        induction m with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, Lpair]
          norm_num
        | succ m' ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
          unfold Lpair
          simp only [add_zero, Real.rpow_neg_one]
          have h4 : 4 * (m' + 1) + 1 = 4 * m' + 5 := by omega
          rw [h4]
          ring
      obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
      rw [hrec m]
      rcases m with _ | m'
      · simp; norm_num
      · rw [Finset.sum_range_succ']
        have hnn_sum : 0 ≤ ∑ j ∈ Finset.range m',
            (((4 * (j + 1) + 3 : ℕ) : ℝ)⁻¹ - ((4 * (j + 1) + 5 : ℕ) : ℝ)⁻¹) := by
          refine Finset.sum_nonneg fun j _ => ?_
          rw [sub_nonneg]
          refine inv_anti₀ (by positivity) ?_
          exact_mod_cast (show 4 * (j + 1) + 3 ≤ 4 * (j + 1) + 5 by omega)
        have hnn_last : 0 ≤ ((4 * (m' + 1) + 3 : ℕ) : ℝ)⁻¹ := by positivity
        have hfirst : ((4 * 0 + 3 : ℕ) : ℝ)⁻¹ - ((4 * 0 + 5 : ℕ) : ℝ)⁻¹ = 2 / 15 := by norm_num
        linarith
    have hlim := summable_Lpair_zero.hasSum.tendsto_sum_nat
    exact le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, hpartial⟩)

private noncomputable def bTerm (t : ℝ) (n : ℕ) : ℝ :=
  bAF n * (n : ℝ) ^ (-(1 + t))

private lemma tendsto_B :
    Tendsto (fun t => ∑' n, bTerm t n) (𝓝[>] 0) (𝓝 (∑' n, bAF n / (n : ℝ))) := by
  refine tendsto_tsum_dom summable_abs_bAF_div ?_ ?_
  · intro t ht0 _ n
    unfold bTerm
    rcases eq_or_ne n 0 with rfl | hn
    · simp [bAF.map_zero]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hpow : (n : ℝ) ^ (-(1 + t)) ≤ 1 / (n : ℝ) := by
      rw [Real.rpow_neg (by linarith), one_div]
      have hge : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (1 + t) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      rw [Real.rpow_one] at hge
      exact inv_anti₀ (by linarith) hge
    calc |bAF n| * (n : ℝ) ^ (-(1 + t))
        ≤ |bAF n| * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ = |bAF n| / (n : ℝ) := by ring
  · intro n
    unfold bTerm
    rcases eq_or_ne n 0 with rfl | hn
    · simp [bAF.map_zero]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hc : ContinuousAt (fun t : ℝ => bAF n * (n : ℝ) ^ (-(1 + t))) 0 :=
      continuousAt_const.mul ((Real.continuousAt_const_rpow hn_pos.ne').comp
        (continuousAt_const.add continuousAt_id).neg)
    have heq : bAF n * (n : ℝ) ^ (-(1 + (0 : ℝ))) = bAF n / (n : ℝ) := by
      rw [add_zero, Real.rpow_neg_one, div_eq_mul_inv]
    rw [← heq]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-
Part 5: Exact convolution identity for `t > 0` and final assembly of `OMA.solution`.
-/

private noncomputable def aTerm (t : ℝ) (n : ℕ) : ℝ :=
  aAF n * (n : ℝ) ^ (-(1 + t))

private lemma summable_card_divisors_rpow {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => (n.divisors.card : ℝ) * (n : ℝ) ^ (-(1 + t))) := by
  have hz := summable_zetaTerm ht
  have hz_abs : Summable (fun n => |zetaTerm t n|) :=
    hz.congr fun n => (abs_of_nonneg (zetaTerm_nonneg t n)).symm
  have hconv := summable_dirichlet_conv (show zetaTerm t 0 = 0 from if_pos rfl)
    (show zetaTerm t 0 = 0 from if_pos rfl) hz_abs hz_abs
  refine hconv.congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have heq : ∑ d ∈ n.divisors, zetaTerm t d * zetaTerm t (n / d) =
      (n.divisors.card : ℝ) * (n : ℝ) ^ (-(1 + t)) := by
    have hterm : ∀ d ∈ n.divisors, zetaTerm t d * zetaTerm t (n / d) = (n : ℝ) ^ (-(1 + t)) := by
      intro d hd
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)
        (Nat.pos_of_mem_divisors hd)).ne'
      rw [zetaTerm, if_neg hd0, zetaTerm, if_neg hq0,
          ← Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg (n / d))]
      have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      rw [hmul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [heq, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))]

private lemma summable_abs_aTerm {t : ℝ} (ht : 0 < t) :
    Summable (fun n => |aTerm t n|) := by
  refine (summable_card_divisors_rpow ht).of_nonneg_of_le (fun _ => abs_nonneg _) fun n => ?_
  unfold aTerm
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact mul_le_mul_of_nonneg_right (abs_aAF_le_card_divisors n)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)

private lemma dirichlet_factorization {t : ℝ} (ht : 0 < t) :
    (∑' d, aTerm t d) * ((∑' n, zetaTerm t n) * (∑' m, LchiTerm t m)) = ∑' n, bTerm t n := by
  have hz_abs : Summable (fun n => |zetaTerm t n|) :=
    (summable_zetaTerm ht).congr fun n => (abs_of_nonneg (zetaTerm_nonneg t n)).symm
  have hL_abs := summable_abs_LchiTerm ht
  have ha_abs := summable_abs_aTerm ht
  have hstep1 := tsum_dirichlet_mul (show zetaTerm t 0 = 0 from if_pos rfl)
    (show LchiTerm t 0 = 0 by simp [LchiTerm, chi4]) hz_abs hL_abs
  have hr2_eq : ∀ m : ℕ,
      (∑ d ∈ m.divisors, zetaTerm t d * LchiTerm t (m / d)) = r2AF m * (m : ℝ) ^ (-(1 + t)) := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [r2AF.map_zero]
    rw [r2AF_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    rw [zetaTerm, if_neg hd0, LchiTerm]
    have hmul : (d : ℝ) ^ (-(1 + t)) * ((m / d : ℕ) : ℝ) ^ (-(1 + t)) = (m : ℝ) ^ (-(1 + t)) := by
      rw [← Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg (m / d))]
      congr 1
      exact_mod_cast Nat.mul_div_cancel' hdvd
    calc (d : ℝ) ^ (-(1 + t)) * (chi4 (m / d) * ((m / d : ℕ) : ℝ) ^ (-(1 + t)))
        = chi4 (m / d) * ((d : ℝ) ^ (-(1 + t)) * ((m / d : ℕ) : ℝ) ^ (-(1 + t))) := by ring
      _ = chi4 (m / d) * (m : ℝ) ^ (-(1 + t)) := by rw [hmul]
  simp_rw [hr2_eq] at hstep1
  rw [hstep1]
  have hr2_abs : Summable (fun m => |r2AF m * (m : ℝ) ^ (-(1 + t))|) := by
    refine (summable_card_divisors_rpow ht).of_nonneg_of_le (fun _ => abs_nonneg _) fun m => ?_
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)]
    exact mul_le_mul_of_nonneg_right (abs_r2AF_le_card_divisors m)
      (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  have hstep2 := tsum_dirichlet_mul (show aTerm t 0 = 0 by simp [aTerm, aAF.map_zero])
    (show r2AF 0 * ((0 : ℕ) : ℝ) ^ (-(1 + t)) = 0 by simp [r2AF.map_zero]) ha_abs hr2_abs
  rw [hstep2]
  congr 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [bTerm, bAF.map_zero]
  rw [bTerm, bAF_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  unfold aTerm
  have hmul : (d : ℝ) ^ (-(1 + t)) * ((n / d : ℕ) : ℝ) ^ (-(1 + t)) = (n : ℝ) ^ (-(1 + t)) := by
    rw [← Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg (n / d))]
    congr 1
    exact_mod_cast Nat.mul_div_cancel' hdvd
  calc aAF d * (d : ℝ) ^ (-(1 + t)) * (r2AF (n / d) * ((n / d : ℕ) : ℝ) ^ (-(1 + t)))
      = aAF d * r2AF (n / d) * ((d : ℝ) ^ (-(1 + t)) * ((n / d : ℕ) : ℝ) ^ (-(1 + t))) := by ring
    _ = aAF d * r2AF (n / d) * (n : ℝ) ^ (-(1 + t)) := by rw [hmul]

private lemma partialSum_eq_aTerm (t : ℝ) (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N,
      ((moebius d : ℝ) * (d.count (fun n => d ∣ n ^ 2 + 1) : ℝ)) / (d : ℝ) *
        Real.exp (-t * Real.log (d : ℝ))) =
      ∑ d ∈ Finset.range (N + 1), aTerm t d := by
  have h0 : aTerm t 0 = 0 := by simp [aTerm, aAF.map_zero]
  rw [Finset.sum_range_succ', h0, add_zero]
  refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
  · intro d hd; rw [Finset.mem_Icc] at hd; rw [Finset.mem_range]; omega
  · intro d₁ hd₁ d₂ hd₂ h; rw [Finset.mem_Icc] at hd₁ hd₂; omega
  · intro k hk; rw [Finset.mem_range] at hk
    exact ⟨k + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro d hd
    rw [Finset.mem_Icc] at hd
    have hdm : d - 1 + 1 = d := by omega
    rw [hdm]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    unfold aTerm aAF rho
    change ((moebius d : ℝ) * (d.count (fun n => d ∣ n ^ 2 + 1) : ℝ)) / (d : ℝ) *
        Real.exp (-t * Real.log (d : ℝ)) =
      ((moebius d : ℝ) * (d.count (fun n => d ∣ n ^ 2 + 1) : ℝ)) * (d : ℝ) ^ (-(1 + t))
    have hexp : (d : ℝ) ^ (-(1 + t)) = (d : ℝ)⁻¹ * Real.exp (-t * Real.log (d : ℝ)) := by
      rw [Real.rpow_def_of_pos hd_pos,
          show Real.log (d : ℝ) * -(1 + t) = -Real.log (d : ℝ) + (-t * Real.log (d : ℝ)) by ring,
          Real.exp_add, Real.exp_neg, Real.exp_log hd_pos]
    rw [hexp, div_eq_mul_inv, mul_assoc]

end Landau4DirichletH2

open Finset ArithmeticFunction Filter Landau4DirichletH2
open scoped Topology

theorem OMA.solution :
    OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R2_H1_R1.H2 := by
  let c : ℝ := (∑' n, bAF n / (n : ℝ)) / L1Val
  have hL1 := L1Val_bounds
  have hL1_pos : 0 < L1Val := by linarith
  have hB_ge := tsum_bAF_div_ge
  have hc_ge : (3 : ℝ) / 4 ≤ c := by
    dsimp only [c]
    rw [le_div_iff₀ hL1_pos]
    nlinarith
  refine ⟨c, hc_ge, fun ε hε => ?_⟩
  have hden : Tendsto (fun t => (t * ∑' n, zetaTerm t n) * (∑' n, LchiTerm t n))
      (𝓝[>] 0) (𝓝 (1 * L1Val)) :=
    tendsto_t_mul_zeta.mul tendsto_Lchi
  have hquot : Tendsto (fun t => (∑' d, aTerm t d) / t) (𝓝[>] 0) (𝓝 c) := by
    have hdiv := tendsto_B.div hden (by linarith : (1 : ℝ) * L1Val ≠ 0)
    rw [one_mul] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      (Metric.tendsto_nhds.mp tendsto_Lchi (1 / 3) (by norm_num))] with t ht hLt
    have hLpos : 0 < ∑' n, LchiTerm t n := by
      rw [Real.dist_eq] at hLt
      linarith [abs_sub_lt_iff.mp hLt]
    have hzt_pos : 0 < t * ∑' n, zetaTerm t n := by linarith [(zeta_mul_t_bounds ht).1]
    have hfac := dirichlet_factorization ht
    have htne : t ≠ 0 := ht.ne'
    have hden_ne : (t * ∑' n, zetaTerm t n) * (∑' n, LchiTerm t n) ≠ 0 :=
      mul_ne_zero hzt_pos.ne' hLpos.ne'
    dsimp only [Pi.div_apply]
    rw [div_eq_div_iff hden_ne htne]
    linear_combination -t * hfac
  have hnhds := Metric.tendsto_nhds.mp hquot (ε / 2) (by linarith)
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  refine ⟨δ, hδ, fun t ht0 htδ => ?_⟩
  have hFa_close : |(∑' d, aTerm t d) / t - c| < ε / 2 := by
    have hmem : t ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi (0 : ℝ) := by
      refine ⟨?_, ht0⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact htδ
    simpa [Real.dist_eq] using hδ_spec hmem
  have ha_sum : Summable (aTerm t) :=
    Summable.of_norm (by simpa [Real.norm_eq_abs] using summable_abs_aTerm ht0)
  have hpart_lim : Tendsto
      (fun N => (∑ d ∈ Finset.Icc 1 N,
        ((moebius d : ℝ) * (d.count (fun n => d ∣ n ^ 2 + 1) : ℝ)) / (d : ℝ) *
          Real.exp (-t * Real.log (d : ℝ))) / t)
      atTop (𝓝 ((∑' d, aTerm t d) / t)) := by
    simp_rw [partialSum_eq_aTerm t]
    exact (ha_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).div_const t
  have hev := Metric.tendsto_nhds.mp hpart_lim (ε / 2) (by linarith)
  filter_upwards [hev] with N hN
  rw [Real.dist_eq] at hN
  have htri := abs_add_le
    ((∑ d ∈ Finset.Icc 1 N,
      ((moebius d : ℝ) * (d.count (fun n => d ∣ n ^ 2 + 1) : ℝ)) / (d : ℝ) *
        Real.exp (-t * Real.log (d : ℝ))) / t - (∑' d, aTerm t d) / t)
    ((∑' d, aTerm t d) / t - c)
  have hsum_eq :
      ((∑ d ∈ Finset.Icc 1 N,
        ((moebius d : ℝ) * (d.count (fun n => d ∣ n ^ 2 + 1) : ℝ)) / (d : ℝ) *
          Real.exp (-t * Real.log (d : ℝ))) / t - (∑' d, aTerm t d) / t) +
      ((∑' d, aTerm t d) / t - c) =
      (∑ d ∈ Finset.Icc 1 N,
        ((moebius d : ℝ) * (d.count (fun n => d ∣ n ^ 2 + 1) : ℝ)) / (d : ℝ) *
          Real.exp (-t * Real.log (d : ℝ))) / t - c := by ring
  rw [hsum_eq] at htri
  linarith
