import OMAReductions.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R2_H1_R1
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-
Proof of `PrimesAndPerfectSquares.infinite_prime_sq_add_one.R2.H1.R1.H1`.
Author: Xavier Butler (with AI research assistance).

Let `ρ(d) = d.count (fun n => d ∣ n^2 + 1)` and `a(d) = μ(d) * ρ(d)`.
We prove that the partial sums `S(x) = ∑_{1 ≤ d ≤ ⌊x⌋} a(d)` satisfy `|S(x)| = O(x / (log x)^3)`,
which immediately implies `-(2^k) / (16 * k) ≤ S(j) - S(2^k)` for all `2^k ≤ j ≤ 2^(k+1)` and
sufficiently large `k`:
1. Via CRT and quadratic reciprocity (adapting the arithmetic setup from sibling PR #402692),
   `a * r₂ = b` where `r₂ = 1 * χ₄`, `|a(d)| ≤ r₂(d)`, and `b` is supported on powerful numbers
   with `∑' n, |b(n)| / n^(4/5) < ∞`. Thus `B(s) = ∑' n, b(n) n^(-s)` is holomorphic and bounded
   on `{s | 4/5 < s.re}` and `F_a(s) * ζ(s) * L(s, χ₄) = B(s)` for `1 < s.re`.
2. Euler-Maclaurin / Abel summation gives `O(log(|t| + 3))` upper bounds for `ζ(s)` and
   `L(s, χ₄)` in `σ ≥ 1 - 1 / log(|t| + 3)`, and Cauchy's estimate yields `O((log(|t| + 4))^2)`
   derivative bounds.
3. Combining Mathlib's 3-4-1 inequality `DirichletCharacter.norm_LFunction_product_ge_one` with
   the mean value theorem (Titchmarsh Sec. 3.11) produces a zero-free region
   `σ ≥ 1 - c / (log(|t| + 4))^9` with `‖1 / (ζ(s) L(s, χ₄))‖ ≤ C (log(|t| + 4))^14`, merged
   with compactness near `|t| ≤ 4` using Mathlib's nonvanishing on `Re(s) ≥ 1`.
4. Exact smoothed Perron inversion `(1 / (2 π)) ∫ (y^(c+it) / ((c+it)(c+1+it))) dt = max(0, 1 - 1/y)`
   and contour shifting from `c_x = 1 + 1 / log x` to `σ_T = 1 - c / (log(T+4))^9` with
   `T = exp((log x)^(1/10))` yield `|∑_{d ≤ x} a(d)(x - d)| = O(x^2 / (log x)^10)`.
5. Finite-difference unsmoothing at step `h = x / (log x)^3` together with the Dirichlet hyperbola
   short-interval bound `∑_{x < d ≤ x + h} r₂(d) ≤ h + O(√x)` yields `|S(x)| ≤ 2 x / (log x)^3`.
-/

namespace Landau4PntH1

open Finset ArithmeticFunction Filter MeasureTheory Complex
open scoped Topology

/-
Section 1: Arithmetic functions `ρ`, `a`, `χ₄`, `r₂`, `b`, short-interval bound, and `B(s)`.
-/

private def rho (d : ℕ) : ℕ :=
  d.count (fun n => d ∣ n ^ 2 + 1)

private lemma rho_zero : rho 0 = 0 := by simp [rho]
private lemma rho_one : rho 1 = 1 := by decide
private lemma rho_two : rho 2 = 1 := by decide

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

private def aAF : ArithmeticFunction ℝ :=
  ⟨fun d => (moebius d : ℝ) * (rho d : ℝ), by simp [rho_zero]⟩

private lemma aAF_apply (d : ℕ) : aAF d = (moebius d : ℝ) * (rho d : ℝ) := rfl

private lemma aAF_isMult : aAF.IsMultiplicative := by
  refine ⟨by simp [aAF, rho_one], fun {m n} hcop => ?_⟩
  simp only [aAF_apply]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, rho_mul_coprime hcop]
  push_cast
  ring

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
  rw [Nat.mul_mod m n 4]
  have hm : m % 4 < 4 := Nat.mod_lt m (by omega)
  have hn : n % 4 < 4 := Nat.mod_lt n (by omega)
  interval_cases (m % 4) <;> interval_cases (n % 4) <;> norm_num

private lemma abs_chi4_le_one (n : ℕ) : |chi4 n| ≤ 1 := by
  unfold chi4
  split_ifs <;> norm_num

private def chi4AF : ArithmeticFunction ℝ :=
  ⟨chi4, by simp [chi4]⟩

private lemma chi4AF_isMult : chi4AF.IsMultiplicative :=
  ⟨by simp [chi4AF, chi4], fun {_ _} _ => chi4_mul _ _⟩

private def chi4C : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private lemma chi4C_apply_nat (n : ℕ) : (chi4C (n : ZMod 4) : ℂ) = (chi4 n : ℂ) := by
  change ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) = (chi4 n : ℂ)
  have hz : ZMod.χ₄ (n : ZMod 4) = if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 := by
    have h4 : (n : ZMod 4) = ((n % 4 : ℕ) : ZMod 4) := by
      rw [← ZMod.natCast_mod n 4]
    rw [h4]
    have hm : n % 4 < 4 := Nat.mod_lt n (by omega)
    interval_cases (n % 4) <;> decide
  rw [hz]
  unfold chi4
  split_ifs <;> simp

private lemma chi4C_ne_one : chi4C ≠ 1 := by
  intro h
  have h3 : chi4C (3 : ZMod 4) = (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) :=
    congrArg (fun f : DirichletCharacter ℂ 4 => f (3 : ZMod 4)) h
  have hL : chi4C (3 : ZMod 4) = -1 := by
    simpa [chi4] using chi4C_apply_nat 3
  have hR : (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) = 1 := by
    have hu : IsUnit (3 : ZMod 4) := by decide
    exact MulChar.one_apply hu
  rw [hL, hR] at h3
  norm_num at h3

private lemma chi4C_sq : chi4C ^ 2 = 1 := by
  ext x
  rw [sq, MulChar.mul_apply, ← sq]
  have hunit : (1 : DirichletCharacter ℂ 4) (x : ZMod 4) = 1 := MulChar.one_apply x.isUnit
  rw [hunit]
  have hx := chi4C_apply_nat (x : ZMod 4).val
  rw [ZMod.natCast_zmod_val] at hx
  rw [hx]
  have hne0 : ((x : ZMod 4).val) % 4 = 1 ∨ ((x : ZMod 4).val) % 4 = 3 := by
    have hlt : (x : ZMod 4).val < 4 := ZMod.val_lt _
    have hu : IsUnit (((x : ZMod 4).val : ZMod 4)) := by
      rw [ZMod.natCast_zmod_val]; exact x.isUnit
    have hval : (x : ZMod 4).val = 0 ∨ (x : ZMod 4).val = 1 ∨ (x : ZMod 4).val = 2 ∨ (x : ZMod 4).val = 3 := by omega
    rcases hval with h | h | h | h
    · exfalso; rw [h] at hu; exact (by decide : ¬ IsUnit (0 : ZMod 4)) hu
    · left; omega
    · exfalso; rw [h] at hu; exact (by decide : ¬ IsUnit (2 : ZMod 4)) hu
    · right; omega
  unfold chi4
  rcases hne0 with h1 | h3
  · rw [if_pos h1]; norm_num
  · rw [if_neg (by omega), if_pos h3]; norm_num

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

private lemma r2AF_apply_symm (n : ℕ) : r2AF n = ∑ d ∈ n.divisors, chi4 d := by
  rw [r2AF_apply]
  have hdiv_mem : ∀ d ∈ n.divisors, n / d ∈ n.divisors := by
    intro d hd
    have h := Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd h.1, h.2⟩
  refine Finset.sum_bij (fun d _ => n / d) hdiv_mem ?_ ?_ ?_
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := Nat.mem_divisors.mp hd₁
    have h2 := Nat.mem_divisors.mp hd₂
    have hmul1 : d₁ * (n / d₁) = n := Nat.mul_div_cancel' h1.1
    have hmul2 : d₂ * (n / d₂) = n := Nat.mul_div_cancel' h2.1
    have hq : n / d₁ ≠ 0 := (Nat.pos_of_mem_divisors (hdiv_mem d₁ hd₁)).ne'
    rw [heq] at hmul1
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (heq ▸ hq)) (hmul1.trans hmul2.symm)
  · intro d hd
    have h := Nat.mem_divisors.mp hd
    exact ⟨n / d, hdiv_mem d hd, Nat.div_div_self h.1 h.2⟩
  · intro _ _; rfl

private lemma r2AF_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    r2AF (p ^ k) =
      if p = 2 then 1
      else if p % 4 = 1 then (k : ℝ) + 1
      else if Even k then 1 else 0 := by
  rw [r2AF_apply_symm, Nat.divisors_prime_pow hp, Finset.sum_map]
  change ∑ i ∈ Finset.range (k + 1), chi4 (p ^ i) = _
  have hpow : ∀ i, chi4 (p ^ i) = chi4 p ^ i := by
    intro i
    induction i with
    | zero => simp [chi4]
    | succ m ih => rw [pow_succ, chi4_mul, ih, pow_succ]
  simp_rw [hpow]
  by_cases h2 : p = 2
  · subst h2
    rw [if_pos rfl]
    have hc2 : chi4 2 = 0 := by simp [chi4]
    rw [hc2, Finset.sum_range_succ']
    simp [zero_pow]
  rw [if_neg h2]
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  by_cases h1 : p % 4 = 1
  · rw [if_pos h1, show chi4 p = 1 by simp [chi4, h1]]; simp
  · rw [if_neg h1, show chi4 p = -1 by simp [chi4, show p % 4 = 3 by omega]]
    clear hpow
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
        rw [if_neg hm, if_pos hms, pow_succ, (Nat.not_even_iff_odd.mp hm).neg_one_pow]; ring

private lemma nat_eq_prod_primeFactors_pow {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

private lemma factorization_eq_zero_of_notMem_primeFactors {n p : ℕ} (hp : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  rw [← Nat.support_factorization] at hp
  exact Finsupp.notMem_support_iff.mp hp

private lemma r2AF_nonneg (n : ℕ) : 0 ≤ r2AF n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [r2AF]
  rw [← nat_eq_prod_primeFactors_pow hn]
  have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      0 ≤ r2AF (∏ p ∈ S, p ^ (n.factorization p)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp [r2AF_isMult.map_one]
    | @insert p s hps ih =>
      intro hpr
      have hp : p.Prime := hpr p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
      have hcop : (p ^ n.factorization p).Coprime (∏ q ∈ s, q ^ n.factorization q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        exact (hp.coprime_iff_not_dvd.mpr fun hdvd =>
          hps ((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hdvd ▸ hq)).pow _ _
      rw [Finset.prod_insert hps, r2AF_isMult.map_mul_of_coprime hcop]
      refine mul_nonneg ?_ (ih hs)
      rw [r2AF_prime_pow hp]
      split_ifs <;> positivity
  exact hprod n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma abs_aAF_le_r2AF (n : ℕ) : |aAF n| ≤ r2AF n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [aAF, r2AF]
  by_cases hsf : Squarefree n
  · rw [← Nat.prod_primeFactors_of_squarefree hsf]
    have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
        |aAF (∏ p ∈ S, p)| ≤ r2AF (∏ p ∈ S, p) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp [aAF_isMult.map_one, r2AF_isMult.map_one]
      | @insert p s hps ih =>
        intro hpr
        have hp : p.Prime := hpr p (Finset.mem_insert_self p s)
        have hs : ∀ q ∈ s, q.Prime := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
        have hcop : p.Coprime (∏ q ∈ s, q) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          exact hp.coprime_iff_not_dvd.mpr fun hdvd =>
            hps ((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hdvd ▸ hq)
        rw [Finset.prod_insert hps, aAF_isMult.map_mul_of_coprime hcop,
            r2AF_isMult.map_mul_of_coprime hcop, abs_mul]
        refine mul_le_mul ?_ (ih hs) (abs_nonneg _) (r2AF_nonneg _)
        rw [aAF_apply, ArithmeticFunction.moebius_apply_prime hp, ← pow_one p, r2AF_prime_pow hp 1]
        by_cases h2 : p = 2
        · subst h2; simp [rho_two]
        have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
        by_cases h1 : p % 4 = 1
        · simp [h2, h1, rho_prime_mod_one hp h1]; norm_num
        · have h3 : p % 4 = 3 := by omega
          simp [h2, h1, rho_prime_mod_three hp h3]
    exact hprod n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  · rw [aAF_apply, moebius_eq_zero_of_not_squarefree hsf]
    simp only [Int.cast_zero, zero_mul, abs_zero]
    exact r2AF_nonneg n

private def bAF : ArithmeticFunction ℝ := aAF * r2AF

private lemma bAF_isMult : bAF.IsMultiplicative := aAF_isMult.mul r2AF_isMult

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
    rw [pow_one, aAF_apply, ArithmeticFunction.moebius_apply_prime hp]; simp
  have hdiv0 : p ^ (m + 1) / p ^ 0 = p ^ (m + 1) := by simp
  have hdiv1 : p ^ (m + 1) / p ^ 1 = p ^ m := by rw [Nat.pow_div (by omega) hp.pos]; simp
  rw [h0, h1, hdiv0, hdiv1, one_mul, r2AF_prime_pow hp (m + 1), r2AF_prime_pow hp m]
  by_cases h2 : p = 2
  · subst h2; simp only [rho_two]; norm_num
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  by_cases h1m : p % 4 = 1
  · simp only [if_neg h2, if_pos h1m, rho_prime_mod_one hp h1m]; push_cast; ring
  · have h3m : p % 4 = 3 := by omega
    simp only [if_neg h2, if_neg h1m, rho_prime_mod_three hp h3m]; ring

private lemma sum_linear_pow_le (q : ℝ) (hq : 2 < q) (M : ℕ) :
    ∑ j ∈ Finset.range M, ((j : ℝ) + 1) / q ^ (j + 2) ≤ 4 / q ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hrec : (∑ j ∈ Finset.range M, ((j : ℝ) + 1) / q ^ (j + 2)) +
      (((M : ℝ) + 1) * q - (M : ℝ)) / ((q - 1) ^ 2 * q ^ (M + 1)) = 1 / (q - 1) ^ 2 := by
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, sub_zero, one_mul,
        pow_one]
      field_simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_assoc]
      have hstep :
          ((m : ℝ) + 1) / q ^ (m + 2) +
            ((((m + 1 : ℕ) : ℝ) + 1) * q - ((m + 1 : ℕ) : ℝ)) /
              ((q - 1) ^ 2 * q ^ (m + 1 + 1)) =
          (((m : ℝ) + 1) * q - (m : ℝ)) / ((q - 1) ^ 2 * q ^ (m + 1)) := by
        push_cast
        have h1 : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq0.ne'
        have h2 : q ^ (m + 2) = q ^ (m + 1) * q := pow_succ q (m + 1)
        rw [h2]; field_simp; ring
      rw [hstep, ih]
  have hrem : 0 ≤ (((M : ℝ) + 1) * q - (M : ℝ)) / ((q - 1) ^ 2 * q ^ (M + 1)) := by
    apply div_nonneg
    · nlinarith
    · positivity
  have h1 : 1 / (q - 1) ^ 2 ≤ 4 / q ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

private lemma sum_abs_bAF_prime_pow_rpow_le {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ k ∈ Finset.range K, |bAF (p ^ k)| / ((p ^ k : ℕ) : ℝ) ^ ((4 : ℝ) / 5) ≤
      Real.exp (4 / (p : ℝ) ^ ((8 : ℝ) / 5)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpow : ∀ k : ℕ, ((p ^ k : ℕ) : ℝ) ^ ((4 : ℝ) / 5) = ((p : ℝ) ^ ((4 : ℝ) / 5)) ^ k := by
    intro k
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, mul_comm,
        Real.rpow_mul hp_pos.le, Real.rpow_natCast]
  simp_rw [hpow]
  by_cases h2 : p = 2
  · subst h2
    have hsum : ∑ k ∈ Finset.range K, |bAF (2 ^ k)| / ((2 : ℝ) ^ ((4 : ℝ) / 5)) ^ k ≤ 1 := by
      rcases K with _ | K
      · norm_num
      · rw [Finset.sum_range_succ']
        have hz : ∑ k ∈ Finset.range K, |bAF (2 ^ (k + 1))| / ((2 : ℝ) ^ ((4 : ℝ) / 5)) ^ (k + 1) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [bAF_prime_pow (by decide) (by omega), if_pos rfl]; simp
        rw [hz, zero_add]; simp [bAF_isMult.map_one]
    exact hsum.trans (Real.one_le_exp (by positivity))
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    have := hp.two_le; exact_mod_cast (show 3 ≤ p by omega)
  set q : ℝ := (p : ℝ) ^ ((4 : ℝ) / 5)
  have hq2 : 2 < q := by
    have h5 : (2 : ℝ) ^ (5 : ℕ) < q ^ (5 : ℕ) := by
      have hq5 : q ^ (5 : ℕ) = (p : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
        norm_num
      rw [hq5]
      have : (3 : ℝ) ^ 4 ≤ (p : ℝ) ^ 4 := by gcongr
      norm_num at this ⊢; linarith
    by_contra hle
    push Not at hle
    have : q ^ (5 : ℕ) ≤ (2 : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ (by positivity) hle 5
    linarith
  have hq2_eq : q ^ 2 = (p : ℝ) ^ ((8 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
  have hterm : ∑ k ∈ Finset.range K, |bAF (p ^ k)| / q ^ k ≤ 1 + 4 / q ^ 2 := by
    rcases K with _ | K'
    · norm_num; positivity
    rcases K' with _ | M
    · simp [bAF_isMult.map_one]; positivity
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hb0 : |bAF (p ^ 0)| / q ^ 0 = 1 := by simp [bAF_isMult.map_one]
    have hb1 : |bAF (p ^ 1)| / q ^ 1 = 0 := by
      rw [bAF_prime_pow hp (by omega), if_neg h2]
      by_cases h1 : p % 4 = 1
      · simp [h1]
      · simp [h1]
    rw [hb0, hb1, add_zero]
    have htail : ∑ j ∈ Finset.range M, |bAF (p ^ (j + 2))| / q ^ (j + 2) ≤
        ∑ j ∈ Finset.range M, ((j : ℝ) + 1) / q ^ (j + 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [bAF_prime_pow hp (by omega), if_neg h2]
      by_cases h1 : p % 4 = 1
      · rw [if_pos h1]
        have hsub : (1 : ℝ) - ((j + 2 : ℕ) : ℝ) = -((j : ℝ) + 1) := by push_cast; ring
        rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
      · rw [if_neg h1]
        by_cases he : Even (j + 2)
        · rw [if_pos he]; norm_num
        · rw [if_neg he]; simp only [abs_zero]; positivity
    have := sum_linear_pow_le q hq2 M
    linarith
  rw [hq2_eq] at hterm
  exact hterm.trans (by linarith [Real.add_one_le_exp (4 / (p : ℝ) ^ ((8 : ℝ) / 5))])

private lemma summable_abs_bAF_rpow :
    Summable (fun n : ℕ => |bAF n| / (n : ℝ) ^ ((4 : ℝ) / 5)) := by
  have hsum_p : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ ((8 : ℝ) / 5)) := by
    simpa [one_div] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 8 / 5)
  refine summable_of_sum_le (fun n => by positivity) (c := Real.exp (4 * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ ((8 : ℝ) / 5))) ?_
  intro s
  let P : Finset ℕ := (s.biUnion Nat.primeFactors).filter Nat.Prime
  let K : ℕ := s.sup id + 1
  have hfactor : ∀ n ∈ s, n ≠ 0 →
      |bAF n| / (n : ℝ) ^ ((4 : ℝ) / 5) =
        ∏ p ∈ P, |bAF (p ^ n.factorization p)| / ((p ^ n.factorization p : ℕ) : ℝ) ^ ((4 : ℝ) / 5) := by
    intro n hn hn0
    have hsub : n.primeFactors ⊆ P := by
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨n, hn, hp⟩, Nat.prime_of_mem_primeFactors hp⟩
    have hprod_b : |bAF n| = ∏ p ∈ P, |bAF (p ^ n.factorization p)| := by
      have h1 : bAF n = ∏ p ∈ n.primeFactors, bAF (p ^ n.factorization p) := by
        conv_lhs => rw [← nat_eq_prod_primeFactors_pow hn0]
        have hmult : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
            bAF (∏ p ∈ T, p ^ n.factorization p) = ∏ p ∈ T, bAF (p ^ n.factorization p) := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; simp [bAF_isMult.map_one]
          | @insert p t hpt ih =>
            intro hpr
            have hp : p.Prime := hpr p (Finset.mem_insert_self p t)
            have ht : ∀ q ∈ t, q.Prime := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
            have hcop : (p ^ n.factorization p).Coprime (∏ q ∈ t, q ^ n.factorization q) := by
              refine Nat.Coprime.prod_right fun q hq => ?_
              exact (hp.coprime_iff_not_dvd.mpr fun hdvd =>
                hpt ((Nat.prime_dvd_prime_iff_eq hp (ht q hq)).mp hdvd ▸ hq)).pow _ _
            rw [Finset.prod_insert hpt, Finset.prod_insert hpt, bAF_isMult.map_mul_of_coprime hcop, ih ht]
        exact hmult n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
      rw [h1, Finset.abs_prod]
      refine Finset.prod_subset hsub fun p _ hpnot => ?_
      rw [factorization_eq_zero_of_notMem_primeFactors hpnot, pow_zero, bAF_isMult.map_one, abs_one]
    have hprod_n : (n : ℝ) ^ ((4 : ℝ) / 5) = ∏ p ∈ P, ((p ^ n.factorization p : ℕ) : ℝ) ^ ((4 : ℝ) / 5) := by
      have h1 : (n : ℝ) = ∏ p ∈ P, ((p ^ n.factorization p : ℕ) : ℝ) := by
        have hnat : n = ∏ p ∈ P, p ^ n.factorization p := by
          conv_lhs => rw [← nat_eq_prod_primeFactors_pow hn0]
          refine Finset.prod_subset (f := fun p => p ^ n.factorization p) hsub fun p _ hpnot => ?_
          rw [factorization_eq_zero_of_notMem_primeFactors hpnot, pow_zero]
        exact_mod_cast hnat
      rw [h1, Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
    rw [hprod_b, hprod_n, Finset.prod_div_distrib]
  have hsum_le_prod :
      ∑ n ∈ s, |bAF n| / (n : ℝ) ^ ((4 : ℝ) / 5) ≤
        ∏ p ∈ P, ∑ k ∈ Finset.range K, |bAF (p ^ k)| / ((p ^ k : ℕ) : ℝ) ^ ((4 : ℝ) / 5) := by
    rw [Finset.prod_sum]
    have hne : ∑ n ∈ s, |bAF n| / (n : ℝ) ^ ((4 : ℝ) / 5) =
        ∑ n ∈ s.filter (· ≠ 0), |bAF n| / (n : ℝ) ^ ((4 : ℝ) / 5) := by
      rw [← Finset.sum_filter_add_sum_filter_not s (· ≠ 0)]
      have hz : ∑ n ∈ s.filter (fun n => ¬ n ≠ 0), |bAF n| / (n : ℝ) ^ ((4 : ℝ) / 5) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn0 : n = 0 := by simpa using (Finset.mem_filter.mp hn).2
        subst hn0; simp [bAF]
      linarith
    rw [hne]
    let f : ℕ → ∀ p ∈ P, ℕ := fun n p _ => n.factorization p
    calc ∑ n ∈ s.filter (· ≠ 0), |bAF n| / (n : ℝ) ^ ((4 : ℝ) / 5)
        = ∑ n ∈ s.filter (· ≠ 0), ∏ p ∈ P.attach,
            |bAF (p.1 ^ f n p.1 p.2)| / ((p.1 ^ f n p.1 p.2 : ℕ) : ℝ) ^ ((4 : ℝ) / 5) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hns := (Finset.mem_filter.mp hn).1
          have hn0 := (Finset.mem_filter.mp hn).2
          rw [hfactor n hns hn0]
          exact (Finset.prod_attach P (fun p => |bAF (p ^ n.factorization p)| / ((p ^ n.factorization p : ℕ) : ℝ) ^ ((4 : ℝ) / 5))).symm
      _ = ∑ e ∈ (s.filter (· ≠ 0)).image f, ∏ p ∈ P.attach,
            |bAF (p.1 ^ e p.1 p.2)| / ((p.1 ^ e p.1 p.2 : ℕ) : ℝ) ^ ((4 : ℝ) / 5) := by
          rw [Finset.sum_image]
          intro n₁ hn₁ n₂ hn₂ heq
          have h1s := (Finset.mem_filter.mp hn₁).1
          have h10 := (Finset.mem_filter.mp hn₁).2
          have h2s := (Finset.mem_filter.mp hn₂).1
          have h20 := (Finset.mem_filter.mp hn₂).2
          have hsub1 : n₁.primeFactors ⊆ P := fun p hp =>
            Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨n₁, h1s, hp⟩, Nat.prime_of_mem_primeFactors hp⟩
          have hsub2 : n₂.primeFactors ⊆ P := fun p hp =>
            Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨n₂, h2s, hp⟩, Nat.prime_of_mem_primeFactors hp⟩
          have hnat1 : n₁ = ∏ p ∈ P, p ^ n₁.factorization p := by
            conv_lhs => rw [← nat_eq_prod_primeFactors_pow h10]
            exact Finset.prod_subset (f := fun p => p ^ n₁.factorization p) hsub1 fun p _ hp => by
              rw [factorization_eq_zero_of_notMem_primeFactors hp, pow_zero]
          have hnat2 : n₂ = ∏ p ∈ P, p ^ n₂.factorization p := by
            conv_lhs => rw [← nat_eq_prod_primeFactors_pow h20]
            exact Finset.prod_subset (f := fun p => p ^ n₂.factorization p) hsub2 fun p _ hp => by
              rw [factorization_eq_zero_of_notMem_primeFactors hp, pow_zero]
          rw [hnat1, hnat2]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hfp : n₁.factorization p = n₂.factorization p := congrFun (congrFun heq p) hp
          exact congrArg (p ^ ·) hfp
      _ ≤ ∑ e ∈ P.pi (fun _ => Finset.range K), ∏ p ∈ P.attach,
            |bAF (p.1 ^ e p.1 p.2)| / ((p.1 ^ e p.1 p.2 : ℕ) : ℝ) ^ ((4 : ℝ) / 5) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
          intro e he
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
          rw [Finset.mem_pi]
          intro p hp
          rw [Finset.mem_range]
          have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2
          have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
          have hle1 : n.factorization p ≤ n := by
            have h1 : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
            have h2 : 2 ^ n.factorization p ≤ p ^ n.factorization p :=
              Nat.pow_le_pow_left hp_pr.two_le _
            have h3 : p ^ n.factorization p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd n p)
            omega
          have hle2 : n ≤ s.sup id := Finset.le_sup (f := id) (Finset.mem_filter.mp hn).1
          change n.factorization p < s.sup id + 1
          omega
  calc ∑ n ∈ s, |bAF n| / (n : ℝ) ^ ((4 : ℝ) / 5)
      ≤ ∏ p ∈ P, ∑ k ∈ Finset.range K, |bAF (p ^ k)| / ((p ^ k : ℕ) : ℝ) ^ ((4 : ℝ) / 5) := hsum_le_prod
    _ ≤ ∏ p ∈ P, Real.exp (4 / (p : ℝ) ^ ((8 : ℝ) / 5)) := by
        refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun p hp => ?_
        exact sum_abs_bAF_prime_pow_rpow_le (Finset.mem_filter.mp hp).2 K
    _ = Real.exp (∑ p ∈ P, 4 / (p : ℝ) ^ ((8 : ℝ) / 5)) := (Real.exp_sum P _).symm
    _ ≤ Real.exp (4 * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ ((8 : ℝ) / 5)) := by
        apply Real.exp_le_exp.mpr
        have hmul : ∑ p ∈ P, 4 / (p : ℝ) ^ ((8 : ℝ) / 5) = 4 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ ((8 : ℝ) / 5) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        rw [hmul]
        exact mul_le_mul_of_nonneg_left (hsum_p.sum_le_tsum P (fun _ _ => by positivity)) (by norm_num)

/-
Short-interval bound for `r2AF` via the Dirichlet hyperbola method.
-/

private lemma sum_chi4_Ioc_abs_le_one (A B : ℕ) : |∑ d ∈ Finset.Ioc A B, chi4 d| ≤ 1 := by
  have hpref : ∀ N : ℕ, ∑ d ∈ Finset.Icc 1 N, chi4 d = if N % 4 = 1 ∨ N % 4 = 2 then 1 else 0 := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) from by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih]
      unfold chi4
      have hm : m % 4 < 4 := Nat.mod_lt m (by omega)
      have hm1 : (m + 1) % 4 = (m % 4 + 1) % 4 := by omega
      rw [hm1]
      interval_cases (m % 4) <;> norm_num
  by_cases hAB : A ≤ B
  · have hsplit : Finset.Icc 1 A ∪ Finset.Ioc A B = Finset.Icc 1 B := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Ioc A B) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2; omega
    have hsum : (∑ d ∈ Finset.Icc 1 A, chi4 d) + ∑ d ∈ Finset.Ioc A B, chi4 d =
        ∑ d ∈ Finset.Icc 1 B, chi4 d := by
      rw [← Finset.sum_union hdisj, hsplit]
    have hdiff : ∑ d ∈ Finset.Ioc A B, chi4 d =
        (∑ d ∈ Finset.Icc 1 B, chi4 d) - ∑ d ∈ Finset.Icc 1 A, chi4 d := by linarith
    rw [hdiff, hpref B, hpref A]
    split_ifs <;> norm_num
  · have hempty : Finset.Ioc A B = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, abs_zero]; norm_num

private lemma sum_chi4_div_tail_le (K M : ℕ) (hK : 1 ≤ K) (hKM : K ≤ M) :
    |∑ d ∈ Finset.Ioc K M, chi4 d / (d : ℝ)| ≤ 2 / (K : ℝ) := by
  have hS : ∀ n : ℕ, |∑ d ∈ Finset.Ioc K n, chi4 d| ≤ 1 := fun n => sum_chi4_Ioc_abs_le_one K n
  let S : ℕ → ℝ := fun n => ∑ d ∈ Finset.Ioc K n, chi4 d
  have hS0 : S K = 0 := by simp [S]
  have hstep : ∀ d, K < d → chi4 d = S d - S (d - 1) := by
    intro d hd
    have h1 : Finset.Ioc K d = insert d (Finset.Ioc K (d - 1)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : d ∉ Finset.Ioc K (d - 1) := by simp; omega
    simp only [S, h1, Finset.sum_insert hnot]; ring
  have habel : ∀ N, K ≤ N →
      ∑ d ∈ Finset.Ioc K N, chi4 d / (d : ℝ) =
        S N / (N : ℝ) + ∑ d ∈ Finset.Ico (K + 1) N, S d * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ)) := by
    intro N hKN
    induction N with
    | zero => omega
    | succ m ih =>
      by_cases hmK : m < K
      · have hEq : m + 1 = K := by omega
        rw [hEq]; simp [hS0]
      · have hKm : K ≤ m := by omega
        have hIoc : Finset.Ioc K (m + 1) = insert (m + 1) (Finset.Ioc K m) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by simp), ih hKm, hstep (m + 1) (by omega), Nat.add_sub_cancel]
        by_cases hmKeq : m = K
        · subst hmKeq
          simp [hS0]
        · have hIco : Finset.Ico (K + 1) (m + 1) = insert m (Finset.Ico (K + 1) m) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp)]
          ring
  rw [habel M hKM]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have h1 : |S M / (M : ℝ)| ≤ 1 / (K : ℝ) := by
    rw [abs_div, abs_of_pos hMpos]
    calc |S M| / (M : ℝ) ≤ 1 / (M : ℝ) := div_le_div_of_nonneg_right (hS M) hMpos.le
      _ ≤ 1 / (K : ℝ) := one_div_le_one_div_of_le hKpos (by exact_mod_cast hKM)
  have h2 : |∑ d ∈ Finset.Ico (K + 1) M, S d * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ))| ≤ 1 / (K : ℝ) := by
    calc |∑ d ∈ Finset.Ico (K + 1) M, S d * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ))|
        ≤ ∑ d ∈ Finset.Ico (K + 1) M, |S d * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Ico (K + 1) M, (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hdpos : (0 : ℝ) < (d : ℝ) := by
            have := (Finset.mem_Ico.mp hd).1; exact_mod_cast (show 0 < d by omega)
          have hsub : 0 ≤ 1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ) := by
            have : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
            linarith [one_div_le_one_div_of_le hdpos this]
          rw [abs_mul, abs_of_nonneg hsub]
          nlinarith [hS d]
      _ ≤ 1 / (K : ℝ) := by
          by_cases hlt : K + 1 ≤ M
          · have htel : ∀ N : ℕ, K + 1 ≤ N →
                ∑ d ∈ Finset.Ico (K + 1) N, (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ)) =
                  1 / ((K + 1 : ℕ) : ℝ) - 1 / (N : ℝ) := by
              intro N hKN'
              induction N with
              | zero => omega
              | succ m ih =>
                by_cases hmeq : m = K
                · subst hmeq; simp
                · have hIco : Finset.Ico (K + 1) (m + 1) = insert m (Finset.Ico (K + 1) m) := by
                    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                  rw [hIco, Finset.sum_insert (by simp), ih (by omega)]; ring
            rw [htel M hlt]
            have hK1 : 1 / ((K + 1 : ℕ) : ℝ) ≤ 1 / (K : ℝ) :=
              one_div_le_one_div_of_le hKpos (by exact_mod_cast Nat.le_succ K)
            have : 0 ≤ 1 / (M : ℝ) := by positivity
            linarith
          · have hempty : Finset.Ico (K + 1) M = ∅ := Finset.Ico_eq_empty (by omega)
            rw [hempty, Finset.sum_empty]; positivity
  calc |S M / (M : ℝ) + ∑ d ∈ Finset.Ico (K + 1) M, S d * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ))|
      ≤ |S M / (M : ℝ)| + |∑ d ∈ Finset.Ico (K + 1) M, S d * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ))| :=
        abs_add_le _ _
    _ ≤ 1 / (K : ℝ) + 1 / (K : ℝ) := add_le_add h1 h2
    _ = 2 / (K : ℝ) := by ring

private lemma sum_r2AF_hyperbola (M : ℕ) (hM : 1 ≤ M) :
    let K := M.sqrt
    |∑ n ∈ Finset.Icc 1 M, r2AF n - (M : ℝ) * ∑ d ∈ Finset.Icc 1 K, chi4 d / (d : ℝ)| ≤
      2 * Real.sqrt (M : ℝ) + 2 := by
  intro K
  have hKpos : 1 ≤ K := Nat.sqrt_pos.mpr hM
  have hK_le_M : K ≤ M := Nat.sqrt_le_self M
  -- Swap sum over n ∈ [1, M] and divisors d ∣ n
  have hswap : ∑ n ∈ Finset.Icc 1 M, r2AF n = ∑ d ∈ Finset.Icc 1 M, chi4 d * ((M / d : ℕ) : ℝ) := by
    have h1 : ∑ n ∈ Finset.Icc 1 M, r2AF n = ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors, chi4 d :=
      Finset.sum_congr rfl fun n _ => r2AF_apply_symm n
    rw [h1]
    have h2 : ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors, chi4 d =
        ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M, if d ∣ n then chi4 d else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hnM := (Finset.mem_Icc.mp hn).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdvd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hn1, (Nat.le_of_dvd hn1 hdvd).trans hnM⟩, hdvd⟩
      · rintro ⟨_, hdvd⟩
        exact ⟨hdvd, by omega⟩
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hcard : ((Finset.Icc 1 M).filter (fun n => d ∣ n)).card = M / d := by
      rw [show M / d = (Finset.Icc 1 (M / d)).card by simp]
      refine Finset.card_bij (fun n _ => n / d) ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        rw [Finset.mem_Icc]
        exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hdpos, Nat.div_le_div_right hn.1.2⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_filter] at hn₁ hn₂
        have h1 := Nat.mul_div_cancel' hn₁.2
        have h2 := Nat.mul_div_cancel' hn₂.2
        rw [← h1, ← h2, heq]
      · intro q hq
        rw [Finset.mem_Icc] at hq
        refine ⟨d * q, ?_, Nat.mul_div_cancel_left q hdpos⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.mul_pos hdpos hq.1, (Nat.mul_le_mul_left d hq.2).trans (Nat.mul_div_le M d)⟩,
          dvd_mul_right d q⟩
    exact_mod_cast (by
      have hcard' : ((Finset.Icc 1 M).filter (fun n => d ∣ n)).card = (Finset.Icc 1 (M / d)).card := by
        simpa using hcard
      simpa using hcard)
  rw [hswap]
  have hsplit : Finset.Icc 1 K ∪ Finset.Ioc K M = Finset.Icc 1 M := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Ioc K M) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [← hsplit, Finset.sum_union hdisj, Finset.mul_sum]
  -- Part A: d ≤ K error
  have hA : |(∑ d ∈ Finset.Icc 1 K, chi4 d * ((M / d : ℕ) : ℝ)) -
      ∑ d ∈ Finset.Icc 1 K, (M : ℝ) * (chi4 d / (d : ℝ))| ≤ (K : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ d ∈ Finset.Icc 1 K, (chi4 d * ((M / d : ℕ) : ℝ) - (M : ℝ) * (chi4 d / (d : ℝ)))|
        ≤ ∑ d ∈ Finset.Icc 1 K, |chi4 d * ((M / d : ℕ) : ℝ) - (M : ℝ) * (chi4 d / (d : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 K, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          have hrew : chi4 d * ((M / d : ℕ) : ℝ) - (M : ℝ) * (chi4 d / (d : ℝ)) =
              chi4 d * (((M / d : ℕ) : ℝ) - (M : ℝ) / (d : ℝ)) := by ring
          rw [hrew, abs_mul]
          have hdiv1 : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ hdpos, mul_comm]; exact_mod_cast Nat.mul_div_le M d
          have hdiv2 : (M : ℝ) / (d : ℝ) - 1 ≤ ((M / d : ℕ) : ℝ) := by
            have hlt : M < d * (M / d + 1) := by
              have := Nat.div_add_mod M d
              have := Nat.mod_lt M (Finset.mem_Icc.mp hd).1
              rw [Nat.mul_add, mul_one]; omega
            have hlt' : (M : ℝ) ≤ (d : ℝ) * (((M / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt.le
            have : (M : ℝ) / (d : ℝ) ≤ ((M / d : ℕ) : ℝ) + 1 := (div_le_iff₀ hdpos).mpr (by linarith)
            linarith
          have habs : |((M / d : ℕ) : ℝ) - (M : ℝ) / (d : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          calc |chi4 d| * |((M / d : ℕ) : ℝ) - (M : ℝ) / (d : ℝ)| ≤ 1 * 1 :=
                mul_le_mul (abs_chi4_le_one d) habs (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = (K : ℝ) := by simp
  -- Part B: d > K via grouping by q = M / d ∈ [1, K]
  have hB : |∑ d ∈ Finset.Ioc K M, chi4 d * ((M / d : ℕ) : ℝ)| ≤ (K : ℝ) + 1 := by
    have hq_le : ∀ d ∈ Finset.Ioc K M, M / d ≤ K := by
      intro d hd
      have hdK : K + 1 ≤ d := (Finset.mem_Ioc.mp hd).1
      by_contra hgt
      push Not at hgt
      have h1 : (K + 1) * (K + 1) ≤ d * (M / d) := Nat.mul_le_mul hdK hgt
      have h2 : d * (M / d) ≤ M := Nat.mul_div_le M d
      have h3 : M < (K + 1) * (K + 1) := by simpa [K, sq] using Nat.lt_succ_sqrt' M
      omega
    have hpart : ∑ d ∈ Finset.Ioc K M, chi4 d * ((M / d : ℕ) : ℝ) =
        ∑ q ∈ Finset.Icc 1 K, (q : ℝ) * ∑ d ∈ (Finset.Ioc K M).filter (fun d => M / d = q), chi4 d := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Ioc K M) (t := Finset.Icc 1 K)
        (g := fun d => M / d) (f := fun d => chi4 d * ((M / d : ℕ) : ℝ)) (fun d hd => by
          rw [Finset.mem_Icc]
          have hdM := (Finset.mem_Ioc.mp hd).2
          have hdpos : 0 < d := by have := (Finset.mem_Ioc.mp hd).1; omega
          exact ⟨Nat.div_pos hdM hdpos, hq_le d hd⟩)
      rw [← hfib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [(Finset.mem_filter.mp hd).2, mul_comm]
    -- Re-express using Abel / indicator: ∑_{d ∈ Ioc K M} chi4 d * (M / d) = ∑_{q ∈ Icc 1 K} ∑_{d ∈ Ioc K (M / q)} chi4 d
    have htail_eq : ∑ d ∈ Finset.Ioc K M, chi4 d * ((M / d : ℕ) : ℝ) =
        ∑ q ∈ Finset.Icc 1 K, ∑ d ∈ Finset.Ioc K (M / q), chi4 d := by
      have h1 : ∑ d ∈ Finset.Ioc K M, chi4 d * ((M / d : ℕ) : ℝ) =
          ∑ d ∈ Finset.Ioc K M, ∑ q ∈ Finset.Icc 1 K, if q ≤ M / d then chi4 d else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1
        have hflt : (Finset.Icc 1 K).filter (fun q => q ≤ M / d) = Finset.Icc 1 (M / d) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_Icc]
          have := hq_le d hd; omega
        rw [hflt]; simp
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hKd, _⟩, hqd⟩
        refine ⟨hKd, ?_⟩
        exact (Nat.le_div_iff_mul_le hqpos).mpr (by
          exact (Nat.mul_le_mul_left d hqd).trans (Nat.mul_div_le M d))
      · rintro ⟨hKd, hdq⟩
        have hdpos : 0 < d := by omega
        refine ⟨⟨hKd, hdq.trans (Nat.div_le_self M q)⟩, ?_⟩
        exact (Nat.le_div_iff_mul_le hdpos).mpr (by
          exact (Nat.mul_le_mul_left q hdq).trans (Nat.mul_div_le M q))
    rw [htail_eq]
    calc |∑ q ∈ Finset.Icc 1 K, ∑ d ∈ Finset.Ioc K (M / q), chi4 d|
        ≤ ∑ q ∈ Finset.Icc 1 K, |∑ d ∈ Finset.Ioc K (M / q), chi4 d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ Finset.Icc 1 K, (1 : ℝ) := Finset.sum_le_sum fun q _ => sum_chi4_Ioc_abs_le_one K (M / q)
      _ = (K : ℝ) := by simp
      _ ≤ (K : ℝ) + 1 := by linarith
  have hK_real : (K : ℝ) ≤ Real.sqrt (M : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg K) (Nat.cast_nonneg M), sq]
    exact_mod_cast Nat.sqrt_le M
  have hrew : (∑ d ∈ Finset.Icc 1 K, chi4 d * ((M / d : ℕ) : ℝ)) +
      (∑ d ∈ Finset.Ioc K M, chi4 d * ((M / d : ℕ) : ℝ)) -
      ∑ d ∈ Finset.Icc 1 K, (M : ℝ) * (chi4 d / (d : ℝ)) =
      ((∑ d ∈ Finset.Icc 1 K, chi4 d * ((M / d : ℕ) : ℝ)) -
        ∑ d ∈ Finset.Icc 1 K, (M : ℝ) * (chi4 d / (d : ℝ))) +
      ∑ d ∈ Finset.Ioc K M, chi4 d * ((M / d : ℕ) : ℝ) := by ring
  rw [hrew]
  calc |((∑ d ∈ Finset.Icc 1 K, chi4 d * ((M / d : ℕ) : ℝ)) -
          ∑ d ∈ Finset.Icc 1 K, (M : ℝ) * (chi4 d / (d : ℝ))) +
        ∑ d ∈ Finset.Ioc K M, chi4 d * ((M / d : ℕ) : ℝ)|
      ≤ |(∑ d ∈ Finset.Icc 1 K, chi4 d * ((M / d : ℕ) : ℝ)) -
          ∑ d ∈ Finset.Icc 1 K, (M : ℝ) * (chi4 d / (d : ℝ))| +
        |∑ d ∈ Finset.Ioc K M, chi4 d * ((M / d : ℕ) : ℝ)| := abs_add_le _ _
    _ ≤ (K : ℝ) + ((K : ℝ) + 1) := add_le_add hA hB
    _ ≤ 2 * Real.sqrt (M : ℝ) + 2 := by linarith

private lemma sum_r2AF_Ioc_le (M₁ M₂ : ℕ) (h1 : 1 ≤ M₁) (h12 : M₁ ≤ M₂) :
    ∑ n ∈ Finset.Ioc M₁ M₂, r2AF n ≤ 3 * (M₂ - M₁ : ℝ) + 10 * Real.sqrt (M₂ : ℝ) + 10 := by
  have h2 : 1 ≤ M₂ := h1.trans h12
  let K₁ := M₁.sqrt
  let K₂ := M₂.sqrt
  have hK₁ : 1 ≤ K₁ := Nat.sqrt_pos.mpr h1
  have hK12 : K₁ ≤ K₂ := Nat.sqrt_le_sqrt h12
  have hsplit : Finset.Icc 1 M₁ ∪ Finset.Ioc M₁ M₂ = Finset.Icc 1 M₂ := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 M₁) (Finset.Ioc M₁ M₂) := by
    rw [Finset.disjoint_left]; intro x ha hb; simp only [Finset.mem_Icc, Finset.mem_Ioc] at ha hb; omega
  have hdiff : ∑ n ∈ Finset.Ioc M₁ M₂, r2AF n =
      (∑ n ∈ Finset.Icc 1 M₂, r2AF n) - ∑ n ∈ Finset.Icc 1 M₁, r2AF n := by
    have := Finset.sum_union hdisj (f := r2AF)
    rw [hsplit] at this; linarith
  rw [hdiff]
  have hhyp1 := sum_r2AF_hyperbola M₁ h1
  have hhyp2 := sum_r2AF_hyperbola M₂ h2
  have hsq12 : Real.sqrt (M₁ : ℝ) ≤ Real.sqrt (M₂ : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast h12)
  let L₁ : ℝ := ∑ d ∈ Finset.Icc 1 K₁, chi4 d / (d : ℝ)
  let L₂ : ℝ := ∑ d ∈ Finset.Icc 1 K₂, chi4 d / (d : ℝ)
  have hLdiff : |L₂ - L₁| ≤ 2 / (K₁ : ℝ) := by
    have hsp : Finset.Icc 1 K₁ ∪ Finset.Ioc K₁ K₂ = Finset.Icc 1 K₂ := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdj : Disjoint (Finset.Icc 1 K₁) (Finset.Ioc K₁ K₂) := by
      rw [Finset.disjoint_left]; intro x ha hb; simp only [Finset.mem_Icc, Finset.mem_Ioc] at ha hb; omega
    have heq : L₂ - L₁ = ∑ d ∈ Finset.Ioc K₁ K₂, chi4 d / (d : ℝ) := by
      simp only [L₁, L₂]
      rw [← hsp, Finset.sum_union hdj]; ring
    rw [heq]
    exact sum_chi4_div_tail_le K₁ K₂ hK₁ hK12
  have hL2_le_3 : L₂ ≤ 3 := by
    have hK2 : 1 ≤ K₂ := hK₁.trans hK12
    have h1eq : (1 : ℝ) = ∑ d ∈ Finset.Icc 1 1, chi4 d / (d : ℝ) := by simp [chi4]
    have hsp : Finset.Icc 1 1 ∪ Finset.Ioc 1 K₂ = Finset.Icc 1 K₂ := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdj : Disjoint (Finset.Icc 1 1) (Finset.Ioc 1 K₂) := by
      rw [Finset.disjoint_left]; intro x ha hb; simp only [Finset.mem_Icc, Finset.mem_Ioc] at ha hb; omega
    have hsub : L₂ - 1 = ∑ d ∈ Finset.Ioc 1 K₂, chi4 d / (d : ℝ) := by
      simp only [L₂]; rw [h1eq, ← hsp, Finset.sum_union hdj]; ring
    have htail := sum_chi4_div_tail_le 1 K₂ le_rfl hK2
    rw [← hsub] at htail
    have := (abs_le.mp htail).2
    norm_num at this
    linarith
  have hM1_div_K1 : (M₁ : ℝ) * (2 / (K₁ : ℝ)) ≤ 4 * Real.sqrt (M₁ : ℝ) := by
    have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK₁
    have hsqrt_le : Real.sqrt (M₁ : ℝ) ≤ (K₁ : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      have hlt : M₁ < (K₁ + 1) ^ 2 := by simpa [K₁] using Nat.lt_succ_sqrt' M₁
      exact_mod_cast hlt.le
    have hK1_ge : Real.sqrt (M₁ : ℝ) ≤ 2 * (K₁ : ℝ) := by
      have : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁
      linarith
    rw [mul_div_assoc', div_le_iff₀ hK1_pos]
    have hsq : Real.sqrt (M₁ : ℝ) * Real.sqrt (M₁ : ℝ) = (M₁ : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg M₁)
    nlinarith [Real.sqrt_nonneg (M₁ : ℝ)]
  have hM1_diff : |(M₁ : ℝ) * (L₂ - L₁)| ≤ 4 * Real.sqrt (M₁ : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg M₁)]
    exact (mul_le_mul_of_nonneg_left hLdiff (Nat.cast_nonneg M₁)).trans hM1_div_K1
  have hmain : (M₂ : ℝ) * L₂ - (M₁ : ℝ) * L₁ = ((M₂ : ℝ) - (M₁ : ℝ)) * L₂ + (M₁ : ℝ) * (L₂ - L₁) := by ring
  have hMdiff_nn : 0 ≤ (M₂ : ℝ) - (M₁ : ℝ) := by
    have : (M₁ : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast h12
    linarith
  have h1' : -(2 * Real.sqrt (M₁ : ℝ) + 2) ≤ (∑ n ∈ Finset.Icc 1 M₁, r2AF n) - (M₁ : ℝ) * L₁ :=
    (abs_le.mp hhyp1).1
  have h2' : (∑ n ∈ Finset.Icc 1 M₂, r2AF n) - (M₂ : ℝ) * L₂ ≤ 2 * Real.sqrt (M₂ : ℝ) + 2 :=
    (abs_le.mp hhyp2).2
  have h3' := (abs_le.mp hM1_diff).2
  have hmul : ((M₂ : ℝ) - (M₁ : ℝ)) * L₂ ≤ 3 * ((M₂ : ℝ) - (M₁ : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hL2_le_3 hMdiff_nn; linarith
  have hmain_le : (M₂ : ℝ) * L₂ - (M₁ : ℝ) * L₁ ≤ 3 * ((M₂ : ℝ) - (M₁ : ℝ)) + 4 * Real.sqrt (M₁ : ℝ) := by
    linarith
  have hsq2_nn : 0 ≤ Real.sqrt (M₂ : ℝ) := Real.sqrt_nonneg _
  linarith

/-
Section 1B: Complex Dirichlet series `B_fn`, `F_a`, holomorphicity, and product identity.
-/

private noncomputable def bAF_C : ArithmeticFunction ℂ :=
  ⟨fun n => (bAF n : ℂ), by simp [bAF]⟩

private noncomputable def aAF_C : ArithmeticFunction ℂ :=
  ⟨fun n => (aAF n : ℂ), by simp [aAF]⟩

private noncomputable def r2AF_C : ArithmeticFunction ℂ :=
  ⟨fun n => (r2AF n : ℂ), by simp [r2AF]⟩

private noncomputable def oneAF_C : ArithmeticFunction ℂ :=
  ⟨fun n => (oneAF n : ℂ), by simp [oneAF]⟩

private noncomputable def chi4AF_C : ArithmeticFunction ℂ :=
  ⟨fun n => (chi4AF n : ℂ), by simp [chi4AF, chi4]⟩

private lemma bAF_C_eq_mul : bAF_C = aAF_C * r2AF_C := by
  ext n
  change (bAF n : ℂ) = ∑ x ∈ Nat.divisorsAntidiagonal n, (aAF x.1 : ℂ) * (r2AF x.2 : ℂ)
  rw [show bAF n = ∑ x ∈ Nat.divisorsAntidiagonal n, aAF x.1 * r2AF x.2 from rfl]
  push_cast
  rfl

private lemma r2AF_C_eq_mul : r2AF_C = oneAF_C * chi4AF_C := by
  ext n
  change (r2AF n : ℂ) = ∑ x ∈ Nat.divisorsAntidiagonal n, (oneAF x.1 : ℂ) * (chi4AF x.2 : ℂ)
  rw [show r2AF n = ∑ x ∈ Nat.divisorsAntidiagonal n, oneAF x.1 * chi4AF x.2 from rfl]
  push_cast
  rfl

private lemma norm_LSeries_term_bAF_le {s : ℂ} (hs : (4 : ℝ) / 5 ≤ s.re) (n : ℕ) :
    ‖LSeries.term (fun k => (bAF k : ℂ)) s n‖ ≤ |bAF n| / (n : ℝ) ^ ((4 : ℝ) / 5) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  refine div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn) hs

private noncomputable def C_B : ℝ :=
  ∑' n : ℕ, |bAF n| / (n : ℝ) ^ ((4 : ℝ) / 5)

private lemma C_B_pos : 0 < C_B := by
  have h1 : (1 : ℝ) ≤ C_B := by
    unfold C_B
    have hle := summable_abs_bAF_rpow.le_tsum 1 (fun _ _ => by positivity)
    simpa [bAF_isMult.map_one] using hle
  linarith

private noncomputable def B_fn (s : ℂ) : ℂ :=
  LSeries (fun n => (bAF n : ℂ)) s

private lemma LSeriesSummable_bAF {s : ℂ} (hs : (4 : ℝ) / 5 ≤ s.re) :
    LSeriesSummable (fun n => (bAF n : ℂ)) s := by
  refine Summable.of_norm_bounded (g := fun n => |bAF n| / (n : ℝ) ^ ((4 : ℝ) / 5))
    summable_abs_bAF_rpow (fun n => norm_LSeries_term_bAF_le hs n)

private lemma norm_B_fn_le {s : ℂ} (hs : (4 : ℝ) / 5 ≤ s.re) : ‖B_fn s‖ ≤ C_B := by
  unfold B_fn LSeries C_B
  calc ‖∑' n, LSeries.term (fun k => (bAF k : ℂ)) s n‖
      ≤ ∑' n, ‖LSeries.term (fun k => (bAF k : ℂ)) s n‖ := norm_tsum_le_tsum_norm (LSeriesSummable_bAF hs).norm
    _ ≤ ∑' n, |bAF n| / (n : ℝ) ^ ((4 : ℝ) / 5) :=
        Summable.tsum_le_tsum (norm_LSeries_term_bAF_le hs) (LSeriesSummable_bAF hs).norm summable_abs_bAF_rpow

private lemma B_fn_differentiableOn : DifferentiableOn ℂ B_fn {s : ℂ | (4 : ℝ) / 5 < s.re} := by
  have habs : LSeries.abscissaOfAbsConv (fun n => (bAF n : ℂ)) ≤ ((4 : ℝ) / 5 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx =>
      LSeriesSummable_bAF (by simpa using hx.le)
  refine (LSeries_differentiableOn (fun n => (bAF n : ℂ))).mono fun s hs => ?_
  exact lt_of_le_of_lt habs (by exact_mod_cast hs)

private lemma LSeriesSummable_chi4 {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (chi4 n : ℂ)) s := by
  have h1 : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) s := LSeriesSummable_one_iff.mpr hs
  refine Summable.of_norm_bounded (g := fun n => ‖LSeries.term (fun _ : ℕ => (1 : ℂ)) s n‖) h1.norm fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div, norm_one,
      Complex.norm_real, Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right (abs_chi4_le_one n) (norm_nonneg _)

private lemma LSeriesSummable_r2AF {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (r2AF n : ℂ)) s := by
  have h1 : LSeriesSummable (fun n => (oneAF n : ℂ)) s := by
    have := LSeriesSummable_one_iff.mpr hs
    refine this.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp [oneAF, hn]
  have h2 : LSeriesSummable (fun n => (chi4AF n : ℂ)) s := LSeriesSummable_chi4 hs
  have hmul := LSeriesSummable_mul (f := oneAF_C) (g := chi4AF_C) h1 h2
  rw [← r2AF_C_eq_mul] at hmul
  exact hmul

private lemma LSeriesSummable_aAF {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (aAF n : ℂ)) s := by
  have hr := LSeriesSummable_r2AF hs
  refine Summable.of_norm_bounded (g := fun n => ‖LSeries.term (fun k => (r2AF k : ℂ)) s n‖) hr.norm fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (r2AF_nonneg n)]
  exact div_le_div_of_nonneg_right (abs_aAF_le_r2AF n) (norm_nonneg _)

private lemma LSeries_aAF_mul_zeta_mul_Lchi4 {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (aAF n : ℂ)) s * riemannZeta s * DirichletCharacter.LFunction chi4C s = B_fn s := by
  have ha := LSeriesSummable_aAF hs
  have hr := LSeriesSummable_r2AF hs
  have h1 : LSeriesSummable (fun n => (oneAF n : ℂ)) s := by
    refine (LSeriesSummable_one_iff.mpr hs).congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp [oneAF, hn]
  have hchi : LSeriesSummable (fun n => (chi4AF n : ℂ)) s := LSeriesSummable_chi4 hs
  have hzeta : riemannZeta s = LSeries (fun n => (oneAF n : ℂ)) s := by
    rw [← LSeries_one_eq_riemannZeta hs]
    unfold LSeries
    congr 1; funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [oneAF, hn]
  have hL : DirichletCharacter.LFunction chi4C s = LSeries (fun n => (chi4AF n : ℂ)) s := by
    rw [DirichletCharacter.LFunction_eq_LSeries chi4C hs]
    unfold LSeries
    congr 1; funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn]
      congr 1
      exact chi4C_apply_nat n
  have hprod1 : LSeries (fun n => (oneAF n : ℂ)) s * LSeries (fun n => (chi4AF n : ℂ)) s =
      LSeries (fun n => (r2AF n : ℂ)) s := by
    have := (LSeries_mul' (f := oneAF_C) (g := chi4AF_C) h1 hchi).symm
    rw [← r2AF_C_eq_mul] at this
    exact this
  have hprod2 : LSeries (fun n => (aAF n : ℂ)) s * LSeries (fun n => (r2AF n : ℂ)) s = B_fn s := by
    have := (LSeries_mul' (f := aAF_C) (g := r2AF_C) ha hr).symm
    rw [← bAF_C_eq_mul] at this
    exact this
  rw [hzeta, hL, mul_assoc, hprod1, hprod2]

/-
Section 2: Euler-Maclaurin upper bounds for `riemannZeta` and `LFunction chi4C`,
and Cauchy derivative bounds.
-/

private lemma norm_cpow_of_pos {u : ℝ} (hu : 0 < u) (s : ℂ) :
    ‖(u : ℂ) ^ s‖ = u ^ s.re := by
  exact Complex.norm_cpow_eq_rpow_re_of_pos hu s

private lemma norm_zeta_term_le (m : ℕ) (hm : 1 ≤ m) {s : ℂ} (hs1 : s ≠ 1) (hs0 : 0 ≤ s.re) :
    ‖((m + 1 : ℕ) : ℂ) ^ (-s) + (((m + 1 : ℕ) : ℂ) ^ (1 - s) - (m : ℂ) ^ (1 - s)) / (s - 1)‖ ≤
      ‖s‖ * (m : ℝ) ^ (-s.re - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let f : ℝ → ℂ := fun u => ((u - (m : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-s) - (u : ℂ) ^ (1 - s) / (1 - s)
  let g : ℝ → ℂ := fun u => -s * (((u - (m : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1))
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hderiv : ∀ u ∈ Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ), HasDerivAt f (g u) u := by
    intro u hu
    have hu_le : (m : ℝ) ≤ u := by
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ m)] at hu; exact hu.1
    have hu_pos : 0 < u := lt_of_lt_of_le hm_pos hu_le
    have hu_slit : (u : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hu_pos
    have hd1 : HasDerivAt (fun x : ℝ => ((x - (m : ℝ) : ℝ) : ℂ)) 1 u := by
      simpa using ((hasDerivAt_id u).sub_const (m : ℝ)).ofReal_comp
    have hd2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (u : ℂ) ^ (-s - 1)) u := by
      have hc : HasDerivAt (fun z : ℂ => z ^ (-s)) ((-s) * (u : ℂ) ^ (-s - 1)) (u : ℂ) := by
        simpa using (HasDerivAt.cpow_const (hasDerivAt_id (u : ℂ)) hu_slit (c := -s))
      simpa using hc.comp_ofReal
    have hd3 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s)) ((1 - s) * (u : ℂ) ^ (-s)) u := by
      have hc : HasDerivAt (fun z : ℂ => z ^ (1 - s)) ((1 - s) * (u : ℂ) ^ (1 - s - 1)) (u : ℂ) := by
        simpa using (HasDerivAt.cpow_const (hasDerivAt_id (u : ℂ)) hu_slit (c := 1 - s))
      have hsub : (1 : ℂ) - s - 1 = -s := by ring
      rw [hsub] at hc
      simpa using hc.comp_ofReal
    have hd4 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s) / (1 - s)) ((u : ℂ) ^ (-s)) u := by
      have := hd3.div_const (1 - s)
      rwa [mul_div_cancel_left₀ _ h1s] at this
    have hprod := (hd1.mul hd2).sub hd4
    have hEq : (1 : ℂ) * (u : ℂ) ^ (-s) + ((u - (m : ℝ) : ℝ) : ℂ) * (-s * (u : ℂ) ^ (-s - 1)) -
        (u : ℂ) ^ (-s) = g u := by
      dsimp only [g]; ring
    rw [hEq] at hprod
    exact hprod
  have hcont : ContinuousOn g (Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
    intro u hu
    have hu_le : (m : ℝ) ≤ u := by
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ m)] at hu; exact hu.1
    have hu_pos : 0 < u := lt_of_lt_of_le hm_pos hu_le
    have hc1 : ContinuousAt (fun x : ℝ => ((x - (m : ℝ) : ℝ) : ℂ)) u := by fun_prop
    have hc2 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (-s - 1)) u :=
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu_pos.ne')
    exact (continuousAt_const.mul (hc1.mul hc2)).continuousWithinAt
  have hftc : ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), g u = f ((m + 1 : ℕ) : ℝ) - f (m : ℝ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
  have heq : ((m + 1 : ℕ) : ℂ) ^ (-s) + (((m + 1 : ℕ) : ℂ) ^ (1 - s) - (m : ℂ) ^ (1 - s)) / (s - 1) =
      ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), g u := by
    rw [hftc]
    have hsub1 : ((((m + 1 : ℕ) : ℝ) - (m : ℝ) : ℝ) : ℂ) = 1 := by push_cast; ring
    have hsub0 : (((m : ℝ) - (m : ℝ) : ℝ) : ℂ) = 0 := by simp
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    simp only [f, hsub1, hsub0, Complex.ofReal_natCast, one_mul, zero_mul, zero_sub, sub_neg_eq_add]
    field_simp [h1s, hs1']
    ring
  rw [heq]
  have hle_m : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
  have hbound : ∀ u ∈ Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ), ‖g u‖ ≤ ‖s‖ * (m : ℝ) ^ (-s.re - 1) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hm_pos hu.1.le
    simp only [g, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    have habs : |u - (m : ℝ)| ≤ 1 := by
      have hu2 : u ≤ (m : ℝ) + 1 := by simpa using hu.2
      rw [abs_of_nonneg (by linarith [hu.1])]; linarith
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    have hpow_le : u ^ (-s.re - 1) ≤ (m : ℝ) ^ (-s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos hm_pos hu.1.le (by linarith)
    calc ‖s‖ * (|u - (m : ℝ)| * u ^ (-s.re - 1))
        ≤ ‖s‖ * (1 * (m : ℝ) ^ (-s.re - 1)) := by gcongr
      _ = ‖s‖ * (m : ℝ) ^ (-s.re - 1) := by rw [one_mul]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (m : ℝ)) (b := ((m + 1 : ℕ) : ℝ))
    (C := ‖s‖ * (m : ℝ) ^ (-s.re - 1)) (fun u hu => hbound u (by rwa [Set.uIoc_of_le hle_m] at hu))
  have hlen : |((m + 1 : ℕ) : ℝ) - (m : ℝ)| = 1 := by push_cast; norm_num
  rw [hlen, mul_one] at this
  exact this

private lemma norm_chi4_pair_le (m : ℕ) (hm : 1 ≤ m) {s : ℂ} (hs0 : 0 ≤ s.re) :
    ‖(m : ℂ) ^ (-s) - ((m + 2 : ℕ) : ℂ) ^ (-s)‖ ≤ 2 * ‖s‖ * (m : ℝ) ^ (-s.re - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let f : ℝ → ℂ := fun u => -(u : ℂ) ^ (-s)
  let g : ℝ → ℂ := fun u => s * (u : ℂ) ^ (-s - 1)
  have hle_m : (m : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ m + 2 by omega)
  have hderiv : ∀ u ∈ Set.uIcc (m : ℝ) ((m + 2 : ℕ) : ℝ), HasDerivAt f (g u) u := by
    intro u hu
    have hu_le : (m : ℝ) ≤ u := by rw [Set.uIcc_of_le hle_m] at hu; exact hu.1
    have hu_pos : 0 < u := lt_of_lt_of_le hm_pos hu_le
    have hu_slit : (u : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hu_pos
    have hc : HasDerivAt (fun x : ℝ => -(x : ℂ) ^ (-s)) (-((-s) * (u : ℂ) ^ (-s - 1))) u := by
      have h1 : HasDerivAt (fun z : ℂ => z ^ (-s)) ((-s) * (u : ℂ) ^ (-s - 1)) (u : ℂ) := by
        simpa using (HasDerivAt.cpow_const (hasDerivAt_id (u : ℂ)) hu_slit (c := -s))
      exact h1.comp_ofReal.neg
    convert hc using 1
    dsimp only [g]; ring
  have hcont : ContinuousOn g (Set.uIcc (m : ℝ) ((m + 2 : ℕ) : ℝ)) := by
    intro u hu
    have hu_le : (m : ℝ) ≤ u := by rw [Set.uIcc_of_le hle_m] at hu; exact hu.1
    have hu_pos : 0 < u := lt_of_lt_of_le hm_pos hu_le
    have hc2 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (-s - 1)) u :=
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu_pos.ne')
    exact (continuousAt_const.mul hc2).continuousWithinAt
  have hftc : ∫ u in (m : ℝ)..((m + 2 : ℕ) : ℝ), g u = f ((m + 2 : ℕ) : ℝ) - f (m : ℝ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have heq : (m : ℂ) ^ (-s) - ((m + 2 : ℕ) : ℂ) ^ (-s) = ∫ u in (m : ℝ)..((m + 2 : ℕ) : ℝ), g u := by
    rw [hftc]; simp only [f]; push_cast; ring
  rw [heq]
  have hbound : ∀ u ∈ Set.Ioc (m : ℝ) ((m + 2 : ℕ) : ℝ), ‖g u‖ ≤ ‖s‖ * (m : ℝ) ^ (-s.re - 1) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hm_pos hu.1.le
    simp only [g, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm_pos hu.1.le (by linarith)) (norm_nonneg _)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (m : ℝ)) (b := ((m + 2 : ℕ) : ℝ))
    (C := ‖s‖ * (m : ℝ) ^ (-s.re - 1)) (fun u hu => hbound u (by rwa [Set.uIoc_of_le hle_m] at hu))
  have hlen : |((m + 2 : ℕ) : ℝ) - (m : ℝ)| = 2 := by push_cast; norm_num
  rw [hlen] at this
  linarith

private noncomputable def zetaEMTerm (N k : ℕ) (s : ℂ) : ℂ :=
  ((N + k + 1 : ℕ) : ℂ) ^ (-s) + (((N + k + 1 : ℕ) : ℂ) ^ (1 - s) - ((N + k : ℕ) : ℂ) ^ (1 - s)) / (s - 1)

private noncomputable def zetaEM (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) + ∑' k : ℕ, zetaEMTerm N k s

private lemma riemannZeta_eq_zetaEM {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : (1 : ℝ) / 4 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = zetaEM N s := by
  let U : Set ℂ := {w : ℂ | (1 : ℝ) / 4 < w.re ∧ w ≠ 1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hU_pre : IsPreconnected U := by
    have hpath : IsPathConnected U := by
      refine ⟨2, ⟨by norm_num, by norm_num⟩, fun z hz => ?_⟩
      -- Join 2 to z via 2 → 2 + I*y → z.re + I*y → z with y = max 2 (|z.im| + 1) if needed, or even simpler:
      -- pick p = 2 + I*(|z.im| + 1); both segments [2, p] and [p, z] lie in U!
      have hseg : ∀ a b : ℂ, a ∈ U → b ∈ U →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - (t : ℂ)) * a + (t : ℂ) * b ≠ 1) →
          JoinedIn U a b := by
        intro a b ha hb hne
        refine ⟨{
          toFun := fun t => (1 - (t.1 : ℂ)) * a + (t.1 : ℂ) * b
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp
        }, fun t => ?_⟩
        refine ⟨?_, hne t.1 t.2⟩
        have hre : ((1 - (t.1 : ℂ)) * a + (t.1 : ℂ) * b).re = (1 - t.1) * a.re + t.1 * b.re := by
          simp
        change (1 : ℝ) / 4 < ((1 - (t.1 : ℂ)) * a + (t.1 : ℂ) * b).re
        rw [hre]
        have ht0 : 0 ≤ t.1 := t.2.1
        have ht1 : t.1 ≤ 1 := t.2.2
        have ha1 : (1 : ℝ) / 4 < a.re := ha.1
        have hb1 : (1 : ℝ) / 4 < b.re := hb.1
        rcases eq_or_lt_of_le ht0 with h0 | h0
        · rw [← h0]; linarith
        · nlinarith
      let p : ℂ := 2 + Complex.I * (|z.im| + 1 : ℝ)
      have hpU : p ∈ U := by
        refine ⟨by simp [p]; norm_num, ?_⟩
        intro h; have := congrArg Complex.re h; simp [p] at this
      have hj1 : JoinedIn U 2 p := hseg 2 p ⟨by norm_num, by norm_num⟩ hpU fun t ht h1 => by
        have hre := congrArg Complex.re h1
        simp [p] at hre
        linarith
      have hj2 : JoinedIn U p z := by
        by_cases him : z.im = 0
        · refine hseg p z hpU hz fun t ht h1 => ?_
          have him1 := congrArg Complex.im h1
          simp [p, him] at him1
          have ht1 : t = 1 := by nlinarith
          subst ht1
          simp at h1
          exact hz.2 h1
        · have hq : (2 : ℂ) + Complex.I * (z.im : ℂ) ∈ U := by
            refine ⟨by simp; norm_num, ?_⟩
            intro h; have := congrArg Complex.re h; simp at this
          have h2q : JoinedIn U 2 ((2 : ℂ) + Complex.I * (z.im : ℂ)) :=
            hseg 2 _ ⟨by norm_num, by norm_num⟩ hq fun t _ h1 => by
              have hre := congrArg Complex.re h1; simp at hre; linarith
          have hqz : JoinedIn U ((2 : ℂ) + Complex.I * (z.im : ℂ)) z :=
            hseg _ z hq hz fun t _ h1 => by
              have him1 := congrArg Complex.im h1; simp at him1; exact him (by linarith)
          exact hj1.symm.trans (h2q.trans hqz)
      exact hj1.trans hj2
    exact hpath.isConnected.isPreconnected
  have hdiff_tail : DifferentiableOn ℂ (fun w => ∑' k : ℕ, zetaEMTerm N k w) U := by
    intro w hw
    obtain ⟨hw_re, hw1⟩ := hw
    let r : ℝ := min ((w.re - 1 / 4) / 2) (‖w - 1‖ / 2)
    have hr : 0 < r := lt_min (by linarith) (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw1)) two_pos)
    let V : Set ℂ := Metric.ball w r
    have hV_sub : V ⊆ U := by
      intro z hz
      have hdist : ‖z - w‖ < r := mem_ball_iff_norm.mp hz
      have hre_diff : |z.re - w.re| ≤ ‖z - w‖ := by
        simpa using Complex.abs_re_le_norm (z - w)
      have hz_re : (1 : ℝ) / 4 < z.re := by
        have : w.re - z.re ≤ |z.re - w.re| := by rw [abs_sub_comm]; exact le_abs_self _
        linarith [min_le_left ((w.re - 1 / 4) / 2) (‖w - 1‖ / 2)]
      have hz1 : z ≠ 1 := by
        intro h
        subst h
        have : ‖w - 1‖ = ‖(1 : ℂ) - w‖ := norm_sub_rev w 1
        linarith [min_le_right ((w.re - 1 / 4) / 2) (‖w - 1‖ / 2)]
      exact ⟨hz_re, hz1⟩
    have hV_diff : DifferentiableOn ℂ (fun z => ∑' k : ℕ, zetaEMTerm N k z) V := by
      let M : ℝ := ‖w‖ + r
      have hu : Summable (fun k : ℕ => M * ((N + k : ℕ) : ℝ) ^ (-(5 : ℝ) / 4)) := by
        have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-(5 : ℝ) / 4)) := by
          have := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)
          refine this.congr fun n => ?_
          rw [show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by ring, Real.rpow_neg (Nat.cast_nonneg n)]
        exact (hbase.comp_injective (add_right_injective N)).mul_left M
      refine differentiableOn_tsum_of_summable_norm hu (fun k => ?_) Metric.isOpen_ball (fun k z hz => ?_)
      · intro z hz
        have hzU := hV_sub hz
        have h1 : DifferentiableAt ℂ (fun z : ℂ => ((N + k + 1 : ℕ) : ℂ) ^ (-z)) z := by
          refine (DifferentiableAt.const_cpow (differentiableAt_id.neg) (Or.inl ?_))
          exact_mod_cast Nat.succ_ne_zero (N + k)
        have h2 : DifferentiableAt ℂ (fun z : ℂ => ((N + k + 1 : ℕ) : ℂ) ^ (1 - z)) z := by
          refine (DifferentiableAt.const_cpow (differentiableAt_const _ |>.sub differentiableAt_id) (Or.inl ?_))
          exact_mod_cast Nat.succ_ne_zero (N + k)
        have h3 : DifferentiableAt ℂ (fun z : ℂ => ((N + k : ℕ) : ℂ) ^ (1 - z)) z := by
          refine (DifferentiableAt.const_cpow (differentiableAt_const _ |>.sub differentiableAt_id) (Or.inl ?_))
          exact_mod_cast (show N + k ≠ 0 by omega)
        have h4 : DifferentiableAt ℂ (fun z : ℂ => z - 1) z := differentiableAt_id.sub (differentiableAt_const 1)
        exact (h1.add ((h2.sub h3).div h4 (sub_ne_zero.mpr hzU.2))).differentiableWithinAt
      · have hzU := hV_sub hz
        have hnorm_z : ‖z‖ ≤ M := by
          have := norm_sub_norm_le z w
          have hd : ‖z - w‖ < r := mem_ball_iff_norm.mp hz
          linarith
        have hstep := norm_zeta_term_le (N + k) (by omega) hzU.2 (by linarith [hzU.1])
        have hpow : ((N + k : ℕ) : ℝ) ^ (-z.re - 1) ≤ ((N + k : ℕ) : ℝ) ^ (-(5 : ℝ) / 4) := by
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N + k by omega)) ?_
          linarith [hzU.1]
        calc ‖zetaEMTerm N k z‖ ≤ ‖z‖ * ((N + k : ℕ) : ℝ) ^ (-z.re - 1) := hstep
          _ ≤ M * ((N + k : ℕ) : ℝ) ^ (-(5 : ℝ) / 4) :=
              mul_le_mul hnorm_z hpow (by positivity) (by positivity)
    exact (hV_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt
  have hdiff_em : DifferentiableOn ℂ (zetaEM N) U := by
    intro w hw
    have h1 : DifferentiableAt ℂ (fun z : ℂ => ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) w := by
      refine DifferentiableAt.fun_sum fun n hn => ?_
      refine DifferentiableAt.const_cpow (differentiableAt_id.neg) (Or.inl ?_)
      exact_mod_cast (show n ≠ 0 by have := (Finset.mem_Icc.mp hn).1; omega)
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (N : ℂ) ^ (1 - z) / (z - 1)) w := by
      have ha : DifferentiableAt ℂ (fun z : ℂ => (N : ℂ) ^ (1 - z)) w :=
        DifferentiableAt.const_cpow ((differentiableAt_const 1).sub differentiableAt_id)
          (Or.inl (by exact_mod_cast (show N ≠ 0 by omega)))
      exact ha.div (differentiableAt_id.sub (differentiableAt_const 1)) (sub_ne_zero.mpr hw.2)
    exact ((h1.add h2).differentiableWithinAt).add (hdiff_tail w hw)
  have hdiff_z : DifferentiableOn ℂ riemannZeta U := fun w hw =>
    (differentiableAt_riemannZeta hw.2).differentiableWithinAt
  have heq_gt : ∀ w : ℂ, 1 < w.re → riemannZeta w = zetaEM N w := by
    intro w hw
    have hw1 : w ≠ 1 := fun h => by rw [h] at hw; norm_num at hw
    have htel : ∀ M : ℕ, (∑ k ∈ Finset.range M, zetaEMTerm N k w) =
        (∑ k ∈ Finset.range M, ((N + k + 1 : ℕ) : ℂ) ^ (-w)) +
        (((N + M : ℕ) : ℂ) ^ (1 - w) - (N : ℂ) ^ (1 - w)) / (w - 1) := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
        simp only [zetaEMTerm]
        rw [show N + (m + 1) = N + m + 1 by omega]
        ring
    have hsum_z : HasSum (fun n : ℕ => LSeries.term (fun _ => (1 : ℂ)) w n) (riemannZeta w) := by
      rw [← LSeries_one_eq_riemannZeta hw]
      exact (LSeriesSummable_one_iff.mpr hw).LSeriesHasSum
    have hlim_z : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (N + 1 + M), LSeries.term (fun _ => (1 : ℂ)) w n)
        atTop (𝓝 (riemannZeta w)) :=
      hsum_z.tendsto_sum_nat.comp (tendsto_atTop_mono (fun M => by omega : ∀ M : ℕ, M ≤ N + 1 + M) tendsto_id)
    have hsum_split : ∀ M : ℕ,
        ∑ n ∈ Finset.range (N + 1 + M), LSeries.term (fun _ => (1 : ℂ)) w n =
          (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) + ∑ k ∈ Finset.range M, ((N + k + 1 : ℕ) : ℂ) ^ (-w) := by
      intro M
      induction M with
      | zero =>
        simp only [add_zero, Finset.range_zero, Finset.sum_empty]
        rw [show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) from by
              ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
            Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        rw [LSeries.term_of_ne_zero hn0, one_div, ← Complex.cpow_neg]
      | succ m ih =>
        rw [show N + 1 + (m + 1) = (N + 1 + m) + 1 by omega, Finset.sum_range_succ, ih,
            Finset.sum_range_succ, add_assoc]
        congr 1
        rw [LSeries.term_of_ne_zero (by omega), one_div, ← Complex.cpow_neg]
        congr 2
        exact_mod_cast (show N + 1 + m = N + m + 1 by omega)
    have hpow_zero : Tendsto (fun M : ℕ => ((N + M : ℕ) : ℂ) ^ (1 - w)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have heq_n : ∀ M : ℕ, ‖((N + M : ℕ) : ℂ) ^ (1 - w)‖ = ((N + M : ℕ) : ℝ) ^ (1 - w.re) := by
        intro M
        rw [Complex.norm_natCast_cpow_of_pos (show 0 < N + M by omega)]; simp
      simp_rw [heq_n]
      have hneg : 0 < -(1 - w.re) := by linarith
      have ht : Tendsto (fun M : ℕ => ((N + M : ℕ) : ℝ) ^ (-( -(1 - w.re)))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hneg).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun M => by omega : ∀ M : ℕ, M ≤ N + M) tendsto_id))
      simpa only [neg_neg] using ht
    have hlim_em : Tendsto (fun M : ℕ => (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) +
        (N : ℂ) ^ (1 - w) / (w - 1) + ∑ k ∈ Finset.range M, zetaEMTerm N k w)
        atTop (𝓝 (riemannZeta w)) := by
      have hrew : ∀ M : ℕ, (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) +
          (N : ℂ) ^ (1 - w) / (w - 1) + ∑ k ∈ Finset.range M, zetaEMTerm N k w =
          (∑ n ∈ Finset.range (N + 1 + M), LSeries.term (fun _ => (1 : ℂ)) w n) +
          ((N + M : ℕ) : ℂ) ^ (1 - w) / (w - 1) := by
        intro M; rw [htel M, hsum_split M]; ring
      simp_rw [hrew]
      simpa using hlim_z.add (hpow_zero.div_const (w - 1))
    have hsum_term : Summable (fun k : ℕ => zetaEMTerm N k w) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => ‖w‖ * ((N + k : ℕ) : ℝ) ^ (-w.re - 1)) ?_ fun k =>
        norm_zeta_term_le (N + k) (by omega) hw1 (by linarith)
      have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-w.re - 1)) := by
        have := Real.summable_nat_rpow_inv.mpr (show 1 < w.re + 1 by linarith)
        refine this.congr fun n => ?_
        rw [show -w.re - 1 = -(w.re + 1) by ring, Real.rpow_neg (Nat.cast_nonneg n)]
      exact (hbase.comp_injective (add_right_injective N)).mul_left ‖w‖
    have hlim_tsum : Tendsto (fun M : ℕ => (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) +
        (N : ℂ) ^ (1 - w) / (w - 1) + ∑ k ∈ Finset.range M, zetaEMTerm N k w)
        atTop (𝓝 (zetaEM N w)) :=
      tendsto_const_nhds.add hsum_term.hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique hlim_em hlim_tsum
  have hev : riemannZeta =ᶠ[𝓝 (2 : ℂ)] zetaEM N := by
    have hmem : {w : ℂ | (1 : ℝ) < w.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    exact Filter.eventually_of_mem hmem heq_gt
  have hana_z : AnalyticOnNhd ℂ riemannZeta U := hdiff_z.analyticOnNhd hU_open
  have hana_em : AnalyticOnNhd ℂ (zetaEM N) U := hdiff_em.analyticOnNhd hU_open
  exact hana_z.eqOn_of_preconnected_of_eventuallyEq hana_em hU_pre ⟨by norm_num, by norm_num⟩ hev ⟨hs, hs1⟩

private noncomputable def Lchi4EMTerm (K k : ℕ) (s : ℂ) : ℂ :=
  ((4 * (K + k) + 1 : ℕ) : ℂ) ^ (-s) - ((4 * (K + k) + 3 : ℕ) : ℂ) ^ (-s)

private noncomputable def Lchi4EM (K : ℕ) (s : ℂ) : ℂ :=
  (∑ k ∈ Finset.range K, (((4 * k + 1 : ℕ) : ℂ) ^ (-s) - ((4 * k + 3 : ℕ) : ℂ) ^ (-s))) +
    ∑' k : ℕ, Lchi4EMTerm K k s

private lemma Lchi4_eq_Lchi4EM (K : ℕ) {s : ℂ} (hs : (1 : ℝ) / 4 < s.re) :
    DirichletCharacter.LFunction chi4C s = Lchi4EM K s := by
  let U : Set ℂ := {w : ℂ | (1 : ℝ) / 4 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt ((1 : ℝ) / 4)).isPreconnected
  have hdiff_tail : DifferentiableOn ℂ (fun w => ∑' k : ℕ, Lchi4EMTerm K k w) U := by
    intro w hw
    have hw' : (1 : ℝ) / 4 < w.re := hw
    let r : ℝ := (w.re - 1 / 4) / 2
    have hr : 0 < r := by dsimp only [r]; linarith
    let V : Set ℂ := Metric.ball w r
    have hV_sub : V ⊆ U := by
      intro z hz
      have hdist : ‖z - w‖ < r := mem_ball_iff_norm.mp hz
      have hre_diff : w.re - z.re ≤ ‖z - w‖ := by
        have := Complex.abs_re_le_norm (w - z)
        rw [norm_sub_rev] at this
        exact (le_abs_self _).trans (by simpa using this)
      show (1 : ℝ) / 4 < z.re; dsimp only [r] at hdist; linarith
    have hV_diff : DifferentiableOn ℂ (fun z => ∑' k : ℕ, Lchi4EMTerm K k z) V := by
      let M : ℝ := 2 * (‖w‖ + r)
      have hu : Summable (fun k : ℕ => M * ((4 * (K + k) + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 4)) := by
        have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-(5 : ℝ) / 4)) := by
          have := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)
          refine this.congr fun n => ?_
          rw [show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by ring, Real.rpow_neg (Nat.cast_nonneg n)]
        have hinj : Function.Injective (fun k : ℕ => 4 * (K + k) + 1) := fun a b h => by
          dsimp only at h; omega
        exact (hbase.comp_injective hinj).mul_left M
      refine differentiableOn_tsum_of_summable_norm hu (fun k => ?_) Metric.isOpen_ball (fun k z hz => ?_)
      · intro z _
        have h1 : DifferentiableAt ℂ (fun z : ℂ => ((4 * (K + k) + 1 : ℕ) : ℂ) ^ (-z)) z :=
          DifferentiableAt.const_cpow (differentiableAt_id.neg) (Or.inl (by exact_mod_cast (show 4 * (K + k) + 1 ≠ 0 by omega)))
        have h2 : DifferentiableAt ℂ (fun z : ℂ => ((4 * (K + k) + 3 : ℕ) : ℂ) ^ (-z)) z :=
          DifferentiableAt.const_cpow (differentiableAt_id.neg) (Or.inl (by exact_mod_cast (show 4 * (K + k) + 3 ≠ 0 by omega)))
        exact (h1.sub h2).differentiableWithinAt
      · have hzU : (1 : ℝ) / 4 < z.re := hV_sub hz
        have hnorm_z : ‖z‖ ≤ ‖w‖ + r := by
          have := norm_sub_norm_le z w
          have hd : ‖z - w‖ < r := mem_ball_iff_norm.mp hz
          linarith
        have hstep := norm_chi4_pair_le (4 * (K + k) + 1) (by omega) (by linarith)
        have hpow : ((4 * (K + k) + 1 : ℕ) : ℝ) ^ (-z.re - 1) ≤ ((4 * (K + k) + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 4) := by
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ 4 * (K + k) + 1 by omega)) ?_
          linarith
        have h2eq : 4 * (K + k) + 1 + 2 = 4 * (K + k) + 3 := by omega
        rw [h2eq] at hstep
        calc ‖Lchi4EMTerm K k z‖ ≤ 2 * ‖z‖ * ((4 * (K + k) + 1 : ℕ) : ℝ) ^ (-z.re - 1) := hstep
          _ ≤ M * ((4 * (K + k) + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 4) := by
              have h2n : 2 * ‖z‖ ≤ M := by simp only [M]; linarith
              exact mul_le_mul h2n hpow (by positivity) (by positivity)
    exact (hV_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt
  have hdiff_em : DifferentiableOn ℂ (Lchi4EM K) U := by
    intro w hw
    have h1 : DifferentiableAt ℂ (fun z : ℂ => ∑ k ∈ Finset.range K,
        (((4 * k + 1 : ℕ) : ℂ) ^ (-z) - ((4 * k + 3 : ℕ) : ℂ) ^ (-z))) w := by
      refine DifferentiableAt.fun_sum fun k _ => ?_
      have ha : DifferentiableAt ℂ (fun z : ℂ => ((4 * k + 1 : ℕ) : ℂ) ^ (-z)) w :=
        DifferentiableAt.const_cpow (differentiableAt_id.neg) (Or.inl (by exact_mod_cast (show 4 * k + 1 ≠ 0 by omega)))
      have hb : DifferentiableAt ℂ (fun z : ℂ => ((4 * k + 3 : ℕ) : ℂ) ^ (-z)) w :=
        DifferentiableAt.const_cpow (differentiableAt_id.neg) (Or.inl (by exact_mod_cast (show 4 * k + 3 ≠ 0 by omega)))
      exact ha.sub hb
    exact h1.differentiableWithinAt.add (hdiff_tail w hw)
  have hdiff_L : DifferentiableOn ℂ (DirichletCharacter.LFunction chi4C) U := fun w _ =>
    (DirichletCharacter.differentiableAt_LFunction chi4C w (Or.inr chi4C_ne_one)).differentiableWithinAt
  have heq_gt : ∀ w : ℂ, 1 < w.re → DirichletCharacter.LFunction chi4C w = Lchi4EM K w := by
    intro w hw
    have hLsum : HasSum (fun n : ℕ => LSeries.term (fun k => (chi4 k : ℂ)) w n)
        (DirichletCharacter.LFunction chi4C w) := by
      rw [DirichletCharacter.LFunction_eq_LSeries chi4C hw]
      have hcongr : LSeries (fun n => chi4C (n : ZMod 4)) w = LSeries (fun k => (chi4 k : ℂ)) w := by
        unfold LSeries
        congr 1; funext n
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · simp only [LSeries.term_of_ne_zero hn]; congr 1; exact chi4C_apply_nat n
      rw [hcongr]
      exact (LSeriesSummable_chi4 hw).LSeriesHasSum
    have hblock : ∀ M : ℕ, ∑ n ∈ Finset.range (4 * (K + M)), LSeries.term (fun k => (chi4 k : ℂ)) w n =
        (∑ k ∈ Finset.range K, (((4 * k + 1 : ℕ) : ℂ) ^ (-w) - ((4 * k + 3 : ℕ) : ℂ) ^ (-w))) +
        ∑ k ∈ Finset.range M, Lchi4EMTerm K k w := by
      have h4 : ∀ m : ℕ, ∑ n ∈ Finset.range (4 * m), LSeries.term (fun k => (chi4 k : ℂ)) w n =
          ∑ k ∈ Finset.range m, (((4 * k + 1 : ℕ) : ℂ) ^ (-w) - ((4 * k + 3 : ℕ) : ℂ) ^ (-w)) := by
        intro m
        induction m with
        | zero => simp
        | succ r ih =>
          rw [show 4 * (r + 1) = 4 * r + 1 + 1 + 1 + 1 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
              ih, Finset.sum_range_succ]
          have ht0 : LSeries.term (fun k => (chi4 k : ℂ)) w (4 * r) = 0 := by
            by_cases hr0 : r = 0
            · subst hr0; simp [LSeries.term]
            · rw [LSeries.term_of_ne_zero (by omega)]
              have : chi4 (4 * r) = 0 := by unfold chi4; rw [if_neg (by omega), if_neg (by omega)]
              simp [this]
          have ht1 : LSeries.term (fun k => (chi4 k : ℂ)) w (4 * r + 1) = ((4 * r + 1 : ℕ) : ℂ) ^ (-w) := by
            rw [LSeries.term_of_ne_zero (by omega)]
            have : chi4 (4 * r + 1) = 1 := by unfold chi4; rw [if_pos (by omega)]
            rw [this, Complex.ofReal_one, one_div, ← Complex.cpow_neg]
          have ht2 : LSeries.term (fun k => (chi4 k : ℂ)) w (4 * r + 1 + 1) = 0 := by
            rw [LSeries.term_of_ne_zero (by omega)]
            have : chi4 (4 * r + 1 + 1) = 0 := by unfold chi4; rw [if_neg (by omega), if_neg (by omega)]
            simp [this]
          have ht3 : LSeries.term (fun k => (chi4 k : ℂ)) w (4 * r + 1 + 1 + 1) = -((4 * r + 3 : ℕ) : ℂ) ^ (-w) := by
            rw [LSeries.term_of_ne_zero (by omega)]
            have h3 : 4 * r + 1 + 1 + 1 = 4 * r + 3 := by omega
            rw [h3]
            have : chi4 (4 * r + 3) = -1 := by unfold chi4; rw [if_neg (by omega), if_pos (by omega)]
            rw [this, Complex.ofReal_neg, Complex.ofReal_one, neg_div, one_div, ← Complex.cpow_neg]
          rw [ht0, ht1, ht2, ht3]; ring
      intro M
      rw [h4 (K + M), Finset.sum_range_add]
      rfl
    have hlim1 : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (4 * (K + M)),
        LSeries.term (fun k => (chi4 k : ℂ)) w n) atTop (𝓝 (DirichletCharacter.LFunction chi4C w)) := by
      refine hLsum.tendsto_sum_nat.comp ?_
      exact (tendsto_atTop_mono (fun M => by omega : ∀ M : ℕ, M ≤ 4 * (K + M)) tendsto_id)
    have hsum_term : Summable (fun k : ℕ => Lchi4EMTerm K k w) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => 2 * ‖w‖ * ((4 * (K + k) + 1 : ℕ) : ℝ) ^ (-w.re - 1)) ?_ fun k => ?_
      · have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-w.re - 1)) := by
          have := Real.summable_nat_rpow_inv.mpr (show 1 < w.re + 1 by linarith)
          refine this.congr fun n => ?_
          rw [show -w.re - 1 = -(w.re + 1) by ring, Real.rpow_neg (Nat.cast_nonneg n)]
        exact (hbase.comp_injective (fun a b h => by omega)).mul_left (2 * ‖w‖)
      · have hstep := norm_chi4_pair_le (4 * (K + k) + 1) (by omega) (by linarith)
        have h2eq : 4 * (K + k) + 1 + 2 = 4 * (K + k) + 3 := by omega
        rw [h2eq] at hstep
        exact hstep
    have hlim2 : Tendsto (fun M : ℕ => (∑ k ∈ Finset.range K, (((4 * k + 1 : ℕ) : ℂ) ^ (-w) - ((4 * k + 3 : ℕ) : ℂ) ^ (-w))) +
        ∑ k ∈ Finset.range M, Lchi4EMTerm K k w) atTop (𝓝 (Lchi4EM K w)) :=
      tendsto_const_nhds.add hsum_term.hasSum.tendsto_sum_nat
    simp_rw [hblock] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  have hev : DirichletCharacter.LFunction chi4C =ᶠ[𝓝 (2 : ℂ)] Lchi4EM K := by
    have hmem : {w : ℂ | (1 : ℝ) < w.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    exact Filter.eventually_of_mem hmem heq_gt
  have hana_L : AnalyticOnNhd ℂ (DirichletCharacter.LFunction chi4C) U := hdiff_L.analyticOnNhd hU_open
  have hana_em : AnalyticOnNhd ℂ (Lchi4EM K) U := hdiff_em.analyticOnNhd hU_open
  exact hana_L.eqOn_of_preconnected_of_eventuallyEq hana_em hU_pre (show (1 : ℝ) / 4 < (2 : ℂ).re by norm_num) hev hs

/-
Section 2B: Logarithmic upper bounds for `riemannZeta` and `LFunction chi4C` and Cauchy derivative bounds.
-/

private lemma one_lt_log_of_ge_five {x : ℝ} (hx : 5 ≤ x) : 1 < Real.log x := by
  have he : Real.exp 1 < x := by linarith [Real.exp_one_lt_d9]
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  exact he

private lemma sum_inv_nat_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
        have h1 : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        have hneg : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) = -Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        linarith
      linarith [ih hm1]

private lemma tsum_rpow_tail_le {N : ℕ} (hN : 2 ≤ N) {σ : ℝ} (hσ : (1 : ℝ) / 2 ≤ σ) :
    ∑' k : ℕ, ((N + k : ℕ) : ℝ) ^ (-σ - 1) ≤ 3 * (N : ℝ) ^ (-σ) := by
  have hsum : Summable (fun k : ℕ => ((N + k : ℕ) : ℝ) ^ (-σ - 1)) := by
    have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-σ - 1)) := by
      have := Real.summable_nat_rpow_inv.mpr (show 1 < σ + 1 by linarith)
      refine this.congr fun n => ?_
      rw [show -σ - 1 = -(σ + 1) by ring, Real.rpow_neg (Nat.cast_nonneg n)]
    exact hbase.comp_injective (add_right_injective N)
  have htel : ∀ M : ℕ, ∑ k ∈ Finset.range M, ((N + k : ℕ) : ℝ) ^ (-σ - 1) ≤
      ((N : ℝ) ^ (-σ - 1)) + (1 / σ) * (N : ℝ) ^ (-σ) := by
    intro M
    rcases M with _ | M'
    · simp; positivity
    rw [Finset.sum_range_succ']
    have hterm : ∀ k : ℕ, ((N + (k + 1) : ℕ) : ℝ) ^ (-σ - 1) ≤
        (1 / σ) * (((N + k : ℕ) : ℝ) ^ (-σ) - ((N + k + 1 : ℕ) : ℝ) ^ (-σ)) := by
      intro k
      let a : ℝ := ((N + k : ℕ) : ℝ)
      let b : ℝ := ((N + k + 1 : ℕ) : ℝ)
      have ha : 0 < a := by positivity
      have hab : a ≤ b := by dsimp only [a, b]; exact_mod_cast Nat.le_succ (N + k)
      have hftc : ∫ u in a..b, u ^ (-σ - 1) = (1 / σ) * (a ^ (-σ) - b ^ (-σ)) := by
        have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => -(1 / σ) * x ^ (-σ)) (u ^ (-σ - 1)) u := by
          intro u hu
          have hu_pos : 0 < u := lt_of_lt_of_le ha (by rw [Set.uIcc_of_le hab] at hu; exact hu.1)
          have hd := (Real.hasDerivAt_rpow_const (p := -σ) (Or.inl hu_pos.ne')).const_mul (-(1 / σ))
          have hσ0 : σ ≠ 0 := by linarith
          have hEq : -(1 / σ) * (-σ * u ^ (-σ - 1)) = u ^ (-σ - 1) := by
            calc -(1 / σ) * (-σ * u ^ (-σ - 1)) = (σ / σ) * u ^ (-σ - 1) := by ring
              _ = u ^ (-σ - 1) := by rw [div_self hσ0, one_mul]
          rw [hEq] at hd
          exact hd
        have hcont : ContinuousOn (fun u : ℝ => u ^ (-σ - 1)) (Set.uIcc a b) := fun u hu => by
          have hu_pos : 0 < u := lt_of_lt_of_le ha (by rw [Set.uIcc_of_le hab] at hu; exact hu.1)
          exact (Real.continuousAt_rpow_const u (-σ - 1) (Or.inl hu_pos.ne')).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
        ring
      rw [← hftc]
      have hle_int : b ^ (-σ - 1) * (b - a) ≤ ∫ u in a..b, u ^ (-σ - 1) := by
        have hconst : ∫ _u in a..b, b ^ (-σ - 1) = b ^ (-σ - 1) * (b - a) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [← hconst]
        refine intervalIntegral.integral_mono_on hab intervalIntegrable_const ?_ fun u hu => ?_
        · exact (ContinuousOn.intervalIntegrable fun u hu => by
            have hu_pos : 0 < u := lt_of_lt_of_le ha (by rw [Set.uIcc_of_le hab] at hu; exact hu.1)
            exact (Real.continuousAt_rpow_const u (-σ - 1) (Or.inl hu_pos.ne')).continuousWithinAt)
        · exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha hu.1) hu.2 (by linarith)
      have hba : b - a = 1 := by simp only [a, b]; push_cast; ring
      rw [hba, mul_one] at hle_int
      exact hle_int
    have hsum_tel : ∑ k ∈ Finset.range M', ((N + (k + 1) : ℕ) : ℝ) ^ (-σ - 1) ≤
        (1 / σ) * (N : ℝ) ^ (-σ) := by
      calc ∑ k ∈ Finset.range M', ((N + (k + 1) : ℕ) : ℝ) ^ (-σ - 1)
          ≤ ∑ k ∈ Finset.range M', (1 / σ) * (((N + k : ℕ) : ℝ) ^ (-σ) - ((N + k + 1 : ℕ) : ℝ) ^ (-σ)) :=
            Finset.sum_le_sum fun k _ => hterm k
        _ = (1 / σ) * ((N : ℝ) ^ (-σ) - ((N + M' : ℕ) : ℝ) ^ (-σ)) := by
            rw [← Finset.mul_sum]; congr 1
            clear hterm
            induction M' with
            | zero => simp
            | succ r ih => rw [Finset.sum_range_succ, ih, show N + (r + 1) = N + r + 1 by omega]; ring
        _ ≤ (1 / σ) * (N : ℝ) ^ (-σ) := by
            have hnn : 0 ≤ ((N + M' : ℕ) : ℝ) ^ (-σ) := by positivity
            have hσp : 0 ≤ 1 / σ := by positivity
            nlinarith
    simp only [add_zero]
    linarith
  have hle : ∑' k : ℕ, ((N + k : ℕ) : ℝ) ^ (-σ - 1) ≤ (N : ℝ) ^ (-σ - 1) + (1 / σ) * (N : ℝ) ^ (-σ) :=
    le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall htel)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (N : ℝ) ^ (-σ - 1) ≤ (N : ℝ) ^ (-σ) := by
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
  have hinv : 1 / σ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hnn : 0 ≤ (N : ℝ) ^ (-σ) := by positivity
  nlinarith

private lemma norm_riemannZeta_le_log {s : ℂ} (him : 2 ≤ |s.im|)
    (hre1 : 1 - 1 / (2 * Real.log (|s.im| + 3)) ≤ s.re) (hre2 : s.re ≤ 3) :
    ‖riemannZeta s‖ ≤ 25 * Real.log (|s.im| + 3) := by
  have hL : 1 < Real.log (|s.im| + 3) := one_lt_log_of_ge_five (by linarith)
  have hs_half : (1 : ℝ) / 2 ≤ s.re := by
    have : 1 / (2 * Real.log (|s.im| + 3)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    linarith
  have hs1 : s ≠ 1 := fun h => by rw [h] at him; norm_num at him
  let N : ℕ := ⌊|s.im|⌋₊ + 2
  have hN_ge : 4 ≤ N := by
    have : 2 ≤ ⌊|s.im|⌋₊ := Nat.le_floor him
    omega
  have hN_gt : |s.im| + 1 ≤ (N : ℝ) := by
    have := Nat.lt_floor_add_one |s.im|
    simp only [N]; push_cast; linarith
  have hN_le : (N : ℝ) ≤ |s.im| + 2 := by
    have := Nat.floor_le (abs_nonneg s.im)
    simp only [N]; push_cast; linarith
  have hN_pow : (N : ℝ) ^ (1 - s.re) ≤ 2 := by
    by_cases h1 : 1 ≤ s.re
    · have : (N : ℝ) ^ (1 - s.re) ≤ (N : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
      simp at this; linarith
    · push Not at h1
      have hlogN : Real.log (N : ℝ) ≤ Real.log (|s.im| + 3) :=
        Real.log_le_log (by positivity) (by linarith)
      have hexp : (1 - s.re) * Real.log (N : ℝ) ≤ 1 / 2 := by
        have hmul : (1 - s.re) * Real.log (N : ℝ) ≤ (1 / (2 * Real.log (|s.im| + 3))) * Real.log (|s.im| + 3) :=
          mul_le_mul (by linarith) hlogN (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) (by positivity)
        have hsimp : (1 / (2 * Real.log (|s.im| + 3))) * Real.log (|s.im| + 3) = 1 / 2 := by
          field_simp
        linarith
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (N : ℝ)), mul_comm]
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        have he1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact (Real.exp_le_exp.mpr hexp).trans h2
  rw [riemannZeta_eq_zetaEM (show 1 ≤ N by omega) (by linarith) hs1]
  unfold zetaEM
  have h1 : ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ 4 * Real.log (|s.im| + 3) := by
    calc ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-s.re) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [Complex.norm_natCast_cpow_of_pos (Finset.mem_Icc.mp hn).1]; simp
      _ ≤ ∑ n ∈ Finset.Icc 1 N, 2 * ((1 : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
          have hrew : (n : ℝ) ^ (-s.re) = (n : ℝ) ^ (1 - s.re) * (1 / (n : ℝ)) := by
            rw [one_div, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add (by linarith)]
            congr 1; ring
          rw [hrew]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          by_cases hs1' : 1 ≤ s.re
          · have : (n : ℝ) ^ (1 - s.re) ≤ (n : ℝ) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
            simp at this; linarith
          · exact (Real.rpow_le_rpow (by linarith) hnN (by linarith)).trans hN_pow
      _ = 2 * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (1 + Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_nat_le N (by omega)) (by norm_num)
      _ ≤ 4 * Real.log (|s.im| + 3) := by
          have hlogN : Real.log (N : ℝ) ≤ Real.log (|s.im| + 3) :=
            Real.log_le_log (by positivity) (by linarith)
          linarith
  have h2 : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ Real.log (|s.im| + 3) := by
    rw [norm_div, Complex.norm_natCast_cpow_of_pos (by omega)]
    simp only [sub_re, one_re]
    have hden : 2 ≤ ‖s - 1‖ := by
      have := Complex.abs_im_le_norm (s - 1)
      simp at this; linarith
    have hdiv : (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ ≤ 2 / 2 :=
      div_le_div₀ (by norm_num) hN_pow two_pos hden
    norm_num at hdiv; linarith
  have h3 : ‖∑' k : ℕ, zetaEMTerm N k s‖ ≤ 20 * Real.log (|s.im| + 3) := by
    have hsum_maj : Summable (fun k : ℕ => ‖s‖ * ((N + k : ℕ) : ℝ) ^ (-s.re - 1)) := by
      have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-s.re - 1)) := by
        have := Real.summable_nat_rpow_inv.mpr (show 1 < s.re + 1 by linarith)
        refine this.congr fun n => ?_
        rw [show -s.re - 1 = -(s.re + 1) by ring, Real.rpow_neg (Nat.cast_nonneg n)]
      exact (hbase.comp_injective (add_right_injective N)).mul_left ‖s‖
    have hsum_t : Summable (fun k : ℕ => zetaEMTerm N k s) :=
      Summable.of_norm_bounded hsum_maj fun k => norm_zeta_term_le (N + k) (by omega) hs1 (by linarith)
    have hnorm_s : ‖s‖ ≤ 3 * (N : ℝ) := by
      have h1 := Complex.norm_le_abs_re_add_abs_im s
      have hre_abs : |s.re| ≤ 3 := abs_le.mpr ⟨by linarith, hre2⟩
      linarith
    calc ‖∑' k : ℕ, zetaEMTerm N k s‖
        ≤ ∑' k : ℕ, ‖zetaEMTerm N k s‖ := norm_tsum_le_tsum_norm hsum_t.norm
      _ ≤ ∑' k : ℕ, ‖s‖ * ((N + k : ℕ) : ℝ) ^ (-s.re - 1) :=
          Summable.tsum_le_tsum (fun k => norm_zeta_term_le (N + k) (by omega) hs1 (by linarith)) hsum_t.norm hsum_maj
      _ = ‖s‖ * ∑' k : ℕ, ((N + k : ℕ) : ℝ) ^ (-s.re - 1) := tsum_mul_left
      _ ≤ (3 * (N : ℝ)) * (3 * (N : ℝ) ^ (-s.re)) :=
          mul_le_mul hnorm_s (tsum_rpow_tail_le (by omega) hs_half) (tsum_nonneg fun _ => by positivity) (by positivity)
      _ = 9 * (N : ℝ) ^ (1 - s.re) := by
          have hrew : (N : ℝ) * (N : ℝ) ^ (-s.re) = (N : ℝ) ^ (1 - s.re) := by
            nth_rw 1 [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < (N : ℝ)), sub_eq_add_neg]
          linarith
      _ ≤ 18 := by linarith
      _ ≤ 20 * Real.log (|s.im| + 3) := by linarith
  calc ‖(∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) + ∑' k : ℕ, zetaEMTerm N k s‖
      ≤ ‖(∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1)‖ + ‖∑' k : ℕ, zetaEMTerm N k s‖ :=
        norm_add_le _ _
    _ ≤ (‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ + ‖(N : ℂ) ^ (1 - s) / (s - 1)‖) + ‖∑' k : ℕ, zetaEMTerm N k s‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 25 * Real.log (|s.im| + 3) := by linarith

private lemma norm_Lchi4_le_log {s : ℂ} (him : 2 ≤ |s.im|)
    (hre1 : 1 - 1 / (2 * Real.log (|s.im| + 3)) ≤ s.re) (hre2 : s.re ≤ 3) :
    ‖DirichletCharacter.LFunction chi4C s‖ ≤ 70 * Real.log (|s.im| + 3) := by
  have hL : 1 < Real.log (|s.im| + 3) := one_lt_log_of_ge_five (by linarith)
  have hs_half : (1 : ℝ) / 2 ≤ s.re := by
    have : 1 / (2 * Real.log (|s.im| + 3)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    linarith
  let K : ℕ := ⌊|s.im|⌋₊ + 2
  have hK_ge : 4 ≤ K := by
    have : 2 ≤ ⌊|s.im|⌋₊ := Nat.le_floor him
    omega
  have hK_gt : |s.im| + 1 ≤ (K : ℝ) := by
    have := Nat.lt_floor_add_one |s.im|
    simp only [K]; push_cast; linarith
  have hK_le : (K : ℝ) ≤ |s.im| + 2 := by
    have := Nat.floor_le (abs_nonneg s.im)
    simp only [K]; push_cast; linarith
  have h4K_sq : ((4 * K : ℕ) : ℝ) ≤ (|s.im| + 3) ^ 2 := by
    have hK4 : (4 : ℝ) * (K : ℝ) ≤ 4 * (|s.im| + 2) := by linarith
    push_cast
    nlinarith [abs_nonneg s.im]
  have hlog4K : Real.log ((4 * K : ℕ) : ℝ) ≤ 2 * Real.log (|s.im| + 3) := by
    have h1 : Real.log ((4 * K : ℕ) : ℝ) ≤ Real.log ((|s.im| + 3) ^ 2) :=
      Real.log_le_log (by positivity) h4K_sq
    rw [Real.log_pow] at h1
    simpa using h1
  have h4K_pow : ((4 * K : ℕ) : ℝ) ^ (1 - s.re) ≤ 3 := by
    by_cases h1 : 1 ≤ s.re
    · have : ((4 * K : ℕ) : ℝ) ^ (1 - s.re) ≤ ((4 * K : ℕ) : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ 4 * K by omega)) (by linarith)
      rw [Real.rpow_zero] at this; linarith
    · push Not at h1
      have hexp : (1 - s.re) * Real.log ((4 * K : ℕ) : ℝ) ≤ 1 := by
        have hmul : (1 - s.re) * Real.log ((4 * K : ℕ) : ℝ) ≤
            (1 / (2 * Real.log (|s.im| + 3))) * (2 * Real.log (|s.im| + 3)) :=
          mul_le_mul (by linarith) hlog4K (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * K by omega))) (by positivity)
        have hsimp : (1 / (2 * Real.log (|s.im| + 3))) * (2 * Real.log (|s.im| + 3)) = 1 := by
          field_simp
        linarith
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < ((4 * K : ℕ) : ℝ)), mul_comm]
      exact (Real.exp_le_exp.mpr hexp).trans (by linarith [Real.exp_one_lt_d9])
  have hK_pow : (K : ℝ) ^ (1 - s.re) ≤ 3 := by
    by_cases h1 : 1 ≤ s.re
    · have : (K : ℝ) ^ (1 - s.re) ≤ (K : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ K by omega)) (by linarith)
      simp at this; linarith
    · exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show K ≤ 4 * K by omega)) (by linarith)).trans h4K_pow
  rw [Lchi4_eq_Lchi4EM K (by linarith)]
  unfold Lchi4EM
  have h1 : ‖∑ k ∈ Finset.range K, (((4 * k + 1 : ℕ) : ℂ) ^ (-s) - ((4 * k + 3 : ℕ) : ℂ) ^ (-s))‖ ≤
      10 * Real.log (|s.im| + 3) := by
    have hle_sum : ‖∑ k ∈ Finset.range K, (((4 * k + 1 : ℕ) : ℂ) ^ (-s) - ((4 * k + 3 : ℕ) : ℂ) ^ (-s))‖ ≤
        ∑ n ∈ Finset.Icc 1 (4 * K), (n : ℝ) ^ (-s.re) := by
      calc ‖∑ k ∈ Finset.range K, (((4 * k + 1 : ℕ) : ℂ) ^ (-s) - ((4 * k + 3 : ℕ) : ℂ) ^ (-s))‖
          ≤ ∑ k ∈ Finset.range K, ‖((4 * k + 1 : ℕ) : ℂ) ^ (-s) - ((4 * k + 3 : ℕ) : ℂ) ^ (-s)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range K, (((4 * k + 1 : ℕ) : ℝ) ^ (-s.re) + ((4 * k + 3 : ℕ) : ℝ) ^ (-s.re)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have htri := norm_sub_le (((4 * k + 1 : ℕ) : ℂ) ^ (-s)) (((4 * k + 3 : ℕ) : ℂ) ^ (-s))
            rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.norm_natCast_cpow_of_pos (by omega)] at htri
            simpa using htri
        _ ≤ ∑ n ∈ Finset.Icc 1 (4 * K), (n : ℝ) ^ (-s.re) := by
            clear hK_pow h4K_pow hlog4K h4K_sq hK_le hK_gt hK_ge hL hs_half
            induction K with
            | zero => simp
            | succ r ih =>
              rw [Finset.sum_range_succ]
              have hsp : Finset.Icc 1 (4 * (r + 1)) =
                  Finset.Icc 1 (4 * r) ∪ {4 * r + 1, 4 * r + 2, 4 * r + 3, 4 * r + 4} := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
                  Finset.mem_singleton]; omega
              rw [hsp, Finset.sum_union]
              · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
                    Finset.sum_insert (by simp), Finset.sum_singleton]
                have hnn2 : 0 ≤ ((4 * r + 2 : ℕ) : ℝ) ^ (-s.re) := by positivity
                have hnn4 : 0 ≤ ((4 * r + 4 : ℕ) : ℝ) ^ (-s.re) := by positivity
                linarith
              · rw [Finset.disjoint_left]; intro x hx1 hx2
                simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; omega
    have hsum_bound : ∑ n ∈ Finset.Icc 1 (4 * K), (n : ℝ) ^ (-s.re) ≤ 3 * (1 + Real.log ((4 * K : ℕ) : ℝ)) := by
      calc ∑ n ∈ Finset.Icc 1 (4 * K), (n : ℝ) ^ (-s.re)
          ≤ ∑ n ∈ Finset.Icc 1 (4 * K), 3 * ((1 : ℝ) / (n : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
            have hn4K : (n : ℝ) ≤ ((4 * K : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
            have hrew : (n : ℝ) ^ (-s.re) = (n : ℝ) ^ (1 - s.re) * (1 / (n : ℝ)) := by
              rw [one_div, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add (by linarith)]; congr 1; ring
            rw [hrew]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            by_cases hs1' : 1 ≤ s.re
            · have : (n : ℝ) ^ (1 - s.re) ≤ (n : ℝ) ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
              simp at this; linarith
            · exact (Real.rpow_le_rpow (by linarith) hn4K (by linarith)).trans h4K_pow
        _ = 3 * ∑ n ∈ Finset.Icc 1 (4 * K), (1 : ℝ) / (n : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 3 * (1 + Real.log ((4 * K : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_nat_le (4 * K) (by omega)) (by norm_num)
    linarith
  have h2 : ‖∑' k : ℕ, Lchi4EMTerm K k s‖ ≤ 60 * Real.log (|s.im| + 3) := by
    have hsum_maj : Summable (fun k : ℕ => 2 * ‖s‖ * ((K + k : ℕ) : ℝ) ^ (-s.re - 1)) := by
      have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-s.re - 1)) := by
        have := Real.summable_nat_rpow_inv.mpr (show 1 < s.re + 1 by linarith)
        refine this.congr fun n => ?_
        rw [show -s.re - 1 = -(s.re + 1) by ring, Real.rpow_neg (Nat.cast_nonneg n)]
      exact (hbase.comp_injective (add_right_injective K)).mul_left (2 * ‖s‖)
    have hterm_le : ∀ k : ℕ, ‖Lchi4EMTerm K k s‖ ≤ 2 * ‖s‖ * ((K + k : ℕ) : ℝ) ^ (-s.re - 1) := by
      intro k
      have hstep := norm_chi4_pair_le (4 * (K + k) + 1) (by omega) (by linarith)
      have h2eq : 4 * (K + k) + 1 + 2 = 4 * (K + k) + 3 := by omega
      rw [h2eq] at hstep
      have hpow : ((4 * (K + k) + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((K + k : ℕ) : ℝ) ^ (-s.re - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (show K + k ≤ 4 * (K + k) + 1 by omega)) (by linarith)
      calc ‖Lchi4EMTerm K k s‖ ≤ 2 * ‖s‖ * ((4 * (K + k) + 1 : ℕ) : ℝ) ^ (-s.re - 1) := hstep
        _ ≤ 2 * ‖s‖ * ((K + k : ℕ) : ℝ) ^ (-s.re - 1) := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hsum_t : Summable (fun k : ℕ => Lchi4EMTerm K k s) :=
      Summable.of_norm_bounded hsum_maj hterm_le
    have hnorm_s : ‖s‖ ≤ 3 * (K : ℝ) := by
      have h1 := Complex.norm_le_abs_re_add_abs_im s
      have hre_abs : |s.re| ≤ 3 := abs_le.mpr ⟨by linarith, hre2⟩
      linarith
    calc ‖∑' k : ℕ, Lchi4EMTerm K k s‖
        ≤ ∑' k : ℕ, ‖Lchi4EMTerm K k s‖ := norm_tsum_le_tsum_norm hsum_t.norm
      _ ≤ ∑' k : ℕ, 2 * ‖s‖ * ((K + k : ℕ) : ℝ) ^ (-s.re - 1) :=
          Summable.tsum_le_tsum hterm_le hsum_t.norm hsum_maj
      _ = 2 * ‖s‖ * ∑' k : ℕ, ((K + k : ℕ) : ℝ) ^ (-s.re - 1) := tsum_mul_left
      _ ≤ (2 * (3 * (K : ℝ))) * (3 * (K : ℝ) ^ (-s.re)) :=
          mul_le_mul (by linarith) (tsum_rpow_tail_le (by omega) hs_half) (tsum_nonneg fun _ => by positivity) (by positivity)
      _ = 18 * (K : ℝ) ^ (1 - s.re) := by
          have hrew : (K : ℝ) * (K : ℝ) ^ (-s.re) = (K : ℝ) ^ (1 - s.re) := by
            nth_rw 1 [← Real.rpow_one (K : ℝ)]
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < (K : ℝ)), sub_eq_add_neg]
          linarith
      _ ≤ 54 := by linarith
      _ ≤ 60 * Real.log (|s.im| + 3) := by linarith
  linarith [norm_add_le (∑ k ∈ Finset.range K, (((4 * k + 1 : ℕ) : ℂ) ^ (-s) - ((4 * k + 3 : ℕ) : ℂ) ^ (-s)))
    (∑' k : ℕ, Lchi4EMTerm K k s)]

private lemma norm_deriv_of_strip_bound {f : ℂ → ℂ} {s : ℂ} (him : 3 ≤ |s.im|)
    (hre1 : 1 - 1 / (4 * Real.log (|s.im| + 4)) ≤ s.re) (hre2 : s.re ≤ 2)
    (hdiff : ∀ w : ℂ, 2 ≤ |w.im| → DifferentiableAt ℂ f w)
    (hbdd : ∀ w : ℂ, 2 ≤ |w.im| → 1 - 1 / (2 * Real.log (|w.im| + 3)) ≤ w.re → w.re ≤ 3 →
      ‖f w‖ ≤ 70 * Real.log (|w.im| + 3)) :
    ‖deriv f s‖ ≤ 600 * (Real.log (|s.im| + 4)) ^ 2 := by
  have hL : 1 < Real.log (|s.im| + 4) := one_lt_log_of_ge_five (by linarith)
  let r : ℝ := 1 / (8 * Real.log (|s.im| + 4))
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt : r < 1 / 8 := by
    dsimp only [r]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hball_ok : ∀ w ∈ Metric.closedBall s r,
      2 ≤ |w.im| ∧ 1 - 1 / (2 * Real.log (|w.im| + 3)) ≤ w.re ∧ w.re ≤ 3 ∧ |w.im| + 3 ≤ |s.im| + 4 := by
    intro w hw
    have hdist : ‖w - s‖ ≤ r := mem_closedBall_iff_norm.mp hw
    have hre_d : |w.re - s.re| ≤ r := (by simpa using Complex.abs_re_le_norm (w - s) : |w.re - s.re| ≤ ‖w - s‖).trans hdist
    have him_d : |w.im - s.im| ≤ r := (by simpa using Complex.abs_im_le_norm (w - s) : |w.im - s.im| ≤ ‖w - s‖).trans hdist
    have him_abs : abs (|w.im| - |s.im|) ≤ r := (abs_abs_sub_abs_le_abs_sub w.im s.im).trans him_d
    have hw_im_lo : 2 ≤ |w.im| := by linarith [(abs_le.mp him_abs).1]
    have hw_im_hi : |w.im| + 3 ≤ |s.im| + 4 := by linarith [(abs_le.mp him_abs).2]
    have hw_re_hi : w.re ≤ 3 := by linarith [(abs_le.mp hre_d).2]
    have hLw : 1 < Real.log (|w.im| + 3) := one_lt_log_of_ge_five (by linarith)
    have hL_le : Real.log (|w.im| + 3) ≤ Real.log (|s.im| + 4) :=
      Real.log_le_log (by linarith) hw_im_hi
    have hfrac : 3 / (8 * Real.log (|s.im| + 4)) ≤ 1 / (2 * Real.log (|w.im| + 3)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hw_re_lo : 1 - 1 / (2 * Real.log (|w.im| + 3)) ≤ w.re := by
      have hs_lo : s.re - r ≤ w.re := by linarith [(abs_le.mp hre_d).1]
      have hcomb : 1 / (4 * Real.log (|s.im| + 4)) + r = 3 / (8 * Real.log (|s.im| + 4)) := by
        dsimp only [r]; ring
      linarith
    exact ⟨hw_im_lo, hw_re_lo, hw_re_hi, hw_im_hi⟩
  have hdiffOn : DiffContOnCl ℂ f (Metric.ball s r) := by
    refine DifferentiableOn.diffContOnCl ?_
    intro w hw
    exact (hdiff w (hball_ok w (Metric.closure_ball_subset_closedBall hw)).1).differentiableWithinAt
  have hsphere : ∀ w ∈ Metric.sphere s r, ‖f w‖ ≤ 70 * Real.log (|s.im| + 4) := by
    intro w hw
    have hok := hball_ok w (Metric.sphere_subset_closedBall hw)
    have h1 := hbdd w hok.1 hok.2.1 hok.2.2.1
    have hL_le : Real.log (|w.im| + 3) ≤ Real.log (|s.im| + 4) :=
      Real.log_le_log (by linarith) hok.2.2.2
    linarith
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hdiffOn hsphere
  have hcalc : 70 * Real.log (|s.im| + 4) / r = 560 * (Real.log (|s.im| + 4)) ^ 2 := by
    dsimp only [r]; field_simp; ring
  rw [hcalc] at hcauchy
  have hsq_pos : 0 ≤ (Real.log (|s.im| + 4)) ^ 2 := sq_nonneg _
  linarith

private lemma norm_deriv_riemannZeta_le {s : ℂ} (him : 3 ≤ |s.im|)
    (hre1 : 1 - 1 / (4 * Real.log (|s.im| + 4)) ≤ s.re) (hre2 : s.re ≤ 2) :
    ‖deriv riemannZeta s‖ ≤ 600 * (Real.log (|s.im| + 4)) ^ 2 := by
  refine norm_deriv_of_strip_bound him hre1 hre2 (fun w hw => ?_) (fun w h1 h2 h3 => ?_)
  · exact differentiableAt_riemannZeta (fun h => by rw [h] at hw; norm_num at hw)
  · exact (norm_riemannZeta_le_log h1 h2 h3).trans (by
      have := one_lt_log_of_ge_five (show 5 ≤ |w.im| + 3 by linarith); linarith)

private lemma norm_deriv_Lchi4_le {s : ℂ} (him : 3 ≤ |s.im|)
    (hre1 : 1 - 1 / (4 * Real.log (|s.im| + 4)) ≤ s.re) (hre2 : s.re ≤ 2) :
    ‖deriv (DirichletCharacter.LFunction chi4C) s‖ ≤ 600 * (Real.log (|s.im| + 4)) ^ 2 := by
  refine norm_deriv_of_strip_bound him hre1 hre2 (fun w _ => ?_) (fun w h1 h2 h3 => norm_Lchi4_le_log h1 h2 h3)
  exact DirichletCharacter.differentiableAt_LFunction chi4C w (Or.inr chi4C_ne_one)

/-
Section 3: Titchmarsh Sec. 3.11 zero-free region, inverse bounds, and compact box near |t| ≤ 4.
-/

private lemma norm_riemannZeta_real_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ‖riemannZeta (1 + (x : ℂ))‖ ≤ 10 / x := by
  have hs1 : (1 : ℂ) + (x : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hre : ((1 : ℂ) + (x : ℂ)).re = 1 + x := by simp
  rw [riemannZeta_eq_zetaEM (N := 2) (by omega) (by rw [hre]; linarith) hs1]
  unfold zetaEM
  have h1 : ‖∑ n ∈ Finset.Icc (1 : ℕ) 2, (n : ℂ) ^ (-((1 : ℂ) + (x : ℂ)))‖ ≤ 2 := by
    calc ‖∑ n ∈ Finset.Icc (1 : ℕ) 2, (n : ℂ) ^ (-((1 : ℂ) + (x : ℂ)))‖
        ≤ ∑ n ∈ Finset.Icc (1 : ℕ) 2, ‖(n : ℂ) ^ (-((1 : ℂ) + (x : ℂ)))‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc (1 : ℕ) 2, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Complex.norm_natCast_cpow_of_pos (Finset.mem_Icc.mp hn).1]
          have hre_n : (-((1 : ℂ) + (x : ℂ))).re ≤ 0 := by simp; linarith
          exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (Finset.mem_Icc.mp hn).1) hre_n
      _ = 2 := by simp
  have h2 : ‖((2 : ℕ) : ℂ) ^ (1 - ((1 : ℂ) + (x : ℂ))) / (((1 : ℂ) + (x : ℂ)) - 1)‖ ≤ 1 / x := by
    rw [norm_div, Complex.norm_natCast_cpow_of_pos (by omega)]
    have hnum : (2 : ℝ) ^ (1 - ((1 : ℂ) + (x : ℂ))).re ≤ 1 := by
      have : (1 - ((1 : ℂ) + (x : ℂ))).re = -x := by simp
      rw [this]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hden : ‖((1 : ℂ) + (x : ℂ)) - 1‖ = x := by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    rw [hden]
    exact div_le_div_of_nonneg_right hnum hx0.le
  have h3 : ‖∑' k : ℕ, zetaEMTerm 2 k ((1 : ℂ) + (x : ℂ))‖ ≤ 7 := by
    have hnorm_s : ‖(1 : ℂ) + (x : ℂ)‖ ≤ 2 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im ((1 : ℂ) + (x : ℂ))
      simp only [add_re, one_re, ofReal_re, add_im, one_im, ofReal_im, add_zero, abs_zero] at h1
      rw [abs_of_pos (by linarith)] at h1; linarith
    have hsum_maj : Summable (fun k : ℕ => ‖(1 : ℂ) + (x : ℂ)‖ * ((2 + k : ℕ) : ℝ) ^ (-(1 + x) - 1)) := by
      have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + x) - 1)) := by
        have := Real.summable_nat_rpow_inv.mpr (show 1 < (1 + x) + 1 by linarith)
        refine this.congr fun n => ?_
        rw [show -(1 + x) - 1 = -((1 + x) + 1) by ring, Real.rpow_neg (Nat.cast_nonneg n)]
      exact (hbase.comp_injective (add_right_injective 2)).mul_left _
    have hterm_bd : ∀ k : ℕ, ‖zetaEMTerm 2 k ((1 : ℂ) + (x : ℂ))‖ ≤
        ‖(1 : ℂ) + (x : ℂ)‖ * ((2 + k : ℕ) : ℝ) ^ (-(1 + x) - 1) := by
      intro k
      have h := norm_zeta_term_le (2 + k) (by omega) hs1 (by rw [hre]; linarith)
      rw [hre] at h
      exact h
    have hsum_t : Summable (fun k : ℕ => zetaEMTerm 2 k ((1 : ℂ) + (x : ℂ))) :=
      Summable.of_norm_bounded hsum_maj hterm_bd
    calc ‖∑' k : ℕ, zetaEMTerm 2 k ((1 : ℂ) + (x : ℂ))‖
        ≤ ∑' k : ℕ, ‖zetaEMTerm 2 k ((1 : ℂ) + (x : ℂ))‖ := norm_tsum_le_tsum_norm hsum_t.norm
      _ ≤ ∑' k : ℕ, ‖(1 : ℂ) + (x : ℂ)‖ * ((2 + k : ℕ) : ℝ) ^ (-(1 + x) - 1) :=
          Summable.tsum_le_tsum hterm_bd hsum_t.norm hsum_maj
      _ = ‖(1 : ℂ) + (x : ℂ)‖ * ∑' k : ℕ, ((2 + k : ℕ) : ℝ) ^ (-(1 + x) - 1) := tsum_mul_left
      _ ≤ 2 * (3 * (2 : ℝ) ^ (-(1 + x))) :=
          mul_le_mul hnorm_s (tsum_rpow_tail_le (N := 2) le_rfl (by linarith)) (tsum_nonneg fun _ => by positivity) (by norm_num)
      _ ≤ 2 * (3 * 1) := by
          gcongr
          exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      _ ≤ 7 := by norm_num
  have h1x : 1 ≤ 1 / x := (one_le_div hx0).mpr hx1
  have htri12 := norm_add_le (∑ n ∈ Finset.Icc (1 : ℕ) 2, (n : ℂ) ^ (-((1 : ℂ) + (x : ℂ))))
    (((2 : ℕ) : ℂ) ^ (1 - ((1 : ℂ) + (x : ℂ))) / (((1 : ℂ) + (x : ℂ)) - 1))
  calc ‖(∑ n ∈ Finset.Icc (1 : ℕ) 2, (n : ℂ) ^ (-((1 : ℂ) + (x : ℂ)))) +
          ((2 : ℕ) : ℂ) ^ (1 - ((1 : ℂ) + (x : ℂ))) / (((1 : ℂ) + (x : ℂ)) - 1) +
          ∑' k : ℕ, zetaEMTerm 2 k ((1 : ℂ) + (x : ℂ))‖
      ≤ ‖(∑ n ∈ Finset.Icc (1 : ℕ) 2, (n : ℂ) ^ (-((1 : ℂ) + (x : ℂ)))) +
          ((2 : ℕ) : ℂ) ^ (1 - ((1 : ℂ) + (x : ℂ))) / (((1 : ℂ) + (x : ℂ)) - 1)‖ +
        ‖∑' k : ℕ, zetaEMTerm 2 k ((1 : ℂ) + (x : ℂ))‖ := norm_add_le _ _
    _ ≤ 2 + 1 / x + 7 := by linarith
    _ ≤ 10 / x := by
        have h9 : (9 : ℝ) ≤ 9 / x := by rw [le_div_iff₀ hx0]; linarith
        have hsum : 9 / x + 1 / x = 10 / x := by ring
        linarith

private lemma norm_zeta_lower_of_gt_one {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hy : 4 ≤ |y|) :
    (1 / 40 : ℝ) * x ^ ((3 : ℝ) / 4) * (Real.log (|y| + 4)) ^ (-(1 : ℝ) / 4) ≤
      ‖riemannZeta (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ := by
  have hprod := DirichletCharacter.norm_LFunction_product_ge_one (1 : DirichletCharacter ℂ 1) hx0 y
  have htriv : ∀ s : ℂ, DirichletCharacter.LFunctionTrivChar 1 s = riemannZeta s := fun s =>
    congrFun DirichletCharacter.LFunction_modOne_eq s
  have h1sq : (1 : DirichletCharacter ℂ 1) ^ 2 = 1 := one_pow 2
  rw [h1sq, show DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) = riemannZeta from
      DirichletCharacter.LFunction_modOne_eq] at hprod
  simp only [htriv, norm_mul, norm_pow] at hprod
  have hz1 : ‖riemannZeta (1 + (x : ℂ))‖ ≤ 10 / x := norm_riemannZeta_real_le hx0 hx1
  have hL_pos : 0 < Real.log (|y| + 4) := by linarith [one_lt_log_of_ge_five (show 5 ≤ |y| + 4 by linarith)]
  have hz2 : ‖riemannZeta (1 + (x : ℂ) + 2 * Complex.I * (y : ℂ))‖ ≤ 50 * Real.log (|y| + 4) := by
    have him2 : |((1 : ℂ) + (x : ℂ) + 2 * Complex.I * (y : ℂ)).im| = 2 * |y| := by
      simp [abs_mul]
    have hre2 : ((1 : ℂ) + (x : ℂ) + 2 * Complex.I * (y : ℂ)).re = 1 + x := by simp
    have hbd := norm_riemannZeta_le_log (s := 1 + (x : ℂ) + 2 * Complex.I * (y : ℂ))
      (by rw [him2]; linarith)
      (by rw [hre2]; have : 0 ≤ 1 / (2 * Real.log (|((1 : ℂ) + (x : ℂ) + 2 * Complex.I * (y : ℂ)).im| + 3)) := by
            have := one_lt_log_of_ge_five (show 5 ≤ |((1 : ℂ) + (x : ℂ) + 2 * Complex.I * (y : ℂ)).im| + 3 by rw [him2]; linarith)
            positivity
          linarith)
      (by rw [hre2]; linarith)
    rw [him2] at hbd
    have hlog2 : Real.log (2 * |y| + 3) ≤ 2 * Real.log (|y| + 4) := by
      have hsq : 2 * |y| + 3 ≤ (|y| + 4) ^ 2 := by nlinarith [abs_nonneg y]
      have h := Real.log_le_log (by linarith [abs_nonneg y]) hsq
      rw [Real.log_pow] at h; simpa using h
    linarith
  have hpow4 : (1 / 40 : ℝ) ^ 4 * x ^ 3 / Real.log (|y| + 4) ≤
      ‖riemannZeta (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 := by
    have h3 : ‖riemannZeta (1 + (x : ℂ))‖ ^ 3 ≤ (10 / x) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hz1 3
    have hcomb : 1 ≤ (10 / x) ^ 3 * ‖riemannZeta (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 * (50 * Real.log (|y| + 4)) := by
      have hA : ‖riemannZeta (1 + (x : ℂ))‖ ^ 3 * ‖riemannZeta (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 ≤
          (10 / x) ^ 3 * ‖riemannZeta (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      have hB : ‖riemannZeta (1 + (x : ℂ))‖ ^ 3 * ‖riemannZeta (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 *
          ‖riemannZeta (1 + (x : ℂ) + 2 * Complex.I * (y : ℂ))‖ ≤
          (10 / x) ^ 3 * ‖riemannZeta (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 * (50 * Real.log (|y| + 4)) :=
        mul_le_mul hA hz2 (norm_nonneg _) (by positivity)
      linarith
    have hcoeff : (10 / x) ^ 3 * (50 * Real.log (|y| + 4)) ≤ 40 ^ 4 * Real.log (|y| + 4) / x ^ 3 := by
      rw [div_pow, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith
    have hmul : 1 ≤ (40 ^ 4 * Real.log (|y| + 4) / x ^ 3) * ‖riemannZeta (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 := by
      have h1 : (10 / x) ^ 3 * ‖riemannZeta (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 * (50 * Real.log (|y| + 4)) =
          ((10 / x) ^ 3 * (50 * Real.log (|y| + 4))) * ‖riemannZeta (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 := by ring
      rw [h1] at hcomb
      exact hcomb.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))
    rw [div_le_iff₀ hL_pos]
    have hx3 : 0 < x ^ 3 := pow_pos hx0 3
    have hmul' : x ^ 3 ≤ 40 ^ 4 * Real.log (|y| + 4) * ‖riemannZeta (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_right hmul hx3.le
      have hrew : 40 ^ 4 * Real.log (|y| + 4) / x ^ 3 *
          ‖riemannZeta (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 * x ^ 3 =
          40 ^ 4 * Real.log (|y| + 4) * ‖riemannZeta (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 := by
        field_simp [hx3.ne']
      linarith
    nlinarith
  have hlhs_pow4 : ((1 / 40 : ℝ) * x ^ ((3 : ℝ) / 4) * (Real.log (|y| + 4)) ^ (-(1 : ℝ) / 4)) ^ 4 =
      (1 / 40 : ℝ) ^ 4 * x ^ 3 / Real.log (|y| + 4) := by
    rw [mul_pow, mul_pow]
    have hx3 : (x ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = x ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    have hL1 : ((Real.log (|y| + 4)) ^ (-(1 : ℝ) / 4)) ^ (4 : ℕ) = (Real.log (|y| + 4))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
      norm_num
      exact Real.rpow_neg_one _
    rw [hx3, hL1]
    ring
  rw [← hlhs_pow4] at hpow4
  by_contra hlt
  push Not at hlt
  have := pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num : 4 ≠ 0)
  linarith

private lemma norm_Lchi4_lower_of_gt_one {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hy : 4 ≤ |y|) :
    (1 / 40 : ℝ) * x ^ ((3 : ℝ) / 4) * (Real.log (|y| + 4)) ^ (-(1 : ℝ) / 4) ≤
      ‖DirichletCharacter.LFunction chi4C (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ := by
  have hprod := DirichletCharacter.norm_LFunction_product_ge_one chi4C hx0 y
  rw [chi4C_sq] at hprod
  have hpf4 : (4 : ℕ).primeFactors = {2} := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_pow 2 (by norm_num), Nat.prime_two.primeFactors]
  have htriv_le : ∀ s : ℂ, 1 < s.re → ‖DirichletCharacter.LFunctionTrivChar 4 s‖ ≤ 2 * ‖riemannZeta s‖ := by
    intro s hs
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1, hpf4, Finset.prod_singleton, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h2pow : ‖((2 : ℕ) : ℂ) ^ (-s)‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp; linarith)
    calc ‖(1 : ℂ) - ((2 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖((2 : ℕ) : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have hL_pos : 0 < Real.log (|y| + 4) := by linarith [one_lt_log_of_ge_five (show 5 ≤ |y| + 4 by linarith)]
  have hz1 : ‖DirichletCharacter.LFunctionTrivChar 4 (1 + (x : ℂ))‖ ≤ 20 / x := by
    have h1 := htriv_le (1 + (x : ℂ)) (by simp; linarith)
    have h2 := norm_riemannZeta_real_le hx0 hx1
    have h20 : 2 * (10 / x) = 20 / x := by ring
    linarith
  have hz2 : ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 4) (1 + (x : ℂ) + 2 * Complex.I * (y : ℂ))‖ ≤
      100 * Real.log (|y| + 4) := by
    have htr := htriv_le (1 + (x : ℂ) + 2 * Complex.I * (y : ℂ)) (by simp; linarith)
    have him2 : |((1 : ℂ) + (x : ℂ) + 2 * Complex.I * (y : ℂ)).im| = 2 * |y| := by simp [abs_mul]
    have hre2 : ((1 : ℂ) + (x : ℂ) + 2 * Complex.I * (y : ℂ)).re = 1 + x := by simp
    have hbd := norm_riemannZeta_le_log (s := 1 + (x : ℂ) + 2 * Complex.I * (y : ℂ))
      (by rw [him2]; linarith)
      (by rw [hre2]; have := one_lt_log_of_ge_five (show 5 ≤ |((1 : ℂ) + (x : ℂ) + 2 * Complex.I * (y : ℂ)).im| + 3 by rw [him2]; linarith)
          have : 0 ≤ 1 / (2 * Real.log (|((1 : ℂ) + (x : ℂ) + 2 * Complex.I * (y : ℂ)).im| + 3)) := by positivity
          linarith)
      (by rw [hre2]; linarith)
    rw [him2] at hbd
    have hlog2 : Real.log (2 * |y| + 3) ≤ 2 * Real.log (|y| + 4) := by
      have hsq : 2 * |y| + 3 ≤ (|y| + 4) ^ 2 := by nlinarith [abs_nonneg y]
      have h := Real.log_le_log (by linarith [abs_nonneg y]) hsq
      rw [Real.log_pow] at h; simpa using h
    change ‖DirichletCharacter.LFunctionTrivChar 4 (1 + (x : ℂ) + 2 * Complex.I * (y : ℂ))‖ ≤ _
    linarith
  simp only [norm_mul, norm_pow] at hprod
  have hpow4 : (1 / 40 : ℝ) ^ 4 * x ^ 3 / Real.log (|y| + 4) ≤
      ‖DirichletCharacter.LFunction chi4C (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 := by
    have h3 : ‖DirichletCharacter.LFunctionTrivChar 4 (1 + (x : ℂ))‖ ^ 3 ≤ (20 / x) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) hz1 3
    have hcomb : 1 ≤ (20 / x) ^ 3 * ‖DirichletCharacter.LFunction chi4C (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 *
        (100 * Real.log (|y| + 4)) := by
      have hA := mul_le_mul_of_nonneg_right h3
        (show 0 ≤ ‖DirichletCharacter.LFunction chi4C (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 by positivity)
      have hB := mul_le_mul hA hz2 (norm_nonneg _) (by positivity)
      linarith
    have hcoeff : (20 / x) ^ 3 * (100 * Real.log (|y| + 4)) ≤ 40 ^ 4 * Real.log (|y| + 4) / x ^ 3 := by
      rw [div_pow, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith
    have hmul : 1 ≤ (40 ^ 4 * Real.log (|y| + 4) / x ^ 3) *
        ‖DirichletCharacter.LFunction chi4C (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 := by
      have h1 : (20 / x) ^ 3 * ‖DirichletCharacter.LFunction chi4C (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 *
          (100 * Real.log (|y| + 4)) =
          ((20 / x) ^ 3 * (100 * Real.log (|y| + 4))) *
          ‖DirichletCharacter.LFunction chi4C (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 := by ring
      rw [h1] at hcomb
      exact hcomb.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))
    rw [div_le_iff₀ hL_pos]
    have hx3 : 0 < x ^ 3 := pow_pos hx0 3
    have hmul' : x ^ 3 ≤ 40 ^ 4 * Real.log (|y| + 4) *
        ‖DirichletCharacter.LFunction chi4C (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_right hmul hx3.le
      have hrew : 40 ^ 4 * Real.log (|y| + 4) / x ^ 3 *
          ‖DirichletCharacter.LFunction chi4C (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 * x ^ 3 =
          40 ^ 4 * Real.log (|y| + 4) *
          ‖DirichletCharacter.LFunction chi4C (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 := by
        field_simp [hx3.ne']
      linarith
    nlinarith
  have hlhs_pow4 : ((1 / 40 : ℝ) * x ^ ((3 : ℝ) / 4) * (Real.log (|y| + 4)) ^ (-(1 : ℝ) / 4)) ^ 4 =
      (1 / 40 : ℝ) ^ 4 * x ^ 3 / Real.log (|y| + 4) := by
    rw [mul_pow, mul_pow]
    have hx3 : (x ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = x ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    have hL1 : ((Real.log (|y| + 4)) ^ (-(1 : ℝ) / 4)) ^ (4 : ℕ) = (Real.log (|y| + 4))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
      norm_num
      exact Real.rpow_neg_one _
    rw [hx3, hL1]
    ring
  rw [← hlhs_pow4] at hpow4
  by_contra hlt
  push Not at hlt
  have := pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num : 4 ≠ 0)
  linarith

private noncomputable def c_zfr : ℝ := (1 / 100000 : ℝ) ^ 4

private lemma c_zfr_pos : 0 < c_zfr := by unfold c_zfr; positivity

private lemma norm_lower_in_zfr {f : ℂ → ℂ} {s : ℂ} (him : 4 ≤ |s.im|)
    (hre1 : 1 - c_zfr / (Real.log (|s.im| + 4)) ^ 9 ≤ s.re) (hre2 : s.re ≤ 2)
    (hdiff : ∀ w : ℂ, 3 ≤ |w.im| → DifferentiableAt ℂ f w)
    (hderiv : ∀ w : ℂ, 3 ≤ |w.im| → 1 - 1 / (4 * Real.log (|w.im| + 4)) ≤ w.re → w.re ≤ 2 →
      ‖deriv f w‖ ≤ 600 * (Real.log (|w.im| + 4)) ^ 2)
    (hgt : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (1 / 40 : ℝ) * x ^ ((3 : ℝ) / 4) * (Real.log (|s.im| + 4)) ^ (-(1 : ℝ) / 4) ≤
        ‖f (1 + (x : ℂ) + Complex.I * (s.im : ℂ))‖) :
    (1 / 10 ^ 18 : ℝ) * (Real.log (|s.im| + 4)) ^ (-(7 : ℝ)) ≤ ‖f s‖ := by
  let L : ℝ := Real.log (|s.im| + 4)
  have hL : 1 < L := one_lt_log_of_ge_five (by linarith)
  have hL_pos : 0 < L := by linarith
  let δ₁ : ℝ := c_zfr / L ^ 9
  have hδ₁_pos : 0 < δ₁ := div_pos c_zfr_pos (pow_pos hL_pos 9)
  have hδ₁_le : δ₁ ≤ 1 / (4 * L) := by
    dsimp only [δ₁, c_zfr]
    have hL8 : 1 ≤ L ^ 8 := one_le_pow₀ hL.le
    rw [div_le_div_iff₀ (pow_pos hL_pos 9) (by positivity)]
    have hpow : L ^ 9 = L * L ^ 8 := by ring
    rw [hpow]
    nlinarith
  have hδ₁_le1 : δ₁ ≤ 1 := by
    have : 1 / (4 * L) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hδ₁_rpow : δ₁ ^ ((3 : ℝ) / 4) = (1 / 100000 : ℝ) ^ 3 * L ^ (-(27 : ℝ) / 4) := by
    dsimp only [δ₁, c_zfr]
    rw [Real.div_rpow (by positivity) (by positivity)]
    have h1 : ((1 / 100000 : ℝ) ^ (4 : ℕ)) ^ ((3 : ℝ) / 4) = (1 / 100000 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h2 : (L ^ (9 : ℕ)) ^ ((3 : ℝ) / 4) = L ^ ((27 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
    rw [h1, h2, div_eq_mul_inv, ← Real.rpow_neg hL_pos.le, neg_div]
  have hL_pow7 : L ^ (-(27 : ℝ) / 4) * L ^ (-(1 : ℝ) / 4) = L ^ (-(7 : ℝ)) := by
    rw [← Real.rpow_add hL_pos]; congr 1; ring
  have hbase : (1 / 40 : ℝ) * δ₁ ^ ((3 : ℝ) / 4) * L ^ (-(1 : ℝ) / 4) =
      (1 / (40 * 100000 ^ 3) : ℝ) * L ^ (-(7 : ℝ)) := by
    rw [hδ₁_rpow]
    calc (1 / 40 : ℝ) * ((1 / 100000 : ℝ) ^ 3 * L ^ (-(27 : ℝ) / 4)) * L ^ (-(1 : ℝ) / 4)
        = (1 / (40 * 100000 ^ 3) : ℝ) * (L ^ (-(27 : ℝ) / 4) * L ^ (-(1 : ℝ) / 4)) := by ring
      _ = (1 / (40 * 100000 ^ 3) : ℝ) * L ^ (-(7 : ℝ)) := by rw [hL_pow7]
  have hs_eq : s = (s.re : ℂ) + Complex.I * (s.im : ℂ) := by
    apply Complex.ext <;> simp
  by_cases hgt1 : 1 + δ₁ ≤ s.re
  · let x : ℝ := s.re - 1
    have hx0 : 0 < x := by linarith
    have hx1 : x ≤ 1 := by linarith
    have hfx := hgt x hx0 hx1
    have hpt : (1 : ℂ) + (x : ℂ) + Complex.I * (s.im : ℂ) = s := by
      apply Complex.ext <;> simp [x]
    rw [hpt] at hfx
    have hδ_le_x : δ₁ ^ ((3 : ℝ) / 4) ≤ x ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow hδ₁_pos.le (by linarith) (by norm_num)
    have h1 : (1 / (40 * 100000 ^ 3) : ℝ) * L ^ (-(7 : ℝ)) ≤ ‖f s‖ := by
      rw [← hbase]
      calc (1 / 40 : ℝ) * δ₁ ^ ((3 : ℝ) / 4) * L ^ (-(1 : ℝ) / 4)
          ≤ (1 / 40 : ℝ) * x ^ ((3 : ℝ) / 4) * L ^ (-(1 : ℝ) / 4) := by gcongr
        _ ≤ ‖f s‖ := hfx
    have hL7_nn : 0 ≤ L ^ (-(7 : ℝ)) := by positivity
    have hconst : (1 / 10 ^ 18 : ℝ) ≤ (1 / (40 * 100000 ^ 3) : ℝ) := by norm_num
    nlinarith
  · push Not at hgt1
    let g : ℝ → ℂ := fun t => f ((t : ℂ) + Complex.I * (s.im : ℂ))
    have hseg_diff : ∀ t ∈ Set.Icc s.re (1 + δ₁),
        HasDerivAt g (deriv f ((t : ℂ) + Complex.I * (s.im : ℂ))) t := by
      intro t _
      have him_t : 3 ≤ |((t : ℂ) + Complex.I * (s.im : ℂ)).im| := by simp; linarith
      have hd1 : HasDerivAt f (deriv f ((t : ℂ) + Complex.I * (s.im : ℂ))) ((t : ℂ) + Complex.I * (s.im : ℂ)) :=
        (hdiff _ him_t).hasDerivAt
      have hd2 : HasDerivAt (fun x : ℂ => f (x + Complex.I * (s.im : ℂ)))
          (deriv f ((t : ℂ) + Complex.I * (s.im : ℂ)) * 1) (t : ℂ) :=
        hd1.comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).add_const (Complex.I * (s.im : ℂ)))
      rw [mul_one] at hd2
      exact hd2.comp_ofReal
    have hseg_bd : ∀ t ∈ Set.Icc s.re (1 + δ₁), ‖deriv g t‖ ≤ 600 * L ^ 2 := by
      intro t ht
      rw [(hseg_diff t ht).deriv]
      have hre_t : ((t : ℂ) + Complex.I * (s.im : ℂ)).re = t := by simp
      have him_t : ((t : ℂ) + Complex.I * (s.im : ℂ)).im = s.im := by simp
      refine (hderiv _ (by rw [him_t]; linarith) (by rw [hre_t, him_t]; linarith [ht.1])
        (by rw [hre_t]; linarith [ht.2])).trans_eq (by rw [him_t])
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := g) (s := Set.Icc s.re (1 + δ₁)) (C := 600 * L ^ 2)
      (fun t ht => (hseg_diff t ht).differentiableAt) hseg_bd (convex_Icc _ _)
      (Set.left_mem_Icc.mpr hgt1.le) (Set.right_mem_Icc.mpr hgt1.le)
    have hdist : ‖(1 + δ₁) - s.re‖ ≤ 2 * δ₁ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    have hmv2 : ‖g (1 + δ₁) - g s.re‖ ≤ 1200 * L ^ 2 * δ₁ := by
      calc ‖g (1 + δ₁) - g s.re‖ ≤ 600 * L ^ 2 * ‖(1 + δ₁) - s.re‖ := hmvt
        _ ≤ 600 * L ^ 2 * (2 * δ₁) := mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = 1200 * L ^ 2 * δ₁ := by ring
    have h1200 : 1200 * L ^ 2 * δ₁ = (1200 / 100000 ^ 4 : ℝ) * L ^ (-(7 : ℝ)) := by
      dsimp only [δ₁, c_zfr]
      have hL7 : L ^ 2 / L ^ 9 = L ^ (-(7 : ℝ)) := by
        rw [Real.rpow_neg hL_pos.le, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hL_pos.ne']
      calc 1200 * L ^ 2 * ((1 / 100000 : ℝ) ^ 4 / L ^ 9)
          = (1200 * (1 / 100000 : ℝ) ^ 4) * (L ^ 2 / L ^ 9) := by ring
        _ = (1200 / 100000 ^ 4 : ℝ) * L ^ (-(7 : ℝ)) := by rw [hL7]; ring
    have hpt_s : g s.re = f s := by dsimp only [g]; rw [← hs_eq]
    have hpt_d : g (1 + δ₁) = f (1 + (δ₁ : ℂ) + Complex.I * (s.im : ℂ)) := by
      dsimp only [g]; push_cast; rfl
    have hgt_d : (1 / (40 * 100000 ^ 3) : ℝ) * L ^ (-(7 : ℝ)) ≤ ‖g (1 + δ₁)‖ := by
      rw [hpt_d, ← hbase]
      exact hgt δ₁ hδ₁_pos hδ₁_le1
    have htri : ‖g (1 + δ₁)‖ - ‖g s.re‖ ≤ ‖g (1 + δ₁) - g s.re‖ := norm_sub_norm_le _ _
    rw [hpt_s] at htri hmv2
    rw [h1200] at hmv2
    have hL7_nn : 0 ≤ L ^ (-(7 : ℝ)) := by positivity
    have hgap : (1 / 10 ^ 18 : ℝ) ≤ (1 / (40 * 100000 ^ 3) : ℝ) - (1200 / 100000 ^ 4 : ℝ) := by norm_num
    have hmul_gap : (1 / 10 ^ 18 : ℝ) * L ^ (-(7 : ℝ)) ≤
        ((1 / (40 * 100000 ^ 3) : ℝ) - (1200 / 100000 ^ 4 : ℝ)) * L ^ (-(7 : ℝ)) :=
      mul_le_mul_of_nonneg_right hgap hL7_nn
    change (1 / 10 ^ 18 : ℝ) * L ^ (-(7 : ℝ)) ≤ ‖f s‖
    linarith

private noncomputable def F_ext (s : ℂ) : ℂ :=
  if s = 1 then 0 else B_fn s / (riemannZeta s * DirichletCharacter.LFunction chi4C s)

private lemma F_ext_eq_LSeries_aAF {s : ℂ} (hs : 1 < s.re) :
    F_ext s = LSeries (fun n => (aAF n : ℂ)) s := by
  have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hL : DirichletCharacter.LFunction chi4C s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re chi4C (Or.inl chi4C_ne_one) hs.le
  unfold F_ext
  rw [if_neg hs1, ← LSeries_aAF_mul_zeta_mul_Lchi4 hs, mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero hz hL)]

private lemma F_ext_differentiableAt_of_re_ge_one {s : ℂ} (hs : 1 ≤ s.re) :
    DifferentiableAt ℂ F_ext s := by
  by_cases hs1 : s = 1
  · subst hs1
    -- At s = 1: removable singularity! (s - 1) * riemannZeta s → 1, LFunction chi4C 1 ≠ 0, B_fn continuous at 1!
    have hL1 : DirichletCharacter.LFunction chi4C 1 ≠ 0 :=
      DirichletCharacter.LFunction_apply_one_ne_zero chi4C_ne_one
    have hcont_B : ContinuousAt B_fn 1 :=
      (B_fn_differentiableOn.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))).continuousAt
    have hcont_L : ContinuousAt (DirichletCharacter.LFunction chi4C) 1 :=
      (DirichletCharacter.differentiableAt_LFunction chi4C 1 (Or.inr chi4C_ne_one)).continuousAt
    have hlim : Tendsto F_ext (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
      have hev : F_ext =ᶠ[𝓝[≠] (1 : ℂ)]
          fun w => ((w - 1) * B_fn w) / (((w - 1) * riemannZeta w) * DirichletCharacter.LFunction chi4C w) := by
        refine eventually_nhdsWithin_of_forall fun w hw => ?_
        have hw1 : w ≠ 1 := hw
        have hsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
        unfold F_ext
        rw [if_neg hw1]
        field_simp
      rw [tendsto_congr' hev]
      have hnum : Tendsto (fun w : ℂ => (w - 1) * B_fn w) (𝓝[≠] 1) (𝓝 ((1 - 1) * B_fn 1)) :=
        ((continuousAt_id.sub continuousAt_const).mul hcont_B).tendsto.mono_left nhdsWithin_le_nhds
      have hden : Tendsto (fun w : ℂ => ((w - 1) * riemannZeta w) * DirichletCharacter.LFunction chi4C w)
          (𝓝[≠] 1) (𝓝 (1 * DirichletCharacter.LFunction chi4C 1)) :=
        riemannZeta_residue_one.mul (hcont_L.tendsto.mono_left nhdsWithin_le_nhds)
      have hdiv : Tendsto (fun w : ℂ => ((w - 1) * B_fn w) / (((w - 1) * riemannZeta w) * DirichletCharacter.LFunction chi4C w))
          (𝓝[≠] 1) (𝓝 (((1 - 1) * B_fn 1) / (1 * DirichletCharacter.LFunction chi4C 1))) :=
        hnum.div hden (by simp [hL1])
      simpa using hdiv
    have hcont_F : ContinuousAt F_ext 1 := by
      rw [continuousAt_iff_punctured_nhds, show F_ext 1 = 0 by simp [F_ext]]
      exact hlim
    -- Differentiable on a punctured neighborhood of 1
    have hL_ne : ∀ᶠ w in 𝓝 (1 : ℂ), DirichletCharacter.LFunction chi4C w ≠ 0 :=
      hcont_L.eventually_ne hL1
    have hz_ne : ∀ᶠ w in 𝓝[≠] (1 : ℂ), riemannZeta w ≠ 0 := by
      have hne1 : ∀ᶠ w in 𝓝[≠] (1 : ℂ), (w - 1) * riemannZeta w ≠ 0 :=
        riemannZeta_residue_one.eventually_ne one_ne_zero
      refine hne1.mono fun w hw hz0 => hw (by rw [hz0, mul_zero])
    have hre_gt : ∀ᶠ w in 𝓝 (1 : ℂ), (4 : ℝ) / 5 < w.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    have hdiff_punc : ∀ᶠ w in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ F_ext w := by
      filter_upwards [hz_ne, hL_ne.filter_mono nhdsWithin_le_nhds,
        hre_gt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hwz hwL hwre hw1
      have hne_nhds : ∀ᶠ u in 𝓝 w, u ≠ 1 := isOpen_ne.mem_nhds hw1
      have heq_f : F_ext =ᶠ[𝓝 w] fun u => B_fn u / (riemannZeta u * DirichletCharacter.LFunction chi4C u) :=
        hne_nhds.mono fun u hu => by unfold F_ext; rw [if_neg hu]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ heq_f
      have hdB := B_fn_differentiableOn.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hwre)
      have hdz := differentiableAt_riemannZeta hw1
      have hdL := DirichletCharacter.differentiableAt_LFunction chi4C w (Or.inr chi4C_ne_one)
      exact hdB.div (hdz.mul hdL) (mul_ne_zero hwz hwL)
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff_punc hcont_F).differentiableAt
  · have hne_nhds : ∀ᶠ u in 𝓝 s, u ≠ 1 := isOpen_ne.mem_nhds hs1
    have heq_f : F_ext =ᶠ[𝓝 s] fun u => B_fn u / (riemannZeta u * DirichletCharacter.LFunction chi4C u) :=
      hne_nhds.mono fun u hu => by unfold F_ext; rw [if_neg hu]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ heq_f
    have hdB := B_fn_differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (4 : ℝ) / 5 < s.re by linarith))
    have hdz := differentiableAt_riemannZeta hs1
    have hdL := DirichletCharacter.differentiableAt_LFunction chi4C s (Or.inr chi4C_ne_one)
    have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs
    have hL : DirichletCharacter.LFunction chi4C s ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re chi4C (Or.inl chi4C_ne_one) hs
    exact hdB.div (hdz.mul hdL) (mul_ne_zero hz hL)

private lemma F_ext_compact_box :
    ∃ (δ₀ C_box : ℝ), 0 < δ₀ ∧ δ₀ < 1 / 5 ∧ 0 < C_box ∧
      ∀ s : ℂ, 1 - δ₀ ≤ s.re → s.re ≤ 2 → |s.im| ≤ 4 →
        DifferentiableAt ℂ F_ext s ∧ ‖F_ext s‖ ≤ C_box := by
  let K : Set ℂ := {s : ℂ | s.re ∈ Set.Icc (1 : ℝ) 2 ∧ s.im ∈ Set.Icc (-4 : ℝ) 4}
  have hK_eq : K = Complex.equivRealProdCLM.symm '' (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-4 : ℝ) 4) := by
    ext s
    simp only [K, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
    constructor
    · intro ⟨hre, him⟩
      exact ⟨(s.re, s.im), ⟨hre, him⟩, by apply Complex.ext <;> simp⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨by simpa using ha, by simpa using hb⟩
  have hK_comp : IsCompact K := by
    rw [hK_eq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  let U : Set ℂ := {w : ℂ | AnalyticAt ℂ F_ext w}
  have hU_open : IsOpen U := isOpen_analyticAt ℂ F_ext
  have hKU : K ⊆ U := by
    intro s hs
    have hdiff_nhds : ∀ᶠ w in 𝓝 s, DifferentiableAt ℂ F_ext w := by
      by_cases hs1 : s = 1
      · subst hs1
        have hana : AnalyticAt ℂ F_ext 1 := by
          have hL1 := DirichletCharacter.LFunction_apply_one_ne_zero chi4C_ne_one
          have hcont_L := (DirichletCharacter.differentiableAt_LFunction chi4C 1 (Or.inr chi4C_ne_one)).continuousAt
          have hL_ne : ∀ᶠ w in 𝓝 (1 : ℂ), DirichletCharacter.LFunction chi4C w ≠ 0 := hcont_L.eventually_ne hL1
          have hz_ne : ∀ᶠ w in 𝓝[≠] (1 : ℂ), riemannZeta w ≠ 0 :=
            (riemannZeta_residue_one.eventually_ne one_ne_zero).mono fun w hw hz0 => hw (by rw [hz0, mul_zero])
          have hre_gt : ∀ᶠ w in 𝓝 (1 : ℂ), (4 : ℝ) / 5 < w.re :=
            (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
          have hdiff_punc : ∀ᶠ w in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ F_ext w := by
            filter_upwards [hz_ne, hL_ne.filter_mono nhdsWithin_le_nhds,
              hre_gt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hwz hwL hwre hw1
            have heq_f : F_ext =ᶠ[𝓝 w] fun u => B_fn u / (riemannZeta u * DirichletCharacter.LFunction chi4C u) :=
              Filter.Eventually.mono (isOpen_ne.mem_nhds hw1) fun u hu => by unfold F_ext; rw [if_neg hu]
            refine DifferentiableAt.congr_of_eventuallyEq ?_ heq_f
            exact (B_fn_differentiableOn.differentiableAt
              ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hwre)).div
              ((differentiableAt_riemannZeta hw1).mul (DirichletCharacter.differentiableAt_LFunction chi4C w (Or.inr chi4C_ne_one)))
              (mul_ne_zero hwz hwL)
          have hcont_F : ContinuousAt F_ext 1 := (F_ext_differentiableAt_of_re_ge_one (by norm_num)).continuousAt
          exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff_punc hcont_F
        exact hana.eventually_analyticAt.mono fun w hw => hw.differentiableAt
      · have hre_gt : ∀ᶠ w in 𝓝 s, (4 : ℝ) / 5 < w.re :=
          (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (4 : ℝ) / 5 < s.re by linarith [hs.1.1])
        have hne1 : ∀ᶠ w in 𝓝 s, w ≠ 1 := isOpen_ne.mem_nhds hs1
        have hz_ne : ∀ᶠ w in 𝓝 s, riemannZeta w ≠ 0 :=
          (differentiableAt_riemannZeta hs1).continuousAt.eventually_ne (riemannZeta_ne_zero_of_one_le_re hs.1.1)
        have hL_ne : ∀ᶠ w in 𝓝 s, DirichletCharacter.LFunction chi4C w ≠ 0 :=
          (DirichletCharacter.differentiableAt_LFunction chi4C s (Or.inr chi4C_ne_one)).continuousAt.eventually_ne
            (DirichletCharacter.LFunction_ne_zero_of_one_le_re chi4C (Or.inl chi4C_ne_one) hs.1.1)
        filter_upwards [hre_gt, hne1, hz_ne, hL_ne] with w hwre hw1 hwz hwL
        have heq_f : F_ext =ᶠ[𝓝 w] fun u => B_fn u / (riemannZeta u * DirichletCharacter.LFunction chi4C u) :=
          Filter.Eventually.mono (isOpen_ne.mem_nhds hw1) fun u hu => by unfold F_ext; rw [if_neg hu]
        refine DifferentiableAt.congr_of_eventuallyEq ?_ heq_f
        exact (B_fn_differentiableOn.differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hwre)).div
          ((differentiableAt_riemannZeta hw1).mul (DirichletCharacter.differentiableAt_LFunction chi4C w (Or.inr chi4C_ne_one)))
          (mul_ne_zero hwz hwL)
    exact Complex.analyticAt_iff_eventually_differentiableAt.mpr hdiff_nhds
  obtain ⟨r, hr_pos, hr_sub⟩ := hK_comp.exists_thickening_subset_open hU_open hKU
  let δ₀ : ℝ := min (r / 2) (1 / 10)
  have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (by norm_num)
  have hδ₀_lt : δ₀ < 1 / 5 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let K' : Set ℂ := {s : ℂ | s.re ∈ Set.Icc (1 - δ₀) 2 ∧ s.im ∈ Set.Icc (-4 : ℝ) 4}
  have hK'_sub : K' ⊆ U := by
    intro s hs
    refine hr_sub (Metric.mem_thickening_iff.mpr ?_)
    let s₀ : ℂ := ((max 1 s.re : ℝ) : ℂ) + Complex.I * (s.im : ℂ)
    have hs₀_K : s₀ ∈ K := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [s₀]
      · simp only [s₀, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self, add_zero]
        exact max_le (by norm_num) hs.1.2
      · simpa [s₀] using hs.2
    refine ⟨s₀, hs₀_K, ?_⟩
    rw [dist_eq_norm]
    have hsub : s - s₀ = ((s.re - max 1 s.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [s₀]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
    by_cases h1 : 1 ≤ s.re
    · rw [max_eq_right h1, sub_self, abs_zero]; exact hr_pos
    · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]
      have : δ₀ ≤ r / 2 := min_le_left _ _
      linarith [hs.1.1]
  have hK'_comp : IsCompact K' := by
    have hEq : K' = Complex.equivRealProdCLM.symm '' (Set.Icc (1 - δ₀) 2 ×ˢ Set.Icc (-4 : ℝ) 4) := by
      ext s; simp only [K', Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
      constructor
      · intro ⟨hre, him⟩; exact ⟨(s.re, s.im), ⟨hre, him⟩, by apply Complex.ext <;> simp⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨by simpa using ha, by simpa using hb⟩
    rw [hEq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hcont_K' : ContinuousOn (fun s => ‖F_ext s‖) K' :=
    fun s hs => ((hK'_sub hs).differentiableAt.continuousAt.norm).continuousWithinAt
  have hne_K' : K'.Nonempty := ⟨1, ⟨⟨by simp; linarith, by simp⟩, by simp⟩⟩
  obtain ⟨s_max, _, hs_max⟩ := hK'_comp.exists_isMaxOn hne_K' hcont_K'
  refine ⟨δ₀, ‖F_ext s_max‖ + 1, hδ₀_pos, hδ₀_lt, by positivity, fun s hre1 hre2 him => ?_⟩
  have hsK' : s ∈ K' := ⟨⟨hre1, hre2⟩, abs_le.mp him⟩
  have hle_max : ‖F_ext s‖ ≤ ‖F_ext s_max‖ := hs_max hsK'
  exact ⟨(hK'_sub hsK').differentiableAt, by linarith⟩

private lemma F_ext_rect_bound :
    ∃ (c_eff C_F : ℝ), 0 < c_eff ∧ c_eff < 1 / 10 ∧ 0 < C_F ∧
      ∀ T : ℝ, 4 ≤ T →
        let σ_T := 1 - c_eff / (Real.log (T + 4)) ^ 9
        (4 : ℝ) / 5 < σ_T ∧ σ_T < 1 ∧
        ∀ s : ℂ, σ_T ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
          DifferentiableAt ℂ F_ext s ∧ ‖F_ext s‖ ≤ C_F * (Real.log (T + 4)) ^ 14 := by
  obtain ⟨δ₀, C_box, hδ₀_pos, hδ₀_lt, hC_box_pos, hbox⟩ := F_ext_compact_box
  let c_eff : ℝ := min c_zfr (min (δ₀ / 2) (1 / 20))
  have hc_pos : 0 < c_eff := lt_min c_zfr_pos (lt_min (by linarith) (by norm_num))
  have hc_lt : c_eff < 1 / 10 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  let C_F : ℝ := max C_box (C_B * (10 : ℝ) ^ 36)
  have hCF_pos : 0 < C_F := lt_of_lt_of_le hC_box_pos (le_max_left _ _)
  refine ⟨c_eff, C_F, hc_pos, hc_lt, hCF_pos, fun T hT => ?_⟩
  intro σ_T
  have hLT : 1 < Real.log (T + 4) := one_lt_log_of_ge_five (by linarith)
  have hLT9 : 1 ≤ (Real.log (T + 4)) ^ 9 := one_le_pow₀ hLT.le
  have hLT14 : 1 ≤ (Real.log (T + 4)) ^ 14 := one_le_pow₀ hLT.le
  have hdiv_le : c_eff / (Real.log (T + 4)) ^ 9 ≤ c_eff := div_le_self hc_pos.le hLT9
  have hdiv_pos : 0 < c_eff / (Real.log (T + 4)) ^ 9 := div_pos hc_pos (pow_pos (by linarith) 9)
  refine ⟨by linarith, by linarith, fun s hre1 hre2 him => ?_⟩
  by_cases hsmall : |s.im| ≤ 4
  · have hδ_le : c_eff ≤ δ₀ := (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
    have hok := hbox s (by linarith) hre2 hsmall
    refine ⟨hok.1, ?_⟩
    calc ‖F_ext s‖ ≤ C_box := hok.2
      _ ≤ C_F := le_max_left _ _
      _ = C_F * 1 := (mul_one _).symm
      _ ≤ C_F * (Real.log (T + 4)) ^ 14 := mul_le_mul_of_nonneg_left hLT14 hCF_pos.le
  · push Not at hsmall
    have hLs : 1 < Real.log (|s.im| + 4) := one_lt_log_of_ge_five (by linarith)
    have hLs_le : Real.log (|s.im| + 4) ≤ Real.log (T + 4) :=
      Real.log_le_log (by linarith) (by linarith)
    have hre_zfr : 1 - c_zfr / (Real.log (|s.im| + 4)) ^ 9 ≤ s.re := by
      have hc1 : c_eff ≤ c_zfr := min_le_left _ _
      have hpow : (Real.log (|s.im| + 4)) ^ 9 ≤ (Real.log (T + 4)) ^ 9 :=
        pow_le_pow_left₀ (by linarith) hLs_le 9
      have hfrac : c_eff / (Real.log (T + 4)) ^ 9 ≤ c_zfr / (Real.log (|s.im| + 4)) ^ 9 :=
        div_le_div₀ c_zfr_pos.le hc1 (pow_pos (by linarith) 9) hpow
      linarith
    have hz_lo := norm_lower_in_zfr (f := riemannZeta) hsmall.le hre_zfr hre2
      (fun w hw => differentiableAt_riemannZeta (fun h => by rw [h] at hw; norm_num at hw))
      (fun w h1 h2 h3 => norm_deriv_riemannZeta_le h1 h2 h3)
      (fun x hx0 hx1 => norm_zeta_lower_of_gt_one hx0 hx1 hsmall.le)
    have hL_lo := norm_lower_in_zfr (f := DirichletCharacter.LFunction chi4C) hsmall.le hre_zfr hre2
      (fun w _ => DirichletCharacter.differentiableAt_LFunction chi4C w (Or.inr chi4C_ne_one))
      (fun w h1 h2 h3 => norm_deriv_Lchi4_le h1 h2 h3)
      (fun x hx0 hx1 => norm_Lchi4_lower_of_gt_one hx0 hx1 hsmall.le)
    have hz_ne : riemannZeta s ≠ 0 := by
      rw [← norm_pos_iff]; exact lt_of_lt_of_le (by positivity) hz_lo
    have hL_ne : DirichletCharacter.LFunction chi4C s ≠ 0 := by
      rw [← norm_pos_iff]; exact lt_of_lt_of_le (by positivity) hL_lo
    have hs1 : s ≠ 1 := fun h => by rw [h] at hsmall; norm_num at hsmall
    have hdiff_s : DifferentiableAt ℂ F_ext s := by
      have heq_f : F_ext =ᶠ[𝓝 s] fun u => B_fn u / (riemannZeta u * DirichletCharacter.LFunction chi4C u) :=
        Filter.Eventually.mono (isOpen_ne.mem_nhds hs1) fun u hu => by unfold F_ext; rw [if_neg hu]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ heq_f
      exact (B_fn_differentiableOn.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (4 : ℝ) / 5 < s.re by linarith))).div
        ((differentiableAt_riemannZeta hs1).mul (DirichletCharacter.differentiableAt_LFunction chi4C s (Or.inr chi4C_ne_one)))
        (mul_ne_zero hz_ne hL_ne)
    refine ⟨hdiff_s, ?_⟩
    unfold F_ext
    rw [if_neg hs1, norm_div, norm_mul]
    have hB : ‖B_fn s‖ ≤ C_B := norm_B_fn_le (by linarith)
    have hden_lo : (1 / (10 : ℝ) ^ 36) * (Real.log (|s.im| + 4)) ^ (-(14 : ℝ)) ≤
        ‖riemannZeta s‖ * ‖DirichletCharacter.LFunction chi4C s‖ := by
      have hmul := mul_le_mul hz_lo hL_lo (by positivity) (norm_nonneg _)
      have hrew : ((1 / 10 ^ 18 : ℝ) * (Real.log (|s.im| + 4)) ^ (-(7 : ℝ))) *
          ((1 / 10 ^ 18 : ℝ) * (Real.log (|s.im| + 4)) ^ (-(7 : ℝ))) =
          (1 / (10 : ℝ) ^ 36) * (Real.log (|s.im| + 4)) ^ (-(14 : ℝ)) := by
        have hadd : (Real.log (|s.im| + 4)) ^ (-(7 : ℝ)) * (Real.log (|s.im| + 4)) ^ (-(7 : ℝ)) =
            (Real.log (|s.im| + 4)) ^ (-(14 : ℝ)) := by
          rw [← Real.rpow_add (by linarith)]; congr 1; ring
        calc ((1 / 10 ^ 18 : ℝ) * (Real.log (|s.im| + 4)) ^ (-(7 : ℝ))) *
              ((1 / 10 ^ 18 : ℝ) * (Real.log (|s.im| + 4)) ^ (-(7 : ℝ)))
            = ((1 / 10 ^ 18 : ℝ) * (1 / 10 ^ 18 : ℝ)) *
              ((Real.log (|s.im| + 4)) ^ (-(7 : ℝ)) * (Real.log (|s.im| + 4)) ^ (-(7 : ℝ))) := by ring
          _ = (1 / (10 : ℝ) ^ 36) * (Real.log (|s.im| + 4)) ^ (-(14 : ℝ)) := by rw [hadd]; norm_num
      linarith
    have hinv : (‖riemannZeta s‖ * ‖DirichletCharacter.LFunction chi4C s‖)⁻¹ ≤
        (10 : ℝ) ^ 36 * (Real.log (|s.im| + 4)) ^ (14 : ℕ) := by
      rw [inv_le_comm₀ (mul_pos (norm_pos_iff.mpr hz_ne) (norm_pos_iff.mpr hL_ne)) (by positivity)]
      have hrew : ((10 : ℝ) ^ 36 * (Real.log (|s.im| + 4)) ^ (14 : ℕ))⁻¹ =
          (1 / (10 : ℝ) ^ 36) * (Real.log (|s.im| + 4)) ^ (-(14 : ℝ)) := by
        rw [mul_inv, one_div, Real.rpow_neg (by linarith), show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hrew]
      exact hden_lo
    rw [div_eq_mul_inv]
    calc ‖B_fn s‖ * (‖riemannZeta s‖ * ‖DirichletCharacter.LFunction chi4C s‖)⁻¹
        ≤ C_B * ((10 : ℝ) ^ 36 * (Real.log (|s.im| + 4)) ^ (14 : ℕ)) :=
          mul_le_mul hB hinv (by positivity) C_B_pos.le
      _ = (C_B * (10 : ℝ) ^ 36) * (Real.log (|s.im| + 4)) ^ 14 := by ring
      _ ≤ C_F * (Real.log (T + 4)) ^ 14 :=
          mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (by linarith) hLs_le 14) (by positivity) hCF_pos.le

/-
Section 4: Exact smoothed Perron kernel `(1 / (2 π)) ∫ y^(c + t*I) / ((c + t*I)(c + t*I + 1)) dt = max(0, 1 - 1/y)`.
-/

private lemma integrable_inv_sq_add {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => (a ^ 2 + t ^ 2)⁻¹) := by
  have h1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) := integrable_inv_one_add_sq
  have h2 : Integrable (fun t : ℝ => (a ^ 2)⁻¹ * (1 + (t / a) ^ 2)⁻¹) :=
    (h1.comp_div ha.ne').const_mul (a ^ 2)⁻¹
  refine h2.congr (Eventually.of_forall fun t => ?_)
  dsimp only
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  rw [div_pow]
  field_simp [ha2]

private lemma integral_div_sq_add {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ, a / (a ^ 2 + t ^ 2) = Real.pi := by
  have hrew : (fun t : ℝ => a / (a ^ 2 + t ^ 2)) = fun t : ℝ => a⁻¹ * (1 + (t / a) ^ 2)⁻¹ := by
    funext t
    have ha0 : a ≠ 0 := ha.ne'
    rw [div_pow]
    field_simp [ha0]
  rw [hrew, integral_const_mul, MeasureTheory.Measure.integral_comp_div (fun u : ℝ => (1 + u ^ 2)⁻¹) a,
      integral_univ_inv_one_add_sq, abs_of_pos ha, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

private lemma integral_inv_sq_add {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ, (a ^ 2 + t ^ 2)⁻¹ = Real.pi / a := by
  have h := integral_div_sq_add ha
  have hrew : (fun t : ℝ => a / (a ^ 2 + t ^ 2)) = fun t : ℝ => a * (a ^ 2 + t ^ 2)⁻¹ := by
    funext t; rw [div_eq_mul_inv]
  rw [hrew, integral_const_mul] at h
  rw [eq_div_iff ha.ne', mul_comm]
  exact h

private lemma integral_inv_add_I_sub_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t : ℝ, ((1 : ℂ) / ((a : ℂ) + (t : ℂ) * Complex.I) -
      (1 : ℂ) / (-(b : ℂ) + (t : ℂ) * Complex.I)) = 2 * (Real.pi : ℂ) := by
  have hdecomp : ∀ t : ℝ,
      (1 : ℂ) / ((a : ℂ) + (t : ℂ) * Complex.I) - (1 : ℂ) / (-(b : ℂ) + (t : ℂ) * Complex.I) =
      ((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) + ((b / (b ^ 2 + t ^ 2) : ℝ) : ℂ) +
      Complex.I * (((t * (a ^ 2 - b ^ 2) / ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2)) : ℝ) : ℂ)) := by
    intro t
    have ha2 : (a : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
      have h : a ^ 2 + t ^ 2 ≠ 0 := by positivity
      exact_mod_cast h
    have hb2 : (b : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
      have h : b ^ 2 + t ^ 2 ≠ 0 := by positivity
      exact_mod_cast h
    have h1 : ((a : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h2 : (-(b : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hI2 : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
    have h1eq : (1 : ℂ) / ((a : ℂ) + (t : ℂ) * Complex.I) =
        ((a : ℂ) - (t : ℂ) * Complex.I) / ((a : ℂ) ^ 2 + (t : ℂ) ^ 2) := by
      rw [div_eq_div_iff h1 ha2]
      linear_combination (t : ℂ) ^ 2 * hI2
    have h2eq : (1 : ℂ) / (-(b : ℂ) + (t : ℂ) * Complex.I) =
        (-(b : ℂ) - (t : ℂ) * Complex.I) / ((b : ℂ) ^ 2 + (t : ℂ) ^ 2) := by
      rw [div_eq_div_iff h2 hb2]
      linear_combination (t : ℂ) ^ 2 * hI2
    rw [h1eq, h2eq]
    push_cast
    field_simp [ha2, hb2]
    ring
  simp_rw [hdecomp]
  have hint_a : Integrable (fun t : ℝ => ((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ)) := by
    have h := (integrable_inv_sq_add ha).const_mul a
    have h' : Integrable (fun t : ℝ => a / (a ^ 2 + t ^ 2)) := by
      simpa [div_eq_mul_inv] using h
    exact Complex.ofRealCLM.integrable_comp h'
  have hint_b : Integrable (fun t : ℝ => ((b / (b ^ 2 + t ^ 2) : ℝ) : ℂ)) := by
    have h := (integrable_inv_sq_add hb).const_mul b
    have h' : Integrable (fun t : ℝ => b / (b ^ 2 + t ^ 2)) := by
      simpa [div_eq_mul_inv] using h
    exact Complex.ofRealCLM.integrable_comp h'
  have hint_odd_real : Integrable (fun t : ℝ => t * (a ^ 2 - b ^ 2) / ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2))) := by
    have hmaj : Integrable (fun t : ℝ => (|a ^ 2 - b ^ 2| / (2 * b)) * (a ^ 2 + t ^ 2)⁻¹) :=
      (integrable_inv_sq_add ha).const_mul _
    have hcont : Continuous (fun t : ℝ => t * (a ^ 2 - b ^ 2) / ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2))) :=
      Continuous.div (by fun_prop) (by fun_prop) fun t => ne_of_gt (by positivity : 0 < (a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2))
    refine hmaj.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (show 0 < (a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2) by positivity)]
    have htb : |t| / (b ^ 2 + t ^ 2) ≤ 1 / (2 * b) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : 0 ≤ (b - |t|) ^ 2 := sq_nonneg _
      have habs2 : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith
    have hrew : |t| * |a ^ 2 - b ^ 2| / ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2)) =
        (|t| / (b ^ 2 + t ^ 2)) * |a ^ 2 - b ^ 2| * (a ^ 2 + t ^ 2)⁻¹ := by
      rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    rw [hrew]
    have hnn : 0 ≤ |a ^ 2 - b ^ 2| * (a ^ 2 + t ^ 2)⁻¹ := by positivity
    calc (|t| / (b ^ 2 + t ^ 2)) * |a ^ 2 - b ^ 2| * (a ^ 2 + t ^ 2)⁻¹
        = (|t| / (b ^ 2 + t ^ 2)) * (|a ^ 2 - b ^ 2| * (a ^ 2 + t ^ 2)⁻¹) := by ring
      _ ≤ (1 / (2 * b)) * (|a ^ 2 - b ^ 2| * (a ^ 2 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_right htb hnn
      _ = |a ^ 2 - b ^ 2| / (2 * b) * (a ^ 2 + t ^ 2)⁻¹ := by ring
  have hodd_zero : ∫ t : ℝ, t * (a ^ 2 - b ^ 2) / ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2)) = 0 := by
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding (fun t : ℝ => t * (a ^ 2 - b ^ 2) / ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2)))
    have hneg' : (∫ t : ℝ, (-t) * (a ^ 2 - b ^ 2) / ((a ^ 2 + (-t) ^ 2) * (b ^ 2 + (-t) ^ 2))) =
        ∫ t : ℝ, t * (a ^ 2 - b ^ 2) / ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2)) := hneg
    have hfun : (fun t : ℝ => (-t) * (a ^ 2 - b ^ 2) / ((a ^ 2 + (-t) ^ 2) * (b ^ 2 + (-t) ^ 2))) =
        fun t : ℝ => -(t * (a ^ 2 - b ^ 2) / ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2))) := by
      funext t; ring
    rw [hfun, integral_neg] at hneg'
    linarith
  have hint_a_real : Integrable (fun t : ℝ => a / (a ^ 2 + t ^ 2)) := by
    simpa [div_eq_mul_inv] using (integrable_inv_sq_add ha).const_mul a
  have hint_b_real : Integrable (fun t : ℝ => b / (b ^ 2 + t ^ 2)) := by
    simpa [div_eq_mul_inv] using (integrable_inv_sq_add hb).const_mul b
  have hint_ab : Integrable (fun t : ℝ => ((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) + ((b / (b ^ 2 + t ^ 2) : ℝ) : ℂ)) :=
    hint_a.add hint_b
  have hint_odd : Integrable (fun t : ℝ => Complex.I * ((t * (a ^ 2 - b ^ 2) / ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2)) : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.integrable_comp hint_odd_real).const_mul Complex.I
  have hIa : (∫ t : ℝ, ((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ)) = ((∫ t : ℝ, a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint_a_real
  have hIb : (∫ t : ℝ, ((b / (b ^ 2 + t ^ 2) : ℝ) : ℂ)) = ((∫ t : ℝ, b / (b ^ 2 + t ^ 2) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint_b_real
  have hIo : (∫ t : ℝ, ((t * (a ^ 2 - b ^ 2) / ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2)) : ℝ) : ℂ)) =
      ((∫ t : ℝ, t * (a ^ 2 - b ^ 2) / ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2)) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint_odd_real
  rw [integral_add hint_ab hint_odd, integral_add hint_a hint_b,
      integral_const_mul, hIa, hIb, hIo,
      integral_div_sq_add ha, integral_div_sq_add hb, hodd_zero]
  simp
  ring

private lemma tendsto_intervalIntegral_univ {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (fun U : ℝ => ∫ t in (-U)..U, f t) atTop (𝓝 (∫ t : ℝ, f t)) :=
  intervalIntegral_tendsto_integral hf tendsto_neg_atTop_atBot tendsto_id

private lemma perron_g_norm_and_int {y : ℝ} (hy : 0 < y) (σ : ℝ) (hσ0 : σ ≠ 0) (hσ1 : σ ≠ -1) :
    (∀ t : ℝ, ‖(y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) /
        (((σ : ℂ) + (t : ℂ) * Complex.I) * ((σ : ℂ) + (t : ℂ) * Complex.I + 1))‖ ≤
        y ^ σ / (Real.sqrt (σ ^ 2 + t ^ 2) * Real.sqrt ((σ + 1) ^ 2 + t ^ 2))) ∧
    Integrable (fun t : ℝ => (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) /
        (((σ : ℂ) + (t : ℂ) * Complex.I) * ((σ : ℂ) + (t : ℂ) * Complex.I + 1))) := by
  have hnorm : ∀ t : ℝ, ‖(y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) /
      (((σ : ℂ) + (t : ℂ) * Complex.I) * ((σ : ℂ) + (t : ℂ) * Complex.I + 1))‖ ≤
      y ^ σ / (Real.sqrt (σ ^ 2 + t ^ 2) * Real.sqrt ((σ + 1) ^ 2 + t ^ 2)) := by
    intro t
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
    rw [hre]
    have h1 : ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ = Real.sqrt (σ ^ 2 + t ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
    have h2 : ‖(σ : ℂ) + (t : ℂ) * Complex.I + 1‖ = Real.sqrt ((σ + 1) ^ 2 + t ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
    rw [h1, h2]
  refine ⟨hnorm, ?_⟩
  let a : ℝ := min |σ| |σ + 1|
  have ha : 0 < a := lt_min (abs_pos.mpr hσ0) (abs_pos.mpr (by intro h; apply hσ1; linarith))
  refine ((integrable_inv_sq_add ha).const_mul (y ^ σ)).mono' ?_ (Eventually.of_forall fun t => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    have hne0 : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun t h =>
      hσ0 (by simpa using congrArg Complex.re h)
    have hne1 : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I + 1 ≠ 0 := fun t h =>
      hσ1 (by have := congrArg Complex.re h; simp at this; linarith)
    have hc1 : Continuous (fun t : ℝ => (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
    exact hc1.div ((by fun_prop : Continuous fun t : ℝ => ((σ : ℂ) + (t : ℂ) * Complex.I) *
      ((σ : ℂ) + (t : ℂ) * Complex.I + 1))) (fun t => mul_ne_zero (hne0 t) (hne1 t))
  · have hb := hnorm t
    have ha1 : a ^ 2 ≤ σ ^ 2 := by
      rw [← sq_abs σ]; exact pow_le_pow_left₀ ha.le (min_le_left _ _) 2
    have ha2 : a ^ 2 ≤ (σ + 1) ^ 2 := by
      rw [← sq_abs (σ + 1)]; exact pow_le_pow_left₀ ha.le (min_le_right _ _) 2
    have hden : a ^ 2 + t ^ 2 ≤ Real.sqrt (σ ^ 2 + t ^ 2) * Real.sqrt ((σ + 1) ^ 2 + t ^ 2) := by
      have h1 : Real.sqrt (a ^ 2 + t ^ 2) ≤ Real.sqrt (σ ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (by linarith)
      have h2 : Real.sqrt (a ^ 2 + t ^ 2) ≤ Real.sqrt ((σ + 1) ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (by linarith)
      have hsq := Real.mul_self_sqrt (show 0 ≤ a ^ 2 + t ^ 2 by positivity)
      calc a ^ 2 + t ^ 2 = Real.sqrt (a ^ 2 + t ^ 2) * Real.sqrt (a ^ 2 + t ^ 2) := hsq.symm
        _ ≤ Real.sqrt (σ ^ 2 + t ^ 2) * Real.sqrt ((σ + 1) ^ 2 + t ^ 2) :=
            mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc ‖(y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) /
            (((σ : ℂ) + (t : ℂ) * Complex.I) * ((σ : ℂ) + (t : ℂ) * Complex.I + 1))‖
        ≤ y ^ σ / (Real.sqrt (σ ^ 2 + t ^ 2) * Real.sqrt ((σ + 1) ^ 2 + t ^ 2)) := hb
      _ ≤ y ^ σ / (a ^ 2 + t ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = y ^ σ * (a ^ 2 + t ^ 2)⁻¹ := div_eq_mul_inv _ _

private lemma perron_kernel_le_one {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (hy1 : y ≤ 1) :
    ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
      (((c : ℂ) + (t : ℂ) * Complex.I) * ((c : ℂ) + (t : ℂ) * Complex.I + 1)) = 0 := by
  let g : ℂ → ℂ := fun s => (y : ℂ) ^ s / (s * (s + 1))
  have hshift : ∀ R : ℝ, c < R →
      ∫ t : ℝ, g ((c : ℂ) + (t : ℂ) * Complex.I) = ∫ t : ℝ, g ((R : ℂ) + (t : ℂ) * Complex.I) := by
    intro R hR
    have hrect : ∀ U : ℝ, 1 ≤ U →
        (∫ x in c..R, g ((x : ℂ) + (-U : ℝ) * Complex.I)) -
        (∫ x in c..R, g ((x : ℂ) + (U : ℝ) * Complex.I)) +
        Complex.I * (∫ t in (-U)..U, g ((R : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-U)..U, g ((c : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
      intro U _
      let z : ℂ := (c : ℂ) + (-U : ℝ) * Complex.I
      let w : ℂ := (R : ℂ) + (U : ℝ) * Complex.I
      have hdiff : DifferentiableOn ℂ g (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
        intro s hs
        have hs_re : c ≤ s.re := by
          have hz : z.re = c := by simp [z]
          have hw : w.re = R := by simp [w]
          rw [hz, hw, Set.uIcc_of_le hR.le] at hs
          exact hs.1.1
        have hs0 : s ≠ 0 := fun h => by rw [h] at hs_re; simp at hs_re; linarith
        have hs1 : s + 1 ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        have h1 : DifferentiableAt ℂ (fun s : ℂ => (y : ℂ) ^ s) s :=
          DifferentiableAt.const_cpow (differentiableAt_id (x := s)) (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
        have h2 : DifferentiableAt ℂ (fun s : ℂ => s * (s + 1)) s :=
          (differentiableAt_id (x := s)).mul ((differentiableAt_id (x := s)).add (differentiableAt_const 1))
        exact (h1.div h2 (mul_ne_zero hs0 hs1)).differentiableWithinAt
      have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z w hdiff
      simpa [z, w, smul_eq_mul] using hzero
    have hhoriz_zero : ∀ (sgn : ℝ), |sgn| = 1 →
        Tendsto (fun U : ℝ => ∫ x in c..R, g ((x : ℂ) + (sgn * U : ℝ) * Complex.I)) atTop (𝓝 0) := by
      intro sgn hsgn
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' (a := fun U : ℝ => (y ^ c / U ^ 2) * (R - c)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with U hU
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have hsgn2 : sgn ^ 2 = 1 := by rw [← sq_abs sgn, hsgn]; norm_num
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := R) (C := y ^ c / U ^ 2)
          (f := fun x : ℝ => g ((x : ℂ) + (sgn * U : ℝ) * Complex.I)) fun x hx => by
            rw [Set.uIoc_of_le hR.le] at hx
            have hxpos : 0 < x := lt_trans hc hx.1
            have h1 := (perron_g_norm_and_int hy x hxpos.ne' (by linarith)).1 (sgn * U)
            have hyx : y ^ x ≤ y ^ c := Real.rpow_le_rpow_of_exponent_ge hy hy1 hx.1.le
            have hU2 : (sgn * U) ^ 2 = U ^ 2 := by rw [mul_pow, hsgn2, one_mul]
            have hden : U ^ 2 ≤ Real.sqrt (x ^ 2 + (sgn * U) ^ 2) * Real.sqrt ((x + 1) ^ 2 + (sgn * U) ^ 2) := by
              have ha : U ≤ Real.sqrt (x ^ 2 + (sgn * U) ^ 2) := by
                rw [Real.le_sqrt (by linarith) (by positivity), hU2]; nlinarith
              have hb : U ≤ Real.sqrt ((x + 1) ^ 2 + (sgn * U) ^ 2) := by
                rw [Real.le_sqrt (by linarith) (by positivity), hU2]; nlinarith
              nlinarith
            calc ‖g ((x : ℂ) + (sgn * U : ℝ) * Complex.I)‖
                ≤ y ^ x / (Real.sqrt (x ^ 2 + (sgn * U) ^ 2) * Real.sqrt ((x + 1) ^ 2 + (sgn * U) ^ 2)) := h1
              _ ≤ y ^ c / U ^ 2 := div_le_div₀ (by positivity) hyx (by positivity) hden
        rw [abs_of_pos (by linarith)] at hbd
        exact hbd
      · have ht : Tendsto (fun U : ℝ => (y ^ c * (R - c)) * (U ^ (2 : ℕ))⁻¹) atTop (𝓝 ((y ^ c * (R - c)) * 0)) :=
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul _
        simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using ht
    have htop_zero : Tendsto (fun U : ℝ => ∫ x in c..R, g ((x : ℂ) + (U : ℝ) * Complex.I)) atTop (𝓝 0) := by
      simpa [one_mul] using hhoriz_zero 1 (by norm_num)
    have hbot_zero : Tendsto (fun U : ℝ => ∫ x in c..R, g ((x : ℂ) + (-U : ℝ) * Complex.I)) atTop (𝓝 0) := by
      simpa [neg_one_mul] using hhoriz_zero (-1) (by norm_num)
    have hlim := ((hbot_zero.sub htop_zero).add
      ((tendsto_intervalIntegral_univ (perron_g_norm_and_int hy R (by linarith) (by linarith)).2).const_mul Complex.I)).sub
      ((tendsto_intervalIntegral_univ (perron_g_norm_and_int hy c hc.ne' (by linarith)).2).const_mul Complex.I)
    have hzero_lim : Tendsto (fun U : ℝ =>
        (∫ x in c..R, g ((x : ℂ) + (-U : ℝ) * Complex.I)) -
        (∫ x in c..R, g ((x : ℂ) + (U : ℝ) * Complex.I)) +
        Complex.I * (∫ t in (-U)..U, g ((R : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-U)..U, g ((c : ℂ) + (t : ℂ) * Complex.I))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with U hU; exact (hrect U hU).symm)
    have heq0 := tendsto_nhds_unique hlim hzero_lim
    simp only [sub_zero, zero_add] at heq0
    have hI : Complex.I * (∫ t : ℝ, g ((R : ℂ) + (t : ℂ) * Complex.I)) =
        Complex.I * (∫ t : ℝ, g ((c : ℂ) + (t : ℂ) * Complex.I)) := sub_eq_zero.mp heq0
    exact (mul_left_cancel₀ Complex.I_ne_zero hI).symm
  have hR_zero : Tendsto (fun R : ℝ => ∫ t : ℝ, g ((R : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun R : ℝ => Real.pi / R) ?_ ?_
    · filter_upwards [eventually_ge_atTop (max 1 (c + 1))] with R hR
      have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
      have hRc : c < R := by linarith [le_max_right (1 : ℝ) (c + 1)]
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hyR : y ^ R ≤ 1 := Real.rpow_le_one hy.le hy1 (by linarith)
      calc ‖∫ t : ℝ, g ((R : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ ∫ t : ℝ, ‖g ((R : ℂ) + (t : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, (R ^ 2 + t ^ 2)⁻¹ := by
            refine integral_mono (perron_g_norm_and_int hy R (by linarith) (by linarith)).2.norm
              (integrable_inv_sq_add (by linarith)) fun t => ?_
            have h1 := (perron_g_norm_and_int hy R (by linarith) (by linarith)).1 t
            have hden : R ^ 2 + t ^ 2 ≤ Real.sqrt (R ^ 2 + t ^ 2) * Real.sqrt ((R + 1) ^ 2 + t ^ 2) := by
              have h2 : Real.sqrt (R ^ 2 + t ^ 2) ≤ Real.sqrt ((R + 1) ^ 2 + t ^ 2) :=
                Real.sqrt_le_sqrt (by nlinarith)
              have hsq := Real.mul_self_sqrt (show 0 ≤ R ^ 2 + t ^ 2 by positivity)
              calc R ^ 2 + t ^ 2 = Real.sqrt (R ^ 2 + t ^ 2) * Real.sqrt (R ^ 2 + t ^ 2) := hsq.symm
                _ ≤ Real.sqrt (R ^ 2 + t ^ 2) * Real.sqrt ((R + 1) ^ 2 + t ^ 2) :=
                    mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
            calc ‖g ((R : ℂ) + (t : ℂ) * Complex.I)‖
                ≤ y ^ R / (Real.sqrt (R ^ 2 + t ^ 2) * Real.sqrt ((R + 1) ^ 2 + t ^ 2)) := h1
              _ ≤ 1 / (R ^ 2 + t ^ 2) := div_le_div₀ zero_le_one hyR (by positivity) hden
              _ = (R ^ 2 + t ^ 2)⁻¹ := one_div _
        _ = Real.pi / R := integral_inv_sq_add (by linarith)
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul Real.pi)
  have hconst : Tendsto (fun _ : ℝ => ∫ t : ℝ, g ((c : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 0) :=
    hR_zero.congr' (by filter_upwards [eventually_gt_atTop c] with R hR; exact (hshift R hR).symm)
  exact tendsto_nhds_unique tendsto_const_nhds hconst

private noncomputable def perronH (c y : ℝ) (s : ℂ) : ℂ :=
  let p : ℂ := ((c + 1 : ℝ) : ℂ)
  if s = 0 then (Real.log y : ℂ) - 1 + 1 / (-p) + (y : ℂ)⁻¹ * (1 - 1 / (-p))
  else if s = -1 then -((y : ℂ)⁻¹ * (Real.log y : ℂ)) - (y : ℂ)⁻¹ - (-1 - 1 / (-1 - p)) + (y : ℂ)⁻¹ * (-1 / (-1 - p))
  else (y : ℂ) ^ s / (s * (s + 1)) - (1 / s - 1 / (s - p)) + (y : ℂ)⁻¹ * (1 / (s + 1) - 1 / (s - p))

private lemma perronH_eq {c y : ℝ} {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ -1) :
    perronH c y s = (y : ℂ) ^ s / (s * (s + 1)) - (1 / s - 1 / (s - ((c + 1 : ℝ) : ℂ))) +
      (y : ℂ)⁻¹ * (1 / (s + 1) - 1 / (s - ((c + 1 : ℝ) : ℂ))) := by
  simp only [perronH, if_neg h0, if_neg h1]

private lemma perronH_diff_off {c y : ℝ} (hy : 0 < y) {s : ℂ}
    (hs : s.re < c + 1) (h0 : s ≠ 0) (h1 : s ≠ -1) :
    DifferentiableAt ℂ (perronH c y) s := by
  let p : ℂ := ((c + 1 : ℝ) : ℂ)
  have hsp : s ≠ p := fun h => by rw [h] at hs; simp [p] at hs
  have hev : perronH c y =ᶠ[𝓝 s] fun w =>
      (y : ℂ) ^ w / (w * (w + 1)) - (1 / w - 1 / (w - p)) + (y : ℂ)⁻¹ * (1 / (w + 1) - 1 / (w - p)) := by
    filter_upwards [isOpen_ne.mem_nhds h0, isOpen_ne.mem_nhds h1] with w hw0 hw1
    exact perronH_eq hw0 hw1
  have hs1' : s + 1 ≠ 0 := fun h => h1 (eq_neg_of_add_eq_zero_left h)
  have hsp' : s - p ≠ 0 := sub_ne_zero.mpr hsp
  have hdg : DifferentiableAt ℂ (fun w : ℂ => (y : ℂ) ^ w / (w * (w + 1))) s :=
    (DifferentiableAt.const_cpow (differentiableAt_id (x := s)) (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).div
      ((differentiableAt_id (x := s)).mul ((differentiableAt_id (x := s)).add (differentiableAt_const 1)))
      (mul_ne_zero h0 hs1')
  have hdr0 : DifferentiableAt ℂ (fun w : ℂ => (1 : ℂ) / w - (1 : ℂ) / (w - p)) s :=
    ((differentiableAt_const (1 : ℂ)).div (differentiableAt_id (x := s)) h0).sub
      ((differentiableAt_const (1 : ℂ)).div ((differentiableAt_id (x := s)).sub (differentiableAt_const p)) hsp')
  have hdr1 : DifferentiableAt ℂ (fun w : ℂ => (1 : ℂ) / (w + 1) - (1 : ℂ) / (w - p)) s :=
    ((differentiableAt_const (1 : ℂ)).div ((differentiableAt_id (x := s)).add (differentiableAt_const 1)) hs1').sub
      ((differentiableAt_const (1 : ℂ)).div ((differentiableAt_id (x := s)).sub (differentiableAt_const p)) hsp')
  exact ((hdg.sub hdr0).add (hdr1.const_mul (y : ℂ)⁻¹)).congr_of_eventuallyEq hev

private lemma perronH_contOn {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    ContinuousOn (perronH c y) {s : ℂ | s.re < c + 1} := by
  let p : ℂ := ((c + 1 : ℝ) : ℂ)
  intro s hs
  by_cases h0 : s = 0
  · subst h0
    have hlim : Tendsto (perronH c y) (𝓝[≠] (0 : ℂ)) (𝓝 (perronH c y 0)) := by
      have hne1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ -1 :=
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ -1))
      have hev : perronH c y =ᶠ[𝓝[≠] (0 : ℂ)] fun w =>
          (((y : ℂ) ^ w - 1) / w) * (1 / (w + 1)) - 1 / (w + 1) + 1 / (w - p) +
          (y : ℂ)⁻¹ * (1 / (w + 1) - 1 / (w - p)) := by
        filter_upwards [hne1, self_mem_nhdsWithin] with w hw1 hw0
        have hw0' : w ≠ 0 := hw0
        have hw1' : w + 1 ≠ 0 := fun h => hw1 (eq_neg_of_add_eq_zero_left h)
        rw [perronH_eq hw0' hw1]
        field_simp [hw0', hw1']
        ring
      rw [tendsto_congr' hev]
      have hderiv0 : HasDerivAt (fun w : ℂ => (y : ℂ) ^ w) ((Real.log y : ℂ)) 0 := by
        have h := HasDerivAt.const_cpow (hasDerivAt_id (0 : ℂ)) (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
        simp only [id_eq] at h
        rw [Complex.cpow_zero, ← Complex.ofReal_log hy.le] at h
        simpa using h
      have hslope : Tendsto (fun w : ℂ => ((y : ℂ) ^ w - 1) / w) (𝓝[≠] (0 : ℂ)) (𝓝 (Real.log y : ℂ)) := by
        have h := hderiv0.tendsto_slope_zero
        refine h.congr' (eventually_nhdsWithin_of_forall fun w _ => ?_)
        simp [smul_eq_mul, div_eq_inv_mul]
      have ht1 : Tendsto (fun w : ℂ => (1 : ℂ) / (w + 1)) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
        have hc' : ContinuousAt (fun w : ℂ => (1 : ℂ) / (w + 1)) 0 :=
          continuousAt_const.div (continuousAt_id.add continuousAt_const) (by norm_num)
        simpa using hc'.tendsto.mono_left nhdsWithin_le_nhds
      have hp0 : (0 : ℂ) - p ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp [p] at this; linarith
      have ht2 : Tendsto (fun w : ℂ => (1 : ℂ) / (w - p)) (𝓝[≠] (0 : ℂ)) (𝓝 (1 / (-p))) := by
        have hc' : ContinuousAt (fun w : ℂ => (1 : ℂ) / (w - p)) 0 :=
          continuousAt_const.div (continuousAt_id.sub continuousAt_const) hp0
        simpa using hc'.tendsto.mono_left nhdsWithin_le_nhds
      have ht3 : Tendsto (fun w : ℂ => (y : ℂ)⁻¹ * (1 / (w + 1) - 1 / (w - p))) (𝓝[≠] (0 : ℂ))
          (𝓝 ((y : ℂ)⁻¹ * (1 - 1 / (-p)))) := (ht1.sub ht2).const_mul _
      have hall := (((hslope.mul ht1).sub ht1).add ht2).add ht3
      have hval : ((Real.log y : ℂ) * 1 - 1 + 1 / -p + (y : ℂ)⁻¹ * (1 - 1 / -p)) = perronH c y 0 := by
        dsimp only [perronH]; rw [if_pos rfl]; ring
      rwa [hval] at hall
    exact (continuousAt_iff_punctured_nhds.mpr hlim).continuousWithinAt
  · by_cases h1 : s = -1
    · subst h1
      have hlim : Tendsto (perronH c y) (𝓝[≠] (-1 : ℂ)) (𝓝 (perronH c y (-1))) := by
        have hne0 : ∀ᶠ w in 𝓝[≠] (-1 : ℂ), w ≠ 0 :=
          nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-1 : ℂ) ≠ 0))
        have hev : perronH c y =ᶠ[𝓝[≠] (-1 : ℂ)] fun w =>
            (((y : ℂ) ^ w - (y : ℂ)⁻¹) / (w + 1)) * (1 / w) + (y : ℂ)⁻¹ * (1 / w) -
            (1 / w - 1 / (w - p)) - (y : ℂ)⁻¹ * (1 / (w - p)) := by
          filter_upwards [hne0, self_mem_nhdsWithin] with w hw0 hw1
          have hw1' : w + 1 ≠ 0 := fun h => hw1 (eq_neg_of_add_eq_zero_left h)
          rw [perronH_eq hw0 hw1]
          field_simp [hw0, hw1', Complex.ofReal_ne_zero.mpr hy.ne']
          ring
        rw [tendsto_congr' hev]
        have hderiv1 : HasDerivAt (fun w : ℂ => (y : ℂ) ^ w) ((y : ℂ)⁻¹ * (Real.log y : ℂ)) (-1) := by
          have h := HasDerivAt.const_cpow (hasDerivAt_id (-1 : ℂ)) (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
          simp only [id_eq] at h
          rw [Complex.cpow_neg_one, ← Complex.ofReal_log hy.le] at h
          simpa using h
        have hslope : Tendsto (fun w : ℂ => ((y : ℂ) ^ w - (y : ℂ)⁻¹) / (w + 1)) (𝓝[≠] (-1 : ℂ))
            (𝓝 ((y : ℂ)⁻¹ * (Real.log y : ℂ))) := by
          have h := hderiv1.tendsto_slope
          refine h.congr' (eventually_nhdsWithin_of_forall fun w _ => ?_)
          simp [slope_def_field, sub_neg_eq_add, Complex.cpow_neg_one]
        have ht1 : Tendsto (fun w : ℂ => (1 : ℂ) / w) (𝓝[≠] (-1 : ℂ)) (𝓝 (-1)) := by
          have hc' : ContinuousAt (fun w : ℂ => (1 : ℂ) / w) (-1) :=
            continuousAt_const.div continuousAt_id (by norm_num)
          simpa using hc'.tendsto.mono_left nhdsWithin_le_nhds
        have hp1 : (-1 : ℂ) - p ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp [p] at this; linarith
        have ht2 : Tendsto (fun w : ℂ => (1 : ℂ) / w - (1 : ℂ) / (w - p)) (𝓝[≠] (-1 : ℂ))
            (𝓝 (-1 - 1 / (-1 - p))) := by
          have hc' : ContinuousAt (fun w : ℂ => (1 : ℂ) / (w - p)) (-1) :=
            continuousAt_const.div (continuousAt_id.sub continuousAt_const) hp1
          exact ht1.sub (hc'.tendsto.mono_left nhdsWithin_le_nhds)
        have ht3 : Tendsto (fun w : ℂ => (y : ℂ)⁻¹ * (1 / (w - p))) (𝓝[≠] (-1 : ℂ))
            (𝓝 ((y : ℂ)⁻¹ * (1 / (-1 - p)))) := by
          have hc' : ContinuousAt (fun w : ℂ => (y : ℂ)⁻¹ * (1 / (w - p))) (-1) :=
            continuousAt_const.mul (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hp1)
          simpa using hc'.tendsto.mono_left nhdsWithin_le_nhds
        have hall := (((hslope.mul ht1).add (ht1.const_mul (y : ℂ)⁻¹)).sub ht2).sub ht3
        have hval : ((y : ℂ)⁻¹ * (Real.log y : ℂ)) * (-1) + (y : ℂ)⁻¹ * (-1) - (-1 - 1 / (-1 - p)) -
            (y : ℂ)⁻¹ * (1 / (-1 - p)) = perronH c y (-1) := by
          dsimp only [perronH]; rw [if_neg (by norm_num : (-1 : ℂ) ≠ 0), if_pos rfl]; ring
        rwa [hval] at hall
      exact (continuousAt_iff_punctured_nhds.mpr hlim).continuousWithinAt
    · exact (perronH_diff_off hy hs h0 h1).continuousAt.continuousWithinAt

private lemma perron_r_int_line {c : ℝ} (σ : ℝ) (h0 : σ ≠ 0) (h1 : σ ≠ -1) (hp_ne : σ ≠ c + 1) :
    Integrable (fun t : ℝ => (1 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I) -
      (1 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - ((c + 1 : ℝ) : ℂ))) ∧
    Integrable (fun t : ℝ => (1 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I + 1) -
      (1 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - ((c + 1 : ℝ) : ℂ))) := by
  let p : ℂ := ((c + 1 : ℝ) : ℂ)
  let a : ℝ := min (min |σ| |σ + 1|) |σ - (c + 1)|
  have ha : 0 < a := lt_min (lt_min (abs_pos.mpr h0) (abs_pos.mpr (by intro h; apply h1; linarith)))
    (abs_pos.mpr (sub_ne_zero.mpr hp_ne))
  have hne0 : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun t h => h0 (by simpa using congrArg Complex.re h)
  have hne1 : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I ≠ -1 := fun t h => h1 (by simpa using congrArg Complex.re h)
  have hnep : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I ≠ p := fun t h => hp_ne (by simpa [p] using congrArg Complex.re h)
  have hnorm_p : ∀ t : ℝ, Real.sqrt (a ^ 2 + t ^ 2) ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I - p‖ := by
    intro t
    rw [Complex.norm_def, Complex.normSq_apply]
    have hre : ((σ : ℂ) + (t : ℂ) * Complex.I - p).re = σ - (c + 1) := by simp [p]
    have him : ((σ : ℂ) + (t : ℂ) * Complex.I - p).im = t := by simp [p]
    rw [hre, him]
    refine Real.sqrt_le_sqrt ?_
    have ha2 : a ≤ |σ - (c + 1)| := min_le_right _ _
    have : a ^ 2 ≤ (σ - (c + 1)) ^ 2 := by rw [← sq_abs (σ - (c + 1))]; exact pow_le_pow_left₀ ha.le ha2 2
    nlinarith
  constructor
  · refine ((integrable_inv_sq_add ha).const_mul ‖p‖).mono' ?_ (Eventually.of_forall fun t => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      exact (continuous_const.div (by fun_prop) hne0).sub
        (continuous_const.div (by fun_prop) fun t => sub_ne_zero.mpr (hnep t))
    · have hsimp : (1 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I) - (1 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - p) =
          -p / (((σ : ℂ) + (t : ℂ) * Complex.I) * ((σ : ℂ) + (t : ℂ) * Complex.I - p)) := by
        field_simp [hne0 t, sub_ne_zero.mpr (hnep t)]; ring
      rw [hsimp, norm_div, norm_neg, norm_mul]
      have h1' : Real.sqrt (a ^ 2 + t ^ 2) ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
        rw [Complex.norm_def, Complex.normSq_apply]
        have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
        have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
        rw [hre, him]
        refine Real.sqrt_le_sqrt ?_
        have ha1 : a ≤ |σ| := (min_le_left _ _).trans (min_le_left _ _)
        have : a ^ 2 ≤ σ ^ 2 := by rw [← sq_abs σ]; exact pow_le_pow_left₀ ha.le ha1 2
        nlinarith
      have hden : a ^ 2 + t ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ * ‖(σ : ℂ) + (t : ℂ) * Complex.I - p‖ := by
        calc a ^ 2 + t ^ 2 = Real.sqrt (a ^ 2 + t ^ 2) * Real.sqrt (a ^ 2 + t ^ 2) := (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ _ := mul_le_mul h1' (hnorm_p t) (Real.sqrt_nonneg _) (norm_nonneg _)
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
  · refine ((integrable_inv_sq_add ha).const_mul ‖p + 1‖).mono' ?_ (Eventually.of_forall fun t => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      exact (continuous_const.div (by fun_prop) fun t h => hne1 t (eq_neg_of_add_eq_zero_left h)).sub
        (continuous_const.div (by fun_prop) fun t => sub_ne_zero.mpr (hnep t))
    · have hs1 : (σ : ℂ) + (t : ℂ) * Complex.I + 1 ≠ 0 := fun h => hne1 t (eq_neg_of_add_eq_zero_left h)
      have hsimp : (1 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I + 1) - (1 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - p) =
          -(p + 1) / (((σ : ℂ) + (t : ℂ) * Complex.I + 1) * ((σ : ℂ) + (t : ℂ) * Complex.I - p)) := by
        field_simp [hs1, sub_ne_zero.mpr (hnep t)]; ring
      rw [hsimp, norm_div, norm_neg, norm_mul]
      have h1' : Real.sqrt (a ^ 2 + t ^ 2) ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I + 1‖ := by
        rw [Complex.norm_def, Complex.normSq_apply]
        have hre : ((σ : ℂ) + (t : ℂ) * Complex.I + 1).re = σ + 1 := by simp
        have him : ((σ : ℂ) + (t : ℂ) * Complex.I + 1).im = t := by simp
        rw [hre, him]
        refine Real.sqrt_le_sqrt ?_
        have ha1 : a ≤ |σ + 1| := (min_le_left _ _).trans (min_le_right _ _)
        have : a ^ 2 ≤ (σ + 1) ^ 2 := by rw [← sq_abs (σ + 1)]; exact pow_le_pow_left₀ ha.le ha1 2
        nlinarith
      have hden : a ^ 2 + t ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I + 1‖ * ‖(σ : ℂ) + (t : ℂ) * Complex.I - p‖ := by
        calc a ^ 2 + t ^ 2 = Real.sqrt (a ^ 2 + t ^ 2) * Real.sqrt (a ^ 2 + t ^ 2) := (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ _ := mul_le_mul h1' (hnorm_p t) (Real.sqrt_nonneg _) (norm_nonneg _)
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden

private lemma perron_kernel_gt_one {c y : ℝ} (hc : 0 < c) (hy1 : 1 < y) :
    ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
      (((c : ℂ) + (t : ℂ) * Complex.I) * ((c : ℂ) + (t : ℂ) * Complex.I + 1)) =
    2 * (Real.pi : ℂ) * (1 - (y : ℂ)⁻¹) := by
  have hy : 0 < y := by linarith
  let p : ℂ := ((c + 1 : ℝ) : ℂ)
  let g : ℂ → ℂ := fun s => (y : ℂ) ^ s / (s * (s + 1))
  let r0 : ℂ → ℂ := fun s => 1 / s - 1 / (s - p)
  let r1 : ℂ → ℂ := fun s => 1 / (s + 1) - 1 / (s - p)
  have hr0_int : ∫ t : ℝ, r0 ((c : ℂ) + (t : ℂ) * Complex.I) = 2 * (Real.pi : ℂ) := by
    have hrew : ∀ t : ℝ, r0 ((c : ℂ) + (t : ℂ) * Complex.I) =
        (1 : ℂ) / ((c : ℂ) + (t : ℂ) * Complex.I) - (1 : ℂ) / (-((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
      intro t; dsimp only [r0, p]; congr 2; push_cast; ring
    simp_rw [hrew]
    exact integral_inv_add_I_sub_neg hc one_pos
  have hr1_int : ∫ t : ℝ, r1 ((c : ℂ) + (t : ℂ) * Complex.I) = 2 * (Real.pi : ℂ) := by
    have hrew : ∀ t : ℝ, r1 ((c : ℂ) + (t : ℂ) * Complex.I) =
        (1 : ℂ) / (((c + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - (1 : ℂ) / (-((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
      intro t; dsimp only [r1, p]; congr 2 <;> (push_cast; ring)
    simp_rw [hrew]
    exact integral_inv_add_I_sub_neg (by linarith) one_pos
  have hr0_simp : ∀ s : ℂ, s ≠ 0 → s ≠ p → r0 s = -p / (s * (s - p)) := by
    intro s h0 hp; dsimp only [r0]; field_simp [h0, sub_ne_zero.mpr hp]; ring
  have hr1_simp : ∀ s : ℂ, s ≠ -1 → s ≠ p → r1 s = -(p + 1) / ((s + 1) * (s - p)) := by
    intro s h1 hp
    have hs1 : s + 1 ≠ 0 := fun h => h1 (eq_neg_of_add_eq_zero_left h)
    dsimp only [r1]; field_simp [hs1, sub_ne_zero.mpr hp]; ring
  have hint_H_line : ∀ σ : ℝ, σ ≠ 0 → σ ≠ -1 → σ ≠ c + 1 →
      Integrable (fun t : ℝ => perronH c y ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    intro σ h0 h1 hp_ne
    have heq_t : (fun t : ℝ => perronH c y ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ => g ((σ : ℂ) + (t : ℂ) * Complex.I) - r0 ((σ : ℂ) + (t : ℂ) * Complex.I) +
          (y : ℂ)⁻¹ * r1 ((σ : ℂ) + (t : ℂ) * Complex.I) := by
      funext t
      exact perronH_eq (fun h => h0 (by simpa using congrArg Complex.re h))
        (fun h => h1 (by simpa using congrArg Complex.re h))
    rw [heq_t]
    have hr := perron_r_int_line (c := c) σ h0 h1 hp_ne
    exact (((perron_g_norm_and_int hy σ h0 h1).2).sub hr.1).add (hr.2.const_mul _)
  have hshift : ∀ R : ℝ, 2 ≤ R →
      ∫ t : ℝ, perronH c y ((c : ℂ) + (t : ℂ) * Complex.I) =
      ∫ t : ℝ, perronH c y (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    intro R hR
    have hrect : ∀ U : ℝ, 1 ≤ U →
        (∫ x in (-R)..c, perronH c y ((x : ℂ) + (-U : ℝ) * Complex.I)) -
        (∫ x in (-R)..c, perronH c y ((x : ℂ) + (U : ℝ) * Complex.I)) +
        Complex.I * (∫ t in (-U)..U, perronH c y ((c : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-U)..U, perronH c y (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
      intro U _
      let z : ℂ := ((-R : ℝ) : ℂ) + (-U : ℝ) * Complex.I
      let w : ℂ := (c : ℂ) + (U : ℝ) * Complex.I
      have hsub_rect : Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im ⊆ {s : ℂ | s.re < c + 1} := by
        intro s hs
        have hz : z.re = -R := by simp [z]
        have hw : w.re = c := by simp [w]
        rw [hz, hw, Set.uIcc_of_le (by linarith)] at hs
        show s.re < c + 1; linarith [hs.1.2]
      have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
        (perronH c y) z w ({0, -1} : Set ℂ) (Set.to_countable _)
        ((perronH_contOn hc hy).mono hsub_rect) fun s hs => by
          have hs_in : s ∈ Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im :=
            ⟨Set.Ioo_subset_Icc_self hs.1.1, Set.Ioo_subset_Icc_self hs.1.2⟩
          have hne : s ≠ 0 ∧ s ≠ -1 := by simpa using hs.2
          exact perronH_diff_off hy (hsub_rect hs_in) hne.1 hne.2
      simpa [z, w, smul_eq_mul] using hzero
    have hhoriz_zero : ∀ (sgn : ℝ), |sgn| = 1 →
        Tendsto (fun U : ℝ => ∫ x in (-R)..c, perronH c y ((x : ℂ) + (sgn * U : ℝ) * Complex.I)) atTop (𝓝 0) := by
      intro sgn hsgn
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let M_h : ℝ := (y ^ c + ‖p‖ + ‖p + 1‖) * (c + R)
      refine squeeze_zero_norm' (a := fun U : ℝ => M_h * (U ^ (2 : ℕ))⁻¹) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with U hU
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have hV : |sgn * U| = U := by rw [abs_mul, hsgn, one_mul, abs_of_pos (by linarith)]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := c)
          (f := fun x : ℝ => perronH c y ((x : ℂ) + (sgn * U : ℝ) * Complex.I))
          (C := (y ^ c + ‖p‖ + ‖p + 1‖) / U ^ 2) fun x hx => by
            rw [Set.uIoc_of_le (by linarith)] at hx
            let s : ℂ := (x : ℂ) + (sgn * U : ℝ) * Complex.I
            have hs_im : s.im = sgn * U := by simp [s]
            have hVU : sgn * U ≠ 0 := fun h => by rw [h, abs_zero] at hV; linarith
            have hs0 : s ≠ 0 := fun h => hVU (by rw [← hs_im, h]; simp)
            have hs1 : s ≠ -1 := fun h => hVU (by rw [← hs_im, h]; simp)
            have hsp : s ≠ p := fun h => hVU (by rw [← hs_im, h]; simp [p])
            rw [perronH_eq hs0 hs1]
            change ‖g s - r0 s + (y : ℂ)⁻¹ * r1 s‖ ≤ _
            rw [hr0_simp s hs0 hsp, hr1_simp s hs1 hsp]
            have hU_le_s : U ≤ ‖s‖ := by
              have h := Complex.abs_im_le_norm s; rw [hs_im, hV] at h; exact h
            have hU_le_s1 : U ≤ ‖s + 1‖ := by
              have h := Complex.abs_im_le_norm (s + 1)
              have him1 : (s + 1).im = sgn * U := by simp [s]
              rw [him1, hV] at h; exact h
            have hU_le_sp : U ≤ ‖s - p‖ := by
              have h := Complex.abs_im_le_norm (s - p)
              have himp : (s - p).im = sgn * U := by simp [s, p]
              rw [himp, hV] at h; exact h
            have hng : ‖g s‖ ≤ y ^ c / U ^ 2 := by
              dsimp only [g]
              rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
              have hre : s.re = x := by simp [s]
              rw [hre]
              exact div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hy1.le hx.2) (by positivity) (by nlinarith)
            have hnr0 : ‖-p / (s * (s - p))‖ ≤ ‖p‖ / U ^ 2 := by
              rw [norm_div, norm_neg, norm_mul]
              exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by nlinarith)
            have hnr1 : ‖(y : ℂ)⁻¹ * (-(p + 1) / ((s + 1) * (s - p)))‖ ≤ ‖p + 1‖ / U ^ 2 := by
              rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy, norm_div, norm_neg, norm_mul]
              have hyinv : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy1.le
              have hd : ‖p + 1‖ / (‖s + 1‖ * ‖s - p‖) ≤ ‖p + 1‖ / U ^ 2 :=
                div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by nlinarith)
              calc y⁻¹ * (‖p + 1‖ / (‖s + 1‖ * ‖s - p‖)) ≤ 1 * (‖p + 1‖ / U ^ 2) :=
                    mul_le_mul hyinv hd (by positivity) zero_le_one
                _ = ‖p + 1‖ / U ^ 2 := one_mul _
            have htri1 := norm_add_le (g s - -p / (s * (s - p))) ((y : ℂ)⁻¹ * (-(p + 1) / ((s + 1) * (s - p))))
            have htri2 := norm_sub_le (g s) (-p / (s * (s - p)))
            have hsum : y ^ c / U ^ 2 + ‖p‖ / U ^ 2 + ‖p + 1‖ / U ^ 2 = (y ^ c + ‖p‖ + ‖p + 1‖) / U ^ 2 := by ring
            linarith
        have hlen : |c - -R| = c + R := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]
        rw [hlen] at hbd
        calc ‖∫ x in (-R)..c, perronH c y ((x : ℂ) + (sgn * U : ℝ) * Complex.I)‖
            ≤ (y ^ c + ‖p‖ + ‖p + 1‖) / U ^ 2 * (c + R) := hbd
          _ = M_h * (U ^ (2 : ℕ))⁻¹ := by dsimp only [M_h]; ring
      · simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul M_h
    have htop_zero : Tendsto (fun U : ℝ => ∫ x in (-R)..c, perronH c y ((x : ℂ) + (U : ℝ) * Complex.I)) atTop (𝓝 0) := by
      simpa [one_mul] using hhoriz_zero 1 (by norm_num)
    have hbot_zero : Tendsto (fun U : ℝ => ∫ x in (-R)..c, perronH c y ((x : ℂ) + (-U : ℝ) * Complex.I)) atTop (𝓝 0) := by
      simpa [neg_one_mul] using hhoriz_zero (-1) (by norm_num)
    have hlim := ((hbot_zero.sub htop_zero).add
      ((tendsto_intervalIntegral_univ (hint_H_line c hc.ne' (by linarith) (by linarith))).const_mul Complex.I)).sub
      ((tendsto_intervalIntegral_univ (hint_H_line (-R) (by linarith) (by linarith) (by linarith))).const_mul Complex.I)
    have hzero_lim : Tendsto (fun U : ℝ =>
        (∫ x in (-R)..c, perronH c y ((x : ℂ) + (-U : ℝ) * Complex.I)) -
        (∫ x in (-R)..c, perronH c y ((x : ℂ) + (U : ℝ) * Complex.I)) +
        Complex.I * (∫ t in (-U)..U, perronH c y ((c : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-U)..U, perronH c y (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with U hU; exact (hrect U hU).symm)
    have heq0 := tendsto_nhds_unique hlim hzero_lim
    simp only [sub_zero, zero_add] at heq0
    exact mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.mp heq0)
  have hH_zero : ∫ t : ℝ, perronH c y ((c : ℂ) + (t : ℂ) * Complex.I) = 0 := by
    have hR_zero : Tendsto (fun R : ℝ => ∫ t : ℝ, perronH c y (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let K_l : ℝ := (1 + ‖p‖ + ‖p + 1‖) * Real.pi
      refine squeeze_zero_norm' (a := fun R : ℝ => K_l / (R - 1)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have hRm1 : 0 < R - 1 := by linarith
        calc ‖∫ t : ℝ, perronH c y (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
            ≤ ∫ t : ℝ, ‖perronH c y (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t : ℝ, (1 + ‖p‖ + ‖p + 1‖) * ((R - 1) ^ 2 + t ^ 2)⁻¹ := by
              refine integral_mono (hint_H_line (-R) (by linarith) (by linarith) (by linarith)).norm
                ((integrable_inv_sq_add hRm1).const_mul _) fun t => ?_
              let s : ℂ := ((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I
              have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
              have hs1 : s ≠ -1 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
              have hsp : s ≠ p := fun h => by have := congrArg Complex.re h; simp [s, p] at this; linarith
              rw [perronH_eq hs0 hs1]
              change ‖g s - r0 s + (y : ℂ)⁻¹ * r1 s‖ ≤ _
              rw [hr0_simp s hs0 hsp, hr1_simp s hs1 hsp]
              have hsq_s : Real.sqrt ((R - 1) ^ 2 + t ^ 2) ≤ ‖s‖ := by
                rw [Complex.norm_def, Complex.normSq_apply]
                have hre : s.re = -R := by simp [s]
                have him : s.im = t := by simp [s]
                rw [hre, him]; refine Real.sqrt_le_sqrt ?_; nlinarith
              have hsq_s1 : Real.sqrt ((R - 1) ^ 2 + t ^ 2) ≤ ‖s + 1‖ := by
                rw [Complex.norm_def, Complex.normSq_apply]
                have hre : (s + 1).re = -R + 1 := by simp [s]
                have him : (s + 1).im = t := by simp [s]
                rw [hre, him]; refine Real.sqrt_le_sqrt ?_; nlinarith
              have hsq_sp : Real.sqrt ((R - 1) ^ 2 + t ^ 2) ≤ ‖s - p‖ := by
                rw [Complex.norm_def, Complex.normSq_apply]
                have hre : (s - p).re = -(R + c + 1) := by simp [s, p]; ring
                have him : (s - p).im = t := by simp [s, p]
                rw [hre, him]; refine Real.sqrt_le_sqrt ?_; nlinarith
              have hden1 : (R - 1) ^ 2 + t ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
                calc (R - 1) ^ 2 + t ^ 2 = Real.sqrt ((R - 1) ^ 2 + t ^ 2) * Real.sqrt ((R - 1) ^ 2 + t ^ 2) :=
                      (Real.mul_self_sqrt (by positivity)).symm
                  _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul hsq_s hsq_s1 (Real.sqrt_nonneg _) (norm_nonneg _)
              have hden2 : (R - 1) ^ 2 + t ^ 2 ≤ ‖s‖ * ‖s - p‖ := by
                calc (R - 1) ^ 2 + t ^ 2 = Real.sqrt ((R - 1) ^ 2 + t ^ 2) * Real.sqrt ((R - 1) ^ 2 + t ^ 2) :=
                      (Real.mul_self_sqrt (by positivity)).symm
                  _ ≤ ‖s‖ * ‖s - p‖ := mul_le_mul hsq_s hsq_sp (Real.sqrt_nonneg _) (norm_nonneg _)
              have hden3 : (R - 1) ^ 2 + t ^ 2 ≤ ‖s + 1‖ * ‖s - p‖ := by
                calc (R - 1) ^ 2 + t ^ 2 = Real.sqrt ((R - 1) ^ 2 + t ^ 2) * Real.sqrt ((R - 1) ^ 2 + t ^ 2) :=
                      (Real.mul_self_sqrt (by positivity)).symm
                  _ ≤ ‖s + 1‖ * ‖s - p‖ := mul_le_mul hsq_s1 hsq_sp (Real.sqrt_nonneg _) (norm_nonneg _)
              have hng : ‖g s‖ ≤ ((R - 1) ^ 2 + t ^ 2)⁻¹ := by
                dsimp only [g]
                rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
                have hre : s.re = -R := by simp [s]
                rw [hre, ← one_div]
                have hyR : y ^ (-R) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by linarith)
                exact div_le_div₀ zero_le_one hyR (by positivity) hden1
              have hnr0 : ‖-p / (s * (s - p))‖ ≤ ‖p‖ * ((R - 1) ^ 2 + t ^ 2)⁻¹ := by
                rw [norm_div, norm_neg, norm_mul, ← div_eq_mul_inv]
                exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden2
              have hnr1 : ‖(y : ℂ)⁻¹ * (-(p + 1) / ((s + 1) * (s - p)))‖ ≤ ‖p + 1‖ * ((R - 1) ^ 2 + t ^ 2)⁻¹ := by
                rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy, norm_div, norm_neg, norm_mul]
                have hyinv : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy1.le
                have hd : ‖p + 1‖ / (‖s + 1‖ * ‖s - p‖) ≤ ‖p + 1‖ * ((R - 1) ^ 2 + t ^ 2)⁻¹ := by
                  rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden3
                calc y⁻¹ * (‖p + 1‖ / (‖s + 1‖ * ‖s - p‖)) ≤ 1 * (‖p + 1‖ * ((R - 1) ^ 2 + t ^ 2)⁻¹) :=
                      mul_le_mul hyinv hd (by positivity) zero_le_one
                  _ = ‖p + 1‖ * ((R - 1) ^ 2 + t ^ 2)⁻¹ := one_mul _
              have htri1 := norm_add_le (g s - -p / (s * (s - p))) ((y : ℂ)⁻¹ * (-(p + 1) / ((s + 1) * (s - p))))
              have htri2 := norm_sub_le (g s) (-p / (s * (s - p)))
              linarith
          _ = K_l / (R - 1) := by
              rw [integral_const_mul, integral_inv_sq_add hRm1]; dsimp only [K_l]; ring
      · have ht : Tendsto (fun R : ℝ => K_l * (R - 1)⁻¹) atTop (𝓝 (K_l * 0)) :=
          (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)).const_mul K_l
        simpa [div_eq_mul_inv, sub_eq_add_neg] using ht
    have hconst : Tendsto (fun _ : ℝ => ∫ t : ℝ, perronH c y ((c : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 0) :=
      hR_zero.congr' (by filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR; exact (hshift R hR).symm)
    exact tendsto_nhds_unique tendsto_const_nhds hconst
  have heq_c : (fun t : ℝ => perronH c y ((c : ℂ) + (t : ℂ) * Complex.I)) =
      fun t : ℝ => g ((c : ℂ) + (t : ℂ) * Complex.I) - r0 ((c : ℂ) + (t : ℂ) * Complex.I) +
        (y : ℂ)⁻¹ * r1 ((c : ℂ) + (t : ℂ) * Complex.I) := by
    funext t
    exact perronH_eq (fun h => hc.ne' (by simpa using congrArg Complex.re h))
      (fun h => by have := congrArg Complex.re h; simp at this; linarith)
  rw [heq_c] at hH_zero
  have hg_int : Integrable (fun t : ℝ => g ((c : ℂ) + (t : ℂ) * Complex.I)) :=
    (perron_g_norm_and_int hy c hc.ne' (by linarith)).2
  have hr_int := perron_r_int_line (c := c) c hc.ne' (by linarith) (by linarith)
  have hsub_int : Integrable (fun t : ℝ => g ((c : ℂ) + (t : ℂ) * Complex.I) - r0 ((c : ℂ) + (t : ℂ) * Complex.I)) :=
    hg_int.sub hr_int.1
  have hr1_mul_int : Integrable (fun t : ℝ => (y : ℂ)⁻¹ * r1 ((c : ℂ) + (t : ℂ) * Complex.I)) :=
    hr_int.2.const_mul _
  rw [integral_add hsub_int hr1_mul_int, integral_sub hg_int hr_int.1,
      integral_const_mul, hr0_int, hr1_int] at hH_zero
  linear_combination hH_zero

private lemma perron_kernel_eq {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
        (((c : ℂ) + (t : ℂ) * Complex.I) * ((c : ℂ) + (t : ℂ) * Complex.I + 1)) =
    ((max (0 : ℝ) (1 - 1 / y) : ℝ) : ℂ) := by
  by_cases hy1 : y ≤ 1
  · have hmax : max (0 : ℝ) (1 - 1 / y) = 0 := by
      rw [max_eq_left]; have : 1 ≤ 1 / y := (one_le_div hy).mpr hy1; linarith
    rw [hmax, Complex.ofReal_zero, perron_kernel_le_one hc hy hy1, mul_zero]
  · push Not at hy1
    have hmax : max (0 : ℝ) (1 - 1 / y) = 1 - 1 / y := by
      rw [max_eq_right]; have : 1 / y < 1 := (div_lt_one hy).mpr hy1; linarith
    rw [hmax, perron_kernel_gt_one hc hy1]
    have hpi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    push_cast
    rw [one_div]
    field_simp [hpi]

/-
Section 5: Fubini swap and contour shift for `∑_{d ≤ ⌊x⌋} a(d) (1 - d/x)`.
-/

private lemma perron_fubini_eq {x c : ℝ} (hx : 1 ≤ x) (hc : 1 < c) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ t : ℝ, F_ext ((c : ℂ) + (t : ℂ) * Complex.I) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
        (((c : ℂ) + (t : ℂ) * Complex.I) * ((c : ℂ) + (t : ℂ) * Complex.I + 1)) =
    ((∑ d ∈ Finset.Icc 1 ⌊x⌋₊, aAF d * (1 - (d : ℝ) / x) : ℝ) : ℂ) := by
  have hx_pos : 0 < x := by linarith
  have hc0 : 0 < c := by linarith
  let term : ℕ → ℝ → ℂ := fun d t =>
    LSeries.term (fun n => (aAF n : ℂ)) ((c : ℂ) + (t : ℂ) * Complex.I) d *
      ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
        (((c : ℂ) + (t : ℂ) * Complex.I) * ((c : ℂ) + (t : ℂ) * Complex.I + 1)))
  have hsum_pt : ∀ t : ℝ,
      F_ext ((c : ℂ) + (t : ℂ) * Complex.I) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
        (((c : ℂ) + (t : ℂ) * Complex.I) * ((c : ℂ) + (t : ℂ) * Complex.I + 1)) =
      ∑' d : ℕ, term d t := by
    intro t
    have hre : 1 < ((c : ℂ) + (t : ℂ) * Complex.I).re := by simpa using hc
    rw [F_ext_eq_LSeries_aAF hre, mul_div_assoc]
    unfold LSeries
    rw [← tsum_mul_right]
  simp_rw [hsum_pt]
  have hterm_norm : ∀ (d : ℕ) (t : ℝ),
      ‖term d t‖ ≤ (|aAF d| / (d : ℝ) ^ c) * x ^ c * (c ^ 2 + t ^ 2)⁻¹ := by
    intro d t
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [term, LSeries.term]
    · dsimp only [term]
      rw [LSeries.term_of_ne_zero hd0, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hd0), norm_div,
          Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, norm_mul]
      have hre : ((c : ℂ) + (t : ℂ) * Complex.I).re = c := by simp
      rw [hre]
      have hden : c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ * ‖(c : ℂ) + (t : ℂ) * Complex.I + 1‖ := by
        have h1 : Real.sqrt (c ^ 2 + t ^ 2) = ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := by
          rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
        have h2 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I + 1‖ := by
          rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]; refine Real.sqrt_le_sqrt ?_; nlinarith
        calc c ^ 2 + t ^ 2 = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2) := (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ _ := mul_le_mul h1.le h2 (Real.sqrt_nonneg _) (norm_nonneg _)
      have h2 : x ^ c / (‖(c : ℂ) + (t : ℂ) * Complex.I‖ * ‖(c : ℂ) + (t : ℂ) * Complex.I + 1‖) ≤
          x ^ c * (c ^ 2 + t ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hint_term : ∀ d : ℕ, Integrable (term d) := by
    intro d
    refine ((integrable_inv_sq_add hc0).const_mul ((|aAF d| / (d : ℝ) ^ c) * x ^ c)).mono' ?_
      (Eventually.of_forall fun t => hterm_norm d t)
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [term, LSeries.term]; exact aestronglyMeasurable_const
    · refine Continuous.aestronglyMeasurable ?_
      have hne0 : ∀ t : ℝ, (c : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun t h =>
        hc0.ne' (by simpa using congrArg Complex.re h)
      have hne1 : ∀ t : ℝ, (c : ℂ) + (t : ℂ) * Complex.I + 1 ≠ 0 := fun t h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
      have hc_l : Continuous (fun t : ℝ => LSeries.term (fun n => (aAF n : ℂ)) ((c : ℂ) + (t : ℂ) * Complex.I) d) := by
        have heq : (fun t : ℝ => LSeries.term (fun n => (aAF n : ℂ)) ((c : ℂ) + (t : ℂ) * Complex.I) d) =
            fun t : ℝ => (aAF d : ℂ) / (d : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) := by
          funext t; exact LSeries.term_of_ne_zero hd0 _ _
        rw [heq]
        exact continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hd_ne))
          (fun t => by rw [← norm_pos_iff, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hd0)]; positivity)
      have hc_r : Continuous (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
          (((c : ℂ) + (t : ℂ) * Complex.I) * ((c : ℂ) + (t : ℂ) * Complex.I + 1))) :=
        (Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))).div
          (by fun_prop) (fun t => mul_ne_zero (hne0 t) (hne1 t))
      exact hc_l.mul hc_r
  have hsum_a_real : Summable (fun d : ℕ => |aAF d| / (d : ℝ) ^ c) := by
    have h := (LSeriesSummable_aAF (s := (c : ℂ)) (by simpa using hc)).norm
    refine h.congr fun d => ?_
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [LSeries.term, aAF]
    · rw [LSeries.term_of_ne_zero hd0, norm_div, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hd0)]; simp
  have hsum_int_norm : Summable (fun d : ℕ => ∫ t : ℝ, ‖term d t‖) := by
    refine Summable.of_nonneg_of_le (fun d => integral_nonneg fun _ => norm_nonneg _) (fun d => ?_)
      ((hsum_a_real.mul_right (x ^ c)).mul_right (Real.pi / c))
    calc ∫ t : ℝ, ‖term d t‖
        ≤ ∫ t : ℝ, ((|aAF d| / (d : ℝ) ^ c) * x ^ c) * (c ^ 2 + t ^ 2)⁻¹ :=
          integral_mono (hint_term d).norm ((integrable_inv_sq_add hc0).const_mul _) (hterm_norm d)
      _ = (|aAF d| / (d : ℝ) ^ c) * x ^ c * (Real.pi / c) := by
          rw [integral_const_mul, integral_inv_sq_add hc0]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_term hsum_int_norm, ← tsum_mul_left]
  have heval : ∀ d : ℕ, (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, term d t =
      if d ∈ Finset.Icc 1 ⌊x⌋₊ then ((aAF d * (1 - (d : ℝ) / x) : ℝ) : ℂ) else 0 := by
    intro d
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [term, LSeries.term]
    · have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
      have hterm_eq : (fun t : ℝ => term d t) = fun t : ℝ => (aAF d : ℂ) *
          (((x / (d : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
            (((c : ℂ) + (t : ℂ) * Complex.I) * ((c : ℂ) + (t : ℂ) * Complex.I + 1))) := by
        funext t
        dsimp only [term]
        rw [LSeries.term_of_ne_zero hd0]
        have hcpow : (((x / (d : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) =
            (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / (d : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) := by
          have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hx_pos hd_pos).ne'),
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
              Complex.cpow_def_of_ne_zero hd_ne, ← Complex.exp_sub, ← sub_mul,
              ← Complex.ofReal_log (div_pos hx_pos hd_pos).le, ← Complex.ofReal_log hx_pos.le,
              show Complex.log (d : ℂ) = ((Real.log (d : ℝ) : ℝ) : ℂ) by
                rw [← Complex.ofReal_natCast, Complex.ofReal_log hd_pos.le],
              Real.log_div hx_pos.ne' hd_pos.ne']
          push_cast; rfl
        rw [hcpow]
        ring
      rw [hterm_eq, integral_const_mul, mul_left_comm, perron_kernel_eq hc0 (div_pos hx_pos hd_pos)]
      by_cases hmem : d ∈ Finset.Icc 1 ⌊x⌋₊
      · rw [if_pos hmem]
        have hd_le : (d : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp (Finset.mem_Icc.mp hmem).2
        have hmax : max (0 : ℝ) (1 - 1 / (x / (d : ℝ))) = 1 - (d : ℝ) / x := by
          rw [one_div_div, max_eq_right]
          have : (d : ℝ) / x ≤ 1 := (div_le_one hx_pos).mpr hd_le
          linarith
        rw [hmax]; push_cast; rfl
      · rw [if_neg hmem]
        have hd_gt : x < (d : ℝ) := by
          have h1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
          have hnot : ¬ d ≤ ⌊x⌋₊ := fun h => hmem (Finset.mem_Icc.mpr ⟨h1, h⟩)
          have hlt : ⌊x⌋₊ < d := Nat.lt_of_not_le hnot
          have hfloor := Nat.lt_floor_add_one x
          have hle : (⌊x⌋₊ + 1 : ℕ) ≤ d := hlt
          have hle' : (⌊x⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hle
          linarith
        have hmax : max (0 : ℝ) (1 - 1 / (x / (d : ℝ))) = 0 := by
          rw [one_div_div, max_eq_left]
          have : 1 < (d : ℝ) / x := (one_lt_div hx_pos).mpr hd_gt
          linarith
        rw [hmax, Complex.ofReal_zero, mul_zero]
  simp_rw [heval]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) fun d hd => if_neg hd]
  rw [Finset.sum_congr rfl fun d hd => if_pos hd]
  push_cast
  rfl

private lemma tendsto_pow_mul_exp_neg_zero (n : ℕ) :
    Tendsto (fun u : ℝ => u ^ n * Real.exp (-u)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun u : ℝ => ((n + 1).factorial : ℝ) * u⁻¹) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.exp_neg]
    have hfac : u ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ Real.exp u :=
      Real.pow_div_factorial_le_exp u hu.le (n + 1)
    have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
    have hmul : u ^ n * u ≤ ((n + 1).factorial : ℝ) * Real.exp u := by
      rw [← pow_succ]
      exact (div_le_iff₀ hfac_pos).mp hfac |>.trans (by rw [mul_comm])
    rw [mul_inv_le_iff₀ (Real.exp_pos u), mul_assoc]
    refine le_of_mul_le_mul_right ?_ hu
    calc u ^ n * u ≤ ((n + 1).factorial : ℝ) * Real.exp u := hmul
      _ = ((n + 1).factorial : ℝ) * (u⁻¹ * Real.exp u) * u := by field_simp [hu.ne']
  · simpa using (tendsto_inv_atTop_zero.const_mul ((n + 1).factorial : ℝ))

private lemma norm_F_ext_line_c_le {x : ℝ} (hLx : 10 ≤ Real.log x) (t : ℝ) :
    ‖F_ext (((1 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 50 * Real.log x := by
  have hLx_pos : 0 < Real.log x := by linarith
  let c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hLx_pos]
  have hc_le2 : c ≤ 2 := by
    dsimp only [c]
    have : 1 / Real.log x ≤ 1 := (div_le_one hLx_pos).mpr (by linarith)
    linarith
  have hre : 1 < ((c : ℂ) + (t : ℂ) * Complex.I).re := by simpa using hc_gt1
  have hre_c : 1 < (c : ℂ).re := by simpa using hc_gt1
  rw [F_ext_eq_LSeries_aAF hre]
  unfold LSeries
  have hsum_a := LSeriesSummable_aAF (s := (c : ℂ) + (t : ℂ) * Complex.I) hre
  have hsum_r := LSeriesSummable_r2AF (s := (c : ℂ)) hre_c
  have hle_r : ∀ n : ℕ, ‖LSeries.term (fun k => (aAF k : ℂ)) ((c : ℂ) + (t : ℂ) * Complex.I) n‖ ≤
      r2AF n / (n : ℝ) ^ c := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term, r2AF]
    · rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
      exact div_le_div_of_nonneg_right (abs_aAF_le_r2AF n) (by positivity)
  have hsum_r_real : Summable (fun n : ℕ => r2AF n / (n : ℝ) ^ c) := by
    refine hsum_r.norm.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term, r2AF]
    · rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (r2AF_nonneg n), Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]; simp
  have htsum_eq : ((∑' n : ℕ, r2AF n / (n : ℝ) ^ c : ℝ) : ℂ) =
      riemannZeta (c : ℂ) * DirichletCharacter.LFunction chi4C (c : ℂ) := by
    have h1 : LSeriesSummable (fun n => oneAF_C n) (c : ℂ) := by
      refine (LSeriesSummable_one_iff.mpr hre_c).congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [LSeries.term]
      · simp [oneAF_C, oneAF, hn0]
    have h2 : LSeriesSummable (fun n => chi4AF_C n) (c : ℂ) := LSeriesSummable_chi4 hre_c
    have hz : riemannZeta (c : ℂ) = LSeries (fun n => oneAF_C n) (c : ℂ) := by
      rw [← LSeries_one_eq_riemannZeta hre_c]
      unfold LSeries; congr 1; funext n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp [oneAF_C, oneAF, hn0]
    have hL : DirichletCharacter.LFunction chi4C (c : ℂ) = LSeries (fun n => chi4AF_C n) (c : ℂ) := by
      rw [DirichletCharacter.LFunction_eq_LSeries chi4C hre_c]
      unfold LSeries; congr 1; funext n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0]; congr 1; exact chi4C_apply_nat n
    rw [hz, hL, ← LSeries_mul' (f := oneAF_C) (g := chi4AF_C) h1 h2, ← r2AF_C_eq_mul]
    unfold LSeries
    rw [Complex.ofReal_tsum]
    congr 1; funext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [r2AF, r2AF_C]
    · rw [LSeries.term_of_ne_zero hn0]; dsimp only [r2AF_C]; push_cast
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]; simp
  have hL_real_bd : ‖DirichletCharacter.LFunction chi4C (c : ℂ)‖ ≤ 5 := by
    rw [Lchi4_eq_Lchi4EM 1 (by simp only [Complex.ofReal_re]; linarith)]
    unfold Lchi4EM
    have hfirst : ‖∑ k ∈ Finset.range 1, (((4 * k + 1 : ℕ) : ℂ) ^ (-(c : ℂ)) - ((4 * k + 3 : ℕ) : ℂ) ^ (-(c : ℂ)))‖ ≤ 2 := by
      simp only [Finset.sum_range_one, mul_zero, zero_add, Nat.cast_one, Complex.one_cpow]
      have h3 : ‖((3 : ℕ) : ℂ) ^ (-(c : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_natCast_cpow_of_pos (by omega)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp; linarith)
      calc ‖(1 : ℂ) - ((3 : ℕ) : ℂ) ^ (-(c : ℂ))‖ ≤ ‖(1 : ℂ)‖ + ‖((3 : ℕ) : ℂ) ^ (-(c : ℂ))‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    have htail : ‖∑' k : ℕ, Lchi4EMTerm 1 k (c : ℂ)‖ ≤ 3 := by
      have hmaj2 : Summable (fun k : ℕ => ((2 + k : ℕ) : ℝ) ^ (-(2 : ℝ))) := by
        have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) := by
          have := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
          refine this.congr fun n => ?_
          rw [show -(2 : ℝ) = -((2 : ℝ)) by ring, Real.rpow_neg (Nat.cast_nonneg n)]
        exact hbase.comp_injective (add_right_injective 2)
      have hterm_bd : ∀ k : ℕ, ‖Lchi4EMTerm 1 k (c : ℂ)‖ ≤ ((2 + k : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
        intro k
        have h := norm_chi4_pair_le (4 * (1 + k) + 1) (by omega) (s := (c : ℂ)) (by simp only [Complex.ofReal_re]; linarith)
        have h2eq : 4 * (1 + k) + 1 + 2 = 4 * (1 + k) + 3 := by omega
        rw [h2eq] at h
        have hnc : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        rw [hnc] at h
        have hre_c' : ((c : ℂ)).re = c := by simp
        rw [hre_c'] at h
        have h1 : ((4 * (1 + k) + 1 : ℕ) : ℝ) ^ (-c - 1) ≤ ((4 * (1 + k) + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ 4 * (1 + k) + 1 by omega)) (by linarith)
        have h2 : ((4 * (1 + k) + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) ≤ (2 * ((2 + k : ℕ) : ℝ)) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by norm_num)
        have h3 : (2 * ((2 + k : ℕ) : ℝ)) ^ (-(2 : ℝ)) = (1 / 4 : ℝ) * ((2 + k : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
          have : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by rw [Real.rpow_neg (by norm_num)]; norm_num
          rw [this]
        have h2c : 2 * c ≤ 4 := by linarith
        calc ‖Lchi4EMTerm 1 k (c : ℂ)‖ ≤ 2 * c * ((4 * (1 + k) + 1 : ℕ) : ℝ) ^ (-c - 1) := h
          _ ≤ 4 * ((1 / 4 : ℝ) * ((2 + k : ℕ) : ℝ) ^ (-(2 : ℝ))) :=
              mul_le_mul h2c (h1.trans (h2.trans h3.le)) (by positivity) (by norm_num)
          _ = ((2 + k : ℕ) : ℝ) ^ (-(2 : ℝ)) := by ring
      have hsum_t : Summable (fun k : ℕ => Lchi4EMTerm 1 k (c : ℂ)) := Summable.of_norm_bounded hmaj2 hterm_bd
      have hts := tsum_rpow_tail_le (N := 2) le_rfl (σ := 1) (by norm_num)
      have hts' : ∑' k : ℕ, ((2 + k : ℕ) : ℝ) ^ (-(2 : ℝ)) ≤ 3 * (2 : ℝ) ^ (-(1 : ℝ)) := by
        simpa [show (-(1 : ℝ) - 1) = -(2 : ℝ) by norm_num] using hts
      have h32 : 3 * (2 : ℝ) ^ (-(1 : ℝ)) ≤ 3 := by rw [Real.rpow_neg_one]; norm_num
      calc ‖∑' k : ℕ, Lchi4EMTerm 1 k (c : ℂ)‖
          ≤ ∑' k : ℕ, ‖Lchi4EMTerm 1 k (c : ℂ)‖ := norm_tsum_le_tsum_norm hsum_t.norm
        _ ≤ ∑' k : ℕ, ((2 + k : ℕ) : ℝ) ^ (-(2 : ℝ)) := Summable.tsum_le_tsum hterm_bd hsum_t.norm hmaj2
        _ ≤ 3 := hts'.trans h32
    linarith [norm_add_le (∑ k ∈ Finset.range 1, (((4 * k + 1 : ℕ) : ℂ) ^ (-(c : ℂ)) - ((4 * k + 3 : ℕ) : ℂ) ^ (-(c : ℂ))))
      (∑' k : ℕ, Lchi4EMTerm 1 k (c : ℂ))]
  have hz_real_bd : ‖riemannZeta (c : ℂ)‖ ≤ 10 * Real.log x := by
    have hrew : (c : ℂ) = 1 + ((1 / Real.log x : ℝ) : ℂ) := by simp [c]
    rw [hrew]
    have h := norm_riemannZeta_real_le (div_pos one_pos hLx_pos) ((div_le_one hLx_pos).mpr (by linarith))
    have hdiv : (10 : ℝ) / (1 / Real.log x) = 10 * Real.log x := by field_simp [hLx_pos.ne']
    rwa [hdiv] at h
  have htsum_le : ∑' n : ℕ, r2AF n / (n : ℝ) ^ c ≤ 50 * Real.log x := by
    have hnn : 0 ≤ ∑' n : ℕ, r2AF n / (n : ℝ) ^ c := tsum_nonneg fun n => div_nonneg (r2AF_nonneg n) (by positivity)
    have hnorm : ‖((∑' n : ℕ, r2AF n / (n : ℝ) ^ c : ℝ) : ℂ)‖ = ∑' n : ℕ, r2AF n / (n : ℝ) ^ c := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [← hnorm, htsum_eq, norm_mul]
    exact (mul_le_mul hz_real_bd hL_real_bd (norm_nonneg _) (by positivity)).trans (by linarith)
  calc ‖∑' n : ℕ, LSeries.term (fun k => (aAF k : ℂ)) ((c : ℂ) + (t : ℂ) * Complex.I) n‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun k => (aAF k : ℂ)) ((c : ℂ) + (t : ℂ) * Complex.I) n‖ := norm_tsum_le_tsum_norm hsum_a.norm
    _ ≤ ∑' n : ℕ, r2AF n / (n : ℝ) ^ c := Summable.tsum_le_tsum hle_r hsum_a.norm hsum_r_real
    _ ≤ 50 * Real.log x := htsum_le

private lemma integral_inv_sq_compl_Ioc {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ioc (-T) T)ᶜ ∧
    ∫ t in (Set.Ioc (-T) T)ᶜ, (t ^ 2)⁻¹ = 2 / T := by
  have hcompl : (Set.Ioc (-T) T)ᶜ = Set.Iic (-T) ∪ Set.Ioi T := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · intro h
      by_cases hle : t ≤ -T
      · exact Or.inl hle
      · exact Or.inr (lt_of_not_ge fun h2 => h ⟨lt_of_not_ge hle, h2⟩)
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have h1 : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hT).congr_fun
      (fun t ht => by dsimp only; rw [Real.rpow_neg (by linarith [Set.mem_Ioi.mp ht])]; norm_num) measurableSet_Ioi
  have h1' : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ici T) :=
    h1.congr_set_ae Ioi_ae_eq_Ici.symm
  have hpre : (fun t : ℝ => -t) ⁻¹' Set.Ici T = Set.Iic (-T) := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]; constructor <;> intro h <;> linarith
  have h2 : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Iic (-T)) := by
    have hcomp : IntegrableOn (fun t : ℝ => ((-t) ^ 2)⁻¹) (Set.Iic (-T)) := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ici T) (f := fun t : ℝ => (t ^ 2)⁻¹) |>.mpr h1'
      change IntegrableOn (fun t : ℝ => ((-t) ^ 2)⁻¹) ((fun t : ℝ => -t) ⁻¹' Set.Ici T) at hmp
      rwa [hpre] at hmp
    simpa [neg_sq] using hcomp
  have hint_all : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ioc (-T) T)ᶜ := by
    rw [hcompl]; exact h2.union h1
  refine ⟨hint_all, ?_⟩
  have hdisj : Disjoint (Set.Iic (-T)) (Set.Ioi T) := Set.disjoint_left.mpr fun t ha hb => by
    simp only [Set.mem_Iic, Set.mem_Ioi] at ha hb; linarith
  have hIoi : ∫ t in Set.Ioi T, (t ^ 2)⁻¹ = 1 / T := by
    have h := integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hT
    have hcongr : ∫ t in Set.Ioi T, (t ^ 2)⁻¹ = ∫ t in Set.Ioi T, t ^ (-(2 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => by
        rw [Real.rpow_neg (by linarith [Set.mem_Ioi.mp ht])]; norm_num
    rw [hcongr, h]
    have hpow : T ^ (-(2 : ℝ) + 1) = T⁻¹ := by
      rw [show -(2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    rw [hpow]; ring
  have hIic : ∫ t in Set.Iic (-T), (t ^ 2)⁻¹ = 1 / T := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ici T)
    have heq_f : ∫ t in Set.Iic (-T), (t ^ 2)⁻¹ = ∫ t in Set.Iic (-T), ((-t) ^ 2)⁻¹ :=
      setIntegral_congr_fun measurableSet_Iic fun t _ => by simp
    rw [heq_f]
    have hmp' : ∫ t in Set.Iic (-T), ((-t) ^ 2)⁻¹ = ∫ t in Set.Ici T, (t ^ 2)⁻¹ := by
      simpa [hpre] using hmp
    rw [hmp', setIntegral_congr_set Ioi_ae_eq_Ici.symm, hIoi]
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi h2 h1, hIic, hIoi]; ring

private lemma riesz_mean_combine {c_eff C_F x u : ℝ}
    (hc_pos : 0 < c_eff) (hCF_pos : 0 < C_F) (hx_pos : 0 < x)
    (hLx_ge10 : 10 ≤ Real.log x) (hu4 : 4 ≤ u) (hu10 : u ^ (10 : ℕ) = Real.log x)
    (hT4 : 4 ≤ Real.exp u) (hlogT4 : Real.log (Real.exp u + 4) ≤ 2 * u)
    (hdec1_x : u ^ (250 : ℕ) * Real.exp (-(c_eff / 512) * u) ≤ 1)
    (hdec2_x : u ^ (250 : ℕ) * Real.exp (-u) ≤ 1) :
    (1 / (2 * Real.pi)) *
      ((C_F * (2 * u) ^ 14) * x ^ (1 - c_eff / (Real.log (Real.exp u + 4)) ^ 9) * (2 * Real.pi) +
        2 * ((C_F * (2 * u) ^ 14) * (3 * x) / (Real.exp u) ^ 2 * 2) +
        300 * x * Real.log x / Real.exp u) ≤
      2 ^ 19 * (C_F + 1) * x / (Real.log x) ^ 10 := by
  let T : ℝ := Real.exp u
  let σ : ℝ := 1 - c_eff / (Real.log (T + 4)) ^ 9
  have hLx_pos : 0 < Real.log x := by linarith
  have hu_ge1 : 1 ≤ u := by linarith
  have hu100 : (Real.log x) ^ 10 = u ^ 100 := by rw [← hu10]; ring
  have hcancel : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hxσ_le : x ^ σ ≤ x * Real.exp (-(c_eff / 512) * u) := by
    have hlog9 : (Real.log (T + 4)) ^ 9 ≤ 512 * u ^ 9 := by
      have h1 : (Real.log (T + 4)) ^ 9 ≤ (2 * u) ^ 9 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogT4 9
      have h2 : (2 * u) ^ 9 = 512 * u ^ 9 := by ring
      linarith
    have hexp_ge : (c_eff / 512) * u ≤ c_eff / (Real.log (T + 4)) ^ 9 * Real.log x := by
      rw [← hu10]
      have h1 : c_eff / (512 * u ^ 9) ≤ c_eff / (Real.log (T + 4)) ^ 9 :=
        div_le_div_of_nonneg_left hc_pos.le
          (pow_pos (by linarith [one_lt_log_of_ge_five (show 5 ≤ T + 4 by linarith)]) 9) hlog9
      have h2 : c_eff / (512 * u ^ 9) * u ^ 10 = (c_eff / 512) * u := by
        have hu0 : u ≠ 0 := by linarith
        field_simp [hu0]
      have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ u ^ 10)
      linarith
    have hrew : x ^ σ = x * Real.exp (-(c_eff / (Real.log (T + 4)) ^ 9 * Real.log x)) := by
      dsimp only [σ]
      rw [Real.rpow_sub hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos, div_eq_mul_inv, ← Real.exp_neg]
      congr 2; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx_pos.le
  have hpiece_tail : 300 * x * Real.log x / T ≤ 300 * x / (Real.log x) ^ 10 := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have hpow_le : u ^ 110 ≤ u ^ 250 := pow_le_pow_right₀ hu_ge1 (by omega)
    have h1 : Real.log x * (Real.log x) ^ 10 * Real.exp (-u) ≤ 1 := by
      rw [← hu10]
      have hrew : u ^ 10 * (u ^ 10) ^ 10 = u ^ 110 := by ring
      rw [hrew]
      exact (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le).trans hdec2_x
    have h2 : Real.log x * (Real.log x) ^ 10 ≤ T := by
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
      calc Real.log x * (Real.log x) ^ 10
          = (Real.log x * (Real.log x) ^ 10 * Real.exp (-u)) * Real.exp u := by
              rw [mul_assoc, hcancel, mul_one]
        _ ≤ 1 * Real.exp u := hm
        _ = T := one_mul _
    calc 300 * x * Real.log x * (Real.log x) ^ 10
        = (300 * x) * (Real.log x * (Real.log x) ^ 10) := by ring
      _ ≤ (300 * x) * T := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hpiece_horiz : 2 * ((C_F * (2 * u) ^ 14) * (3 * x) / T ^ 2 * 2) ≤ 12 * 2 ^ 14 * C_F * x / (Real.log x) ^ 10 := by
    have hT1 : T ≤ T ^ 2 := by nlinarith
    have h1 : u ^ 14 * (Real.log x) ^ 10 ≤ T := by
      rw [hu100]
      have hpow_le : u ^ 114 ≤ u ^ 250 := pow_le_pow_right₀ hu_ge1 (by omega)
      have hm : u ^ 14 * u ^ 100 * Real.exp (-u) ≤ 1 := by
        have hrew : u ^ 14 * u ^ 100 = u ^ 114 := by ring
        rw [hrew]
        exact (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le).trans hdec2_x
      have hm2 := mul_le_mul_of_nonneg_right hm (Real.exp_pos u).le
      calc u ^ 14 * u ^ 100 = (u ^ 14 * u ^ 100 * Real.exp (-u)) * Real.exp u := by
              rw [mul_assoc, hcancel, mul_one]
        _ ≤ 1 * Real.exp u := hm2
        _ = T := one_mul _
    have h2 : u ^ 14 / T ^ 2 ≤ 1 / (Real.log x) ^ 10 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hrew1 : 2 * ((C_F * (2 * u) ^ 14) * (3 * x) / T ^ 2 * 2) = (12 * 2 ^ 14 * C_F * x) * (u ^ 14 / T ^ 2) := by ring
    rw [hrew1]
    calc (12 * 2 ^ 14 * C_F * x) * (u ^ 14 / T ^ 2)
        ≤ (12 * 2 ^ 14 * C_F * x) * (1 / (Real.log x) ^ 10) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 12 * 2 ^ 14 * C_F * x / (Real.log x) ^ 10 := by ring
  have hpiece_left : (C_F * (2 * u) ^ 14) * x ^ σ * (2 * Real.pi) ≤ 2 * Real.pi * 2 ^ 14 * C_F * x / (Real.log x) ^ 10 := by
    have hpow_le : u ^ 114 ≤ u ^ 250 := pow_le_pow_right₀ hu_ge1 (by omega)
    have h1 : u ^ 14 * Real.exp (-(c_eff / 512) * u) ≤ 1 / (Real.log x) ^ 10 := by
      rw [le_div_iff₀ (by positivity), hu100]
      have hrew : u ^ 14 * Real.exp (-(c_eff / 512) * u) * u ^ 100 = u ^ 114 * Real.exp (-(c_eff / 512) * u) := by ring
      rw [hrew]
      exact (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le).trans hdec1_x
    calc (C_F * (2 * u) ^ 14) * x ^ σ * (2 * Real.pi)
        ≤ (C_F * (2 * u) ^ 14) * (x * Real.exp (-(c_eff / 512) * u)) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxσ_le (by positivity)) (by positivity)
      _ = (2 * Real.pi * 2 ^ 14 * C_F * x) * (u ^ 14 * Real.exp (-(c_eff / 512) * u)) := by ring
      _ ≤ (2 * Real.pi * 2 ^ 14 * C_F * x) * (1 / (Real.log x) ^ 10) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * Real.pi * 2 ^ 14 * C_F * x / (Real.log x) ^ 10 := by ring
  have hsum_le : (C_F * (2 * u) ^ 14) * x ^ σ * (2 * Real.pi) +
      2 * ((C_F * (2 * u) ^ 14) * (3 * x) / T ^ 2 * 2) + 300 * x * Real.log x / T ≤
      (2 * Real.pi * 2 ^ 14 * C_F + 12 * 2 ^ 14 * C_F + 300) * x / (Real.log x) ^ 10 := by
    have hsum_eq : 2 * Real.pi * 2 ^ 14 * C_F * x / (Real.log x) ^ 10 +
        12 * 2 ^ 14 * C_F * x / (Real.log x) ^ 10 + 300 * x / (Real.log x) ^ 10 =
        (2 * Real.pi * 2 ^ 14 * C_F + 12 * 2 ^ 14 * C_F + 300) * x / (Real.log x) ^ 10 := by ring
    linarith
  have hpi1 : 1 / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.two_le_pi]
  have hcoeff_le : 2 * Real.pi * 2 ^ 14 * C_F + 12 * 2 ^ 14 * C_F + 300 ≤ 2 ^ 19 * (C_F + 1) := by
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    nlinarith
  calc (1 / (2 * Real.pi)) *
        ((C_F * (2 * u) ^ 14) * x ^ σ * (2 * Real.pi) +
          2 * ((C_F * (2 * u) ^ 14) * (3 * x) / T ^ 2 * 2) + 300 * x * Real.log x / T)
      ≤ 1 * ((2 * Real.pi * 2 ^ 14 * C_F + 12 * 2 ^ 14 * C_F + 300) * x / (Real.log x) ^ 10) :=
        mul_le_mul hpi1 hsum_le (by positivity) zero_le_one
    _ = (2 * Real.pi * 2 ^ 14 * C_F + 12 * 2 ^ 14 * C_F + 300) * x / (Real.log x) ^ 10 := one_mul _
    _ ≤ 2 ^ 19 * (C_F + 1) * x / (Real.log x) ^ 10 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff_le hx_pos.le) (by positivity)

private lemma riesz_mean_left_edge_bound {C_F x u T σ : ℝ}
    (hCF_pos : 0 < C_F) (hx_pos : 0 < x) (hu4 : 4 ≤ u)
    (hT4 : 4 ≤ T) (hlogT4 : Real.log (T + 4) ≤ 2 * u)
    (hσ_gt : (4 : ℝ) / 5 < σ) (hσ_lt : σ < 1)
    (hF_bd : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
      DifferentiableAt ℂ F_ext s ∧ ‖F_ext s‖ ≤ C_F * (Real.log (T + 4)) ^ 14) :
    ‖∫ t in (-T)..T, F_ext ((σ : ℂ) + (t : ℂ) * Complex.I) *
      (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) /
      (((σ : ℂ) + (t : ℂ) * Complex.I) * ((σ : ℂ) + (t : ℂ) * Complex.I + 1))‖ ≤
    (C_F * (2 * u) ^ 14) * x ^ σ * (2 * Real.pi) := by
  let Φ : ℂ → ℂ := fun s => F_ext s * (x : ℂ) ^ s / (s * (s + 1))
  change ‖∫ t in (-T)..T, Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ _
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hint_left : IntegrableOn (fun t : ℝ => Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) (Set.Ioc (-T) T) := by
    refine ContinuousOn.integrableOn_Icc (fun t ht => ?_) |>.mono_set Set.Ioc_subset_Icc_self
    let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hs_re : s.re = σ := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have hF_s := (hF_bd s (by rw [hs_re]) (by rw [hs_re]; linarith) (by rw [hs_im]; exact abs_le.mpr ht)).1
    have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; rw [hs_re] at this; simp at this; linarith
    have hs1 : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hs_re] at this; linarith
    have hcomp : ContinuousAt (fun r : ℝ => (σ : ℂ) + (r : ℂ) * Complex.I) t := by fun_prop
    have hcF : ContinuousAt (fun r : ℝ => F_ext ((σ : ℂ) + (r : ℂ) * Complex.I)) t :=
      ContinuousAt.comp (g := F_ext) (f := fun r : ℝ => (σ : ℂ) + (r : ℂ) * Complex.I) hF_s.continuousAt hcomp
    have hcx : ContinuousAt (fun r : ℝ => (x : ℂ) ^ ((σ : ℂ) + (r : ℂ) * Complex.I)) t :=
      ContinuousAt.comp (g := fun z : ℂ => (x : ℂ) ^ z) (f := fun r : ℝ => (σ : ℂ) + (r : ℂ) * Complex.I)
        (ContinuousAt.const_cpow continuousAt_id (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))) hcomp
    exact ((hcF.mul hcx).div (by fun_prop) (mul_ne_zero hs0 hs1)).continuousWithinAt
  calc ‖∫ t in Set.Ioc (-T) T, Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ∫ t in Set.Ioc (-T) T, ‖Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioc (-T) T, ((C_F * (2 * u) ^ 14) * x ^ σ) * ((1 / 2 : ℝ) ^ 2 + t ^ 2)⁻¹ := by
        refine setIntegral_mono_on hint_left.norm ((integrable_inv_sq_add (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn.const_mul _)
          measurableSet_Ioc fun t ht => ?_
        let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
        have hs_re : s.re = σ := by simp [s]
        have hs_im : s.im = t := by simp [s]
        have hF_s := (hF_bd s (by rw [hs_re]) (by rw [hs_re]; linarith) (by rw [hs_im]; exact abs_le.mpr ⟨ht.1.le, ht.2⟩)).2
        have hL14 : (Real.log (T + 4)) ^ 14 ≤ (2 * u) ^ 14 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogT4 14
        have hF_s' : ‖F_ext s‖ ≤ C_F * (2 * u) ^ 14 := hF_s.trans (mul_le_mul_of_nonneg_left hL14 hCF_pos.le)
        have h1 : Real.sqrt ((1 / 2 : ℝ) ^ 2 + t ^ 2) ≤ ‖s‖ := by
          rw [Complex.norm_def, Complex.normSq_apply, hs_re, hs_im]; refine Real.sqrt_le_sqrt ?_; nlinarith
        have h2 : Real.sqrt ((1 / 2 : ℝ) ^ 2 + t ^ 2) ≤ ‖s + 1‖ := by
          rw [Complex.norm_def, Complex.normSq_apply]
          have hre : (s + 1).re = σ + 1 := by simp [s]
          have him : (s + 1).im = t := by simp [s]
          rw [hre, him]; refine Real.sqrt_le_sqrt ?_; nlinarith
        have hden : (1 / 2 : ℝ) ^ 2 + t ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
          calc (1 / 2 : ℝ) ^ 2 + t ^ 2 = Real.sqrt ((1 / 2 : ℝ) ^ 2 + t ^ 2) * Real.sqrt ((1 / 2 : ℝ) ^ 2 + t ^ 2) :=
                (Real.mul_self_sqrt (by positivity)).symm
            _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
        change ‖F_ext s * (x : ℂ) ^ s / (s * (s + 1))‖ ≤ _
        rw [norm_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hs_re, ← div_eq_mul_inv]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hF_s' (by positivity))
          (by positivity) hden
    _ ≤ ∫ t : ℝ, ((C_F * (2 * u) ^ 14) * x ^ σ) * ((1 / 2 : ℝ) ^ 2 + t ^ 2)⁻¹ :=
        setIntegral_le_integral ((integrable_inv_sq_add (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _)
          (Eventually.of_forall fun _ => by positivity)
    _ = (C_F * (2 * u) ^ 14) * x ^ σ * (2 * Real.pi) := by
        rw [integral_const_mul, integral_inv_sq_add (by norm_num : (0 : ℝ) < 1 / 2)]; ring

private lemma riesz_mean_rect_bound {C_F x u T σ c : ℝ}
    (hCF_pos : 0 < C_F) (hx_ge1 : 1 ≤ x) (hu4 : 4 ≤ u)
    (hT4 : 4 ≤ T) (hlogT4 : Real.log (T + 4) ≤ 2 * u)
    (hσ_gt : (4 : ℝ) / 5 < σ) (hσ_lt : σ < 1) (hc_gt1 : 1 < c) (hc_le2 : c ≤ 2)
    (hxc : x ^ c ≤ 3 * x)
    (hF_bd : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
      DifferentiableAt ℂ F_ext s ∧ ‖F_ext s‖ ≤ C_F * (Real.log (T + 4)) ^ 14) :
    ‖∫ t in (-T)..T, F_ext ((c : ℂ) + (t : ℂ) * Complex.I) *
      (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
      (((c : ℂ) + (t : ℂ) * Complex.I) * ((c : ℂ) + (t : ℂ) * Complex.I + 1))‖ ≤
    (C_F * (2 * u) ^ 14) * x ^ σ * (2 * Real.pi) +
      2 * ((C_F * (2 * u) ^ 14) * (3 * x) / T ^ 2 * 2) := by
  have hx_pos : 0 < x := by linarith
  let Φ : ℂ → ℂ := fun s => F_ext s * (x : ℂ) ^ s / (s * (s + 1))
  change ‖∫ t in (-T)..T, Φ ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ _
  have hshift_eq : ∫ t in (-T)..T, Φ ((c : ℂ) + (t : ℂ) * Complex.I) =
      (∫ t in (-T)..T, Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) +
      Complex.I * (∫ r in σ..c, Φ ((r : ℂ) + (-T : ℝ) * Complex.I)) -
      Complex.I * (∫ r in σ..c, Φ ((r : ℂ) + (T : ℝ) * Complex.I)) := by
    let z : ℂ := (σ : ℂ) + (-T : ℝ) * Complex.I
    let w : ℂ := (c : ℂ) + (T : ℝ) * Complex.I
    have hdiff_Φ : DifferentiableOn ℂ Φ (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
      intro s hs
      have hz : z.re = σ := by simp [z]
      have hw : w.re = c := by simp [w]
      have hzi : z.im = -T := by simp [z]
      have hwi : w.im = T := by simp [w]
      rw [hz, hw, hzi, hwi, Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
      have hF_ok := (hF_bd s hs.1.1 (hs.1.2.trans hc_le2) (abs_le.mpr hs.2)).1
      have hs0 : s ≠ 0 := fun h => by have := hs.1.1; rw [h] at this; simp at this; linarith
      have hs1 : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith [hs.1.1]
      exact ((hF_ok.mul (DifferentiableAt.const_cpow (differentiableAt_id (x := s))
        (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne')))).div
        ((differentiableAt_id (x := s)).mul ((differentiableAt_id (x := s)).add (differentiableAt_const 1)))
        (mul_ne_zero hs0 hs1)).differentiableWithinAt
    have hrect0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Φ z w hdiff_Φ
    have hzr : z.re = σ := by simp [z]
    have hwr : w.re = c := by simp [w]
    have hzi : z.im = -T := by simp [z]
    have hwi : w.im = T := by simp [w]
    rw [hzr, hwr, hzi, hwi] at hrect0
    have hmulI := congrArg (fun v => (-Complex.I) * v) hrect0
    simp only [mul_zero] at hmulI
    have hI2 : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
    linear_combination hmulI + hI2 * (∫ t in (-T)..T, Φ ((c : ℂ) + (t : ℂ) * Complex.I)) -
      hI2 * (∫ t in (-T)..T, Φ ((σ : ℂ) + (t : ℂ) * Complex.I))
  have hhoriz_bd : ∀ (V : ℝ), |V| = T →
      ‖∫ r in σ..c, Φ ((r : ℂ) + (V : ℝ) * Complex.I)‖ ≤
        (C_F * (2 * u) ^ 14) * (3 * x) / T ^ 2 * 2 := by
    intro V hV
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := σ) (b := c)
      (f := fun r : ℝ => Φ ((r : ℂ) + (V : ℝ) * Complex.I))
      (C := (C_F * (2 * u) ^ 14) * (3 * x) / T ^ 2) fun r hr => by
        rw [Set.uIoc_of_le (by linarith)] at hr
        let s : ℂ := (r : ℂ) + (V : ℝ) * Complex.I
        have hs_re : s.re = r := by simp [s]
        have hs_im : s.im = V := by simp [s]
        have hF_s := (hF_bd s (by rw [hs_re]; exact hr.1.le) (by rw [hs_re]; exact hr.2.trans hc_le2)
          (by rw [hs_im, hV])).2
        have hL14 : (Real.log (T + 4)) ^ 14 ≤ (2 * u) ^ 14 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogT4 14
        have hF_s' : ‖F_ext s‖ ≤ C_F * (2 * u) ^ 14 := hF_s.trans (mul_le_mul_of_nonneg_left hL14 hCF_pos.le)
        have hxr : x ^ r ≤ 3 * x := (Real.rpow_le_rpow_of_exponent_le hx_ge1 hr.2).trans hxc
        have h1 : T ≤ ‖s‖ := by have h := Complex.abs_im_le_norm s; rw [hs_im, hV] at h; exact h
        have h2 : T ≤ ‖s + 1‖ := by
          have h := Complex.abs_im_le_norm (s + 1)
          have him1 : (s + 1).im = V := by simp [s]
          rw [him1, hV] at h; exact h
        change ‖F_ext s * (x : ℂ) ^ s / (s * (s + 1))‖ ≤ _
        rw [norm_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hs_re]
        exact div_le_div₀ (by positivity) (mul_le_mul hF_s' hxr (by positivity) (by positivity))
          (by positivity) (by nlinarith)
    have hlen : |c - σ| ≤ 2 := by rw [abs_of_pos (by linarith)]; linarith
    exact hbd.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
  have hleft_bd : ‖∫ t in (-T)..T, Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (C_F * (2 * u) ^ 14) * x ^ σ * (2 * Real.pi) :=
    riesz_mean_left_edge_bound hCF_pos hx_pos hu4 hT4 hlogT4 hσ_gt hσ_lt hF_bd
  rw [hshift_eq]
  have ht1 := norm_sub_le ((∫ t in (-T)..T, Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) +
    Complex.I * (∫ r in σ..c, Φ ((r : ℂ) + (-T : ℝ) * Complex.I)))
    (Complex.I * (∫ r in σ..c, Φ ((r : ℂ) + (T : ℝ) * Complex.I)))
  have ht2 := norm_add_le (∫ t in (-T)..T, Φ ((σ : ℂ) + (t : ℂ) * Complex.I))
    (Complex.I * (∫ r in σ..c, Φ ((r : ℂ) + (-T : ℝ) * Complex.I)))
  have hI1 : ‖Complex.I * (∫ r in σ..c, Φ ((r : ℂ) + (-T : ℝ) * Complex.I))‖ =
      ‖∫ r in σ..c, Φ ((r : ℂ) + (-T : ℝ) * Complex.I)‖ := by rw [norm_mul, norm_I, one_mul]
  have hI2 : ‖Complex.I * (∫ r in σ..c, Φ ((r : ℂ) + (T : ℝ) * Complex.I))‖ =
      ‖∫ r in σ..c, Φ ((r : ℂ) + (T : ℝ) * Complex.I)‖ := by rw [norm_mul, norm_I, one_mul]
  have hbot := hhoriz_bd (-T) (by rw [abs_neg, abs_of_pos (by linarith)])
  have htop := hhoriz_bd T (abs_of_pos (by linarith))
  linarith

private lemma riesz_mean_contour_bound {c_eff C_F x u : ℝ}
    (hc_pos : 0 < c_eff) (hCF_pos : 0 < C_F)
    (hx_exp : Real.exp 10 ≤ x) (hu4 : 4 ≤ u) (hu10 : u ^ (10 : ℕ) = Real.log x)
    (hT4 : 4 ≤ Real.exp u)
    (hdec1_x : u ^ (250 : ℕ) * Real.exp (-(c_eff / 512) * u) ≤ 1)
    (hdec2_x : u ^ (250 : ℕ) * Real.exp (-u) ≤ 1)
    (hσ_gt : (4 : ℝ) / 5 < 1 - c_eff / (Real.log (Real.exp u + 4)) ^ 9)
    (hσ_lt : 1 - c_eff / (Real.log (Real.exp u + 4)) ^ 9 < 1)
    (hF_bd : ∀ s : ℂ, 1 - c_eff / (Real.log (Real.exp u + 4)) ^ 9 ≤ s.re → s.re ≤ 2 → |s.im| ≤ Real.exp u →
      DifferentiableAt ℂ F_ext s ∧ ‖F_ext s‖ ≤ C_F * (Real.log (Real.exp u + 4)) ^ 14) :
    |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, aAF d * (1 - (d : ℝ) / x)| ≤
      2 ^ 19 * (C_F + 1) * x / (Real.log x) ^ 10 := by
  have hx_ge1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx_exp
  have hx_pos : 0 < x := by linarith
  have hLx_ge10 : 10 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 10) hx_exp
    rwa [Real.log_exp] at this
  have hLx_pos : 0 < Real.log x := by linarith
  let c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hLx_pos]
  have hc_le2 : c ≤ 2 := by
    dsimp only [c]; have : 1 / Real.log x ≤ 1 := (div_le_one hLx_pos).mpr (by linarith); linarith
  let T : ℝ := Real.exp u
  let σ : ℝ := 1 - c_eff / (Real.log (T + 4)) ^ 9
  have hxc : x ^ c ≤ 3 * x := by
    dsimp only [c]
    rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos, mul_one_div_cancel hLx_pos.ne']
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith
  have hF_c_bd : ∀ t : ℝ, ‖F_ext ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 50 * Real.log x :=
    fun t => norm_F_ext_line_c_le hLx_ge10 t
  let Φ : ℂ → ℂ := fun s => F_ext s * (x : ℂ) ^ s / (s * (s + 1))
  have hnorm_lhs : |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, aAF d * (1 - (d : ℝ) / x)| =
      (1 / (2 * Real.pi)) * ‖∫ t : ℝ, Φ ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
    have h1 := congrArg norm (perron_fubini_eq hx_ge1 hc_gt1)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, norm_one, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h1
    exact h1.symm
  rw [hnorm_lhs]
  have hint_Φ : Integrable (fun t : ℝ => Φ ((c : ℂ) + (t : ℂ) * Complex.I)) := by
    refine ((integrable_inv_sq_add (by linarith : 0 < c)).const_mul (50 * Real.log x * (3 * x))).mono' ?_ (Eventually.of_forall fun t => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have hcF : Continuous (fun t : ℝ => F_ext ((c : ℂ) + (t : ℂ) * Complex.I)) :=
        continuous_iff_continuousAt.mpr fun t =>
          (F_ext_differentiableAt_of_re_ge_one (by simp; linarith)).continuousAt.comp (by fun_prop)
      have hcx : Continuous (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) :=
        Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))
      exact (hcF.mul hcx).div (by fun_prop) fun t => mul_ne_zero
        (fun h => by have := congrArg Complex.re h; simp at this; linarith)
        (fun h => by have := congrArg Complex.re h; simp at this; linarith)
    · dsimp only [Φ]
      rw [norm_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      have hre : ((c : ℂ) + (t : ℂ) * Complex.I).re = c := by simp
      rw [hre]
      have hden : c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ * ‖(c : ℂ) + (t : ℂ) * Complex.I + 1‖ := by
        have h1 : Real.sqrt (c ^ 2 + t ^ 2) = ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := by
          rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
        have h2 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I + 1‖ := by
          rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]; refine Real.sqrt_le_sqrt ?_; nlinarith
        calc c ^ 2 + t ^ 2 = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2) := (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ _ := mul_le_mul h1.le h2 (Real.sqrt_nonneg _) (norm_nonneg _)
      rw [← div_eq_mul_inv]
      exact div_le_div₀ (by positivity) (mul_le_mul (hF_c_bd t) hxc (by positivity) (by positivity))
        (by positivity) hden
  have hsplit : ∫ t : ℝ, Φ ((c : ℂ) + (t : ℂ) * Complex.I) =
      (∫ t in (-T)..T, Φ ((c : ℂ) + (t : ℂ) * Complex.I)) +
      ∫ t in (Set.Ioc (-T) T)ᶜ, Φ ((c : ℂ) + (t : ℂ) * Complex.I) := by
    have h1 := MeasureTheory.integral_add_compl (measurableSet_Ioc (a := -T) (b := T)) hint_Φ
    rw [← intervalIntegral.integral_of_le (by linarith : -T ≤ T)] at h1
    exact h1.symm
  have htail_bd : ‖∫ t in (Set.Ioc (-T) T)ᶜ, Φ ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      300 * x * Real.log x / T := by
    obtain ⟨hint_inv2, hval_inv2⟩ := integral_inv_sq_compl_Ioc (by linarith : 0 < T)
    calc ‖∫ t in (Set.Ioc (-T) T)ᶜ, Φ ((c : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ ∫ t in (Set.Ioc (-T) T)ᶜ, ‖Φ ((c : ℂ) + (t : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in (Set.Ioc (-T) T)ᶜ, (150 * x * Real.log x) * (t ^ 2)⁻¹ := by
          refine setIntegral_mono_on hint_Φ.integrableOn.norm (hint_inv2.const_mul _) measurableSet_Ioc.compl fun t ht => ?_
          have ht_abs : T ≤ |t| := by
            simp only [Set.mem_compl_iff, Set.mem_Ioc] at ht; push Not at ht
            by_cases h : -T < t
            · rw [abs_of_pos (by linarith [ht h])]; linarith [ht h]
            · push Not at h; rw [abs_of_neg (by linarith)]; linarith
          have ht2_pos : 0 < t ^ 2 := by rw [← sq_abs t]; nlinarith
          dsimp only [Φ]
          rw [norm_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
          have hre : ((c : ℂ) + (t : ℂ) * Complex.I).re = c := by simp
          rw [hre]
          have h1 : |t| ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := by simpa using Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * Complex.I)
          have h2 : |t| ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I + 1‖ := by simpa using Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * Complex.I + 1)
          have hden : t ^ 2 ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ * ‖(c : ℂ) + (t : ℂ) * Complex.I + 1‖ := by
            rw [← sq_abs t, sq]; exact mul_le_mul h1 h2 (abs_nonneg t) (norm_nonneg _)
          have hnum : ‖F_ext ((c : ℂ) + (t : ℂ) * Complex.I)‖ * x ^ c ≤ 150 * x * Real.log x := by
            have := mul_le_mul (hF_c_bd t) hxc (by positivity) (by positivity)
            linarith
          rw [← div_eq_mul_inv]
          exact div_le_div₀ (by positivity) hnum ht2_pos hden
      _ = 300 * x * Real.log x / T := by
          rw [integral_const_mul, hval_inv2]; ring
  have hlogT4 : Real.log (T + 4) ≤ 2 * u := by
    have hle : T + 4 ≤ Real.exp (2 * u) := by
      have hsq : Real.exp (2 * u) = T * T := by dsimp only [T]; rw [two_mul, Real.exp_add]
      rw [hsq]; nlinarith
    have h := Real.log_le_log (by linarith) hle
    rwa [Real.log_exp] at h
  have hrect_bd : ‖∫ t in (-T)..T, Φ ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (C_F * (2 * u) ^ 14) * x ^ σ * (2 * Real.pi) +
      2 * ((C_F * (2 * u) ^ 14) * (3 * x) / T ^ 2 * 2) :=
    riesz_mean_rect_bound hCF_pos hx_ge1 hu4 hT4 hlogT4 hσ_gt hσ_lt hc_gt1 hc_le2 hxc hF_bd
  have hnorm_tot_le : ‖∫ t : ℝ, Φ ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (C_F * (2 * u) ^ 14) * x ^ σ * (2 * Real.pi) +
      2 * ((C_F * (2 * u) ^ 14) * (3 * x) / T ^ 2 * 2) +
      300 * x * Real.log x / T := by
    rw [hsplit]
    have ht0 := norm_add_le (∫ t in (-T)..T, Φ ((c : ℂ) + (t : ℂ) * Complex.I))
      (∫ t in (Set.Ioc (-T) T)ᶜ, Φ ((c : ℂ) + (t : ℂ) * Complex.I))
    linarith
  have hcomb : (1 / (2 * Real.pi)) *
      ((C_F * (2 * u) ^ 14) * x ^ σ * (2 * Real.pi) +
        2 * ((C_F * (2 * u) ^ 14) * (3 * x) / T ^ 2 * 2) +
        300 * x * Real.log x / T) ≤
      2 ^ 19 * (C_F + 1) * x / (Real.log x) ^ 10 :=
    riesz_mean_combine hc_pos hCF_pos hx_pos hLx_ge10 hu4 hu10 hT4 hlogT4 hdec1_x hdec2_x
  exact (mul_le_mul_of_nonneg_left hnorm_tot_le (by positivity)).trans hcomb

private lemma riesz_mean_bound :
    ∃ C_I : ℝ, 0 < C_I ∧ ∀ᶠ x : ℝ in atTop,
      |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, aAF d * (1 - (d : ℝ) / x)| ≤ C_I * x / (Real.log x) ^ 10 := by
  obtain ⟨c_eff, C_F, hc_pos, _, hCF_pos, hrect⟩ := F_ext_rect_bound
  have hc512 : 0 < c_eff / 512 := div_pos hc_pos (by norm_num)
  have hdec1 : Tendsto (fun u : ℝ => u ^ (250 : ℕ) * Real.exp (-(c_eff / 512) * u)) atTop (𝓝 0) := by
    have h := tendsto_pow_mul_exp_neg_zero 250
    have hcomp := h.comp (tendsto_id.const_mul_atTop hc512)
    have hrew : (fun u : ℝ => u ^ (250 : ℕ) * Real.exp (-(c_eff / 512) * u)) =
        fun u : ℝ => ((c_eff / 512) ^ (250 : ℕ))⁻¹ * (((c_eff / 512) * u) ^ (250 : ℕ) * Real.exp (-((c_eff / 512) * u))) := by
      funext u; rw [mul_pow, neg_mul]; field_simp [pow_ne_zero 250 hc512.ne']
    rw [hrew]
    simpa using hcomp.const_mul ((c_eff / 512) ^ (250 : ℕ))⁻¹
  have hdec2 : Tendsto (fun u : ℝ => u ^ (250 : ℕ) * Real.exp (-u)) atTop (𝓝 0) :=
    tendsto_pow_mul_exp_neg_zero 250
  have hev_u : ∀ᶠ u : ℝ in atTop,
      4 ≤ u ∧ 4 ≤ Real.exp u ∧
      u ^ (250 : ℕ) * Real.exp (-(c_eff / 512) * u) ≤ 1 ∧
      u ^ (250 : ℕ) * Real.exp (-u) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (4 : ℝ),
      (Real.tendsto_exp_atTop.eventually_ge_atTop 4),
      hdec1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hdec2.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with u h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hu_tendsto : Tendsto (fun x : ℝ => (Real.log x) ^ ((1 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp Real.tendsto_log_atTop
  refine ⟨2 ^ 19 * (C_F + 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 10), hu_tendsto.eventually hev_u] with x hx_exp hu_all
  obtain ⟨hu4, hT4, hdec1_x, hdec2_x⟩ := hu_all
  have hLx_pos : 0 < Real.log x := by
    have := Real.log_le_log (Real.exp_pos 10) hx_exp; rw [Real.log_exp] at this; linarith
  have hu10 : ((Real.log x) ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) = Real.log x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLx_pos.le]; norm_num
  obtain ⟨hσ_gt, hσ_lt, hF_bd⟩ := hrect (Real.exp ((Real.log x) ^ ((1 : ℝ) / 10))) hT4
  exact riesz_mean_contour_bound hc_pos hCF_pos hx_exp hu4 hu10 hT4 hdec1_x hdec2_x hσ_gt hσ_lt hF_bd

/-
Section 6: Unsmoothing `R(x) → S(x)` and final assembly `theorem OMA.solution`.
-/

private lemma unsmooth_term2_le {x : ℝ} (hx100 : 100 ≤ x) (hLx10 : 10 ≤ Real.log x)
    (hsqrt_le : 60 * (Real.log x) ^ 3 ≤ Real.sqrt x) :
    3 * (x / (6 * (Real.log x) ^ 3) + 1) + 10 * Real.sqrt (2 * x) + 10 ≤ x / (Real.log x) ^ 3 := by
  have hLx_pos : 0 < Real.log x := by linarith
  have hlog3_pos : 0 < (Real.log x) ^ 3 := pow_pos hLx_pos 3
  have h3h : 3 * (x / (6 * (Real.log x) ^ 3)) = (1 / 2 : ℝ) * (x / (Real.log x) ^ 3) := by ring
  have hsq2 : Real.sqrt (2 * x) ≤ 2 * Real.sqrt x := by
    rw [Real.sqrt_mul (by norm_num)]
    have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg x)
  have h10_sq : 10 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hx_eq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
  have h60 : 60 * Real.sqrt x * (Real.log x) ^ 3 ≤ x := by
    calc 60 * Real.sqrt x * (Real.log x) ^ 3
        = Real.sqrt x * (60 * (Real.log x) ^ 3) := by ring
      _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg x)
      _ = x := hx_eq
  have h22 : 20 * Real.sqrt x + 13 ≤ 22 * Real.sqrt x := by linarith
  have hmul : (20 * Real.sqrt x + 13) * (Real.log x) ^ 3 ≤ (1 / 2 : ℝ) * x := by
    calc (20 * Real.sqrt x + 13) * (Real.log x) ^ 3
        ≤ (22 * Real.sqrt x) * (Real.log x) ^ 3 := mul_le_mul_of_nonneg_right h22 hlog3_pos.le
      _ ≤ (30 * Real.sqrt x) * (Real.log x) ^ 3 := by
          have : 0 ≤ Real.sqrt x * (Real.log x) ^ 3 := mul_nonneg (Real.sqrt_nonneg x) hlog3_pos.le
          linarith
      _ = (1 / 2 : ℝ) * (60 * Real.sqrt x * (Real.log x) ^ 3) := by ring
      _ ≤ (1 / 2 : ℝ) * x := mul_le_mul_of_nonneg_left h60 (by norm_num)
  have hsqx : 20 * Real.sqrt x + 13 ≤ (1 / 2 : ℝ) * (x / (Real.log x) ^ 3) := by
    rw [show (1 / 2 : ℝ) * (x / (Real.log x) ^ 3) = ((1 / 2 : ℝ) * x) / (Real.log x) ^ 3 by ring,
        le_div_iff₀ hlog3_pos]
    exact hmul
  linarith

private lemma sum_aAF_bound :
    ∀ᶠ x : ℝ in atTop,
      |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, aAF d| ≤ 2 * x / (Real.log x) ^ 3 := by
  obtain ⟨C_I, hCI_pos, hR_ev⟩ := riesz_mean_bound
  have hlog_ev : ∀ᶠ x : ℝ in atTop,
      10 ≤ Real.log x ∧
      30 * C_I ≤ (Real.log x) ^ 4 ∧
      (Real.log x) ^ 3 ≤ x / 2 ∧
      60 * (Real.log x) ^ 3 ≤ Real.sqrt x := by
    have h1 : ∀ᶠ x : ℝ in atTop, 10 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 10
    have h2 : ∀ᶠ x : ℝ in atTop, 30 * C_I ≤ (Real.log x) ^ 4 :=
      ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp Real.tendsto_log_atTop).eventually_ge_atTop (30 * C_I)
    have h3 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ 3 ≤ x / 2 := by
      have hcomp := (tendsto_pow_mul_exp_neg_zero 3).comp Real.tendsto_log_atTop
      filter_upwards [eventually_gt_atTop (0 : ℝ), hcomp.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx hbd
      simp only [Function.comp_apply, Real.exp_neg, Real.exp_log hx] at hbd
      rw [mul_inv_le_iff₀ hx] at hbd; linarith
    have h4 : ∀ᶠ x : ℝ in atTop, 60 * (Real.log x) ^ 3 ≤ Real.sqrt x := by
      have hcomp := (tendsto_pow_mul_exp_neg_zero 3).comp
        ((Real.tendsto_log_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [eventually_gt_atTop (0 : ℝ), hcomp.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 480))] with x hx hbd
      simp only [Function.comp_apply] at hbd
      have hexp : Real.exp (-(1 / 2 * Real.log x)) = (Real.sqrt x)⁻¹ := by
        rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, mul_comm]
      rw [hexp, mul_pow, mul_inv_le_iff₀ (Real.sqrt_pos.mpr hx)] at hbd
      norm_num at hbd; linarith
    filter_upwards [h1, h2, h3, h4] with x a b c d using ⟨a, b, c, d⟩
  rw [Filter.eventually_atTop] at hR_ev hlog_ev ⊢
  obtain ⟨X₁, hX₁⟩ := hR_ev
  obtain ⟨X₂, hX₂⟩ := hlog_ev
  refine ⟨max (max X₁ X₂) 100, fun x hx => ?_⟩
  have hx1 : X₁ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx2 : X₂ ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx100 : 100 ≤ x := (le_max_right _ _).trans hx
  obtain ⟨hLx10, hCI_le, _, hsqrt_le⟩ := hX₂ x hx2
  have hLx_pos : 0 < Real.log x := by linarith
  let h : ℝ := x / (6 * (Real.log x) ^ 3)
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hh_le_x : h ≤ x := by
    dsimp only [h]
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ (Real.log x) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hR1 := hX₁ x hx1
  have hR2 := hX₁ (x + h) (by linarith)
  let R : ℝ → ℝ := fun u => ∑ d ∈ Finset.Icc 1 ⌊u⌋₊, aAF d * (u - (d : ℝ))
  have hR_eq : ∀ u : ℝ, 0 < u → R u = u * ∑ d ∈ Finset.Icc 1 ⌊u⌋₊, aAF d * (1 - (d : ℝ) / u) := by
    intro u hu
    dsimp only [R]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    field_simp [hu.ne']
  have hR1_bd : |R x| ≤ C_I * x ^ 2 / (Real.log x) ^ 10 := by
    rw [hR_eq x (by linarith), abs_mul, abs_of_pos (by linarith)]
    calc x * |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, aAF d * (1 - (d : ℝ) / x)|
        ≤ x * (C_I * x / (Real.log x) ^ 10) := mul_le_mul_of_nonneg_left hR1 (by linarith)
      _ = C_I * x ^ 2 / (Real.log x) ^ 10 := by ring
  have hR2_bd : |R (x + h)| ≤ 4 * C_I * x ^ 2 / (Real.log x) ^ 10 := by
    rw [hR_eq (x + h) (by linarith), abs_mul, abs_of_pos (by linarith)]
    have hlog_mono : Real.log x ≤ Real.log (x + h) := Real.log_le_log (by linarith) (by linarith)
    have hpow_mono : (Real.log x) ^ 10 ≤ (Real.log (x + h)) ^ 10 := pow_le_pow_left₀ hLx_pos.le hlog_mono 10
    have hxh_sq : (x + h) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    calc (x + h) * |∑ d ∈ Finset.Icc 1 ⌊x + h⌋₊, aAF d * (1 - (d : ℝ) / (x + h))|
        ≤ (x + h) * (C_I * (x + h) / (Real.log (x + h)) ^ 10) := mul_le_mul_of_nonneg_left hR2 (by linarith)
      _ = C_I * (x + h) ^ 2 / (Real.log (x + h)) ^ 10 := by ring
      _ ≤ C_I * (4 * x ^ 2) / (Real.log x) ^ 10 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hxh_sq hCI_pos.le) (by positivity) hpow_mono
      _ = 4 * C_I * x ^ 2 / (Real.log x) ^ 10 := by ring
  have hfl_le : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_mono (by linarith)
  have hfl_ge1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hsplit_Icc : Finset.Icc 1 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊ = Finset.Icc 1 ⌊x + h⌋₊ := by
    ext d; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdisj_Icc : Disjoint (Finset.Icc 1 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊) := by
    rw [Finset.disjoint_left]; intro d ha hb; simp only [Finset.mem_Icc, Finset.mem_Ioc] at ha hb; omega
  have hdiff_R : h * (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, aAF d) =
      (R (x + h) - R x) - ∑ d ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, aAF d * (x + h - (d : ℝ)) := by
    dsimp only [R]
    rw [← hsplit_Icc, Finset.sum_union hdisj_Icc, Finset.mul_sum]
    have hsub : (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, aAF d * (x + h - (d : ℝ))) -
        (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, aAF d * (x - (d : ℝ))) =
        ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, h * aAF d := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    linarith
  have hrem_bd : |∑ d ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, aAF d * (x + h - (d : ℝ))| ≤
      h * (3 * (h + 1) + 10 * Real.sqrt (2 * x) + 10) := by
    have h1 : |∑ d ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, aAF d * (x + h - (d : ℝ))| ≤
        h * ∑ d ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, r2AF d := by
      rw [Finset.mul_sum]
      calc |∑ d ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, aAF d * (x + h - (d : ℝ))|
          ≤ ∑ d ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, |aAF d * (x + h - (d : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, h * r2AF d := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : x < (d : ℝ) := by
              have hlt : ⌊x⌋₊ + 1 ≤ d := (Finset.mem_Ioc.mp hd).1
              have hle : (⌊x⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hlt
              linarith [Nat.lt_floor_add_one x]
            have hd2 : (d : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hd).2
            rw [abs_mul, abs_of_nonneg (show 0 ≤ x + h - (d : ℝ) by linarith)]
            calc |aAF d| * (x + h - (d : ℝ)) ≤ r2AF d * h :=
                  mul_le_mul (abs_aAF_le_r2AF d) (by linarith) (by linarith) (r2AF_nonneg d)
              _ = h * r2AF d := mul_comm _ _
    have h2 := sum_r2AF_Ioc_le ⌊x⌋₊ ⌊x + h⌋₊ hfl_ge1 hfl_le
    have hfl_diff : (⌊x + h⌋₊ : ℝ) - (⌊x⌋₊ : ℝ) ≤ h + 1 := by
      have ha : (⌊x + h⌋₊ : ℝ) ≤ x + h := Nat.floor_le (by linarith)
      have hb : x - 1 ≤ (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
      linarith
    have hsq_le : Real.sqrt (⌊x + h⌋₊ : ℝ) ≤ Real.sqrt (2 * x) := by
      refine Real.sqrt_le_sqrt ?_
      have : (⌊x + h⌋₊ : ℝ) ≤ x + h := Nat.floor_le (by linarith)
      linarith
    calc |∑ d ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, aAF d * (x + h - (d : ℝ))|
        ≤ h * ∑ d ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, r2AF d := h1
      _ ≤ h * (3 * (h + 1) + 10 * Real.sqrt (2 * x) + 10) :=
          mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hh_pos.le
  have hS_bd : h * |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, aAF d| ≤
      5 * C_I * x ^ 2 / (Real.log x) ^ 10 + h * (3 * (h + 1) + 10 * Real.sqrt (2 * x) + 10) := by
    have hEq : h * |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, aAF d| = |h * ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, aAF d| := by
      rw [abs_mul, abs_of_pos hh_pos]
    rw [hEq, hdiff_R]
    calc |(R (x + h) - R x) - ∑ d ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, aAF d * (x + h - (d : ℝ))|
        ≤ |R (x + h) - R x| + |∑ d ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, aAF d * (x + h - (d : ℝ))| := abs_sub _ _
      _ ≤ (|R (x + h)| + |R x|) + h * (3 * (h + 1) + 10 * Real.sqrt (2 * x) + 10) :=
          add_le_add (abs_sub _ _) hrem_bd
      _ ≤ 5 * C_I * x ^ 2 / (Real.log x) ^ 10 + h * (3 * (h + 1) + 10 * Real.sqrt (2 * x) + 10) := by
          have : 4 * C_I * x ^ 2 / (Real.log x) ^ 10 + C_I * x ^ 2 / (Real.log x) ^ 10 =
              5 * C_I * x ^ 2 / (Real.log x) ^ 10 := by ring
          linarith
  have hdiv := (le_div_iff₀' hh_pos).mpr hS_bd
  rw [add_div, mul_div_cancel_left₀ _ hh_pos.ne'] at hdiv
  have hT1 : (5 * C_I * x ^ 2 / (Real.log x) ^ 10) / h ≤ x / (Real.log x) ^ 3 := by
    dsimp only [h]
    have hrew : (5 * C_I * x ^ 2 / (Real.log x) ^ 10) / (x / (6 * (Real.log x) ^ 3)) =
        (30 * C_I / (Real.log x) ^ 4) * (x / (Real.log x) ^ 3) := by
      field_simp [hLx_pos.ne', (show x ≠ 0 by linarith)]; ring
    rw [hrew]
    have h1 : 30 * C_I / (Real.log x) ^ 4 ≤ 1 := (div_le_one (by positivity)).mpr hCI_le
    calc (30 * C_I / (Real.log x) ^ 4) * (x / (Real.log x) ^ 3)
        ≤ 1 * (x / (Real.log x) ^ 3) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = x / (Real.log x) ^ 3 := one_mul _
  have hT2 : 3 * (h + 1) + 10 * Real.sqrt (2 * x) + 10 ≤ x / (Real.log x) ^ 3 :=
    unsmooth_term2_le hx100 hLx10 hsqrt_le
  have h2x : x / (Real.log x) ^ 3 + x / (Real.log x) ^ 3 = 2 * x / (Real.log x) ^ 3 := by ring
  linarith

end Landau4PntH1

theorem OMA.solution : OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R2_H1_R1.H1 := by
  dsimp only [OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R2_H1_R1.H1]
  have hev := Landau4PntH1.sum_aAF_bound
  rw [Filter.eventually_atTop] at hev ⊢
  obtain ⟨X₀, hX₀⟩ := hev
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max X₀ 100)
  refine ⟨max K₀ 1000, fun k hk j hj1 hj2 => ?_⟩
  have hkK : K₀ ≤ k := (le_max_left _ _).trans hk
  have hk1000 : 1000 ≤ k := (le_max_right _ _).trans hk
  have h2k_ge_k : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    exact_mod_cast this.le
  have h2k_ge_X0 : X₀ ≤ (2 : ℝ) ^ k := by
    have h1 : X₀ ≤ max X₀ 100 := le_max_left _ _
    have h2 : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkK
    linarith
  have hj_ge_X0 : X₀ ≤ (j : ℝ) := h2k_ge_X0.trans (by exact_mod_cast hj1)
  have hbd1 := hX₀ ((2 : ℝ) ^ k) h2k_ge_X0
  have hbd2 := hX₀ (j : ℝ) hj_ge_X0
  have hfl1 : ⌊(2 : ℝ) ^ k⌋₊ = 2 ^ k := by
    have hEq : (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) := by norm_cast
    rw [hEq, Nat.floor_natCast]
  have hfl2 : ⌊(j : ℝ)⌋₊ = j := Nat.floor_natCast j
  rw [hfl1] at hbd1
  rw [hfl2] at hbd2
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have he1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [← Real.exp_le_exp, Real.exp_log two_pos]
    exact h1
  have hlog_2k : (k : ℝ) / 2 ≤ Real.log ((2 : ℝ) ^ k) := by
    rw [Real.log_pow]; nlinarith
  have hlog_j : (k : ℝ) / 2 ≤ Real.log (j : ℝ) :=
    hlog_2k.trans (Real.log_le_log (by positivity) (by exact_mod_cast hj1))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1 : |∑ d ∈ Finset.Icc 1 (2 ^ k), Landau4PntH1.aAF d| ≤ 16 * (2 : ℝ) ^ k / (k : ℝ) ^ 3 := by
    have hpow : ((k : ℝ) / 2) ^ 3 ≤ (Real.log ((2 : ℝ) ^ k)) ^ 3 := pow_le_pow_left₀ (by positivity) hlog_2k 3
    calc |∑ d ∈ Finset.Icc 1 (2 ^ k), Landau4PntH1.aAF d|
        ≤ 2 * (2 : ℝ) ^ k / (Real.log ((2 : ℝ) ^ k)) ^ 3 := hbd1
      _ ≤ 2 * (2 : ℝ) ^ k / ((k : ℝ) / 2) ^ 3 := div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ = 16 * (2 : ℝ) ^ k / (k : ℝ) ^ 3 := by ring
  have h2 : |∑ d ∈ Finset.Icc 1 j, Landau4PntH1.aAF d| ≤ 32 * (2 : ℝ) ^ k / (k : ℝ) ^ 3 := by
    have hpow : ((k : ℝ) / 2) ^ 3 ≤ (Real.log (j : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hlog_j 3
    have hj_le : (j : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
      have : (j : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hj2
      rw [pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this; linarith
    calc |∑ d ∈ Finset.Icc 1 j, Landau4PntH1.aAF d|
        ≤ 2 * (j : ℝ) / (Real.log (j : ℝ)) ^ 3 := hbd2
      _ ≤ 2 * (2 * (2 : ℝ) ^ k) / ((k : ℝ) / 2) ^ 3 :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hpow
      _ = 32 * (2 : ℝ) ^ k / (k : ℝ) ^ 3 := by ring
  have hdiff : |(∑ d ∈ Finset.Icc 1 j, Landau4PntH1.aAF d) - ∑ d ∈ Finset.Icc 1 (2 ^ k), Landau4PntH1.aAF d| ≤
      (2 : ℝ) ^ k / (16 * (k : ℝ)) := by
    have htri := abs_sub (∑ d ∈ Finset.Icc 1 j, Landau4PntH1.aAF d) (∑ d ∈ Finset.Icc 1 (2 ^ k), Landau4PntH1.aAF d)
    have hsum48 : 32 * (2 : ℝ) ^ k / (k : ℝ) ^ 3 + 16 * (2 : ℝ) ^ k / (k : ℝ) ^ 3 = 48 * (2 : ℝ) ^ k / (k : ℝ) ^ 3 := by ring
    have h48_le : 48 * (2 : ℝ) ^ k / (k : ℝ) ^ 3 ≤ (2 : ℝ) ^ k / (16 * (k : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hk_r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
      have hk2 : (48 * 16 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have h768 : (48 * 16 : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 3 := by
        calc (48 * 16 : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 2 * (k : ℝ) := mul_le_mul_of_nonneg_right hk2 hk_pos.le
          _ = (k : ℝ) ^ 3 := by ring
      have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      calc 48 * (2 : ℝ) ^ k * (16 * (k : ℝ)) = (2 : ℝ) ^ k * ((48 * 16 : ℝ) * (k : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ k * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h768 h2k_nn
    linarith
  have hlo := (abs_le.mp hdiff).1
  simpa [Landau4PntH1.aAF, Landau4PntH1.rho, neg_div] using hlo
