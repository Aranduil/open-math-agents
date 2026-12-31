import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1
import Mathlib

section
/-!
Bound the nonzero Fourier term using squarefree zero factors and the dyadic rank-three pair mass.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace TypeIIIMovingCompletion
section
open Filter Finset Real
open scoped Classical Topology BigOperators
open scoped SchwartzMap FourierTransform
private structure CompletionData : Prop where
  euler : ∀ D:ℕ,NeZero D→Squarefree D→∀ a b c:ℕ,D∣a*b*c→
    ‖∏ p∈D.primeFactors,
    let e(t:ℕ):ℕ:=if ((t:ℤ):ZMod p)=0 then 1 else 0;
    let z:=e a+e b+e c;
    (-1:ℂ)^(3-z)*((p:ℂ)-1)^(z-1)‖≤
    (a.gcd D:ℝ)*(b.gcd D:ℝ)*(c.gcd D:ℝ)/(D:ℝ)
  pair : ∀ κ:ℝ,0<κ→κ≤1/1000→∃ C>0,
    ∀ {x t d μ:ℝ},1≤x→1/3≤t→t≤2/5→d≤(2-t)/3-κ-t→μ≤κ+κ/100→
    ∀ (R P T:Finset ℕ)(Y Q M:ℕ),1≤Y→1≤Q→1≤M→
    (Y:ℝ)≤x^d→(Q:ℝ)≤x^t→(M:ℝ)≤x^μ→R.card≤Y→T.card≤M→
    (∀ r∈R,0<r∧r≤Y∧r≤Q∧Squarefree r)→
    (∀ q∈P,q.Prime∧q≤Q∧(Q:ℝ)/2≤(q:ℝ))→
    ∀ {H:ℝ},1≤H→H≤(Q:ℝ)^2→H≤x^(3*t+3*d+μ-1+7*(κ/1000))→
    ∀ (A B:ℤ)(w:ℕ→ℕ→ℕ→ℂ),(∀ r∈R,∀ q∈P,∀ m∈T,‖w r q m‖≤1)→
    let f:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
    let L(r q m:ℕ):=q.Coprime r∧m.Coprime (r*q)∧IsUnit (A:ZMod (r*q))∧IsUnit (B:ZMod (r*q));
    let W(r q m:ℕ):=@ite ℂ (L r q m) (Classical.propDecidable _) (w r q m) 0;
    let U(r q m:ℕ):=@dite (ZMod (r*q))ˣ (L r q m) (Classical.propDecidable _) (fun h=>h.2.2.1.unit/h.2.2.2.unit/ZMod.unitOfCoprime m h.2.1) (fun _=>1);
    let K(r q m h:ℕ):ℂ:=
    let n:=r*q;
    if hn:n≠0 then
    letI : NeZero n:=⟨hn⟩;
    if h.Coprime n then
    (n:ℂ)⁻¹*∑ u:(ZMod n)ˣ,∑ v:(ZMod n)ˣ,
    ZMod.stdAddChar ((u:ZMod n)+(v:ZMod n)+((U r q m:ZMod n)*(h:ZMod n))*(↑(u*v)⁻¹:ZMod n))
    else 0 else 0;
    (∑ r∈R,∑ a∈P ×ˢ T,∑ b∈P ×ˢ T,‖W r a.1 a.2*W r b.1 b.2‖*
    ‖∑ h∈Finset.Icc 0 ⌈3*H⌉₊,(f ((h:ℝ)/H):ℂ)*(K r a.1 a.2 h*star (K r b.1 b.2 h))‖)≤
    C*((Q:ℝ)*M)*x^(1-κ/3)
end
namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
namespace H1Transfer.TypeIII
end H1Transfer.TypeIII
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean -/
section
/-
Source: https://github.com/subfish-zhou/goldbach-lean
Commit: 9d4c3a4010d42aedd9e7231bf94386019cfffccc
Original path: MathlibNt/AnalyticNumberTheory/LargeSieve/LiLiuPrereqFouvryDivisorMean.lean
License: Apache-2.0; see the adjacent vendor root LICENSE.
Vendored for the H2 distribution investigation. Original proof body unchanged.
-/


/-!
# Fixed-order divisor means and coefficient square sums

The actual ordered divisor function is the Dirichlet convolution power `ζ ^ k`.
The mean estimate uses only the elementary hyperbola identity and the harmonic
sum bound. The square majorant is unrestricted: no squarefree support is needed.
-/

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

/-- The ordered `k`-fold divisor function, with the usual value zero at zero. -/
noncomputable def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k

@[simp] theorem fouvryTau_zero (k : ℕ) : fouvryTau k 0 = 0 :=
  ArithmeticFunction.map_zero

theorem fouvryTau_multiplicative (k : ℕ) : (fouvryTau k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow

@[simp] theorem fouvryTau_one (k : ℕ) : fouvryTau k 1 = 1 :=
  (fouvryTau_multiplicative k).map_one

theorem fouvryTau_order_one {n : ℕ} (hn : n ≠ 0) : fouvryTau 1 n = 1 := by
  simp [fouvryTau, ArithmeticFunction.zeta_apply, hn]

theorem fouvryTau_succ (k n : ℕ) :
    fouvryTau (k + 1) n = ∑ d ∈ n.divisors, fouvryTau k d := by
  exact ArithmeticFunction.coe_mul_zeta_apply (f := fouvryTau k)

theorem fouvryTau_two (n : ℕ) : fouvryTau 2 n = n.divisors.card := by
  rw [show 2 = 1 + 1 from rfl, fouvryTau_succ]
  trans ∑ _d ∈ n.divisors, 1
  · exact sum_congr rfl (fun d hd => fouvryTau_order_one (Nat.pos_of_mem_divisors hd).ne')
  · simp

theorem fouvryTau_prime_pow {p : ℕ} (hp : p.Prime) (k a : ℕ) :
    fouvryTau k (p ^ a) = k.multichoose a := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ a =>
      simp [fouvryTau, hp.ne_one]
  | succ k ih =>
    rw [fouvryTau_succ, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
    rw [show k + 1 + a - 1 = a + k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)

private theorem multichoose_step (k a : ℕ) :
    k.multichoose (a + 1) * (a + 1) = k.multichoose a * (k + a) := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    simp only [Nat.multichoose_eq]
    rw [show k + 1 + (a + 1) - 1 = k + a + 1 by omega,
      show k + 1 + a - 1 = k + a by omega,
      show k + 1 + a = k + a + 1 by omega]
    exact (Nat.add_one_mul_choose_eq (k + a) a).symm.trans (Nat.mul_comm _ _)

private theorem multichoose_mul_le (k l a : ℕ) :
    k.multichoose a * l.multichoose a ≤ (k * l).multichoose a := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    cases l with
    | zero => cases a <;> simp
    | succ l =>
    induction a with
    | zero => simp
    | succ a ih =>
      have hstep := multichoose_step (k + 1) a
      have hstep' := multichoose_step (l + 1) a
      have hstep'' := multichoose_step ((k + 1) * (l + 1)) a
      have hratio : (k + 1 + a) * (l + 1 + a) ≤
          ((k + 1) * (l + 1) + a) * (a + 1) := by
        nlinarith [Nat.zero_le (a * k * l)]
      apply le_of_mul_le_mul_right (a := (a + 1) ^ 2) _ (by positivity)
      calc
        (k + 1).multichoose (a + 1) * (l + 1).multichoose (a + 1) * (a + 1) ^ 2 =
            ((k + 1).multichoose a * (l + 1).multichoose a) *
              ((k + 1 + a) * (l + 1 + a)) := by
              calc
                _ = ((k + 1).multichoose (a + 1) * (a + 1)) *
                    ((l + 1).multichoose (a + 1) * (a + 1)) := by ring
                _ = _ := by rw [hstep, hstep']; ring
        _ ≤ ((k + 1) * (l + 1)).multichoose a *
            (((k + 1) * (l + 1) + a) * (a + 1)) := Nat.mul_le_mul ih hratio
        _ = ((k + 1) * (l + 1)).multichoose (a + 1) * (a + 1) ^ 2 := by
              rw [← mul_assoc, ← hstep'']
              ring
        _ ≤ _ := le_rfl

/-- Products of divisor coefficients are dominated with explicit multiplied
order. This holds without any squarefree restriction. -/
theorem fouvryTau_mul_le (k l n : ℕ) :
    fouvryTau k n * fouvryTau l n ≤ fouvryTau (k * l) n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [(fouvryTau_multiplicative k).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative l).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative (k * l)).multiplicative_factorization _ hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  simp only [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  exact multichoose_mul_le _ _ _

/-- The sharp fixed-order square majorant holds for every integer, not merely
for squarefree integers. -/
theorem fouvryTau_sq_le (k n : ℕ) : fouvryTau k n ^ 2 ≤ fouvryTau (k ^ 2) n := by
  simpa only [pow_two] using fouvryTau_mul_le k k n

/-- All integral moments have an explicit divisor-function majorant. The
nonzero hypothesis is needed only for the zeroth moment. -/
theorem fouvryTau_pow_le (k r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    fouvryTau k n ^ r ≤ fouvryTau (k ^ r) n := by
  induction r with
  | zero => simp [fouvryTau_order_one hn]
  | succ r ih =>
    calc
      _ = fouvryTau k n ^ r * fouvryTau k n := pow_succ _ _
      _ ≤ fouvryTau (k ^ r) n * fouvryTau k n := Nat.mul_le_mul_right _ ih
      _ ≤ fouvryTau (k ^ r * k) n := fouvryTau_mul_le _ _ _
      _ = _ := by rw [pow_succ]

/-- A divisor-sum consequence of `∑ d ∣ n, φ(d) = n`. -/
theorem le_totient_mul_fouvryTau_two (n : ℕ) :
    n ≤ n.totient * fouvryTau 2 n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = n.totient * fouvryTau 2 n := by simp [fouvryTau_two, Nat.mul_comm]

/-- Replace a totient denominator by an ordinary reciprocal while doubling
the fixed divisor order. -/
theorem fouvryTau_div_totient_le (k n : ℕ) :
    (fouvryTau k n : ℝ) / n.totient ≤ (fouvryTau (2 * k) n : ℝ) / n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hφpos : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbound : (n : ℝ) ≤ (n.totient : ℝ) * fouvryTau 2 n := by
    exact_mod_cast le_totient_mul_fouvryTau_two n
  have hprod : (fouvryTau 2 n : ℝ) * fouvryTau k n ≤ fouvryTau (2 * k) n := by
    exact_mod_cast fouvryTau_mul_le 2 k n
  apply (div_le_div_iff₀ hφpos hnpos).mpr
  calc
    (fouvryTau k n : ℝ) * n ≤
        (fouvryTau k n : ℝ) * (n.totient * (fouvryTau 2 n : ℝ)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((fouvryTau 2 n : ℝ) * fouvryTau k n) * n.totient := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod hφpos.le

private noncomputable def reciprocalSum (N : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 N, (d : ℝ)⁻¹

private theorem reciprocalSum_nonneg (N : ℕ) : 0 ≤ reciprocalSum N :=
  Finset.sum_nonneg (fun _ _ => by positivity)

private theorem reciprocalSum_mono {M N : ℕ} (h : M ≤ N) :
    reciprocalSum M ≤ reciprocalSum N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right h)
    (fun _ _ _ => by positivity)

private theorem reciprocalSum_le_log (N : ℕ) :
    reciprocalSum N ≤ 1 + Real.log N := by
  convert harmonic_le_one_add_log N using 1
  have heq : Ioc 0 N = Icc 1 N := by ext; simp only [mem_Ioc, mem_Icc]; omega
  simp [reciprocalSum, harmonic_eq_sum_Icc, heq]

private noncomputable def reciprocalTau (k : ℕ) : ArithmeticFunction ℝ where
  toFun n := (fouvryTau k n : ℝ) / n
  map_zero' := by simp

private theorem reciprocalTau_succ (k : ℕ) :
    reciprocalTau (k + 1) = reciprocalTau k * reciprocalTau 1 := by
  ext n
  change (fouvryTau (k + 1) n : ℝ) / n = _
  rw [show fouvryTau (k + 1) = fouvryTau k * fouvryTau 1 by
    change ArithmeticFunction.zeta ^ (k + 1) =
      ArithmeticFunction.zeta ^ k * ArithmeticFunction.zeta ^ 1
    rw [pow_one, pow_succ]]
  rw [ArithmeticFunction.mul_apply, Nat.cast_sum, sum_div, ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro d hd
  have heq : (n : ℝ) = (d.1 : ℝ) * d.2 := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hd).1.symm
  change ((fouvryTau k d.1 * fouvryTau 1 d.2 : ℕ) : ℝ) / n =
    ((fouvryTau k d.1 : ℝ) / d.1) * ((fouvryTau 1 d.2 : ℝ) / d.2)
  rw [heq, Nat.cast_mul, div_mul_div_comm]

private theorem sum_reciprocalTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, reciprocalTau k n) ≤ reciprocalSum N ^ k := by
  induction k with
  | zero =>
    simp only [reciprocalTau, fouvryTau, pow_zero, ArithmeticFunction.one_apply]
    simp [ite_div]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [reciprocalTau_succ, ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N ×ˢ Ioc 0 N, reciprocalTau k d.1 * reciprocalTau 1 d.2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun d _ _ => by
            change 0 ≤ ((fouvryTau k d.1 : ℝ) / d.1) *
              ((fouvryTau 1 d.2 : ℝ) / d.2)
            positivity)
      _ = (∑ d ∈ Ioc 0 N, reciprocalTau k d) * reciprocalSum N := by
        rw [sum_product, reciprocalSum, sum_mul_sum]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro e he
        change _ * ((fouvryTau 1 e : ℝ) / e) = _ * (e : ℝ)⁻¹
        rw [fouvryTau_order_one (mem_Ioc.mp he).1.ne', Nat.cast_one, one_div]
      _ ≤ reciprocalSum N ^ (k + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (reciprocalSum_nonneg _)


/-- Reciprocal divisor means at a real endpoint. -/
theorem sum_fouvryTau_div_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n) ≤ (1 + Real.log x) ^ k := by
  have heq : reciprocalSum ⌊x⌋₊ = (harmonic ⌊x⌋₊ : ℝ) := by
    have hI : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
      ext; simp only [mem_Ioc, mem_Icc]; omega
    simp [reciprocalSum, harmonic_eq_sum_Icc, hI]
  exact (sum_reciprocalTau_le k ⌊x⌋₊).trans
    (pow_le_pow_left₀ (reciprocalSum_nonneg _)
      (heq ▸ harmonic_floor_le_one_add_log x hx) _)

/-- A global totient-weighted divisor mean, with no order-dependent
implicit constant. -/
theorem sum_fouvryTau_div_totient_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n.totient) ≤
      (1 + Real.log x) ^ (2 * k) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (2 * k) n : ℝ) / n :=
      sum_le_sum (fun n _ => fouvryTau_div_totient_le k n)
    _ ≤ _ := sum_fouvryTau_div_le_real _ hx


private theorem sum_fouvryTau_le_harmonic (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * reciprocalSum N ^ k := by
  induction k generalizing N with
  | zero =>
    simp only [zero_add, pow_zero, mul_one]
    have : ∑ n ∈ Ioc 0 N, fouvryTau 1 n = N := by
      simpa [fouvryTau] using ArithmeticFunction.sum_Ioc_zeta N
    exact_mod_cast this.le
  | succ k ih =>
    have hrec : ∑ n ∈ Ioc 0 N, fouvryTau (k + 1 + 1) n =
        ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / d), fouvryTau (k + 1) n := by
      change (∑ n ∈ Ioc 0 N,
        (ArithmeticFunction.zeta ^ (k + 1 + 1)) n) = _
      rw [pow_succ', ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      apply sum_congr rfl
      intro d hd
      rw [ArithmeticFunction.zeta_apply_ne (mem_Ioc.mp hd).1.ne', one_mul]
      rfl
    rw [show (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1 + 1) n : ℝ)) =
        ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / d), (fouvryTau (k + 1) n : ℝ) by
          exact_mod_cast hrec]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N, (N / d : ℕ) * reciprocalSum (N / d) ^ k :=
        sum_le_sum (fun d _ => ih (N / d))
      _ ≤ ∑ d ∈ Ioc 0 N, ((N : ℝ) / d) * reciprocalSum N ^ k := by
        apply sum_le_sum
        intro d hd
        apply mul_le_mul
        · exact Nat.cast_div_le
        · exact pow_le_pow_left₀ (reciprocalSum_nonneg _) (reciprocalSum_mono (Nat.div_le_self _ _)) _
        · exact pow_nonneg (reciprocalSum_nonneg _) _
        · positivity
      _ = N * reciprocalSum N ^ (k + 1) := by
        simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, reciprocalSum, pow_succ]
        ring

/-- The global mean has logarithm exponent exactly one less than the order. -/
theorem sum_fouvryTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * (1 + Real.log N) ^ k := by
  refine (sum_fouvryTau_le_harmonic k N).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (reciprocalSum_nonneg _) (reciprocalSum_le_log _) _) (by positivity)

/-- Real-endpoint form, uniform in `x`, with the order kept explicit. -/
theorem sum_fouvryTau_le_real {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ)) ≤
      x * (1 + Real.log x) ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hlog : 1 + Real.log (⌊x⌋₊ : ℝ) ≤ 1 + Real.log x := by
    have := Real.log_le_log (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega))
      (Nat.floor_le (by linarith : 0 ≤ x))
    linarith
  have hnonneg : 0 ≤ 1 + Real.log (⌊x⌋₊ : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ⌊x⌋₊ by exact_mod_cast hfloor)
    linarith
  simpa only [Nat.succ_sub_one] using
    (sum_fouvryTau_le j ⌊x⌋₊).trans
      (mul_le_mul (Nat.floor_le (by linarith)) (pow_le_pow_left₀ hnonneg hlog j)
        (pow_nonneg hnonneg j) (by linarith : 0 ≤ x))

/-- Every fixed integral moment has a global logarithmic bound. -/
theorem sum_fouvryTau_pow_le_real {k : ℕ} (hk : 1 ≤ k) (r : ℕ)
    {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) ^ r) ≤
      x * (1 + Real.log x) ^ (k ^ r - 1) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (k ^ r) n : ℝ) := by
      apply sum_le_sum
      intro n hn
      exact_mod_cast fouvryTau_pow_le k r (mem_Ioc.mp hn).1.ne'
    _ ≤ _ := sum_fouvryTau_le_real (Nat.one_le_pow r k hk) hx

/-- Unrestricted second moment with logarithm exponent `k² - 1`. -/
theorem sum_fouvryTau_sq_le_real {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) ^ 2) ≤
      x * (1 + Real.log x) ^ (k ^ 2 - 1) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (k ^ 2) n : ℝ) := by
      apply sum_le_sum
      intro n _
      exact_mod_cast fouvryTau_sq_le k n
    _ ≤ _ := sum_fouvryTau_le_real (by nlinarith) hx

/-- The coefficient square sum required by dispersion, for arbitrary finite
support and signed coefficients dominated by the actual divisor function. -/
theorem sum_alpha_sq_le_fouvryTau {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x)
    (S : Finset ℕ) (hS : S ⊆ Ioc 0 ⌊x⌋₊) (α : ℕ → ℝ)
    (hα : ∀ n ∈ S, |α n| ≤ (fouvryTau k n : ℝ)) :
    (∑ n ∈ S, α n ^ 2) ≤ x * (1 + Real.log x) ^ (k ^ 2 - 1) := by
  calc
    _ ≤ ∑ n ∈ S, (fouvryTau k n : ℝ) ^ 2 := by
      apply sum_le_sum
      intro n hn
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (α n)) (hα n hn) 2
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := sum_fouvryTau_sq_le_real hk hx

/-- Direct dyadic alpha payment; the constant is independent of the scale,
the finite support, and the coefficients. -/
theorem sum_alpha_sq_dyadic_le {k : ℕ} (hk : 1 ≤ k) {M : ℝ} (hM : 1 ≤ M)
    (S : Finset ℕ) (hS : ∀ n ∈ S, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * M)
    (α : ℕ → ℝ) (hα : ∀ n ∈ S, |α n| ≤ (fouvryTau k n : ℝ)) :
    (∑ n ∈ S, α n ^ 2) ≤ 2 * M * (1 + Real.log (2 * M)) ^ (k ^ 2 - 1) := by
  apply sum_alpha_sq_le_fouvryTau hk (by linarith : 1 ≤ 2 * M) S _ α hα
  intro n hn
  have h := hS n hn
  apply mem_Ioc.mpr
  constructor
  · have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  · exact Nat.le_floor h.2

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothCutoff -/
section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private def dyadicBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
private def dyadicCutoff (x : ℝ) : ℝ := dyadicBump x
theorem dyadicCutoff_nonneg (x : ℝ) : 0 ≤ dyadicCutoff x :=
  dyadicBump.nonneg
theorem dyadicCutoff_eq_one {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    dyadicCutoff x = 1 := by
  apply dyadicBump.one_of_mem_closedBall
  change |x - 3 / 2| ≤ 1 / 2
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]
private def scaledDyadicCutoff (M x : ℝ) : ℝ := dyadicCutoff (x / M)
theorem scaledDyadicCutoff_nonneg (M x : ℝ) : 0 ≤ scaledDyadicCutoff M x :=
  dyadicCutoff_nonneg _
theorem scaledDyadicCutoff_eq_one {M x : ℝ} (hM : 0 < M)
    (hx : x ∈ Icc M (2 * M)) : scaledDyadicCutoff M x = 1 := by
  apply dyadicCutoff_eq_one
  exact ⟨(le_div_iff₀ hM).mpr (by simpa using hx.1),
    (div_le_iff₀ hM).mpr hx.2⟩
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryArithmeticPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private def dyadicCutoffNatSupport (M : ℝ) : Finset ℕ :=
  Finset.Icc 0 (Nat.ceil (3 * M))
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H1BTypeIIILogAbsorption -/
section
noncomputable section
namespace H1Tail.TypeIII
theorem powerSaving_absorbs_logLoss {σ : ℝ} (hσ : 0 < σ) (A C : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x : ℝ}, 1 ≤ x →
      x^(1-σ)*(1+Real.log x)^C ≤ K*x/(1+Real.log x)^A := by
  let n := A+C
  let d : ℝ := σ/((n : ℝ)+1)
  let K : ℝ := (1+d⁻¹)^n
  have hd : 0 < d := by dsimp only [d]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro x hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hx₁ : (1 : ℝ) ≤ x^d := Real.one_le_rpow hx hd.le
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx₀ d)
  rw [Real.log_rpow hx₀] at hl
  have hlog : Real.log x ≤ x^d/d := (le_div_iff₀ hd).mpr (by linarith)
  have hL : 0 < 1+Real.log x := by linarith [Real.log_nonneg hx]
  have hbase : 1+Real.log x ≤ (1+d⁻¹)*x^d := by
    simpa only [add_mul, one_mul, div_eq_mul_inv, mul_comm (d⁻¹)] using add_le_add hx₁ hlog
  have hdeg : d*(n : ℝ) ≤ σ := by
    change (σ/((n : ℝ)+1))*(n : ℝ) ≤ σ
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < (n : ℝ)+1 by positivity)).mpr
    nlinarith
  have hmon : (x^d)^n ≤ x^σ := by
    have he : (x^d)^n = x^(d*(n : ℝ)) := by
      rw [Real.rpow_mul hx₀.le, Real.rpow_natCast]
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_le hx hdeg
  have hpow : (1+Real.log x)^n ≤ K*x^σ := by
    calc
      _ ≤ ((1+d⁻¹)*x^d)^n := pow_le_pow_left₀ hL.le hbase n
      _ = K*(x^d)^n := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmon hK.le
  apply (le_div_iff₀ (pow_pos hL A)).mpr
  calc
    _ = x^(1-σ)*(1+Real.log x)^n := by
      simp only [n, pow_add]; ring
    _ ≤ x^(1-σ)*(K*x^σ) := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx₀.le _)
    _ = K*x := by
      have hp : x^(1-σ)*x^σ = x := by
        rw [← Real.rpow_add hx₀, sub_add_cancel, Real.rpow_one]
      rw [mul_left_comm (x^(1-σ)), hp]
end H1Tail.TypeIII
end
end
/- H1BTypeIIICompletionCRT -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
variable {m n : ℕ}
theorem completedStdAddChar_norm {k : ℕ} [NeZero k] (z : ZMod k) :
    ‖ZMod.stdAddChar z‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _
private abbrev CompletionIntegerUnit (n : ℕ) (z : ℤ) :=
  {u : (ZMod n)ˣ // (u : ZMod n) = (z : ZMod n)}
private def CompletionIntegerUnit.ofIsUnit {k : ℕ} {z : ℤ} (h : IsUnit (z : ZMod k)) :
    CompletionIntegerUnit k z := ⟨h.unit, h.unit_spec⟩
private theorem stdAddChar_lift_fst [NeZero m] [NeZero n] [NeZero (m*n)] (u : ℕ) :
    ZMod.stdAddChar (↑(n*u) : ZMod (m*n)) = ZMod.stdAddChar (u : ZMod m) := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  simp only [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  simp only [Nat.cast_mul]
  congr 1
  field_simp [hm, hn] <;> ring
private theorem stdAddChar_lift_snd [NeZero m] [NeZero n] [NeZero (m*n)] (u : ℕ) :
    ZMod.stdAddChar (↑(m*u) : ZMod (m*n)) = ZMod.stdAddChar (u : ZMod n) := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  simp only [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  simp only [Nat.cast_mul]
  congr 1
  field_simp [hm, hn] <;> ring
theorem stdAddChar_crt [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (z : ZMod (m*n)) :
    ZMod.stdAddChar z =
      ZMod.stdAddChar ((ZMod.chineseRemainder h z).1 * (n : ZMod m)⁻¹) *
      ZMod.stdAddChar ((ZMod.chineseRemainder h z).2 * (m : ZMod n)⁻¹) := by
  let e := ZMod.chineseRemainder h
  let x := (e z).1 * (n : ZMod m)⁻¹
  let y := (e z).2 * (m : ZMod n)⁻¹
  have hx : (n : ZMod m)*x = (e z).1 := by
    calc
      _ = (e z).1 * ((n : ZMod m) * (n : ZMod m)⁻¹) := by dsimp only [x]; ac_rfl
      _ = _ := by rw [ZMod.coe_mul_inv_eq_one n h.symm, mul_one]
  have hy : (m : ZMod n)*y = (e z).2 := by
    calc
      _ = (e z).2 * ((m : ZMod n) * (m : ZMod n)⁻¹) := by dsimp only [y]; ac_rfl
      _ = _ := by rw [ZMod.coe_mul_inv_eq_one m h, mul_one]
  have hz : z = (↑(n*x.val) : ZMod (m*n)) + (↑(m*y.val) : ZMod (m*n)) := by
    apply e.injective
    simp only [map_add, map_mul, map_natCast, Nat.cast_mul]
    apply Prod.ext
    · change (e z).1 = (n : ZMod m) * (x.val : ZMod m) + (m : ZMod m) * (y.val : ZMod m)
      simpa only [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero] using hx.symm
    · change (e z).2 = (n : ZMod n) * (x.val : ZMod n) + (m : ZMod n) * (y.val : ZMod n)
      simpa only [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, zero_add] using hy.symm
  calc
    ZMod.stdAddChar z =
      ZMod.stdAddChar (↑(n*x.val) : ZMod (m*n)) *
        ZMod.stdAddChar (↑(m*y.val) : ZMod (m*n)) := by
      rw [← AddChar.map_add_eq_mul, ← hz]
    _ = _ := by
      simp only [stdAddChar_lift_fst, stdAddChar_lift_snd, ZMod.natCast_zmod_val, x, y, e]
private def completedUnitsCRT (h : m.Coprime n) : (ZMod (m*n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits
theorem completedUnitsCRT_fst (h : m.Coprime n) (b : (ZMod (m*n))ˣ) :
    (↑(completedUnitsCRT h b).1 : ZMod m) =
      (ZMod.chineseRemainder h (b : ZMod (m*n))).1 := rfl
theorem completedUnitsCRT_snd (h : m.Coprime n) (b : (ZMod (m*n))ˣ) :
    (↑(completedUnitsCRT h b).2 : ZMod n) =
      (ZMod.chineseRemainder h (b : ZMod (m*n))).2 := rfl
end H1Tail.TypeIII
end
end
/- H1BTypeIIICompletionRankCRT -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
open H1Transfer.TypeIII
private def rankThreeArgument {k : ℕ} (a : ZMod k) (u v : (ZMod k)ˣ) : ZMod k :=
  (u : ZMod k) + (v : ZMod k) + a * (↑(u*v)⁻¹ : ZMod k)
private def compositeRankThree {k : ℕ} [NeZero k] (a : ZMod k) : ℂ :=
  (k : ℂ)⁻¹ * ∑ u : (ZMod k)ˣ, ∑ v : (ZMod k)ˣ, ZMod.stdAddChar (rankThreeArgument a u v)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIThreeAxis -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
variable {n : ℕ} [NeZero n]
private def threeAxisTransform (a : (ZMod n)ˣ) (h₁ h₂ h₃ : ZMod n) : ℂ :=
  ∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ,
    ZMod.stdAddChar (h₁ * (u : ZMod n) + h₂ * (v : ZMod n) +
      (↑(a * (u*v)⁻¹) : ZMod n) * h₃)
private def unitRamanujan (h : ZMod n) : ℂ :=
  ∑ u : (ZMod n)ˣ, ZMod.stdAddChar (h * (u : ZMod n))
theorem threeAxisTransform_last_zero (a : (ZMod n)ˣ) (h₁ h₂ : ZMod n) :
    threeAxisTransform a h₁ h₂ 0 = unitRamanujan h₁ * unitRamanujan h₂ := by
  simp only [threeAxisTransform, unitRamanujan, mul_zero, add_zero,
    AddChar.map_add_eq_mul, sum_mul, mul_sum]
  exact Finset.sum_comm
theorem threeAxisTransform_swap_first_two (a : (ZMod n)ˣ) (h₁ h₂ h₃ : ZMod n) :
    threeAxisTransform a h₁ h₂ h₃ = threeAxisTransform a h₂ h₁ h₃ := by
  unfold threeAxisTransform
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  rw [add_comm (h₁ * (u : ZMod n)), mul_comm u v]
theorem threeAxisTransform_swap_first_last (a : (ZMod n)ˣ) (h₁ h₂ h₃ : ZMod n) :
    threeAxisTransform a h₁ h₂ h₃ = threeAxisTransform a h₃ h₂ h₁ := by
  let z (v u : (ZMod n)ˣ) := a * (u*v)⁻¹
  have hz (v u : (ZMod n)ˣ) : z v (z v u) = u := by
    dsimp only [z]
    calc
      _ = a * (v⁻¹ * ((u*v) * a⁻¹)) := by simp only [mul_inv_rev, inv_inv]
      _ = (a*a⁻¹) * (v⁻¹*v) * u := by ac_rfl
      _ = _ := by simp
  unfold threeAxisTransform
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro v _
  let E : (ZMod n)ˣ ≃ (ZMod n)ˣ := ⟨z v, z v, hz v, hz v⟩
  let F (u : (ZMod n)ˣ) : ℂ :=
    ZMod.stdAddChar (h₃ * (u : ZMod n) + h₂ * (v : ZMod n) +
      (↑(z v u) : ZMod n) * h₁)
  calc
    _ = ∑ u : (ZMod n)ˣ, F (E u) := by
      apply sum_congr rfl
      intro u _
      change ZMod.stdAddChar _ =
        ZMod.stdAddChar (h₃ * (↑(z v u) : ZMod n) + h₂ * (v : ZMod n) +
          (↑(z v (z v u)) : ZMod n) * h₁)
      rw [hz]
      congr 1
      change h₁ * (u : ZMod n) + h₂ * (v : ZMod n) + (↑(z v u) : ZMod n)*h₃ = _
      ring
    _ = _ := Equiv.sum_comp E F
theorem threeAxisTransform_all_zero (a : (ZMod n)ˣ) :
    threeAxisTransform a 0 0 0 = (Fintype.card (ZMod n)ˣ : ℂ)^2 := by
  rw [threeAxisTransform_last_zero]
  simp [unitRamanujan, pow_two]
theorem threeAxisTransform_of_units (a h₁ h₂ h₃ : (ZMod n)ˣ) :
    threeAxisTransform a h₁ h₂ h₃ =
      (n : ℂ) * compositeRankThree (↑(a*h₁*h₂*h₃) : ZMod n) := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  let F (u v : (ZMod n)ˣ) : ℂ :=
    ZMod.stdAddChar ((u : ZMod n) + (v : ZMod n) +
      (↑(a*h₁*h₂*h₃) : ZMod n) * (↑(u*v)⁻¹ : ZMod n))
  have harg (u v : (ZMod n)ˣ) :
      a*(u*v)⁻¹*h₃ = (a*h₁*h₂*h₃)*((h₁*u)*(h₂*v))⁻¹ := by
    apply (Equiv.mulRight ((h₁*u)*(h₂*v))).injective
    change _ * ((h₁*u)*(h₂*v)) = _ * ((h₁*u)*(h₂*v))
    calc
      _ = ((u*v)⁻¹*(u*v)) * (a*h₁*h₂*h₃) := by ac_rfl
      _ = (a*h₁*h₂*h₃)*((h₁*u)*(h₂*v))⁻¹*((h₁*u)*(h₂*v)) := by simp [mul_assoc]
  calc
    _ = ∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ, F (h₁*u) (h₂*v) := by
      unfold threeAxisTransform
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      have hc := congrArg (fun w : (ZMod n)ˣ => (w : ZMod n)) (harg u v)
      simp only [F, Units.val_mul] at hc ⊢
      rw [hc]
    _ = ∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ, F u v := by
      calc
        _ = ∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ, F (h₁*u) v :=
          sum_congr rfl (fun u _ => Equiv.sum_comp (Equiv.mulLeft h₂) (F (h₁*u)))
        _ = _ := Equiv.sum_comp (Equiv.mulLeft h₁) (fun u => ∑ v, F u v)
    _ = _ := by
      rw [compositeRankThree, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
      rfl
end H1Tail.TypeIII
end
end
/- H1BTypeIIIThreeAxisZeroPrime -/
section
noncomputable section
open Finset
open BombieriVinogradov.LargeSieve
namespace H1Tail.TypeIII
private def threeAxisZeroCount {n : ℕ} (h₁ h₂ h₃ : ZMod n) : ℕ :=
  (if h₁ = 0 then 1 else 0) + (if h₂ = 0 then 1 else 0) + (if h₃ = 0 then 1 else 0)
theorem threeAxisZeroCount_pos {n : ℕ} (h₁ h₂ h₃ : ZMod n)
    (hz : h₁ = 0 ∨ h₂ = 0 ∨ h₃ = 0) : 0 < threeAxisZeroCount h₁ h₂ h₃ := by
  rcases hz with h | h | h <;> simp [threeAxisZeroCount, h] <;> omega
variable {p : ℕ} [Fact p.Prime]
theorem unitRamanujan_prime_eq (h : ZMod p) :
    unitRamanujan h = if h = 0 then (p : ℂ) - 1 else -1 := by
  classical
  let e : (ZMod p)ˣ ↪ ZMod p := ⟨Units.val, fun _ _ h => Units.ext h⟩
  have he : univ.map e = (univ : Finset (ZMod p)).erase 0 := by
    ext z
    simp only [mem_map, mem_univ, true_and, mem_erase, and_true]
    exact ⟨fun ⟨u, h⟩ => h ▸ u.ne_zero, fun hz => ⟨Units.mk0 z hz, rfl⟩⟩
  have hzero : (0 : ZMod p) ∈ (univ : Finset (ZMod p)) := mem_univ _
  have hsum := sum_erase_add univ (fun z : ZMod p => ZMod.stdAddChar (h * z)) hzero
  rw [← he, sum_map] at hsum
  change unitRamanujan h + ZMod.stdAddChar (h * 0) =
    ∑ z : ZMod p, ZMod.stdAddChar (h * z) at hsum
  have hfull : (∑ z : ZMod p, ZMod.stdAddChar (h * z)) =
      if h = 0 then (p : ℂ) else 0 := by
    have hshift := AddChar.sum_mulShift
      (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ)) h (ZMod.isPrimitive_stdAddChar p)
    by_cases hh : h = 0 <;> simpa [hh, ZMod.card, mul_comm] using hshift
  rw [mul_zero, AddChar.map_zero_eq_one, hfull] at hsum
  calc
    _ = (if h = 0 then (p : ℂ) else 0) - 1 := eq_sub_iff_add_eq.mpr hsum
    _ = _ := by split_ifs <;> simp
theorem threeAxisTransform_prime_eq_of_zero (a : (ZMod p)ˣ) (h₁ h₂ h₃ : ZMod p)
    (hz : h₁ = 0 ∨ h₂ = 0 ∨ h₃ = 0) :
    threeAxisTransform a h₁ h₂ h₃ =
      (-1 : ℂ) ^ (3 - threeAxisZeroCount h₁ h₂ h₃) *
        ((p : ℂ) - 1) ^ (threeAxisZeroCount h₁ h₂ h₃ - 1) := by
  have hlast (x y : ZMod p) :
      threeAxisTransform a x y 0 =
        (-1 : ℂ) ^ (3 - threeAxisZeroCount x y 0) *
          ((p : ℂ) - 1) ^ (threeAxisZeroCount x y 0 - 1) := by
    simp only [threeAxisTransform_last_zero, unitRamanujan_prime_eq]
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      norm_num [threeAxisZeroCount, hx, hy, pow_two]
  rcases hz with h | h | h
  · rw [h, threeAxisTransform_swap_first_last a 0 h₂ h₃]
    simpa only [threeAxisZeroCount, add_comm, add_left_comm, add_assoc] using hlast h₃ h₂
  · rw [h, threeAxisTransform_swap_first_two a h₁ 0 h₃,
      threeAxisTransform_swap_first_last a 0 h₁ h₃]
    simpa only [threeAxisZeroCount, add_comm, add_left_comm, add_assoc] using hlast h₃ h₁
  · simpa only [h] using hlast h₁ h₂
private theorem prime_sub_one_nonneg : 0 ≤ (p : ℝ) - 1 := by
  apply sub_nonneg.mpr
  exact_mod_cast (Fact.out : p.Prime).one_le
theorem threeAxisTransform_prime_norm_of_zero (a : (ZMod p)ˣ) (h₁ h₂ h₃ : ZMod p)
    (hz : h₁ = 0 ∨ h₂ = 0 ∨ h₃ = 0) :
    ‖threeAxisTransform a h₁ h₂ h₃‖ =
      ((p : ℝ) - 1) ^ (threeAxisZeroCount h₁ h₂ h₃ - 1) := by
  have hbase : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (prime_sub_one_nonneg (p := p))]
  rw [threeAxisTransform_prime_eq_of_zero a h₁ h₂ h₃ hz]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hbase]
theorem threeAxisTransform_prime_norm_le_of_zero (a : (ZMod p)ˣ) (h₁ h₂ h₃ : ZMod p)
    (hz : h₁ = 0 ∨ h₂ = 0 ∨ h₃ = 0) :
    ‖threeAxisTransform a h₁ h₂ h₃‖ ≤ (p : ℝ) ^ (threeAxisZeroCount h₁ h₂ h₃ - 1) := by
  rw [threeAxisTransform_prime_norm_of_zero a h₁ h₂ h₃ hz]
  exact pow_le_pow_left₀ (prime_sub_one_nonneg (p := p))
    (sub_le_self _ zero_le_one) _
private theorem prime_gcd_axis (h : ℤ) :
    ((Nat.gcd p h.natAbs : ℕ) : ℝ) = (p : ℝ) ^ (if (h : ZMod p) = 0 then 1 else 0 : ℕ) := by
  have hdiv : p ∣ h.natAbs ↔ (h : ZMod p) = 0 :=
    Int.ofNat_dvd_left.symm.trans (ZMod.intCast_zmod_eq_zero_iff_dvd h p).symm
  by_cases hh : (h : ZMod p) = 0
  · simp [hh, Nat.gcd_eq_left (hdiv.mpr hh)]
  · obtain hg | hg := (Nat.dvd_prime (Fact.out : p.Prime)).mp (Nat.gcd_dvd_left p h.natAbs)
    · simp [hh, hg]
    · exact (hh (hdiv.mp (hg ▸ Nat.gcd_dvd_right p h.natAbs))).elim
theorem threeAxisTransform_prime_norm_le_gcd (a : (ZMod p)ˣ) (h₁ h₂ h₃ : ℤ)
    (hd : (p : ℤ) ∣ h₁ * h₂ * h₃) :
    ‖threeAxisTransform a (h₁ : ZMod p) (h₂ : ZMod p) (h₃ : ZMod p)‖ ≤
      ((Nat.gcd p h₁.natAbs : ℝ) *
        (Nat.gcd p h₂.natAbs : ℝ) * (Nat.gcd p h₃.natAbs : ℝ)) / (p : ℝ) := by
  have hz : (h₁ : ZMod p) = 0 ∨ (h₂ : ZMod p) = 0 ∨ (h₃ : ZMod p) = 0 := by
    simpa only [Int.cast_mul, mul_eq_zero, or_assoc] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd (h₁ * h₂ * h₃) p).mpr hd
  let k := threeAxisZeroCount (h₁ : ZMod p) (h₂ : ZMod p) (h₃ : ZMod p)
  have hk : 0 < k := threeAxisZeroCount_pos _ _ _ hz
  have hk' : k - 1 + 1 = k := by omega
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  apply (le_div_iff₀ hp).mpr
  calc
    _ ≤ (p : ℝ) ^ (k - 1) * (p : ℝ) :=
      mul_le_mul_of_nonneg_right (threeAxisTransform_prime_norm_le_of_zero a _ _ _ hz) hp.le
    _ = (p : ℝ) ^ k := by rw [← pow_succ, hk']
    _ = _ := by simp only [k, threeAxisZeroCount, pow_add, prime_gcd_axis]
end H1Tail.TypeIII
end
end
/- H1BTypeIIIThreeAxisDiscrepancy -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace H1Tail.TypeIII
variable {n : ℕ} [NeZero n]
private def threeAxisCoprimeTransform (h₁ h₂ h₃ : ZMod n) : ℂ :=
  (Fintype.card (ZMod n)ˣ : ℂ)⁻¹ *
    (unitRamanujan h₁ * (unitRamanujan h₂ * unitRamanujan h₃))
private def threeAxisDiscrepancyTransform (a : (ZMod n)ˣ) (h₁ h₂ h₃ : ZMod n) : ℂ :=
  threeAxisTransform a h₁ h₂ h₃ - threeAxisCoprimeTransform h₁ h₂ h₃
end H1Tail.TypeIII
end
end
/- H1BTypeIIIThreeAxisZeroComposite -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
variable {m n : ℕ}
theorem threeAxisTransform_crt [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (a : (ZMod (m*n))ˣ) (h₁ h₂ h₃ : ZMod (m*n)) :
    threeAxisTransform a h₁ h₂ h₃ =
      threeAxisTransform (completedUnitsCRT h a).1
        ((ZMod.chineseRemainder h h₁).1 * (n : ZMod m)⁻¹)
        ((ZMod.chineseRemainder h h₂).1 * (n : ZMod m)⁻¹)
        ((ZMod.chineseRemainder h h₃).1 * (n : ZMod m)⁻¹) *
      threeAxisTransform (completedUnitsCRT h a).2
        ((ZMod.chineseRemainder h h₁).2 * (m : ZMod n)⁻¹)
        ((ZMod.chineseRemainder h h₂).2 * (m : ZMod n)⁻¹)
        ((ZMod.chineseRemainder h h₃).2 * (m : ZMod n)⁻¹) := by
  let U := (completedUnitsCRT h).toEquiv
  let F (u v : (ZMod m)ˣ) :=
    ZMod.stdAddChar (((ZMod.chineseRemainder h h₁).1 * (n : ZMod m)⁻¹) * (u : ZMod m) +
      ((ZMod.chineseRemainder h h₂).1 * (n : ZMod m)⁻¹) * (v : ZMod m) +
      (↑((completedUnitsCRT h a).1 * (u*v)⁻¹) : ZMod m) *
        ((ZMod.chineseRemainder h h₃).1 * (n : ZMod m)⁻¹))
  let G (u v : (ZMod n)ˣ) :=
    ZMod.stdAddChar (((ZMod.chineseRemainder h h₁).2 * (m : ZMod n)⁻¹) * (u : ZMod n) +
      ((ZMod.chineseRemainder h h₂).2 * (m : ZMod n)⁻¹) * (v : ZMod n) +
      (↑((completedUnitsCRT h a).2 * (u*v)⁻¹) : ZMod n) *
        ((ZMod.chineseRemainder h h₃).2 * (m : ZMod n)⁻¹))
  let J (u v : (ZMod m)ˣ × (ZMod n)ˣ) := F u.1 v.1 * G u.2 v.2
  have hterm (u v : (ZMod (m*n))ˣ) :
      ZMod.stdAddChar (h₁ * (u : ZMod (m*n)) + h₂ * (v : ZMod (m*n)) +
        (↑(a*(u*v)⁻¹) : ZMod (m*n)) * h₃) = J (U u) (U v) := by
    have h₄ :
        (ZMod.chineseRemainder h (↑(a*(u*v)⁻¹) : ZMod (m*n))).1 =
          (↑((completedUnitsCRT h a).1 *
            ((completedUnitsCRT h u).1 * (completedUnitsCRT h v).1)⁻¹) : ZMod m) := by
      rw [← completedUnitsCRT_fst, map_mul, map_inv, map_mul]
      try rfl
    have h₅ :
        (ZMod.chineseRemainder h (↑(a*(u*v)⁻¹) : ZMod (m*n))).2 =
          (↑((completedUnitsCRT h a).2 *
            ((completedUnitsCRT h u).2 * (completedUnitsCRT h v).2)⁻¹) : ZMod n) := by
      rw [← completedUnitsCRT_snd, map_mul, map_inv, map_mul]
      try rfl
    rw [stdAddChar_crt h]
    simp only [map_add, map_mul, Prod.fst_add, Prod.fst_mul, Prod.snd_add, Prod.snd_mul, h₄, h₅]
    rw [← completedUnitsCRT_fst h u, ← completedUnitsCRT_fst h v,
      ← completedUnitsCRT_snd h u, ← completedUnitsCRT_snd h v]
    have hU (x : (ZMod (m*n))ˣ) : U x = completedUnitsCRT h x := rfl
    simp only [J, hU, F, G]
    congr 1 <;> congr 1 <;> ring
  calc
    _ = ∑ u : (ZMod (m*n))ˣ, ∑ v : (ZMod (m*n))ˣ, J (U u) (U v) := by
      unfold threeAxisTransform
      simp_rw [hterm]
    _ = ∑ u : (ZMod (m*n))ˣ, ∑ v : (ZMod m)ˣ × (ZMod n)ˣ, J (U u) v :=
      sum_congr rfl fun u _ => Equiv.sum_comp U (J (U u))
    _ = ∑ u : (ZMod m)ˣ × (ZMod n)ˣ, ∑ v : (ZMod m)ˣ × (ZMod n)ˣ, J u v :=
      Equiv.sum_comp U (fun u => ∑ v, J u v)
    _ = _ := by
      change (∑ u : (ZMod m)ˣ × (ZMod n)ˣ, ∑ v : (ZMod m)ˣ × (ZMod n)ˣ,
        F u.1 v.1 * G u.2 v.2) =
          (∑ u : (ZMod m)ˣ, ∑ v : (ZMod m)ˣ, F u v) *
          (∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ, G u v)
      simp_rw [Fintype.sum_prod_type]
      calc
        _ = ∑ u : (ZMod m)ˣ, ∑ u' : (ZMod n)ˣ,
            (∑ v : (ZMod m)ˣ, F u v) * (∑ v' : (ZMod n)ˣ, G u' v') := by
          simp_rw [sum_mul, mul_sum]
        _ = _ := by rw [sum_mul]; simp_rw [mul_sum]
private theorem scaledAxis_fst (h : m.Coprime n) (c : (ZMod (m*n))ˣ) (H : ℤ) :
    (ZMod.chineseRemainder h ((c : ZMod (m*n)) * (H : ZMod (m*n)))).1 * (n : ZMod m)⁻¹ =
      (↑((completedUnitsCRT h c).1 * (ZMod.unitOfCoprime n h.symm)⁻¹) : ZMod m) *
        (H : ZMod m) := by
  rw [map_mul, Prod.fst_mul, ← completedUnitsCRT_fst h c, map_intCast]
  simp only [Units.val_mul, ← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime]
  change ((completedUnitsCRT h c).1 : ZMod m) * (H : ZMod m) * (n : ZMod m)⁻¹ =
    ((completedUnitsCRT h c).1 : ZMod m) * (n : ZMod m)⁻¹ * (H : ZMod m)
  ring
private theorem scaledAxis_snd (h : m.Coprime n) (c : (ZMod (m*n))ˣ) (H : ℤ) :
    (ZMod.chineseRemainder h ((c : ZMod (m*n)) * (H : ZMod (m*n)))).2 * (m : ZMod n)⁻¹ =
      (↑((completedUnitsCRT h c).2 * (ZMod.unitOfCoprime m h)⁻¹) : ZMod n) *
        (H : ZMod n) := by
  rw [map_mul, Prod.snd_mul, ← completedUnitsCRT_snd h c, map_intCast]
  simp only [Units.val_mul, ← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime]
  change ((completedUnitsCRT h c).2 : ZMod n) * (H : ZMod n) * (m : ZMod n)⁻¹ =
    ((completedUnitsCRT h c).2 : ZMod n) * (m : ZMod n)⁻¹ * (H : ZMod n)
  ring
theorem threeAxisTransform_crt_scaled [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (a c : (ZMod (m*n))ˣ) (h₁ h₂ h₃ : ℤ) :
    let cL := (completedUnitsCRT h c).1 * (ZMod.unitOfCoprime n h.symm)⁻¹
    let cR := (completedUnitsCRT h c).2 * (ZMod.unitOfCoprime m h)⁻¹
    threeAxisTransform a ((c : ZMod (m*n)) * (h₁ : ZMod (m*n)))
      ((c : ZMod (m*n)) * (h₂ : ZMod (m*n))) ((c : ZMod (m*n)) * (h₃ : ZMod (m*n))) =
      threeAxisTransform (completedUnitsCRT h a).1
        ((cL : ZMod m) * (h₁ : ZMod m)) ((cL : ZMod m) * (h₂ : ZMod m))
        ((cL : ZMod m) * (h₃ : ZMod m)) *
      threeAxisTransform (completedUnitsCRT h a).2
        ((cR : ZMod n) * (h₁ : ZMod n)) ((cR : ZMod n) * (h₂ : ZMod n))
        ((cR : ZMod n) * (h₃ : ZMod n)) := by
  dsimp only
  rw [threeAxisTransform_crt h]
  simp only [scaledAxis_fst h, scaledAxis_snd h]
private theorem threeAxisTransform_one (a : (ZMod 1)ˣ) (h₁ h₂ h₃ : ZMod 1) :
    threeAxisTransform a h₁ h₂ h₃ = 1 := by
  letI : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  letI : Unique (ZMod 1)ˣ := ⟨⟨1⟩, fun u => Units.ext (Subsingleton.elim _ _)⟩
  have hzero (h : ZMod 1) : h = 0 := Subsingleton.elim _ _
  rw [hzero h₁, hzero h₂, hzero h₃, threeAxisTransform_all_zero]
  simp [Fintype.card_unique]
private theorem threeAxisTransform_prime_scaled_norm {p : ℕ} [Fact p.Prime]
    (a c : (ZMod p)ˣ) (h₁ h₂ h₃ : ℤ) (hd : (p : ℤ) ∣ h₁ * h₂ * h₃) :
    ‖threeAxisTransform a ((c : ZMod p) * (h₁ : ZMod p))
      ((c : ZMod p) * (h₂ : ZMod p)) ((c : ZMod p) * (h₃ : ZMod p))‖ =
      ‖threeAxisTransform a (h₁ : ZMod p) (h₂ : ZMod p) (h₃ : ZMod p)‖ := by
  have hz : (h₁ : ZMod p) = 0 ∨ (h₂ : ZMod p) = 0 ∨ (h₃ : ZMod p) = 0 := by
    simpa only [Int.cast_mul, mul_eq_zero, or_assoc] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd (h₁ * h₂ * h₃) p).mpr hd
  have hunit (x : ZMod p) : (c : ZMod p) * x = 0 ↔ x = 0 := by
    simp only [mul_eq_zero, c.ne_zero, false_or]
  have hzc : (c : ZMod p) * (h₁ : ZMod p) = 0 ∨ (c : ZMod p) * (h₂ : ZMod p) = 0 ∨
      (c : ZMod p) * (h₃ : ZMod p) = 0 := by simpa only [hunit] using hz
  rw [threeAxisTransform_prime_norm_of_zero a _ _ _ hzc,
    threeAxisTransform_prime_norm_of_zero a _ _ _ hz]
  simp only [threeAxisZeroCount, hunit]
private theorem threeAxisTransform_norm_mul_le_product_of_primes (s : Finset ℕ) :
    (∀ p ∈ s, p.Prime) →
    ∀ {d : ℕ} [NeZero d], d = ∏ p ∈ s, p →
      ∀ (a c : (ZMod d)ˣ) (h₁ h₂ h₃ : ℤ), (d : ℤ) ∣ h₁ * h₂ * h₃ →
        ‖threeAxisTransform a ((c : ZMod d) * (h₁ : ZMod d))
          ((c : ZMod d) * (h₂ : ZMod d)) ((c : ZMod d) * (h₃ : ZMod d))‖ * (d : ℝ) ≤
          (Nat.gcd d h₁.natAbs : ℝ) * (Nat.gcd d h₂.natAbs : ℝ) * (Nat.gcd d h₃.natAbs : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro _ d _ he a c h₁ h₂ h₃ _
      simp only [prod_empty] at he
      subst d
      rw [threeAxisTransform_one]
      simp
  | @insert p s hps ih =>
      intro hs d _ he a c h₁ h₂ h₃ hd
      rw [prod_insert hps] at he
      subst d
      let n := ∏ q ∈ s, q
      have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
      letI : Fact p.Prime := ⟨hs p (mem_insert_self _ _)⟩
      letI : NeZero n := ⟨(Finset.prod_pos fun q hq => (hs' q hq).pos).ne'⟩
      have hpn : p.Coprime n := Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes Fact.out (hs' q hq)).2 fun e => hps (e.symm ▸ hq)
      let cL := (completedUnitsCRT hpn c).1 * (ZMod.unitOfCoprime n hpn.symm)⁻¹
      let cR := (completedUnitsCRT hpn c).2 * (ZMod.unitOfCoprime p hpn)⁻¹
      let FL := threeAxisTransform (completedUnitsCRT hpn a).1
        ((cL : ZMod p) * (h₁ : ZMod p)) ((cL : ZMod p) * (h₂ : ZMod p))
        ((cL : ZMod p) * (h₃ : ZMod p))
      let FR := threeAxisTransform (completedUnitsCRT hpn a).2
        ((cR : ZMod n) * (h₁ : ZMod n)) ((cR : ZMod n) * (h₂ : ZMod n))
        ((cR : ZMod n) * (h₃ : ZMod n))
      have hpD : (p : ℤ) ∣ h₁ * h₂ * h₃ :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (show p ∣ p*n from ⟨n, rfl⟩)) hd
      have hnD : (n : ℤ) ∣ h₁ * h₂ * h₃ :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (show n ∣ p*n from ⟨p, Nat.mul_comm p n⟩)) hd
      have hp₀ : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have hL : ‖FL‖ * (p : ℝ) ≤
          (Nat.gcd p h₁.natAbs : ℝ) * (Nat.gcd p h₂.natAbs : ℝ) * (Nat.gcd p h₃.natAbs : ℝ) := by
        change ‖threeAxisTransform (completedUnitsCRT hpn a).1
          ((cL : ZMod p) * (h₁ : ZMod p)) ((cL : ZMod p) * (h₂ : ZMod p))
          ((cL : ZMod p) * (h₃ : ZMod p))‖ * (p : ℝ) ≤ _
        rw [threeAxisTransform_prime_scaled_norm _ cL h₁ h₂ h₃ hpD]
        exact (le_div_iff₀ hp₀).mp
          (threeAxisTransform_prime_norm_le_gcd (completedUnitsCRT hpn a).1 h₁ h₂ h₃ hpD)
      have hR : ‖FR‖ * (n : ℝ) ≤
          (Nat.gcd n h₁.natAbs : ℝ) * (Nat.gcd n h₂.natAbs : ℝ) * (Nat.gcd n h₃.natAbs : ℝ) :=
        ih hs' (d := n) rfl (completedUnitsCRT hpn a).2 cR h₁ h₂ h₃ hnD
      change ‖threeAxisTransform a ((c : ZMod (p*n)) * (h₁ : ZMod (p*n)))
        ((c : ZMod (p*n)) * (h₂ : ZMod (p*n))) ((c : ZMod (p*n)) * (h₃ : ZMod (p*n)))‖ *
          ((p*n : ℕ) : ℝ) ≤ _
      have hcrt : threeAxisTransform a ((c : ZMod (p*n)) * (h₁ : ZMod (p*n)))
          ((c : ZMod (p*n)) * (h₂ : ZMod (p*n))) ((c : ZMod (p*n)) * (h₃ : ZMod (p*n))) =
            FL * FR := threeAxisTransform_crt_scaled hpn a c h₁ h₂ h₃
      calc
        _ = (‖FL‖ * (p : ℝ)) * (‖FR‖ * (n : ℝ)) := by
          rw [hcrt, norm_mul, Nat.cast_mul]
          ring
        _ ≤ ((Nat.gcd p h₁.natAbs : ℝ) * (Nat.gcd p h₂.natAbs : ℝ) * (Nat.gcd p h₃.natAbs : ℝ)) *
            ((Nat.gcd n h₁.natAbs : ℝ) * (Nat.gcd n h₂.natAbs : ℝ) * (Nat.gcd n h₃.natAbs : ℝ)) :=
          mul_le_mul hL hR (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) (by positivity)
        _ = _ := by
          change _ = (Nat.gcd (p*n) h₁.natAbs : ℝ) *
            (Nat.gcd (p*n) h₂.natAbs : ℝ) * (Nat.gcd (p*n) h₃.natAbs : ℝ)
          rw [hpn.mul_gcd h₁.natAbs, hpn.mul_gcd h₂.natAbs, hpn.mul_gcd h₃.natAbs]
          simp only [Nat.cast_mul]
          ring
theorem threeAxisTransform_squarefree_scaled_norm_le_gcd {d : ℕ} [NeZero d] (hs : Squarefree d)
    (a c : (ZMod d)ˣ) (h₁ h₂ h₃ : ℤ) (hd : (d : ℤ) ∣ h₁ * h₂ * h₃) :
    ‖threeAxisTransform a ((c : ZMod d) * (h₁ : ZMod d))
      ((c : ZMod d) * (h₂ : ZMod d)) ((c : ZMod d) * (h₃ : ZMod d))‖ ≤
      ((Nat.gcd d h₁.natAbs : ℝ) * (Nat.gcd d h₂.natAbs : ℝ) * (Nat.gcd d h₃.natAbs : ℝ)) /
        (d : ℝ) := by
  have hd₀ : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (NeZero.pos d)
  exact (le_div_iff₀ hd₀).mpr (threeAxisTransform_norm_mul_le_product_of_primes d.primeFactors
    (fun _ h => Nat.prime_of_mem_primeFactors h) (Nat.prod_primeFactors_of_squarefree hs).symm
    a c h₁ h₂ h₃ hd)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIThreeAxisExtract -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace H1Tail.TypeIII
theorem threeAxisTransform_norm_le_square {n : ℕ} [NeZero n]
    (a : (ZMod n)ˣ) (h₁ h₂ h₃ : ZMod n) :
    ‖threeAxisTransform a h₁ h₂ h₃‖ ≤ (n : ℝ)^2 := by
  have hcard : Fintype.card (ZMod n)ˣ ≤ n :=
    (Fintype.card_le_of_injective (fun u : (ZMod n)ˣ => (u : ZMod n))
      (fun _ _ h => Units.ext h)).trans_eq (ZMod.card n)
  let T (u v : (ZMod n)ˣ) := ZMod.stdAddChar
    (h₁ * (u : ZMod n) + h₂ * (v : ZMod n) + (↑(a * (u*v)⁻¹) : ZMod n) * h₃)
  calc
    _ ≤ ∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ, ‖T u v‖ :=
      (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ = (Fintype.card (ZMod n)ˣ : ℝ)^2 := by
      simp only [T, completedStdAddChar_norm, sum_const, card_univ, nsmul_eq_mul, mul_one, pow_two]
    _ ≤ (n : ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast hcard) 2
private def extractedThreeAxisUnit {k b : ℕ} {F h' : ℤ} (h : k.Coprime b)
    (f : CompletionIntegerUnit k F) (u : CompletionIntegerUnit k h') : (ZMod k)ˣ :=
  (ZMod.unitOfCoprime b h.symm)⁻¹ * f.1 * u.1
private theorem extractedThreeAxisUnit_prod {k b : ℕ} {F₁ F₂ F₃ h₁ h₂ h₃ : ℤ}
    (h : k.Coprime b) (f₁ : CompletionIntegerUnit k F₁)
    (f₂ : CompletionIntegerUnit k F₂) (f₃ : CompletionIntegerUnit k F₃)
    (u₁ : CompletionIntegerUnit k h₁) (u₂ : CompletionIntegerUnit k h₂)
    (u₃ : CompletionIntegerUnit k h₃) (a : (ZMod k)ˣ) :
    a * extractedThreeAxisUnit h f₁ u₁ * extractedThreeAxisUnit h f₂ u₂ *
        extractedThreeAxisUnit h f₃ u₃ =
      (a * f₁.1 * f₂.1 * f₃.1 / (ZMod.unitOfCoprime b h.symm)^3) *
        (u₁.1 * u₂.1 * u₃.1) := by
  simp only [extractedThreeAxisUnit, div_eq_mul_inv, pow_succ, pow_zero, one_mul, mul_inv_rev]
  ac_rfl
theorem extractedThreeAxisUnit_fixed_quotient {k b : ℕ} {a₀ m F₁ F₂ F₃ h₁ h₂ h₃ : ℤ}
    (h : k.Coprime b) (a : CompletionIntegerUnit k a₀) (M : CompletionIntegerUnit k m)
    (f₁ : CompletionIntegerUnit k F₁) (f₂ : CompletionIntegerUnit k F₂)
    (f₃ : CompletionIntegerUnit k F₃) (u₁ : CompletionIntegerUnit k h₁)
    (u₂ : CompletionIntegerUnit k h₂) (u₃ : CompletionIntegerUnit k h₃)
    (N : CompletionIntegerUnit k (a₀*F₁*F₂*F₃))
    (B : CompletionIntegerUnit k ((b : ℤ)^3)) :
    (a.1/M.1) * extractedThreeAxisUnit h f₁ u₁ * extractedThreeAxisUnit h f₂ u₂ *
        extractedThreeAxisUnit h f₃ u₃ =
      (N.1/B.1/M.1) * (u₁.1*u₂.1*u₃.1) := by
  have hn : N.1 = a.1*f₁.1*f₂.1*f₃.1 := by
    apply Units.ext
    simp only [Units.val_mul, a.2, f₁.2, f₂.2, f₃.2, N.2, Int.cast_mul]
  have hd : B.1 = (ZMod.unitOfCoprime b h.symm)^3 := by
    apply Units.ext
    simp only [B.2, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Int.cast_pow, Int.cast_natCast]
  rw [extractedThreeAxisUnit_prod, hn, hd]
  simp only [div_eq_mul_inv]
  ac_rfl
end H1Tail.TypeIII
end
end
/- H1BTypeIIIExtractedFrequencyFactors -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
private theorem some_dvd_of_prime_dvd_prod_pow {p : ℕ} (hp : p.Prime)
    (S : Finset ℕ) (v : ℕ → ℕ) (h : p ∣ ∏ b ∈ S, b^(v b)) :
    ∃ b ∈ S, p ∣ b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty] at h
    exact (hp.ne_one (Nat.dvd_one.mp h)).elim
  | @insert b S hb ih =>
    rw [prod_insert hb] at h
    rcases hp.dvd_mul.mp h with h | h
    · exact ⟨b, mem_insert_self b S, hp.dvd_of_dvd_pow h⟩
    · obtain ⟨c, hc, hd⟩ := ih h
      exact ⟨c, mem_insert_of_mem hc, hd⟩
theorem split_positive_frequency_by_primeSupport {D n : ℕ} (hD : D ≠ 0) (hn : 0 < n) :
    ∃ E u : ℕ, n = E*u ∧ 0 < E ∧ 0 < u ∧ E.primeFactors ⊆ D.primeFactors ∧ u.Coprime D := by
  classical
  let A := n.primeFactors.filter (fun p => p ∣ D)
  let B := n.primeFactors.filter (fun p => ¬p ∣ D)
  let E := ∏ p ∈ A, p^(n.factorization p)
  let u := ∏ p ∈ B, p^(n.factorization p)
  have hprod : n = E*u := by
    calc
      _ = ∏ p ∈ n.primeFactors, p^(n.factorization p) := by
        simpa only [Finsupp.prod, Nat.support_factorization] using
          (Nat.prod_factorization_pow_eq_self hn.ne').symm
      _ = _ := by
        dsimp only [E, u, A, B]
        rw [prod_filter_mul_prod_filter_not]
  have hpos (S : Finset ℕ) (hS : S ⊆ n.primeFactors) : 0 < ∏ p ∈ S, p^(n.factorization p) :=
    prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hS hp)).pos _
  have hEsupp : E.primeFactors ⊆ D.primeFactors := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨a, ha, hpa⟩ := some_dvd_of_prime_dvd_prod_pow hp' A n.factorization hdiv
    have ha' := (mem_filter.mp ha).1
    have hpEq : p = a := ((Nat.dvd_prime (Nat.prime_of_mem_primeFactors ha')).mp hpa).resolve_left hp'.ne_one
    exact Nat.mem_primeFactors.mpr ⟨hp', by simpa only [hpEq] using (mem_filter.mp ha).2, hD⟩
  have hC : D.Coprime u := Nat.Coprime.prod_right (fun p hp =>
    (((Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).coprime_iff_not_dvd).mpr
      (mem_filter.mp hp).2).symm.pow_right _)
  exact ⟨E, u, hprod, hpos A (filter_subset _ _), hpos B (filter_subset _ _), hEsupp, hC.symm⟩
theorem threeAxisGcdDecomposition {r h₁ h₂ h₃ : ℕ} (hr : Squarefree r) :
    let D := r.gcd (h₁*h₂*h₃)
    let r' := r/D
    D*r' = r ∧ Squarefree D ∧ Squarefree r' ∧ D.Coprime r' ∧ r'.Coprime (h₁*h₂*h₃) := by
  let D := r.gcd (h₁*h₂*h₃)
  let r' := r/D
  have hd : D ∣ r := Nat.gcd_dvd_left _ _
  have heq : D*r' = r := Nat.mul_div_cancel' hd
  have hm : Squarefree (D*r') := heq.symm ▸ hr
  have hC : r'.Coprime (h₁*h₂*h₃) := by
    by_cases hz : h₁*h₂*h₃ = 0
    · change (r / r.gcd (h₁*h₂*h₃)).Coprime (h₁*h₂*h₃)
      simp [hz, Nat.div_self (Nat.pos_of_ne_zero hr.ne_zero)]
    · exact Nat.coprime_div_gcd_of_squarefree hr hz
  exact ⟨heq, (Nat.squarefree_mul_iff.mp hm).2.1, (Nat.squarefree_mul_iff.mp hm).2.2,
    Nat.coprime_of_squarefree_mul hm, hC⟩
theorem split_original_frequency_and_gcd {D D₀ h : ℕ}
    (hD : D ≠ 0) (hh : 0 < h) (hD₀ : D₀ ∣ h) :
    ∃ E u : ℕ, h = D₀*E*u ∧ 0 < E ∧ 0 < u ∧
      E.primeFactors ⊆ D.primeFactors ∧ u.Coprime D ∧ D.gcd h = D.gcd (D₀*E) := by
  have heq : D₀*(h/D₀) = h := Nat.mul_div_cancel' hD₀
  have hpos : 0 < h/D₀ := by
    by_contra! hn
    have hz : h/D₀ = 0 := le_antisymm hn (Nat.zero_le _)
    rw [hz, mul_zero] at heq
    exact hh.ne' heq.symm
  obtain ⟨E,u,he,hE,hu,hs,hC⟩ := split_positive_frequency_by_primeSupport hD hpos
  have hh' : h = D₀*E*u := by rw [mul_assoc, ← he, heq]
  refine ⟨E,u,hh',hE,hu,hs,hC,?_⟩
  rw [hh']
  simpa only [Nat.gcd_comm, Nat.mul_comm] using
    hC.gcd_mul_right_cancel_right (D₀*E)
end H1Tail.TypeIII
end
end
/- H1BTypeIIICompletionMixedCRT -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
open H1Transfer.TypeIII
variable {m n r p q : ℕ}
private def completionCRTFst (h : m.Coprime n) : ZMod (m*n) →+* ZMod m :=
  (RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom
theorem completionCRTFst_apply (h : m.Coprime n) (x : ZMod (m*n)) :
    completionCRTFst h x = (ZMod.chineseRemainder h x).1 := rfl
end H1Tail.TypeIII
end
end
/- H1BTypeIIIMixedParameterScale -/
section
noncomputable section
namespace H1Tail.TypeIII
variable {m n : ℕ}
theorem completionCRTFst_intCast (h : m.Coprime n) (z : ℤ) :
    completionCRTFst h (z : ZMod (m*n)) = (z : ZMod m) :=
  map_intCast (completionCRTFst h) z
private def CompletionIntegerUnit.reduce (h : m.Coprime n) {z : ℤ}
    (u : CompletionIntegerUnit (m*n) z) : CompletionIntegerUnit m z :=
  ⟨(completedUnitsCRT h u.1).1, by
    rw [completedUnitsCRT_fst, ← completionCRTFst_apply, u.2, completionCRTFst_intCast]⟩
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualFirstNonzeroCRT -/
section
noncomputable section
open Finset
open scoped BigOperators SchwartzMap FourierTransform
namespace H1Tail.TypeIII
private def firstNonzeroFourierAxis (L : ℕ) : Finset ℤ :=
  (Icc (-(L : ℤ)) (L : ℤ)).filter fun h => h ≠ 0
private def markedThreeAxisResidue {w m : ℕ} (h₂ : Nat.Coprime 2 w) (hm : m.Coprime w) :
    (ZMod w)ˣ :=
  -(ZMod.unitOfCoprime 2 h₂) * (ZMod.unitOfCoprime m hm)⁻¹
private def threeAxisHomogeneousWeight (w : ℕ) (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ)
    (h₁ h₂ h₃ : ℤ) : ℂ :=
  (𝓕 (ψ 0)) ((N 0/w)*h₁) *
    ((𝓕 (ψ 1)) ((N 1/w)*h₂) * (𝓕 (ψ 2)) ((N 2/w)*h₃))
private def threeAxisFirstPoissonPrefix (w : ℕ) (N : Fin 3 → ℝ) : ℂ :=
  ((N 0*N 1*N 2/(w : ℝ)^3 : ℝ) : ℂ)
private def firstRemovedCRTKernel {k D s : ℕ} [NeZero D] [NeZero s] [NeZero (D*s)]
    (hk : k.Coprime (D*s)) (hDs : D.Coprime s)
    (a : (ZMod (k*(D*s)))ˣ) (H₁ H₂ H₃ : ℤ) : ℂ × ℂ :=
  let B := (completedUnitsCRT hk a).2
  let c := (ZMod.unitOfCoprime k hk)⁻¹
  let cD := (completedUnitsCRT hDs c).1 * (ZMod.unitOfCoprime s hDs.symm)⁻¹
  let cs := (completedUnitsCRT hDs c).2 * (ZMod.unitOfCoprime D hDs)⁻¹
  (threeAxisTransform (completedUnitsCRT hDs B).1
      ((cD : ZMod D)*(H₁ : ZMod D)) ((cD : ZMod D)*(H₂ : ZMod D))
      ((cD : ZMod D)*(H₃ : ZMod D)),
    threeAxisTransform (completedUnitsCRT hDs B).2
      ((cs : ZMod s)*(H₁ : ZMod s)) ((cs : ZMod s)*(H₂ : ZMod s))
      ((cs : ZMod s)*(H₃ : ZMod s)))
theorem markedThreeAxisDiscrepancy_extracted_crt
    {k D s m : ℕ} [NeZero k] [NeZero D] [NeZero s] [NeZero (D*s)] [NeZero (k*(D*s))]
    (hk : k.Coprime (D*s)) (hDs : D.Coprime s) (hSf : Squarefree D)
    (h₂ : Nat.Coprime 2 (k*(D*s))) (hm : m.Coprime (k*(D*s)))
    {F₁ F₂ F₃ h₁ h₂' h₃ : ℤ}
    (f₁ : CompletionIntegerUnit k F₁) (f₂ : CompletionIntegerUnit k F₂)
    (f₃ : CompletionIntegerUnit k F₃) (u₁ : CompletionIntegerUnit k h₁)
    (u₂ : CompletionIntegerUnit k h₂') (u₃ : CompletionIntegerUnit k h₃)
    (hD : (D : ℤ) ∣ (F₁*h₁)*(F₂*h₂')*(F₃*h₃)) :
    let W := k*(D*s)
    let A := markedThreeAxisResidue h₂ hm
    let H₁ := F₁*h₁
    let H₂ := F₂*h₂'
    let H₃ := F₃*h₃
    let Z := firstRemovedCRTKernel hk hDs A H₁ H₂ H₃
    let z : ZMod k :=
      ((-2*F₁*F₂*F₃ : ℤ) : ZMod k) * (((D*s : ℕ) : ZMod k)^3)⁻¹ * (m : ZMod k)⁻¹ *
        ((h₁ : ZMod k)*(h₂' : ZMod k)*(h₃ : ZMod k))
    threeAxisDiscrepancyTransform A (H₁ : ZMod W) (H₂ : ZMod W) (H₃ : ZMod W) =
        ((k : ℂ)*compositeRankThree z)*(Z.1*Z.2) -
          threeAxisCoprimeTransform (H₁ : ZMod W) (H₂ : ZMod W) (H₃ : ZMod W) ∧
    ‖Z.1‖ ≤ (Nat.gcd D H₁.natAbs : ℝ)*(Nat.gcd D H₂.natAbs : ℝ)*
        (Nat.gcd D H₃.natAbs : ℝ)/(D : ℝ) ∧
    ‖Z.2‖ ≤ (s : ℝ)^2 := by
  let W := k*(D*s)
  let A := markedThreeAxisResidue h₂ hm
  let H₁ := F₁*h₁
  let H₂ := F₂*h₂'
  let H₃ := F₃*h₃
  let Z := firstRemovedCRTKernel hk hDs A H₁ H₂ H₃
  let z : ZMod k :=
    ((-2*F₁*F₂*F₃ : ℤ) : ZMod k) * (((D*s : ℕ) : ZMod k)^3)⁻¹ * (m : ZMod k)⁻¹ *
      ((h₁ : ZMod k)*(h₂' : ZMod k)*(h₃ : ZMod k))
  let A₀ : CompletionIntegerUnit W (-2) :=
    ⟨-(ZMod.unitOfCoprime 2 h₂), by
      simp only [Units.val_neg, ZMod.coe_unitOfCoprime, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]⟩
  let M₀ : CompletionIntegerUnit W (m : ℤ) :=
    ⟨ZMod.unitOfCoprime m hm, by
      simp only [ZMod.coe_unitOfCoprime, Int.cast_natCast]⟩
  let a := CompletionIntegerUnit.reduce hk A₀
  let M := CompletionIntegerUnit.reduce hk M₀
  let P : CompletionIntegerUnit k ((-2)*F₁*F₂*F₃) :=
    ⟨a.1*f₁.1*f₂.1*f₃.1, by simp only [Units.val_mul, a.2, f₁.2, f₂.2, f₃.2, Int.cast_mul]⟩
  let B : CompletionIntegerUnit k (((D*s : ℕ) : ℤ)^3) :=
    ⟨(ZMod.unitOfCoprime (D*s) hk.symm)^3, by
      simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Int.cast_pow, Int.cast_natCast]⟩
  let v₁ := extractedThreeAxisUnit hk f₁ u₁
  let v₂ := extractedThreeAxisUnit hk f₂ u₂
  let v₃ := extractedThreeAxisUnit hk f₃ u₃
  let R := (completedUnitsCRT hk A).1
  let S := (completedUnitsCRT hk A).2
  let c := (ZMod.unitOfCoprime k hk)⁻¹
  let cD := (completedUnitsCRT hDs c).1 * (ZMod.unitOfCoprime s hDs.symm)⁻¹
  let cs := (completedUnitsCRT hDs c).2 * (ZMod.unitOfCoprime D hDs)⁻¹
  have hR : R = a.1/M.1 := by
    change (completedUnitsCRT hk (A₀.1/M₀.1)).1 = a.1/M.1
    rw [map_div] <;> rfl
  have harg : (↑(R*v₁*v₂*v₃) : ZMod k) = z := by
    rw [hR, extractedThreeAxisUnit_fixed_quotient hk a M f₁ f₂ f₃ u₁ u₂ u₃ P B]
    simp only [z, div_eq_mul_inv, Units.val_mul, ← ZMod.inv_coe_unit, P.2, B.2, M.2,
      u₁.2, u₂.2, u₃.2, Int.cast_pow, Int.cast_natCast] <;> ac_rfl
  have hscale {F h : ℤ} (f : CompletionIntegerUnit k F) (u : CompletionIntegerUnit k h) :
      (extractedThreeAxisUnit hk f u : ZMod k) =
        (↑((ZMod.unitOfCoprime (D*s) hk.symm)⁻¹) : ZMod k)*((F*h : ℤ) : ZMod k) := by
    simp only [extractedThreeAxisUnit, Units.val_mul, f.2, u.2, Int.cast_mul, mul_assoc]
  have hright :
      threeAxisTransform S ((c : ZMod (D*s))*(H₁ : ZMod (D*s)))
        ((c : ZMod (D*s))*(H₂ : ZMod (D*s))) ((c : ZMod (D*s))*(H₃ : ZMod (D*s))) =
      Z.1*Z.2 :=
    threeAxisTransform_crt_scaled hDs S c H₁ H₂ H₃
  have hfirst := threeAxisTransform_crt_scaled hk A 1 H₁ H₂ H₃
  simp only [Units.val_one, one_mul, map_one, Prod.fst_one, Prod.snd_one] at hfirst
  change threeAxisDiscrepancyTransform A (H₁ : ZMod W) (H₂ : ZMod W) (H₃ : ZMod W) =
      ((k : ℂ)*compositeRankThree z)*(Z.1*Z.2) -
        threeAxisCoprimeTransform (H₁ : ZMod W) (H₂ : ZMod W) (H₃ : ZMod W) ∧
    ‖Z.1‖ ≤ (Nat.gcd D H₁.natAbs : ℝ)*(Nat.gcd D H₂.natAbs : ℝ)*
      (Nat.gcd D H₃.natAbs : ℝ)/(D : ℝ) ∧ ‖Z.2‖ ≤ (s : ℝ)^2
  refine ⟨?_, ?_, ?_⟩
  · rw [threeAxisDiscrepancyTransform, hfirst]
    change threeAxisTransform R _ _ _ * threeAxisTransform S
      ((c : ZMod (D*s))*(H₁ : ZMod (D*s))) ((c : ZMod (D*s))*(H₂ : ZMod (D*s)))
      ((c : ZMod (D*s))*(H₃ : ZMod (D*s))) - _ = _
    rw [← hscale f₁ u₁, ← hscale f₂ u₂, ← hscale f₃ u₃,
      threeAxisTransform_of_units, hright, harg]
  · exact threeAxisTransform_squarefree_scaled_norm_le_gcd hSf (completedUnitsCRT hDs S).1
      cD H₁ H₂ H₃ hD
  · exact threeAxisTransform_norm_le_square (completedUnitsCRT hDs S).2
      ((cs : ZMod s)*(H₁ : ZMod s)) ((cs : ZMod s)*(H₂ : ZMod s)) ((cs : ZMod s)*(H₃ : ZMod s))
theorem mem_firstNonzeroFourierAxis_iff (L : ℕ) (h : ℤ) :
    h ∈ firstNonzeroFourierAxis L ↔ 0 < h.natAbs ∧ h.natAbs ≤ L := by
  rw [firstNonzeroFourierAxis, mem_filter]
  have hb : h ∈ Icc (-(L : ℤ)) (L : ℤ) ↔ h.natAbs ≤ L := by
    rw [mem_Icc, ← abs_le, ← Int.natCast_natAbs]
    exact_mod_cast (Iff.rfl : h.natAbs ≤ L ↔ h.natAbs ≤ L)
  rw [hb, Int.natAbs_pos, and_comm]
private def completionIntegerUnit_of_natAbs_coprime {k : ℕ} {h : ℤ}
    (hc : h.natAbs.Coprime k) : CompletionIntegerUnit k h := by
  let u := ZMod.unitOfCoprime h.natAbs hc
  by_cases hh : 0 ≤ h
  · refine ⟨u, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hh]
  · refine ⟨-u, ?_⟩
    rw [Units.val_neg, ZMod.coe_unitOfCoprime, ← Int.cast_natCast, Int.natCast_natAbs,
      abs_of_neg (lt_of_not_ge hh), Int.cast_neg, neg_neg]
theorem firstNonzeroFourierAxis_extract
    {q r s : ℕ} (hq : q.Prime) (hr : Squarefree r) (hs : 0 < s)
    (hqr : q.Coprime r) (hqs : q.Coprime s) (hrs : r.Coprime s)
    (L : Fin 3 → ℕ) (h : Fin 3 → ℤ)
    (hL : ∀ i, L i < q) (hh : ∀ i, h i ∈ firstNonzeroFourierAxis (L i)) :
    let D := r.gcd ((h 0).natAbs*(h 1).natAbs*(h 2).natAbs)
    let D₀ := D.gcd ((h 0).natAbs.gcd ((h 1).natAbs.gcd (h 2).natAbs))
    let r' := r/D
    let k := q*r'
    0 < D ∧ 0 < D₀ ∧ 0 < k ∧ 0 < k*(D*s) ∧ D₀ ∣ D ∧ Squarefree D ∧
      D*r' = r ∧ (q*r)*s = k*(D*s) ∧ k.Coprime (D*s) ∧ D.Coprime s ∧
      (D : ℤ) ∣ h 0*h 1*h 2 ∧
    ∃ (E : Fin 3 → ℕ) (v : Fin 3 → ℤ), ∀ i,
      0 < E i ∧ 0 < (v i).natAbs ∧
      h i = ((D₀*E i : ℕ) : ℤ)*v i ∧ (v i).natAbs ≤ L i/(D₀*E i) ∧
      (E i).primeFactors ⊆ D.primeFactors ∧ (v i).natAbs.Coprime D ∧
      D.gcd (h i).natAbs = D.gcd (D₀*E i) ∧
      Nonempty (CompletionIntegerUnit k ((D₀*E i : ℕ) : ℤ)) ∧
      Nonempty (CompletionIntegerUnit k (v i)) := by
  classical
  let P := (h 0).natAbs*(h 1).natAbs*(h 2).natAbs
  let D := r.gcd P
  let D₀ := D.gcd ((h 0).natAbs.gcd ((h 1).natAbs.gcd (h 2).natAbs))
  let r' := r/D
  let k := q*r'
  have hp (i : Fin 3) : 0 < (h i).natAbs ∧ (h i).natAbs ≤ L i :=
    (mem_firstNonzeroFourierAxis_iff (L i) (h i)).mp (hh i)
  obtain ⟨hDr, hDsf, hr'sf, hD_r', hr'P⟩ :=
    threeAxisGcdDecomposition (h₁ := (h 0).natAbs) (h₂ := (h 1).natAbs)
      (h₃ := (h 2).natAbs) hr
  change D*r' = r at hDr
  change D.Coprime r' at hD_r'
  change r'.Coprime P at hr'P
  have hD_dvd_r : D ∣ r := Nat.gcd_dvd_left _ _
  have hD_dvd_P : D ∣ P := Nat.gcd_dvd_right _ _
  have hD₀D : D₀ ∣ D := Nat.gcd_dvd_left _ _
  have hDpos : 0 < D := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hr.ne_zero (Nat.zero_dvd.mp (hz ▸ hD_dvd_r))
  have hD₀pos : 0 < D₀ := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hDpos.ne' (Nat.zero_dvd.mp (hz ▸ hD₀D))
  have hD₀freq (i : Fin 3) : D₀ ∣ (h i).natAbs := by
    have hd : D₀ ∣ (h 0).natAbs.gcd ((h 1).natAbs.gcd (h 2).natAbs) :=
      Nat.gcd_dvd_right _ _
    have hb : D₀ ∣ (h 1).natAbs.gcd (h 2).natAbs := hd.trans (Nat.gcd_dvd_right _ _)
    fin_cases i
    · exact hd.trans (Nat.gcd_dvd_left _ _)
    · exact hb.trans (Nat.gcd_dvd_left _ _)
    · exact hb.trans (Nat.gcd_dvd_right _ _)
  have hqAxis (i : Fin 3) : q.Coprime (h i).natAbs := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    exact (not_le_of_gt ((hp i).2.trans_lt (hL i))) (Nat.le_of_dvd (hp i).1 hd)
  have hrAxis (i : Fin 3) : r'.Coprime (h i).natAbs := by
    have haxes : r'.Coprime (h 0).natAbs ∧ r'.Coprime (h 1).natAbs ∧
        r'.Coprime (h 2).natAbs := by
      simpa only [P, Nat.coprime_mul_iff_right, and_assoc] using hr'P
    fin_cases i
    · exact haxes.1
    · exact haxes.2.1
    · exact haxes.2.2
  have hkAxis (i : Fin 3) : k.Coprime (h i).natAbs := (hqAxis i).mul_left (hrAxis i)
  have hqDr' : q.Coprime (D*r') := by rw [hDr]; exact hqr
  have hDr's : (D*r').Coprime s := by rw [hDr]; exact hrs
  have hqD : q.Coprime D := (Nat.coprime_mul_iff_right.mp hqDr').1
  have hcrm : D.Coprime s ∧ r'.Coprime s := Nat.coprime_mul_iff_left.mp hDr's
  have hkD : k.Coprime D := hqD.mul_left hD_r'.symm
  have hks : k.Coprime s := hqs.mul_left hcrm.2
  have hW : (q*r)*s = k*(D*s) := by
    dsimp only [k]
    rw [← hDr] <;> ac_rfl
  have hDint : (D : ℤ) ∣ h 0*h 1*h 2 := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa only [P, Int.natAbs_natCast, Int.natAbs_mul] using hD_dvd_P
  have hsplit (i : Fin 3) := split_original_frequency_and_gcd hDpos.ne' (hp i).1 (hD₀freq i)
  choose E u he hE hu hEs huc hgcd using hsplit
  let v (i : Fin 3) : ℤ := if h i < 0 then -(u i : ℤ) else (u i : ℤ)
  have hv (i : Fin 3) : (v i).natAbs = u i := by dsimp only [v]; split_ifs <;> simp
  have he' (i : Fin 3) : h i = ((D₀*E i : ℕ) : ℤ)*v i := by
    have hb : ((h i).natAbs : ℤ) = ((D₀*E i : ℕ) : ℤ)*(u i : ℤ) := by exact_mod_cast (he i)
    rw [Int.natCast_natAbs] at hb
    by_cases hs' : h i < 0
    · simp only [v, if_pos hs', abs_of_neg hs'] at hb ⊢
      linarith
    · simpa only [v, if_neg hs', abs_of_nonneg (le_of_not_gt hs')] using hb
  have hkpos : 0 < k := Nat.mul_pos hq.pos (Nat.pos_of_ne_zero hr'sf.ne_zero)
  refine ⟨hDpos, hD₀pos, hkpos, Nat.mul_pos hkpos (Nat.mul_pos hDpos hs),
    hD₀D, hDsf, hDr, hW, hkD.mul_right hks, hcrm.1, hDint, E, v, ?_⟩
  intro i
  have hb : (v i).natAbs ≤ L i/(D₀*E i) := by
    rw [hv]
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos hD₀pos (hE i))).mpr
    rw [Nat.mul_comm (u i), ← he i]
    exact (hp i).2
  have hcu : (D₀*E i).Coprime k ∧ (u i).Coprime k := by
    apply Nat.coprime_mul_iff_left.mp
    rw [← he i]
    exact (hkAxis i).symm
  refine ⟨hE i, by rw [hv]; exact hu i, he' i, hb, hEs i, by rw [hv]; exact huc i,
    hgcd i, ?_, ⟨completionIntegerUnit_of_natAbs_coprime (by rw [hv]; exact hcu.2)⟩⟩
  exact ⟨CompletionIntegerUnit.ofIsUnit (by
    simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime (D₀*E i) k).mpr hcu.1)⟩
end H1Tail.TypeIII
end
end
/- H1BTypeIIIAbelTensor -/
section
noncomputable section
open Finset
open scoped SchwartzMap FourierTransform
namespace H1Tail.TypeIII
private def completionAbelAtom (F : ℕ → ℂ) (L j : ℕ) : ℂ :=
  if j = L then F j else F j-F (j+1)
private theorem completionAbel_telescope (F : ℕ → ℂ) {n L : ℕ} (hnL : n ≤ L) :
    (∑ j ∈ Ico n L, (F j-F (j+1))) = F n-F L := by
  induction L, hnL using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [sum_Ico_succ_top hk, ih]; ring
theorem completionAbelAtom_sum (F : ℕ → ℂ) {n L : ℕ} (hn : n ∈ Ioc 0 L) :
    (∑ j ∈ Ioc 0 L, if n ≤ j then completionAbelAtom F L j else 0) = F n := by
  have hfilter : (Ioc 0 L).filter (fun j => n ≤ j) = Ico n (L+1) := by
    ext j
    have hn₀ := (mem_Ioc.mp hn).1
    simp only [mem_filter, mem_Ioc, mem_Ico]
    omega
  rw [← sum_filter, hfilter, sum_Ico_succ_top (mem_Ioc.mp hn).2]
  have hmid : (∑ j ∈ Ico n L, completionAbelAtom F L j) =
      ∑ j ∈ Ico n L, (F j-F (j+1)) := by
    apply sum_congr rfl
    intro j hj
    exact if_neg (mem_Ico.mp hj).2.ne
  rw [hmid, completionAbel_telescope F (mem_Ioc.mp hn).2]
  rw [show completionAbelAtom F L L = F L by simp [completionAbelAtom]]
  ring
private def threeAxisAbelGrid (L : Fin 3 → ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Ioc 0 (L 0) ×ˢ (Ioc 0 (L 1) ×ˢ Ioc 0 (L 2))
private def threeAxisBelowPrefix (v j : ℕ × ℕ × ℕ) : Prop :=
  v.1 ≤ j.1 ∧ v.2.1 ≤ j.2.1 ∧ v.2.2 ≤ j.2.2
private instance instDecidableThreeAxisBelowPrefix (v j : ℕ × ℕ × ℕ) :
    Decidable (threeAxisBelowPrefix v j) := by
  unfold threeAxisBelowPrefix
  infer_instance
private def threeAxisAbelPrefix (T : Finset (ℕ × ℕ × ℕ)) (j : ℕ × ℕ × ℕ) :
    Finset (ℕ × ℕ × ℕ) := T.filter fun v => threeAxisBelowPrefix v j
theorem threeAxisAbelPrefix_subset (T : Finset (ℕ × ℕ × ℕ)) (j : ℕ × ℕ × ℕ) :
    threeAxisAbelPrefix T j ⊆ T := filter_subset _ _
private def threeAxisAbelAtom (F : Fin 3 → ℕ → ℂ) (L : Fin 3 → ℕ) (j : ℕ × ℕ × ℕ) : ℂ :=
  completionAbelAtom (F 0) (L 0) j.1 *
    (completionAbelAtom (F 1) (L 1) j.2.1 * completionAbelAtom (F 2) (L 2) j.2.2)
theorem threeAxisAbelTensor_sum (F : Fin 3 → ℕ → ℂ) (L : Fin 3 → ℕ)
    {v : ℕ × ℕ × ℕ} (hv : v ∈ threeAxisAbelGrid L) :
    (∑ j ∈ threeAxisAbelGrid L, if threeAxisBelowPrefix v j then threeAxisAbelAtom F L j else 0) =
      F 0 v.1*(F 1 v.2.1*F 2 v.2.2) := by
  have hv₀ : v.1 ∈ Ioc 0 (L 0) := (mem_product.mp hv).1
  have hv₁ : v.2.1 ∈ Ioc 0 (L 1) := (mem_product.mp (mem_product.mp hv).2).1
  have hv₂ : v.2.2 ∈ Ioc 0 (L 2) := (mem_product.mp (mem_product.mp hv).2).2
  let a₀ (j : ℕ) := if v.1 ≤ j then completionAbelAtom (F 0) (L 0) j else 0
  let a₁ (j : ℕ) := if v.2.1 ≤ j then completionAbelAtom (F 1) (L 1) j else 0
  let a₂ (j : ℕ) := if v.2.2 ≤ j then completionAbelAtom (F 2) (L 2) j else 0
  have hpoint (j₀ j₁ j₂ : ℕ) :
      (if threeAxisBelowPrefix v (j₀,j₁,j₂) then threeAxisAbelAtom F L (j₀,j₁,j₂) else 0) =
        a₀ j₀*(a₁ j₁*a₂ j₂) := by
    by_cases h₀ : v.1 ≤ j₀ <;> by_cases h₁ : v.2.1 ≤ j₁ <;> by_cases h₂ : v.2.2 ≤ j₂ <;>
      simp [a₀, a₁, a₂, threeAxisBelowPrefix, threeAxisAbelAtom, h₀, h₁, h₂]
  calc
    _ = ∑ j₀ ∈ Ioc 0 (L 0), ∑ j₁ ∈ Ioc 0 (L 1), ∑ j₂ ∈ Ioc 0 (L 2),
        a₀ j₀*(a₁ j₁*a₂ j₂) := by simp only [threeAxisAbelGrid, sum_product, hpoint]
    _ = (∑ j₀ ∈ Ioc 0 (L 0), a₀ j₀) *
        ((∑ j₁ ∈ Ioc 0 (L 1), a₁ j₁)*(∑ j₂ ∈ Ioc 0 (L 2), a₂ j₂)) := by
      calc
        _ = ∑ j₀ ∈ Ioc 0 (L 0), a₀ j₀ *
            (∑ j₁ ∈ Ioc 0 (L 1), a₁ j₁ * (∑ j₂ ∈ Ioc 0 (L 2), a₂ j₂)) := by
          apply sum_congr rfl
          intro j₀ _
          rw [mul_sum]
          apply sum_congr rfl
          intro j₁ _
          conv_rhs => rw [mul_sum, mul_sum]
        _ = _ := by simp only [← sum_mul]
    _ = _ := by
      rw [show (∑ j ∈ Ioc 0 (L 0), a₀ j) = F 0 v.1 from completionAbelAtom_sum _ hv₀,
        show (∑ j ∈ Ioc 0 (L 1), a₁ j) = F 1 v.2.1 from completionAbelAtom_sum _ hv₁,
        show (∑ j ∈ Ioc 0 (L 2), a₂ j) = F 2 v.2.2 from completionAbelAtom_sum _ hv₂]
theorem threeAxisAbelTensor_exchange {I : Type*} (S : Finset I)
    (T : Finset (ℕ × ℕ × ℕ)) (L : Fin 3 → ℕ) (hT : T ⊆ threeAxisAbelGrid L)
    (F : I → Fin 3 → ℕ → ℂ) (G : I → ℕ × ℕ × ℕ → ℂ) :
    (∑ i ∈ S, ∑ v ∈ T, G i v*(F i 0 v.1*(F i 1 v.2.1*F i 2 v.2.2))) =
      ∑ j ∈ threeAxisAbelGrid L, ∑ i ∈ S, ∑ v ∈ threeAxisAbelPrefix T j,
        G i v*threeAxisAbelAtom (F i) L j := by
  let V (i : I) (v j : ℕ × ℕ × ℕ) :=
    if threeAxisBelowPrefix v j then G i v*threeAxisAbelAtom (F i) L j else 0
  calc
    _ = ∑ i ∈ S, ∑ v ∈ T, ∑ j ∈ threeAxisAbelGrid L, V i v j := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro v hv
      rw [← threeAxisAbelTensor_sum (F i) L (hT hv), mul_sum]
      apply sum_congr rfl
      intro j _
      by_cases hj : threeAxisBelowPrefix v j <;> simp [V, hj]
    _ = ∑ i ∈ S, ∑ j ∈ threeAxisAbelGrid L, ∑ v ∈ T, V i v j :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ j ∈ threeAxisAbelGrid L, ∑ i ∈ S, ∑ v ∈ T, V i v j := sum_comm
    _ = _ := by simp only [threeAxisAbelPrefix, sum_filter, V]
private def completionAbelSeminorm (f : 𝓢(ℝ, ℂ)) : ℝ :=
  1 + SchwartzMap.seminorm ℂ 0 0 f + SchwartzMap.seminorm ℂ 1 1 f
private theorem completionAbelSeminorm_nonneg_parts (f : 𝓢(ℝ, ℂ)) :
    0 ≤ SchwartzMap.seminorm ℂ 0 0 f ∧ 0 ≤ SchwartzMap.seminorm ℂ 1 1 f := by
  constructor
  · exact (norm_nonneg _).trans (SchwartzMap.norm_le_seminorm ℂ f 0)
  · simpa only [abs_zero, pow_one, zero_mul] using SchwartzMap.le_seminorm' ℂ 1 1 f 0
theorem completionAbelSeminorm_pos (f : 𝓢(ℝ, ℂ)) :
    0 < completionAbelSeminorm f := by
  have h := completionAbelSeminorm_nonneg_parts f
  dsimp only [completionAbelSeminorm]
  linarith [h.1, h.2]
private def completionAbelEnvelope (f : 𝓢(ℝ, ℂ)) (L j : ℕ) : ℝ :=
  completionAbelSeminorm f*((if j = L then 1 else 0)+(j : ℝ)⁻¹)
theorem completionAbelEnvelope_pos (f : 𝓢(ℝ, ℂ)) (L : ℕ) {j : ℕ} (hj : 0 < j) :
    0 < completionAbelEnvelope f L j := by
  have hterm : (0 : ℝ) ≤ if j=L then 1 else 0 := by split_ifs <;> norm_num
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  unfold completionAbelEnvelope
  exact mul_pos (completionAbelSeminorm_pos f) (add_pos_of_nonneg_of_pos hterm (inv_pos.mpr hj'))
theorem schwartzAbelAtom_norm_le (f : 𝓢(ℝ, ℂ)) (a : ℝ) {L j : ℕ} (hj : j ∈ Ioc 0 L) :
    ‖completionAbelAtom (fun n => f (a*n)) L j‖ ≤ completionAbelEnvelope f L j := by
  have hs := completionAbelSeminorm_nonneg_parts f
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr (mem_Ioc.mp hj).1
  have hs₀ : SchwartzMap.seminorm ℂ 0 0 f ≤ completionAbelSeminorm f := by
    dsimp only [completionAbelSeminorm]
    linarith [hs.2]
  have hs₁ : SchwartzMap.seminorm ℂ 1 1 f ≤ completionAbelSeminorm f := by
    dsimp only [completionAbelSeminorm]
    linarith [hs.1]
  by_cases hL : j=L
  · simp only [completionAbelAtom, completionAbelEnvelope, if_pos hL]
    exact (SchwartzMap.norm_le_seminorm ℂ f _).trans (hs₀.trans
      (le_mul_of_one_le_right (completionAbelSeminorm_pos f).le
        (le_add_of_nonneg_right (inv_nonneg.mpr hj'.le))))
  · let g : ℝ → ℂ := fun u => f (a*u)
    have hg (u : ℝ) : HasDerivAt g (a • deriv (fun x : ℝ => f x) (a*u)) u :=
      (f.differentiable (a*u)).hasDerivAt.scomp u (hasDerivAt_const_mul a)
    have hdiff (u : ℝ) (hu : (j : ℝ) ≤ u) :
        ‖deriv g u‖ ≤ (SchwartzMap.seminorm ℂ 1 1 f)/(j : ℝ) := by
      apply (le_div_iff₀ hj').mpr
      calc
        _ ≤ ‖deriv g u‖*u := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
        _ = |a*u| * ‖deriv (fun x : ℝ => f x) (a*u)‖ := by
          rw [(hg u).deriv, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hj'.le.trans hu)]
          ring
        _ ≤ _ := by simpa only [pow_one, iteratedDeriv_one] using
          SchwartzMap.le_seminorm' ℂ 1 1 f (a*u)
    have hI : (j : ℝ) ∈ Set.Icc (j : ℝ) ((j : ℝ)+1) := ⟨le_rfl, by linarith⟩
    have hJ : ((j : ℝ)+1) ∈ Set.Icc (j : ℝ) ((j : ℝ)+1) := ⟨by linarith, le_rfl⟩
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u _ => (hg u).differentiableAt) (fun u hu => hdiff u hu.1) (convex_Icc _ _) hJ hI
    rw [show (j : ℝ)-((j : ℝ)+1) = -1 by ring, norm_neg, norm_one, mul_one] at h
    simp only [completionAbelAtom, completionAbelEnvelope, if_neg hL, zero_add,
      Nat.cast_add, Nat.cast_one, ← div_eq_mul_inv]
    exact h.trans (div_le_div_of_nonneg_right hs₁ hj'.le)
theorem sum_completionAbelEnvelope_le (f : 𝓢(ℝ, ℂ)) {L : ℕ} (hL : 1 ≤ L) :
    (∑ j ∈ Ioc 0 L, completionAbelEnvelope f L j) ≤
      completionAbelSeminorm f*(2+Real.log L) := by
  have hI : Ioc 0 L = Icc 1 L := by
    ext j
    simp only [mem_Ioc, mem_Icc]
    omega
  have hsum : (∑ j ∈ Ioc 0 L, (j : ℝ)⁻¹) ≤ 1+Real.log L := by
    rw [hI]
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log L
  have htop : L ∈ Ioc 0 L := mem_Ioc.mpr ⟨hL, le_rfl⟩
  calc
    _ = completionAbelSeminorm f*(1+∑ j ∈ Ioc 0 L, (j : ℝ)⁻¹) := by
      simp only [completionAbelEnvelope, ← mul_sum, sum_add_distrib, sum_ite_eq', htop, if_pos]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (completionAbelSeminorm_pos f).le
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualCoprimeNonzero -/
section
noncomputable section
open Finset
open scoped BigOperators SchwartzMap FourierTransform
namespace H1Tail.TypeIII
private def threeAxisHomogeneousCongruence {w : ℕ} [NeZero w] (a : (ZMod w)ˣ)
    (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ) (L : Fin 3 → ℕ) : ℂ :=
  threeAxisFirstPoissonPrefix w N *
    ∑ h₁ ∈ firstNonzeroFourierAxis (L 0), ∑ h₂ ∈ firstNonzeroFourierAxis (L 1),
      ∑ h₃ ∈ firstNonzeroFourierAxis (L 2),
        threeAxisHomogeneousWeight w ψ N h₁ h₂ h₃ *
          threeAxisTransform a (h₁ : ZMod w) (h₂ : ZMod w) (h₃ : ZMod w)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualFirstCRTReindex -/
section
noncomputable section
open Finset
open scoped BigOperators SchwartzMap FourierTransform
namespace H1Tail.TypeIII
private structure FirstFrequencyExtractionLabel where
  D : ℕ
  D₀ : ℕ
  E₁ : ℕ
  E₂ : ℕ
  E₃ : ℕ
  deriving DecidableEq
private def FirstFrequencyExtractionLabel.reconstruct
    (a : FirstFrequencyExtractionLabel) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (((a.D₀*a.E₁ : ℕ) : ℤ)*v.1, ((a.D₀*a.E₂ : ℕ) : ℤ)*v.2.1,
    ((a.D₀*a.E₃ : ℕ) : ℤ)*v.2.2)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIExtractionEuler -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace H1Tail.TypeIII
private theorem geometric_sum_range_le_four {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 3/4) :
    ∀ n : ℕ, (∑ j ∈ range n, z^j) ≤ 4 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ', pow_zero]
    simp only [pow_succ', ← mul_sum]
    linarith [mul_le_mul_of_nonneg_left ih hz]
private def extractedAxisPrimeWeight (p : ℝ) (present : Bool) (j : ℕ) : ℝ :=
  (if present = true ∨ j ≠ 0 then p else 1) * ((Real.sqrt p)⁻¹)^j
theorem extractedAxisPrimeWeight_nonneg {p : ℝ} (hp : 0 ≤ p) (present : Bool) (j : ℕ) :
    0 ≤ extractedAxisPrimeWeight p present j := by
  unfold extractedAxisPrimeWeight
  split_ifs <;> positivity
theorem extractedAxisPrimeWeight_sum_le {p : ℝ} (hp : 2 ≤ p) (present : Bool) (B : ℕ) :
    (∑ j ∈ range (B+1), extractedAxisPrimeWeight p present j) ≤
      5 * (if present = true then p else Real.sqrt p) := by
  have hp₀ : 0 ≤ p := by linarith
  let s := Real.sqrt p
  let z := s⁻¹
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s^2 = p := Real.sq_sqrt hp₀
  have hs : (4/3 : ℝ) ≤ s := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (add_nonneg hs₀ (by norm_num : (0 : ℝ) ≤ 4/3))]
  have hspos : 0 < s := by linarith
  have hz₀ : 0 ≤ z := inv_nonneg.mpr hs₀
  have hz : z ≤ 3/4 := by
    change s⁻¹ ≤ _
    rw [← one_div]
    exact (div_le_iff₀ hspos).mpr (by linarith)
  have hgeom := geometric_sum_range_le_four hz₀ hz
  cases present with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    have hstart : extractedAxisPrimeWeight p false 0 = 1 := by simp [extractedAxisPrimeWeight]
    have hsucc (j : ℕ) : extractedAxisPrimeWeight p false (j+1) = (p*z)*z^j := by
      simp [extractedAxisPrimeWeight, z, s, pow_succ', mul_assoc]
    rw [sum_range_succ', hstart]
    simp_rw [hsucc, ← mul_sum]
    have hpz : p*z = s := by
      calc
        _ = s^2 * z := by rw [hss]
        _ = _ := by rw [pow_two, mul_assoc, show s*z = 1 from mul_inv_cancel₀ hspos.ne', mul_one]
    rw [hpz]
    linarith [mul_le_mul_of_nonneg_left (hgeom B) hs₀]
  | true =>
    have hterm (j : ℕ) : extractedAxisPrimeWeight p true j = p*z^j := by
      simp [extractedAxisPrimeWeight, z, s]
    simp_rw [hterm, ← mul_sum]
    simp only [if_true]
    linarith [mul_le_mul_of_nonneg_left (hgeom (B+1)) hp₀]
theorem extractedPrimeContribution_le {p : ℝ} (hp : 2 ≤ p) (present : Bool) (B₁ B₂ B₃ : ℕ) :
    ((∑ j ∈ range (B₁+1), extractedAxisPrimeWeight p present j) *
      (∑ j ∈ range (B₂+1), extractedAxisPrimeWeight p present j) *
      (∑ j ∈ range (B₃+1), extractedAxisPrimeWeight p present j)) /
      (p^2 * Real.sqrt p * (if present = true then p*Real.sqrt p else 1)) ≤ 125/p := by
  have hp₀ : 0 < p := by linarith
  let w := if present = true then p else Real.sqrt p
  have h₁ := extractedAxisPrimeWeight_sum_le hp present B₁
  have h₂ := extractedAxisPrimeWeight_sum_le hp present B₂
  have h₃ := extractedAxisPrimeWeight_sum_le hp present B₃
  have hpos (B : ℕ) : 0 ≤ ∑ j ∈ range (B+1), extractedAxisPrimeWeight p present j :=
    sum_nonneg fun j _ => extractedAxisPrimeWeight_nonneg hp₀.le present j
  have hw : 0 ≤ w := by dsimp [w]; split_ifs <;> positivity
  have hprod :
      (∑ j ∈ range (B₁+1), extractedAxisPrimeWeight p present j) *
      (∑ j ∈ range (B₂+1), extractedAxisPrimeWeight p present j) *
      (∑ j ∈ range (B₃+1), extractedAxisPrimeWeight p present j) ≤ (5*w)^3 := by
    calc
      _ ≤ (5*w)*(5*w)*(5*w) :=
        mul_le_mul (mul_le_mul h₁ h₂ (hpos _) (by positivity)) h₃ (hpos _) (by positivity)
      _ = _ := by ring
  apply (div_le_iff₀ (show 0 < p^2 * Real.sqrt p *
      (if present = true then p*Real.sqrt p else 1) by split_ifs <;> positivity)).mpr
  refine hprod.trans_eq ?_
  have hs := Real.sq_sqrt hp₀.le
  cases present with
  | false =>
    change (5*Real.sqrt p)^3 = 125/p * (p^2*Real.sqrt p*1)
    calc
      _ = 125*(Real.sqrt p)^2*Real.sqrt p := by ring
      _ = 125*p*Real.sqrt p := by rw [hs]
      _ = _ := by field_simp [hp₀.ne'] <;> ring
  | true =>
    change (5*p)^3 = 125/p * (p^2*Real.sqrt p*(p*Real.sqrt p))
    calc
      _ = 125*p^3 := by ring
      _ = 125*p^2*(Real.sqrt p)^2 := by rw [hs]; ring
      _ = _ := by field_simp [hp₀.ne'] <;> ring
end H1Tail.TypeIII
end
end
/- H1BTypeIIIExtractionEulerProduct -/
section
noncomputable section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Tail.TypeIII
private def extractedPrimeContribution (p : ℝ) (present : Bool) (B₁ B₂ B₃ : ℕ) : ℝ :=
    ((∑ j ∈ range (B₁+1), extractedAxisPrimeWeight p present j) *
      (∑ j ∈ range (B₂+1), extractedAxisPrimeWeight p present j) *
      (∑ j ∈ range (B₃+1), extractedAxisPrimeWeight p present j)) /
      (p^2 * Real.sqrt p * (if present = true then p*Real.sqrt p else 1))
theorem extractedPrimeContribution_nonneg {p : ℝ} (hp : 0 ≤ p)
    (present : Bool) (B₁ B₂ B₃ : ℕ) :
    0 ≤ extractedPrimeContribution p present B₁ B₂ B₃ := by
  have h (B : ℕ) : 0 ≤ ∑ j ∈ range (B+1), extractedAxisPrimeWeight p present j :=
    sum_nonneg fun j _ => extractedAxisPrimeWeight_nonneg hp present j
  apply div_nonneg (mul_nonneg (mul_nonneg (h B₁) (h B₂)) (h B₃))
  cases present <;> simp only [Bool.false_eq_true, if_false] <;> positivity
private def extractedCofactorBoxContribution (D : ℕ)
    (B₁ B₂ B₃ : ↥D.primeFactors → ℕ) : ℝ :=
  ∑ f : ↥D.primeFactors → Bool, ∏ p : ↥D.primeFactors,
    extractedPrimeContribution (p.val : ℝ) (f p) (B₁ p) (B₂ p) (B₃ p)
theorem extractedCofactorBoxContribution_le {D : ℕ} (hs : Squarefree D)
    (B₁ B₂ B₃ : ↥D.primeFactors → ℕ) :
    extractedCofactorBoxContribution D B₁ B₂ B₃ ≤ 250^D.primeFactors.card/(D : ℝ) := by
  classical
  let F (p : ↥D.primeFactors) (f : Bool) :=
    extractedPrimeContribution (p.val : ℝ) f (B₁ p) (B₂ p) (B₃ p)
  have h (p : ↥D.primeFactors) : (∑ f : Bool, F p f) ≤ 250/(p.val : ℝ) := by
    have hp : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors p.property).two_le
    rw [Fintype.sum_bool]
    calc
      _ ≤ 125/(p.val : ℝ) + 125/(p.val : ℝ) :=
        add_le_add (extractedPrimeContribution_le hp true (B₁ p) (B₂ p) (B₃ p))
          (extractedPrimeContribution_le hp false (B₁ p) (B₂ p) (B₃ p))
      _ = _ := by ring
  have hD : (∏ p : ↥D.primeFactors, p.val) = D :=
    (prod_coe_sort D.primeFactors id).trans (Nat.prod_primeFactors_of_squarefree hs)
  calc
    _ = ∏ p : ↥D.primeFactors, ∑ f : Bool, F p f := (Fintype.prod_sum F).symm
    _ ≤ ∏ p : ↥D.primeFactors, 250/(p.val : ℝ) :=
      prod_le_prod
        (fun p _ => sum_nonneg fun f _ =>
          extractedPrimeContribution_nonneg (Nat.cast_nonneg _) f (B₁ p) (B₂ p) (B₃ p))
        (fun p _ => h p)
    _ = _ := by
      rw [prod_div_distrib, prod_const, card_univ, Fintype.card_coe, ← Nat.cast_prod, hD]
private theorem fouvryTau_squarefree_eq {D : ℕ} (hD : D ≠ 0) (hs : Squarefree D) (K : ℕ) :
    fouvryTau K D = K^D.primeFactors.card := by
  rw [(fouvryTau_multiplicative K).multiplicative_factorization _ hD]
  simp only [Finsupp.prod, Nat.support_factorization]
  calc
    _ = ∏ _p ∈ D.primeFactors, K := by
      apply prod_congr rfl
      intro p hp
      have hPrime := Nat.prime_of_mem_primeFactors hp
      rw [Nat.factorization_eq_one_of_squarefree hs hPrime (Nat.dvd_of_mem_primeFactors hp)]
      simpa [Nat.multichoose_eq] using fouvryTau_prime_pow hPrime K 1
    _ = _ := by rw [prod_const]
theorem extractedCofactorBoxContribution_sum_le (S : Finset ℕ) {R : ℕ} (hR : 1 ≤ R)
    (hS : ∀ D ∈ S, 0 < D ∧ D ≤ R ∧ Squarefree D)
    (B₁ B₂ B₃ : ∀ D : ℕ, ↥D.primeFactors → ℕ) :
    (∑ D ∈ S, extractedCofactorBoxContribution D (B₁ D) (B₂ D) (B₃ D)) ≤
      (1+Real.log R)^250 := by
  have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  calc
    _ ≤ ∑ D ∈ S, (fouvryTau 250 D : ℝ)/(D : ℝ) := by
      apply sum_le_sum
      intro D hD
      obtain ⟨hp, _, hs⟩ := hS D hD
      rw [fouvryTau_squarefree_eq hp.ne' hs, Nat.cast_pow, Nat.cast_ofNat]
      exact extractedCofactorBoxContribution_le hs (B₁ D) (B₂ D) (B₃ D)
    _ ≤ ∑ D ∈ Ioc 0 R, (fouvryTau 250 D : ℝ)/(D : ℝ) :=
      sum_le_sum_of_subset_of_nonneg
        (fun D hD => mem_Ioc.mpr ⟨(hS D hD).1, (hS D hD).2.1⟩)
        (fun _ _ _ => by positivity)
    _ ≤ _ := by
      simpa only [Nat.floor_natCast] using sum_fouvryTau_div_le_real 250 hR'
end H1Tail.TypeIII
end
end
/- H1BTypeIIIExtractionWeights -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
theorem primeFactors_filter_dvd_eq {D G : ℕ}
    (hD : D ≠ 0) (hG : G ≠ 0) (hGD : G ∣ D) :
    D.primeFactors.filter (fun p => p ∣ G) = G.primeFactors := by
  ext p
  simp only [mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, _, _⟩, hd⟩
    exact ⟨hp, hd, hG⟩
  · rintro ⟨hp, hd, _⟩
    exact ⟨⟨hp, hd.trans hGD, hD⟩, hd⟩
private theorem sqrt_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x^k) = (Real.sqrt x)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih, pow_succ]
theorem extractedFactorization_prod_eq {D E : ℕ} (hE : E ≠ 0)
    (hED : E.primeFactors ⊆ D.primeFactors) :
    (∏ p ∈ D.primeFactors, p^(E.factorization p)) = E := by
  have hEprod : (∏ p ∈ E.primeFactors, p^(E.factorization p)) = E := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hE
  calc
    _ = ∏ p ∈ E.primeFactors, p^(E.factorization p) := by
      symm
      apply prod_subset hED
      intro p _ hp
      have hzero : E.factorization p = 0 := by
        by_contra hn
        apply hp
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr hn
      rw [hzero, pow_zero]
    _ = _ := hEprod
theorem extractedAxisPrimeWeight_prod_eq {D D₀ E : ℕ}
    (hs : Squarefree D) (hD : D ≠ 0) (hE : E ≠ 0) (hED : E.primeFactors ⊆ D.primeFactors) :
    (∏ p ∈ D.primeFactors,
      extractedAxisPrimeWeight (p : ℝ) (decide (p ∣ D₀)) (E.factorization p)) =
        (Nat.gcd (D₀*E) D : ℝ)/Real.sqrt E := by
  classical
  let G := Nat.gcd (D₀*E) D
  have hG : G ≠ 0 := (Nat.gcd_pos_of_pos_right (D₀*E) (Nat.pos_of_ne_zero hD)).ne'
  have hGD : G ∣ D := Nat.gcd_dvd_right _ _
  have hsG : Squarefree G := Squarefree.squarefree_of_dvd hGD hs
  have hpflag (p : ℕ) (hp : p ∈ D.primeFactors) :
      (decide (p ∣ D₀) = true ∨ E.factorization p ≠ 0) ↔ p ∣ G := by
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hd' := Nat.dvd_of_mem_primeFactors hp
    have hE' : E.factorization p ≠ 0 ↔ p ∣ E := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization, Nat.mem_primeFactors]
      simp [hp', hE]
    change _ ↔ p ∣ Nat.gcd (D₀*E) D
    rw [hE', Nat.dvd_gcd_iff, hp'.dvd_mul]
    simp [hd']
  have hflag :
      (∏ p ∈ D.primeFactors, if decide (p ∣ D₀) = true ∨ E.factorization p ≠ 0
        then (p : ℝ) else 1) = (G : ℝ) := by
    calc
      _ = ∏ p ∈ D.primeFactors, if p ∣ G then (p : ℝ) else 1 :=
        prod_congr rfl (fun p hp => by
          by_cases h : p ∣ G
          · rw [if_pos ((hpflag p hp).mpr h), if_pos h]
          · rw [if_neg (fun hh => h ((hpflag p hp).mp hh)), if_neg h])
      _ = _ := by
        rw [← prod_filter, primeFactors_filter_dvd_eq hD hG hGD, ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree hsG]
  have hprodE := extractedFactorization_prod_eq hE hED
  have hsqrtE : (∏ p ∈ D.primeFactors, (Real.sqrt p)^(E.factorization p)) = Real.sqrt E := by
    have hc : (∏ p ∈ D.primeFactors, (p : ℝ)^(E.factorization p)) = (E : ℝ) := by
      exact_mod_cast hprodE
    rw [← hc, Real.sqrt_prod D.primeFactors (fun _ _ => by positivity)]
    apply prod_congr rfl
    intro p _
    exact (sqrt_pow_of_nonneg (Nat.cast_nonneg p) (E.factorization p)).symm
  unfold extractedAxisPrimeWeight
  rw [prod_mul_distrib, hflag, div_eq_mul_inv]
  simp only [inv_pow, Finset.prod_inv_distrib, hsqrtE, G]
theorem extractedFlagProduct_eq {D D₀ : ℕ} (hs : Squarefree D) (hD : D ≠ 0)
    (hD₀ : D₀ ≠ 0) (hd : D₀ ∣ D) :
    (∏ p ∈ D.primeFactors, if p ∣ D₀ then (p : ℝ)*Real.sqrt p else 1) =
      (D₀ : ℝ)*Real.sqrt D₀ := by
  have hD₀sf : Squarefree D₀ := Squarefree.squarefree_of_dvd hd hs
  have h : (∏ p ∈ D₀.primeFactors, (p : ℝ)) = (D₀ : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hD₀sf]
  rw [← prod_filter, primeFactors_filter_dvd_eq hD hD₀ hd, prod_mul_distrib, h,
    ← Real.sqrt_prod D₀.primeFactors (fun _ _ => by positivity), h]
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualExtractionGrid -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
private theorem coprime_of_extracted_primeSupport {a D E : ℕ}
    (hE : E ≠ 0) (hs : E.primeFactors ⊆ D.primeFactors) (ha : a.Coprime D) :
    a.Coprime E := by
  rw [← extractedFactorization_prod_eq hE hs]
  exact Nat.Coprime.prod_right fun p hp =>
    (Nat.Coprime.of_dvd_right (Nat.dvd_of_mem_primeFactors hp) ha).pow_right _
private theorem extracted_axis_gcd_cancel {D h F : ℕ} (hc : h.Coprime D) :
    D.gcd (F*h) = D.gcd F := by
  simpa only [Nat.gcd_comm, Nat.mul_comm] using hc.gcd_mul_right_cancel_right F
private def commonExtractedAxisGcd (D z₁ z₂ z₃ : ℕ) : ℕ := D.gcd (z₁.gcd (z₂.gcd z₃))
private theorem dvd_commonExtractedAxisGcd {d D z₁ z₂ z₃ : ℕ} :
    d ∣ commonExtractedAxisGcd D z₁ z₂ z₃ ↔ d ∣ D ∧ d ∣ z₁ ∧ d ∣ z₂ ∧ d ∣ z₃ := by
  simp only [commonExtractedAxisGcd, Nat.dvd_gcd_iff]
private theorem commonExtractedAxisGcd_congr {D a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}
    (h₁ : D.gcd a₁ = D.gcd b₁) (h₂ : D.gcd a₂ = D.gcd b₂)
    (h₃ : D.gcd a₃ = D.gcd b₃) :
    commonExtractedAxisGcd D a₁ a₂ a₃ = commonExtractedAxisGcd D b₁ b₂ b₃ := by
  have hiff {d a b : ℕ} (hd : d ∣ D) (h : D.gcd a = D.gcd b) : d ∣ a ↔ d ∣ b := by
    calc
      _ ↔ d ∣ D.gcd a := by simp [Nat.dvd_gcd_iff, hd]
      _ ↔ d ∣ D.gcd b := by rw [h]
      _ ↔ _ := by simp [Nat.dvd_gcd_iff, hd]
  apply Nat.dvd_antisymm
  · obtain ⟨hd,ha₁,ha₂,ha₃⟩ := dvd_commonExtractedAxisGcd.mp
      (dvd_refl (commonExtractedAxisGcd D a₁ a₂ a₃))
    exact dvd_commonExtractedAxisGcd.mpr ⟨hd,(hiff hd h₁).mp ha₁,(hiff hd h₂).mp ha₂,(hiff hd h₃).mp ha₃⟩
  · obtain ⟨hd,hb₁,hb₂,hb₃⟩ := dvd_commonExtractedAxisGcd.mp
      (dvd_refl (commonExtractedAxisGcd D b₁ b₂ b₃))
    exact dvd_commonExtractedAxisGcd.mpr ⟨hd,(hiff hd h₁).mpr hb₁,(hiff hd h₂).mpr hb₂,(hiff hd h₃).mpr hb₃⟩
private theorem extracted_axis_unique {D d E E' : ℕ} {v v' : ℤ}
    (hd : 0 < d) (hE : 0 < E) (hE' : 0 < E')
    (hs : E.primeFactors ⊆ D.primeFactors) (hs' : E'.primeFactors ⊆ D.primeFactors)
    (hc : v.natAbs.Coprime D) (hc' : v'.natAbs.Coprime D)
    (he : ((d*E : ℕ) : ℤ)*v = ((d*E' : ℕ) : ℤ)*v') : E = E' ∧ v = v' := by
  have hₙ := congrArg Int.natAbs he
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_assoc] at hₙ
  have hmag : E*v.natAbs = E'*v'.natAbs := mul_left_cancel₀ hd.ne' hₙ
  have hG₁ := extracted_axis_gcd_cancel (F := E')
    (coprime_of_extracted_primeSupport hE.ne' hs hc')
  have hG₂ := extracted_axis_gcd_cancel (F := E)
    (coprime_of_extracted_primeSupport hE'.ne' hs' hc)
  have hE₁ : E.gcd (E*v.natAbs) = E := Nat.gcd_eq_left ⟨_,rfl⟩
  have hE₂ : E'.gcd (E'*v'.natAbs) = E' := Nat.gcd_eq_left ⟨_,rfl⟩
  have hed : E ∣ E' := by
    have hg : E.gcd E' = E := by rw [← hG₁, ← hmag, hE₁]
    simpa only [hg] using Nat.gcd_dvd_right E E'
  have hed' : E' ∣ E := by
    have hg : E'.gcd E = E' := by rw [← hG₂, hmag, hE₂]
    simpa only [hg] using Nat.gcd_dvd_right E' E
  have hEq := Nat.dvd_antisymm hed hed'
  subst E'
  exact ⟨rfl,mul_left_cancel₀ (by exact_mod_cast (Nat.mul_pos hd hE).ne') he⟩
private def FirstFrequencyExtractionLabel.valid (a : FirstFrequencyExtractionLabel) : Prop :=
  a.D₀ ∣ a.D ∧ a.E₁.primeFactors ⊆ a.D.primeFactors ∧
    a.E₂.primeFactors ⊆ a.D.primeFactors ∧ a.E₃.primeFactors ⊆ a.D.primeFactors ∧
    a.D ∣ (a.D₀*a.E₁)*(a.D₀*a.E₂)*(a.D₀*a.E₃) ∧
    commonExtractedAxisGcd a.D (a.D₀*a.E₁) (a.D₀*a.E₂) (a.D₀*a.E₃) = a.D₀
private instance (a : FirstFrequencyExtractionLabel) : Decidable a.valid := by
  unfold FirstFrequencyExtractionLabel.valid
  infer_instance
private def actualExtractionLabelBox (R : ℕ) (L : Fin 3 → ℕ) : Finset FirstFrequencyExtractionLabel := by
  classical
  let T := Ioc 0 R ×ˢ (Ioc 0 R ×ˢ (Ioc 0 (L 0) ×ˢ (Ioc 0 (L 1) ×ˢ Ioc 0 (L 2))))
  exact (T.image (fun v => ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2⟩)).filter
    FirstFrequencyExtractionLabel.valid
theorem mem_actualExtractionLabelBox_iff (R : ℕ) (L : Fin 3 → ℕ)
    (a : FirstFrequencyExtractionLabel) :
    a ∈ actualExtractionLabelBox R L ↔
      a.D ∈ Ioc 0 R ∧ a.D₀ ∈ Ioc 0 R ∧ a.E₁ ∈ Ioc 0 (L 0) ∧
        a.E₂ ∈ Ioc 0 (L 1) ∧ a.E₃ ∈ Ioc 0 (L 2) ∧ a.valid := by
  classical
  unfold actualExtractionLabelBox
  constructor
  · intro ha
    obtain ⟨hm,hv⟩ := mem_filter.mp ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    simp only [mem_product] at hx
    exact ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2,hv⟩
  · intro ha
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(a.D,a.D₀,a.E₁,a.E₂,a.E₃),?_,?_⟩,ha.2.2.2.2.2⟩
    · simp only [mem_product]
      exact ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1,ha.2.2.2.2.1⟩
    · cases a
      rfl
private abbrev actualSignedFrequencyTriple := ℤ × ℤ × ℤ
private def actualFirstFrequencyTripleBox (L : Fin 3 → ℕ) : Finset actualSignedFrequencyTriple :=
  firstNonzeroFourierAxis (L 0) ×ˢ (firstNonzeroFourierAxis (L 1) ×ˢ firstNonzeroFourierAxis (L 2))
private def actualExtractedCofactorRows (Rbox : Finset ℕ) (R D : ℕ) : Finset ℕ :=
  (Ioc 0 (R/D)).filter fun r' => D*r' ∈ Rbox
private def actualExtractedSignedTripleBox (L : Fin 3 → ℕ) (a : FirstFrequencyExtractionLabel) :
    Finset actualSignedFrequencyTriple :=
  ((firstNonzeroFourierAxis (L 0/(a.D₀*a.E₁))).filter fun h => h.natAbs.Coprime a.D) ×ˢ
    (((firstNonzeroFourierAxis (L 1/(a.D₀*a.E₂))).filter fun h => h.natAbs.Coprime a.D) ×ˢ
      ((firstNonzeroFourierAxis (L 2/(a.D₀*a.E₃))).filter fun h => h.natAbs.Coprime a.D))
private def actualExtractedMagnitudeProduct (v : actualSignedFrequencyTriple) : ℕ :=
  v.1.natAbs*v.2.1.natAbs*v.2.2.natAbs
private def actualExtractedJointSupport (Rbox : Finset ℕ) (R : ℕ) (L : Fin 3 → ℕ)
    (a : FirstFrequencyExtractionLabel) : Finset (ℕ × actualSignedFrequencyTriple) :=
  (actualExtractedCofactorRows Rbox R a.D ×ˢ actualExtractedSignedTripleBox L a).filter fun z =>
    z.1.Coprime (actualExtractedMagnitudeProduct z.2)
private def restoreActualExtractedPoint (a : FirstFrequencyExtractionLabel)
    (z : ℕ × actualSignedFrequencyTriple) : ℕ × actualSignedFrequencyTriple :=
  (a.D*z.1,a.reconstruct z.2)
private theorem restoreActualAxis_cutoff {F L : ℕ} {h : ℤ} (hF : 0 < F)
    (hh : h ∈ firstNonzeroFourierAxis (L/F)) :
    ((F : ℤ)*h) ∈ firstNonzeroFourierAxis L := by
  rw [mem_firstNonzeroFourierAxis_iff, Int.natAbs_mul, Int.natAbs_natCast]
  have hn := (mem_firstNonzeroFourierAxis_iff _ _).mp hh
  exact ⟨Nat.mul_pos hF hn.1, (Nat.mul_le_mul_left F hn.2).trans (by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self L F)⟩
private theorem actualExtractionSupport_data {Rbox : Finset ℕ} {R : ℕ} {L : Fin 3 → ℕ}
    {a : FirstFrequencyExtractionLabel} {z : ℕ × actualSignedFrequencyTriple}
    (hz : z ∈ actualExtractedJointSupport Rbox R L a) :
    (z.1 ∈ Ioc 0 (R/a.D) ∧ a.D*z.1 ∈ Rbox) ∧
    (z.2.1 ∈ firstNonzeroFourierAxis (L 0/(a.D₀*a.E₁)) ∧ z.2.1.natAbs.Coprime a.D) ∧
    (z.2.2.1 ∈ firstNonzeroFourierAxis (L 1/(a.D₀*a.E₂)) ∧ z.2.2.1.natAbs.Coprime a.D) ∧
    (z.2.2.2 ∈ firstNonzeroFourierAxis (L 2/(a.D₀*a.E₃)) ∧ z.2.2.2.natAbs.Coprime a.D) ∧
    z.1.Coprime (actualExtractedMagnitudeProduct z.2) := by
  have h := mem_filter.mp hz
  have hg := mem_product.mp h.1
  have hf := mem_product.mp hg.2
  have hl := mem_product.mp hf.2
  exact ⟨mem_filter.mp hg.1,mem_filter.mp hf.1,mem_filter.mp hl.1,mem_filter.mp hl.2,h.2⟩
private theorem extractedMagnitudeProduct_reconstruct (a : FirstFrequencyExtractionLabel)
    (v : actualSignedFrequencyTriple) :
    actualExtractedMagnitudeProduct (a.reconstruct v) =
      ((a.D₀*a.E₁)*(a.D₀*a.E₂)*(a.D₀*a.E₃))*actualExtractedMagnitudeProduct v := by
  simp only [actualExtractedMagnitudeProduct, FirstFrequencyExtractionLabel.reconstruct,
    Int.natAbs_mul, Int.natAbs_natCast]
  ring
theorem restoreActualExtractedPoint_data {Rbox : Finset ℕ} {R : ℕ} {L : Fin 3 → ℕ}
    (hR : ∀ r ∈ Rbox, 0 < r ∧ r ≤ R ∧ Squarefree r)
    {a : FirstFrequencyExtractionLabel} (ha : a ∈ actualExtractionLabelBox R L)
    {z : ℕ × actualSignedFrequencyTriple} (hz : z ∈ actualExtractedJointSupport Rbox R L a) :
    let x := restoreActualExtractedPoint a z
    x ∈ Rbox ×ˢ actualFirstFrequencyTripleBox L ∧
      x.1.gcd (actualExtractedMagnitudeProduct x.2) = a.D ∧
      commonExtractedAxisGcd a.D x.2.1.natAbs x.2.2.1.natAbs x.2.2.2.natAbs = a.D₀ := by
  obtain ⟨hD,hd,hE₁,hE₂,hE₃,hvalid⟩ := (mem_actualExtractionLabelBox_iff R L a).mp ha
  obtain ⟨hdD,hs₁,hs₂,hs₃,hDprod,hD₀⟩ := hvalid
  obtain ⟨⟨hr',hr⟩,⟨hv₁,hc₁⟩,⟨hv₂,hc₂⟩,⟨hv₃,hc₃⟩,hres⟩ := actualExtractionSupport_data hz
  let F₁ := a.D₀*a.E₁
  let F₂ := a.D₀*a.E₂
  let F₃ := a.D₀*a.E₃
  have hd₀ := (mem_Ioc.mp hd).1
  have hf₁ : 0 < F₁ := Nat.mul_pos hd₀ (mem_Ioc.mp hE₁).1
  have hf₂ : 0 < F₂ := Nat.mul_pos hd₀ (mem_Ioc.mp hE₂).1
  have hf₃ : 0 < F₃ := Nat.mul_pos hd₀ (mem_Ioc.mp hE₃).1
  have hfreq : a.reconstruct z.2 ∈ actualFirstFrequencyTripleBox L :=
    mem_product.mpr ⟨restoreActualAxis_cutoff hf₁ hv₁, mem_product.mpr
      ⟨restoreActualAxis_cutoff hf₂ hv₂,restoreActualAxis_cutoff hf₃ hv₃⟩⟩
  have hc : a.D.Coprime z.1 := Nat.coprime_of_squarefree_mul (hR _ hr).2.2
  have hcd : z.1.Coprime a.D₀ := Nat.Coprime.of_dvd_right hdD hc.symm
  have hcf₁ : z.1.Coprime F₁ := hcd.mul_right
    (coprime_of_extracted_primeSupport (mem_Ioc.mp hE₁).1.ne' hs₁ hc.symm)
  have hcf₂ : z.1.Coprime F₂ := hcd.mul_right
    (coprime_of_extracted_primeSupport (mem_Ioc.mp hE₂).1.ne' hs₂ hc.symm)
  have hcf₃ : z.1.Coprime F₃ := hcd.mul_right
    (coprime_of_extracted_primeSupport (mem_Ioc.mp hE₃).1.ne' hs₃ hc.symm)
  have hcr : z.1.Coprime (actualExtractedMagnitudeProduct (a.reconstruct z.2)) := by
    rw [extractedMagnitudeProduct_reconstruct]
    exact (((hcf₁.mul_right hcf₂).mul_right hcf₃).mul_right hres)
  have hdiv : a.D ∣ actualExtractedMagnitudeProduct (a.reconstruct z.2) := by
    rw [extractedMagnitudeProduct_reconstruct]
    exact hDprod.trans ⟨_,rfl⟩
  have hfirst : (a.D*z.1).gcd (actualExtractedMagnitudeProduct (a.reconstruct z.2)) = a.D := by
    rw [hc.mul_gcd, Nat.gcd_eq_left hdiv, show z.1.gcd _ = 1 from hcr, mul_one]
  have hsecond :
      commonExtractedAxisGcd a.D (a.reconstruct z.2).1.natAbs
        (a.reconstruct z.2).2.1.natAbs (a.reconstruct z.2).2.2.natAbs = a.D₀ := by
    simp only [FirstFrequencyExtractionLabel.reconstruct, Int.natAbs_mul, Int.natAbs_natCast]
    exact (commonExtractedAxisGcd_congr (extracted_axis_gcd_cancel hc₁)
      (extracted_axis_gcd_cancel hc₂) (extracted_axis_gcd_cancel hc₃)).trans hD₀
  exact ⟨mem_product.mpr ⟨hr,hfreq⟩,hfirst,hsecond⟩
theorem restoreActualExtractedPoint_exists {q s R : ℕ} (hq : q.Prime) (hs : 0 < s)
    (hqs : q.Coprime s) {Rbox : Finset ℕ}
    (hR : ∀ r ∈ Rbox, 0 < r ∧ r ≤ R ∧ Squarefree r)
    (hqR : ∀ r ∈ Rbox, q.Coprime r) (hsR : ∀ r ∈ Rbox, r.Coprime s)
    (L : Fin 3 → ℕ) (hL : ∀ i, L i < q)
    {x : ℕ × actualSignedFrequencyTriple} (hx : x ∈ Rbox ×ˢ actualFirstFrequencyTripleBox L) :
    ∃ a ∈ actualExtractionLabelBox R L, ∃ z ∈ actualExtractedJointSupport Rbox R L a,
      restoreActualExtractedPoint a z = x := by
  have hr := (mem_product.mp hx).1
  have hv := (mem_product.mp hx).2
  let H : Fin 3 → ℤ := ![x.2.1,x.2.2.1,x.2.2.2]
  let D := x.1.gcd (actualExtractedMagnitudeProduct x.2)
  let d := commonExtractedAxisGcd D x.2.1.natAbs x.2.2.1.natAbs x.2.2.2.natAbs
  have hH (i : Fin 3) : H i ∈ firstNonzeroFourierAxis (L i) := by
    have hp := mem_product.mp hv
    have hp' := mem_product.mp hp.2
    fin_cases i
    · exact hp.1
    · exact hp'.1
    · exact hp'.2
  obtain ⟨hD,hd,_,_,hdD,_,hDr,_,_,_,_,E,u,hu⟩ := firstNonzeroFourierAxis_extract hq
    (hR _ hr).2.2 hs (hqR _ hr) hqs (hsR _ hr) L H hL hH
  change 0 < D at hD
  change 0 < d at hd
  change d ∣ D at hdD
  change D*(x.1/D) = x.1 at hDr
  let a : FirstFrequencyExtractionLabel := ⟨D,d,E 0,E 1,E 2⟩
  let z : ℕ × actualSignedFrequencyTriple := (x.1/D,u 0,u 1,u 2)
  have hRec : restoreActualExtractedPoint a z = x :=
    Prod.ext hDr (Prod.ext (hu 0).2.2.1.symm
      (Prod.ext (hu 1).2.2.1.symm (hu 2).2.2.1.symm))
  have hRec' : a.reconstruct z.2 = x.2 := congrArg Prod.snd hRec
  have hEc (i : Fin 3) : E i ≤ L i := by
    have hEq : (H i).natAbs = d*E i*(u i).natAbs := by
      have hAxis := (hu i).2.2.1
      change H i = ((d*E i : ℕ) : ℤ) * u i at hAxis
      rw [hAxis, Int.natAbs_mul, Int.natAbs_natCast]
    calc
      E i = 1 * E i * 1 := by simp
      _ ≤ d*E i*(u i).natAbs :=
        Nat.mul_le_mul (Nat.mul_le_mul hd (le_refl (E i))) (hu i).2.1
      _ = _ := hEq.symm
      _ ≤ _ := ((mem_firstNonzeroFourierAxis_iff _ _).mp (hH i)).2
  have hDle : D ≤ R := (Nat.le_of_dvd (hR _ hr).1 (Nat.gcd_dvd_left _ _)).trans (hR _ hr).2.1
  have hdle : d ≤ R := (Nat.le_of_dvd hD hdD).trans hDle
  have huD (i : Fin 3) : (u i).natAbs.Coprime D := (hu i).2.2.2.2.2.1
  have hFD : D ∣ (d*E 0)*(d*E 1)*(d*E 2) := by
    have hdiv : D ∣ actualExtractedMagnitudeProduct x.2 := Nat.gcd_dvd_right _ _
    have hco : (actualExtractedMagnitudeProduct z.2).Coprime D :=
      ((huD 0).mul_left (huD 1)).mul_left (huD 2)
    have hg := Nat.gcd_eq_left hdiv
    rw [← hRec', extractedMagnitudeProduct_reconstruct, extracted_axis_gcd_cancel hco] at hg
    exact hg ▸ Nat.gcd_dvd_right D ((d*E 0)*(d*E 1)*(d*E 2))
  have hg (i : Fin 3) : D.gcd (H i).natAbs = D.gcd (d*E i) := (hu i).2.2.2.2.2.2.1
  have hvalid : a.valid := ⟨hdD,(hu 0).2.2.2.2.1,(hu 1).2.2.2.2.1,(hu 2).2.2.2.2.1,
    hFD,(commonExtractedAxisGcd_congr (hg 0) (hg 1) (hg 2)).symm⟩
  have ha : a ∈ actualExtractionLabelBox R L := (mem_actualExtractionLabelBox_iff R L a).mpr
    ⟨mem_Ioc.mpr ⟨hD,hDle⟩,mem_Ioc.mpr ⟨hd,hdle⟩,mem_Ioc.mpr ⟨(hu 0).1,hEc 0⟩,
      mem_Ioc.mpr ⟨(hu 1).1,hEc 1⟩,mem_Ioc.mpr ⟨(hu 2).1,hEc 2⟩,hvalid⟩
  have hrpos : 0 < x.1/D := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,mul_zero] at hDr
    exact (hR _ hr).1.ne' hDr.symm
  have hrle : x.1/D ≤ R/D := Nat.div_le_div_right (hR _ hr).2.1
  have hrow : x.1/D ∈ actualExtractedCofactorRows Rbox R D :=
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨hrpos,hrle⟩,by simpa only [hDr] using hr⟩
  have huAxis (i : Fin 3) : u i ∈ firstNonzeroFourierAxis (L i/(d*E i)) :=
    (mem_firstNonzeroFourierAxis_iff _ _).mpr ⟨(hu i).2.1,(hu i).2.2.2.1⟩
  have hfreq : z.2 ∈ actualExtractedSignedTripleBox L a := mem_product.mpr
    ⟨mem_filter.mpr ⟨huAxis 0,huD 0⟩,mem_product.mpr
      ⟨mem_filter.mpr ⟨huAxis 1,huD 1⟩,mem_filter.mpr ⟨huAxis 2,huD 2⟩⟩⟩
  have hC : z.1.Coprime (actualExtractedMagnitudeProduct x.2) :=
    (threeAxisGcdDecomposition (h₁ := x.2.1.natAbs) (h₂ := x.2.2.1.natAbs)
      (h₃ := x.2.2.2.natAbs) (hR _ hr).2.2).2.2.2.2
  have hdiv : actualExtractedMagnitudeProduct z.2 ∣ actualExtractedMagnitudeProduct x.2 := by
    rw [← hRec', extractedMagnitudeProduct_reconstruct]
    exact ⟨_,Nat.mul_comm _ _⟩
  have hz : z ∈ actualExtractedJointSupport Rbox R L a :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hrow,hfreq⟩,Nat.Coprime.of_dvd_right hdiv hC⟩
  exact ⟨a,ha,z,hz,hRec⟩
theorem restoreActualExtractedPoint_inj {Rbox : Finset ℕ} {R : ℕ} {L : Fin 3 → ℕ}
    (hR : ∀ r ∈ Rbox, 0 < r ∧ r ≤ R ∧ Squarefree r)
    {a b : FirstFrequencyExtractionLabel}
    (ha : a ∈ actualExtractionLabelBox R L) (hb : b ∈ actualExtractionLabelBox R L)
    {z y : ℕ × actualSignedFrequencyTriple}
    (hz : z ∈ actualExtractedJointSupport Rbox R L a)
    (hy : y ∈ actualExtractedJointSupport Rbox R L b)
    (he : restoreActualExtractedPoint a z = restoreActualExtractedPoint b y) : a = b ∧ z = y := by
  have hza := restoreActualExtractedPoint_data hR ha hz
  have hyb := restoreActualExtractedPoint_data hR hb hy
  have hD : a.D = b.D := by rw [← hza.2.1, ← hyb.2.1, he]
  have hD₀ : a.D₀ = b.D₀ := by rw [← hza.2.2, ← hyb.2.2, hD, he]
  obtain ⟨haD,had,ha₁,ha₂,ha₃,_,hA₁,hA₂,hA₃,_,_⟩ :=
    (mem_actualExtractionLabelBox_iff R L a).mp ha
  obtain ⟨_,_,hb₁,hb₂,hb₃,_,hB₁,hB₂,hB₃,_,_⟩ :=
    (mem_actualExtractionLabelBox_iff R L b).mp hb
  obtain ⟨_,⟨_,hz₁⟩,⟨_,hz₂⟩,⟨_,hz₃⟩,_⟩ := actualExtractionSupport_data hz
  obtain ⟨_,⟨_,hy₁⟩,⟨_,hy₂⟩,⟨_,hy₃⟩,_⟩ := actualExtractionSupport_data hy
  have hEq₁ := congrArg (fun p : ℕ × actualSignedFrequencyTriple => p.2.1) he
  have hEq₂ := congrArg (fun p : ℕ × actualSignedFrequencyTriple => p.2.2.1) he
  have hEq₃ := congrArg (fun p : ℕ × actualSignedFrequencyTriple => p.2.2.2) he
  change ((a.D₀*a.E₁ : ℕ) : ℤ)*z.2.1 = ((b.D₀*b.E₁ : ℕ) : ℤ)*y.2.1 at hEq₁
  change ((a.D₀*a.E₂ : ℕ) : ℤ)*z.2.2.1 = ((b.D₀*b.E₂ : ℕ) : ℤ)*y.2.2.1 at hEq₂
  change ((a.D₀*a.E₃ : ℕ) : ℤ)*z.2.2.2 = ((b.D₀*b.E₃ : ℕ) : ℤ)*y.2.2.2 at hEq₃
  rw [← hD₀] at hEq₁ hEq₂ hEq₃
  have haxis {E E' : ℕ} {u u' : ℤ} (hE : 0 < E) (hE' : 0 < E')
      (hs : E.primeFactors ⊆ a.D.primeFactors) (hs' : E'.primeFactors ⊆ b.D.primeFactors)
      (hc : u.natAbs.Coprime a.D) (hc' : u'.natAbs.Coprime b.D)
      (heq : ((a.D₀*E : ℕ) : ℤ)*u = ((a.D₀*E' : ℕ) : ℤ)*u') :
      E = E' ∧ u = u' := extracted_axis_unique (mem_Ioc.mp had).1 hE hE'
        hs (by simpa only [hD] using hs') hc (by simpa only [hD] using hc') heq
  have h₁ := haxis (mem_Ioc.mp ha₁).1 (mem_Ioc.mp hb₁).1 hA₁ hB₁ hz₁ hy₁ hEq₁
  have h₂ := haxis (mem_Ioc.mp ha₂).1 (mem_Ioc.mp hb₂).1 hA₂ hB₂ hz₂ hy₂ hEq₂
  have h₃ := haxis (mem_Ioc.mp ha₃).1 (mem_Ioc.mp hb₃).1 hA₃ hB₃ hz₃ hy₃ hEq₃
  have hr := congrArg Prod.fst he
  change a.D*z.1 = b.D*y.1 at hr
  rw [← hD] at hr
  have hr' := mul_left_cancel₀ (mem_Ioc.mp haD).1.ne' hr
  have hab : a = b := by
    cases a
    cases b
    simp only [FirstFrequencyExtractionLabel.mk.injEq]
    exact ⟨hD,hD₀,h₁.1,h₂.1,h₃.1⟩
  exact ⟨hab,Prod.ext hr' (Prod.ext h₁.2 (Prod.ext h₂.2 h₃.2))⟩
theorem actualFirstFrequency_jointReindex {q s R : ℕ} (hq : q.Prime) (hs : 0 < s)
    (hqs : q.Coprime s) (Rbox : Finset ℕ)
    (hR : ∀ r ∈ Rbox, 0 < r ∧ r ≤ R ∧ Squarefree r)
    (hqR : ∀ r ∈ Rbox, q.Coprime r) (hsR : ∀ r ∈ Rbox, r.Coprime s)
    (L : Fin 3 → ℕ) (hL : ∀ i, L i < q) (K : ℕ → actualSignedFrequencyTriple → ℂ) :
    (∑ r ∈ Rbox, ∑ v ∈ actualFirstFrequencyTripleBox L, K r v) =
      ∑ a ∈ actualExtractionLabelBox R L, ∑ z ∈ actualExtractedJointSupport Rbox R L a,
        K (a.D*z.1) (a.reconstruct z.2) := by
  classical
  let T := (actualExtractionLabelBox R L).sigma (actualExtractedJointSupport Rbox R L)
  let f (w : Σ _ : FirstFrequencyExtractionLabel, ℕ × actualSignedFrequencyTriple) :=
    restoreActualExtractedPoint w.1 w.2
  have hImage : T.image f = Rbox ×ˢ actualFirstFrequencyTripleBox L := by
    ext x
    constructor
    · intro hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      have h := mem_sigma.mp hz
      exact (restoreActualExtractedPoint_data hR h.1 h.2).1
    · intro hx
      obtain ⟨a,ha,z,hz,hr⟩ := restoreActualExtractedPoint_exists hq hs hqs hR hqR hsR L hL hx
      exact mem_image.mpr ⟨⟨a,z⟩,mem_sigma.mpr ⟨ha,hz⟩,hr⟩
  have hInj : Set.InjOn f T := by
    intro x hx y hy hxy
    rcases x with ⟨a,z⟩
    rcases y with ⟨b,v⟩
    have ha := mem_sigma.mp hx
    have hb := mem_sigma.mp hy
    obtain ⟨rfl,rfl⟩ := restoreActualExtractedPoint_inj hR ha.1 hb.1 ha.2 hb.2 hxy
    rfl
  calc
    _ = ∑ x ∈ Rbox ×ˢ actualFirstFrequencyTripleBox L, K x.1 x.2 := (sum_product' _ _ _).symm
    _ = ∑ x ∈ T.image f, K x.1 x.2 := by rw [hImage]
    _ = ∑ z ∈ T, K (f z).1 (f z).2 := sum_image hInj
    _ = _ := by rw [sum_sigma] <;> rfl
theorem actualExtractionLabelBox_sum_boxes (R : ℕ) (L : Fin 3 → ℕ)
    (K : FirstFrequencyExtractionLabel → ℂ) :
    (∑ a ∈ actualExtractionLabelBox R L, K a) =
      ∑ D ∈ Ioc 0 R, ∑ d ∈ Ioc 0 R, ∑ E₁ ∈ Ioc 0 (L 0),
        ∑ E₂ ∈ Ioc 0 (L 1), ∑ E₃ ∈ Ioc 0 (L 2),
          if (⟨D,d,E₁,E₂,E₃⟩ : FirstFrequencyExtractionLabel).valid then K ⟨D,d,E₁,E₂,E₃⟩ else 0 := by
  classical
  unfold actualExtractionLabelBox
  rw [sum_filter, sum_image]
  · simp only [sum_product]
  · intro x _ y _ he
    exact Prod.ext (congrArg FirstFrequencyExtractionLabel.D he)
      (Prod.ext (congrArg FirstFrequencyExtractionLabel.D₀ he)
        (Prod.ext (congrArg FirstFrequencyExtractionLabel.E₁ he)
          (Prod.ext (congrArg FirstFrequencyExtractionLabel.E₂ he)
            (congrArg FirstFrequencyExtractionLabel.E₃ he))))
theorem actualExtractedCofactorRows_data {Rbox : Finset ℕ} {R D : ℕ}
    (hR : ∀ r ∈ Rbox, 0 < r ∧ r ≤ R ∧ Squarefree r)
    {r' : ℕ} (hr' : r' ∈ actualExtractedCofactorRows Rbox R D) :
    0 < r' ∧ D*r' ≤ R ∧ Squarefree r' := by
  have h := mem_filter.mp hr'
  exact ⟨(mem_Ioc.mp h.1).1,(hR _ h.2).2.1,(Nat.squarefree_mul_iff.mp (hR _ h.2).2.2).2.2⟩
theorem actualMarkedFirstFrequency_jointReindex {s R : ℕ} (hs : 0 < s)
    (Qbox Rbox Mbox : Finset ℕ) (L : Fin 3 → ℕ)
    (hR : ∀ r ∈ Rbox, 0 < r ∧ r ≤ R ∧ Squarefree r)
    (hsR : ∀ r ∈ Rbox, r.Coprime s)
    (hq : ∀ q ∈ Qbox, q.Prime ∧ q.Coprime s ∧
      (∀ r ∈ Rbox, q.Coprime r) ∧ (∀ i, L i < q))
    (K : ℕ → ℕ → ℕ → actualSignedFrequencyTriple → ℂ) :
    (∑ q ∈ Qbox, ∑ r ∈ Rbox, ∑ m ∈ Mbox, ∑ v ∈ actualFirstFrequencyTripleBox L, K q r m v) =
      ∑ a ∈ actualExtractionLabelBox R L, ∑ r' ∈ actualExtractedCofactorRows Rbox R a.D,
        ∑ q ∈ Qbox, ∑ m ∈ Mbox, ∑ v ∈ actualExtractedSignedTripleBox L a,
          if r'.Coprime (actualExtractedMagnitudeProduct v) then
            K q (a.D*r') m (a.reconstruct v) else 0 := by
  let F (a : FirstFrequencyExtractionLabel) (q m r' : ℕ) (v : actualSignedFrequencyTriple) :=
    if r'.Coprime (actualExtractedMagnitudeProduct v) then K q (a.D*r') m (a.reconstruct v) else 0
  calc
    _ = ∑ q ∈ Qbox, ∑ m ∈ Mbox, ∑ r ∈ Rbox, ∑ v ∈ actualFirstFrequencyTripleBox L, K q r m v :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ q ∈ Qbox, ∑ m ∈ Mbox, ∑ a ∈ actualExtractionLabelBox R L,
        ∑ z ∈ actualExtractedJointSupport Rbox R L a, K q (a.D*z.1) m (a.reconstruct z.2) := by
      apply sum_congr rfl
      intro q hq'
      apply sum_congr rfl
      intro m _
      exact actualFirstFrequency_jointReindex (hq q hq').1 hs (hq q hq').2.1 Rbox
        hR (hq q hq').2.2.1 hsR L (hq q hq').2.2.2 (fun r v => K q r m v)
    _ = ∑ q ∈ Qbox, ∑ m ∈ Mbox, ∑ a ∈ actualExtractionLabelBox R L,
        ∑ r' ∈ actualExtractedCofactorRows Rbox R a.D, ∑ v ∈ actualExtractedSignedTripleBox L a,
          F a q m r' v := by simp only [actualExtractedJointSupport, sum_filter, sum_product, F]
    _ = ∑ q ∈ Qbox, ∑ a ∈ actualExtractionLabelBox R L, ∑ m ∈ Mbox,
        ∑ r' ∈ actualExtractedCofactorRows Rbox R a.D, ∑ v ∈ actualExtractedSignedTripleBox L a,
          F a q m r' v := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a ∈ actualExtractionLabelBox R L, ∑ q ∈ Qbox, ∑ m ∈ Mbox,
        ∑ r' ∈ actualExtractedCofactorRows Rbox R a.D, ∑ v ∈ actualExtractedSignedTripleBox L a,
          F a q m r' v := sum_comm
    _ = ∑ a ∈ actualExtractionLabelBox R L, ∑ q ∈ Qbox,
        ∑ r' ∈ actualExtractedCofactorRows Rbox R a.D, ∑ m ∈ Mbox,
          ∑ v ∈ actualExtractedSignedTripleBox L a, F a q m r' v :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm
end H1Tail.TypeIII
end
end
/- H1BTypeIIICompletionCauchy -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
private theorem smoothedPair_bound {H A : Type*}
    (J : Finset H) (S : Finset A) (ψ : H → ℝ) (U : H → A → ℂ)
    (hψ : ∀ h ∈ J, 0 ≤ ψ h) :
    (∑ h ∈ J, ψ h * ‖∑ a ∈ S, U h a‖^2) ≤
      ∑ a ∈ S, ∑ b ∈ S, ‖∑ h ∈ J, (ψ h : ℂ) * U h a * star (U h b)‖ := by
  have hnorm (h : H) :
      ((‖∑ a ∈ S, U h a‖^2 : ℝ) : ℂ) =
        (∑ a ∈ S, U h a) * star (∑ a ∈ S, U h a) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact (Complex.mul_conj _).symm
  have h_expand :
      ((∑ h ∈ J, ψ h * ‖∑ a ∈ S, U h a‖^2 : ℝ) : ℂ) =
        ∑ a ∈ S, ∑ b ∈ S, ∑ h ∈ J, (ψ h : ℂ) * U h a * star (U h b) := by
    calc
      _ = ∑ h ∈ J, ∑ a ∈ S, ∑ b ∈ S, (ψ h : ℂ) * U h a * star (U h b) := by
        simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, hnorm, star_sum,
          sum_mul, mul_sum, mul_assoc]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        exact sum_comm
  have h_nonneg : 0 ≤ ∑ h ∈ J, ψ h * ‖∑ a ∈ S, U h a‖^2 :=
    sum_nonneg (fun h hh => mul_nonneg (hψ h hh) (sq_nonneg _))
  calc
    _ = ‖((∑ h ∈ J, ψ h * ‖∑ a ∈ S, U h a‖^2 : ℝ) : ℂ)‖ :=
      (Complex.norm_of_nonneg h_nonneg).symm
    _ = ‖∑ a ∈ S, ∑ b ∈ S, ∑ h ∈ J, (ψ h : ℂ) * U h a * star (U h b)‖ := by rw [h_expand]
    _ ≤ ∑ a ∈ S, ‖∑ b ∈ S, ∑ h ∈ J, (ψ h : ℂ) * U h a * star (U h b)‖ :=
      norm_sum_le _ _
    _ ≤ _ := sum_le_sum (fun _ _ => norm_sum_le _ _)
theorem swappedCauchySmoothed {D H A : Type*}
    (R : Finset D) (J : Finset H) (S : Finset A)
    (Γ : H → ℂ) (ψ : H → ℝ) (U : D → H → A → ℂ)
    (hψ : ∀ h ∈ J, 0 ≤ ψ h)
    (hmajor : ∀ h ∈ J, Γ h ≠ 0 → 1 ≤ ψ h) :
    ‖∑ r ∈ R, ∑ h ∈ J, Γ h * ∑ a ∈ S, U r h a‖^2 ≤
      (R.card : ℝ) * (∑ h ∈ J, ‖Γ h‖^2) *
        (∑ r ∈ R, ∑ a ∈ S, ∑ b ∈ S,
          ‖∑ h ∈ J, (ψ h : ℂ) * U r h a * star (U r h b)‖) := by
  classical
  let J₀ := J.filter (fun h => Γ h ≠ 0)
  let V (r : D) (h : H) := ∑ a ∈ S, U r h a
  have hsub : J₀ ⊆ J := filter_subset _ _
  have hsum :
      (∑ r ∈ R, ∑ h ∈ J, Γ h * V r h) =
        ∑ rh ∈ R ×ˢ J₀, Γ rh.2 * V rh.1 rh.2 := by
    rw [sum_product]
    apply sum_congr rfl
    intro r _
    symm
    apply sum_subset hsub
    intro h hh hnot
    have hz : Γ h = 0 := by
      by_contra hnz
      exact hnot (mem_filter.mpr ⟨hh, hnz⟩)
    rw [hz, zero_mul]
  have hΓ :
      (∑ rh ∈ R ×ˢ J₀, ‖Γ rh.2‖^2) ≤ (R.card : ℝ) * ∑ h ∈ J, ‖Γ h‖^2 := by
    rw [sum_product]
    simp only [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  have hV :
      (∑ rh ∈ R ×ˢ J₀, ‖V rh.1 rh.2‖^2) ≤
        ∑ r ∈ R, ∑ a ∈ S, ∑ b ∈ S,
          ‖∑ h ∈ J, (ψ h : ℂ) * U r h a * star (U r h b)‖ := by
    rw [sum_product]
    apply sum_le_sum
    intro r _
    calc
      _ ≤ ∑ h ∈ J₀, ψ h * ‖V r h‖^2 := by
        apply sum_le_sum
        intro h hh
        have hmem := mem_filter.mp hh
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hmajor h hmem.1 hmem.2) (sq_nonneg ‖V r h‖)
      _ ≤ ∑ h ∈ J, ψ h * ‖V r h‖^2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun h hh _ => mul_nonneg (hψ h hh) (sq_nonneg _))
      _ ≤ _ := smoothedPair_bound J S ψ (U r) hψ
  change ‖∑ r ∈ R, ∑ h ∈ J, Γ h * V r h‖^2 ≤ _
  rw [hsum]
  have htriangle :
      ‖∑ rh ∈ R ×ˢ J₀, Γ rh.2 * V rh.1 rh.2‖ ≤
        ∑ rh ∈ R ×ˢ J₀, ‖Γ rh.2‖ * ‖V rh.1 rh.2‖ := by
    simpa only [norm_mul] using norm_sum_le (R ×ˢ J₀) (fun rh => Γ rh.2 * V rh.1 rh.2)
  exact (pow_le_pow_left₀ (norm_nonneg _) htriangle 2).trans
    ((sum_mul_sq_le_sq_mul_sq (R ×ˢ J₀) (fun rh => ‖Γ rh.2‖) (fun rh => ‖V rh.1 rh.2‖)).trans
      (mul_le_mul hΓ hV (sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))))
end H1Tail.TypeIII
end
end
/- H1BTypeIIICompletionWeightScale -/
section
noncomputable section
open Finset
open scoped FourierTransform
namespace H1Tail.TypeIII
private def completionSignedFrequency (negative : Bool) (u : ℕ) : ℤ :=
  if negative then -(u : ℤ) else (u : ℤ)
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end H1Tail.TypeIII
end
end
/- H1BTypeIIISwapped -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
theorem swappedCompletion_exponent_margins {t d k m : ℝ}
    (ht : 1/3 ≤ t) (hm : m ≤ k) (hd : d ≤ (2-t)/3-k-t) :
    2*t+3*d/2+m ≤ 1-k/2 ∧
      3*t+4*d+2*m ≤ 17/9-2*k ∧
      t+2*d+m ≤ 7/9-k ∧
      3*(t+d)-1+m ≤ 2*t-2*k := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualK3 -/
section
noncomputable section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Tail.TypeIII
private def unitRankThreeOnNaturals {n : ℕ} [NeZero n] (A : (ZMod n)ˣ) (h : ℕ) : ℂ :=
  if h.Coprime n then compositeRankThree ((A : ZMod n) * (h : ZMod n)) else 0
theorem actualRankThreeK3_dyadic_cauchy {I : Type*} (R : Finset ℕ) (S : Finset I)
    (q : I → ℕ) [∀ r : ↥R, ∀ i : ↥S, NeZero (r.val*q i.val)]
    (A : ∀ (r : ↥R) (i : ↥S), (ZMod (r.val*q i.val))ˣ) (w : ℕ → I → ℂ)
    (Γ : ℕ → ℂ) {H : ℝ} (hH : 0 < H)
    (hΓ : ∀ h ∈ dyadicCutoffNatSupport H, Γ h ≠ 0 → H ≤ (h : ℝ) ∧ (h : ℝ) ≤ 2*H) :
    ‖∑ r ∈ R.attach, ∑ h ∈ dyadicCutoffNatSupport H, Γ h *
      ∑ i ∈ S.attach, w r.val i.val * unitRankThreeOnNaturals (A r i) h‖^2 ≤
      (R.card : ℝ) * (∑ h ∈ dyadicCutoffNatSupport H, ‖Γ h‖^2) *
        (∑ r ∈ R.attach, ∑ i ∈ S.attach, ∑ j ∈ S.attach, ‖w r.val i.val‖ * ‖w r.val j.val‖ *
          ‖∑ h ∈ dyadicCutoffNatSupport H, (scaledDyadicCutoff H h : ℂ) *
            (unitRankThreeOnNaturals (A r i) h *
              star (unitRankThreeOnNaturals (A r j) h))‖) := by
  classical
  let J := dyadicCutoffNatSupport H
  let F (r : ↥R) (h : ℕ) (i : ↥S) := unitRankThreeOnNaturals (A r i) h
  let W (r : ↥R) (i : ↥S) := w r.val i.val
  have he (r : ↥R) (i j : ↥S) :
      (∑ h ∈ J, (scaledDyadicCutoff H h : ℂ)*(W r i * F r h i)*star (W r j * F r h j)) =
        (W r i * star (W r j)) *
          ∑ h ∈ J, (scaledDyadicCutoff H h : ℂ)*(F r h i * star (F r h j)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro h _
    simp only [star_mul]
    ring
  have hmajor : ∀ h ∈ J, Γ h ≠ 0 → 1 ≤ scaledDyadicCutoff H h := by
    intro h hh hnz
    exact (scaledDyadicCutoff_eq_one hH (hΓ h hh hnz)).ge
  have hb := swappedCauchySmoothed R.attach J S.attach Γ (fun h => scaledDyadicCutoff H h)
    (fun r h i => W r i * F r h i) (fun h _ => scaledDyadicCutoff_nonneg H h) hmajor
  simpa only [he, norm_mul, norm_star, F, W, J, card_attach] using hb
end H1Tail.TypeIII
end
end
/- H1BTypeIIISwappedUniform -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
theorem swappedCompletion_smoothed_exponent_margins {t d k m ε : ℝ}
    (ht : 1/3 ≤ t) (hm : m ≤ k + ε) (hd : d ≤ (2-t)/3-k-t) :
    2*t+3*d/2+m ≤ 1-k/2+ε ∧
      3*t+4*d+2*m ≤ 17/9-2*k+2*ε ∧
      t+2*d+m ≤ 7/9-k+ε ∧
      3*(t+d)-1+m ≤ 2*t-2*k+ε := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    swappedCompletion_exponent_margins ht (m := m-ε) (by linarith) hd
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
end H1Tail.TypeIII
end
end
/- H1BTypeIIIProductFrequency -/
section
noncomputable section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Tail.TypeIII
private def threeAxisFrequencyProduct (v : ℕ × ℕ × ℕ) : ℕ := (v.1*v.2.1)*v.2.2
private def threeAxisProductCoefficient (S : Finset (ℕ × ℕ × ℕ))
    (γ : ℕ × ℕ × ℕ → ℂ) (h : ℕ) : ℂ :=
  ∑ v ∈ S.filter (fun v => threeAxisFrequencyProduct v = h), γ v
theorem threeAxisProductCoefficient_group (S : Finset (ℕ × ℕ × ℕ)) (I : Finset ℕ)
    (γ : ℕ × ℕ × ℕ → ℂ) (K : ℕ → ℂ)
    (hS : ∀ v ∈ S, threeAxisFrequencyProduct v ∈ I) :
    (∑ v ∈ S, γ v * K (threeAxisFrequencyProduct v)) =
      ∑ h ∈ I, threeAxisProductCoefficient S γ h * K h := by
  rw [← sum_fiberwise_of_maps_to hS (fun v => γ v * K (threeAxisFrequencyProduct v))]
  apply sum_congr rfl
  intro h _
  rw [threeAxisProductCoefficient, sum_mul]
  apply sum_congr rfl
  intro v hv
  rw [(mem_filter.mp hv).2]
private theorem threeAxisProductFiber_card_le (S : Finset (ℕ × ℕ × ℕ)) {h : ℕ} (hh : h ≠ 0) :
    (S.filter (fun v => threeAxisFrequencyProduct v = h)).card ≤ h.divisors.card^2 := by
  classical
  have hcard : (h.divisors ×ˢ h.divisors).card = h.divisors.card^2 := by
    rw [card_product, pow_two]
  rw [← hcard]
  apply card_le_card_of_injOn (fun v : ℕ × ℕ × ℕ => (v.1,v.2.1))
  · intro v hv
    have hv' := (mem_filter.mp hv).2
    change (v.1*v.2.1)*v.2.2 = h at hv'
    refine mem_product.mpr ⟨?_,?_⟩
    · change v.1 ∈ h.divisors
      exact Nat.mem_divisors.mpr ⟨⟨v.2.1*v.2.2, by rw [← hv', mul_assoc]⟩, hh⟩
    · change v.2.1 ∈ h.divisors
      exact Nat.mem_divisors.mpr ⟨⟨v.1*v.2.2, by rw [← hv']; ac_rfl⟩, hh⟩
  · intro v hv w hw he
    have hv' := (mem_filter.mp hv).2
    have hw' := (mem_filter.mp hw).2
    change (v.1*v.2.1)*v.2.2 = h at hv'
    change (w.1*w.2.1)*w.2.2 = h at hw'
    have hp : (v.1,v.2.1) = (w.1,w.2.1) := he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hp
    have hm : v.1*v.2.1 ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hv'
      exact hh hv'.symm
    have hc : (v.1*v.2.1)*v.2.2 = (v.1*v.2.1)*w.2.2 := by
      calc
        _ = h := hv'
        _ = _ := by rw [h₁, h₂, hw']
    exact Prod.ext h₁ (Prod.ext h₂ (mul_left_cancel₀ hm hc))
theorem threeAxisProductCoefficient_norm_le (S : Finset (ℕ × ℕ × ℕ))
    (γ : ℕ × ℕ × ℕ → ℂ) (hγ : ∀ v ∈ S, ‖γ v‖ ≤ 1) {h : ℕ} (hh : h ≠ 0) :
    ‖threeAxisProductCoefficient S γ h‖ ≤ (h.divisors.card : ℝ)^2 := by
  unfold threeAxisProductCoefficient
  calc
    _ ≤ ∑ v ∈ S.filter (fun v => threeAxisFrequencyProduct v = h), ‖γ v‖ := norm_sum_le _ _
    _ ≤ ∑ _v ∈ S.filter (fun v => threeAxisFrequencyProduct v = h), (1 : ℝ) :=
      sum_le_sum (fun v hv => hγ v (mem_filter.mp hv).1)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast threeAxisProductFiber_card_le S hh
theorem threeAxisProductCoefficient_secondMoment_le (S : Finset (ℕ × ℕ × ℕ))
    (γ : ℕ × ℕ × ℕ → ℂ) (hγ : ∀ v ∈ S, ‖γ v‖ ≤ 1) {H : ℕ} (hH : 1 ≤ H) :
    (∑ h ∈ Ioc 0 H, ‖threeAxisProductCoefficient S γ h‖^2) ≤
      (H : ℝ)*(1+Real.log H)^15 := by
  have hHr : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hb := sum_fouvryTau_pow_le_real (by norm_num : 1 ≤ (2 : ℕ)) 4 hHr
  calc
    _ ≤ ∑ h ∈ Ioc 0 H, (h.divisors.card : ℝ)^4 := by
      apply sum_le_sum
      intro h hh
      have got := pow_le_pow_left₀ (norm_nonneg _)
        (threeAxisProductCoefficient_norm_le S γ hγ (ne_of_gt (mem_Ioc.mp hh).1)) 2
      simpa only [← pow_mul, show (2 : ℕ)*2 = 4 by decide] using got
    _ ≤ _ := by
      simpa only [Nat.floor_natCast, fouvryTau_two, show (2 : ℕ)^4-1 = 15 by decide] using hb
end H1Tail.TypeIII
end
end
/- H1BTypeIIIProductCauchy -/
section
noncomputable section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Tail.TypeIII
private theorem exists_axis_of_coefficient_ne_zero (S : Finset (ℕ × ℕ × ℕ))
    (γ : ℕ × ℕ × ℕ → ℂ) {h : ℕ} (hh : threeAxisProductCoefficient S γ h ≠ 0) :
    ∃ v ∈ S, threeAxisFrequencyProduct v = h := by
  classical
  by_contra! hnone
  apply hh
  exact sum_eq_zero (fun v hv => (hnone v (mem_filter.mp hv).1 (mem_filter.mp hv).2).elim)
theorem actualRankThreeK3_dyadic_product_cauchy {I : Type*} (R : Finset ℕ) (S : Finset I)
    (q : I → ℕ) [∀ r : ↥R, ∀ i : ↥S, NeZero (r.val*q i.val)]
    (A : ∀ (r : ↥R) (i : ↥S), (ZMod (r.val*q i.val))ˣ) (w : ℕ → I → ℂ)
    (T : Finset (ℕ × ℕ × ℕ)) (γ : ℕ × ℕ × ℕ → ℂ)
    (hγ : ∀ v ∈ T, ‖γ v‖ ≤ 1)
    {H : ℝ} (hH : 0 < H) {H' : ℕ} (hH' : 1 ≤ H')
    (hT : ∀ v ∈ T, H ≤ (threeAxisFrequencyProduct v : ℝ) ∧
      (threeAxisFrequencyProduct v : ℝ) ≤ 2*H ∧ threeAxisFrequencyProduct v ∈ Ioc 0 H') :
    let K₄ := ∑ r ∈ R.attach, ∑ i ∈ S.attach, ∑ j ∈ S.attach, ‖w r.val i.val‖ * ‖w r.val j.val‖ *
      ‖∑ h ∈ dyadicCutoffNatSupport H, (scaledDyadicCutoff H h : ℂ) *
        (unitRankThreeOnNaturals (A r i) h * star (unitRankThreeOnNaturals (A r j) h))‖
    ‖∑ r ∈ R.attach, ∑ v ∈ T, γ v *
      ∑ i ∈ S.attach, w r.val i.val * unitRankThreeOnNaturals (A r i)
        (threeAxisFrequencyProduct v)‖^2 ≤
      (R.card : ℝ) * ((H' : ℝ)*(1+Real.log H')^15) * K₄ := by
  classical
  let J := dyadicCutoffNatSupport H
  let Γ := threeAxisProductCoefficient T γ
  have hT' (v : ℕ × ℕ × ℕ) (hv : v ∈ T) : threeAxisFrequencyProduct v ∈ J := by
    have hh : (threeAxisFrequencyProduct v : ℝ) ≤ (⌈3*H⌉₊ : ℝ) := calc
      _ ≤ 2*H := (hT v hv).2.1
      _ ≤ 3*H := by linarith
      _ ≤ _ := Nat.le_ceil _
    exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.cast_le.mp hh⟩
  have hmajor (h : ℕ) (_hh : h ∈ J) (hΓ : Γ h ≠ 0) : H ≤ (h : ℝ) ∧ (h : ℝ) ≤ 2*H := by
    obtain ⟨v, hv, heq⟩ := exists_axis_of_coefficient_ne_zero T γ hΓ
    have hv' := hT v hv
    rw [heq] at hv'
    exact ⟨hv'.1, hv'.2.1⟩
  have hMass : (∑ h ∈ J, ‖Γ h‖^2) ≤ (H' : ℝ)*(1+Real.log H')^15 := by
    calc
      _ = ∑ h ∈ J ∩ Ioc 0 H', ‖Γ h‖^2 := by
        symm
        apply sum_subset inter_subset_left
        intro h hh hnot
        have hz : Γ h = 0 := by
          by_contra hnz
          obtain ⟨v, hv, heq⟩ := exists_axis_of_coefficient_ne_zero T γ hnz
          exact hnot (mem_inter.mpr ⟨hh, heq ▸ (hT v hv).2.2⟩)
        simp only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      _ ≤ ∑ h ∈ Ioc 0 H', ‖Γ h‖^2 :=
        sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := threeAxisProductCoefficient_secondMoment_le T γ hγ hH'
  have hGroup :
      (∑ r ∈ R.attach, ∑ v ∈ T, γ v * ∑ i ∈ S.attach,
        w r.val i.val * unitRankThreeOnNaturals (A r i) (threeAxisFrequencyProduct v)) =
      ∑ r ∈ R.attach, ∑ h ∈ J, Γ h * ∑ i ∈ S.attach,
        w r.val i.val * unitRankThreeOnNaturals (A r i) h := by
    apply sum_congr rfl
    intro r hr
    exact threeAxisProductCoefficient_group T J γ
      (fun h => ∑ i ∈ S.attach, w r.val i.val * unitRankThreeOnNaturals (A r i) h) hT'
  dsimp only
  rw [hGroup]
  have hK := actualRankThreeK3_dyadic_cauchy R S q A w Γ hH hmajor
  refine hK.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hMass (Nat.cast_nonneg _)) ?_)
  exact sum_nonneg fun r _ => sum_nonneg fun i _ => sum_nonneg fun j _ => by positivity
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualPairAssembly -/
section
noncomputable section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Tail.TypeIII
private def actualMarkedAdmissible (N D : ℤ) (r q m : ℕ) : Prop :=
  q.Coprime r ∧ m.Coprime (r*q) ∧
    IsUnit (N : ZMod (r*q)) ∧ IsUnit (D : ZMod (r*q))
private def actualMarkedWeight (N D : ℤ) (w : ℕ → ℕ → ℕ → ℂ) (r q m : ℕ) : ℂ := by
  classical
  exact if actualMarkedAdmissible N D r q m then w r q m else 0
private def actualShortIntegerUnit {n m : ℕ} (hm : m.Coprime n) :
    CompletionIntegerUnit n (m : ℤ) :=
  ⟨ZMod.unitOfCoprime m hm, by rw [Int.cast_natCast, ZMod.coe_unitOfCoprime]⟩
private def actualMarkedMultiplier (N D : ℤ) (r q m : ℕ) : (ZMod (r*q))ˣ := by
  classical
  exact if ha : actualMarkedAdmissible N D r q m then
    (CompletionIntegerUnit.ofIsUnit ha.2.2.1).1 /
      (CompletionIntegerUnit.ofIsUnit ha.2.2.2).1 / (actualShortIntegerUnit ha.2.1).1
    else 1
theorem actualMarkedMultiplier_of_admissible {N D : ℤ} {r q m : ℕ}
    (h : actualMarkedAdmissible N D r q m)
    (N₁ : CompletionIntegerUnit (r*q) N) (D₁ : CompletionIntegerUnit (r*q) D)
    (M₁ : CompletionIntegerUnit (r*q) (m : ℤ)) :
    actualMarkedMultiplier N D r q m = N₁.1/D₁.1/M₁.1 := by
  have hN : (CompletionIntegerUnit.ofIsUnit h.2.2.1).1 = N₁.1 :=
    Units.ext ((CompletionIntegerUnit.ofIsUnit h.2.2.1).2.trans N₁.2.symm)
  have hD : (CompletionIntegerUnit.ofIsUnit h.2.2.2).1 = D₁.1 :=
    Units.ext ((CompletionIntegerUnit.ofIsUnit h.2.2.2).2.trans D₁.2.symm)
  have hM : (actualShortIntegerUnit h.2.1).1 = M₁.1 :=
    Units.ext ((actualShortIntegerUnit h.2.1).2.trans M₁.2.symm)
  simp only [actualMarkedMultiplier, dif_pos h, hN, hD, hM]
private def actualMarkedRankThree (N D : ℤ) (r q m h : ℕ) : ℂ :=
  if hrq : r*q ≠ 0 then
    @unitRankThreeOnNaturals (r*q) ⟨hrq⟩ (actualMarkedMultiplier N D r q m) h
  else 0
theorem actualMarkedRankThree_eq (N D : ℤ) (r q m h : ℕ) [NeZero (r*q)] :
    actualMarkedRankThree N D r q m h =
      unitRankThreeOnNaturals (actualMarkedMultiplier N D r q m) h := by
  rw [actualMarkedRankThree, dif_pos (NeZero.ne (r*q))]
private def actualMarkedPairWeight (N D : ℤ) (w : ℕ → ℕ → ℕ → ℂ)
    (i : ℕ × ℕ × ℕ) (b : ℕ × ℕ) : ℂ :=
  actualMarkedWeight N D w i.1 b.1 i.2.1 * actualMarkedWeight N D w i.1 b.2 i.2.2
private def actualMarkedPairSummand (N D : ℤ) (w : ℕ → ℕ → ℕ → ℂ)
    (H : ℝ) (i : ℕ × ℕ × ℕ) (b : ℕ × ℕ) : ℝ :=
  ‖actualMarkedPairWeight N D w i b‖ *
    ‖∑ h ∈ dyadicCutoffNatSupport H, (scaledDyadicCutoff H h : ℂ) *
      (actualMarkedRankThree N D i.1 b.1 i.2.1 h *
        star (actualMarkedRankThree N D i.1 b.2 i.2.2 h))‖
private def actualMarkedPairMass (N D : ℤ) (w : ℕ → ℕ → ℕ → ℂ)
    (H : ℝ) (R Q M : Finset ℕ) : ℝ :=
  ∑ r ∈ R, ∑ a ∈ Q ×ˢ M, ∑ b ∈ Q ×ˢ M,
    actualMarkedPairSummand N D w H (r, a.2, b.2) (a.1, b.1)
theorem actualMarkedK3_dyadic_product_cauchy (N D : ℤ) (w : ℕ → ℕ → ℕ → ℂ)
    (R Q M : Finset ℕ) (hr : ∀ r ∈ R, 0 < r) (hq : ∀ q ∈ Q, 0 < q)
    (T : Finset (ℕ × ℕ × ℕ)) (γ : ℕ × ℕ × ℕ → ℂ) (hγ : ∀ v ∈ T, ‖γ v‖ ≤ 1)
    {H : ℝ} (hH : 0 < H) {H' : ℕ} (hH' : 1 ≤ H')
    (hT : ∀ v ∈ T, H ≤ (threeAxisFrequencyProduct v : ℝ) ∧
      (threeAxisFrequencyProduct v : ℝ) ≤ 2*H ∧ threeAxisFrequencyProduct v ∈ Ioc 0 H') :
    ‖∑ r ∈ R, ∑ v ∈ T, γ v *
      ∑ a ∈ Q ×ˢ M, actualMarkedWeight N D w r a.1 a.2 *
        actualMarkedRankThree N D r a.1 a.2 (threeAxisFrequencyProduct v)‖^2 ≤
      (R.card : ℝ) * ((H' : ℝ)*(1+Real.log H')^15) * actualMarkedPairMass N D w H R Q M := by
  let S := Q ×ˢ M
  letI : ∀ (r : ↥R) (a : ↥S), NeZero (r.val*a.val.1) := fun r a =>
    ⟨Nat.mul_ne_zero (hr _ r.property).ne' (hq _ (mem_product.mp a.property).1).ne'⟩
  have hK := actualRankThreeK3_dyadic_product_cauchy R S Prod.fst
    (fun r a => actualMarkedMultiplier N D r.val a.val.1 a.val.2)
    (fun r a => actualMarkedWeight N D w r a.1 a.2) T γ hγ hH hH' hT
  let U (r : ℕ) (v : ℕ × ℕ × ℕ) (a : ℕ × ℕ) :=
    actualMarkedWeight N D w r a.1 a.2 *
      actualMarkedRankThree N D r a.1 a.2 (threeAxisFrequencyProduct v)
  let F (r : ℕ) (a b : ℕ × ℕ) :=
    actualMarkedPairSummand N D w H (r,a.2,b.2) (a.1,b.1)
  have hLeft :
      (∑ r ∈ R.attach, ∑ v ∈ T, γ v * ∑ a ∈ S.attach, U r.val v a.val) =
      ∑ r ∈ R, ∑ v ∈ T, γ v * ∑ a ∈ S, U r v a := by
    rw [← Finset.sum_attach R (fun r => ∑ v ∈ T, γ v * ∑ a ∈ S, U r v a)]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro v _
    rw [Finset.sum_attach S (U r.val v)]
  have hRight :
      (∑ r ∈ R.attach, ∑ a ∈ S.attach, ∑ b ∈ S.attach, F r.val a.val b.val) =
      ∑ r ∈ R, ∑ a ∈ S, ∑ b ∈ S, F r a b := by
    rw [← Finset.sum_attach R (fun r => ∑ a ∈ S, ∑ b ∈ S, F r a b)]
    apply sum_congr rfl
    intro r _
    rw [← Finset.sum_attach S (fun a => ∑ b ∈ S, F r.val a b)]
    apply sum_congr rfl
    intro a _
    exact Finset.sum_attach S (F r.val a.val)
  have hK' :
      ‖∑ r ∈ R.attach, ∑ v ∈ T, γ v * ∑ a ∈ S.attach, U r.val v a.val‖^2 ≤
        (R.card : ℝ) * ((H' : ℝ)*(1+Real.log H')^15) *
          (∑ r ∈ R.attach, ∑ a ∈ S.attach, ∑ b ∈ S.attach, F r.val a.val b.val) := by
    simpa only [← actualMarkedRankThree_eq, U, F, actualMarkedPairSummand,
      actualMarkedPairWeight, norm_mul] using hK
  rw [hLeft, hRight] at hK'
  exact hK'
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualPoissonRankNormalize -/
section
noncomputable section
namespace H1Tail.TypeIII
private def actualFirstPoissonRankBoxWeight (Q R q r' D s : ℕ) : ℝ :=
  (((Q : ℝ)*R*s)/((q*r'*(D*s) : ℕ) : ℝ))^2
theorem actualFirstPoissonRankBoxWeight_le {Q R q r' D s : ℕ}
    (hq : 0 < q) (hr' : 0 < r') (hD : 0 < D) (hs : 0 < s)
    (hqbox : (Q : ℝ)/2 ≤ (q : ℝ)) (hrbox : (R : ℝ)/2 ≤ (r' : ℝ)*D) :
    actualFirstPoissonRankBoxWeight Q R q r' D s ≤ 16 := by
  have hw : 0 < ((q*r'*(D*s) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hq hr') (Nat.mul_pos hD hs))
  have hmul := mul_le_mul hqbox hrbox (by positivity : 0 ≤ (R : ℝ)/2)
    (Nat.cast_nonneg q)
  have hfrac : ((Q : ℝ)*R*s)/((q*r'*(D*s) : ℕ) : ℝ) ≤ 4 := by
    apply (div_le_iff₀ hw).mpr
    calc
      _ = ((Q : ℝ)/2*((R : ℝ)/2))*(4*(s : ℝ)) := by ring
      _ ≤ ((q : ℝ)*((r' : ℝ)*D))*(4*(s : ℝ)) :=
        mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = _ := by simp only [Nat.cast_mul]; ring
  unfold actualFirstPoissonRankBoxWeight
  calc
    _ ≤ (4 : ℝ)^2 := pow_le_pow_left₀ (by positivity) hfrac _
    _ = _ := by norm_num
theorem actualFirstPoissonRankBoxWeight_exact (N : Fin 3 → ℝ)
    {Q R q r' D s : ℕ} (hQ : 0 < Q) (hR : 0 < R)
    (hq : 0 < q) (hr' : 0 < r') (hD : 0 < D) (hs : 0 < s)
    (K ZD Zs : ℂ) :
    let w := q*r'*(D*s)
    threeAxisFirstPoissonPrefix w N * ((((q*r' : ℕ) : ℂ)*K)*(ZD*Zs)) =
      threeAxisFirstPoissonPrefix (Q*R*s) N *
        (((Q : ℂ)*R)*(ZD/(D : ℂ))*
          ((actualFirstPoissonRankBoxWeight Q R q r' D s : ℝ) : ℂ)*K*Zs) := by
  let w := q*r'*(D*s)
  let β := actualFirstPoissonRankBoxWeight Q R q r' D s
  let V := N 0*N 1*N 2
  have hQ' : (Q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hQ).ne'
  have hR' : (R : ℝ) ≠ 0 := (Nat.cast_pos.mpr hR).ne'
  have hq' : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have hr'' : (r' : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr').ne'
  have hD' : (D : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD).ne'
  have hs' : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
  have hreal :
      (V/(w : ℝ)^3)*((q : ℝ)*r') =
        (V/((Q*R*s : ℕ) : ℝ)^3)*(((Q : ℝ)*R)/(D : ℝ))*β := by
    simp only [β,w,actualFirstPoissonRankBoxWeight,Nat.cast_mul]
    field_simp [hQ',hR',hq',hr'',hD',hs'] <;> ring
  have hc :
      threeAxisFirstPoissonPrefix w N * ((q : ℂ)*r') =
        threeAxisFirstPoissonPrefix (Q*R*s) N * (((Q : ℂ)*R)/(D : ℂ)) * (β : ℂ) := by
    simpa only [threeAxisFirstPoissonPrefix, V, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast] using congrArg Complex.ofReal hreal
  change threeAxisFirstPoissonPrefix w N * ((((q*r' : ℕ) : ℂ)*K)*(ZD*Zs)) = _
  calc
    _ = (threeAxisFirstPoissonPrefix w N * ((q : ℂ)*r'))*(K*ZD*Zs) := by
      simp only [Nat.cast_mul]
      ring
    _ = _ := by
      rw [hc]
      simp only [β, div_eq_mul_inv]
      ring
theorem actualMarkedRankThree_residual_nonunit (A B : ℤ) (r q m h : ℕ)
    (hn : ¬h.Coprime r) : actualMarkedRankThree A B r q m h = 0 := by
  by_cases hmod : r*q ≠ 0
  · letI : NeZero (r*q) := ⟨hmod⟩
    have hprod : ¬h.Coprime (r*q) := fun H => hn (Nat.coprime_mul_iff_right.mp H).1
    simp only [actualMarkedRankThree_eq, unitRankThreeOnNaturals, if_neg hprod]
  · simp only [actualMarkedRankThree, dif_neg hmod]
end H1Tail.TypeIII
end
end
/- H1BTypeIIICompletionExponents -/
section
noncomputable section
namespace H1Tail.TypeIII
theorem swappedCompletion_frequency_cutoff_margin {t d k m ε δ : ℝ}
    (ht : 1/3 ≤ t) (hk : 0 < k) (he : ε ≤ k/100) (hδ : δ ≤ k/100)
    (hm : m ≤ k+ε) (hd : d ≤ (2-t)/3-k-t) :
    3*t+3*d+m-1+δ ≤ 2*t-k := by
  obtain ⟨_, _, _, h⟩ := swappedCompletion_smoothed_exponent_margins ht hm hd
  linarith
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualK3Scale -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
private def extractedThreeAxisProductCutoff (D₀ : ℕ) (E L : Fin 3 → ℕ) : ℕ :=
  (L 0/(D₀*E 0))*(L 1/(D₀*E 1))*(L 2/(D₀*E 2))
theorem extractedThreeAxisProductCutoff_le {x η : ℝ} (hx : 1 ≤ x)
    (Q R M s D₀ : ℕ) (E L : Fin 3 → ℕ) (N : Fin 3 → ℝ)
    (hD₀ : 0 < D₀) (hE : ∀ i, 0 < E i) (hN : ∀ i, 0 < N i)
    (hL : ∀ i, (L i : ℝ)*N i ≤ x^η*(Q : ℝ)*R*s)
    (hvolume : x ≤ x^η*(M : ℝ)*N 0*N 1*N 2) :
    (extractedThreeAxisProductCutoff D₀ E L : ℝ) ≤
      x^(4*η)*(Q : ℝ)^3*(R : ℝ)^3*(s : ℝ)^3*(M : ℝ) /
        (x*(D₀ : ℝ)^3*((E 0 : ℝ)*E 1*E 2)) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  let Y := x^η*(Q : ℝ)*R*s
  let B (i : Fin 3) := (D₀ : ℝ)*(E i : ℝ)*N i
  let K (i : Fin 3) := L i/(D₀*E i)
  have hB (i : Fin 3) : 0 ≤ B i := by
    dsimp only [B]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hN i).le
  have hAxis (i : Fin 3) : (K i : ℝ)*B i ≤ Y := by
    have hki : (K i : ℝ)*((D₀ : ℝ)*E i) ≤ (L i : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (L i) (D₀*E i)
    calc
      _ = ((K i : ℝ)*((D₀ : ℝ)*E i))*N i := by dsimp only [B]; ring
      _ ≤ (L i : ℝ)*N i := mul_le_mul_of_nonneg_right hki (hN i).le
      _ ≤ Y := hL i
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hcut : (extractedThreeAxisProductCutoff D₀ E L : ℝ) *
        ((D₀ : ℝ)^3*((E 0 : ℝ)*E 1*E 2)*(N 0*N 1*N 2)) ≤ Y^3 := by
    calc
      _ = ((K 0 : ℝ)*B 0)*((K 1 : ℝ)*B 1)*((K 2 : ℝ)*B 2) := by
        simp only [B, K, extractedThreeAxisProductCutoff, Nat.cast_mul]
        ring
      _ ≤ Y*Y*Y := mul_le_mul (mul_le_mul (hAxis 0) (hAxis 1)
        (mul_nonneg (Nat.cast_nonneg _) (hB 1)) hY) (hAxis 2)
        (mul_nonneg (Nat.cast_nonneg _) (hB 2)) (mul_nonneg hY hY)
      _ = _ := by ring
  have hD₀' : 0 < (D₀ : ℝ) := Nat.cast_pos.mpr hD₀
  have hE' (i : Fin 3) : 0 < (E i : ℝ) := Nat.cast_pos.mpr (hE i)
  have hprod : 0 < (D₀ : ℝ)^3*((E 0 : ℝ)*E 1*E 2) :=
    mul_pos (pow_pos hD₀' _) (mul_pos (mul_pos (hE' 0) (hE' 1)) (hE' 2))
  have hpow : x^(4*η) = (x^η)^3*x^η := by
    rw [show (4:ℝ)*η = η*(3 : ℕ)+η by push_cast; ring, Real.rpow_add hx₀,
      Real.rpow_mul hx₀.le, Real.rpow_natCast]
  apply (le_div_iff₀ (show 0 < x*(D₀ : ℝ)^3*((E 0 : ℝ)*E 1*E 2) by
    rw [mul_assoc]; exact mul_pos hx₀ hprod)).mpr
  calc
    _ = ((extractedThreeAxisProductCutoff D₀ E L : ℝ) *
        ((D₀ : ℝ)^3*((E 0 : ℝ)*E 1*E 2)))*x := by ring
    _ ≤ ((extractedThreeAxisProductCutoff D₀ E L : ℝ) *
        ((D₀ : ℝ)^3*((E 0 : ℝ)*E 1*E 2)))*(x^η*(M : ℝ)*N 0*N 1*N 2) :=
      mul_le_mul_of_nonneg_left hvolume (mul_nonneg (Nat.cast_nonneg _) hprod.le)
    _ = ((extractedThreeAxisProductCutoff D₀ E L : ℝ) *
        ((D₀ : ℝ)^3*((E 0 : ℝ)*E 1*E 2)*(N 0*N 1*N 2)))*(x^η*(M : ℝ)) := by ring
    _ ≤ Y^3*(x^η*(M : ℝ)) := mul_le_mul_of_nonneg_right hcut (by positivity)
    _ = _ := by rw [hpow]; dsimp only [Y]; ring
private def signedExtractedRankNumerator (sign₁ sign₂ sign₃ : Bool) (D₀ : ℕ) (E : Fin 3 → ℕ) : ℤ :=
  let u := (-2 : ℤ)*(D₀ : ℤ)^3*(E 0 : ℤ)*(E 1 : ℤ)*(E 2 : ℤ)
  if (sign₁ != sign₂) != sign₃ then -u else u
theorem signedExtractedRankNumerator_eq (sign₁ sign₂ sign₃ : Bool) (D₀ : ℕ) (E : Fin 3 → ℕ) :
    signedExtractedRankNumerator sign₁ sign₂ sign₃ D₀ E =
      (-2 : ℤ)*completionSignedFrequency sign₁ (D₀*E 0) *
        completionSignedFrequency sign₂ (D₀*E 1) * completionSignedFrequency sign₃ (D₀*E 2) := by
  cases sign₁ <;> cases sign₂ <;> cases sign₃ <;>
    simp [signedExtractedRankNumerator, completionSignedFrequency, Nat.cast_mul] <;> ring
private def actualExtractedDyadicK3 (sign₁ sign₂ sign₃ : Bool) (D D₀ s : ℕ) (E : Fin 3 → ℕ)
    (Rbox Qbox Mbox : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (w : ℕ → ℕ → ℕ → ℂ) (γ : ℕ × ℕ × ℕ → ℂ) : ℂ :=
  let A := signedExtractedRankNumerator sign₁ sign₂ sign₃ D₀ E
  let B := ((D*s : ℕ) : ℤ)^3
  ∑ r ∈ Rbox, ∑ v ∈ T, γ v *
    ∑ a ∈ Qbox ×ˢ Mbox, actualMarkedWeight A B w r a.1 a.2 *
      actualMarkedRankThree A B r a.1 a.2 (threeAxisFrequencyProduct v)
section
set_option maxRecDepth 6000 in
set_option maxHeartbeats 7500000 in
theorem actualMarkedPairMass_power_bound (hJoint : CompletionData) {κ : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) :
    ∃ U : ℝ, 0 < U ∧
    ∀ {x t d μ : ℝ} (hx : 1 ≤ x) (ht : 1/3 ≤ t) (ht' : t ≤ 2/5)
      (hd : d ≤ (2-t)/3-κ-t) (hμ : μ ≤ κ+κ/100)
      (Rbox Qbox Mbox : Finset ℕ) (Y Q M : ℕ) (hY : 1 ≤ Y) (hQ : 1 ≤ Q) (hM : 1 ≤ M)
      (hYx : (Y : ℝ) ≤ x^d) (hQx : (Q : ℝ) ≤ x^t) (hMx : (M : ℝ) ≤ x^μ)
      (hRcard : Rbox.card ≤ Y) (hMcard : Mbox.card ≤ M)
      (hr : ∀ r ∈ Rbox, 0 < r ∧ r ≤ Y ∧ r ≤ Q ∧ Squarefree r)
      (hq : ∀ q ∈ Qbox, q.Prime ∧ q ≤ Q ∧ (Q : ℝ)/2 ≤ (q : ℝ))
      {H : ℝ} (hH : 1 ≤ H) (hHmax : H ≤ (Q : ℝ)^2)
      (hHx : H ≤ x^(3*t+3*d+μ-1+7*(κ/1000)))
      (A B : ℤ) (w : ℕ → ℕ → ℕ → ℂ)
      (hw : ∀ r ∈ Rbox, ∀ q ∈ Qbox, ∀ m ∈ Mbox, ‖w r q m‖ ≤ 1),
    actualMarkedPairMass A B w H Rbox Qbox Mbox ≤
      U*((Q : ℝ)*M)*x^(1-κ/3) :=
  hJoint.pair κ hκ hκmax
end
section
theorem actualExtractedDyadicK3_power_bound (hJoint : CompletionData) {κ : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {x t d μ : ℝ} (hx : 1 ≤ x) (ht : 1/3 ≤ t) (ht' : t ≤ 2/5)
      (hd : d ≤ (2-t)/3-κ-t) (hμ : μ ≤ κ+κ/100)
      (Q R M D D₀ s : ℕ) (hQ : 1 ≤ Q) (hM : 1 ≤ M)
      (hD : 0 < D) (hDR : D ≤ R) (hD₀ : 0 < D₀) (hs : 0 < s)
      (hQlo : x^(t-κ/2) ≤ (Q : ℝ)) (hQx : (Q : ℝ) ≤ x^t)
      (hRx : (R : ℝ) ≤ x^d) (hMx : (M : ℝ) ≤ x^μ)
      (hsx : (s : ℝ) ≤ x^(κ/1000))
      (N : Fin 3 → ℝ) (E L : Fin 3 → ℕ)
      (hN : ∀ i, 0 < N i) (hE : ∀ i, 0 < E i)
      (hL : ∀ i, (L i : ℝ)*N i ≤ x^(κ/1000)*(Q : ℝ)*R*s)
      (hvolume : x ≤ x^(κ/1000)*(M : ℝ)*N 0*N 1*N 2)
      (Rbox Qbox Mbox : Finset ℕ)
      (hr : ∀ r ∈ Rbox, 0 < r ∧ D*r ≤ R ∧ Squarefree r)
      (hq : ∀ q ∈ Qbox, q.Prime ∧ q ≤ Q ∧ (Q : ℝ)/2 ≤ (q : ℝ))
      (hm : ∀ m ∈ Mbox, 0 < m ∧ m ≤ M)
      (w : ℕ → ℕ → ℕ → ℂ)
      (hw : ∀ r ∈ Rbox, ∀ q ∈ Qbox, ∀ m ∈ Mbox, ‖w r q m‖ ≤ 1)
      (sign₁ sign₂ sign₃ : Bool) (T : Finset (ℕ × ℕ × ℕ))
      (γ : ℕ × ℕ × ℕ → ℂ) (hγ : ∀ v ∈ T, ‖γ v‖ ≤ 1)
      {H : ℝ} (hH : 1 ≤ H)
      (hwindow : ∀ v ∈ T, H ≤ (threeAxisFrequencyProduct v : ℝ) ∧
        (threeAxisFrequencyProduct v : ℝ) ≤ 2*H)
      (haxes : ∀ v ∈ T,
        v.1 ∈ Ioc 0 (L 0/(D₀*E 0)) ∧
        v.2.1 ∈ Ioc 0 (L 1/(D₀*E 1)) ∧
        v.2.2 ∈ Ioc 0 (L 2/(D₀*E 2))),
    let K₃ := actualExtractedDyadicK3 sign₁ sign₂ sign₃ D D₀ s E Rbox Qbox Mbox T w γ
    let Z := (D : ℝ)*(D₀ : ℝ)^3*((E 0 : ℝ)*E 1*E 2)
    let B := C*x^(-κ/4)*(Q : ℝ)^4*(R : ℝ)^4*(M : ℝ)^2*(s : ℝ)^3
    ‖K₃‖^2*Z ≤ B ∧ ‖K₃‖ ≤ Real.sqrt (B/Z) := by
  let η := κ/1000
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨U, hU, hK₄⟩ := actualMarkedPairMass_power_bound hJoint hκ hκmax
  obtain ⟨V, hV, hLog⟩ := powerSaving_absorbs_logLoss hη 0 15
  refine ⟨U*V, by positivity, ?_⟩
  intro x t d μ hx ht ht' hd hμ Q R M D D₀ s hQ hM hD hDR hD₀ hs hQlo hQx hRx hMx hsx
    N E L hN hE hL hvolume Rbox Qbox Mbox hr hq hm w hw sign₁ sign₂ sign₃ T γ hγ H hH hwindow haxes
  let K₃ := actualExtractedDyadicK3 sign₁ sign₂ sign₃ D D₀ s E Rbox Qbox Mbox T w γ
  let Eprod := (E 0 : ℝ)*E 1*E 2
  let Z := (D : ℝ)*(D₀ : ℝ)^3*Eprod
  let Bnd := (U*V)*x^(-κ/4)*(Q : ℝ)^4*(R : ℝ)^4*(M : ℝ)^2*(s : ℝ)^3
  change ‖K₃‖^2*Z ≤ Bnd ∧ ‖K₃‖ ≤ Real.sqrt (Bnd/Z)
  by_cases hne : T.Nonempty
  · have hx₀ : 0 < x := zero_lt_one.trans_le hx
    have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
    have hD₀' : 0 < (D₀ : ℝ) := Nat.cast_pos.mpr hD₀
    have hEprod : 1 ≤ Eprod := by
      dsimp only [Eprod]
      exact_mod_cast (show 1 ≤ E 0*E 1*E 2 from
        Nat.mul_le_mul (Nat.mul_le_mul (hE 0) (hE 1)) (hE 2))
    have hEprod₀ : 0 < Eprod := zero_lt_one.trans_le hEprod
    have hZ : 0 < Z := mul_pos (mul_pos hD' (pow_pos hD₀' _)) hEprod₀
    let H' := extractedThreeAxisProductCutoff D₀ E L
    have hprod {v : ℕ × ℕ × ℕ} (hv : v ∈ T) :
        threeAxisFrequencyProduct v ∈ Ioc 0 H' := by
      obtain ⟨hv₀,hv₁,hv₂⟩ := haxes v hv
      exact mem_Ioc.mpr ⟨Nat.mul_pos
        (Nat.mul_pos (mem_Ioc.mp hv₀).1 (mem_Ioc.mp hv₁).1) (mem_Ioc.mp hv₂).1,
        Nat.mul_le_mul (Nat.mul_le_mul (mem_Ioc.mp hv₀).2 (mem_Ioc.mp hv₁).2)
          (mem_Ioc.mp hv₂).2⟩
    obtain ⟨v,hv⟩ := hne
    have hH' : 1 ≤ H' := (mem_Ioc.mp (hprod hv)).1.trans_le (mem_Ioc.mp (hprod hv)).2
    have hH₀ : 0 < H := zero_lt_one.trans_le hH
    have hHH' : H ≤ (H' : ℝ) :=
      (hwindow v hv).1.trans (Nat.cast_le.mpr (mem_Ioc.mp (hprod hv)).2)
    have hCut : (H' : ℝ) ≤
        x^(4*η)*(Q : ℝ)^3*(R : ℝ)^3*(s : ℝ)^3*(M : ℝ)/(x*(D₀ : ℝ)^3*Eprod) :=
      extractedThreeAxisProductCutoff_le hx Q R M s D₀ E L N hD₀ hE hN hL hvolume
    have rpowCube {y a : ℝ} (hy : 0 ≤ y) (ha : y ≤ x^a) :
        y^3 ≤ x^(3*a) := by
      rw [show 3*a = a*(3 : ℕ) by push_cast; ring, Real.rpow_mul hx₀.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ hy ha _
    have divBase (a : ℝ) : x^a/x = x^(a-1) := by rw [Real.rpow_sub hx₀, Real.rpow_one]
    have hH'coarse : (H' : ℝ) ≤ x^(3*t+3*d+μ-1+7*η) := by
      have hunit : 1 ≤ (D₀ : ℝ)^3*Eprod := by
        have hd₀ : (1 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD₀
        have hp := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) hd₀ 3
        have hmul := mul_le_mul hp hEprod (by norm_num : (0 : ℝ) ≤ 1)
          (by positivity : 0 ≤ (D₀ : ℝ)^3)
        simpa only [one_pow, one_mul] using hmul
      let Y := x^(4*η)*(Q : ℝ)^3*(R : ℝ)^3
      have hdiv : x ≤ x*(D₀ : ℝ)^3*Eprod := by
        rw [mul_assoc]
        exact le_mul_of_one_le_right hx₀.le hunit
      have hY : 0 ≤ Y := by dsimp only [Y]; positivity
      have hS3 := rpowCube (Nat.cast_nonneg s) hsx
      calc
        _ ≤ Y*(s : ℝ)^3*(M : ℝ)/(x*(D₀ : ℝ)^3*Eprod) := hCut
        _ ≤ Y*(s : ℝ)^3*(M : ℝ)/x := div_le_div_of_nonneg_left (by positivity) hx₀ hdiv
        _ ≤ Y*x^(3*η)*(M : ℝ)/x := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS3 hY) (Nat.cast_nonneg _)) hx₀.le
        _ = x^(7*η)*(Q : ℝ)^3*(R : ℝ)^3*(M : ℝ)/x := by
          rw [show x^(7*η) = x^(4*η)*x^(3*η) by rw [← Real.rpow_add hx₀]; congr 1; ring]
          dsimp only [Y]
          ring
        _ ≤ x^(7*η)*x^(3*t)*x^(3*d)*x^μ/x := by
          apply div_le_div_of_nonneg_right _ hx₀.le
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
            (rpowCube (Nat.cast_nonneg Q) hQx) (by positivity))
            (rpowCube (Nat.cast_nonneg R) hRx) (by positivity) (by positivity))
            hMx (by positivity) (by positivity)
        _ = _ := by
          rw [← Real.rpow_add hx₀, ← Real.rpow_add hx₀, ← Real.rpow_add hx₀, divBase]
          congr 1
          ring
    have hFrequencyExp : 3*t+3*d+μ-1+7*η ≤ 2*t-κ :=
      swappedCompletion_frequency_cutoff_margin ht hκ (ε := κ/100) le_rfl
        (by dsimp only [η]; linarith) hμ hd
    have hH'prime : (H' : ℝ) ≤ x^(2*t-κ) :=
      hH'coarse.trans (Real.rpow_le_rpow_of_exponent_le hx hFrequencyExp)
    have hH'X : (H' : ℝ) ≤ x := hH'prime.trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx (show 2*t-κ ≤ (1 : ℝ) by linarith))
    have hHQ : H ≤ (Q : ℝ)^2 := by
      refine hHH'.trans (hH'prime.trans ?_)
      rw [show 2*t-κ = (t-κ/2)+(t-κ/2) by ring, Real.rpow_add hx₀, ← pow_two]
      exact pow_le_pow_left₀ (by positivity) hQlo _
    let Y := R/D
    have hY : 1 ≤ Y := (Nat.le_div_iff_mul_le hD).mpr (by simpa only [one_mul] using hDR)
    have hYQ : Y ≤ Q := (Nat.div_le_self R D).trans (by
      exact_mod_cast hRx.trans
        ((Real.rpow_le_rpow_of_exponent_le hx (show d ≤ t-κ/2 by linarith)).trans hQlo))
    have hrY (r : ℕ) (hr' : r ∈ Rbox) : r ≤ Y :=
      (Nat.le_div_iff_mul_le hD).mpr (by simpa only [Nat.mul_comm] using (hr r hr').2.1)
    have hRcard : Rbox.card ≤ Y := by
      have hsub : Rbox ⊆ Ioc 0 Y := fun r hr' => mem_Ioc.mpr ⟨(hr r hr').1, hrY r hr'⟩
      simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hsub
    have hMcard : Mbox.card ≤ M := by
      have hsub : Mbox ⊆ Ioc 0 M := fun m hm' => mem_Ioc.mpr (hm m hm')
      simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hsub
    have hYx : (Y : ℝ) ≤ x^d :=
      (Nat.cast_le.mpr (Nat.div_le_self R D)).trans hRx
    have hcardReal : (Rbox.card : ℝ) ≤ (R : ℝ)/(D : ℝ) := by
      apply (le_div_iff₀ hD').mpr
      exact_mod_cast (Nat.mul_le_mul_right D hRcard).trans (Nat.div_mul_le_self R D)
    have hLogH : (1+Real.log (H' : ℝ))^15 ≤ V*x^η := by
      have hH'₁ : 1 ≤ (H' : ℝ) := by exact_mod_cast hH'
      have hlogx := Real.log_le_log (zero_lt_one.trans_le hH'₁) hH'X
      have hPos : 0 < x^(1-η) := by positivity
      have hEq : x^(1-η)*x^η = x := by rw [← Real.rpow_add hx₀, sub_add_cancel, Real.rpow_one]
      calc
        _ ≤ (1+Real.log x)^15 :=
          pow_le_pow_left₀ (by linarith [Real.log_nonneg hH'₁])
            (add_le_add (le_refl (1 : ℝ)) hlogx) _
        _ ≤ V*x^η := (mul_le_mul_iff_right₀ hPos).mp (by
          have h := hLog hx
          simp only [pow_zero, div_one] at h
          calc
            _ = x^(1-η)*(1+Real.log x)^15 := by ring
            _ ≤ V*x := h
            _ = V * (x^(1-η)*x^η) := congrArg (V * ·) hEq.symm
            _ = _ := by ring)
    let A := signedExtractedRankNumerator sign₁ sign₂ sign₃ D₀ E
    let B := ((D*s : ℕ) : ℤ)^3
    have hMass := hK₄ hx ht ht' hd hμ Rbox Qbox Mbox Y Q M hY hQ hM hYx hQx hMx
      hRcard hMcard (fun r hr' => ⟨(hr r hr').1, hrY r hr', (hrY r hr').trans hYQ, (hr r hr').2.2⟩)
      hq hH hHQ (hHH'.trans hH'coarse) A B w hw
    have hCauchy := actualMarkedK3_dyadic_product_cauchy A B w Rbox Qbox Mbox
      (fun r hr' => (hr r hr').1) (fun q hq' => (hq q hq').1.pos)
      T γ hγ hH₀ hH' (fun u hu => ⟨(hwindow u hu).1, (hwindow u hu).2, hprod hu⟩)
    change ‖K₃‖^2 ≤ _ at hCauchy
    let W := x^(4*η)*(Q : ℝ)^3*(R : ℝ)^3*(s : ℝ)^3*(M : ℝ)/(x*(D₀ : ℝ)^3*Eprod)
    have hSize : (Rbox.card : ℝ)*((H' : ℝ)*(1+Real.log (H' : ℝ))^15) ≤
        ((R : ℝ)/(D : ℝ))*(W*(V*x^η)) :=
      mul_le_mul hcardReal (mul_le_mul hCut hLogH (by positivity) (by dsimp only [W]; positivity))
        (by positivity) (by positivity)
    have hxFactor : x^(4*η)*x^η*x^(1-κ/3)/x = x^(5*η-κ/3) := by
      rw [← Real.rpow_add hx₀, ← Real.rpow_add hx₀, divBase]
      congr 1
      ring
    have hxFinal : x^(5*η-κ/3) ≤ x^(-κ/4) :=
      Real.rpow_le_rpow_of_exponent_le hx (by dsimp only [η]; linarith)
    have hBound : ‖K₃‖^2 ≤ Bnd/Z := calc
      _ ≤ (Rbox.card : ℝ)*((H' : ℝ)*(1+Real.log (H' : ℝ))^15) *
          actualMarkedPairMass A B w H Rbox Qbox Mbox := hCauchy
      _ ≤ (Rbox.card : ℝ)*((H' : ℝ)*(1+Real.log (H' : ℝ))^15) *
          (U*((Q : ℝ)*M)*x^(1-κ/3)) := mul_le_mul_of_nonneg_left hMass (by positivity)
      _ ≤ ((R : ℝ)/(D : ℝ))*(W*(V*x^η))*(U*((Q : ℝ)*M)*x^(1-κ/3)) :=
        mul_le_mul_of_nonneg_right hSize (by positivity)
      _ = (U*V)*(x^(4*η)*x^η*x^(1-κ/3)/x) *
          ((Q : ℝ)^4*(R : ℝ)^4*(M : ℝ)^2*(s : ℝ)^3/Z) := by
        dsimp only [W, Z]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ (U*V)*x^(-κ/4)*((Q : ℝ)^4*(R : ℝ)^4*(M : ℝ)^2*(s : ℝ)^3/Z) := by
        rw [hxFactor]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxFinal (by positivity))
          (by positivity)
      _ = _ := by
        dsimp only [Bnd]
        simp only [div_eq_mul_inv]
        ring
    refine ⟨(le_div_iff₀ hZ).mp hBound, ?_⟩
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by dsimp only [Bnd]; positivity)]
    exact hBound
  · have hT := not_nonempty_iff_eq_empty.mp hne
    simp only [K₃, hT, actualExtractedDyadicK3, sum_empty, sum_const_zero, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
    exact ⟨by dsimp only [Bnd]; positivity, Real.sqrt_nonneg _⟩
end
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualFourierAbel -/
section
noncomputable section
open Finset
open scoped SchwartzMap FourierTransform
namespace H1Tail.TypeIII
private def actualExtractedFourierSlope (σ : Fin 3 → Bool) (D D₀ s r q : ℕ)
    (E : Fin 3 → ℕ) (N : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (N i/((q*r*(D*s) : ℕ) : ℝ)) *
    ((completionSignedFrequency (σ i) (D₀*E i) : ℤ) : ℝ)
private def actualExtractedFourierAxis (σ : Fin 3 → Bool) (D D₀ s r q : ℕ)
    (E : Fin 3 → ℕ) (N : Fin 3 → ℝ) (ψ : Fin 3 → 𝓢(ℝ, ℂ))
    (i : Fin 3) (n : ℕ) : ℂ :=
  (𝓕 (ψ i)) (actualExtractedFourierSlope σ D D₀ s r q E N i*n)
theorem actualExtractedFourierProduct_eq (σ : Fin 3 → Bool) (D D₀ s r q : ℕ)
    (E : Fin 3 → ℕ) (N : Fin 3 → ℝ) (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (v : ℕ × ℕ × ℕ) :
    actualExtractedFourierAxis σ D D₀ s r q E N ψ 0 v.1 *
      (actualExtractedFourierAxis σ D D₀ s r q E N ψ 1 v.2.1 *
        actualExtractedFourierAxis σ D D₀ s r q E N ψ 2 v.2.2) =
      threeAxisHomogeneousWeight (q*r*(D*s)) ψ N
        (completionSignedFrequency (σ 0) (D₀*E 0*v.1))
        (completionSignedFrequency (σ 1) (D₀*E 1*v.2.1))
        (completionSignedFrequency (σ 2) (D₀*E 2*v.2.2)) := by
  have harg (i : Fin 3) (n : ℕ) :
      actualExtractedFourierSlope σ D D₀ s r q E N i*(n : ℝ) =
        (N i/((q*r*(D*s) : ℕ) : ℝ)) *
          ((completionSignedFrequency (σ i) (D₀*E i*n) : ℤ) : ℝ) := by
    cases hσ : σ i <;>
      simp [actualExtractedFourierSlope, completionSignedFrequency, hσ, Nat.cast_mul] <;> ring
  simp only [actualExtractedFourierAxis, harg, threeAxisHomogeneousWeight]
private def actualExtractedMixedDyadicK3 (σ : Fin 3 → Bool) (D D₀ s : ℕ)
    (E : Fin 3 → ℕ) (N : Fin 3 → ℝ) (ψ : Fin 3 → 𝓢(ℝ, ℂ))
    (Rbox Qbox Mbox : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (w : ℕ → ℕ → ℕ → ℂ) (γ : ℕ × ℕ × ℕ → ℂ) : ℂ :=
  let A := signedExtractedRankNumerator (σ 0) (σ 1) (σ 2) D₀ E
  let B := ((D*s : ℕ) : ℤ)^3
  ∑ z ∈ Rbox ×ˢ (Qbox ×ˢ Mbox), ∑ v ∈ T,
    (γ v*(actualMarkedWeight A B w z.1 z.2.1 z.2.2 *
        actualMarkedRankThree A B z.1 z.2.1 z.2.2 (threeAxisFrequencyProduct v))) *
      threeAxisHomogeneousWeight (z.2.1*z.1*(D*s)) ψ N
        (completionSignedFrequency (σ 0) (D₀*E 0*v.1))
        (completionSignedFrequency (σ 1) (D₀*E 1*v.2.1))
        (completionSignedFrequency (σ 2) (D₀*E 2*v.2.2))
private theorem actualMarkedWeight_mul_right (A B : ℤ) (w : ℕ → ℕ → ℕ → ℂ)
    (c : ℕ → ℕ → ℂ) (r q m : ℕ) :
    actualMarkedWeight A B (fun r q m => w r q m * c r q) r q m =
      actualMarkedWeight A B w r q m * c r q := by
  by_cases h : actualMarkedAdmissible A B r q m <;> simp [actualMarkedWeight, h]
private theorem actualMarkedWeight_const_mul (A B : ℤ) (c : ℂ) (w : ℕ → ℕ → ℕ → ℂ)
    (r q m : ℕ) :
    actualMarkedWeight A B (fun r q m => c*w r q m) r q m =
      c*actualMarkedWeight A B w r q m := by
  by_cases h : actualMarkedAdmissible A B r q m <;> simp [actualMarkedWeight, h]
theorem actualExtractedDyadicK3_const_mul (σ : Fin 3 → Bool) (D D₀ s : ℕ)
    (E : Fin 3 → ℕ) (Rbox Qbox Mbox : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (c : ℂ) (w : ℕ → ℕ → ℕ → ℂ) (γ : ℕ × ℕ × ℕ → ℂ) :
    actualExtractedDyadicK3 (σ 0) (σ 1) (σ 2) D D₀ s E Rbox Qbox Mbox T
        (fun r q m => c*w r q m) γ =
      c*actualExtractedDyadicK3 (σ 0) (σ 1) (σ 2) D D₀ s E Rbox Qbox Mbox T w γ := by
  simp only [actualExtractedDyadicK3, actualMarkedWeight_const_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem actualExtractedMixedDyadicK3_abel (σ : Fin 3 → Bool) (D D₀ s : ℕ)
    (E L' : Fin 3 → ℕ) (N : Fin 3 → ℝ) (ψ : Fin 3 → 𝓢(ℝ, ℂ))
    (Rbox Qbox Mbox : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (hT : T ⊆ threeAxisAbelGrid L')
    (w : ℕ → ℕ → ℕ → ℂ) (γ : ℕ × ℕ × ℕ → ℂ) :
    actualExtractedMixedDyadicK3 σ D D₀ s E N ψ Rbox Qbox Mbox T w γ =
      ∑ j ∈ threeAxisAbelGrid L',
        actualExtractedDyadicK3 (σ 0) (σ 1) (σ 2) D D₀ s E Rbox Qbox Mbox
          (threeAxisAbelPrefix T j)
          (fun r q m => w r q m *
            threeAxisAbelAtom (actualExtractedFourierAxis σ D D₀ s r q E N ψ) L' j) γ := by
  let S := Rbox ×ˢ (Qbox ×ˢ Mbox)
  let A := signedExtractedRankNumerator (σ 0) (σ 1) (σ 2) D₀ E
  let B := ((D*s : ℕ) : ℤ)^3
  let F (z : ℕ × ℕ × ℕ) := actualExtractedFourierAxis σ D D₀ s z.1 z.2.1 E N ψ
  let G (z : ℕ × ℕ × ℕ) (v : ℕ × ℕ × ℕ) :=
    γ v*(actualMarkedWeight A B w z.1 z.2.1 z.2.2 *
      actualMarkedRankThree A B z.1 z.2.1 z.2.2 (threeAxisFrequencyProduct v))
  calc
    _ = ∑ z ∈ S, ∑ v ∈ T, G z v*(F z 0 v.1*(F z 1 v.2.1*F z 2 v.2.2)) := by
      simp only [actualExtractedMixedDyadicK3, F, actualExtractedFourierProduct_eq, S, G, A, B]
    _ = ∑ j ∈ threeAxisAbelGrid L', ∑ z ∈ S, ∑ v ∈ threeAxisAbelPrefix T j,
        G z v*threeAxisAbelAtom (F z) L' j := threeAxisAbelTensor_exchange S T L' hT F G
    _ = _ := by
      apply sum_congr rfl
      intro j _
      simp only [S, sum_product, actualExtractedDyadicK3, mul_sum, A, B]
      apply sum_congr rfl
      intro r _
      let C (q m : ℕ) (v : ℕ × ℕ × ℕ) := G (r,q,m) v*threeAxisAbelAtom (F (r,q,m)) L' j
      calc
        _ = ∑ q ∈ Qbox, ∑ m ∈ Mbox, ∑ v ∈ threeAxisAbelPrefix T j, C q m v := rfl
        _ = ∑ q ∈ Qbox, ∑ v ∈ threeAxisAbelPrefix T j, ∑ m ∈ Mbox, C q m v :=
          sum_congr rfl fun _ _ => sum_comm
        _ = ∑ v ∈ threeAxisAbelPrefix T j, ∑ q ∈ Qbox, ∑ m ∈ Mbox, C q m v := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro v _
          apply sum_congr rfl
          intro q _
          apply sum_congr rfl
          intro m _
          simp only [C, G, F, A, B, actualMarkedWeight_mul_right]
          ring
private def actualFourierAxisVariation (f : 𝓢(ℝ, ℂ)) (L : ℕ) : ℝ :=
  completionAbelSeminorm f*(2+Real.log L)
theorem actualFourierAxisVariation_nonneg (f : 𝓢(ℝ, ℂ)) (L : ℕ) :
    0 ≤ actualFourierAxisVariation f L := by
  by_cases h : L = 0
  · simp only [actualFourierAxisVariation, h, Nat.cast_zero, Real.log_zero, add_zero]
    exact mul_nonneg (completionAbelSeminorm_pos f).le (by norm_num)
  · have hL : (1 : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
    exact mul_nonneg (completionAbelSeminorm_pos f).le (by linarith [Real.log_nonneg hL])
theorem sum_actualFourierAxisVariation (f : 𝓢(ℝ, ℂ)) (L : ℕ) :
    (∑ j ∈ Ioc 0 L, completionAbelEnvelope f L j) ≤ actualFourierAxisVariation f L := by
  by_cases h : L = 0
  · rw [h, Finset.Ioc_self, sum_empty]
    exact actualFourierAxisVariation_nonneg f 0
  · exact sum_completionAbelEnvelope_le f (Nat.one_le_iff_ne_zero.mpr h)
private def threeAxisFourierVariation (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (L' : Fin 3 → ℕ) : ℝ :=
  actualFourierAxisVariation (𝓕 (ψ 0)) (L' 0) *
    (actualFourierAxisVariation (𝓕 (ψ 1)) (L' 1) *
      actualFourierAxisVariation (𝓕 (ψ 2)) (L' 2))
theorem actualExtractedMixedDyadicK3_norm_le_of_prefixes (σ : Fin 3 → Bool) (D D₀ s : ℕ)
    (E L' : Fin 3 → ℕ) (N : Fin 3 → ℝ) (ψ : Fin 3 → 𝓢(ℝ, ℂ))
    (Rbox Qbox Mbox : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (hT : T ⊆ threeAxisAbelGrid L')
    (w : ℕ → ℕ → ℕ → ℂ) (γ : ℕ × ℕ × ℕ → ℂ)
    (hw : ∀ r ∈ Rbox, ∀ q ∈ Qbox, ∀ m ∈ Mbox, ‖w r q m‖ ≤ 1)
    {U : ℝ} (hU : 0 ≤ U)
    (hK : ∀ T' ⊆ T, ∀ w' : ℕ → ℕ → ℕ → ℂ,
      (∀ r ∈ Rbox, ∀ q ∈ Qbox, ∀ m ∈ Mbox, ‖w' r q m‖ ≤ 1) →
      ‖actualExtractedDyadicK3 (σ 0) (σ 1) (σ 2) D D₀ s E Rbox Qbox Mbox T' w' γ‖ ≤ U) :
    ‖actualExtractedMixedDyadicK3 σ D D₀ s E N ψ Rbox Qbox Mbox T w γ‖ ≤
      U*threeAxisFourierVariation ψ L' := by
  let J := threeAxisAbelGrid L'
  let b (i : Fin 3) (j : ℕ) := completionAbelEnvelope (𝓕 (ψ i)) (L' i) j
  let V (j : ℕ × ℕ × ℕ) := b 0 j.1*(b 1 j.2.1*b 2 j.2.2)
  let W (j : ℕ × ℕ × ℕ) (r q : ℕ) :=
    threeAxisAbelAtom (actualExtractedFourierAxis σ D D₀ s r q E N ψ) L' j
  have hj₀ {j : ℕ × ℕ × ℕ} (hj : j ∈ J) : j.1 ∈ Ioc 0 (L' 0) := (mem_product.mp hj).1
  have hj₁ {j : ℕ × ℕ × ℕ} (hj : j ∈ J) : j.2.1 ∈ Ioc 0 (L' 1) :=
    (mem_product.mp (mem_product.mp hj).2).1
  have hj₂ {j : ℕ × ℕ × ℕ} (hj : j ∈ J) : j.2.2 ∈ Ioc 0 (L' 2) :=
    (mem_product.mp (mem_product.mp hj).2).2
  have hB (i : Fin 3) {j : ℕ} (hj : j ∈ Ioc 0 (L' i)) : 0 < b i j :=
    completionAbelEnvelope_pos _ _ (mem_Ioc.mp hj).1
  have hV {j : ℕ × ℕ × ℕ} (hj : j ∈ J) : 0 < V j :=
    mul_pos (hB 0 (hj₀ hj)) (mul_pos (hB 1 (hj₁ hj)) (hB 2 (hj₂ hj)))
  have hfactor (r q : ℕ) (i : Fin 3) {j : ℕ} (hj : j ∈ Ioc 0 (L' i)) :
      ‖completionAbelAtom (actualExtractedFourierAxis σ D D₀ s r q E N ψ i) (L' i) j‖ ≤ b i j :=
    schwartzAbelAtom_norm_le (𝓕 (ψ i)) (actualExtractedFourierSlope σ D D₀ s r q E N i) hj
  have hW {j : ℕ × ℕ × ℕ} (hj : j ∈ J) (r q : ℕ) : ‖W j r q‖ ≤ V j := by
    simp only [W, V, threeAxisAbelAtom, norm_mul]
    exact mul_le_mul (hfactor r q 0 (hj₀ hj))
      (mul_le_mul (hfactor r q 1 (hj₁ hj)) (hfactor r q 2 (hj₂ hj))
        (norm_nonneg _) (hB 1 (hj₁ hj)).le) (by positivity) (hB 0 (hj₀ hj)).le
  have hPrefix (j : ℕ × ℕ × ℕ) (hj : j ∈ J) :
      ‖actualExtractedDyadicK3 (σ 0) (σ 1) (σ 2) D D₀ s E Rbox Qbox Mbox
        (threeAxisAbelPrefix T j) (fun r q m => w r q m*W j r q) γ‖ ≤ U*V j := by
    let w' (r q m : ℕ) := w r q m*W j r q/(↑(V j) : ℂ)
    have hw' (r : ℕ) (hr : r ∈ Rbox) (q : ℕ) (hq : q ∈ Qbox)
        (m : ℕ) (hm : m ∈ Mbox) : ‖w' r q m‖ ≤ 1 := by
      simp only [w', norm_div, norm_mul, Complex.norm_of_nonneg (hV hj).le]
      apply (div_le_iff₀ (hV hj)).mpr
      simpa only [one_mul] using mul_le_mul (hw r hr q hq m hm) (hW hj r q)
        (norm_nonneg _) (by norm_num)
    have hw'' : (fun r q m => w r q m*W j r q) = fun r q m => (↑(V j) : ℂ)*w' r q m := by
      funext r q m
      dsimp only [w']
      field_simp [Complex.ofReal_ne_zero.mpr (hV hj).ne'] <;> ring
    rw [hw'', actualExtractedDyadicK3_const_mul, norm_mul, Complex.norm_of_nonneg (hV hj).le]
    exact (mul_le_mul_of_nonneg_left
      (hK _ (threeAxisAbelPrefix_subset T j) w' hw') (hV hj).le).trans_eq (mul_comm _ _)
  have hSum : (∑ j ∈ J, V j) ≤ threeAxisFourierVariation ψ L' := by
    calc
      _ = (∑ j ∈ Ioc 0 (L' 0), b 0 j) *
          ((∑ j ∈ Ioc 0 (L' 1), b 1 j)*(∑ j ∈ Ioc 0 (L' 2), b 2 j)) := by
        simp only [J, V, threeAxisAbelGrid, sum_product, ← mul_sum, ← sum_mul]
      _ ≤ _ := by
        unfold threeAxisFourierVariation
        exact mul_le_mul (sum_actualFourierAxisVariation _ _)
          (mul_le_mul (sum_actualFourierAxisVariation _ _) (sum_actualFourierAxisVariation _ _)
            (sum_nonneg fun j hj => (hB 2 hj).le) (actualFourierAxisVariation_nonneg _ _))
          (mul_nonneg (sum_nonneg fun j hj => (hB 1 hj).le)
            (sum_nonneg fun j hj => (hB 2 hj).le)) (actualFourierAxisVariation_nonneg _ _)
  rw [actualExtractedMixedDyadicK3_abel σ D D₀ s E L' N ψ Rbox Qbox Mbox T hT w γ]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ j ∈ J, U*V j := sum_le_sum hPrefix
    _ = U*(∑ j ∈ J, V j) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hSum hU
theorem actualFourierAxisVariation_le (f : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 1 ≤ x)
    {L : ℕ} (hL : (L : ℝ) ≤ x) :
    actualFourierAxisVariation f L ≤ completionAbelSeminorm f*(2+Real.log x) := by
  have hlog : Real.log (L : ℝ) ≤ Real.log x := by
    by_cases h : L = 0
    · simpa only [h, Nat.cast_zero, Real.log_zero] using Real.log_nonneg hx
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) hL
  exact mul_le_mul_of_nonneg_left (add_le_add (le_refl (2 : ℝ)) hlog)
    (completionAbelSeminorm_pos f).le
theorem threeAxisFourierVariation_le (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (L' : Fin 3 → ℕ)
    {x : ℝ} (hx : 1 ≤ x) (hL : ∀ i, (L' i : ℝ) ≤ x) :
    threeAxisFourierVariation ψ L' ≤
      (completionAbelSeminorm (𝓕 (ψ 0)) *
        (completionAbelSeminorm (𝓕 (ψ 1))*completionAbelSeminorm (𝓕 (ψ 2)))) *
        (2+Real.log x)^3 := by
  let U (i : Fin 3) := completionAbelSeminorm (𝓕 (ψ i))*(2+Real.log x)
  have hU (i : Fin 3) : 0 ≤ U i :=
    mul_nonneg (completionAbelSeminorm_pos _).le (by linarith [Real.log_nonneg hx])
  calc
    _ ≤ U 0*(U 1*U 2) := by
      unfold threeAxisFourierVariation
      exact mul_le_mul (actualFourierAxisVariation_le _ hx (hL 0))
        (mul_le_mul (actualFourierAxisVariation_le _ hx (hL 1))
          (actualFourierAxisVariation_le _ hx (hL 2)) (actualFourierAxisVariation_nonneg _ _) (hU 1))
        (mul_nonneg (actualFourierAxisVariation_nonneg _ _) (actualFourierAxisVariation_nonneg _ _))
        (hU 0)
    _ = _ := by dsimp only [U]; ring
section
theorem actualExtractedMixedDyadicK3_power_bound (hJoint : CompletionData) {κ : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {x t d μ : ℝ} (hx : 1 ≤ x) (ht : 1/3 ≤ t) (ht' : t ≤ 2/5)
      (hd : d ≤ (2-t)/3-κ-t) (hμ : μ ≤ κ+κ/100)
      (Q R M D D₀ s : ℕ) (hQ : 1 ≤ Q) (hM : 1 ≤ M)
      (hD : 0 < D) (hDR : D ≤ R) (hD₀ : 0 < D₀) (hs : 0 < s)
      (hQlo : x^(t-κ/2) ≤ (Q : ℝ)) (hQx : (Q : ℝ) ≤ x^t)
      (hRx : (R : ℝ) ≤ x^d) (hMx : (M : ℝ) ≤ x^μ) (hsx : (s : ℝ) ≤ x^(κ/1000))
      (N : Fin 3 → ℝ) (E L : Fin 3 → ℕ) (ψ : Fin 3 → 𝓢(ℝ, ℂ))
      (hN : ∀ i, 0 < N i) (hE : ∀ i, 0 < E i)
      (hL : ∀ i, (L i : ℝ)*N i ≤ x^(κ/1000)*(Q : ℝ)*R*s)
      (hLQ : ∀ i, L i ≤ Q)
      (hvolume : x ≤ x^(κ/1000)*(M : ℝ)*N 0*N 1*N 2)
      (Rbox Qbox Mbox : Finset ℕ)
      (hr : ∀ r ∈ Rbox, 0 < r ∧ D*r ≤ R ∧ Squarefree r)
      (hq : ∀ q ∈ Qbox, q.Prime ∧ q ≤ Q ∧ (Q : ℝ)/2 ≤ (q : ℝ))
      (hm : ∀ m ∈ Mbox, 0 < m ∧ m ≤ M)
      (w : ℕ → ℕ → ℕ → ℂ)
      (hw : ∀ r ∈ Rbox, ∀ q ∈ Qbox, ∀ m ∈ Mbox, ‖w r q m‖ ≤ 1)
      (σ : Fin 3 → Bool) (T : Finset (ℕ × ℕ × ℕ))
      (γ : ℕ × ℕ × ℕ → ℂ) (hγ : ∀ v ∈ T, ‖γ v‖ ≤ 1)
      {H : ℝ} (hH : 1 ≤ H)
      (hwindow : ∀ v ∈ T, H ≤ (threeAxisFrequencyProduct v : ℝ) ∧
        (threeAxisFrequencyProduct v : ℝ) ≤ 2*H)
      (haxes : ∀ v ∈ T, v.1 ∈ Ioc 0 (L 0/(D₀*E 0)) ∧
        v.2.1 ∈ Ioc 0 (L 1/(D₀*E 1)) ∧ v.2.2 ∈ Ioc 0 (L 2/(D₀*E 2))),
    let Z := (D : ℝ)*(D₀ : ℝ)^3*((E 0 : ℝ)*E 1*E 2)
    let B := C*x^(-κ/4)*(Q : ℝ)^4*(R : ℝ)^4*(M : ℝ)^2*(s : ℝ)^3
    let F := (completionAbelSeminorm (𝓕 (ψ 0)) *
        (completionAbelSeminorm (𝓕 (ψ 1))*completionAbelSeminorm (𝓕 (ψ 2)))) *
        (2+Real.log x)^3
    ‖actualExtractedMixedDyadicK3 σ D D₀ s E N ψ Rbox Qbox Mbox T w γ‖^2 * Z ≤
      (Real.sqrt B*F)^2 := by
  obtain ⟨C,hC,hPower⟩ := actualExtractedDyadicK3_power_bound hJoint hκ hκmax
  refine ⟨C,hC,?_⟩
  intro x t d μ hx ht ht' hd hμ Q R M D D₀ s hQ hM hD hDR hD₀ hs hQlo hQx hRx hMx hsx
    N E L ψ hN hE hL hLQ hvolume Rbox Qbox Mbox hr hq hm w hw σ T γ hγ H hH hwindow haxes
  let Z := (D : ℝ)*(D₀ : ℝ)^3*((E 0 : ℝ)*E 1*E 2)
  let B := C*x^(-κ/4)*(Q : ℝ)^4*(R : ℝ)^4*(M : ℝ)^2*(s : ℝ)^3
  let F := (completionAbelSeminorm (𝓕 (ψ 0)) *
    (completionAbelSeminorm (𝓕 (ψ 1))*completionAbelSeminorm (𝓕 (ψ 2)))) *
    (2+Real.log x)^3
  let S := actualExtractedMixedDyadicK3 σ D D₀ s E N ψ Rbox Qbox Mbox T w γ
  change ‖S‖^2*Z ≤ (Real.sqrt B*F)^2
  let L' (i : Fin 3) := L i/(D₀*E i)
  have hGrid : T ⊆ threeAxisAbelGrid L' := by
    intro v hv
    have h := haxes v hv
    exact mem_product.mpr ⟨h.1, mem_product.mpr h.2⟩
  have hK (T' : Finset (ℕ × ℕ × ℕ)) (hT' : T' ⊆ T) (w' : ℕ → ℕ → ℕ → ℂ)
      (hw' : ∀ r ∈ Rbox, ∀ q ∈ Qbox, ∀ m ∈ Mbox, ‖w' r q m‖ ≤ 1) :
      ‖actualExtractedDyadicK3 (σ 0) (σ 1) (σ 2) D D₀ s E Rbox Qbox Mbox T' w' γ‖ ≤
        Real.sqrt (B/Z) :=
    (hPower hx ht ht' hd hμ Q R M D D₀ s hQ hM hD hDR hD₀ hs hQlo hQx hRx hMx hsx
      N E L hN hE hL hvolume Rbox Qbox Mbox hr hq hm w' hw' (σ 0) (σ 1) (σ 2)
      T' γ (fun v hv => hγ v (hT' hv)) hH
      (fun v hv => hwindow v (hT' hv)) (fun v hv => haxes v (hT' hv))).2
  have hL' (i : Fin 3) : (L' i : ℝ) ≤ x := by
    calc
      _ ≤ (Q : ℝ) := Nat.cast_le.mpr ((Nat.div_le_self _ _).trans (hLQ i))
      _ ≤ x^t := hQx
      _ ≤ x := by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx (show t ≤ (1 : ℝ) by linarith)
  have hnorm : ‖S‖ ≤ Real.sqrt (B/Z)*F :=
    (actualExtractedMixedDyadicK3_norm_le_of_prefixes σ D D₀ s E L' N ψ Rbox Qbox Mbox T hGrid
      w γ hw (Real.sqrt_nonneg _) hK).trans (mul_le_mul_of_nonneg_left
        (threeAxisFourierVariation_le ψ L' hx hL') (Real.sqrt_nonneg _))
  have hZ : 0 < Z := by
    have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
    have hD₀' : 0 < (D₀ : ℝ) := Nat.cast_pos.mpr hD₀
    have hE' (i : Fin 3) : 0 < (E i : ℝ) := Nat.cast_pos.mpr (hE i)
    exact mul_pos (mul_pos hD' (pow_pos hD₀' _)) (mul_pos (mul_pos (hE' 0) (hE' 1)) (hE' 2))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  calc
    _ ≤ (Real.sqrt (B/Z)*F)^2*Z :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm _) hZ.le
    _ = (B / Z) * F ^ 2 * Z := by
      rw [mul_pow (Real.sqrt (B / Z)) F 2, Real.sq_sqrt (div_nonneg hB hZ.le)]
    _ = B * F ^ 2 := by
      rw [mul_right_comm (B / Z) (F ^ 2) Z, div_mul_cancel₀ _ hZ.ne']
    _ = (Real.sqrt B * F) ^ 2 := by
      rw [mul_pow (Real.sqrt B) F 2, Real.sq_sqrt hB]
end
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualRemovedSquarefull -/
section
noncomputable section
open Finset
open scoped SchwartzMap FourierTransform
namespace H1Tail.TypeIII
private def completedSecondUnitHom {m n : ℕ} (h : m.Coprime n) :
    (ZMod (m*n))ˣ →* (ZMod n)ˣ where
  toFun u := (completedUnitsCRT h u).2
  map_one' := by rw [map_one] <;> rfl
  map_mul' u v := by rw [map_mul] <;> rfl
private def CompletionIntegerUnit.reduceSecond {m n : ℕ} (h : m.Coprime n) {z : ℤ}
    (u : CompletionIntegerUnit (m*n) z) : CompletionIntegerUnit n z :=
  ⟨completedSecondUnitHom h u.1, by
    change (↑(completedUnitsCRT h u.1).2 : ZMod n) = (z : ZMod n)
    rw [completedUnitsCRT_snd, u.2, map_intCast] <;> rfl⟩
private abbrev removedSquarefullTag (s : ℕ) := ZMod s × ZMod s × ZMod s
private def removedSquarefullMark {s : ℕ} (r q m : ℕ) : removedSquarefullTag s :=
  ((q : ZMod s),(r : ZMod s),(m : ZMod s))
private def removedSquarefullAxes {s : ℕ} (σ : Fin 3 → Bool) (v : ℕ × ℕ × ℕ) : removedSquarefullTag s :=
  ((completionSignedFrequency (σ 0) v.1 : ZMod s),
    (completionSignedFrequency (σ 1) v.2.1 : ZMod s),
    (completionSignedFrequency (σ 2) v.2.2 : ZMod s))
private def removedSquarefullValue {s : ℕ} [NeZero s] (D : ℕ) (F₁ F₂ F₃ : ℤ)
    (j v : removedSquarefullTag s) : ℂ := by
  classical
  exact if h : IsUnit ((-2 : ZMod s)*(j.2.2)⁻¹) then
    let c := (j.1*j.2.1*(D : ZMod s))⁻¹
    threeAxisTransform h.unit (c*(F₁ : ZMod s)*v.1)
      (c*(F₂ : ZMod s)*v.2.1) (c*(F₃ : ZMod s)*v.2.2)
    else 0
theorem removedSquarefullValue_norm_le {s : ℕ} [NeZero s] (D : ℕ) (F₁ F₂ F₃ : ℤ)
    (j v : removedSquarefullTag s) :
    ‖removedSquarefullValue D F₁ F₂ F₃ j v‖ ≤ (s : ℝ)^2 := by
  by_cases h : IsUnit ((-2 : ZMod s)*(j.2.2)⁻¹)
  · simpa only [removedSquarefullValue, dif_pos h] using
      threeAxisTransform_norm_le_square h.unit
        ((j.1*j.2.1*(D : ZMod s))⁻¹*(F₁ : ZMod s)*v.1)
        ((j.1*j.2.1*(D : ZMod s))⁻¹*(F₂ : ZMod s)*v.2.1)
        ((j.1*j.2.1*(D : ZMod s))⁻¹*(F₃ : ZMod s)*v.2.2)
  · simp only [removedSquarefullValue, dif_neg h, norm_zero]
    exact sq_nonneg _
theorem firstRemovedCRTKernel_snd_eq_tags {q r D s m : ℕ}
    [NeZero D] [NeZero s] [NeZero (D*s)]
    (hk : (q*r).Coprime (D*s)) (hDs : D.Coprime s)
    (h₂ : Nat.Coprime 2 ((q*r)*(D*s))) (hm : m.Coprime ((q*r)*(D*s)))
    (F₁ F₂ F₃ h₁ h₂' h₃ : ℤ) :
    (firstRemovedCRTKernel hk hDs (markedThreeAxisResidue h₂ hm)
      (F₁*h₁) (F₂*h₂') (F₃*h₃)).2 =
        removedSquarefullValue D F₁ F₂ F₃
          (removedSquarefullMark r q m) ((h₁ : ZMod s),(h₂' : ZMod s),(h₃ : ZMod s)) := by
  let k := q*r
  let G := (completedSecondUnitHom hDs).comp (completedSecondUnitHom hk)
  let a₀ : CompletionIntegerUnit (k*(D*s)) (-2) :=
    ⟨-(ZMod.unitOfCoprime 2 h₂), by
      simp only [Units.val_neg, ZMod.coe_unitOfCoprime, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]⟩
  let m₀ : CompletionIntegerUnit (k*(D*s)) (m : ℤ) :=
    ⟨ZMod.unitOfCoprime m hm, by rw [ZMod.coe_unitOfCoprime, Int.cast_natCast]⟩
  have ha₀ : (↑(G a₀.1) : ZMod s) = -2 := by
    change (↑((a₀.reduceSecond hk).reduceSecond hDs).1 : ZMod s) = -2
    simpa only [Int.cast_neg, Int.cast_ofNat] using ((a₀.reduceSecond hk).reduceSecond hDs).2
  have hm₀ : (↑(G m₀.1) : ZMod s) = (m : ZMod s) := by
    change (↑((m₀.reduceSecond hk).reduceSecond hDs).1 : ZMod s) = (m : ZMod s)
    simpa only [Int.cast_natCast] using ((m₀.reduceSecond hk).reduceSecond hDs).2
  have ha : (↑(G (markedThreeAxisResidue h₂ hm)) : ZMod s) = (-2)*(m : ZMod s)⁻¹ := by
    change (↑(G (a₀.1*m₀.1⁻¹)) : ZMod s) = _
    simp only [map_mul, map_inv, Units.val_mul, ← ZMod.inv_coe_unit, ha₀, hm₀]
  let c := (ZMod.unitOfCoprime k hk)⁻¹
  let cs := (completedUnitsCRT hDs c).2*(ZMod.unitOfCoprime D hDs)⁻¹
  have hK : (↑(completedSecondUnitHom hDs (ZMod.unitOfCoprime k hk)) : ZMod s) =
      (q : ZMod s)*(r : ZMod s) := by
    change (↑(completedUnitsCRT hDs (ZMod.unitOfCoprime k hk)).2 : ZMod s) = _
    rw [completedUnitsCRT_snd, ZMod.coe_unitOfCoprime, map_natCast]
    change (↑(q*r) : ZMod s) = _
    rw [Nat.cast_mul]
  have hcs : (cs : ZMod s) = ((q : ZMod s)*(r : ZMod s)*(D : ZMod s))⁻¹ := by
    change (↑(completedSecondUnitHom hDs ((ZMod.unitOfCoprime k hk)⁻¹) *
      (ZMod.unitOfCoprime D hDs)⁻¹) : ZMod s) = _
    rw [map_inv, ← mul_inv_rev]
    simp only [← ZMod.inv_coe_unit, Units.val_mul, ZMod.coe_unitOfCoprime, hK]
    rw [mul_comm (D : ZMod s)]
  have hU : IsUnit ((-2)*(m : ZMod s)⁻¹) := ⟨G (markedThreeAxisResidue h₂ hm), ha⟩
  have hUnit : hU.unit = G (markedThreeAxisResidue h₂ hm) :=
    Units.ext (hU.unit_spec.trans ha.symm)
  simp only [removedSquarefullValue, removedSquarefullMark, dif_pos hU, hUnit]
  change threeAxisTransform (G (markedThreeAxisResidue h₂ hm))
      ((cs : ZMod s)*((F₁*h₁ : ℤ) : ZMod s))
      ((cs : ZMod s)*((F₂*h₂' : ℤ) : ZMod s))
      ((cs : ZMod s)*((F₃*h₃ : ℤ) : ZMod s)) = _
  rw [hcs]
  simp only [Int.cast_mul, mul_assoc]
private def removedSquarefullTaggedWeight {s : ℕ} (j : removedSquarefullTag s)
    (w : ℕ → ℕ → ℕ → ℂ) (r q m : ℕ) : ℂ := by
  classical
  exact if removedSquarefullMark r q m = j then w r q m else 0
private def removedSquarefullTaggedAxes {s : ℕ} (j : removedSquarefullTag s)
    (σ : Fin 3 → Bool) (γ : ℕ × ℕ × ℕ → ℂ) (v : ℕ × ℕ × ℕ) : ℂ := by
  classical
  exact if removedSquarefullAxes σ v = j then γ v else 0
private theorem taggedFiniteProduct_exchange {I V A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (S : Finset I) (T : Finset V) (a : I → A) (b : V → B)
    (K : A → B → ℂ) (G : I → V → ℂ) :
    (∑ i ∈ S, ∑ v ∈ T, K (a i) (b v)*G i v) =
      ∑ x : A, ∑ y : B, K x y * (∑ i ∈ S, ∑ v ∈ T,
        if a i=x ∧ b v=y then G i v else 0) := by
  let U (x : A) (y : B) (i : I) (v : V) := if a i=x ∧ b v=y then K x y*G i v else 0
  have hpoint (i : I) (v : V) : (∑ x : A, ∑ y : B, U x y i v) = K (a i) (b v)*G i v := by
    rw [Finset.sum_eq_single (a i)]
    · rw [Finset.sum_eq_single (b v)]
      · simp [U]
      · intro y _ hy
        simp [U, Ne.symm hy]
      · simp
    · intro x _ hx
      exact sum_eq_zero fun y _ => by simp [U, Ne.symm hx]
    · simp
  calc
    _ = ∑ i ∈ S, ∑ v ∈ T, ∑ x : A, ∑ y : B, U x y i v :=
      sum_congr rfl fun i _ => sum_congr rfl fun v _ => (hpoint i v).symm
    _ = ∑ i ∈ S, ∑ x : A, ∑ v ∈ T, ∑ y : B, U x y i v :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i ∈ S, ∑ x : A, ∑ y : B, ∑ v ∈ T, U x y i v :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x : A, ∑ i ∈ S, ∑ y : B, ∑ v ∈ T, U x y i v := sum_comm
    _ = ∑ x : A, ∑ y : B, ∑ i ∈ S, ∑ v ∈ T, U x y i v :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro v _
      by_cases h : a i=x ∧ b v=y <;> simp [U, h]
private def actualSquarefullMixedDyadicK3 (σ : Fin 3 → Bool) (D D₀ s : ℕ) [NeZero s]
    (E : Fin 3 → ℕ) (N : Fin 3 → ℝ) (ψ : Fin 3 → 𝓢(ℝ, ℂ))
    (Rbox Qbox Mbox : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (w : ℕ → ℕ → ℕ → ℂ) (γ : ℕ × ℕ × ℕ → ℂ) : ℂ :=
  let A := signedExtractedRankNumerator (σ 0) (σ 1) (σ 2) D₀ E
  let B := ((D*s : ℕ) : ℤ)^3
  ∑ z ∈ Rbox ×ˢ (Qbox ×ˢ Mbox), ∑ v ∈ T,
    removedSquarefullValue (s := s) D ((D₀*E 0 : ℕ) : ℤ)
      ((D₀*E 1 : ℕ) : ℤ) ((D₀*E 2 : ℕ) : ℤ)
      (removedSquarefullMark z.1 z.2.1 z.2.2) (removedSquarefullAxes σ v) *
    ((γ v*(actualMarkedWeight A B w z.1 z.2.1 z.2.2 *
        actualMarkedRankThree A B z.1 z.2.1 z.2.2 (threeAxisFrequencyProduct v))) *
      threeAxisHomogeneousWeight (z.2.1*z.1*(D*s)) ψ N
        (completionSignedFrequency (σ 0) (D₀*E 0*v.1))
        (completionSignedFrequency (σ 1) (D₀*E 1*v.2.1))
        (completionSignedFrequency (σ 2) (D₀*E 2*v.2.2)))
theorem actualSquarefullMixedDyadicK3_split (σ : Fin 3 → Bool) (D D₀ s : ℕ) [NeZero s]
    (E : Fin 3 → ℕ) (N : Fin 3 → ℝ) (ψ : Fin 3 → 𝓢(ℝ, ℂ))
    (Rbox Qbox Mbox : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (w : ℕ → ℕ → ℕ → ℂ) (γ : ℕ × ℕ × ℕ → ℂ) :
    actualSquarefullMixedDyadicK3 σ D D₀ s E N ψ Rbox Qbox Mbox T w γ =
      ∑ j : removedSquarefullTag s, ∑ h : removedSquarefullTag s,
        removedSquarefullValue D ((D₀*E 0 : ℕ) : ℤ)
          ((D₀*E 1 : ℕ) : ℤ) ((D₀*E 2 : ℕ) : ℤ) j h *
          actualExtractedMixedDyadicK3 σ D D₀ s E N ψ Rbox Qbox Mbox T
            (removedSquarefullTaggedWeight j w) (removedSquarefullTaggedAxes h σ γ) := by
  classical
  unfold actualSquarefullMixedDyadicK3
  rw [taggedFiniteProduct_exchange]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro h _
  congr 1
  unfold actualExtractedMixedDyadicK3
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro v _
  by_cases hj : removedSquarefullMark (s := s) z.1 z.2.1 z.2.2 = j <;>
    by_cases hh : removedSquarefullAxes σ v = h <;>
    simp [actualMarkedWeight, removedSquarefullTaggedWeight, removedSquarefullTaggedAxes, hj, hh]
theorem actualSquarefullMixedDyadicK3_norm_le (σ : Fin 3 → Bool) (D D₀ s : ℕ) [NeZero s]
    (E : Fin 3 → ℕ) (N : Fin 3 → ℝ) (ψ : Fin 3 → 𝓢(ℝ, ℂ))
    (Rbox Qbox Mbox : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (w : ℕ → ℕ → ℕ → ℂ) (γ : ℕ × ℕ × ℕ → ℂ)
    (hw : ∀ r ∈ Rbox, ∀ q ∈ Qbox, ∀ m ∈ Mbox, ‖w r q m‖ ≤ 1)
    (hγ : ∀ v ∈ T, ‖γ v‖ ≤ 1) {U : ℝ} (hU : 0 ≤ U)
    (hK : ∀ (w' : ℕ → ℕ → ℕ → ℂ) (γ' : ℕ × ℕ × ℕ → ℂ),
      (∀ r ∈ Rbox, ∀ q ∈ Qbox, ∀ m ∈ Mbox, ‖w' r q m‖ ≤ 1) →
      (∀ v ∈ T, ‖γ' v‖ ≤ 1) →
      ‖actualExtractedMixedDyadicK3 σ D D₀ s E N ψ Rbox Qbox Mbox T w' γ'‖ ≤ U) :
    ‖actualSquarefullMixedDyadicK3 σ D D₀ s E N ψ Rbox Qbox Mbox T w γ‖ ≤
      (s : ℝ)^6*((s : ℝ)^2*U) := by
  have hW (j : removedSquarefullTag s) (r : ℕ) (hr : r ∈ Rbox)
      (q : ℕ) (hq : q ∈ Qbox) (m : ℕ) (hm : m ∈ Mbox) :
      ‖removedSquarefullTaggedWeight j w r q m‖ ≤ 1 := by
    by_cases hj : removedSquarefullMark r q m = j
    · simpa only [removedSquarefullTaggedWeight, if_pos hj] using hw r hr q hq m hm
    · simp [removedSquarefullTaggedWeight, hj]
  have hΓ (j : removedSquarefullTag s) (v : ℕ × ℕ × ℕ) (hv : v ∈ T) :
      ‖removedSquarefullTaggedAxes j σ γ v‖ ≤ 1 := by
    by_cases hj : removedSquarefullAxes σ v = j
    · simpa only [removedSquarefullTaggedAxes, if_pos hj] using hγ v hv
    · simp [removedSquarefullTaggedAxes, hj]
  rw [actualSquarefullMixedDyadicK3_split]
  calc
    _ ≤ _ := (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _j : removedSquarefullTag s, ∑ _h : removedSquarefullTag s, (s : ℝ)^2*U := by
      simp only [norm_mul]
      exact sum_le_sum fun j _ => sum_le_sum fun h _ => mul_le_mul
        (removedSquarefullValue_norm_le D _ _ _ j h)
        (hK (removedSquarefullTaggedWeight j w) (removedSquarefullTaggedAxes h σ γ) (hW j) (hΓ h))
        (norm_nonneg _) (sq_nonneg _)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, removedSquarefullTag, Fintype.card_prod,
        ZMod.card, Nat.cast_mul]
      ring
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualRemovedSquarefree -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
private def removedPrimeZeroFactor (p : ℕ) (F₁ F₂ F₃ : ℤ) : ℂ :=
  let z := threeAxisZeroCount (F₁ : ZMod p) (F₂ : ZMod p) (F₃ : ZMod p)
  (-1 : ℂ)^(3-z)*((p : ℂ)-1)^(z-1)
private def removedSquarefreeFactor (D : ℕ) (F₁ F₂ F₃ : ℤ) : ℂ :=
  ∏ p ∈ D.primeFactors, removedPrimeZeroFactor p F₁ F₂ F₃
private theorem threeAxisTransform_unitModulus (a : (ZMod 1)ˣ) (h₁ h₂ h₃ : ZMod 1) :
    threeAxisTransform a h₁ h₂ h₃ = 1 := by
  letI : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  letI : Unique (ZMod 1)ˣ := ⟨⟨1⟩, fun u => Units.ext (Subsingleton.elim _ _)⟩
  have hzero (h : ZMod 1) : h = 0 := Subsingleton.elim _ _
  rw [hzero h₁, hzero h₂, hzero h₃, threeAxisTransform_all_zero]
  simp [Fintype.card_unique]
private theorem removePrimeFactor_eq_of_zero_pattern {p : ℕ} [Fact p.Prime]
    (a c : (ZMod p)ˣ) (H₁ H₂ H₃ F₁ F₂ F₃ : ℤ)
    (hD : (p : ℤ) ∣ H₁*H₂*H₃)
    (h₁ : (H₁ : ZMod p) = 0 ↔ (F₁ : ZMod p) = 0)
    (h₂ : (H₂ : ZMod p) = 0 ↔ (F₂ : ZMod p) = 0)
    (h₃ : (H₃ : ZMod p) = 0 ↔ (F₃ : ZMod p) = 0) :
    threeAxisTransform a ((c : ZMod p)*(H₁ : ZMod p))
      ((c : ZMod p)*(H₂ : ZMod p)) ((c : ZMod p)*(H₃ : ZMod p)) =
        removedPrimeZeroFactor p F₁ F₂ F₃ := by
  have hzero : (H₁ : ZMod p) = 0 ∨ (H₂ : ZMod p) = 0 ∨ (H₃ : ZMod p) = 0 := by
    simpa only [Int.cast_mul, mul_eq_zero, or_assoc] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd (H₁*H₂*H₃) p).mpr hD
  have hmul (x : ZMod p) : (c : ZMod p)*x = 0 ↔ x = 0 := by
    simp only [mul_eq_zero, c.ne_zero, false_or]
  have hzero' : (c : ZMod p)*(H₁ : ZMod p) = 0 ∨ (c : ZMod p)*(H₂ : ZMod p) = 0 ∨
      (c : ZMod p)*(H₃ : ZMod p) = 0 := by simpa only [hmul] using hzero
  rw [threeAxisTransform_prime_eq_of_zero a _ _ _ hzero']
  simp only [removedPrimeZeroFactor, threeAxisZeroCount, hmul, h₁, h₂, h₃]
private theorem removeSquarefreeFactor_eq_product (S : Finset ℕ) :
    (∀ p ∈ S, p.Prime) → ∀ {d : ℕ} [NeZero d], d = ∏ p ∈ S, p →
      ∀ (a c : (ZMod d)ˣ) (H₁ H₂ H₃ F₁ F₂ F₃ : ℤ),
        (d : ℤ) ∣ H₁*H₂*H₃ →
        (∀ p ∈ S, ((H₁ : ZMod p) = 0 ↔ (F₁ : ZMod p) = 0) ∧
          ((H₂ : ZMod p) = 0 ↔ (F₂ : ZMod p) = 0) ∧
          ((H₃ : ZMod p) = 0 ↔ (F₃ : ZMod p) = 0)) →
        threeAxisTransform a ((c : ZMod d)*(H₁ : ZMod d))
          ((c : ZMod d)*(H₂ : ZMod d)) ((c : ZMod d)*(H₃ : ZMod d)) =
          ∏ p ∈ S, removedPrimeZeroFactor p F₁ F₂ F₃ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro _ d _ hd a c H₁ H₂ H₃ F₁ F₂ F₃ _ _
      simp only [prod_empty] at hd
      subst d
      simp only [threeAxisTransform_unitModulus, prod_empty]
  | @insert p S hpS ih =>
      intro hprime d _ hd a c H₁ H₂ H₃ F₁ F₂ F₃ hD hPat
      rw [prod_insert hpS] at hd
      subst d
      let n := ∏ q ∈ S, q
      have hprime' : ∀ q ∈ S, q.Prime := fun q hq => hprime q (mem_insert_of_mem hq)
      letI : Fact p.Prime := ⟨hprime p (mem_insert_self _ _)⟩
      letI : NeZero n := ⟨(Finset.prod_pos fun q hq => (hprime' q hq).pos).ne'⟩
      have hpn : p.Coprime n := Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes Fact.out (hprime' q hq)).2 (fun he => hpS (he.symm ▸ hq))
      let cL := (completedUnitsCRT hpn c).1*(ZMod.unitOfCoprime n hpn.symm)⁻¹
      let cR := (completedUnitsCRT hpn c).2*(ZMod.unitOfCoprime p hpn)⁻¹
      have hpD : (p : ℤ) ∣ H₁*H₂*H₃ :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (show p ∣ p*n from ⟨n,rfl⟩)) hD
      have hnD : (n : ℤ) ∣ H₁*H₂*H₃ :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (show n ∣ p*n from ⟨p,Nat.mul_comm p n⟩)) hD
      have hpp := hPat p (mem_insert_self _ _)
      have hL := removePrimeFactor_eq_of_zero_pattern (completedUnitsCRT hpn a).1 cL
        H₁ H₂ H₃ F₁ F₂ F₃ hpD hpp.1 hpp.2.1 hpp.2.2
      have hR := ih hprime' (d := n) rfl (completedUnitsCRT hpn a).2 cR
        H₁ H₂ H₃ F₁ F₂ F₃ hnD (fun q hq => hPat q (mem_insert_of_mem hq))
      rw [prod_insert hpS, threeAxisTransform_crt_scaled hpn a c H₁ H₂ H₃]
      exact congrArg₂ (· * ·) hL hR
theorem threeAxisTransform_squarefree_eq_removedFactor {D : ℕ} [NeZero D] (hSf : Squarefree D)
    (a c : (ZMod D)ˣ) (H₁ H₂ H₃ F₁ F₂ F₃ : ℤ)
    (hD : (D : ℤ) ∣ H₁*H₂*H₃)
    (hPat : ∀ p ∈ D.primeFactors, ((H₁ : ZMod p) = 0 ↔ (F₁ : ZMod p) = 0) ∧
      ((H₂ : ZMod p) = 0 ↔ (F₂ : ZMod p) = 0) ∧ ((H₃ : ZMod p) = 0 ↔ (F₃ : ZMod p) = 0)) :
    threeAxisTransform a ((c : ZMod D)*(H₁ : ZMod D))
      ((c : ZMod D)*(H₂ : ZMod D)) ((c : ZMod D)*(H₃ : ZMod D)) =
        removedSquarefreeFactor D F₁ F₂ F₃ :=
  removeSquarefreeFactor_eq_product D.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (Nat.prod_primeFactors_of_squarefree hSf).symm a c H₁ H₂ H₃ F₁ F₂ F₃ hD hPat
private theorem extractedPattern_of_coprime {D p : ℕ} (hp : p ∈ D.primeFactors)
    {F h : ℤ} (hc : h.natAbs.Coprime D) :
    ((F*h : ℤ) : ZMod p) = 0 ↔ (F : ZMod p) = 0 := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  letI : Fact p.Prime := ⟨hp'⟩
  have hpD : p ∣ D := Nat.dvd_of_mem_primeFactors hp
  have hcp : h.natAbs.Coprime p := Nat.Coprime.of_dvd_right hpD hc
  have hh : (h : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ h.natAbs := Int.ofNat_dvd_left.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd h p).mp hz)
    have he : Nat.gcd h.natAbs p = p := Nat.gcd_eq_right hd
    rw [show Nat.gcd h.natAbs p = 1 from hcp, eq_comm] at he
    exact hp'.ne_one he
  simp only [Int.cast_mul, mul_eq_zero, hh, or_false]
theorem firstRemovedCRTKernel_fst_eq_fixed {k D s : ℕ}
    [NeZero D] [NeZero s] [NeZero (D*s)] (hk : k.Coprime (D*s)) (hDs : D.Coprime s)
    (hSf : Squarefree D) (a : (ZMod (k*(D*s)))ˣ) {F₁ F₂ F₃ h₁ h₂ h₃ : ℤ}
    (hc₁ : h₁.natAbs.Coprime D) (hc₂ : h₂.natAbs.Coprime D) (hc₃ : h₃.natAbs.Coprime D)
    (hD : (D : ℤ) ∣ (F₁*h₁)*(F₂*h₂)*(F₃*h₃)) :
    (firstRemovedCRTKernel hk hDs a (F₁*h₁) (F₂*h₂) (F₃*h₃)).1 =
      removedSquarefreeFactor D F₁ F₂ F₃ ∧
    ‖removedSquarefreeFactor D F₁ F₂ F₃‖ ≤
      (Nat.gcd D F₁.natAbs : ℝ)*(Nat.gcd D F₂.natAbs : ℝ)*
        (Nat.gcd D F₃.natAbs : ℝ)/(D : ℝ) := by
  let B := (completedUnitsCRT hk a).2
  let c := (ZMod.unitOfCoprime k hk)⁻¹
  let cD := (completedUnitsCRT hDs c).1*(ZMod.unitOfCoprime s hDs.symm)⁻¹
  have hh := threeAxisTransform_squarefree_eq_removedFactor hSf
    (completedUnitsCRT hDs B).1 cD (F₁*h₁) (F₂*h₂) (F₃*h₃) F₁ F₂ F₃ hD
    (fun _ hp => ⟨extractedPattern_of_coprime hp hc₁, extractedPattern_of_coprime hp hc₂,
      extractedPattern_of_coprime hp hc₃⟩)
  refine ⟨hh, ?_⟩
  have hg (F h : ℤ) (hc : h.natAbs.Coprime D) :
      D.gcd (F*h).natAbs = D.gcd F.natAbs := by
    rw [Int.natAbs_mul]
    simpa only [Nat.gcd_comm, Nat.mul_comm] using hc.gcd_mul_right_cancel_right F.natAbs
  rw [← hh]
  simpa only [hg F₁ h₁ hc₁, hg F₂ h₂ hc₂, hg F₃ h₃ hc₃] using
    threeAxisTransform_squarefree_scaled_norm_le_gcd hSf (completedUnitsCRT hDs B).1
      cD (F₁*h₁) (F₂*h₂) (F₃*h₃) hD
end H1Tail.TypeIII
end
end
/- H1BTypeIIIExtractionAxisBox -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
theorem extractedAxisIntegerSum_le {D D₀ : ℕ} (hs : Squarefree D) (hD : D ≠ 0)
    (S : Finset ℕ) (B : ↥D.primeFactors → ℕ)
    (hS : ∀ E ∈ S, E ≠ 0 ∧ E.primeFactors ⊆ D.primeFactors ∧
      ∀ p : ↥D.primeFactors, E.factorization p.val ≤ B p) :
    (∑ E ∈ S, (Nat.gcd (D₀*E) D : ℝ)/Real.sqrt E) ≤
      ∏ p : ↥D.primeFactors,
        ∑ j ∈ range (B p+1), extractedAxisPrimeWeight (p.val : ℝ) (decide (p.val ∣ D₀)) j := by
  classical
  let f (v : ∀ p : ↥D.primeFactors, Fin (B p+1)) :=
    ∏ p : ↥D.primeFactors, extractedAxisPrimeWeight (p.val : ℝ)
      (decide (p.val ∣ D₀)) (v p).val
  let e : ↥S ↪ (∀ p : ↥D.primeFactors, Fin (B p+1)) :=
    ⟨fun E p => ⟨E.val.factorization p.val, Nat.lt_succ_of_le ((hS E.val E.property).2.2 p)⟩, by
      intro E E' he
      have hE := hS E.val E.property
      have hE' := hS E'.val E'.property
      apply Subtype.ext
      calc
        E.val = ∏ p ∈ D.primeFactors, p^(E.val.factorization p) :=
          (extractedFactorization_prod_eq hE.1 hE.2.1).symm
        _ = ∏ p ∈ D.primeFactors, p^(E'.val.factorization p) := by
          apply prod_congr rfl
          intro p hp
          let j : ↥D.primeFactors := ⟨p,hp⟩
          have hj : E.val.factorization p = E'.val.factorization p :=
            congrArg (fun v : ∀ p : ↥D.primeFactors, Fin (B p+1) => (v j).val) he
          rw [hj]
        _ = E'.val := extractedFactorization_prod_eq hE'.1 hE'.2.1⟩
  have hterm (E : ↥S) : f (e E) = (Nat.gcd (D₀*E.val) D : ℝ)/Real.sqrt E.val := by
    change (∏ p : ↥D.primeFactors,
      extractedAxisPrimeWeight (p.val : ℝ) (decide (p.val ∣ D₀)) (E.val.factorization p.val)) = _
    exact (Finset.prod_coe_sort D.primeFactors (fun p : ℕ =>
      extractedAxisPrimeWeight (p : ℝ) (decide (p ∣ D₀)) (E.val.factorization p))).trans
      (extractedAxisPrimeWeight_prod_eq hs hD
        (hS E.val E.property).1 (hS E.val E.property).2.1)
  calc
    _ = ∑ E : ↥S, (Nat.gcd (D₀*E.val) D : ℝ)/Real.sqrt E.val :=
      (Finset.sum_coe_sort S (fun E => (Nat.gcd (D₀*E) D : ℝ)/Real.sqrt E)).symm
    _ = ∑ E : ↥S, f (e E) := sum_congr rfl fun E _ => (hterm E).symm
    _ = ∑ v ∈ (univ : Finset ↥S).map e, f v := (sum_map (univ : Finset ↥S) e f).symm
    _ ≤ ∑ v : ∀ p : ↥D.primeFactors, Fin (B p+1), f v :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ =>
        prod_nonneg fun p _ => extractedAxisPrimeWeight_nonneg (Nat.cast_nonneg _) _ _)
    _ = ∏ p : ↥D.primeFactors,
        ∑ j : Fin (B p+1), extractedAxisPrimeWeight (p.val : ℝ) (decide (p.val ∣ D₀)) j.val :=
      (Fintype.prod_sum (fun (p : ↥D.primeFactors) (j : Fin (B p+1)) =>
        extractedAxisPrimeWeight (p.val : ℝ) (decide (p.val ∣ D₀)) j.val)).symm
    _ = _ := prod_congr rfl fun p _ => Fin.sum_univ_eq_sum_range _ _
end H1Tail.TypeIII
end
end
/- H1BTypeIIIExtractionIntegerSum -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
private theorem extractedPrimeContribution_prod_eq {D D₀ : ℕ} (hs : Squarefree D)
    (hD : D ≠ 0) (hD₀ : D₀ ≠ 0) (hd : D₀ ∣ D)
    (B₁ B₂ B₃ : ↥D.primeFactors → ℕ) :
    let A (B : ↥D.primeFactors → ℕ) :=
      ∏ p : ↥D.primeFactors, ∑ j ∈ range (B p+1),
        extractedAxisPrimeWeight (p.val : ℝ) (decide (p.val ∣ D₀)) j
    (∏ p : ↥D.primeFactors, extractedPrimeContribution (p.val : ℝ)
      (decide (p.val ∣ D₀)) (B₁ p) (B₂ p) (B₃ p)) =
      (A B₁*A B₂*A B₃)/((D : ℝ)^2*Real.sqrt D*((D₀ : ℝ)*Real.sqrt D₀)) := by
  classical
  have hp : (∏ p : ↥D.primeFactors, (p.val : ℝ)) = (D : ℝ) := by
    rw [Finset.prod_coe_sort, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
  have hroot : (∏ p : ↥D.primeFactors, Real.sqrt p.val) = Real.sqrt D := by
    rw [← Real.sqrt_prod univ (fun _ _ => by positivity), hp]
  have hpow : (∏ p : ↥D.primeFactors, (p.val : ℝ)^2) = (D : ℝ)^2 :=
    (Finset.prod_pow univ 2 (fun p : ↥D.primeFactors => (p.val : ℝ))).trans
      (congrArg (fun x : ℝ => x^2) hp)
  have hflag : (∏ p : ↥D.primeFactors, if decide (p.val ∣ D₀) = true then
      (p.val : ℝ)*Real.sqrt p.val else 1) = (D₀ : ℝ)*Real.sqrt D₀ := by
    simp only [decide_eq_true_eq]
    exact (Finset.prod_coe_sort D.primeFactors (fun p : ℕ =>
      if p ∣ D₀ then (p : ℝ)*Real.sqrt p else 1)).trans (extractedFlagProduct_eq hs hD hD₀ hd)
  simp only [extractedPrimeContribution, prod_div_distrib, prod_mul_distrib, hpow, hroot, hflag]
theorem extractedCofactorIntegerSum_le {D : ℕ} (hs : Squarefree D) (hD : D ≠ 0)
    (S₀ S₁ S₂ S₃ : Finset ℕ) (B₁ B₂ B₃ : ↥D.primeFactors → ℕ)
    (h₀ : ∀ d ∈ S₀, d ≠ 0 ∧ d ∣ D)
    (h₁ : ∀ E ∈ S₁, E ≠ 0 ∧ E.primeFactors ⊆ D.primeFactors ∧
      ∀ p : ↥D.primeFactors, E.factorization p.val ≤ B₁ p)
    (h₂ : ∀ E ∈ S₂, E ≠ 0 ∧ E.primeFactors ⊆ D.primeFactors ∧
      ∀ p : ↥D.primeFactors, E.factorization p.val ≤ B₂ p)
    (h₃ : ∀ E ∈ S₃, E ≠ 0 ∧ E.primeFactors ⊆ D.primeFactors ∧
      ∀ p : ↥D.primeFactors, E.factorization p.val ≤ B₃ p) :
    (∑ d ∈ S₀,
      ((∑ E ∈ S₁, (Nat.gcd (d*E) D : ℝ)/Real.sqrt E) *
        (∑ E ∈ S₂, (Nat.gcd (d*E) D : ℝ)/Real.sqrt E) *
        (∑ E ∈ S₃, (Nat.gcd (d*E) D : ℝ)/Real.sqrt E)) /
      ((D : ℝ)^2*Real.sqrt D*((d : ℝ)*Real.sqrt d))) ≤
        extractedCofactorBoxContribution D B₁ B₂ B₃ := by
  classical
  let W (f : ↥D.primeFactors → Bool) := ∏ p : ↥D.primeFactors,
    extractedPrimeContribution (p.val : ℝ) (f p) (B₁ p) (B₂ p) (B₃ p)
  let e : ↥S₀ ↪ (↥D.primeFactors → Bool) :=
    ⟨fun d p => decide (p.val ∣ d.val), by
      intro d d' he
      obtain ⟨hd, hdiv⟩ := h₀ d.val d.property
      obtain ⟨hd', hdiv'⟩ := h₀ d'.val d'.property
      have hs₀ := Squarefree.squarefree_of_dvd hdiv hs
      have hs₀' := Squarefree.squarefree_of_dvd hdiv' hs
      have hfilt : D.primeFactors.filter (fun p => p ∣ d.val) =
          D.primeFactors.filter (fun p => p ∣ d'.val) := by
        ext p
        by_cases hp : p ∈ D.primeFactors
        · have he' : decide (p ∣ d.val) = decide (p ∣ d'.val) :=
            congrArg (fun f : ↥D.primeFactors → Bool => f ⟨p,hp⟩) he
          have hh : p ∣ d.val ↔ p ∣ d'.val := by
            have hEq := congrArg (fun x : Bool => x = true) he'
            exact Iff.of_eq (by simpa only [decide_eq_true_eq] using hEq)
          simp only [mem_filter, hp, true_and, hh]
        · simp [hp]
      rw [primeFactors_filter_dvd_eq hD hd hdiv,
        primeFactors_filter_dvd_eq hD hd' hdiv'] at hfilt
      apply Subtype.ext
      rw [← Nat.prod_primeFactors_of_squarefree hs₀, ← Nat.prod_primeFactors_of_squarefree hs₀', hfilt]⟩
  let A (S : Finset ℕ) (d : ℕ) := ∑ E ∈ S, (Nat.gcd (d*E) D : ℝ)/Real.sqrt E
  have hA (S : Finset ℕ) (d : ℕ) : 0 ≤ A S d :=
    sum_nonneg fun _ _ => by positivity
  have hrow (d : ↥S₀) :
      (A S₁ d.val*A S₂ d.val*A S₃ d.val)/((D : ℝ)^2*Real.sqrt D*((d.val : ℝ)*Real.sqrt d.val)) ≤
        W (e d) := by
    obtain ⟨hd₀, hd⟩ := h₀ d.val d.property
    change _ ≤ ∏ p : ↥D.primeFactors, extractedPrimeContribution (p.val : ℝ)
      (decide (p.val ∣ d.val)) (B₁ p) (B₂ p) (B₃ p)
    rw [extractedPrimeContribution_prod_eq hs hD hd₀ hd]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have ha := extractedAxisIntegerSum_le (D₀ := d.val) hs hD S₁ B₁ h₁
    have hb := extractedAxisIntegerSum_le (D₀ := d.val) hs hD S₂ B₂ h₂
    have hc := extractedAxisIntegerSum_le (D₀ := d.val) hs hD S₃ B₃ h₃
    exact mul_le_mul (mul_le_mul ha hb (hA _ _) ((hA _ _).trans ha)) hc (hA _ _)
      (mul_nonneg ((hA _ _).trans ha) ((hA _ _).trans hb))
  calc
    _ = ∑ d : ↥S₀,
      (A S₁ d.val*A S₂ d.val*A S₃ d.val)/((D : ℝ)^2*Real.sqrt D*((d.val : ℝ)*Real.sqrt d.val)) :=
      (sum_coe_sort S₀ (fun d =>
        (A S₁ d*A S₂ d*A S₃ d)/((D : ℝ)^2*Real.sqrt D*((d : ℝ)*Real.sqrt d)))).symm
    _ ≤ ∑ d : ↥S₀, W (e d) := sum_le_sum fun d _ => hrow d
    _ = ∑ f ∈ (univ : Finset ↥S₀).map e, W f := (sum_map univ e W).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ =>
      prod_nonneg fun p _ => extractedPrimeContribution_nonneg (Nat.cast_nonneg _)
        (f p) (B₁ p) (B₂ p) (B₃ p))
end H1Tail.TypeIII
end
end
/- H1BTypeIIIExtractionReturn -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
private theorem weighted_extracted_entry_le {D d E₁ E₂ E₃ : ℕ}
    (hD : 0 < D) (hd : 0 < d) (h₁ : 0 < E₁) (h₂ : 0 < E₂) (h₃ : 0 < E₃)
    (z : ℂ) (U : ℝ) (hU : 0 ≤ U)
    (hz : ‖z‖^2 * ((D : ℝ)*(d : ℝ)^3*(E₁ : ℝ)*(E₂ : ℝ)*(E₃ : ℝ)) ≤ U^2) :
    ((Nat.gcd (d*E₁) D : ℝ)*(Nat.gcd (d*E₂) D : ℝ)*(Nat.gcd (d*E₃) D : ℝ))/(D : ℝ)^2 * ‖z‖ ≤
      U * (((Nat.gcd (d*E₁) D : ℝ)/Real.sqrt E₁) *
        ((Nat.gcd (d*E₂) D : ℝ)/Real.sqrt E₂) *
        ((Nat.gcd (d*E₃) D : ℝ)/Real.sqrt E₃)) /
        ((D : ℝ)^2*Real.sqrt D*((d : ℝ)*Real.sqrt d)) := by
  let L := Real.sqrt D*((d : ℝ)*Real.sqrt d)*(Real.sqrt E₁*Real.sqrt E₂*Real.sqrt E₃)
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hdr : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hEr₁ : (0 : ℝ) < (E₁ : ℝ) := Nat.cast_pos.mpr h₁
  have hEr₂ : (0 : ℝ) < (E₂ : ℝ) := Nat.cast_pos.mpr h₂
  have hEr₃ : (0 : ℝ) < (E₃ : ℝ) := Nat.cast_pos.mpr h₃
  have hL : 0 < L := by dsimp only [L]; positivity
  have hL₂ : L^2 = (D : ℝ)*(d : ℝ)^3*(E₁ : ℝ)*(E₂ : ℝ)*(E₃ : ℝ) := by
    simp only [L, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hZ : ‖z‖ ≤ U/L := by
    apply (le_div_iff₀ hL).mpr
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hU
    rw [mul_pow, hL₂]
    exact hz
  calc
    _ ≤ ((Nat.gcd (d*E₁) D : ℝ)*(Nat.gcd (d*E₂) D : ℝ)*(Nat.gcd (d*E₃) D : ℝ))/(D : ℝ)^2 *
        (U/L) := mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = _ := by
      dsimp only [L]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
private theorem extracted_split_sums (S₁ S₂ S₃ : Finset ℕ) (A₁ A₂ A₃ : ℕ → ℝ)
    (U L : ℝ) :
    (∑ E₁ ∈ S₁, ∑ E₂ ∈ S₂, ∑ E₃ ∈ S₃, U*(A₁ E₁*A₂ E₂*A₃ E₃)/L) =
      U*(((∑ E ∈ S₁, A₁ E)*(∑ E ∈ S₂, A₂ E)*(∑ E ∈ S₃, A₃ E))/L) := by
  calc
    _ = (U/L) * (∑ E₁ ∈ S₁, ∑ E₂ ∈ S₂, ∑ E₃ ∈ S₃, A₁ E₁*(A₂ E₂*A₃ E₃)) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro E₁ _
      apply sum_congr rfl
      intro E₂ _
      apply sum_congr rfl
      intro E₃ _
      ring
    _ = _ := by
      have h23 : (∑ E ∈ S₂, A₂ E)*(∑ E ∈ S₃, A₃ E) =
          ∑ E₂ ∈ S₂, ∑ E₃ ∈ S₃, A₂ E₂*A₃ E₃ := by
        rw [sum_mul]
        simp_rw [mul_sum]
      have h123 : (∑ E ∈ S₁, A₁ E)*(∑ E ∈ S₂, A₂ E)*(∑ E ∈ S₃, A₃ E) =
          ∑ E₁ ∈ S₁, ∑ E₂ ∈ S₂, ∑ E₃ ∈ S₃, A₁ E₁*(A₂ E₂*A₃ E₃) := by
        rw [mul_assoc, h23, sum_mul]
        simp_rw [mul_sum]
      rw [h123]
      ring
theorem extractedWeightedK3_return {R : ℕ} (hR : 1 ≤ R)
    (T : Finset ℕ) (hT : ∀ D ∈ T, 0 < D ∧ D ≤ R ∧ Squarefree D)
    (S₀ S₁ S₂ S₃ : ℕ → Finset ℕ) (B₁ B₂ B₃ : ∀ D : ℕ, ↥D.primeFactors → ℕ)
    (h₀ : ∀ D ∈ T, ∀ d ∈ S₀ D, d ≠ 0 ∧ d ∣ D)
    (h₁ : ∀ D ∈ T, ∀ E ∈ S₁ D, E ≠ 0 ∧ E.primeFactors ⊆ D.primeFactors ∧
      ∀ p : ↥D.primeFactors, E.factorization p.val ≤ B₁ D p)
    (h₂ : ∀ D ∈ T, ∀ E ∈ S₂ D, E ≠ 0 ∧ E.primeFactors ⊆ D.primeFactors ∧
      ∀ p : ↥D.primeFactors, E.factorization p.val ≤ B₂ D p)
    (h₃ : ∀ D ∈ T, ∀ E ∈ S₃ D, E ≠ 0 ∧ E.primeFactors ⊆ D.primeFactors ∧
      ∀ p : ↥D.primeFactors, E.factorization p.val ≤ B₃ D p)
    (K₃ : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) (U : ℝ) (hU : 0 ≤ U)
    (hK : ∀ D ∈ T, ∀ d ∈ S₀ D, ∀ E₁ ∈ S₁ D, ∀ E₂ ∈ S₂ D, ∀ E₃ ∈ S₃ D,
      ‖K₃ D d E₁ E₂ E₃‖^2 * ((D : ℝ)*(d : ℝ)^3*(E₁ : ℝ)*(E₂ : ℝ)*(E₃ : ℝ)) ≤ U^2) :
    (∑ D ∈ T, ∑ d ∈ S₀ D, ∑ E₁ ∈ S₁ D, ∑ E₂ ∈ S₂ D, ∑ E₃ ∈ S₃ D,
      ((Nat.gcd (d*E₁) D : ℝ)*(Nat.gcd (d*E₂) D : ℝ)*(Nat.gcd (d*E₃) D : ℝ))/(D : ℝ)^2 *
        ‖K₃ D d E₁ E₂ E₃‖) ≤ U*(1+Real.log R)^250 := by
  let F (D d E : ℕ) := (Nat.gcd (d*E) D : ℝ)/Real.sqrt E
  let Z (D d : ℕ) := (D : ℝ)^2*Real.sqrt D*((d : ℝ)*Real.sqrt d)
  let L (D d : ℕ) :=
    ((∑ E ∈ S₁ D, F D d E)*(∑ E ∈ S₂ D, F D d E)*(∑ E ∈ S₃ D, F D d E))/Z D d
  calc
    _ ≤ ∑ D ∈ T, ∑ d ∈ S₀ D, ∑ E₁ ∈ S₁ D, ∑ E₂ ∈ S₂ D, ∑ E₃ ∈ S₃ D,
        U*(F D d E₁*F D d E₂*F D d E₃)/Z D d := by
      apply sum_le_sum
      intro D hD
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro E₁ hE₁
      apply sum_le_sum
      intro E₂ hE₂
      apply sum_le_sum
      intro E₃ hE₃
      exact weighted_extracted_entry_le (hT D hD).1 (Nat.pos_of_ne_zero (h₀ D hD d hd).1)
        (Nat.pos_of_ne_zero (h₁ D hD E₁ hE₁).1) (Nat.pos_of_ne_zero (h₂ D hD E₂ hE₂).1)
        (Nat.pos_of_ne_zero (h₃ D hD E₃ hE₃).1) (K₃ D d E₁ E₂ E₃) U hU
        (hK D hD d hd E₁ hE₁ E₂ hE₂ E₃ hE₃)
    _ = U*(∑ D ∈ T, ∑ d ∈ S₀ D, L D d) := by
      simp only [mul_sum]
      exact sum_congr rfl fun D _ => sum_congr rfl fun d _ =>
        extracted_split_sums (S₁ D) (S₂ D) (S₃ D) (F D d) (F D d) (F D d) U (Z D d)
    _ ≤ U*(∑ D ∈ T, extractedCofactorBoxContribution D (B₁ D) (B₂ D) (B₃ D)) := by
      apply mul_le_mul_of_nonneg_left _ hU
      exact sum_le_sum fun D hD =>
        extractedCofactorIntegerSum_le (hT D hD).2.2 (hT D hD).1.ne'
          (S₀ D) (S₁ D) (S₂ D) (S₃ D) (B₁ D) (B₂ D) (B₃ D)
          (h₀ D hD) (h₁ D hD) (h₂ D hD) (h₃ D hD)
    _ ≤ _ := mul_le_mul_of_nonneg_left (extractedCofactorBoxContribution_sum_le T hR hT B₁ B₂ B₃) hU
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualDyadicReturn -/
section
noncomputable section
open Finset
open scoped SchwartzMap FourierTransform
namespace H1Tail.TypeIII
private def extractedSignedTriple (σ : Fin 3 → Bool) (v : ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
  (completionSignedFrequency (σ 0) v.1, completionSignedFrequency (σ 1) v.2.1,
    completionSignedFrequency (σ 2) v.2.2)
private def extractedTripleSigns (v : ℤ × ℤ × ℤ) : Fin 3 → Bool :=
  ![decide (v.1 < 0), decide (v.2.1 < 0), decide (v.2.2 < 0)]
private def extractedTripleMagnitude (v : ℤ × ℤ × ℤ) : ℕ × ℕ × ℕ :=
  (v.1.natAbs, v.2.1.natAbs, v.2.2.natAbs)
private theorem completionSignedFrequency_natAbs (h : ℤ) :
    completionSignedFrequency (decide (h<0)) h.natAbs = h := by
  by_cases hh : h < 0
  · simp [completionSignedFrequency, hh, Int.natCast_natAbs, abs_of_neg hh]
  · simp [completionSignedFrequency, hh, Int.natCast_natAbs, abs_of_nonneg (le_of_not_gt hh)]
theorem extractedSignedTriple_recover (v : ℤ × ℤ × ℤ) :
    extractedSignedTriple (extractedTripleSigns v) (extractedTripleMagnitude v) = v := by
  rcases v with ⟨a,b,c⟩
  simp [extractedSignedTriple, extractedTripleSigns, extractedTripleMagnitude,
    completionSignedFrequency_natAbs]
private def extractedSignFrequencyBox (S : Finset (ℤ × ℤ × ℤ)) (σ : Fin 3 → Bool) :
    Finset (ℕ × ℕ × ℕ) :=
  (S.filter (fun v => extractedTripleSigns v = σ)).image extractedTripleMagnitude
theorem extractedSignedFrequency_sum (S : Finset (ℤ × ℤ × ℤ)) (K : ℤ × ℤ × ℤ → ℂ) :
    (∑ v ∈ S, K v) =
      ∑ σ : Fin 3 → Bool, ∑ v ∈ extractedSignFrequencyBox S σ, K (extractedSignedTriple σ v) := by
  classical
  calc
    _ = ∑ σ : Fin 3 → Bool, ∑ v ∈ S.filter (fun v => extractedTripleSigns v = σ), K v := by
      rw [← sum_fiberwise_of_maps_to (fun v (_ : v ∈ S) => mem_univ (extractedTripleSigns v)) K]
    _ = _ := by
      apply sum_congr rfl
      intro σ _
      unfold extractedSignFrequencyBox
      rw [sum_image]
      · apply sum_congr rfl
        intro v hv
        rw [← (mem_filter.mp hv).2, extractedSignedTriple_recover]
      · intro v hv v' hv' he
        have hvσ := (mem_filter.mp hv).2
        have hv'σ := (mem_filter.mp hv').2
        calc
          v = extractedSignedTriple σ (extractedTripleMagnitude v) := by
            rw [← hvσ, extractedSignedTriple_recover]
          _ = extractedSignedTriple σ (extractedTripleMagnitude v') := by rw [he]
          _ = v' := by rw [← hv'σ, extractedSignedTriple_recover]
private def extractedDyadicWindow (T : Finset (ℕ × ℕ × ℕ)) (j : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  T.filter (fun v => Nat.log 2 (threeAxisFrequencyProduct v) = j)
theorem extractedDyadicWindow_bounds {T : Finset (ℕ × ℕ × ℕ)} {j : ℕ} {v : ℕ × ℕ × ℕ}
    (hv : v ∈ extractedDyadicWindow T j) (hpos : 0 < threeAxisFrequencyProduct v) :
    (2 : ℝ)^j ≤ (threeAxisFrequencyProduct v : ℝ) ∧
      (threeAxisFrequencyProduct v : ℝ) ≤ 2*(2 : ℝ)^j := by
  have hj := (mem_filter.mp hv).2
  have hlo := Nat.pow_log_le_self 2 hpos.ne'
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (threeAxisFrequencyProduct v)
  rw [hj] at hlo hhi
  constructor
  · exact_mod_cast hlo
  · calc
      _ ≤ (2 : ℝ)^(j+1) := by exact_mod_cast hhi.le
      _ = _ := pow_succ' _ _
private theorem extractedDyadicWindow_sum_aux {I : Type*} (S : Finset I)
    (T : Finset (ℕ × ℕ × ℕ)) (K : I → ℕ × ℕ × ℕ → ℂ) (N : ℕ)
    (hprod : ∀ v ∈ T, threeAxisFrequencyProduct v ≤ N) :
    (∑ i ∈ S, ∑ v ∈ T, K i v) =
      ∑ j ∈ range (Nat.log 2 N+1), ∑ i ∈ S, ∑ v ∈ extractedDyadicWindow T j, K i v := by
  have hgood (v : ℕ × ℕ × ℕ) (hv : v ∈ T) :
      Nat.log 2 (threeAxisFrequencyProduct v) ∈ range (Nat.log 2 N+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hprod v hv)))
  calc
    _ = ∑ i ∈ S, ∑ j ∈ range (Nat.log 2 N+1), ∑ v ∈ extractedDyadicWindow T j, K i v := by
      apply sum_congr rfl
      intro i _
      unfold extractedDyadicWindow
      rw [← sum_fiberwise_of_maps_to hgood (K i)]
    _ = _ := sum_comm
theorem actualSquarefullMixedDyadicK3_sum_windows (σ : Fin 3 → Bool) (D D₀ s : ℕ) [NeZero s]
    (E : Fin 3 → ℕ) (N : Fin 3 → ℝ) (ψ : Fin 3 → 𝓢(ℝ, ℂ))
    (Rbox Qbox Mbox : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (w : ℕ → ℕ → ℕ → ℂ) (γ : ℕ × ℕ × ℕ → ℂ) (B : ℕ)
    (hT : ∀ v ∈ T, threeAxisFrequencyProduct v ≤ B) :
    actualSquarefullMixedDyadicK3 σ D D₀ s E N ψ Rbox Qbox Mbox T w γ =
      ∑ j ∈ range (Nat.log 2 B+1),
        actualSquarefullMixedDyadicK3 σ D D₀ s E N ψ Rbox Qbox Mbox (extractedDyadicWindow T j) w γ := by
  unfold actualSquarefullMixedDyadicK3
  exact extractedDyadicWindow_sum_aux _ _ _ B hT
theorem extractedDyadicWindow_count_le {x : ℝ} (hx : 1 ≤ x) {Q : ℕ}
    (hQ : 0 < Q) (hQx : (Q : ℝ) ≤ x) :
    ((Nat.log 2 (Q^3)+1 : ℕ) : ℝ) ≤ 1+3*Real.log x/Real.log 2 := by
  have hlog : Real.log (Q : ℝ) ≤ Real.log x := Real.log_le_log (Nat.cast_pos.mpr hQ) hQx
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbase := Real.natLog_le_logb (Q^3) 2
  simp only [Real.logb, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hbase
  rw [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ 3*Real.log (Q : ℝ)/Real.log 2 + 1 := add_le_add hbase (le_refl (1 : ℝ))
    _ ≤ 3*Real.log x/Real.log 2 + 1 := add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) hl.le)
      (le_refl (1 : ℝ))
    _ = _ := by ring
private def actualSquarefullSignedK3 (D D₀ s : ℕ) [NeZero s]
    (E : Fin 3 → ℕ) (N : Fin 3 → ℝ) (ψ : Fin 3 → 𝓢(ℝ, ℂ))
    (Rbox Qbox Mbox : Finset ℕ) (T : (Fin 3 → Bool) → Finset (ℕ × ℕ × ℕ))
    (w : ℕ → ℕ → ℕ → ℂ) (γ : (Fin 3 → Bool) → ℕ × ℕ × ℕ → ℂ) : ℂ :=
  ∑ σ : Fin 3 → Bool, actualSquarefullMixedDyadicK3 σ D D₀ s E N ψ Rbox Qbox Mbox (T σ) w (γ σ)
theorem actualSquarefullSignedK3_norm_le_of_windows (D D₀ s : ℕ) [NeZero s]
    (E : Fin 3 → ℕ) (N : Fin 3 → ℝ) (ψ : Fin 3 → 𝓢(ℝ, ℂ))
    (Rbox Qbox Mbox : Finset ℕ) (T : (Fin 3 → Bool) → Finset (ℕ × ℕ × ℕ))
    (w : ℕ → ℕ → ℕ → ℂ) (γ : (Fin 3 → Bool) → ℕ × ℕ × ℕ → ℂ) (B : ℕ)
    (hT : ∀ σ v, v ∈ T σ → threeAxisFrequencyProduct v ≤ B)
    {U : ℝ} (hK : ∀ σ (j : ℕ),
      ‖actualSquarefullMixedDyadicK3 σ D D₀ s E N ψ Rbox Qbox Mbox
        (extractedDyadicWindow (T σ) j) w (γ σ)‖ ≤ U) :
    ‖actualSquarefullSignedK3 D D₀ s E N ψ Rbox Qbox Mbox T w γ‖ ≤
      8*((Nat.log 2 B+1 : ℕ) : ℝ)*U := by
  unfold actualSquarefullSignedK3
  simp_rw [fun σ => actualSquarefullMixedDyadicK3_sum_windows σ D D₀ s E N ψ
    Rbox Qbox Mbox (T σ) w (γ σ) B (hT σ)]
  calc
    _ ≤ _ := (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _σ : Fin 3 → Bool, ∑ _j ∈ range (Nat.log 2 B+1), U :=
      sum_le_sum fun σ _ => sum_le_sum fun j _ => hK σ j
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_univ, card_range, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
      norm_num <;> ring
section
theorem actualSquarefullSignedK3_power_bound (hJoint : CompletionData) {κ : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {x t d μ : ℝ} (hx : 1 ≤ x) (ht : 1/3 ≤ t) (ht' : t ≤ 2/5)
      (hd : d ≤ (2-t)/3-κ-t) (hμ : μ ≤ κ+κ/100)
      (Q R M D D₀ s : ℕ) [NeZero s] (hQ : 1 ≤ Q) (hM : 1 ≤ M)
      (hD : 0 < D) (hDR : D ≤ R) (hD₀ : 0 < D₀)
      (hQlo : x^(t-κ/2) ≤ (Q : ℝ)) (hQx : (Q : ℝ) ≤ x^t)
      (hRx : (R : ℝ) ≤ x^d) (hMx : (M : ℝ) ≤ x^μ) (hsx : (s : ℝ) ≤ x^(κ/1000))
      (N : Fin 3 → ℝ) (E L : Fin 3 → ℕ) (ψ : Fin 3 → 𝓢(ℝ, ℂ))
      (hN : ∀ i, 0 < N i) (hE : ∀ i, 0 < E i)
      (hL : ∀ i, (L i : ℝ)*N i ≤ x^(κ/1000)*(Q : ℝ)*R*s) (hLQ : ∀ i, L i ≤ Q)
      (hvolume : x ≤ x^(κ/1000)*(M : ℝ)*N 0*N 1*N 2)
      (Rbox Qbox Mbox : Finset ℕ)
      (hr : ∀ r ∈ Rbox, 0 < r ∧ D*r ≤ R ∧ Squarefree r)
      (hq : ∀ q ∈ Qbox, q.Prime ∧ q ≤ Q ∧ (Q : ℝ)/2 ≤ (q : ℝ))
      (hm : ∀ m ∈ Mbox, 0 < m ∧ m ≤ M)
      (w : ℕ → ℕ → ℕ → ℂ)
      (hw : ∀ r ∈ Rbox, ∀ q ∈ Qbox, ∀ m ∈ Mbox, ‖w r q m‖ ≤ 1)
      (T : (Fin 3 → Bool) → Finset (ℕ × ℕ × ℕ))
      (γ : (Fin 3 → Bool) → ℕ × ℕ × ℕ → ℂ) (hγ : ∀ σ v, v ∈ T σ → ‖γ σ v‖ ≤ 1)
      (haxes : ∀ σ v, v ∈ T σ → v.1 ∈ Ioc 0 (L 0/(D₀*E 0)) ∧
        v.2.1 ∈ Ioc 0 (L 1/(D₀*E 1)) ∧ v.2.2 ∈ Ioc 0 (L 2/(D₀*E 2))),
    let Z := (D : ℝ)*(D₀ : ℝ)^3*((E 0 : ℝ)*E 1*E 2)
    let B := C*x^(-κ/4)*(Q : ℝ)^4*(R : ℝ)^4*(M : ℝ)^2*(s : ℝ)^3
    let F := (completionAbelSeminorm (𝓕 (ψ 0)) *
        (completionAbelSeminorm (𝓕 (ψ 1))*completionAbelSeminorm (𝓕 (ψ 2)))) *
        (2+Real.log x)^3
    let U := 8*(1+3*Real.log x/Real.log 2)*(s : ℝ)^6*((s : ℝ)^2*(Real.sqrt B*F))
    ‖actualSquarefullSignedK3 D D₀ s E N ψ Rbox Qbox Mbox T w γ‖^2*Z ≤ U^2 := by
  obtain ⟨C,hC,hPower⟩ := actualExtractedMixedDyadicK3_power_bound hJoint hκ hκmax
  refine ⟨C,hC,?_⟩
  intro x t d μ hx ht ht' hd hμ Q R M D D₀ s _ hQ hM hD hDR hD₀
    hQlo hQx hRx hMx hsx N E L ψ hN hE hL hLQ hvolume Rbox Qbox Mbox hr hq hm w hw T γ hγ haxes
  let Z := (D : ℝ)*(D₀ : ℝ)^3*((E 0 : ℝ)*E 1*E 2)
  let B := C*x^(-κ/4)*(Q : ℝ)^4*(R : ℝ)^4*(M : ℝ)^2*(s : ℝ)^3
  let F := (completionAbelSeminorm (𝓕 (ψ 0)) *
      (completionAbelSeminorm (𝓕 (ψ 1))*completionAbelSeminorm (𝓕 (ψ 2)))) *
      (2+Real.log x)^3
  let A := Real.sqrt B*F
  let U := 8*(1+3*Real.log x/Real.log 2)*(s : ℝ)^6*((s : ℝ)^2*A)
  let S := actualSquarefullSignedK3 D D₀ s E N ψ Rbox Qbox Mbox T w γ
  change ‖S‖^2*Z ≤ U^2
  have hA : 0 ≤ A := by
    have hseminorm (i : Fin 3) := (completionAbelSeminorm_pos (𝓕 (ψ i))).le
    dsimp only [A,F]
    apply mul_nonneg (Real.sqrt_nonneg _)
    exact mul_nonneg (mul_nonneg (hseminorm 0) (mul_nonneg (hseminorm 1) (hseminorm 2)))
      (pow_nonneg (by linarith [Real.log_nonneg hx]) _)
  have hZ : 0 < Z := by
    have hE' (i : Fin 3) : 0 < (E i : ℝ) := Nat.cast_pos.mpr (hE i)
    exact mul_pos (mul_pos (Nat.cast_pos.mpr hD) (pow_pos (Nat.cast_pos.mpr hD₀) _))
      (mul_pos (mul_pos (hE' 0) (hE' 1)) (hE' 2))
  have hSQ := Real.sqrt_pos.mpr hZ
  have hAdiv : 0 ≤ A/Real.sqrt Z := div_nonneg hA hSQ.le
  have hProdPos (σ : Fin 3 → Bool) (v : ℕ × ℕ × ℕ) (hv : v ∈ T σ) :
      0 < threeAxisFrequencyProduct v :=
    Nat.mul_pos (Nat.mul_pos (mem_Ioc.mp (haxes σ v hv).1).1 (mem_Ioc.mp (haxes σ v hv).2.1).1)
      (mem_Ioc.mp (haxes σ v hv).2.2).1
  have hProdMax (σ : Fin 3 → Bool) (v : ℕ × ℕ × ℕ) (hv : v ∈ T σ) :
      threeAxisFrequencyProduct v ≤ Q^3 := by
    have hcut (i : Fin 3) : L i/(D₀*E i) ≤ Q := (Nat.div_le_self _ _).trans (hLQ i)
    have h := haxes σ v hv
    rw [threeAxisFrequencyProduct, pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul ((mem_Ioc.mp h.1).2.trans (hcut 0))
      ((mem_Ioc.mp h.2.1).2.trans (hcut 1))) ((mem_Ioc.mp h.2.2).2.trans (hcut 2))
  have hWin (σ : Fin 3 → Bool) (j : ℕ) :
      ‖actualSquarefullMixedDyadicK3 σ D D₀ s E N ψ Rbox Qbox Mbox
          (extractedDyadicWindow (T σ) j) w (γ σ)‖ ≤
        (s : ℝ)^6*((s : ℝ)^2*(A/Real.sqrt Z)) := by
    let T' := extractedDyadicWindow (T σ) j
    have hsub : T' ⊆ T σ := filter_subset _ _
    have hH : (1 : ℝ) ≤ (2 : ℝ)^j := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero j (by decide : (2 : ℕ) ≠ 0)))
    have hwind (v : ℕ × ℕ × ℕ) (hv : v ∈ T') :
        (2 : ℝ)^j ≤ (threeAxisFrequencyProduct v : ℝ) ∧
          (threeAxisFrequencyProduct v : ℝ) ≤ 2*(2 : ℝ)^j :=
      extractedDyadicWindow_bounds hv (hProdPos σ v (hsub hv))
    apply actualSquarefullMixedDyadicK3_norm_le σ D D₀ s E N ψ Rbox Qbox Mbox T' w (γ σ)
      hw (fun v hv => hγ σ v (hsub hv)) hAdiv
    intro w' γ' hw' hγ'
    have hp := hPower hx ht ht' hd hμ Q R M D D₀ s hQ hM hD hDR hD₀ (NeZero.pos s)
      hQlo hQx hRx hMx hsx N E L ψ hN hE hL hLQ hvolume Rbox Qbox Mbox hr hq hm w' hw'
      σ T' γ' hγ' hH hwind (fun v hv => haxes σ v (hsub hv))
    change ‖actualExtractedMixedDyadicK3 σ D D₀ s E N ψ Rbox Qbox Mbox T' w' γ'‖^2*Z ≤ A^2 at hp
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hAdiv
    rw [div_pow, Real.sq_sqrt hZ.le]
    exact (le_div_iff₀ hZ).mpr hp
  have hQx' : (Q : ℝ) ≤ x := hQx.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (show t ≤ (1 : ℝ) by linarith))
  have hCount := extractedDyadicWindow_count_le hx (Nat.zero_lt_one.trans_le hQ) hQx'
  have hnorm : ‖S‖ ≤ U/Real.sqrt Z := calc
    _ ≤ 8*((Nat.log 2 (Q^3)+1 : ℕ) : ℝ)*((s : ℝ)^6*((s : ℝ)^2*(A/Real.sqrt Z))) :=
      actualSquarefullSignedK3_norm_le_of_windows D D₀ s E N ψ Rbox Qbox Mbox T w γ (Q^3)
        hProdMax hWin
    _ ≤ 8*(1+3*Real.log x/Real.log 2)*((s : ℝ)^6*((s : ℝ)^2*(A/Real.sqrt Z))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCount (by norm_num)) (by positivity)
    _ = _ := by dsimp only [U]; simp only [div_eq_mul_inv]; ring
  calc
    _ ≤ (U/Real.sqrt Z)^2*Z :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm _) hZ.le
    _ = _ := by rw [div_pow, Real.sq_sqrt hZ.le, div_mul_cancel₀ _ hZ.ne']
end
section
theorem removedSquarefreeFactor_norm_le_gcd (hJoint : CompletionData) {D : ℕ} [NeZero D] (hSf : Squarefree D)
    (F₁ F₂ F₃ : ℕ) (hD : D ∣ F₁*F₂*F₃) :
    ‖removedSquarefreeFactor D (F₁ : ℤ) (F₂ : ℤ) (F₃ : ℤ)‖ ≤
      (Nat.gcd F₁ D : ℝ)*(Nat.gcd F₂ D : ℝ)*(Nat.gcd F₃ D : ℝ)/(D : ℝ) :=
  hJoint.euler D inferInstance hSf F₁ F₂ F₃ hD
end
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualCompletedCongruence -/
section
noncomputable section
open Finset
open scoped SchwartzMap FourierTransform
namespace H1Tail.TypeIII
private def actualMarkedTypeIIICompletedCongruence (s : ℕ) (Qbox Rbox Mbox : Finset ℕ)
    (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ) (L : Fin 3 → ℕ)
    (c : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ Qbox, ∑ r ∈ Rbox, ∑ m ∈ Mbox, c q r m *
    if h : 0 < (q*r)*s ∧ Nat.Coprime 2 ((q*r)*s) ∧ m.Coprime ((q*r)*s) then
      letI : NeZero ((q*r)*s) := ⟨h.1.ne'⟩
      threeAxisHomogeneousCongruence (markedThreeAxisResidue h.2.1 h.2.2) ψ N L
    else 0
private def actualMarkedCompletedCongruencePoint (s q r m : ℕ)
    (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ) (v : actualSignedFrequencyTriple) : ℂ :=
  let w := (q*r)*s
  if h : 0 < w ∧ Nat.Coprime 2 w ∧ m.Coprime w then
    letI : NeZero w := ⟨h.1.ne'⟩
    threeAxisFirstPoissonPrefix w N *
      (threeAxisHomogeneousWeight w ψ N v.1 v.2.1 v.2.2 *
        threeAxisTransform (markedThreeAxisResidue h.2.1 h.2.2)
          (v.1 : ZMod w) (v.2.1 : ZMod w) (v.2.2 : ZMod w))
  else 0
theorem actualMarkedTypeIIICompletedCongruence_sum_points (s : ℕ) (Qbox Rbox Mbox : Finset ℕ)
    (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ) (L : Fin 3 → ℕ)
    (c : ℕ → ℕ → ℕ → ℂ) :
    actualMarkedTypeIIICompletedCongruence s Qbox Rbox Mbox ψ N L c =
      ∑ q ∈ Qbox, ∑ r ∈ Rbox, ∑ m ∈ Mbox, ∑ v ∈ actualFirstFrequencyTripleBox L,
        c q r m * actualMarkedCompletedCongruencePoint s q r m ψ N v := by
  unfold actualMarkedTypeIIICompletedCongruence
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro m _
  by_cases h : 0 < (q*r)*s ∧ Nat.Coprime 2 ((q*r)*s) ∧ m.Coprime ((q*r)*s)
  · simp only [dif_pos h, threeAxisHomogeneousCongruence, actualFirstFrequencyTripleBox,
      sum_product, actualMarkedCompletedCongruencePoint, mul_sum]
  · simp only [dif_neg h, actualMarkedCompletedCongruencePoint, mul_zero, sum_const_zero]
private def actualCongruenceAxisPowers (a : FirstFrequencyExtractionLabel) : Fin 3 → ℕ :=
  ![a.E₁,a.E₂,a.E₃]
private def actualMarkedCompletedRankWeight (Q R s : ℕ) (a : FirstFrequencyExtractionLabel)
    (c : ℕ → ℕ → ℕ → ℂ) (r' q m : ℕ) : ℂ :=
  if 0 < (q*(a.D*r'))*s ∧ Nat.Coprime 2 ((q*(a.D*r'))*s) ∧ m.Coprime ((q*(a.D*r'))*s) then
    ((actualFirstPoissonRankBoxWeight Q R q r' a.D s/16 : ℝ) : ℂ)*c q (a.D*r') m
  else 0
private theorem actualMarkedCompletedRankWeight_norm_le {Q R s : ℕ} {a : FirstFrequencyExtractionLabel}
    {c : ℕ → ℕ → ℕ → ℂ} {r' q m : ℕ}
    (hq : 0 < q) (hr' : 0 < r') (hD : 0 < a.D) (hs : 0 < s)
    (hqbox : (Q : ℝ)/2 ≤ (q : ℝ)) (hrbox : (R : ℝ)/2 ≤ ((a.D*r' : ℕ) : ℝ))
    (hw : ‖c q (a.D*r') m‖ ≤ 1) :
    ‖actualMarkedCompletedRankWeight Q R s a c r' q m‖ ≤ 1 := by
  have hr : (R : ℝ)/2 ≤ (r' : ℝ)*a.D := by simpa only [Nat.cast_mul,mul_comm] using hrbox
  have hB := actualFirstPoissonRankBoxWeight_le hq hr' hD hs hqbox hr
  have hB' : 0 ≤ actualFirstPoissonRankBoxWeight Q R q r' a.D s := by
    unfold actualFirstPoissonRankBoxWeight
    exact sq_nonneg _
  have hdiv : actualFirstPoissonRankBoxWeight Q R q r' a.D s/16 ≤ 1 := by linarith
  unfold actualMarkedCompletedRankWeight
  split_ifs
  · rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
    simpa only [one_mul] using mul_le_mul hdiv hw (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  · simp
private def actualCompletedUnit_of_signedAbs {k : ℕ} {h : ℤ} (hc : h.natAbs.Coprime k) :
    CompletionIntegerUnit k h := by
  let u := ZMod.unitOfCoprime h.natAbs hc
  by_cases hh : 0 ≤ h
  · refine ⟨u, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hh]
  · refine ⟨-u, ?_⟩
    rw [Units.val_neg, ZMod.coe_unitOfCoprime, ← Int.cast_natCast, Int.natCast_natAbs,
      abs_of_neg (lt_of_not_ge hh), Int.cast_neg, neg_neg]
private theorem actualCompletedCoprime_primeSupport {q D E : ℕ}
    (hE : E ≠ 0) (hSupport : E.primeFactors ⊆ D.primeFactors) (hD : q.Coprime D) :
    q.Coprime E := by
  rw [← extractedFactorization_prod_eq hE hSupport]
  exact Nat.Coprime.prod_right fun p hp =>
    (Nat.Coprime.of_dvd_right (Nat.dvd_of_mem_primeFactors hp) hD).pow_right _
private theorem actualCompleted_transform_transport {w W : ℕ} (h : w = W)
    [NeZero w] [NeZero W] {m : ℕ}
    (h₂ : Nat.Coprime 2 w) (hm : m.Coprime w) (h₂' : Nat.Coprime 2 W) (hm' : m.Coprime W)
    (h₀ h₁ h₂'' : ℤ) :
    threeAxisTransform (markedThreeAxisResidue h₂ hm) (h₀ : ZMod w) (h₁ : ZMod w) (h₂'' : ZMod w) =
      threeAxisTransform (markedThreeAxisResidue h₂' hm') (h₀ : ZMod W) (h₁ : ZMod W) (h₂'' : ZMod W) := by
  subst W
  rfl
private theorem actualCompletedSignedMagnitude (negative : Bool) (n : ℕ) :
    (completionSignedFrequency negative n).natAbs = n := by
  cases negative <;> simp [completionSignedFrequency]
private theorem actualCompletedSigned_mul (negative : Bool) (a n : ℕ) :
    completionSignedFrequency negative a*(n : ℤ) =
      (a : ℤ)*completionSignedFrequency negative n := by
  cases negative <;> simp [completionSignedFrequency, neg_mul, mul_neg]
private theorem actualCompletedSquarefull_swapMarks {s : ℕ} [NeZero s] (D r q m : ℕ)
    (F₁ F₂ F₃ : ℤ) (v : removedSquarefullTag s) :
    removedSquarefullValue D F₁ F₂ F₃ (removedSquarefullMark r q m) v =
      removedSquarefullValue D F₁ F₂ F₃ (removedSquarefullMark q r m) v := by
  let f (u : ZMod s) : ℂ := if h : IsUnit ((-2 : ZMod s)*(m : ZMod s)⁻¹) then
    let c := (u*(D : ZMod s))⁻¹
    threeAxisTransform h.unit (c*(F₁ : ZMod s)*v.1)
      (c*(F₂ : ZMod s)*v.2.1) (c*(F₃ : ZMod s)*v.2.2)
    else 0
  change f ((q : ZMod s)*(r : ZMod s)) = f ((r : ZMod s)*(q : ZMod s))
  rw [mul_comm (q : ZMod s) (r : ZMod s)]
private theorem mem_extractedSignFrequencyBox_restore {S : Finset (ℤ × ℤ × ℤ)}
    {σ : Fin 3 → Bool} {v : ℕ × ℕ × ℕ} (hv : v ∈ extractedSignFrequencyBox S σ) :
    extractedSignedTriple σ v ∈ S := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  obtain ⟨hSz,hσ⟩ := mem_filter.mp hz
  rwa [← hσ, extractedSignedTriple_recover]
private theorem actualCompletedSigned_rescale (negative : Bool) (a n : ℕ) :
    (a : ℤ)*completionSignedFrequency negative n = completionSignedFrequency negative (a*n) := by
  cases negative <;> simp [completionSignedFrequency, Nat.cast_mul, mul_neg]
private def actualCompletedExtractionScale (Q R s : ℕ) (N : Fin 3 → ℝ) : ℂ :=
  threeAxisFirstPoissonPrefix (Q*R*s) N*(16*(Q : ℂ)*R)
private theorem actualMarkedCompletedCongruencePoint_refactor
    {Q R s q r' m : ℕ} [NeZero s] {a : FirstFrequencyExtractionLabel}
    (L : Fin 3 → ℕ) (hQ : 0 < Q) (hR : 0 < R)
    (hq : q.Prime) (hqr : q.Coprime (a.D*r')) (hqs : q.Coprime s) (hrs : (a.D*r').Coprime s)
    (hsq : Squarefree (a.D*r')) (ha : a ∈ actualExtractionLabelBox R L) (hr' : 0 < r')
    (hL : ∀ i, L i < q)
    (σ : Fin 3 → Bool) (v : ℕ × ℕ × ℕ)
    (hv : extractedSignedTriple σ v ∈ actualExtractedSignedTripleBox L a)
    (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ) (c : ℕ → ℕ → ℕ → ℂ) :
    let E := actualCongruenceAxisPowers a
    let A := signedExtractedRankNumerator (σ 0) (σ 1) (σ 2) a.D₀ E
    let B := ((a.D*s : ℕ) : ℤ)^3
    let F₀ := ((a.D₀*a.E₁ : ℕ) : ℤ)
    let F₁ := ((a.D₀*a.E₂ : ℕ) : ℤ)
    let F₂ := ((a.D₀*a.E₃ : ℕ) : ℤ)
    (if r'.Coprime (actualExtractedMagnitudeProduct (extractedSignedTriple σ v)) then
      c q (a.D*r') m * actualMarkedCompletedCongruencePoint s q (a.D*r') m ψ N
        (a.reconstruct (extractedSignedTriple σ v))
      else 0) =
      actualCompletedExtractionScale Q R s N *
        ((removedSquarefreeFactor a.D F₀ F₁ F₂/(a.D : ℂ)) *
          (removedSquarefullValue a.D F₀ F₁ F₂ (removedSquarefullMark (s := s) r' q m)
              (removedSquarefullAxes σ v) *
            ((actualMarkedWeight A B (actualMarkedCompletedRankWeight Q R s a c) r' q m *
              actualMarkedRankThree A B r' q m (threeAxisFrequencyProduct v)) *
              threeAxisHomogeneousWeight (q*r'*(a.D*s)) ψ N
                (completionSignedFrequency (σ 0) (a.D₀*a.E₁*v.1))
                (completionSignedFrequency (σ 1) (a.D₀*a.E₂*v.2.1))
                (completionSignedFrequency (σ 2) (a.D₀*a.E₃*v.2.2))))) := by
  let E := actualCongruenceAxisPowers a
  let A := signedExtractedRankNumerator (σ 0) (σ 1) (σ 2) a.D₀ E
  let B := ((a.D*s : ℕ) : ℤ)^3
  let F₀ : ℤ := ((a.D₀*a.E₁ : ℕ) : ℤ)
  let F₁ : ℤ := ((a.D₀*a.E₂ : ℕ) : ℤ)
  let F₂ : ℤ := ((a.D₀*a.E₃ : ℕ) : ℤ)
  let b₀ := completionSignedFrequency (σ 0) v.1
  let b₁ := completionSignedFrequency (σ 1) v.2.1
  let b₂ := completionSignedFrequency (σ 2) v.2.2
  let Old := (q*(a.D*r'))*s
  let k := r'*q
  let W := k*(a.D*s)
  let W' := q*r'*(a.D*s)
  let w := actualMarkedCompletedRankWeight Q R s a c
  have hmag : actualExtractedMagnitudeProduct (extractedSignedTriple σ v) =
      threeAxisFrequencyProduct v := by
    simp only [actualExtractedMagnitudeProduct, extractedSignedTriple,
      actualCompletedSignedMagnitude, threeAxisFrequencyProduct]
  simp only [hmag]
  by_cases hres : r'.Coprime (threeAxisFrequencyProduct v)
  · simp only [if_pos hres]
    by_cases hOld : 0 < Old ∧ Nat.Coprime 2 Old ∧ m.Coprime Old
    · have hOldW : Old = W := by dsimp only [Old,W,k]; ac_rfl
      have hOldW' : Old = W' := by dsimp only [Old,W']; ac_rfl
      obtain ⟨haD,had,ha₀,ha₁,ha₂,havalid⟩ := (mem_actualExtractionLabelBox_iff R L a).mp ha
      obtain ⟨hdD,hs₀,hs₁,hs₂,hDprod,_⟩ := havalid
      have hD : 0 < a.D := (mem_Ioc.mp haD).1
      have hDs : a.D.Coprime s := Nat.Coprime.of_dvd_left ⟨r',rfl⟩ hrs
      have hDsf : Squarefree a.D := (Nat.squarefree_mul_iff.mp hsq).2.1
      have hqD : q.Coprime a.D := Nat.Coprime.of_dvd_right ⟨r',rfl⟩ hqr
      have hqr' : q.Coprime r' := Nat.Coprime.of_dvd_right ⟨a.D,Nat.mul_comm _ _⟩ hqr
      have hDr' : a.D.Coprime r' := Nat.coprime_of_squarefree_mul hsq
      have hr's : r'.Coprime s := Nat.Coprime.of_dvd_left ⟨a.D,Nat.mul_comm _ _⟩ hrs
      have hkD : k.Coprime a.D := hDr'.symm.mul_left hqD
      have hks : k.Coprime s := hr's.mul_left hqs
      have hk : k.Coprime (a.D*s) := hkD.mul_right hks
      have hkpos : 0 < k := Nat.mul_pos hr' hq.pos
      have hDspos : 0 < a.D*s := Nat.mul_pos hD (NeZero.pos s)
      letI : NeZero Old := ⟨hOld.1.ne'⟩
      letI : NeZero a.D := ⟨hD.ne'⟩
      letI : NeZero (a.D*s) := ⟨hDspos.ne'⟩
      letI : NeZero k := ⟨hkpos.ne'⟩
      letI : NeZero W := ⟨(Nat.mul_pos hkpos hDspos).ne'⟩
      have h₂W : Nat.Coprime 2 W := hOldW ▸ hOld.2.1
      have hmW : m.Coprime W := hOldW ▸ hOld.2.2
      have h₂k : Nat.Coprime 2 k := Nat.Coprime.of_dvd_right ⟨a.D*s,rfl⟩ h₂W
      have hmk : m.Coprime k := Nat.Coprime.of_dvd_right ⟨a.D*s,rfl⟩ hmW
      have hd : k.Coprime a.D₀ := Nat.Coprime.of_dvd_right hdD hkD
      have hf₀ : F₀.natAbs.Coprime k := by
        simpa only [F₀,Int.natAbs_natCast] using
          (hd.mul_right (actualCompletedCoprime_primeSupport (mem_Ioc.mp ha₀).1.ne' hs₀ hkD)).symm
      have hf₁ : F₁.natAbs.Coprime k := by
        simpa only [F₁,Int.natAbs_natCast] using
          (hd.mul_right (actualCompletedCoprime_primeSupport (mem_Ioc.mp ha₁).1.ne' hs₁ hkD)).symm
      have hf₂ : F₂.natAbs.Coprime k := by
        simpa only [F₂,Int.natAbs_natCast] using
          (hd.mul_right (actualCompletedCoprime_primeSupport (mem_Ioc.mp ha₂).1.ne' hs₂ hkD)).symm
      have hV₀ := mem_filter.mp (mem_product.mp hv).1
      have hV₁ := mem_filter.mp (mem_product.mp (mem_product.mp hv).2).1
      have hV₂ := mem_filter.mp (mem_product.mp (mem_product.mp hv).2).2
      have hqAxis {u : ℤ} {i : Fin 3} {d : ℕ} (hu : u ∈ firstNonzeroFourierAxis (L i/d)) :
          q.Coprime u.natAbs := by
        have h := (mem_firstNonzeroFourierAxis_iff _ _).mp hu
        exact hq.coprime_iff_not_dvd.mpr fun hdu =>
          (not_le_of_gt (h.2.trans_lt ((Nat.div_le_self _ _).trans_lt (hL i))))
            (Nat.le_of_dvd h.1 hdu)
      have hrAxes : r'.Coprime v.1 ∧ r'.Coprime v.2.1 ∧ r'.Coprime v.2.2 := by
        simpa only [threeAxisFrequencyProduct, Nat.coprime_mul_iff_right, and_assoc] using hres
      have hq₀ : q.Coprime v.1 := by
        simpa only [extractedSignedTriple,actualCompletedSignedMagnitude] using hqAxis hV₀.1
      have hq₁ : q.Coprime v.2.1 := by
        simpa only [extractedSignedTriple,actualCompletedSignedMagnitude] using hqAxis hV₁.1
      have hq₂ : q.Coprime v.2.2 := by
        simpa only [extractedSignedTriple,actualCompletedSignedMagnitude] using hqAxis hV₂.1
      have hb₀ : b₀.natAbs.Coprime k := by
        simpa only [b₀,actualCompletedSignedMagnitude] using (hrAxes.1.mul_left hq₀).symm
      have hb₁ : b₁.natAbs.Coprime k := by
        simpa only [b₁,actualCompletedSignedMagnitude] using (hrAxes.2.1.mul_left hq₁).symm
      have hb₂ : b₂.natAbs.Coprime k := by
        simpa only [b₂,actualCompletedSignedMagnitude] using (hrAxes.2.2.mul_left hq₂).symm
      let f₀ := actualCompletedUnit_of_signedAbs hf₀
      let f₁ := actualCompletedUnit_of_signedAbs hf₁
      let f₂ := actualCompletedUnit_of_signedAbs hf₂
      let u₀ := actualCompletedUnit_of_signedAbs hb₀
      let u₁ := actualCompletedUnit_of_signedAbs hb₁
      let u₂ := actualCompletedUnit_of_signedAbs hb₂
      have hDdiv : (a.D : ℤ) ∣ (F₀*b₀)*(F₁*b₁)*(F₂*b₂) := by
        have hbase : (a.D : ℤ) ∣ F₀*F₁*F₂ := by
          dsimp only [F₀,F₁,F₂]
          exact_mod_cast hDprod
        exact hbase.trans ⟨b₀*b₁*b₂,by ring⟩
      let Z := firstRemovedCRTKernel hk hDs (markedThreeAxisResidue h₂W hmW)
        (F₀*b₀) (F₁*b₁) (F₂*b₂)
      let z : ZMod k :=
        ((-2*F₀*F₁*F₂ : ℤ) : ZMod k) * (((a.D*s : ℕ) : ZMod k)^3)⁻¹ * (m : ZMod k)⁻¹ *
          ((b₀ : ZMod k)*(b₁ : ZMod k)*(b₂ : ZMod k))
      have hCRT : threeAxisTransform (markedThreeAxisResidue h₂W hmW)
          ((F₀*b₀ : ℤ) : ZMod W) ((F₁*b₁ : ℤ) : ZMod W) ((F₂*b₂ : ℤ) : ZMod W) =
            ((k : ℂ)*compositeRankThree z)*(Z.1*Z.2) := by
        have h := (markedThreeAxisDiscrepancy_extracted_crt hk hDs hDsf h₂W hmW
          f₀ f₁ f₂ u₀ u₁ u₂ hDdiv).1
        have hh := congrArg (fun u : ℂ => u + threeAxisCoprimeTransform
          ((F₀*b₀ : ℤ) : ZMod W) ((F₁*b₁ : ℤ) : ZMod W) ((F₂*b₂ : ℤ) : ZMod W)) h
        simpa only [threeAxisDiscrepancyTransform, sub_add_cancel] using hh
      have hZ₀ : Z.1 = removedSquarefreeFactor a.D F₀ F₁ F₂ :=
        (firstRemovedCRTKernel_fst_eq_fixed hk hDs hDsf (markedThreeAxisResidue h₂W hmW)
          hV₀.2 hV₁.2 hV₂.2 hDdiv).1
      let Zs := removedSquarefullValue a.D F₀ F₁ F₂ (removedSquarefullMark (s := s) r' q m)
        (removedSquarefullAxes σ v)
      have hZ₂ : Z.2 = Zs := by
        have h := firstRemovedCRTKernel_snd_eq_tags hk hDs h₂W hmW F₀ F₁ F₂ b₀ b₁ b₂
        exact h.trans (actualCompletedSquarefull_swapMarks a.D q r' m F₀ F₁ F₂ _)
      let NA₀ : CompletionIntegerUnit k ((-2 : ℤ)*F₀*F₁*F₂) :=
        ⟨(-(ZMod.unitOfCoprime 2 h₂k))*f₀.1*f₁.1*f₂.1, by
          simp only [Units.val_mul,Units.val_neg,ZMod.coe_unitOfCoprime,
            f₀.2,f₁.2,f₂.2,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Nat.cast_ofNat]⟩
      let DB : CompletionIntegerUnit k B :=
        ⟨(ZMod.unitOfCoprime (a.D*s) hk.symm)^3, by
          simp only [B,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,Int.cast_pow,Int.cast_natCast]⟩
      let MU : CompletionIntegerUnit k (m : ℤ) :=
        ⟨ZMod.unitOfCoprime m hmk, by rw [ZMod.coe_unitOfCoprime,Int.cast_natCast]⟩
      have hBase : IsUnit (((-2 : ℤ)*F₀*F₁*F₂ : ℤ) : ZMod k) := NA₀.2 ▸ NA₀.1.isUnit
      have hAexplicit : A = if ((σ 0 != σ 1) != σ 2) then -((-2 : ℤ)*F₀*F₁*F₂)
          else (-2 : ℤ)*F₀*F₁*F₂ := by
        have he : (-2 : ℤ)*(a.D₀ : ℤ)^3*(E 0 : ℤ)*(E 1 : ℤ)*(E 2 : ℤ) =
            (-2 : ℤ)*F₀*F₁*F₂ := by
          change (-2 : ℤ)*(a.D₀ : ℤ)^3*(a.E₁ : ℤ)*(a.E₂ : ℤ)*(a.E₃ : ℤ) = _
          simp only [F₀,F₁,F₂,Nat.cast_mul]
          ring
        simp only [A,signedExtractedRankNumerator,he]
      have hAunit : IsUnit (A : ZMod k) := by
        rw [hAexplicit]
        split_ifs
        · simpa only [Int.cast_neg] using hBase.neg
        · exact hBase
      let NA := CompletionIntegerUnit.ofIsUnit hAunit
      have hAdm : actualMarkedAdmissible A B r' q m :=
        ⟨hqr',hmk,hAunit,DB.2 ▸ DB.1.isUnit⟩
      have hAu : A*(threeAxisFrequencyProduct v : ℤ) =
          ((-2 : ℤ)*F₀*F₁*F₂)*(b₀*b₁*b₂) := by
        dsimp only [A]
        rw [signedExtractedRankNumerator_eq]
        change (-2 : ℤ)*completionSignedFrequency (σ 0) (a.D₀*a.E₁) *
          completionSignedFrequency (σ 1) (a.D₀*a.E₂) *
          completionSignedFrequency (σ 2) (a.D₀*a.E₃)*(threeAxisFrequencyProduct v : ℤ) = _
        simp only [threeAxisFrequencyProduct,Nat.cast_mul]
        calc
          _ = (-2 : ℤ)*(completionSignedFrequency (σ 0) (a.D₀*a.E₁)*(v.1 : ℤ)) *
            (completionSignedFrequency (σ 1) (a.D₀*a.E₂)*(v.2.1 : ℤ)) *
            (completionSignedFrequency (σ 2) (a.D₀*a.E₃)*(v.2.2 : ℤ)) := by ring
          _ = _ := by
            rw [actualCompletedSigned_mul,actualCompletedSigned_mul,actualCompletedSigned_mul]
            dsimp only [F₀,F₁,F₂,b₀,b₁,b₂]
            ring
      have hAu' :
          (A : ZMod k)*(threeAxisFrequencyProduct v : ZMod k) =
            ((-2*F₀*F₁*F₂ : ℤ) : ZMod k)*((b₀ : ZMod k)*(b₁ : ZMod k)*(b₂ : ZMod k)) := by
        simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun n : ℤ => (n : ZMod k)) hAu
      have huv : (threeAxisFrequencyProduct v).Coprime k := by
        have hresQ : (threeAxisFrequencyProduct v).Coprime q := by
          change ((v.1*v.2.1)*v.2.2).Coprime q
          exact ((hq₀.symm.mul_left hq₁.symm).mul_left hq₂.symm)
        exact hres.symm.mul_right hresQ
      have hRank : compositeRankThree z = actualMarkedRankThree A B r' q m (threeAxisFrequencyProduct v) := by
        rw [actualMarkedRankThree_eq, actualMarkedMultiplier_of_admissible hAdm NA DB MU,
          unitRankThreeOnNaturals, if_pos huv]
        apply congrArg compositeRankThree
        simp only [div_eq_mul_inv,Units.val_mul, ← ZMod.inv_coe_unit,NA.2,DB.2,MU.2,
          Int.cast_natCast,B,Int.cast_pow,z]
        calc
          _ = ((A : ZMod k)*(threeAxisFrequencyProduct v : ZMod k)) *
              (((a.D*s : ℕ) : ZMod k)^3)⁻¹ * (m : ZMod k)⁻¹ := by rw [hAu']; ring
          _ = _ := by ring
      have hCong := actualCompleted_transform_transport hOldW hOld.2.1 hOld.2.2 h₂W hmW
        (F₀*b₀) (F₁*b₁) (F₂*b₂)
      have hWeight : actualMarkedWeight A B w r' q m =
          ((actualFirstPoissonRankBoxWeight Q R q r' a.D s/16 : ℝ) : ℂ)*c q (a.D*r') m := by
        simp only [w,actualMarkedWeight,if_pos hAdm,actualMarkedCompletedRankWeight,
          if_pos hOld,Old]
      have hFourier : threeAxisHomogeneousWeight Old ψ N (F₀*b₀) (F₁*b₁) (F₂*b₂) =
          threeAxisHomogeneousWeight W' ψ N
            (completionSignedFrequency (σ 0) (a.D₀*a.E₁*v.1))
            (completionSignedFrequency (σ 1) (a.D₀*a.E₂*v.2.1))
            (completionSignedFrequency (σ 2) (a.D₀*a.E₃*v.2.2)) := by
        rw [hOldW']
        simp only [F₀,F₁,F₂,b₀,b₁,b₂,actualCompletedSigned_rescale]
      let T := threeAxisHomogeneousWeight W' ψ N
        (completionSignedFrequency (σ 0) (a.D₀*a.E₁*v.1))
        (completionSignedFrequency (σ 1) (a.D₀*a.E₂*v.2.1))
        (completionSignedFrequency (σ 2) (a.D₀*a.E₃*v.2.2))
      let K := actualMarkedRankThree A B r' q m (threeAxisFrequencyProduct v)
      let ZD := removedSquarefreeFactor a.D F₀ F₁ F₂
      have hNorm := actualFirstPoissonRankBoxWeight_exact N hQ hR hq.pos hr' hD (NeZero.pos s) K ZD Zs
      calc
        _ = c q (a.D*r') m*T*(threeAxisFirstPoissonPrefix W' N*
              ((((q*r' : ℕ) : ℂ)*K)*(ZD*Zs))) := by
          have hOriginal : 0 < (q*(a.D*r'))*s ∧ Nat.Coprime 2 ((q*(a.D*r'))*s) ∧
              m.Coprime ((q*(a.D*r'))*s) := hOld
          simp only [actualMarkedCompletedCongruencePoint, dif_pos hOriginal,
            extractedSignedTriple, FirstFrequencyExtractionLabel.reconstruct]
          change c q (a.D*r') m*(threeAxisFirstPoissonPrefix Old N *
            (threeAxisHomogeneousWeight Old ψ N (F₀*b₀) (F₁*b₁) (F₂*b₂) *
              threeAxisTransform (markedThreeAxisResidue hOld.2.1 hOld.2.2)
                ((F₀*b₀ : ℤ) : ZMod Old) ((F₁*b₁ : ℤ) : ZMod Old) ((F₂*b₂ : ℤ) : ZMod Old))) = _
          rw [hCong,hCRT,hFourier,hZ₀,hZ₂,hRank,hOldW']
          simp only [k,ZD,K,Nat.cast_mul]
          ring
        _ = _ := by
          rw [hNorm]
          change _ = actualCompletedExtractionScale Q R s N *
            ((ZD/(a.D : ℂ))*(Zs*((actualMarkedWeight A B w r' q m*K)*T)))
          rw [hWeight]
          norm_num [actualCompletedExtractionScale,Complex.ofReal_div] <;> ring
    · have hh : actualMarkedCompletedRankWeight Q R s a c r' q m = 0 := by
        simp only [actualMarkedCompletedRankWeight, if_neg hOld, Old]
      have hOriginal : ¬(0 < (q*(a.D*r'))*s ∧ Nat.Coprime 2 ((q*(a.D*r'))*s) ∧
          m.Coprime ((q*(a.D*r'))*s)) := hOld
      simp only [actualMarkedCompletedCongruencePoint,dif_neg hOriginal,hh,actualMarkedWeight,
        ite_self,mul_zero,zero_mul]
  · have hn : ¬(threeAxisFrequencyProduct v).Coprime r' := fun h => hres h.symm
    have hZero := actualMarkedRankThree_residual_nonunit A B r' q m (threeAxisFrequencyProduct v) hn
    simp only [A, B, E] at hZero
    simp only [if_neg hres, hZero, mul_zero, zero_mul]
private def actualCompletedExtractedBoxK3 (Q R s : ℕ) [NeZero s] (a : FirstFrequencyExtractionLabel)
    (Qbox Rbox Mbox : Finset ℕ) (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ) (L : Fin 3 → ℕ)
    (c : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  actualSquarefullSignedK3 a.D a.D₀ s (actualCongruenceAxisPowers a) N ψ
    (actualExtractedCofactorRows Rbox R a.D) Qbox Mbox
    (fun σ => extractedSignFrequencyBox (actualExtractedSignedTripleBox L a) σ)
    (actualMarkedCompletedRankWeight Q R s a c) (fun _ _ => 1)
private theorem actualCompletedSignFold {I J M A : Type*}
    (S : Finset I) (Q : Finset J) (T : Finset M) (V : Finset A) (F : I → J → M → A → ℂ) :
    (∑ r ∈ S, ∑ q ∈ Q, ∑ m ∈ T, ∑ σ ∈ V, F r q m σ) =
      ∑ σ ∈ V, ∑ r ∈ S, ∑ q ∈ Q, ∑ m ∈ T, F r q m σ := by
  calc
    _ = ∑ r ∈ S, ∑ q ∈ Q, ∑ σ ∈ V, ∑ m ∈ T, F r q m σ :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ r ∈ S, ∑ σ ∈ V, ∑ q ∈ Q, ∑ m ∈ T, F r q m σ :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm
private theorem actualCompletedCongruence_refactor {Q R s : ℕ} [NeZero s]
    (hQ : 0 < Q) (hR : 0 < R) (Qbox Rbox Mbox : Finset ℕ)
    (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ) (L : Fin 3 → ℕ)
    (c : ℕ → ℕ → ℕ → ℂ)
    (hr : ∀ r ∈ Rbox, 0 < r ∧ r ≤ R ∧ Squarefree r)
    (hsR : ∀ r ∈ Rbox, r.Coprime s)
    (hq : ∀ q ∈ Qbox, q.Prime ∧ q.Coprime s ∧ (∀ r ∈ Rbox, q.Coprime r) ∧ ∀ i, L i < q) :
    actualMarkedTypeIIICompletedCongruence s Qbox Rbox Mbox ψ N L c =
      actualCompletedExtractionScale Q R s N *
      ∑ a ∈ actualExtractionLabelBox R L,
        (removedSquarefreeFactor a.D ((a.D₀*a.E₁ : ℕ) : ℤ)
          ((a.D₀*a.E₂ : ℕ) : ℤ) ((a.D₀*a.E₃ : ℕ) : ℤ)/(a.D : ℂ)) *
          actualCompletedExtractedBoxK3 Q R s a Qbox Rbox Mbox ψ N L c := by
  classical
  rw [actualMarkedTypeIIICompletedCongruence_sum_points,
    actualMarkedFirstFrequency_jointReindex (NeZero.pos s) Qbox Rbox Mbox L hr hsR hq]
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  let Rows := actualExtractedCofactorRows Rbox R a.D
  let T := actualExtractedSignedTripleBox L a
  let T' (σ : Fin 3 → Bool) := extractedSignFrequencyBox T σ
  let ZD := removedSquarefreeFactor a.D ((a.D₀*a.E₁ : ℕ) : ℤ)
    ((a.D₀*a.E₂ : ℕ) : ℤ) ((a.D₀*a.E₃ : ℕ) : ℤ)/(a.D : ℂ)
  let P := actualCompletedExtractionScale Q R s N
  let E := actualCongruenceAxisPowers a
  let W := actualMarkedCompletedRankWeight Q R s a c
  let G (σ : Fin 3 → Bool) (r' q m : ℕ) (v : ℕ × ℕ × ℕ) :=
    let A := signedExtractedRankNumerator (σ 0) (σ 1) (σ 2) a.D₀ E
    let B := ((a.D*s : ℕ) : ℤ)^3
    removedSquarefullValue a.D ((a.D₀*a.E₁ : ℕ) : ℤ)
      ((a.D₀*a.E₂ : ℕ) : ℤ) ((a.D₀*a.E₃ : ℕ) : ℤ)
      (removedSquarefullMark (s := s) r' q m) (removedSquarefullAxes σ v) *
      ((actualMarkedWeight A B W r' q m * actualMarkedRankThree A B r' q m (threeAxisFrequencyProduct v)) *
         threeAxisHomogeneousWeight (q*r'*(a.D*s)) ψ N
           (completionSignedFrequency (σ 0) (a.D₀*a.E₁*v.1))
           (completionSignedFrequency (σ 1) (a.D₀*a.E₂*v.2.1))
           (completionSignedFrequency (σ 2) (a.D₀*a.E₃*v.2.2)))
  let F (r' q m : ℕ) (v : actualSignedFrequencyTriple) :=
    if r'.Coprime (actualExtractedMagnitudeProduct v) then
      c q (a.D*r') m * actualMarkedCompletedCongruencePoint s q (a.D*r') m ψ N (a.reconstruct v)
    else 0
  change (∑ r' ∈ Rows, ∑ q ∈ Qbox, ∑ m ∈ Mbox, ∑ v ∈ T, F r' q m v) = _
  calc
    _ = ∑ r' ∈ Rows, ∑ q ∈ Qbox, ∑ m ∈ Mbox, ∑ σ : Fin 3 → Bool,
        ∑ v ∈ T' σ, F r' q m (extractedSignedTriple σ v) := by
      exact sum_congr rfl fun r' _ => sum_congr rfl fun q _ => sum_congr rfl fun m _ =>
        extractedSignedFrequency_sum T (F r' q m)
    _ = ∑ r' ∈ Rows, ∑ q ∈ Qbox, ∑ m ∈ Mbox, ∑ σ : Fin 3 → Bool,
        ∑ v ∈ T' σ, P*(ZD*G σ r' q m v) := by
      apply sum_congr rfl
      intro r' hr'
      obtain ⟨hrpos,hrOrig⟩ := mem_filter.mp hr'
      apply sum_congr rfl
      intro q hq'
      apply sum_congr rfl
      intro m _
      apply sum_congr rfl
      intro σ _
      apply sum_congr rfl
      intro v hv
      exact actualMarkedCompletedCongruencePoint_refactor L hQ hR (hq q hq').1
        ((hq q hq').2.2.1 _ hrOrig) (hq q hq').2.1 (hsR _ hrOrig) (hr _ hrOrig).2.2 ha
        (mem_Ioc.mp hrpos).1 (hq q hq').2.2.2 σ v (mem_extractedSignFrequencyBox_restore hv) ψ N c
    _ = ∑ σ : Fin 3 → Bool, ∑ r' ∈ Rows, ∑ q ∈ Qbox, ∑ m ∈ Mbox, ∑ v ∈ T' σ,
        P*(ZD*G σ r' q m v) := actualCompletedSignFold Rows Qbox Mbox univ _
    _ = _ := by
      simp only [actualCompletedExtractedBoxK3, actualSquarefullSignedK3, actualSquarefullMixedDyadicK3,
        sum_product, mul_sum, one_mul, G, P, ZD, W, E, Rows, T', actualCongruenceAxisPowers]
      rfl
private theorem actualCompletedExtractedBoxK3_zero {Q R s : ℕ} [NeZero s]
    (a : FirstFrequencyExtractionLabel) (Qbox Rbox Mbox : Finset ℕ)
    (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ) (L : Fin 3 → ℕ) (c : ℕ → ℕ → ℕ → ℂ)
    (hr : ∀ r ∈ Rbox, 0 < r ∧ r ≤ R ∧ Squarefree r) (hD : ¬Squarefree a.D) :
    actualCompletedExtractedBoxK3 Q R s a Qbox Rbox Mbox ψ N L c = 0 := by
  have h := show actualExtractedCofactorRows Rbox R a.D = ∅ from by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r' hr'
    have horig := (mem_filter.mp hr').2
    exact hD (Nat.squarefree_mul_iff.mp (hr _ horig).2.2).2.1
  simp [actualCompletedExtractedBoxK3,actualSquarefullSignedK3,actualSquarefullMixedDyadicK3,h]
private theorem sum_filter_of_vanishing {I G : Type*} [AddCommMonoid G]
    (S : Finset I) (p : I → Prop) [DecidablePred p] (F : I → G)
    (hF : ∀ a ∈ S, ¬p a → F a = 0) :
    (∑ a ∈ S.filter p, F a) = ∑ a ∈ S, F a := by
  apply sum_subset (filter_subset _ _)
  intro a ha hnot
  exact hF a ha (fun h => hnot (mem_filter.mpr ⟨ha,h⟩))
section
private theorem actualCompletedExtractedBoxK3_euler (hJoint : CompletionData) {R : ℕ} (hR : 1 ≤ R)
    (L : Fin 3 → ℕ) (K₃ : FirstFrequencyExtractionLabel → ℂ)
    (hzero : ∀ a, ¬Squarefree a.D → K₃ a = 0) {U : ℝ} (hU : 0 ≤ U)
    (hK : ∀ a ∈ actualExtractionLabelBox R L,
      ‖K₃ a‖^2*((a.D : ℝ)*(a.D₀ : ℝ)^3*(a.E₁ : ℝ)*(a.E₂ : ℝ)*(a.E₃ : ℝ)) ≤ U^2) :
    ‖∑ a ∈ actualExtractionLabelBox R L,
        (removedSquarefreeFactor a.D ((a.D₀*a.E₁ : ℕ) : ℤ)
          ((a.D₀*a.E₂ : ℕ) : ℤ) ((a.D₀*a.E₃ : ℕ) : ℤ)/(a.D : ℂ))*K₃ a‖ ≤
      U*(1+Real.log R)^250 := by
  classical
  let T := (Ioc 0 R).filter Squarefree
  let S₀ (D : ℕ) := (Ioc 0 R).filter fun d => d ∣ D
  let S (i : Fin 3) (D : ℕ) := (Ioc 0 (L i)).filter fun E => E.primeFactors ⊆ D.primeFactors
  let P (i : Fin 3) (D : ℕ) (p : ↥D.primeFactors) := ∑ E ∈ S i D, E.factorization p.val
  let V (D d E₁ E₂ E₃ : ℕ) := if (⟨D,d,E₁,E₂,E₃⟩ : FirstFrequencyExtractionLabel).valid then
    K₃ ⟨D,d,E₁,E₂,E₃⟩ else 0
  let C (D d E₁ E₂ E₃ : ℕ) :=
    (removedSquarefreeFactor D ((d*E₁ : ℕ) : ℤ) ((d*E₂ : ℕ) : ℤ) ((d*E₃ : ℕ) : ℤ)/(D : ℂ))
  let G (D d E₁ E₂ E₃ : ℕ) := C D d E₁ E₂ E₃*V D d E₁ E₂ E₃
  let G₀ (D d E₁ E₂ E₃ : ℕ) :=
    ((Nat.gcd (d*E₁) D : ℝ)*(Nat.gcd (d*E₂) D : ℝ)*(Nat.gcd (d*E₃) D : ℝ))/(D : ℝ)^2
  have hT (D : ℕ) (hD : D ∈ T) : 0 < D ∧ D ≤ R ∧ Squarefree D := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hD
    exact ⟨(mem_Ioc.mp h₁).1,(mem_Ioc.mp h₁).2,h₂⟩
  have hS₀ (D : ℕ) (_ : D ∈ T) (d : ℕ) (hd : d ∈ S₀ D) : d ≠ 0 ∧ d ∣ D :=
    ⟨(mem_Ioc.mp (mem_filter.mp hd).1).1.ne',(mem_filter.mp hd).2⟩
  have hS (i : Fin 3) (D : ℕ) (_ : D ∈ T) (E : ℕ) (hE : E ∈ S i D) :
      E ≠ 0 ∧ E.primeFactors ⊆ D.primeFactors ∧
        ∀ p : ↥D.primeFactors, E.factorization p.val ≤ P i D p :=
    ⟨(mem_Ioc.mp (mem_filter.mp hE).1).1.ne',(mem_filter.mp hE).2,
      fun p => single_le_sum (f := fun n : ℕ => n.factorization p.val) (fun _ _ => Nat.zero_le _) hE⟩
  have hK' (D : ℕ) (hD : D ∈ T) (d : ℕ) (hd : d ∈ S₀ D)
      (E₁ : ℕ) (hE₁ : E₁ ∈ S 0 D) (E₂ : ℕ) (hE₂ : E₂ ∈ S 1 D)
      (E₃ : ℕ) (hE₃ : E₃ ∈ S 2 D) :
      ‖V D d E₁ E₂ E₃‖^2*((D : ℝ)*(d : ℝ)^3*(E₁ : ℝ)*(E₂ : ℝ)*(E₃ : ℝ)) ≤ U^2 := by
    let a : FirstFrequencyExtractionLabel := ⟨D,d,E₁,E₂,E₃⟩
    by_cases h : a.valid
    · have ha := (mem_actualExtractionLabelBox_iff R L a).mpr
        ⟨(mem_filter.mp hD).1,(mem_filter.mp hd).1,(mem_filter.mp hE₁).1,
          (mem_filter.mp hE₂).1,(mem_filter.mp hE₃).1,h⟩
      simpa only [V, show (⟨D,d,E₁,E₂,E₃⟩ : FirstFrequencyExtractionLabel) = a from rfl, if_pos h, a]
        using hK a ha
    · have hZero : V D d E₁ E₂ E₃ = 0 := by
        change (if a.valid then K₃ a else 0) = 0
        exact if_neg h
      simp only [hZero,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul]
      exact sq_nonneg U
  have hDzero (D d E₁ E₂ E₃ : ℕ) (hD : ¬Squarefree D) : G D d E₁ E₂ E₃ = 0 := by
    have hh := hzero ⟨D,d,E₁,E₂,E₃⟩ hD
    simp [G,V,hh]
  have hS₀zero (D d E₁ E₂ E₃ : ℕ) (hd : ¬d ∣ D) : G D d E₁ E₂ E₃ = 0 := by
    simp [G,V,FirstFrequencyExtractionLabel.valid,hd]
  have hS₁zero (D d E₁ E₂ E₃ : ℕ) (hE : ¬E₁.primeFactors ⊆ D.primeFactors) :
      G D d E₁ E₂ E₃ = 0 := by simp [G,V,FirstFrequencyExtractionLabel.valid,hE]
  have hS₂zero (D d E₁ E₂ E₃ : ℕ) (hE : ¬E₂.primeFactors ⊆ D.primeFactors) :
      G D d E₁ E₂ E₃ = 0 := by simp [G,V,FirstFrequencyExtractionLabel.valid,hE]
  have hS₃zero (D d E₁ E₂ E₃ : ℕ) (hE : ¬E₃.primeFactors ⊆ D.primeFactors) :
      G D d E₁ E₂ E₃ = 0 := by simp [G,V,FirstFrequencyExtractionLabel.valid,hE]
  have htrim :
      (∑ D ∈ T, ∑ d ∈ S₀ D, ∑ E₁ ∈ S 0 D, ∑ E₂ ∈ S 1 D, ∑ E₃ ∈ S 2 D, G D d E₁ E₂ E₃) =
      ∑ D ∈ Ioc 0 R, ∑ d ∈ Ioc 0 R, ∑ E₁ ∈ Ioc 0 (L 0), ∑ E₂ ∈ Ioc 0 (L 1),
        ∑ E₃ ∈ Ioc 0 (L 2), G D d E₁ E₂ E₃ := by
    calc
      _ = ∑ D ∈ T, ∑ d ∈ S₀ D, ∑ E₁ ∈ S 0 D, ∑ E₂ ∈ S 1 D,
          ∑ E₃ ∈ Ioc 0 (L 2), G D d E₁ E₂ E₃ :=
        sum_congr rfl fun D _ => sum_congr rfl fun d _ => sum_congr rfl fun E₁ _ =>
          sum_congr rfl fun E₂ _ => sum_filter_of_vanishing _ _ _ fun E₃ _ hh => hS₃zero D d E₁ E₂ E₃ hh
      _ = ∑ D ∈ T, ∑ d ∈ S₀ D, ∑ E₁ ∈ S 0 D, ∑ E₂ ∈ Ioc 0 (L 1),
          ∑ E₃ ∈ Ioc 0 (L 2), G D d E₁ E₂ E₃ :=
        sum_congr rfl fun D _ => sum_congr rfl fun d _ => sum_congr rfl fun E₁ _ =>
          sum_filter_of_vanishing _ _ _ fun E₂ _ hh => sum_eq_zero fun E₃ _ => hS₂zero D d E₁ E₂ E₃ hh
      _ = ∑ D ∈ T, ∑ d ∈ S₀ D, ∑ E₁ ∈ Ioc 0 (L 0), ∑ E₂ ∈ Ioc 0 (L 1),
          ∑ E₃ ∈ Ioc 0 (L 2), G D d E₁ E₂ E₃ :=
        sum_congr rfl fun D _ => sum_congr rfl fun d _ =>
          sum_filter_of_vanishing _ _ _ fun E₁ _ hh => sum_eq_zero fun E₂ _ =>
            sum_eq_zero fun E₃ _ => hS₁zero D d E₁ E₂ E₃ hh
      _ = ∑ D ∈ T, ∑ d ∈ Ioc 0 R, ∑ E₁ ∈ Ioc 0 (L 0), ∑ E₂ ∈ Ioc 0 (L 1),
          ∑ E₃ ∈ Ioc 0 (L 2), G D d E₁ E₂ E₃ :=
        sum_congr rfl fun D _ => sum_filter_of_vanishing _ _ _ fun d _ hh =>
          sum_eq_zero fun E₁ _ => sum_eq_zero fun E₂ _ => sum_eq_zero fun E₃ _ => hS₀zero D d E₁ E₂ E₃ hh
      _ = _ := sum_filter_of_vanishing _ _ _ fun D _ hh =>
        sum_eq_zero fun d _ => sum_eq_zero fun E₁ _ => sum_eq_zero fun E₂ _ =>
          sum_eq_zero fun E₃ _ => hDzero D d E₁ E₂ E₃ hh
  have hEq :
      (∑ a ∈ actualExtractionLabelBox R L,
        (removedSquarefreeFactor a.D ((a.D₀*a.E₁ : ℕ) : ℤ)
          ((a.D₀*a.E₂ : ℕ) : ℤ) ((a.D₀*a.E₃ : ℕ) : ℤ)/(a.D : ℂ))*K₃ a) =
      ∑ D ∈ T, ∑ d ∈ S₀ D, ∑ E₁ ∈ S 0 D, ∑ E₂ ∈ S 1 D, ∑ E₃ ∈ S 2 D, G D d E₁ E₂ E₃ := by
    rw [htrim,actualExtractionLabelBox_sum_boxes]
    simp only [G,V,C,mul_ite,mul_zero]
  rw [hEq]
  calc
    _ ≤ _ := (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _))))
    _ ≤ ∑ D ∈ T, ∑ d ∈ S₀ D, ∑ E₁ ∈ S 0 D, ∑ E₂ ∈ S 1 D, ∑ E₃ ∈ S 2 D,
        G₀ D d E₁ E₂ E₃ * ‖V D d E₁ E₂ E₃‖ := by
      apply sum_le_sum
      intro D hD
      apply sum_le_sum
      intro d _
      apply sum_le_sum
      intro E₁ _
      apply sum_le_sum
      intro E₂ _
      apply sum_le_sum
      intro E₃ _
      by_cases hh : (⟨D,d,E₁,E₂,E₃⟩ : FirstFrequencyExtractionLabel).valid
      · letI : NeZero D := ⟨(hT D hD).1.ne'⟩
        have hdprod : D ∣ (d*E₁)*(d*E₂)*(d*E₃) := hh.2.2.2.2.1
        dsimp only [G,G₀,C]
        rw [norm_mul,norm_div,Complex.norm_natCast,pow_two,← div_div]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (removedSquarefreeFactor_norm_le_gcd hJoint (hT D hD).2.2 (d*E₁) (d*E₂) (d*E₃) hdprod)
          (Nat.cast_nonneg _)) (norm_nonneg _)
      · simp [G,V,hh]
    _ ≤ _ := extractedWeightedK3_return hR T hT S₀ (S 0) (S 1) (S 2) (P 0) (P 1) (P 2)
      hS₀ (hS 0) (hS 1) (hS 2) V U hU hK'
end
private def actualCompletedFourierSeminorm (ψ : Fin 3 → 𝓢(ℝ, ℂ)) : ℝ :=
  completionAbelSeminorm (𝓕 (ψ 0)) *
    (completionAbelSeminorm (𝓕 (ψ 1))*completionAbelSeminorm (𝓕 (ψ 2)))
private theorem actualCompletedSignAxes {L : Fin 3 → ℕ} {a : FirstFrequencyExtractionLabel}
    {σ : Fin 3 → Bool} {v : ℕ × ℕ × ℕ}
    (hv : v ∈ extractedSignFrequencyBox (actualExtractedSignedTripleBox L a) σ) :
    v.1 ∈ Ioc 0 (L 0/(a.D₀*a.E₁)) ∧ v.2.1 ∈ Ioc 0 (L 1/(a.D₀*a.E₂)) ∧
      v.2.2 ∈ Ioc 0 (L 2/(a.D₀*a.E₃)) := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  have h := (mem_filter.mp hz).1
  have h₀ := (mem_filter.mp (mem_product.mp h).1).1
  have h₁ := (mem_filter.mp (mem_product.mp (mem_product.mp h).2).1).1
  have h₂ := (mem_filter.mp (mem_product.mp (mem_product.mp h).2).2).1
  exact ⟨mem_Ioc.mpr ((mem_firstNonzeroFourierAxis_iff _ _).mp h₀),
    mem_Ioc.mpr ((mem_firstNonzeroFourierAxis_iff _ _).mp h₁),
    mem_Ioc.mpr ((mem_firstNonzeroFourierAxis_iff _ _).mp h₂)⟩
section
theorem actualMarkedTypeIIICompletedCongruence_power (hJoint : CompletionData) {κ : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {x t d μ : ℝ} (hx : 1 ≤ x) (ht : 1/3 ≤ t) (ht' : t ≤ 2/5)
      (hd : d ≤ (2-t)/3-κ-t) (hμ : μ ≤ κ+κ/100)
      (Q R M s : ℕ) [NeZero s] (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hM : 1 ≤ M)
      (hQlo : x^(t-κ/2) ≤ (Q : ℝ)) (hQx : (Q : ℝ) ≤ x^t)
      (hRx : (R : ℝ) ≤ x^d) (hMx : (M : ℝ) ≤ x^μ) (hsx : (s : ℝ) ≤ x^(κ/1000))
      (Qbox Rbox Mbox : Finset ℕ) (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ) (L : Fin 3 → ℕ)
      (hN : ∀ i, 0 < N i) (hL : ∀ i, (L i : ℝ)*N i ≤ x^(κ/1000)*(Q : ℝ)*R*s)
      (hLQ : ∀ i, L i ≤ Q)
      (hvolume : x ≤ x^(κ/1000)*(M : ℝ)*N 0*N 1*N 2)
      (hr : ∀ r ∈ Rbox, 0 < r ∧ r ≤ R ∧ Squarefree r)
      (hrbox : ∀ r ∈ Rbox, (R : ℝ)/2 ≤ (r : ℝ)) (hsR : ∀ r ∈ Rbox, r.Coprime s)
      (hq : ∀ q ∈ Qbox, q.Prime ∧ q ≤ Q ∧ (Q : ℝ)/2 ≤ (q : ℝ))
      (hqs : ∀ q ∈ Qbox, q.Coprime s)
      (hqr : ∀ q ∈ Qbox, ∀ r ∈ Rbox, q.Coprime r) (hLq : ∀ q ∈ Qbox, ∀ i, L i < q)
      (hm : ∀ m ∈ Mbox, 0 < m ∧ m ≤ M)
      (c : ℕ → ℕ → ℕ → ℂ)
      (hc : ∀ q ∈ Qbox, ∀ r ∈ Rbox, ∀ m ∈ Mbox, ‖c q r m‖ ≤ 1),
    ‖actualMarkedTypeIIICompletedCongruence s Qbox Rbox Mbox ψ N L c‖ ≤
      C*x^(-κ/8)*(N 0*N 1*N 2*(M : ℝ))*(s : ℝ)^7*
        actualCompletedFourierSeminorm ψ*(1+Real.log x)^254 := by
  obtain ⟨C,hC,hPower⟩ := actualSquarefullSignedK3_power_bound hJoint hκ hκmax
  let cLog : ℝ := 1+3/Real.log 2
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcLog : 0 < cLog := by dsimp only [cLog]; positivity
  refine ⟨16*8*8*cLog*Real.sqrt C, by positivity, ?_⟩
  intro x t d μ hx ht ht' hd hμ Q R M s _ hQ hR hM hQlo hQx hRx hMx hsx
    Qbox Rbox Mbox ψ N L hN hL hLQ hvolume hr hrbox hsR hq hqs hqr hLq hm c hc
  let J := 1+Real.log x
  let Sem := actualCompletedFourierSeminorm ψ
  let F := Sem*(2+Real.log x)^3
  let B := C*x^(-κ/4)*(Q : ℝ)^4*(R : ℝ)^4*(M : ℝ)^2*(s : ℝ)^3
  let U := 8*(1+3*Real.log x/Real.log 2)*(s : ℝ)^6*((s : ℝ)^2*(Real.sqrt B*F))
  let K₃ (a : FirstFrequencyExtractionLabel) :=
    actualCompletedExtractedBoxK3 Q R s a Qbox Rbox Mbox ψ N L c
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hJ : 0 ≤ J := by dsimp only [J]; linarith
  have hSem : 0 ≤ Sem := by
    dsimp only [Sem,actualCompletedFourierSeminorm]
    exact mul_nonneg (completionAbelSeminorm_pos _).le
      (mul_nonneg (completionAbelSeminorm_pos _).le (completionAbelSeminorm_pos _).le)
  have hF : 0 ≤ F := mul_nonneg hSem (pow_nonneg (by linarith) _)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hK (a : FirstFrequencyExtractionLabel) (ha : a ∈ actualExtractionLabelBox R L) :
      ‖K₃ a‖^2*((a.D : ℝ)*(a.D₀ : ℝ)^3*(a.E₁ : ℝ)*(a.E₂ : ℝ)*(a.E₃ : ℝ)) ≤ U^2 := by
    obtain ⟨hD,hd₀,hE₀,hE₁,hE₂,_⟩ := (mem_actualExtractionLabelBox_iff R L a).mp ha
    let Rows := actualExtractedCofactorRows Rbox R a.D
    let E := actualCongruenceAxisPowers a
    let T (σ : Fin 3 → Bool) := extractedSignFrequencyBox (actualExtractedSignedTripleBox L a) σ
    have hE (i : Fin 3) : 0 < E i := by
      fin_cases i
      · exact (mem_Ioc.mp hE₀).1
      · exact (mem_Ioc.mp hE₁).1
      · exact (mem_Ioc.mp hE₂).1
    have hw (r' : ℕ) (hr' : r' ∈ Rows) (q : ℕ) (hq' : q ∈ Qbox) (m : ℕ) (hm' : m ∈ Mbox) :
        ‖actualMarkedCompletedRankWeight Q R s a c r' q m‖ ≤ 1 :=
      actualMarkedCompletedRankWeight_norm_le (hq q hq').1.pos (actualExtractedCofactorRows_data hr hr').1
        (mem_Ioc.mp hD).1 (NeZero.pos s) (hq q hq').2.2 (hrbox _ (mem_filter.mp hr').2)
        (hc q hq' _ (mem_filter.mp hr').2 m hm')
    have hp := hPower hx ht ht' hd hμ Q R M a.D a.D₀ s hQ hM
      (mem_Ioc.mp hD).1 (mem_Ioc.mp hD).2 (mem_Ioc.mp hd₀).1 hQlo hQx hRx hMx hsx
      N E L ψ hN hE hL hLQ hvolume Rows Qbox Mbox
      (fun _ h => actualExtractedCofactorRows_data hr h) hq hm
      (actualMarkedCompletedRankWeight Q R s a c) hw T (fun _ _ => 1)
      (fun _ _ _ => by simp) (fun _ _ h => actualCompletedSignAxes h)
    change ‖K₃ a‖^2*((a.D : ℝ)*(a.D₀ : ℝ)^3*((a.E₁ : ℝ)*a.E₂*a.E₃)) ≤ U^2 at hp
    simpa only [mul_assoc] using hp
  have hEuler := actualCompletedExtractedBoxK3_euler hJoint hR L K₃
    (fun a hD => actualCompletedExtractedBoxK3_zero a Qbox Rbox Mbox ψ N L c hr hD) hU hK
  have href := actualCompletedCongruence_refactor (lt_of_lt_of_le Nat.zero_lt_one hQ)
    (lt_of_lt_of_le Nat.zero_lt_one hR) Qbox Rbox Mbox ψ N L c hr hsR
    (fun q h => ⟨(hq q h).1,hqs q h,hqr q h,hLq q h⟩)
  have hCongr :
      ‖actualMarkedTypeIIICompletedCongruence s Qbox Rbox Mbox ψ N L c‖ ≤
        ‖actualCompletedExtractionScale Q R s N‖*(U*(1+Real.log R)^250) := by
    rw [href,norm_mul]
    exact mul_le_mul_of_nonneg_left hEuler (norm_nonneg _)
  have hR' : (R : ℝ) ≤ x := hRx.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (show d ≤ (1 : ℝ) by linarith))
  have hLR : (1+Real.log (R : ℝ))^250 ≤ J^250 := by
    have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast hR
    exact pow_le_pow_left₀ (by linarith [Real.log_nonneg hR₁])
      (add_le_add (le_refl (1 : ℝ)) (Real.log_le_log (zero_lt_one.trans_le hR₁) hR')) _
  have hLogCount : 1+3*Real.log x/Real.log 2 ≤ cLog*J := by
    have hnon : 0 ≤ 3/(Real.log 2) := by positivity
    have he : cLog*J = (1+3*Real.log x/Real.log 2)+3/Real.log 2+Real.log x := by
      dsimp only [cLog,J]
      simp only [div_eq_mul_inv]
      ring
    rw [he]
    linarith
  have hF' : F ≤ Sem*(8*J^3) := by
    have hL' : 2+Real.log x ≤ 2*J := by dsimp only [J]; linarith
    have hpow := pow_le_pow_left₀ (show 0 ≤ 2+Real.log x by linarith) hL' 3
    dsimp only [F]
    calc
      _ ≤ Sem*(2*J)^3 := mul_le_mul_of_nonneg_left hpow hSem
      _ = _ := by ring
  let Root := Real.sqrt C*x^(-κ/8)*(Q : ℝ)^2*(R : ℝ)^2*(M : ℝ)*(s : ℝ)^2
  have hRoot : 0 ≤ Root := by dsimp only [Root]; positivity
  have hBR : Real.sqrt B ≤ Root := by
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have hxpow : (x^(-κ/8))^2 = x^(-κ/4) := by
      rw [pow_two,← Real.rpow_add hx₀]
      congr 1
      ring
    have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast (NeZero.pos s)
    have hsp : (s : ℝ)^3 ≤ (s : ℝ)^4 := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity) hs₁
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hRoot
    rw [Real.sq_sqrt hB]
    calc
      _ ≤ C*x^(-κ/4)*(Q : ℝ)^4*(R : ℝ)^4*(M : ℝ)^2*(s : ℝ)^4 :=
        mul_le_mul_of_nonneg_left hsp (by positivity)
      _ = _ := by
        simp only [Root,mul_pow,Real.sq_sqrt hC.le,hxpow]
        ring
  have hU' : U ≤ 8*(cLog*J)*(s : ℝ)^6*((s : ℝ)^2*(Root*(Sem*(8*J^3)))) := by
    dsimp only [U]
    have hOuter := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogCount
      (by norm_num : (0 : ℝ) ≤ 8)) (by positivity : 0 ≤ (s : ℝ)^6)
    have hInner := mul_le_mul_of_nonneg_left (mul_le_mul hBR hF' hF hRoot)
      (by positivity : 0 ≤ (s : ℝ)^2)
    exact mul_le_mul hOuter hInner (by positivity) (by positivity)
  let V := N 0*N 1*N 2
  have hV : 0 ≤ V := mul_nonneg (mul_nonneg (hN 0).le (hN 1).le) (hN 2).le
  have hScale : ‖actualCompletedExtractionScale Q R s N‖ =
      (V/((Q*R*s : ℕ) : ℝ)^3)*(16*(Q : ℝ)*R) := by
    have hbase : 0 ≤ V/((Q*R*s : ℕ) : ℝ)^3 := div_nonneg hV (by positivity)
    change ‖((V/((Q*R*s : ℕ) : ℝ)^3 : ℝ) : ℂ)*(16*(Q : ℂ)*R)‖ = _
    have h16 : ‖(16 : ℂ)‖ = (16 : ℝ) := by
      exact_mod_cast Complex.norm_natCast 16
    simp only [norm_mul, Complex.norm_of_nonneg hbase, Complex.norm_natCast, h16]
  calc
    _ ≤ _ := hCongr
    _ ≤ ‖actualCompletedExtractionScale Q R s N‖ *
        ((8*(cLog*J)*(s : ℝ)^6*((s : ℝ)^2*(Root*(Sem*(8*J^3)))))*J^250) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hU' hLR (by positivity) (by positivity)) (norm_nonneg _)
    _ = _ := by
      have hQ' : (Q : ℝ) ≠ 0 := (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hQ)).ne'
      have hR'' : (R : ℝ) ≠ 0 := (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hR)).ne'
      have hs' : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos s)).ne'
      rw [hScale]
      simp only [V,Root,Sem,J,Nat.cast_mul]
      field_simp [hQ',hR'',hs'] <;> ring
end
end H1Tail.TypeIII
end
end

end TypeIIIMovingCompletion
open Filter Finset Real
open scoped Classical Topology BigOperators
open scoped SchwartzMap FourierTransform

open Filter Finset Real
open scoped Classical Topology BigOperators SchwartzMap FourierTransform
open TypeIIIMovingCompletion.H1Tail.TypeIII
set_option maxRecDepth 6000 in
set_option maxHeartbeats 7500000 in
theorem completionFromEulerAndPair (hJoint : TypeIIIMovingCompletion.CompletionData) :
  ∀ κ:ℝ,0<κ→κ≤1/1000→∃ C>0,
    ∀ x t d μ:ℝ,1≤x→1/3≤t→t≤2/5→d≤(2-t)/3-κ-t→μ≤κ+κ/100→
    ∀ Q R M s:ℕ,NeZero s→1≤Q→1≤R→1≤M→
    x^(t-κ/2)≤(Q:ℝ)→(Q:ℝ)≤x^t→(R:ℝ)≤x^d→(M:ℝ)≤x^μ→(s:ℝ)≤x^(κ/1000)→
    ∀ (A B D:Finset ℕ)(ψ:Fin 3→𝓢(ℝ,ℂ))(N:Fin 3→ℝ)(L:Fin 3→ℕ),
    (∀ i,0<N i)→(∀ i,(L i:ℝ)*N i≤x^(κ/1000)*(Q:ℝ)*R*s)→(∀ i,L i≤Q)→
    x≤x^(κ/1000)*(M:ℝ)*N 0*N 1*N 2→
    (∀ r∈B,0<r∧r≤R∧Squarefree r)→(∀ r∈B,(R:ℝ)/2≤(r:ℝ))→(∀ r∈B,r.Coprime s)→
    (∀ q∈A,q.Prime∧q≤Q∧(Q:ℝ)/2≤(q:ℝ))→(∀ q∈A,q.Coprime s)→
    (∀ q∈A,∀ r∈B,q.Coprime r)→(∀ q∈A,∀ i,L i<q)→(∀ m∈D,0< m∧m≤M)→
    ∀ c:ℕ→ℕ→ℕ→ℂ,(∀ q∈A,∀ r∈B,∀ m∈D,‖c q r m‖≤1)→
    let F(i:Fin 3):=𝓕 (ψ i);
    let J(i:Fin 3):=1+SchwartzMap.seminorm ℂ 0 0 (F i)+SchwartzMap.seminorm ℂ 1 1 (F i);
    let T (i:Fin 3):=(Icc (-(L i:ℤ)) (L i:ℤ)).filter (· ≠ 0);
    ‖∑ q∈A,∑ r∈B,∑ m∈D,c q r m*
    (let w:=q*r*s;
    if h:0<w∧Nat.Coprime 2 w∧m.Coprime w then
    letI : NeZero w:=⟨h.1.ne'⟩;
    let a:= -(ZMod.unitOfCoprime 2 h.2.1)*(ZMod.unitOfCoprime m h.2.2)⁻¹;
    ((N 0*N 1*N 2/(w:ℝ)^3:ℝ):ℂ)*
    ∑ b∈T 0,∑ d∈T 1,∑ e∈T 2,
    (F 0 (N 0/w*b)*(F 1 (N 1/w*d)*F 2 (N 2/w*e)))*
    ∑ u:(ZMod w)ˣ,∑ v:(ZMod w)ˣ,
    ZMod.stdAddChar ((b : ZMod w) * (u : ZMod w) + (d : ZMod w) * (v : ZMod w) +
      (↑(a * (u * v)⁻¹) : ZMod w) * (e : ZMod w))
    else 0)‖≤C*x^(-κ/8)*(N 0*N 1*N 2*(M:ℝ))*(s:ℝ)^7*(J 0*(J 1*J 2))*(1+Real.log x)^254 := by
  intro κ hκ hκmax
  obtain ⟨C,hC,h⟩ := actualMarkedTypeIIICompletedCongruence_power hJoint hκ hκmax
  refine ⟨C,hC,?_⟩
  intro x t d μ hx ht ht' hd hμ Q R M s hs
  letI : NeZero s := hs
  exact h hx ht ht' hd hμ Q R M s
end

section
/-!
The squarefree zero-factor bound by a product of gcds.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace TypeIIIMovingEuler
namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
/- H1BTypeIIICompletionCRT -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
variable {m n : ℕ}
private theorem stdAddChar_lift_fst [NeZero m] [NeZero n] [NeZero (m*n)] (u : ℕ) :
    ZMod.stdAddChar (↑(n*u) : ZMod (m*n)) = ZMod.stdAddChar (u : ZMod m) := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  simp only [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  simp only [Nat.cast_mul]
  congr 1
  field_simp [hm, hn] <;> ring
private theorem stdAddChar_lift_snd [NeZero m] [NeZero n] [NeZero (m*n)] (u : ℕ) :
    ZMod.stdAddChar (↑(m*u) : ZMod (m*n)) = ZMod.stdAddChar (u : ZMod n) := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  simp only [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  simp only [Nat.cast_mul]
  congr 1
  field_simp [hm, hn] <;> ring
theorem stdAddChar_crt [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (z : ZMod (m*n)) :
    ZMod.stdAddChar z =
      ZMod.stdAddChar ((ZMod.chineseRemainder h z).1 * (n : ZMod m)⁻¹) *
      ZMod.stdAddChar ((ZMod.chineseRemainder h z).2 * (m : ZMod n)⁻¹) := by
  let e := ZMod.chineseRemainder h
  let x := (e z).1 * (n : ZMod m)⁻¹
  let y := (e z).2 * (m : ZMod n)⁻¹
  have hx : (n : ZMod m)*x = (e z).1 := by
    calc
      _ = (e z).1 * ((n : ZMod m) * (n : ZMod m)⁻¹) := by dsimp only [x]; ac_rfl
      _ = _ := by rw [ZMod.coe_mul_inv_eq_one n h.symm, mul_one]
  have hy : (m : ZMod n)*y = (e z).2 := by
    calc
      _ = (e z).2 * ((m : ZMod n) * (m : ZMod n)⁻¹) := by dsimp only [y]; ac_rfl
      _ = _ := by rw [ZMod.coe_mul_inv_eq_one m h, mul_one]
  have hz : z = (↑(n*x.val) : ZMod (m*n)) + (↑(m*y.val) : ZMod (m*n)) := by
    apply e.injective
    simp only [map_add, map_mul, map_natCast, Nat.cast_mul]
    apply Prod.ext
    · change (e z).1 = (n : ZMod m) * (x.val : ZMod m) + (m : ZMod m) * (y.val : ZMod m)
      simpa only [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero] using hx.symm
    · change (e z).2 = (n : ZMod n) * (x.val : ZMod n) + (m : ZMod n) * (y.val : ZMod n)
      simpa only [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, zero_add] using hy.symm
  calc
    ZMod.stdAddChar z =
      ZMod.stdAddChar (↑(n*x.val) : ZMod (m*n)) *
        ZMod.stdAddChar (↑(m*y.val) : ZMod (m*n)) := by
      rw [← AddChar.map_add_eq_mul, ← hz]
    _ = _ := by
      simp only [stdAddChar_lift_fst, stdAddChar_lift_snd, ZMod.natCast_zmod_val, x, y, e]
def completedUnitsCRT (h : m.Coprime n) : (ZMod (m*n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits
theorem completedUnitsCRT_fst (h : m.Coprime n) (b : (ZMod (m*n))ˣ) :
    (↑(completedUnitsCRT h b).1 : ZMod m) =
      (ZMod.chineseRemainder h (b : ZMod (m*n))).1 := rfl
theorem completedUnitsCRT_snd (h : m.Coprime n) (b : (ZMod (m*n))ˣ) :
    (↑(completedUnitsCRT h b).2 : ZMod n) =
      (ZMod.chineseRemainder h (b : ZMod (m*n))).2 := rfl
end H1Tail.TypeIII
end
end
/- H1BTypeIIIThreeAxis -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
variable {n : ℕ} [NeZero n]
def threeAxisTransform (a : (ZMod n)ˣ) (h₁ h₂ h₃ : ZMod n) : ℂ :=
  ∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ,
    ZMod.stdAddChar (h₁ * (u : ZMod n) + h₂ * (v : ZMod n) +
      (↑(a * (u*v)⁻¹) : ZMod n) * h₃)
def unitRamanujan (h : ZMod n) : ℂ :=
  ∑ u : (ZMod n)ˣ, ZMod.stdAddChar (h * (u : ZMod n))
theorem threeAxisTransform_last_zero (a : (ZMod n)ˣ) (h₁ h₂ : ZMod n) :
    threeAxisTransform a h₁ h₂ 0 = unitRamanujan h₁ * unitRamanujan h₂ := by
  simp only [threeAxisTransform, unitRamanujan, mul_zero, add_zero,
    AddChar.map_add_eq_mul, sum_mul, mul_sum]
  exact Finset.sum_comm
theorem threeAxisTransform_swap_first_two (a : (ZMod n)ˣ) (h₁ h₂ h₃ : ZMod n) :
    threeAxisTransform a h₁ h₂ h₃ = threeAxisTransform a h₂ h₁ h₃ := by
  unfold threeAxisTransform
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  rw [add_comm (h₁ * (u : ZMod n)), mul_comm u v]
theorem threeAxisTransform_swap_first_last (a : (ZMod n)ˣ) (h₁ h₂ h₃ : ZMod n) :
    threeAxisTransform a h₁ h₂ h₃ = threeAxisTransform a h₃ h₂ h₁ := by
  let z (v u : (ZMod n)ˣ) := a * (u*v)⁻¹
  have hz (v u : (ZMod n)ˣ) : z v (z v u) = u := by
    dsimp only [z]
    calc
      _ = a * (v⁻¹ * ((u*v) * a⁻¹)) := by simp only [mul_inv_rev, inv_inv]
      _ = (a*a⁻¹) * (v⁻¹*v) * u := by ac_rfl
      _ = _ := by simp
  unfold threeAxisTransform
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro v _
  let E : (ZMod n)ˣ ≃ (ZMod n)ˣ := ⟨z v, z v, hz v, hz v⟩
  let F (u : (ZMod n)ˣ) : ℂ :=
    ZMod.stdAddChar (h₃ * (u : ZMod n) + h₂ * (v : ZMod n) +
      (↑(z v u) : ZMod n) * h₁)
  calc
    _ = ∑ u : (ZMod n)ˣ, F (E u) := by
      apply sum_congr rfl
      intro u _
      change ZMod.stdAddChar _ =
        ZMod.stdAddChar (h₃ * (↑(z v u) : ZMod n) + h₂ * (v : ZMod n) +
          (↑(z v (z v u)) : ZMod n) * h₁)
      rw [hz]
      congr 1
      change h₁ * (u : ZMod n) + h₂ * (v : ZMod n) + (↑(z v u) : ZMod n)*h₃ = _
      ring
    _ = _ := Equiv.sum_comp E F
theorem threeAxisTransform_all_zero (a : (ZMod n)ˣ) :
    threeAxisTransform a 0 0 0 = (Fintype.card (ZMod n)ˣ : ℂ)^2 := by
  rw [threeAxisTransform_last_zero]
  simp [unitRamanujan, pow_two]
end H1Tail.TypeIII
end
end
/- H1BTypeIIIThreeAxisZeroPrime -/
section
noncomputable section
open Finset
open BombieriVinogradov.LargeSieve
namespace H1Tail.TypeIII
def threeAxisZeroCount {n : ℕ} (h₁ h₂ h₃ : ZMod n) : ℕ :=
  (if h₁ = 0 then 1 else 0) + (if h₂ = 0 then 1 else 0) + (if h₃ = 0 then 1 else 0)
theorem threeAxisZeroCount_pos {n : ℕ} (h₁ h₂ h₃ : ZMod n)
    (hz : h₁ = 0 ∨ h₂ = 0 ∨ h₃ = 0) : 0 < threeAxisZeroCount h₁ h₂ h₃ := by
  rcases hz with h | h | h <;> simp [threeAxisZeroCount, h] <;> omega
variable {p : ℕ} [Fact p.Prime]
theorem unitRamanujan_prime_eq (h : ZMod p) :
    unitRamanujan h = if h = 0 then (p : ℂ) - 1 else -1 := by
  classical
  let e : (ZMod p)ˣ ↪ ZMod p := ⟨Units.val, fun _ _ h => Units.ext h⟩
  have he : univ.map e = (univ : Finset (ZMod p)).erase 0 := by
    ext z
    simp only [mem_map, mem_univ, true_and, mem_erase, and_true]
    exact ⟨fun ⟨u, h⟩ => h ▸ u.ne_zero, fun hz => ⟨Units.mk0 z hz, rfl⟩⟩
  have hzero : (0 : ZMod p) ∈ (univ : Finset (ZMod p)) := mem_univ _
  have hsum := sum_erase_add univ (fun z : ZMod p => ZMod.stdAddChar (h * z)) hzero
  rw [← he, sum_map] at hsum
  change unitRamanujan h + ZMod.stdAddChar (h * 0) =
    ∑ z : ZMod p, ZMod.stdAddChar (h * z) at hsum
  have hfull : (∑ z : ZMod p, ZMod.stdAddChar (h * z)) =
      if h = 0 then (p : ℂ) else 0 := by
    have hshift := AddChar.sum_mulShift
      (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ)) h (ZMod.isPrimitive_stdAddChar p)
    by_cases hh : h = 0 <;> simpa [hh, ZMod.card, mul_comm] using hshift
  rw [mul_zero, AddChar.map_zero_eq_one, hfull] at hsum
  calc
    _ = (if h = 0 then (p : ℂ) else 0) - 1 := eq_sub_iff_add_eq.mpr hsum
    _ = _ := by split_ifs <;> simp
theorem threeAxisTransform_prime_eq_of_zero (a : (ZMod p)ˣ) (h₁ h₂ h₃ : ZMod p)
    (hz : h₁ = 0 ∨ h₂ = 0 ∨ h₃ = 0) :
    threeAxisTransform a h₁ h₂ h₃ =
      (-1 : ℂ) ^ (3 - threeAxisZeroCount h₁ h₂ h₃) *
        ((p : ℂ) - 1) ^ (threeAxisZeroCount h₁ h₂ h₃ - 1) := by
  have hlast (x y : ZMod p) :
      threeAxisTransform a x y 0 =
        (-1 : ℂ) ^ (3 - threeAxisZeroCount x y 0) *
          ((p : ℂ) - 1) ^ (threeAxisZeroCount x y 0 - 1) := by
    simp only [threeAxisTransform_last_zero, unitRamanujan_prime_eq]
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      norm_num [threeAxisZeroCount, hx, hy, pow_two]
  rcases hz with h | h | h
  · rw [h, threeAxisTransform_swap_first_last a 0 h₂ h₃]
    simpa only [threeAxisZeroCount, add_comm, add_left_comm, add_assoc] using hlast h₃ h₂
  · rw [h, threeAxisTransform_swap_first_two a h₁ 0 h₃,
      threeAxisTransform_swap_first_last a 0 h₁ h₃]
    simpa only [threeAxisZeroCount, add_comm, add_left_comm, add_assoc] using hlast h₃ h₁
  · simpa only [h] using hlast h₁ h₂
private theorem prime_sub_one_nonneg : 0 ≤ (p : ℝ) - 1 := by
  apply sub_nonneg.mpr
  exact_mod_cast (Fact.out : p.Prime).one_le
theorem threeAxisTransform_prime_norm_of_zero (a : (ZMod p)ˣ) (h₁ h₂ h₃ : ZMod p)
    (hz : h₁ = 0 ∨ h₂ = 0 ∨ h₃ = 0) :
    ‖threeAxisTransform a h₁ h₂ h₃‖ =
      ((p : ℝ) - 1) ^ (threeAxisZeroCount h₁ h₂ h₃ - 1) := by
  have hbase : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (prime_sub_one_nonneg (p := p))]
  rw [threeAxisTransform_prime_eq_of_zero a h₁ h₂ h₃ hz]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hbase]
theorem threeAxisTransform_prime_norm_le_of_zero (a : (ZMod p)ˣ) (h₁ h₂ h₃ : ZMod p)
    (hz : h₁ = 0 ∨ h₂ = 0 ∨ h₃ = 0) :
    ‖threeAxisTransform a h₁ h₂ h₃‖ ≤ (p : ℝ) ^ (threeAxisZeroCount h₁ h₂ h₃ - 1) := by
  rw [threeAxisTransform_prime_norm_of_zero a h₁ h₂ h₃ hz]
  exact pow_le_pow_left₀ (prime_sub_one_nonneg (p := p))
    (sub_le_self _ zero_le_one) _
private theorem prime_gcd_axis (h : ℤ) :
    ((Nat.gcd p h.natAbs : ℕ) : ℝ) = (p : ℝ) ^ (if (h : ZMod p) = 0 then 1 else 0 : ℕ) := by
  have hdiv : p ∣ h.natAbs ↔ (h : ZMod p) = 0 :=
    Int.ofNat_dvd_left.symm.trans (ZMod.intCast_zmod_eq_zero_iff_dvd h p).symm
  by_cases hh : (h : ZMod p) = 0
  · simp [hh, Nat.gcd_eq_left (hdiv.mpr hh)]
  · obtain hg | hg := (Nat.dvd_prime (Fact.out : p.Prime)).mp (Nat.gcd_dvd_left p h.natAbs)
    · simp [hh, hg]
    · exact (hh (hdiv.mp (hg ▸ Nat.gcd_dvd_right p h.natAbs))).elim
theorem threeAxisTransform_prime_norm_le_gcd (a : (ZMod p)ˣ) (h₁ h₂ h₃ : ℤ)
    (hd : (p : ℤ) ∣ h₁ * h₂ * h₃) :
    ‖threeAxisTransform a (h₁ : ZMod p) (h₂ : ZMod p) (h₃ : ZMod p)‖ ≤
      ((Nat.gcd p h₁.natAbs : ℝ) *
        (Nat.gcd p h₂.natAbs : ℝ) * (Nat.gcd p h₃.natAbs : ℝ)) / (p : ℝ) := by
  have hz : (h₁ : ZMod p) = 0 ∨ (h₂ : ZMod p) = 0 ∨ (h₃ : ZMod p) = 0 := by
    simpa only [Int.cast_mul, mul_eq_zero, or_assoc] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd (h₁ * h₂ * h₃) p).mpr hd
  let k := threeAxisZeroCount (h₁ : ZMod p) (h₂ : ZMod p) (h₃ : ZMod p)
  have hk : 0 < k := threeAxisZeroCount_pos _ _ _ hz
  have hk' : k - 1 + 1 = k := by omega
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  apply (le_div_iff₀ hp).mpr
  calc
    _ ≤ (p : ℝ) ^ (k - 1) * (p : ℝ) :=
      mul_le_mul_of_nonneg_right (threeAxisTransform_prime_norm_le_of_zero a _ _ _ hz) hp.le
    _ = (p : ℝ) ^ k := by rw [← pow_succ, hk']
    _ = _ := by simp only [k, threeAxisZeroCount, pow_add, prime_gcd_axis]
end H1Tail.TypeIII
end
end
/- H1BTypeIIIThreeAxisZeroComposite -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
variable {m n : ℕ}
theorem threeAxisTransform_crt [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (a : (ZMod (m*n))ˣ) (h₁ h₂ h₃ : ZMod (m*n)) :
    threeAxisTransform a h₁ h₂ h₃ =
      threeAxisTransform (completedUnitsCRT h a).1
        ((ZMod.chineseRemainder h h₁).1 * (n : ZMod m)⁻¹)
        ((ZMod.chineseRemainder h h₂).1 * (n : ZMod m)⁻¹)
        ((ZMod.chineseRemainder h h₃).1 * (n : ZMod m)⁻¹) *
      threeAxisTransform (completedUnitsCRT h a).2
        ((ZMod.chineseRemainder h h₁).2 * (m : ZMod n)⁻¹)
        ((ZMod.chineseRemainder h h₂).2 * (m : ZMod n)⁻¹)
        ((ZMod.chineseRemainder h h₃).2 * (m : ZMod n)⁻¹) := by
  let U := (completedUnitsCRT h).toEquiv
  let F (u v : (ZMod m)ˣ) :=
    ZMod.stdAddChar (((ZMod.chineseRemainder h h₁).1 * (n : ZMod m)⁻¹) * (u : ZMod m) +
      ((ZMod.chineseRemainder h h₂).1 * (n : ZMod m)⁻¹) * (v : ZMod m) +
      (↑((completedUnitsCRT h a).1 * (u*v)⁻¹) : ZMod m) *
        ((ZMod.chineseRemainder h h₃).1 * (n : ZMod m)⁻¹))
  let G (u v : (ZMod n)ˣ) :=
    ZMod.stdAddChar (((ZMod.chineseRemainder h h₁).2 * (m : ZMod n)⁻¹) * (u : ZMod n) +
      ((ZMod.chineseRemainder h h₂).2 * (m : ZMod n)⁻¹) * (v : ZMod n) +
      (↑((completedUnitsCRT h a).2 * (u*v)⁻¹) : ZMod n) *
        ((ZMod.chineseRemainder h h₃).2 * (m : ZMod n)⁻¹))
  let J (u v : (ZMod m)ˣ × (ZMod n)ˣ) := F u.1 v.1 * G u.2 v.2
  have hterm (u v : (ZMod (m*n))ˣ) :
      ZMod.stdAddChar (h₁ * (u : ZMod (m*n)) + h₂ * (v : ZMod (m*n)) +
        (↑(a*(u*v)⁻¹) : ZMod (m*n)) * h₃) = J (U u) (U v) := by
    have h₄ :
        (ZMod.chineseRemainder h (↑(a*(u*v)⁻¹) : ZMod (m*n))).1 =
          (↑((completedUnitsCRT h a).1 *
            ((completedUnitsCRT h u).1 * (completedUnitsCRT h v).1)⁻¹) : ZMod m) := by
      rw [← completedUnitsCRT_fst, map_mul, map_inv, map_mul]
      try rfl
    have h₅ :
        (ZMod.chineseRemainder h (↑(a*(u*v)⁻¹) : ZMod (m*n))).2 =
          (↑((completedUnitsCRT h a).2 *
            ((completedUnitsCRT h u).2 * (completedUnitsCRT h v).2)⁻¹) : ZMod n) := by
      rw [← completedUnitsCRT_snd, map_mul, map_inv, map_mul]
      try rfl
    rw [stdAddChar_crt h]
    simp only [map_add, map_mul, Prod.fst_add, Prod.fst_mul, Prod.snd_add, Prod.snd_mul, h₄, h₅]
    rw [← completedUnitsCRT_fst h u, ← completedUnitsCRT_fst h v,
      ← completedUnitsCRT_snd h u, ← completedUnitsCRT_snd h v]
    have hU (x : (ZMod (m*n))ˣ) : U x = completedUnitsCRT h x := rfl
    simp only [J, hU, F, G]
    congr 1 <;> congr 1 <;> ring
  calc
    _ = ∑ u : (ZMod (m*n))ˣ, ∑ v : (ZMod (m*n))ˣ, J (U u) (U v) := by
      unfold threeAxisTransform
      simp_rw [hterm]
    _ = ∑ u : (ZMod (m*n))ˣ, ∑ v : (ZMod m)ˣ × (ZMod n)ˣ, J (U u) v :=
      sum_congr rfl fun u _ => Equiv.sum_comp U (J (U u))
    _ = ∑ u : (ZMod m)ˣ × (ZMod n)ˣ, ∑ v : (ZMod m)ˣ × (ZMod n)ˣ, J u v :=
      Equiv.sum_comp U (fun u => ∑ v, J u v)
    _ = _ := by
      change (∑ u : (ZMod m)ˣ × (ZMod n)ˣ, ∑ v : (ZMod m)ˣ × (ZMod n)ˣ,
        F u.1 v.1 * G u.2 v.2) =
          (∑ u : (ZMod m)ˣ, ∑ v : (ZMod m)ˣ, F u v) *
          (∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ, G u v)
      simp_rw [Fintype.sum_prod_type]
      calc
        _ = ∑ u : (ZMod m)ˣ, ∑ u' : (ZMod n)ˣ,
            (∑ v : (ZMod m)ˣ, F u v) * (∑ v' : (ZMod n)ˣ, G u' v') := by
          simp_rw [sum_mul, mul_sum]
        _ = _ := by rw [sum_mul]; simp_rw [mul_sum]
private theorem scaledAxis_fst (h : m.Coprime n) (c : (ZMod (m*n))ˣ) (H : ℤ) :
    (ZMod.chineseRemainder h ((c : ZMod (m*n)) * (H : ZMod (m*n)))).1 * (n : ZMod m)⁻¹ =
      (↑((completedUnitsCRT h c).1 * (ZMod.unitOfCoprime n h.symm)⁻¹) : ZMod m) *
        (H : ZMod m) := by
  rw [map_mul, Prod.fst_mul, ← completedUnitsCRT_fst h c, map_intCast]
  simp only [Units.val_mul, ← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime]
  change ((completedUnitsCRT h c).1 : ZMod m) * (H : ZMod m) * (n : ZMod m)⁻¹ =
    ((completedUnitsCRT h c).1 : ZMod m) * (n : ZMod m)⁻¹ * (H : ZMod m)
  ring
private theorem scaledAxis_snd (h : m.Coprime n) (c : (ZMod (m*n))ˣ) (H : ℤ) :
    (ZMod.chineseRemainder h ((c : ZMod (m*n)) * (H : ZMod (m*n)))).2 * (m : ZMod n)⁻¹ =
      (↑((completedUnitsCRT h c).2 * (ZMod.unitOfCoprime m h)⁻¹) : ZMod n) *
        (H : ZMod n) := by
  rw [map_mul, Prod.snd_mul, ← completedUnitsCRT_snd h c, map_intCast]
  simp only [Units.val_mul, ← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime]
  change ((completedUnitsCRT h c).2 : ZMod n) * (H : ZMod n) * (m : ZMod n)⁻¹ =
    ((completedUnitsCRT h c).2 : ZMod n) * (m : ZMod n)⁻¹ * (H : ZMod n)
  ring
theorem threeAxisTransform_crt_scaled [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (a c : (ZMod (m*n))ˣ) (h₁ h₂ h₃ : ℤ) :
    let cL := (completedUnitsCRT h c).1 * (ZMod.unitOfCoprime n h.symm)⁻¹
    let cR := (completedUnitsCRT h c).2 * (ZMod.unitOfCoprime m h)⁻¹
    threeAxisTransform a ((c : ZMod (m*n)) * (h₁ : ZMod (m*n)))
      ((c : ZMod (m*n)) * (h₂ : ZMod (m*n))) ((c : ZMod (m*n)) * (h₃ : ZMod (m*n))) =
      threeAxisTransform (completedUnitsCRT h a).1
        ((cL : ZMod m) * (h₁ : ZMod m)) ((cL : ZMod m) * (h₂ : ZMod m))
        ((cL : ZMod m) * (h₃ : ZMod m)) *
      threeAxisTransform (completedUnitsCRT h a).2
        ((cR : ZMod n) * (h₁ : ZMod n)) ((cR : ZMod n) * (h₂ : ZMod n))
        ((cR : ZMod n) * (h₃ : ZMod n)) := by
  dsimp only
  rw [threeAxisTransform_crt h]
  simp only [scaledAxis_fst h, scaledAxis_snd h]
private theorem threeAxisTransform_one (a : (ZMod 1)ˣ) (h₁ h₂ h₃ : ZMod 1) :
    threeAxisTransform a h₁ h₂ h₃ = 1 := by
  letI : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  letI : Unique (ZMod 1)ˣ := ⟨⟨1⟩, fun u => Units.ext (Subsingleton.elim _ _)⟩
  have hzero (h : ZMod 1) : h = 0 := Subsingleton.elim _ _
  rw [hzero h₁, hzero h₂, hzero h₃, threeAxisTransform_all_zero]
  simp [Fintype.card_unique]
private theorem threeAxisTransform_prime_scaled_norm {p : ℕ} [Fact p.Prime]
    (a c : (ZMod p)ˣ) (h₁ h₂ h₃ : ℤ) (hd : (p : ℤ) ∣ h₁ * h₂ * h₃) :
    ‖threeAxisTransform a ((c : ZMod p) * (h₁ : ZMod p))
      ((c : ZMod p) * (h₂ : ZMod p)) ((c : ZMod p) * (h₃ : ZMod p))‖ =
      ‖threeAxisTransform a (h₁ : ZMod p) (h₂ : ZMod p) (h₃ : ZMod p)‖ := by
  have hz : (h₁ : ZMod p) = 0 ∨ (h₂ : ZMod p) = 0 ∨ (h₃ : ZMod p) = 0 := by
    simpa only [Int.cast_mul, mul_eq_zero, or_assoc] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd (h₁ * h₂ * h₃) p).mpr hd
  have hunit (x : ZMod p) : (c : ZMod p) * x = 0 ↔ x = 0 := by
    simp only [mul_eq_zero, c.ne_zero, false_or]
  have hzc : (c : ZMod p) * (h₁ : ZMod p) = 0 ∨ (c : ZMod p) * (h₂ : ZMod p) = 0 ∨
      (c : ZMod p) * (h₃ : ZMod p) = 0 := by simpa only [hunit] using hz
  rw [threeAxisTransform_prime_norm_of_zero a _ _ _ hzc,
    threeAxisTransform_prime_norm_of_zero a _ _ _ hz]
  simp only [threeAxisZeroCount, hunit]
private theorem threeAxisTransform_norm_mul_le_product_of_primes (s : Finset ℕ) :
    (∀ p ∈ s, p.Prime) →
    ∀ {d : ℕ} [NeZero d], d = ∏ p ∈ s, p →
      ∀ (a c : (ZMod d)ˣ) (h₁ h₂ h₃ : ℤ), (d : ℤ) ∣ h₁ * h₂ * h₃ →
        ‖threeAxisTransform a ((c : ZMod d) * (h₁ : ZMod d))
          ((c : ZMod d) * (h₂ : ZMod d)) ((c : ZMod d) * (h₃ : ZMod d))‖ * (d : ℝ) ≤
          (Nat.gcd d h₁.natAbs : ℝ) * (Nat.gcd d h₂.natAbs : ℝ) * (Nat.gcd d h₃.natAbs : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro _ d _ he a c h₁ h₂ h₃ _
      simp only [prod_empty] at he
      subst d
      rw [threeAxisTransform_one]
      simp
  | @insert p s hps ih =>
      intro hs d _ he a c h₁ h₂ h₃ hd
      rw [prod_insert hps] at he
      subst d
      let n := ∏ q ∈ s, q
      have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
      letI : Fact p.Prime := ⟨hs p (mem_insert_self _ _)⟩
      letI : NeZero n := ⟨(Finset.prod_pos fun q hq => (hs' q hq).pos).ne'⟩
      have hpn : p.Coprime n := Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes Fact.out (hs' q hq)).2 fun e => hps (e.symm ▸ hq)
      let cL := (completedUnitsCRT hpn c).1 * (ZMod.unitOfCoprime n hpn.symm)⁻¹
      let cR := (completedUnitsCRT hpn c).2 * (ZMod.unitOfCoprime p hpn)⁻¹
      let FL := threeAxisTransform (completedUnitsCRT hpn a).1
        ((cL : ZMod p) * (h₁ : ZMod p)) ((cL : ZMod p) * (h₂ : ZMod p))
        ((cL : ZMod p) * (h₃ : ZMod p))
      let FR := threeAxisTransform (completedUnitsCRT hpn a).2
        ((cR : ZMod n) * (h₁ : ZMod n)) ((cR : ZMod n) * (h₂ : ZMod n))
        ((cR : ZMod n) * (h₃ : ZMod n))
      have hpD : (p : ℤ) ∣ h₁ * h₂ * h₃ :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (show p ∣ p*n from ⟨n, rfl⟩)) hd
      have hnD : (n : ℤ) ∣ h₁ * h₂ * h₃ :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (show n ∣ p*n from ⟨p, Nat.mul_comm p n⟩)) hd
      have hp₀ : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have hL : ‖FL‖ * (p : ℝ) ≤
          (Nat.gcd p h₁.natAbs : ℝ) * (Nat.gcd p h₂.natAbs : ℝ) * (Nat.gcd p h₃.natAbs : ℝ) := by
        change ‖threeAxisTransform (completedUnitsCRT hpn a).1
          ((cL : ZMod p) * (h₁ : ZMod p)) ((cL : ZMod p) * (h₂ : ZMod p))
          ((cL : ZMod p) * (h₃ : ZMod p))‖ * (p : ℝ) ≤ _
        rw [threeAxisTransform_prime_scaled_norm _ cL h₁ h₂ h₃ hpD]
        exact (le_div_iff₀ hp₀).mp
          (threeAxisTransform_prime_norm_le_gcd (completedUnitsCRT hpn a).1 h₁ h₂ h₃ hpD)
      have hR : ‖FR‖ * (n : ℝ) ≤
          (Nat.gcd n h₁.natAbs : ℝ) * (Nat.gcd n h₂.natAbs : ℝ) * (Nat.gcd n h₃.natAbs : ℝ) :=
        ih hs' (d := n) rfl (completedUnitsCRT hpn a).2 cR h₁ h₂ h₃ hnD
      change ‖threeAxisTransform a ((c : ZMod (p*n)) * (h₁ : ZMod (p*n)))
        ((c : ZMod (p*n)) * (h₂ : ZMod (p*n))) ((c : ZMod (p*n)) * (h₃ : ZMod (p*n)))‖ *
          ((p*n : ℕ) : ℝ) ≤ _
      have hcrt : threeAxisTransform a ((c : ZMod (p*n)) * (h₁ : ZMod (p*n)))
          ((c : ZMod (p*n)) * (h₂ : ZMod (p*n))) ((c : ZMod (p*n)) * (h₃ : ZMod (p*n))) =
            FL * FR := threeAxisTransform_crt_scaled hpn a c h₁ h₂ h₃
      calc
        _ = (‖FL‖ * (p : ℝ)) * (‖FR‖ * (n : ℝ)) := by
          rw [hcrt, norm_mul, Nat.cast_mul]
          ring
        _ ≤ ((Nat.gcd p h₁.natAbs : ℝ) * (Nat.gcd p h₂.natAbs : ℝ) * (Nat.gcd p h₃.natAbs : ℝ)) *
            ((Nat.gcd n h₁.natAbs : ℝ) * (Nat.gcd n h₂.natAbs : ℝ) * (Nat.gcd n h₃.natAbs : ℝ)) :=
          mul_le_mul hL hR (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) (by positivity)
        _ = _ := by
          change _ = (Nat.gcd (p*n) h₁.natAbs : ℝ) *
            (Nat.gcd (p*n) h₂.natAbs : ℝ) * (Nat.gcd (p*n) h₃.natAbs : ℝ)
          rw [hpn.mul_gcd h₁.natAbs, hpn.mul_gcd h₂.natAbs, hpn.mul_gcd h₃.natAbs]
          simp only [Nat.cast_mul]
          ring
theorem threeAxisTransform_squarefree_scaled_norm_le_gcd {d : ℕ} [NeZero d] (hs : Squarefree d)
    (a c : (ZMod d)ˣ) (h₁ h₂ h₃ : ℤ) (hd : (d : ℤ) ∣ h₁ * h₂ * h₃) :
    ‖threeAxisTransform a ((c : ZMod d) * (h₁ : ZMod d))
      ((c : ZMod d) * (h₂ : ZMod d)) ((c : ZMod d) * (h₃ : ZMod d))‖ ≤
      ((Nat.gcd d h₁.natAbs : ℝ) * (Nat.gcd d h₂.natAbs : ℝ) * (Nat.gcd d h₃.natAbs : ℝ)) /
        (d : ℝ) := by
  have hd₀ : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (NeZero.pos d)
  exact (le_div_iff₀ hd₀).mpr (threeAxisTransform_norm_mul_le_product_of_primes d.primeFactors
    (fun _ h => Nat.prime_of_mem_primeFactors h) (Nat.prod_primeFactors_of_squarefree hs).symm
    a c h₁ h₂ h₃ hd)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualRemovedSquarefree -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
def removedPrimeZeroFactor (p : ℕ) (F₁ F₂ F₃ : ℤ) : ℂ :=
  let z := threeAxisZeroCount (F₁ : ZMod p) (F₂ : ZMod p) (F₃ : ZMod p)
  (-1 : ℂ)^(3-z)*((p : ℂ)-1)^(z-1)
def removedSquarefreeFactor (D : ℕ) (F₁ F₂ F₃ : ℤ) : ℂ :=
  ∏ p ∈ D.primeFactors, removedPrimeZeroFactor p F₁ F₂ F₃
private theorem threeAxisTransform_unitModulus (a : (ZMod 1)ˣ) (h₁ h₂ h₃ : ZMod 1) :
    threeAxisTransform a h₁ h₂ h₃ = 1 := by
  letI : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  letI : Unique (ZMod 1)ˣ := ⟨⟨1⟩, fun u => Units.ext (Subsingleton.elim _ _)⟩
  have hzero (h : ZMod 1) : h = 0 := Subsingleton.elim _ _
  rw [hzero h₁, hzero h₂, hzero h₃, threeAxisTransform_all_zero]
  simp [Fintype.card_unique]
private theorem removePrimeFactor_eq_of_zero_pattern {p : ℕ} [Fact p.Prime]
    (a c : (ZMod p)ˣ) (H₁ H₂ H₃ F₁ F₂ F₃ : ℤ)
    (hD : (p : ℤ) ∣ H₁*H₂*H₃)
    (h₁ : (H₁ : ZMod p) = 0 ↔ (F₁ : ZMod p) = 0)
    (h₂ : (H₂ : ZMod p) = 0 ↔ (F₂ : ZMod p) = 0)
    (h₃ : (H₃ : ZMod p) = 0 ↔ (F₃ : ZMod p) = 0) :
    threeAxisTransform a ((c : ZMod p)*(H₁ : ZMod p))
      ((c : ZMod p)*(H₂ : ZMod p)) ((c : ZMod p)*(H₃ : ZMod p)) =
        removedPrimeZeroFactor p F₁ F₂ F₃ := by
  have hzero : (H₁ : ZMod p) = 0 ∨ (H₂ : ZMod p) = 0 ∨ (H₃ : ZMod p) = 0 := by
    simpa only [Int.cast_mul, mul_eq_zero, or_assoc] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd (H₁*H₂*H₃) p).mpr hD
  have hmul (x : ZMod p) : (c : ZMod p)*x = 0 ↔ x = 0 := by
    simp only [mul_eq_zero, c.ne_zero, false_or]
  have hzero' : (c : ZMod p)*(H₁ : ZMod p) = 0 ∨ (c : ZMod p)*(H₂ : ZMod p) = 0 ∨
      (c : ZMod p)*(H₃ : ZMod p) = 0 := by simpa only [hmul] using hzero
  rw [threeAxisTransform_prime_eq_of_zero a _ _ _ hzero']
  simp only [removedPrimeZeroFactor, threeAxisZeroCount, hmul, h₁, h₂, h₃]
private theorem removeSquarefreeFactor_eq_product (S : Finset ℕ) :
    (∀ p ∈ S, p.Prime) → ∀ {d : ℕ} [NeZero d], d = ∏ p ∈ S, p →
      ∀ (a c : (ZMod d)ˣ) (H₁ H₂ H₃ F₁ F₂ F₃ : ℤ),
        (d : ℤ) ∣ H₁*H₂*H₃ →
        (∀ p ∈ S, ((H₁ : ZMod p) = 0 ↔ (F₁ : ZMod p) = 0) ∧
          ((H₂ : ZMod p) = 0 ↔ (F₂ : ZMod p) = 0) ∧
          ((H₃ : ZMod p) = 0 ↔ (F₃ : ZMod p) = 0)) →
        threeAxisTransform a ((c : ZMod d)*(H₁ : ZMod d))
          ((c : ZMod d)*(H₂ : ZMod d)) ((c : ZMod d)*(H₃ : ZMod d)) =
          ∏ p ∈ S, removedPrimeZeroFactor p F₁ F₂ F₃ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro _ d _ hd a c H₁ H₂ H₃ F₁ F₂ F₃ _ _
      simp only [prod_empty] at hd
      subst d
      simp only [threeAxisTransform_unitModulus, prod_empty]
  | @insert p S hpS ih =>
      intro hprime d _ hd a c H₁ H₂ H₃ F₁ F₂ F₃ hD hPat
      rw [prod_insert hpS] at hd
      subst d
      let n := ∏ q ∈ S, q
      have hprime' : ∀ q ∈ S, q.Prime := fun q hq => hprime q (mem_insert_of_mem hq)
      letI : Fact p.Prime := ⟨hprime p (mem_insert_self _ _)⟩
      letI : NeZero n := ⟨(Finset.prod_pos fun q hq => (hprime' q hq).pos).ne'⟩
      have hpn : p.Coprime n := Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes Fact.out (hprime' q hq)).2 (fun he => hpS (he.symm ▸ hq))
      let cL := (completedUnitsCRT hpn c).1*(ZMod.unitOfCoprime n hpn.symm)⁻¹
      let cR := (completedUnitsCRT hpn c).2*(ZMod.unitOfCoprime p hpn)⁻¹
      have hpD : (p : ℤ) ∣ H₁*H₂*H₃ :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (show p ∣ p*n from ⟨n,rfl⟩)) hD
      have hnD : (n : ℤ) ∣ H₁*H₂*H₃ :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (show n ∣ p*n from ⟨p,Nat.mul_comm p n⟩)) hD
      have hpp := hPat p (mem_insert_self _ _)
      have hL := removePrimeFactor_eq_of_zero_pattern (completedUnitsCRT hpn a).1 cL
        H₁ H₂ H₃ F₁ F₂ F₃ hpD hpp.1 hpp.2.1 hpp.2.2
      have hR := ih hprime' (d := n) rfl (completedUnitsCRT hpn a).2 cR
        H₁ H₂ H₃ F₁ F₂ F₃ hnD (fun q hq => hPat q (mem_insert_of_mem hq))
      rw [prod_insert hpS, threeAxisTransform_crt_scaled hpn a c H₁ H₂ H₃]
      exact congrArg₂ (· * ·) hL hR
theorem threeAxisTransform_squarefree_eq_removedFactor {D : ℕ} [NeZero D] (hSf : Squarefree D)
    (a c : (ZMod D)ˣ) (H₁ H₂ H₃ F₁ F₂ F₃ : ℤ)
    (hD : (D : ℤ) ∣ H₁*H₂*H₃)
    (hPat : ∀ p ∈ D.primeFactors, ((H₁ : ZMod p) = 0 ↔ (F₁ : ZMod p) = 0) ∧
      ((H₂ : ZMod p) = 0 ↔ (F₂ : ZMod p) = 0) ∧ ((H₃ : ZMod p) = 0 ↔ (F₃ : ZMod p) = 0)) :
    threeAxisTransform a ((c : ZMod D)*(H₁ : ZMod D))
      ((c : ZMod D)*(H₂ : ZMod D)) ((c : ZMod D)*(H₃ : ZMod D)) =
        removedSquarefreeFactor D F₁ F₂ F₃ :=
  removeSquarefreeFactor_eq_product D.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (Nat.prod_primeFactors_of_squarefree hSf).symm a c H₁ H₂ H₃ F₁ F₂ F₃ hD hPat
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualDyadicReturn -/
section
noncomputable section
open Finset
open scoped SchwartzMap FourierTransform
namespace H1Tail.TypeIII
theorem removedSquarefreeFactor_norm_le_gcd {D : ℕ} [NeZero D] (hSf : Squarefree D)
    (F₁ F₂ F₃ : ℕ) (hD : D ∣ F₁*F₂*F₃) :
    ‖removedSquarefreeFactor D (F₁ : ℤ) (F₂ : ℤ) (F₃ : ℤ)‖ ≤
      (Nat.gcd F₁ D : ℝ)*(Nat.gcd F₂ D : ℝ)*(Nat.gcd F₃ D : ℝ)/(D : ℝ) := by
  have hd : (D : ℤ) ∣ (F₁ : ℤ)*(F₂ : ℤ)*(F₃ : ℤ) := by exact_mod_cast hD
  rw [← threeAxisTransform_squarefree_eq_removedFactor hSf 1 1 (F₁ : ℤ) (F₂ : ℤ) (F₃ : ℤ)
    (F₁ : ℤ) (F₂ : ℤ) (F₃ : ℤ) hd (fun _ _ => ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩)]
  simpa only [Int.natAbs_natCast, Nat.gcd_comm] using
    threeAxisTransform_squarefree_scaled_norm_le_gcd hSf 1 1
      (F₁ : ℤ) (F₂ : ℤ) (F₃ : ℤ) hd
end H1Tail.TypeIII
end
end

end TypeIIIMovingEuler
set_option maxRecDepth 6000 in
set_option maxHeartbeats 7500000 in
theorem movingTerminal_SquarefreeEulerFactor :
∀ D:ℕ,NeZero D→Squarefree D→∀ a b c:ℕ,D∣a*b*c→
  ‖∏ p∈D.primeFactors,
  let e(t:ℕ):ℕ:=if ((t:ℤ):ZMod p)=0 then 1 else 0;
  let z:=e a+e b+e c;
  (-1:ℂ)^(3-z)*((p:ℂ)-1)^(z-1)‖≤
  (a.gcd D:ℝ)*(b.gcd D:ℝ)*(c.gcd D:ℝ)/(D:ℝ) := by
  intro D h hSf
  letI : NeZero D := h
  exact TypeIIIMovingEuler.H1Tail.TypeIII.removedSquarefreeFactor_norm_le_gcd hSf
end

open Filter Finset Real
open scoped Classical Topology BigOperators SchwartzMap FourierTransform
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro pairMass
  exact ShortCompletion127.uniform_of_estimate
    (completionFromEulerAndPair ⟨movingTerminal_SquarefreeEulerFactor, pairMass⟩)

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
