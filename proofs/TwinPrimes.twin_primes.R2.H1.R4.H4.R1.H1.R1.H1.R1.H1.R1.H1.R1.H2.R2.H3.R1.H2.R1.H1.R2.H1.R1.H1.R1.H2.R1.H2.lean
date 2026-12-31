import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1
import Mathlib

section
/-!
Use divisor growth and the complete nonzero Fourier sum to estimate a weighted cell.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace TypeIIIMovingCore
section
open Filter Finset Real
open scoped Classical Topology BigOperators
open scoped SchwartzMap FourierTransform
private structure CoreData : Prop where
  dpow : ∀ k:ℕ,∀ {ε K d:ℝ},0<ε→0<K→0≤d→∃ C>0,∀ {x:ℝ},1≤x→∀ {n:ℕ},0<n→
    (n:ℝ)≤K*x^d→(n.divisors.card:ℝ)^k≤C*x^ε
  poisson : ∀ κ:ℝ,0<κ→κ≤1/1000→∃ C>0,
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
    else 0)‖≤C*x^(-κ/8)*(N 0*N 1*N 2*(M:ℝ))*(s:ℝ)^7*(J 0*(J 1*J 2))*(1+Real.log x)^254
end
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
namespace H1Transfer.TwoDivisor
end H1Transfer.TwoDivisor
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
def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k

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
/- H1BTypeIIICompletionSchwartz -/
section
noncomputable section
open Finset
open scoped SchwartzMap FourierTransform
namespace H1Tail.TypeIII
private def completionSchwartzDilate (ψ : 𝓢(ℝ, ℂ)) (M : ℝ) (hM : 0 < M) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 M⁻¹ (inv_ne_zero hM.ne'))) ψ
private theorem completionSchwartzDilate_apply (ψ : 𝓢(ℝ, ℂ)) (M : ℝ)
    (hM : 0 < M) (x : ℝ) :
    completionSchwartzDilate ψ M hM x = ψ (x/M) := by
  change ψ (x*M⁻¹) = _
  rw [div_eq_mul_inv]
private theorem completionSchwartzDilate_fourier (ψ : 𝓢(ℝ, ℂ)) {M : ℝ}
    (hM : 0 < M) (w : ℝ) :
    (𝓕 (fun x : ℝ => ψ (x/M))) w = M • (𝓕 ψ) (M*w) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq, Real.fourier_real_eq]
  have hphase (x : ℝ) : x/M*(M*w) = x*w := by
    field_simp [hM.ne'] <;> ring
  calc
    _ = ∫ x : ℝ, Real.fourierChar (-(x/M*(M*w))) • ψ (x/M) := by
      simp only [hphase]
    _ = |M| • ∫ x : ℝ, Real.fourierChar (-(x*(M*w))) • ψ x :=
      MeasureTheory.Measure.integral_comp_div
        (fun x : ℝ => Real.fourierChar (-(x*(M*w))) • ψ x) M
    _ = _ := by rw [abs_of_pos hM]
theorem scaledSchwartz_poisson_rescaled (ψ : 𝓢(ℝ, ℂ)) {M D : ℝ}
    (hM : 0 < M) (hD : 0 < D) (b : ℝ) :
    (∑' z : ℤ, ψ ((b+D*z)/M)) =
      ∑' ℓ : ℤ, (M/D) • (𝓕 ψ) ((M/D)*ℓ) * fourier ℓ (b/D : UnitAddCircle) := by
  have hMD : 0 < M/D := div_pos hM hD
  have hscale (z : ℤ) :
      (b/D+(z : ℝ))/(M/D) = (b+D*z)/M := by
    field_simp [hD.ne',hM.ne'] <;> ring
  convert (completionSchwartzDilate ψ (M/D) hMD).tsum_eq_tsum_fourier (b/D) using 1
  · apply tsum_congr
    intro z
    simp only [completionSchwartzDilate_apply, hscale]
  · apply tsum_congr
    intro ℓ
    rw [SchwartzMap.fourier_coe (completionSchwartzDilate ψ (M/D) hMD)]
    have hfun : (completionSchwartzDilate ψ (M/D) hMD : ℝ → ℂ) =
        (fun x => ψ (x/(M/D))) :=
      funext (completionSchwartzDilate_apply ψ (M/D) hMD)
    rw [hfun, completionSchwartzDilate_fourier ψ hMD]
private theorem completionSchwartz_lattice (ψ : 𝓢(ℝ, ℂ)) {M : ℝ}
    (hM : 0 < M) (S : Finset ℕ)
    (hneg : ∀ x : ℝ, x < 0 → ψ x = 0)
    (hS : ∀ m : ℕ, ψ ((m : ℝ)/M) ≠ 0 → m ∈ S)
    {T : ℕ} (hT : 0 < T) (a : ℤ) :
    (∑ m ∈ S, if Int.ModEq T (m : ℤ) a then ψ ((m : ℝ)/M) else 0) =
      ∑' z : ℤ, ψ (((a : ℝ)+T*z)/M) := by
  classical
  let f (m : ℕ) := if Int.ModEq T (m : ℤ) a then ψ ((m : ℝ)/M) else 0
  let g (z : ℤ) := ψ (((a : ℝ)+(T : ℝ)*z)/M)
  have hnonneg (z : Function.support g) : 0 ≤ a+(T : ℤ)*z.val := by
    have hz : ψ (((a : ℝ)+(T : ℝ)*z.val)/M) ≠ 0 := z.property
    have hR : 0 ≤ (a : ℝ)+(T : ℝ)*z.val := by
      apply le_of_not_gt
      exact fun h => hz (hneg _ (div_neg_of_neg_of_pos h hM))
    exact_mod_cast hR
  let i : Function.support g → ℕ := fun z => (a+(T : ℤ)*z.val).toNat
  have hcast (z : Function.support g) : (i z : ℤ) = a+(T : ℤ)*z.val :=
    Int.toNat_of_nonneg (hnonneg z)
  have hi : Function.Injective i := by
    intro z z' h
    have he := congrArg (fun n : ℕ => (n : ℤ)) h
    rw [hcast, hcast] at he
    apply Subtype.ext
    exact mul_left_cancel₀ (by exact_mod_cast hT.ne') (add_left_cancel he)
  have hf : Function.support f ⊆ Set.range i := by
    intro m hm
    have hm' : Int.ModEq T (m : ℤ) a ∧ ψ ((m : ℝ)/M) ≠ 0 := by
      simpa only [f, Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] using hm
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hm'.1.symm
    have he : a+(T : ℤ)*z = m := by linarith
    have heR : (a : ℝ)+(T : ℝ)*z = m := by exact_mod_cast he
    have hg : z ∈ Function.support g := by
      simpa only [Function.mem_support, g, heR] using hm'.2
    refine ⟨⟨z, hg⟩, ?_⟩
    simp only [i, he, Int.toNat_natCast]
  have hfg (z : Function.support g) : f (i z) = g z := by
    have hc : Int.ModEq T (i z : ℤ) a := by
      rw [hcast]
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-z.val, by ring⟩
    have hr : (i z : ℝ) = (a : ℝ)+(T : ℝ)*z.val := by exact_mod_cast hcast z
    simp only [f, hc, if_pos, hr, g]
  calc
    _ = ∑' m : ℕ, f m := by
      symm
      apply tsum_eq_sum
      intro m hm
      have hw : ψ ((m : ℝ)/M) = 0 := by
        by_contra hw
        exact hm (hS m hw)
      simp only [f, hw, ite_self]
    _ = _ := tsum_eq_tsum_of_ne_zero_bij i hi hf hfg
private theorem completionSchwartz_character {T : ℕ} [NeZero T] (b : ZMod T) (ℓ : ℤ) :
    fourier ℓ (((b.val : ℝ)/T : ℝ) : UnitAddCircle) =
      ZMod.stdAddChar ((ℓ : ZMod T)*b) := by
  have hb : ((b.val : ℤ) : ZMod T) = b := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hprod : ((ℓ*(b.val : ℤ) : ℤ) : ZMod T) = (ℓ : ZMod T)*b := by
    rw [Int.cast_mul, hb]
  rw [fourier_coe_apply, ← hprod, ZMod.stdAddChar_coe]
  simp only [Complex.ofReal_div, Complex.ofReal_natCast, Int.cast_mul, Int.cast_natCast,
    Complex.ofReal_one, div_one]
  congr 1
  ring
theorem schwartzResiduePoisson {T : ℕ} [NeZero T] (b : ZMod T)
    (ψ : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M) (S : Finset ℕ)
    (hneg : ∀ x : ℝ, x < 0 → ψ x = 0)
    (hS : ∀ m : ℕ, ψ ((m : ℝ)/M) ≠ 0 → m ∈ S) :
    (∑ m ∈ S.filter (fun (m : ℕ) => (m : ZMod T) = b), ψ ((m : ℝ)/M)) =
      ∑' ℓ : ℤ, (M/(T : ℝ)) • (𝓕 ψ) ((M/(T : ℝ))*ℓ) *
        ZMod.stdAddChar ((ℓ : ZMod T)*b) := by
  classical
  have hmod (m : ℕ) : Int.ModEq (T : ℤ) (m : ℤ) (b.val : ℤ) ↔ (m : ZMod T) = b := by
    simp only [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hT := Nat.pos_of_ne_zero (NeZero.ne T)
  rw [sum_filter]
  simp_rw [← hmod]
  rw [completionSchwartz_lattice ψ hM S hneg hS hT]
  simp only [Int.cast_natCast]
  rw [scaledSchwartz_poisson_rescaled ψ hM (Nat.cast_pos.mpr hT)]
  simp_rw [completionSchwartz_character]
end H1Tail.TypeIII
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem poisson_decay_step {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t / (1 + t * (n + 1)) ^ 2 ≤
      1 / (1 + t * n) - 1 / (1 + t * (n + 1)) := by
  have hA : 0 < 1 + t * (n : ℝ) := by positivity
  have hB : 0 < 1 + t * ((n : ℝ) + 1) := by positivity
  calc
    _ ≤ t / ((1 + t * n) * (1 + t * (n + 1))) := by
      apply div_le_div_of_nonneg_left ht.le (mul_pos hA hB)
      nlinarith
    _ = _ := by field_simp; ring
theorem poisson_decay_sum_range_le {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ n ∈ Finset.range N, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 := by
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        (1 / (1 + t * (n : ℝ)) - 1 / (1 + t * ((n : ℝ) + 1))) :=
      Finset.sum_le_sum (fun n _ ↦ poisson_decay_step ht n)
    _ = 1 - 1 / (1 + t * (N : ℝ)) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, div_one]
        using Finset.sum_range_sub' (fun n : ℕ ↦ 1 / (1 + t * (n : ℝ))) N
    _ ≤ 1 := sub_le_self _ (by positivity)
theorem poisson_decay_summable_nat {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)
theorem poisson_decay_tsum_nat_le {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)
private def poissonNonzeroDecay (t : ℝ) (h : ℤ) : ℝ :=
  if h = 0 then 0 else t / (1 + |t * h|) ^ 2
theorem poissonNonzeroDecay_summable_tsum_le {t : ℝ} (ht : 0 < t) :
    Summable (poissonNonzeroDecay t) ∧ (∑' h : ℤ, poissonNonzeroDecay t h) ≤ 2 := by
  let a : ℕ → ℝ := fun n ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2
  have ha : Summable a := poisson_decay_summable_nat ht
  have hbound : (∑' n : ℕ, a n) ≤ 1 := poisson_decay_tsum_nat_le ht
  have hnat (n : ℕ) : poissonNonzeroDecay t ((n : ℤ) + 1) = a n := by
    have hn : (n : ℤ) + 1 ≠ 0 := by omega
    simp [poissonNonzeroDecay, hn, abs_mul, abs_of_pos ht,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), a]
  have hneg (n : ℕ) : poissonNonzeroDecay t (-((n : ℤ) + 1)) = a n := by
    simpa only [poissonNonzeroDecay, neg_eq_zero, Int.cast_neg, mul_neg, abs_neg]
      using hnat n
  have hpos : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (n : ℤ)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
  have hminus : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (-((n : ℤ) + 1))) := by
    simpa only [hneg] using ha
  refine ⟨hpos.of_nat_of_neg_add_one hminus, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hpos hminus, tsum_eq_zero_add']
  · simp only [Nat.cast_zero, show poissonNonzeroDecay t 0 = 0 from rfl,
      zero_add, Nat.cast_add, Nat.cast_one, hnat, hneg]
    linarith
  · simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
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
theorem completedStdAddChar_norm {k : ℕ} [NeZero k] (z : ZMod k) :
    ‖ZMod.stdAddChar z‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _
theorem completedUnit_sum_crt [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (ℓ : ZMod (m*n))
    (F : (ZMod m)ˣ → ℂ) (G : (ZMod n)ˣ → ℂ) :
    (∑ b : (ZMod (m*n))ˣ, ZMod.stdAddChar (ℓ * (b : ZMod (m*n))) *
        F (completedUnitsCRT h b).1 * G (completedUnitsCRT h b).2) =
      (∑ b : (ZMod m)ˣ, ZMod.stdAddChar ((ZMod.chineseRemainder h ℓ).1 *
          (n : ZMod m)⁻¹ * (b : ZMod m)) * F b) *
        (∑ b : (ZMod n)ˣ, ZMod.stdAddChar ((ZMod.chineseRemainder h ℓ).2 *
          (m : ZMod n)⁻¹ * (b : ZMod n)) * G b) := by
  let FL (b : (ZMod m)ˣ) := ZMod.stdAddChar ((ZMod.chineseRemainder h ℓ).1 *
          (n : ZMod m)⁻¹ * (b : ZMod m)) * F b
  let GR (b : (ZMod n)ˣ) := ZMod.stdAddChar ((ZMod.chineseRemainder h ℓ).2 *
          (m : ZMod n)⁻¹ * (b : ZMod n)) * G b
  calc
    _ = ∑ b : (ZMod (m*n))ˣ, FL (completedUnitsCRT h b).1 * GR (completedUnitsCRT h b).2 := by
      apply sum_congr rfl
      intro b _
      rw [stdAddChar_crt h]
      simp only [map_mul, Prod.fst_mul, Prod.snd_mul, FL, GR,
        completedUnitsCRT_fst, completedUnitsCRT_snd]
      rw [mul_right_comm (ZMod.chineseRemainder h ℓ).1,
        mul_right_comm (ZMod.chineseRemainder h ℓ).2]
      ring
    _ = ∑ b : (ZMod m)ˣ × (ZMod n)ˣ, FL b.1 * GR b.2 :=
      Equiv.sum_comp (completedUnitsCRT h).toEquiv (fun b => FL b.1 * GR b.2)
    _ = _ := by
      change (∑ b : (ZMod m)ˣ × (ZMod n)ˣ, FL b.1 * GR b.2) = (∑ b, FL b) * ∑ b, GR b
      rw [Fintype.sum_prod_type, sum_mul]
      simp_rw [mul_sum]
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
end H1Tail.TypeIII
end
end
/- H1BTypeIIIThreeAxisZeroPrime -/
section
noncomputable section
open Finset
open BombieriVinogradov.LargeSieve
namespace H1Tail.TypeIII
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
private theorem unitRamanujan_zero :
    unitRamanujan (0 : ZMod n) = (Fintype.card (ZMod n)ˣ : ℂ) := by
  simp [unitRamanujan]
theorem threeAxisDiscrepancyTransform_eq_sum
    (a : (ZMod n)ˣ) (h₁ h₂ h₃ : ZMod n) :
    threeAxisDiscrepancyTransform a h₁ h₂ h₃ =
      ∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ, ∑ z : (ZMod n)ˣ,
        ((if (u*v)*z = a then (1 : ℂ) else 0) - (Fintype.card (ZMod n)ˣ : ℂ)⁻¹) *
          ZMod.stdAddChar (h₁*(u : ZMod n) + h₂*(v : ZMod n) + h₃*(z : ZMod n)) := by
  classical
  have hsol (u v z : (ZMod n)ˣ) : (u*v)*z = a ↔ z = a*(u*v)⁻¹ := by
    constructor
    · intro h
      rw [← h]
      calc
        z = (u*v * (u*v)⁻¹) * z := by simp
        _ = _ := by ac_rfl
    · rintro rfl
      calc
        _ = (u*v * (u*v)⁻¹) * a := by ac_rfl
        _ = _ := by simp
  have hpoint :
      (∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ, ∑ z : (ZMod n)ˣ,
        (if (u*v)*z = a then (1 : ℂ) else 0) *
          ZMod.stdAddChar (h₁*(u : ZMod n) + h₂*(v : ZMod n) + h₃*(z : ZMod n))) =
      threeAxisTransform a h₁ h₂ h₃ := by
    unfold threeAxisTransform
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    simp [hsol, ite_mul, mul_comm h₃]
  let c : ℂ := (Fintype.card (ZMod n)ˣ : ℂ)⁻¹
  let P (u : (ZMod n)ˣ) := ZMod.stdAddChar (h₁*(u : ZMod n))
  let Q (v : (ZMod n)ˣ) := ZMod.stdAddChar (h₂*(v : ZMod n))
  let R (z : (ZMod n)ˣ) := ZMod.stdAddChar (h₃*(z : ZMod n))
  have hQR : (∑ v, Q v) * (∑ z, R z) = ∑ v, ∑ z, Q v * R z := by
    rw [sum_mul]
    simp_rw [mul_sum]
  have huniform :
      (∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ, ∑ z : (ZMod n)ˣ,
        c * ZMod.stdAddChar (h₁*(u : ZMod n) + h₂*(v : ZMod n) + h₃*(z : ZMod n))) =
      threeAxisCoprimeTransform h₁ h₂ h₃ := by
    calc
      _ = ∑ u, ∑ v, ∑ z, c * (P u * (Q v * R z)) := by
        simp only [P, Q, R, AddChar.map_add_eq_mul, mul_assoc]
      _ = c * (∑ u, ∑ v, ∑ z, P u * (Q v * R z)) := by simp only [mul_sum]
      _ = _ := by
        change _ = c * ((∑ u, P u) * ((∑ v, Q v) * (∑ z, R z)))
        rw [hQR, sum_mul]
        simp_rw [mul_sum]
  simp_rw [sub_mul, sum_sub_distrib]
  rw [hpoint, show (Fintype.card (ZMod n)ˣ : ℂ)⁻¹ = c from rfl, huniform,
    threeAxisDiscrepancyTransform]
private theorem threeAxisCoprimeTransform_swap_first_two (u v w : ZMod n) :
    threeAxisCoprimeTransform u v w = threeAxisCoprimeTransform v u w := by
  unfold threeAxisCoprimeTransform
  ac_rfl
private theorem threeAxisCoprimeTransform_swap_first_last (u v w : ZMod n) :
    threeAxisCoprimeTransform u v w = threeAxisCoprimeTransform w v u := by
  unfold threeAxisCoprimeTransform
  ac_rfl
theorem threeAxisDiscrepancyTransform_zero_axis
    (a : (ZMod n)ˣ) (h₁ h₂ h₃ : ZMod n) (hz : h₁ = 0 ∨ h₂ = 0 ∨ h₃ = 0) :
    threeAxisDiscrepancyTransform a h₁ h₂ h₃ = 0 := by
  have hcard : (Fintype.card (ZMod n)ˣ : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (ZMod n)ˣ ≠ 0)
  have hlast (u v : ZMod n) :
      threeAxisDiscrepancyTransform a u v 0 = 0 := by
    rw [threeAxisDiscrepancyTransform, threeAxisTransform_last_zero,
      threeAxisCoprimeTransform, unitRamanujan_zero]
    field_simp [hcard] <;> ring
  rcases hz with h | h | h
  · rw [h, threeAxisDiscrepancyTransform, threeAxisTransform_swap_first_last,
      threeAxisCoprimeTransform_swap_first_last]
    exact hlast h₃ h₂
  · rw [h, threeAxisDiscrepancyTransform, threeAxisTransform_swap_first_two,
      threeAxisTransform_swap_first_last, threeAxisCoprimeTransform_swap_first_two,
      threeAxisCoprimeTransform_swap_first_last]
    exact hlast h₃ h₁
  · rw [h]
    exact hlast h₁ h₂
theorem unitRamanujan_crt {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m*k)]
    (h : m.Coprime k) (ℓ : ZMod (m*k)) :
    unitRamanujan ℓ =
      unitRamanujan ((ZMod.chineseRemainder h ℓ).1 * (k : ZMod m)⁻¹) *
      unitRamanujan ((ZMod.chineseRemainder h ℓ).2 * (m : ZMod k)⁻¹) := by
  simpa only [unitRamanujan, mul_one] using
    completedUnit_sum_crt h ℓ (fun _ => 1) (fun _ => 1)
theorem unitRamanujan_norm_le (z : ZMod n) : ‖unitRamanujan z‖ ≤ (n : ℝ) := by
  have hc : Fintype.card (ZMod n)ˣ ≤ n :=
    (Fintype.card_le_of_injective (fun u : (ZMod n)ˣ => (u : ZMod n))
      (fun _ _ h => Units.ext h)).trans_eq (ZMod.card n)
  calc
    _ ≤ ∑ u : (ZMod n)ˣ, ‖ZMod.stdAddChar (z * (u : ZMod n))‖ :=
      norm_sum_le _ _
    _ = (Fintype.card (ZMod n)ˣ : ℝ) := by simp [completedStdAddChar_norm]
    _ ≤ n := by exact_mod_cast hc
theorem unitRamanujan_intCast_norm_le_cofactor {p r : ℕ} [Fact p.Prime]
    [NeZero r] [NeZero (p*r)] (h : p.Coprime r) (ℓ : ℤ)
    (hℓ : (ℓ : ZMod p) ≠ 0) : ‖unitRamanujan (ℓ : ZMod (p*r))‖ ≤ (r : ℝ) := by
  have hf : (ZMod.chineseRemainder h (ℓ : ZMod (p*r))).1 = (ℓ : ZMod p) :=
    congrArg Prod.fst (map_intCast (ZMod.chineseRemainder h) ℓ)
  have hr : (r : ZMod p)⁻¹ ≠ 0 := by
    intro h₀
    have h₁ := ZMod.coe_mul_inv_eq_one r h.symm
    rw [h₀, mul_zero] at h₁
    exact zero_ne_one h₁
  rw [unitRamanujan_crt h, hf, unitRamanujan_prime_eq,
    if_neg (mul_ne_zero hℓ hr), norm_mul, norm_neg, norm_one, one_mul]
  exact unitRamanujan_norm_le _
theorem threeAxisCoprimeTransform_intCast_norm_le {p r : ℕ} [Fact p.Prime]
    [NeZero r] [NeZero (p*r)] (h : p.Coprime r) (h₁ h₂ h₃ : ℤ)
    (h₁p : (h₁ : ZMod p) ≠ 0) (h₂p : (h₂ : ZMod p) ≠ 0) (h₃p : (h₃ : ZMod p) ≠ 0) :
    ‖threeAxisCoprimeTransform (h₁ : ZMod (p*r)) (h₂ : ZMod (p*r)) (h₃ : ZMod (p*r))‖
      ≤ (r : ℝ)^3 / ((p : ℝ)-1) := by
  have hp : p.Prime := Fact.out
  have hpOne : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  let j (u : (ZMod p)ˣ) := (completedUnitsCRT h).symm (u, 1)
  have hj : Function.Injective j := by
    intro u v huv
    exact congrArg Prod.fst ((completedUnitsCRT h).symm.injective huv)
  have hc := Fintype.card_le_of_injective j hj
  rw [ZMod.card_units_eq_totient p, Nat.totient_prime hp] at hc
  have hcR : (p : ℝ)-1 ≤ (Fintype.card (ZMod (p*r))ˣ : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_sub hp.one_lt.le]
    exact_mod_cast hc
  have hi : (Fintype.card (ZMod (p*r))ˣ : ℝ)⁻¹ ≤ ((p : ℝ)-1)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (sub_pos.mpr hpOne) hcR
  have h₁r := unitRamanujan_intCast_norm_le_cofactor h h₁ h₁p
  have h₂r := unitRamanujan_intCast_norm_le_cofactor h h₂ h₂p
  have h₃r := unitRamanujan_intCast_norm_le_cofactor h h₃ h₃p
  calc
    _ ≤ ((p : ℝ)-1)⁻¹ * ((r : ℝ)*((r : ℝ)*(r : ℝ))) := by
      simp only [threeAxisCoprimeTransform, norm_mul, norm_inv, Complex.norm_natCast]
      exact mul_le_mul hi
        (mul_le_mul h₁r (mul_le_mul h₂r h₃r (norm_nonneg _) (Nat.cast_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Nat.cast_nonneg _))
        (by positivity) (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring
end H1Tail.TypeIII
end
end
/- H1BTypeIIIThreeAxisFiniteFourier -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace H1Tail.TypeIII
variable {n : ℕ} [NeZero n]
private def threeAxisUnitDiscrepancy (a : (ZMod n)ˣ)
    (G₁ G₂ G₃ : (ZMod n)ˣ → ℂ) : ℂ :=
  ∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ, ∑ z : (ZMod n)ˣ,
    ((if (u*v)*z = a then (1 : ℂ) else 0) - (n.totient : ℂ)⁻¹) *
      (G₁ u * (G₂ v * G₃ z))
private def threeAxisFiniteFourierFactor (B : Finset ℤ) (W : ℤ → ℂ)
    (u : (ZMod n)ˣ) : ℂ :=
  ∑ ℓ ∈ B, W ℓ * ZMod.stdAddChar ((ℓ : ZMod n) * (u : ZMod n))
private theorem mul_three_finset_sums {A B C : Type*}
    (S : Finset A) (T : Finset B) (V : Finset C)
    (F : A → ℂ) (G : B → ℂ) (H : C → ℂ) (c : ℂ) :
    c*((∑ a ∈ S, F a)*((∑ b ∈ T, G b)*(∑ d ∈ V, H d))) =
      ∑ a ∈ S, ∑ b ∈ T, ∑ d ∈ V, c*(F a*(G b*H d)) := by
  have h : (∑ b ∈ T, G b)*(∑ d ∈ V, H d) =
      ∑ b ∈ T, ∑ d ∈ V, G b*H d := by
    rw [sum_mul]
    simp only [mul_sum]
  calc
    _ = c*(∑ a ∈ S, F a*((∑ b ∈ T, G b)*(∑ d ∈ V, H d))) := by rw [sum_mul]
    _ = ∑ a ∈ S, c*(F a*((∑ b ∈ T, G b)*(∑ d ∈ V, H d))) := by rw [mul_sum]
    _ = _ := by
      simp only [h]
      simp only [mul_sum]
private theorem sum_triples_exchange {A B C D E F : Type*}
    (S₁ : Finset A) (S₂ : Finset B) (S₃ : Finset C)
    (T₁ : Finset D) (T₂ : Finset E) (T₃ : Finset F)
    (f : A → B → C → D → E → F → ℂ) :
    (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ c ∈ S₃, ∑ d ∈ T₁, ∑ e ∈ T₂, ∑ j ∈ T₃, f a b c d e j) =
      ∑ d ∈ T₁, ∑ e ∈ T₂, ∑ j ∈ T₃, ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ c ∈ S₃, f a b c d e j := by
  let S := S₁ ×ˢ (S₂ ×ˢ S₃)
  let T := T₁ ×ˢ (T₂ ×ˢ T₃)
  let g (x : A × B × C) (y : D × E × F) := f x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2
  calc
    _ = ∑ x ∈ S, ∑ y ∈ T, g x y := by simp only [S, T, g, sum_product]
    _ = ∑ y ∈ T, ∑ x ∈ S, g x y := sum_comm
    _ = _ := by simp only [S, T, g, sum_product]
theorem threeAxisUnitDiscrepancy_finiteFourier
    (a : (ZMod n)ˣ) (B₁ B₂ B₃ : Finset ℤ) (W₁ W₂ W₃ : ℤ → ℂ) :
    threeAxisUnitDiscrepancy a
      (threeAxisFiniteFourierFactor B₁ W₁)
      (threeAxisFiniteFourierFactor B₂ W₂)
      (threeAxisFiniteFourierFactor B₃ W₃) =
      ∑ h₁ ∈ B₁, ∑ h₂ ∈ B₂, ∑ h₃ ∈ B₃,
        (W₁ h₁*(W₂ h₂*W₃ h₃)) *
          threeAxisDiscrepancyTransform a (h₁ : ZMod n) (h₂ : ZMod n) (h₃ : ZMod n) := by
  classical
  let c (u v z : (ZMod n)ˣ) :=
    (if (u*v)*z = a then (1 : ℂ) else 0) - (n.totient : ℂ)⁻¹
  let P (u : (ZMod n)ˣ) (h : ℤ) := ZMod.stdAddChar ((h : ZMod n)*(u : ZMod n))
  let S (u v z : (ZMod n)ˣ) (h₁ h₂ h₃ : ℤ) :=
    c u v z*((W₁ h₁*P u h₁)*((W₂ h₂*P v h₂)*(W₃ h₃*P z h₃)))
  let W (h₁ h₂ h₃ : ℤ) := W₁ h₁*(W₂ h₂*W₃ h₃)
  let χ (u v z : (ZMod n)ˣ) (h₁ h₂ h₃ : ℤ) :=
    ZMod.stdAddChar ((h₁ : ZMod n)*(u : ZMod n) +
      (h₂ : ZMod n)*(v : ZMod n) + (h₃ : ZMod n)*(z : ZMod n))
  have hs (u v z : (ZMod n)ˣ) (h₁ h₂ h₃ : ℤ) :
      S u v z h₁ h₂ h₃ = W h₁ h₂ h₃*(c u v z*χ u v z h₁ h₂ h₃) := by
    simp only [S, P, W, χ, AddChar.map_add_eq_mul]
    ac_rfl
  calc
    _ = ∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ, ∑ z : (ZMod n)ˣ,
          ∑ h₁ ∈ B₁, ∑ h₂ ∈ B₂, ∑ h₃ ∈ B₃, S u v z h₁ h₂ h₃ := by
      unfold threeAxisUnitDiscrepancy threeAxisFiniteFourierFactor
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      apply sum_congr rfl
      intro z _
      exact mul_three_finset_sums B₁ B₂ B₃
        (fun h => W₁ h*P u h) (fun h => W₂ h*P v h) (fun h => W₃ h*P z h) (c u v z)
    _ = ∑ h₁ ∈ B₁, ∑ h₂ ∈ B₂, ∑ h₃ ∈ B₃,
          ∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ, ∑ z : (ZMod n)ˣ, S u v z h₁ h₂ h₃ :=
      sum_triples_exchange univ univ univ B₁ B₂ B₃ S
    _ = _ := by
      apply sum_congr rfl
      intro h₁ _
      apply sum_congr rfl
      intro h₂ _
      apply sum_congr rfl
      intro h₃ _
      rw [threeAxisDiscrepancyTransform_eq_sum]
      simp only [hs, ZMod.card_units_eq_totient, mul_sum, c, χ, W]
theorem threeAxisUnitDiscrepancy_finiteFourier_filter
    (a : (ZMod n)ˣ) (B₁ B₂ B₃ : Finset ℤ) (W₁ W₂ W₃ : ℤ → ℂ)
    (Q₁ Q₂ Q₃ : ℤ → Prop) [DecidablePred Q₁] [DecidablePred Q₂] [DecidablePred Q₃]
    (h₁ : ∀ j ∈ B₁, ¬Q₁ j → (j : ZMod n) = 0)
    (h₂ : ∀ j ∈ B₂, ¬Q₂ j → (j : ZMod n) = 0)
    (h₃ : ∀ j ∈ B₃, ¬Q₃ j → (j : ZMod n) = 0) :
    threeAxisUnitDiscrepancy a
      (threeAxisFiniteFourierFactor B₁ W₁)
      (threeAxisFiniteFourierFactor B₂ W₂)
      (threeAxisFiniteFourierFactor B₃ W₃) =
      ∑ j₁ ∈ B₁.filter Q₁, ∑ j₂ ∈ B₂.filter Q₂, ∑ j₃ ∈ B₃.filter Q₃,
        (W₁ j₁*(W₂ j₂*W₃ j₃)) *
          threeAxisDiscrepancyTransform a (j₁ : ZMod n) (j₂ : ZMod n) (j₃ : ZMod n) := by
  rw [threeAxisUnitDiscrepancy_finiteFourier]
  let F (i j k : ℤ) := (W₁ i*(W₂ j*W₃ k)) *
    threeAxisDiscrepancyTransform a (i : ZMod n) (j : ZMod n) (k : ZMod n)
  change (∑ i ∈ B₁, ∑ j ∈ B₂, ∑ k ∈ B₃, F i j k) =
    ∑ i ∈ B₁.filter Q₁, ∑ j ∈ B₂.filter Q₂, ∑ k ∈ B₃.filter Q₃, F i j k
  have hzero (i j k : ℤ) :
      ((i : ZMod n) = 0 ∨ (j : ZMod n) = 0 ∨ (k : ZMod n) = 0) → F i j k = 0 := by
    intro hz
    dsimp only [F]
    rw [threeAxisDiscrepancyTransform_zero_axis a _ _ _ hz, mul_zero]
  calc
    _ = ∑ i ∈ B₁.filter Q₁, ∑ j ∈ B₂, ∑ k ∈ B₃, F i j k := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi hni
      have hi' := h₁ i hi (fun h => hni (mem_filter.mpr ⟨hi, h⟩))
      exact sum_eq_zero fun j _ => sum_eq_zero fun k _ => hzero i j k (Or.inl hi')
    _ = ∑ i ∈ B₁.filter Q₁, ∑ j ∈ B₂.filter Q₂, ∑ k ∈ B₃, F i j k := by
      apply sum_congr rfl
      intro i _
      symm
      apply sum_subset (filter_subset _ _)
      intro j hj hnj
      have hj' := h₂ j hj (fun h => hnj (mem_filter.mpr ⟨hj, h⟩))
      exact sum_eq_zero fun k _ => hzero i j k (Or.inr (Or.inl hj'))
    _ = _ := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      symm
      apply sum_subset (filter_subset _ _)
      intro k hk hnk
      have hk' := h₃ k hk (fun h => hnk (mem_filter.mpr ⟨hk, h⟩))
      exact hzero i j k (Or.inr (Or.inr hk'))
theorem threeAxisUnitDiscrepancy_finiteFourier_nonzero
    (a : (ZMod n)ˣ) (B₁ B₂ B₃ : Finset ℤ) (W₁ W₂ W₃ : ℤ → ℂ) :
    threeAxisUnitDiscrepancy a
      (threeAxisFiniteFourierFactor B₁ W₁)
      (threeAxisFiniteFourierFactor B₂ W₂)
      (threeAxisFiniteFourierFactor B₃ W₃) =
      ∑ h₁ ∈ B₁.filter (fun h : ℤ => h ≠ 0), ∑ h₂ ∈ B₂.filter (fun h : ℤ => h ≠ 0),
        ∑ h₃ ∈ B₃.filter (fun h : ℤ => h ≠ 0),
          (W₁ h₁*(W₂ h₂*W₃ h₃)) *
            threeAxisDiscrepancyTransform a (h₁ : ZMod n) (h₂ : ZMod n) (h₃ : ZMod n) := by
  have hz (j : ℤ) (hj : ¬j ≠ 0) : (j : ZMod n) = 0 := by
    rw [not_not.mp hj, Int.cast_zero]
  exact threeAxisUnitDiscrepancy_finiteFourier_filter a B₁ B₂ B₃ W₁ W₂ W₃
    (fun h => h ≠ 0) (fun h => h ≠ 0) (fun h => h ≠ 0)
    (fun j _ => hz j) (fun j _ => hz j) (fun j _ => hz j)
private def threeAxisNatResidueFactor (S : Finset ℕ) (f : ℕ → ℂ)
    (u : (ZMod n)ˣ) : ℂ :=
  ∑ b ∈ S.filter (fun (b : ℕ) => (b : ZMod n) = (u : ZMod n)), f b
theorem threeAxisUnitDiscrepancy_natResidues
    (a : (ZMod n)ˣ) (S₁ S₂ S₃ : Finset ℕ) (f₁ f₂ f₃ : ℕ → ℂ) :
    threeAxisUnitDiscrepancy a
        (threeAxisNatResidueFactor S₁ f₁)
        (threeAxisNatResidueFactor S₂ f₂)
        (threeAxisNatResidueFactor S₃ f₃) =
      ∑ i ∈ S₁, ∑ j ∈ S₂, ∑ k ∈ S₃,
        ((if ((i*j*k : ℕ) : ZMod n) = (a : ZMod n) then (1 : ℂ) else 0) -
          (if (i*j*k).Coprime n then (n.totient : ℂ)⁻¹ else 0)) *
          (f₁ i*(f₂ j*f₃ k)) := by
  classical
  let I := S₁ ×ˢ (S₂ ×ˢ S₃)
  let S := (S₁.filter (fun (b : ℕ) => b.Coprime n)) ×ˢ
    ((S₂.filter (fun (b : ℕ) => b.Coprime n)) ×ˢ (S₃.filter (fun (b : ℕ) => b.Coprime n)))
  let R := (univ : Finset (ZMod n)ˣ) ×ˢ
    ((univ : Finset (ZMod n)ˣ) ×ˢ (univ : Finset (ZMod n)ˣ))
  let unitResidue (b : ℕ) : (ZMod n)ˣ :=
    if hb : b.Coprime n then ZMod.unitOfCoprime b hb else 1
  let label (m : ℕ × ℕ × ℕ) :=
    (unitResidue m.1, unitResidue m.2.1, unitResidue m.2.2)
  let W (u : (ZMod n)ˣ × (ZMod n)ˣ × (ZMod n)ˣ) :=
    (if (u.1*u.2.1)*u.2.2 = a then (1 : ℂ) else 0) - (n.totient : ℂ)⁻¹
  let G (m : ℕ × ℕ × ℕ) :=
    ((if ((m.1*m.2.1*m.2.2 : ℕ) : ZMod n) = (a : ZMod n) then (1 : ℂ) else 0) -
      (n.totient : ℂ)⁻¹) * (f₁ m.1*(f₂ m.2.1*f₃ m.2.2))
  let G₀ (m : ℕ × ℕ × ℕ) :=
    ((if ((m.1*m.2.1*m.2.2 : ℕ) : ZMod n) = (a : ZMod n) then (1 : ℂ) else 0) -
      (if (m.1*m.2.1*m.2.2).Coprime n then (n.totient : ℂ)⁻¹ else 0)) *
      (f₁ m.1*(f₂ m.2.1*f₃ m.2.2))
  have hres (b : ℕ) (hb : b.Coprime n) : (unitResidue b : ZMod n) = (b : ZMod n) := by
    simp only [unitResidue, dif_pos hb, ZMod.coe_unitOfCoprime]
  have hres_iff (b : ℕ) (u : (ZMod n)ˣ) :
      (b.Coprime n ∧ unitResidue b = u) ↔ (b : ZMod n) = (u : ZMod n) := by
    constructor
    · rintro ⟨hb, he⟩
      rw [← hres b hb, he]
    · intro he
      have hb : b.Coprime n := by
        apply (ZMod.isUnit_iff_coprime b n).mp
        rw [he]
        exact u.isUnit
      exact ⟨hb, Units.ext ((hres b hb).trans he)⟩
  have hfiber (u : (ZMod n)ˣ × (ZMod n)ˣ × (ZMod n)ˣ) :
      S.filter (fun m => label m = u) =
        (S₁.filter (fun (b : ℕ) => (b : ZMod n) = (u.1 : ZMod n))) ×ˢ
          ((S₂.filter (fun (b : ℕ) => (b : ZMod n) = (u.2.1 : ZMod n))) ×ˢ
            (S₃.filter (fun (b : ℕ) => (b : ZMod n) = (u.2.2 : ZMod n)))) := by
    rcases u with ⟨u, v, z⟩
    ext m
    rcases m with ⟨i, j, k⟩
    simp only [S, label, mem_filter, mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hi,hci⟩,⟨⟨hj,hcj⟩,⟨hk,hck⟩⟩⟩,⟨ei,ej,ek⟩⟩
      exact ⟨⟨hi, (hres_iff i u).mp ⟨hci,ei⟩⟩,
        ⟨⟨hj, (hres_iff j v).mp ⟨hcj,ej⟩⟩, ⟨hk, (hres_iff k z).mp ⟨hck,ek⟩⟩⟩⟩
    · rintro ⟨⟨hi,ei⟩,⟨⟨hj,ej⟩,⟨hk,ek⟩⟩⟩
      obtain ⟨hci,ei'⟩ := (hres_iff i u).mpr ei
      obtain ⟨hcj,ej'⟩ := (hres_iff j v).mpr ej
      obtain ⟨hck,ek'⟩ := (hres_iff k z).mpr ek
      exact ⟨⟨⟨hi,hci⟩,⟨⟨hj,hcj⟩,⟨hk,hck⟩⟩⟩,⟨ei',ej',ek'⟩⟩
  have hterm (u : (ZMod n)ˣ × (ZMod n)ˣ × (ZMod n)ˣ) :
      W u*(threeAxisNatResidueFactor S₁ f₁ u.1*
        (threeAxisNatResidueFactor S₂ f₂ u.2.1*threeAxisNatResidueFactor S₃ f₃ u.2.2)) =
      ∑ m ∈ S.filter (fun m => label m = u), G m := by
    rw [hfiber u]
    simp only [threeAxisNatResidueFactor, sum_product]
    rw [mul_three_finset_sums]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro k hk
    have hval : ((i*j*k : ℕ) : ZMod n) =
        (↑((u.1*u.2.1)*u.2.2) : ZMod n) := by
      simp only [Nat.cast_mul, Units.val_mul, (mem_filter.mp hi).2,
        (mem_filter.mp hj).2, (mem_filter.mp hk).2]
    have he : ((i*j*k : ℕ) : ZMod n) = (a : ZMod n) ↔ (u.1*u.2.1)*u.2.2 = a := by
      rw [hval]
      exact ⟨Units.ext, fun h => congrArg (fun x : (ZMod n)ˣ => (x : ZMod n)) h⟩
    simp only [W, G, he]
  have hmap : ∀ m ∈ S, label m ∈ R := by
    intro m _
    simp [R, mem_product]
  have hcop (m : ℕ × ℕ × ℕ) :
      (m.1*m.2.1*m.2.2).Coprime n ↔
        m.1.Coprime n ∧ m.2.1.Coprime n ∧ m.2.2.Coprime n := by
    simp only [Nat.coprime_mul_iff_left, and_assoc]
  have hI (m : ℕ × ℕ × ℕ) :
      m ∈ S ↔ m ∈ I ∧ (m.1*m.2.1*m.2.2).Coprime n := by
    simp only [S, I, mem_product, mem_filter, hcop]
    tauto
  calc
    _ = ∑ u ∈ R, W u*(threeAxisNatResidueFactor S₁ f₁ u.1*
          (threeAxisNatResidueFactor S₂ f₂ u.2.1*threeAxisNatResidueFactor S₃ f₃ u.2.2)) := by
      simp only [R, W, threeAxisUnitDiscrepancy, sum_product]
    _ = ∑ u ∈ R, ∑ m ∈ S.filter (fun m => label m = u), G m :=
      sum_congr rfl (fun u _ => hterm u)
    _ = ∑ m ∈ S, G m := sum_fiberwise_of_maps_to hmap G
    _ = ∑ m ∈ S, G₀ m := by
      apply sum_congr rfl
      intro m hm
      simp only [G, G₀, if_pos ((hI m).mp hm).2]
    _ = ∑ m ∈ I, G₀ m := by
      apply sum_subset (fun m hm => ((hI m).mp hm).1)
      intro m hm hnot
      have hnotcop : ¬(m.1*m.2.1*m.2.2).Coprime n :=
        fun h => hnot ((hI m).mpr ⟨hm,h⟩)
      have hne : ((m.1*m.2.1*m.2.2 : ℕ) : ZMod n) ≠ (a : ZMod n) := by
        intro he
        apply hnotcop
        apply (ZMod.isUnit_iff_coprime _ _).mp
        rw [he]
        exact a.isUnit
      simp only [G₀, if_neg hnotcop, if_neg hne, sub_self, zero_mul]
    _ = _ := by simp only [I, G₀, sum_product]
end H1Tail.TypeIII
end
end
/- H1BTypeIIICompletionSchwartzTail -/
section
noncomputable section
open Finset
open scoped SchwartzMap FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Tail.TypeIII
private def schwartzCompletionWeight (ψ : 𝓢(ℝ, ℂ)) (t : ℝ) (ℓ : ℤ) : ℂ :=
  t • (𝓕 ψ) (t*ℓ)
private def schwartzCompletionTail {T : ℕ} [NeZero T] (ψ : 𝓢(ℝ, ℂ))
    (t : ℝ) (b : ZMod T) (L : ℕ) (ℓ : ℤ) : ℂ :=
  if ℓ ∈ Icc (-(L : ℤ)) (L : ℤ) then 0
  else schwartzCompletionWeight ψ t ℓ * ZMod.stdAddChar ((ℓ : ZMod T)*b)
private theorem mem_symmetricCutoff_iff (L : ℕ) (ℓ : ℤ) :
    ℓ ∈ Icc (-(L : ℤ)) (L : ℤ) ↔ ℓ.natAbs ≤ L := by
  rw [mem_Icc, ← abs_le, ← Int.natCast_natAbs]
  exact_mod_cast (Iff.rfl : ℓ.natAbs ≤ L ↔ ℓ.natAbs ≤ L)
private theorem schwartzCompletionTail_estimate {T : ℕ} [NeZero T] {t C : ℝ}
    (ψ : 𝓢(ℝ, ℂ)) (b : ZMod T) (L k : ℕ) (ht : 0 < t) (hC : 0 ≤ C)
    (hdecay : ∀ y : ℝ, ‖(𝓕 ψ) y‖ ≤ C/(1+|y|)^(k+2)) :
    Summable (fun ℓ : ℤ => ‖schwartzCompletionTail ψ t b L ℓ‖) ∧
      ‖∑' ℓ : ℤ, schwartzCompletionTail ψ t b L ℓ‖ ≤ 2*C/(1+t*((L+1 : ℕ) : ℝ))^k := by
  obtain ⟨hs, hb⟩ := poissonNonzeroDecay_summable_tsum_le ht
  let A : ℝ := 1+t*((L+1 : ℕ) : ℝ)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hphase (ℓ : ℤ) : ‖ZMod.stdAddChar ((ℓ : ZMod T)*b)‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  have hmajor (ℓ : ℤ) :
      ‖schwartzCompletionTail ψ t b L ℓ‖ ≤ (C/A^k)*poissonNonzeroDecay t ℓ := by
    by_cases h : ℓ ∈ Icc (-(L : ℤ)) (L : ℤ)
    · simp only [schwartzCompletionTail, if_pos h, norm_zero]
      unfold poissonNonzeroDecay
      split_ifs <;> positivity
    · have habs : L < ℓ.natAbs := lt_of_not_ge (fun hL => h ((mem_symmetricCutoff_iff L ℓ).2 hL))
      have hne : ℓ ≠ 0 := by
        intro hz
        subst ℓ
        simp at habs
      have hH : ((L+1 : ℕ) : ℝ) ≤ |(ℓ : ℝ)| := by
        have hZ : ((L+1 : ℕ) : ℤ) ≤ |ℓ| := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast Nat.succ_le_of_lt habs
        exact_mod_cast hZ
      have hbase : A ≤ 1+|t*(ℓ : ℝ)| := by
        dsimp only [A]
        rw [abs_mul, abs_of_pos ht]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hH ht.le) 1
      have hpow : A^k ≤ (1+|t*(ℓ : ℝ)|)^k :=
        pow_le_pow_left₀ hA.le hbase k
      simp only [schwartzCompletionTail, schwartzCompletionWeight, if_neg h, norm_mul, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht, hphase, mul_one, poissonNonzeroDecay,
        if_neg hne]
      calc
        _ ≤ t*(C/(1+|t*(ℓ : ℝ)|)^(k+2)) :=
          mul_le_mul_of_nonneg_left (hdecay (t*ℓ)) ht.le
        _ = (C*t/(1+|t*(ℓ : ℝ)|)^2)/(1+|t*(ℓ : ℝ)|)^k := by
          simp only [pow_add, div_eq_mul_inv, mul_inv_rev]
          ring
        _ ≤ (C*t/(1+|t*(ℓ : ℝ)|)^2)/A^k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        _ = _ := by ring
  have hn := (hs.mul_left (C/A^k)).of_nonneg_of_le
    (fun ℓ => norm_nonneg (schwartzCompletionTail ψ t b L ℓ)) hmajor
  refine ⟨hn, (norm_tsum_le_tsum_norm hn).trans ?_⟩
  calc
    _ ≤ ∑' ℓ : ℤ, (C/A^k)*poissonNonzeroDecay t ℓ := hn.tsum_le_tsum hmajor (hs.mul_left _)
    _ = (C/A^k) * ∑' ℓ : ℤ, poissonNonzeroDecay t ℓ := tsum_mul_left
    _ ≤ (C/A^k)*2 := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by change (C/A^k)*2 = 2*C/A^k; ring
theorem schwartzResiduePoisson_truncation_succ_bound {T : ℕ} [NeZero T] (b : ZMod T)
    (ψ : 𝓢(ℝ, ℂ)) {M C : ℝ} (hM : 0 < M) (hC : 0 ≤ C) (S : Finset ℕ)
    (hneg : ∀ x : ℝ, x < 0 → ψ x = 0)
    (hS : ∀ m : ℕ, ψ ((m : ℝ)/M) ≠ 0 → m ∈ S)
    (L k : ℕ) (hdecay : ∀ y : ℝ, ‖(𝓕 ψ) y‖ ≤ C/(1+|y|)^(k+2)) :
    ‖(∑ m ∈ S.filter (fun (m : ℕ) => (m : ZMod T) = b), ψ ((m : ℝ)/M)) -
        ∑ ℓ ∈ Icc (-(L : ℤ)) (L : ℤ), schwartzCompletionWeight ψ (M/T) ℓ *
          ZMod.stdAddChar ((ℓ : ZMod T)*b)‖ ≤
      2*C/(1+(M/T)*((L+1 : ℕ) : ℝ))^k := by
  classical
  let t : ℝ := M/T
  have ht : 0 < t := div_pos hM (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne T)))
  let I := Icc (-(L : ℤ)) (L : ℤ)
  let F (ℓ : ℤ) := schwartzCompletionWeight ψ t ℓ * ZMod.stdAddChar ((ℓ : ZMod T)*b)
  let G (ℓ : ℤ) := if ℓ ∈ I then F ℓ else 0
  let B := schwartzCompletionTail ψ t b L
  obtain ⟨hB, hbound⟩ := schwartzCompletionTail_estimate ψ b L k ht hC hdecay
  have hG : Summable G := summable_of_ne_finset_zero
    (s := I) (fun ℓ hℓ => by simp only [G, if_neg hℓ])
  have hF (ℓ : ℤ) : F ℓ = G ℓ + B ℓ := by
    by_cases hℓ : ℓ ∈ I
    · simp only [G, B, if_pos hℓ, schwartzCompletionTail, I, add_zero]
    · simp only [G, B, if_neg hℓ, schwartzCompletionTail, I, F, zero_add]
  have hFsum : (∑' ℓ, F ℓ) = (∑' ℓ, G ℓ) + ∑' ℓ, B ℓ := by
    simp_rw [hF]
    exact hG.tsum_add hB.of_norm
  have hGsum : (∑' ℓ, G ℓ) = ∑ ℓ ∈ I, F ℓ := by
    rw [tsum_eq_sum (s := I)]
    · exact sum_congr rfl (fun ℓ hℓ => if_pos hℓ)
    · intro ℓ hℓ
      exact if_neg hℓ
  rw [schwartzResiduePoisson b ψ hM S hneg hS]
  change ‖(∑' ℓ, F ℓ) - (∑ ℓ ∈ I, F ℓ)‖ ≤ 2*C/(1+t*((L+1 : ℕ) : ℝ))^k
  rw [hFsum, hGsum, add_sub_cancel_left]
  exact hbound
end H1Tail.TypeIII
end
end
/- H1BTypeIIIFirstCompletion -/
section
noncomputable section
open Finset
open scoped BigOperators SchwartzMap FourierTransform
namespace H1Tail.TypeIII
private theorem mul_three_norm_sub_le
    (a b : Fin 3 → ℂ) (U : ℝ) (e : Fin 3 → ℝ) (hU : 0 ≤ U)
    (ha : ∀ i, ‖a i‖ ≤ U) (hb : ∀ i, ‖b i‖ ≤ U)
    (h : ∀ i, ‖a i-b i‖ ≤ e i) :
    ‖a 0*(a 1*a 2) - b 0*(b 1*b 2)‖ ≤ U^2*(e 0 + e 1 + e 2) := by
  let F := (a 0-b 0)*(a 1*a 2)
  let G := b 0*((a 1-b 1)*a 2)
  let H := b 0*(b 1*(a 2-b 2))
  have hs : a 0*(a 1*a 2) - b 0*(b 1*b 2) = F+G+H := by
    dsimp only [F, G, H]
    ring
  have he : ∀ i, 0 ≤ e i := fun i => (norm_nonneg _).trans (h i)
  have hF : ‖F‖ ≤ e 0*(U*U) := by
    simp only [F, norm_mul]
    exact mul_le_mul (h 0) (mul_le_mul (ha 1) (ha 2) (norm_nonneg _) hU)
      (by positivity) (he 0)
  have hG : ‖G‖ ≤ U*(e 1*U) := by
    simp only [G, norm_mul]
    exact mul_le_mul (hb 0) (mul_le_mul (h 1) (ha 2) (norm_nonneg _) (he 1))
      (by positivity) hU
  have hH : ‖H‖ ≤ U*(U*e 2) := by
    simp only [H, norm_mul]
    exact mul_le_mul (hb 0) (mul_le_mul (hb 1) (h 2) (norm_nonneg _) hU)
      (by positivity) hU
  rw [hs]
  calc
    _ ≤ ‖F+G‖ + ‖H‖ := norm_add_le _ _
    _ ≤ ‖F‖ + ‖G‖ + ‖H‖ := add_le_add (norm_add_le _ _) (le_refl _)
    _ ≤ e 0*(U*U) + U*(e 1*U) + U*(U*e 2) := add_le_add (add_le_add hF hG) hH
    _ = _ := by ring
theorem threeAxisUnitDiscrepancy_truncation_error {n : ℕ} [NeZero n]
    (a : (ZMod n)ˣ) (G F : Fin 3 → (ZMod n)ˣ → ℂ) (U : ℝ) (e : Fin 3 → ℝ)
    (hU : 0 ≤ U) (hG : ∀ i u, ‖G i u‖ ≤ U) (hF : ∀ i u, ‖F i u‖ ≤ U)
    (he : ∀ i u, ‖G i u - F i u‖ ≤ e i) :
    ‖threeAxisUnitDiscrepancy a (G 0) (G 1) (G 2) -
      threeAxisUnitDiscrepancy a (F 0) (F 1) (F 2)‖ ≤
      2*(n.totient : ℝ)^3*U^2*(e 0+e 1+e 2) := by
  classical
  let W (u v z : (ZMod n)ˣ) :=
    (if (u*v)*z = a then (1 : ℂ) else 0) - (n.totient : ℂ)⁻¹
  have hφ : 0 < n.totient := by
    rw [← ZMod.card_units_eq_totient n]
    exact Fintype.card_pos
  have hφR : 0 < (n.totient : ℝ) := Nat.cast_pos.mpr hφ
  have hφinv : (n.totient : ℝ)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_iff₀ hφR).mpr (by
      rw [one_mul]
      exact_mod_cast (Nat.succ_le_iff.mpr hφ))
  have hW (u v z : (ZMod n)ˣ) : ‖W u v z‖ ≤ 2 := by
    have hh : ‖if (u*v)*z = a then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
    dsimp only [W]
    calc
      _ ≤ ‖if (u*v)*z = a then (1 : ℂ) else 0‖ + ‖(n.totient : ℂ)⁻¹‖ :=
        norm_sub_le _ _
      _ ≤ 1+1 := by
        rw [norm_inv, Complex.norm_natCast]
        exact add_le_add hh hφinv
      _ = 2 := by norm_num
  let T (u v z : (ZMod n)ˣ) :=
    G 0 u*(G 1 v*G 2 z) - F 0 u*(F 1 v*F 2 z)
  have hT (u v z : (ZMod n)ˣ) : ‖T u v z‖ ≤ U^2*(e 0+e 1+e 2) := by
    let f : Fin 3 → (ZMod n)ˣ := ![u,v,z]
    exact mul_three_norm_sub_le (fun i => G i (f i)) (fun i => F i (f i))
      U e hU (fun i => hG i (f i)) (fun i => hF i (f i)) (fun i => he i (f i))
  have heq :
      threeAxisUnitDiscrepancy a (G 0) (G 1) (G 2) -
        threeAxisUnitDiscrepancy a (F 0) (F 1) (F 2) =
      ∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ, ∑ z : (ZMod n)ˣ, W u v z * T u v z := by
    simp only [threeAxisUnitDiscrepancy, W, T, ← sum_sub_distrib, mul_sub]
  rw [heq]
  calc
    _ ≤ ∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ, ∑ z : (ZMod n)ˣ, ‖W u v z * T u v z‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ _u : (ZMod n)ˣ, ∑ _v : (ZMod n)ˣ, ∑ _z : (ZMod n)ˣ, 2*(U^2*(e 0+e 1+e 2)) := by
      simp only [norm_mul]
      exact sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun z _ =>
        mul_le_mul (hW u v z) (hT u v z) (norm_nonneg _) (by norm_num)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, ZMod.card_units_eq_totient]
      ring
theorem actualThreeAxisFirstCompletion_error {n : ℕ} [NeZero n] (a : (ZMod n)ˣ)
    (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (M C B : Fin 3 → ℝ) (D : Fin 3 → Finset ℕ)
    (L : Fin 3 → ℕ) (k : ℕ) (hM : ∀ i, 0 < M i) (hC : ∀ i, 0 ≤ C i)
    (hB : ∀ i, 0 ≤ B i)
    (hneg : ∀ i x, x < 0 → ψ i x = 0)
    (hD : ∀ i (m : ℕ), ψ i ((m : ℝ)/(M i)) ≠ 0 → m ∈ D i)
    (hψ : ∀ i (m : ℕ), m ∈ D i → ‖ψ i ((m : ℝ)/(M i))‖ ≤ B i)
    (hdecay : ∀ i y, ‖(𝓕 (ψ i)) y‖ ≤ C i/(1+|y|)^(k+2)) :
    let I (i : Fin 3) := Icc (-(L i : ℤ)) (L i : ℤ)
    let w (i : Fin 3) := schwartzCompletionWeight (ψ i) (M i/n)
    let f (i : Fin 3) (m : ℕ) := ψ i ((m : ℝ)/(M i))
    let e (i : Fin 3) := 2*C i/(1+(M i/n)*((L i+1 : ℕ) : ℝ))^k
    let U := ∑ i : Fin 3, (((D i).card : ℝ) * B i + e i)
    ‖(∑ u ∈ D 0, ∑ v ∈ D 1, ∑ z ∈ D 2,
        ((if ((u*v*z : ℕ) : ZMod n) = (a : ZMod n) then (1 : ℂ) else 0) -
          (if (u*v*z).Coprime n then (n.totient : ℂ)⁻¹ else 0)) *
          (f 0 u*(f 1 v*f 2 z))) -
      (∑ h₁ ∈ (I 0).filter (fun h : ℤ => h ≠ 0),
        ∑ h₂ ∈ (I 1).filter (fun h : ℤ => h ≠ 0), ∑ h₃ ∈ (I 2).filter (fun h : ℤ => h ≠ 0),
          (w 0 h₁*(w 1 h₂*w 2 h₃)) *
            threeAxisDiscrepancyTransform a (h₁ : ZMod n) (h₂ : ZMod n) (h₃ : ZMod n))‖ ≤
      2*(n.totient : ℝ)^3*U^2*(e 0+e 1+e 2) := by
  classical
  let I (i : Fin 3) := Icc (-(L i : ℤ)) (L i : ℤ)
  let w (i : Fin 3) := schwartzCompletionWeight (ψ i) (M i/n)
  let f (i : Fin 3) (m : ℕ) := ψ i ((m : ℝ)/(M i))
  let e (i : Fin 3) := 2*C i/(1+(M i/n)*((L i+1 : ℕ) : ℝ))^k
  let U := ∑ i : Fin 3, (((D i).card : ℝ) * B i + e i)
  let G (i : Fin 3) := threeAxisNatResidueFactor (D i) (f i) (n := n)
  let F (i : Fin 3) := threeAxisFiniteFourierFactor (I i) (w i) (n := n)
  have hb (i : Fin 3) : 0 ≤ ((D i).card : ℝ)*B i := mul_nonneg (Nat.cast_nonneg _) (hB i)
  have he (i : Fin 3) : 0 ≤ e i := by
    have hm := (hM i).le
    have hc := hC i
    change 0 ≤ 2*C i/(1+(M i/n)*((L i+1 : ℕ) : ℝ))^k
    positivity
  have hU : 0 ≤ U := by
    dsimp only [U]
    exact Finset.sum_nonneg fun i _ => add_nonneg (hb i) (he i)
  have hUlt (i : Fin 3) : ((D i).card : ℝ)*B i + e i ≤ U := by
    dsimp only [U]
    exact Finset.single_le_sum (fun j _ => add_nonneg (hb j) (he j)) (mem_univ i)
  have hG (i : Fin 3) (u : (ZMod n)ˣ) : ‖G i u‖ ≤ ((D i).card : ℝ)*B i := by
    let S := (D i).filter (fun (m : ℕ) => (m : ZMod n) = (u : ZMod n))
    calc
      _ ≤ ∑ m ∈ S, ‖f i m‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ S, B i := sum_le_sum fun m hm => hψ i m (mem_filter.mp hm).1
      _ = (S.card : ℝ)*B i := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (hB i)
  have hE (i : Fin 3) (u : (ZMod n)ˣ) : ‖G i u - F i u‖ ≤ e i :=
    schwartzResiduePoisson_truncation_succ_bound (u : ZMod n) (ψ i) (hM i) (hC i)
      (D i) (hneg i) (hD i) (L i) k (hdecay i)
  have hF (i : Fin 3) (u : (ZMod n)ˣ) : ‖F i u‖ ≤ U := by
    calc
      _ = ‖G i u - (G i u - F i u)‖ := by congr 1; ring
      _ ≤ ‖G i u‖ + ‖G i u - F i u‖ := norm_sub_le _ _
      _ ≤ _ := (add_le_add (hG i u) (hE i u)).trans (hUlt i)
  have hG' (i : Fin 3) (u : (ZMod n)ˣ) : ‖G i u‖ ≤ U :=
    (hG i u).trans ((le_add_of_nonneg_right (he i)).trans (hUlt i))
  dsimp only
  rw [← threeAxisUnitDiscrepancy_natResidues a (D 0) (D 1) (D 2) (f 0) (f 1) (f 2),
    ← threeAxisUnitDiscrepancy_finiteFourier_nonzero a (I 0) (I 1) (I 2) (w 0) (w 1) (w 2)]
  exact threeAxisUnitDiscrepancy_truncation_error a G F U e hU hG' hF hE
end H1Tail.TypeIII
end
end
/- H1BTypeIIIOriginalResidue -/
section
noncomputable section
namespace H1Tail.TypeIII
theorem markedShortProduct_discrepancy_eq {w m k : ℕ} [NeZero w]
    (h₂ : Nat.Coprime 2 w) (hm : m.Coprime w) :
    let a := -(ZMod.unitOfCoprime 2 h₂) * (ZMod.unitOfCoprime m hm)⁻¹
    ((if ((m*k : ℕ) : ZMod w) = -2 then (1 : ℂ) else 0) -
      (if (m*k).Coprime w then (w.totient : ℂ)⁻¹ else 0)) =
    ((if (k : ZMod w) = (a : ZMod w) then (1 : ℂ) else 0) -
      (if k.Coprime w then (w.totient : ℂ)⁻¹ else 0)) := by
  classical
  let M := ZMod.unitOfCoprime m hm
  let A := -(ZMod.unitOfCoprime 2 h₂) * M⁻¹
  have hM : (M : ZMod w) = (m : ZMod w) := ZMod.coe_unitOfCoprime m hm
  have hA : (A : ZMod w) = -2 * (↑M⁻¹ : ZMod w) := by
    simp only [A, Units.val_mul, Units.val_neg, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
  have hunit : ((m*k : ℕ) : ZMod w) = -2 ↔ (k : ZMod w) = (A : ZMod w) := by
    rw [Nat.cast_mul, ← hM, hA]
    have hInv : (↑M⁻¹ : ZMod w)*(M : ZMod w) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    constructor
    · intro h
      calc
        (k : ZMod w) = (↑M⁻¹ : ZMod w)*((M : ZMod w)*(k : ZMod w)) := by
          rw [← mul_assoc, hInv, one_mul]
        _ = _ := by rw [h, mul_comm]
    · intro h
      rw [h]
      calc
        _ = (-2 : ZMod w)*((↑M⁻¹ : ZMod w)*(M : ZMod w)) := by ac_rfl
        _ = _ := by rw [hInv, mul_one]
  have hc : (m*k).Coprime w ↔ k.Coprime w :=
    ⟨fun h => (Nat.coprime_mul_iff_left.mp h).2,
      fun h => Nat.coprime_mul_iff_left.mpr ⟨hm,h⟩⟩
  change ((if ((m*k : ℕ) : ZMod w) = -2 then (1 : ℂ) else 0) -
      (if (m*k).Coprime w then (w.totient : ℂ)⁻¹ else 0)) =
    ((if (k : ZMod w) = (A : ZMod w) then (1 : ℂ) else 0) -
      (if k.Coprime w then (w.totient : ℂ)⁻¹ else 0))
  apply congrArg₂ (fun u v : ℂ => u - v)
  · by_cases h : (k : ZMod w) = (A : ZMod w)
    · simp only [if_pos (hunit.mpr h), if_pos h]
    · simp only [if_neg (fun h' => h (hunit.mp h')), if_neg h]
  · by_cases h : k.Coprime w
    · simp only [if_pos (hc.mpr h), if_pos h]
    · simp only [if_neg (fun h' => h (hc.mp h')), if_neg h]
theorem markedShortProduct_discrepancy_nonunit {w m k : ℕ} [NeZero w]
    (h₂ : Nat.Coprime 2 w) (hm : ¬m.Coprime w) :
    ((if ((m*k : ℕ) : ZMod w) = -2 then (1 : ℂ) else 0) -
      (if (m*k).Coprime w then (w.totient : ℂ)⁻¹ else 0)) = 0 := by
  classical
  have ha : IsUnit (-2 : ZMod w) := by
    let a := -(ZMod.unitOfCoprime 2 h₂)
    have h : (a : ZMod w) = -2 := by simp [a, ZMod.coe_unitOfCoprime]
    rw [← h]
    exact a.isUnit
  have hc : ¬ (m*k).Coprime w :=
    fun hh => hm (Nat.coprime_mul_iff_left.mp hh).1
  have hmod : ((m*k : ℕ) : ZMod w) ≠ -2 := by
    intro h
    apply hc
    exact (ZMod.isUnit_iff_coprime (m*k) w).mp (h.symm ▸ ha : IsUnit ((m*k : ℕ) : ZMod w))
  simp only [if_neg hmod, if_neg hc, sub_self]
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
private def markedThreeAxisBox (w m : ℕ) (D : Fin 3 → Finset ℕ) (f : Fin 3 → ℕ → ℂ) : ℂ :=
  ∑ u ∈ D 0, ∑ v ∈ D 1, ∑ z ∈ D 2,
    ((if ((m*(u*v*z) : ℕ) : ZMod w) = -2 then (1 : ℂ) else 0) -
      (if (m*(u*v*z)).Coprime w then (w.totient : ℂ)⁻¹ else 0)) *
      (f 0 u*(f 1 v*f 2 z))
private def markedThreeAxisResidue {w m : ℕ} (h₂ : Nat.Coprime 2 w) (hm : m.Coprime w) :
    (ZMod w)ˣ :=
  -(ZMod.unitOfCoprime 2 h₂) * (ZMod.unitOfCoprime m hm)⁻¹
private def threeAxisHomogeneousWeight (w : ℕ) (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ)
    (h₁ h₂ h₃ : ℤ) : ℂ :=
  (𝓕 (ψ 0)) ((N 0/w)*h₁) *
    ((𝓕 (ψ 1)) ((N 1/w)*h₂) * (𝓕 (ψ 2)) ((N 2/w)*h₃))
private def threeAxisFirstPoissonPrefix (w : ℕ) (N : Fin 3 → ℝ) : ℂ :=
  ((N 0*N 1*N 2/(w : ℝ)^3 : ℝ) : ℂ)
private def threeAxisHomogeneousDiscrepancy {w : ℕ} [NeZero w] (a : (ZMod w)ˣ)
    (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ) (L : Fin 3 → ℕ) : ℂ :=
  threeAxisFirstPoissonPrefix w N *
    ∑ h₁ ∈ firstNonzeroFourierAxis (L 0), ∑ h₂ ∈ firstNonzeroFourierAxis (L 1),
      ∑ h₃ ∈ firstNonzeroFourierAxis (L 2),
        threeAxisHomogeneousWeight w ψ N h₁ h₂ h₃ *
          threeAxisDiscrepancyTransform a (h₁ : ZMod w) (h₂ : ZMod w) (h₃ : ZMod w)
theorem markedThreeAxisBox_nonunit {w m : ℕ} [NeZero w]
    (h₂ : Nat.Coprime 2 w) (hm : ¬m.Coprime w)
    (D : Fin 3 → Finset ℕ) (f : Fin 3 → ℕ → ℂ) :
    markedThreeAxisBox w m D f = 0 := by
  simp only [markedThreeAxisBox, markedShortProduct_discrepancy_nonunit h₂ hm,
    zero_mul, sum_const_zero]
private theorem markedThreeAxisBox_eq {w m : ℕ} [NeZero w]
    (h₂ : Nat.Coprime 2 w) (hm : m.Coprime w)
    (D : Fin 3 → Finset ℕ) (f : Fin 3 → ℕ → ℂ) :
    markedThreeAxisBox w m D f =
      ∑ u ∈ D 0, ∑ v ∈ D 1, ∑ z ∈ D 2,
        ((if ((u*v*z : ℕ) : ZMod w) = (markedThreeAxisResidue h₂ hm : ZMod w)
          then (1 : ℂ) else 0) -
          (if (u*v*z).Coprime w then (w.totient : ℂ)⁻¹ else 0)) *
          (f 0 u*(f 1 v*f 2 z)) := by
  unfold markedThreeAxisBox
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro z _
  exact congrArg (fun x : ℂ => x*(f 0 u*(f 1 v*f 2 z)))
    (markedShortProduct_discrepancy_eq (k := u*v*z) h₂ hm)
private theorem threeAxisSchwartzWeight_factor (w : ℕ)
    (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ) (h₁ h₂ h₃ : ℤ) :
    schwartzCompletionWeight (ψ 0) (N 0/w) h₁ *
      (schwartzCompletionWeight (ψ 1) (N 1/w) h₂ *
        schwartzCompletionWeight (ψ 2) (N 2/w) h₃) =
      threeAxisFirstPoissonPrefix w N * threeAxisHomogeneousWeight w ψ N h₁ h₂ h₃ := by
  have hp : (N 0/(w : ℝ))*(N 1/w)*(N 2/w) = N 0*N 1*N 2/(w : ℝ)^3 := by
    rw [div_mul_div_comm, div_mul_div_comm] <;> congr 1 <;> ring
  unfold schwartzCompletionWeight threeAxisFirstPoissonPrefix threeAxisHomogeneousWeight
  simp only [Complex.real_smul]
  rw [← hp, Complex.ofReal_mul, Complex.ofReal_mul]
  ac_rfl
theorem markedThreeAxisFirstCompletion_homogeneous_error {w m : ℕ} [NeZero w]
    (h₂ : Nat.Coprime 2 w) (hm : m.Coprime w)
    (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N C B : Fin 3 → ℝ) (D : Fin 3 → Finset ℕ)
    (L : Fin 3 → ℕ) (j : ℕ) (hN : ∀ i, 0 < N i) (hC : ∀ i, 0 ≤ C i)
    (hB : ∀ i, 0 ≤ B i)
    (hneg : ∀ i x, x < 0 → ψ i x = 0)
    (hD : ∀ i (b : ℕ), ψ i ((b : ℝ)/(N i)) ≠ 0 → b ∈ D i)
    (hψ : ∀ i (b : ℕ), b ∈ D i → ‖ψ i ((b : ℝ)/(N i))‖ ≤ B i)
    (hdecay : ∀ i y, ‖(𝓕 (ψ i)) y‖ ≤ C i/(1+|y|)^(j+2)) :
    let f (i : Fin 3) (b : ℕ) := ψ i ((b : ℝ)/(N i))
    let e (i : Fin 3) := 2*C i/(1+(N i/w)*((L i+1 : ℕ) : ℝ))^j
    let U := ∑ i : Fin 3, (((D i).card : ℝ) * B i + e i)
    ‖markedThreeAxisBox w m D f -
      threeAxisHomogeneousDiscrepancy (markedThreeAxisResidue h₂ hm) ψ N L‖ ≤
      2*(w.totient : ℝ)^3*U^2*(e 0+e 1+e 2) := by
  have h := actualThreeAxisFirstCompletion_error (markedThreeAxisResidue h₂ hm)
    ψ N C B D L j hN hC hB hneg hD hψ hdecay
  dsimp only at h ⊢
  rw [markedThreeAxisBox_eq h₂ hm]
  unfold threeAxisHomogeneousDiscrepancy
  simp only [firstNonzeroFourierAxis, mul_sum, threeAxisSchwartzWeight_factor, mul_assoc] at h ⊢
  exact h
theorem mem_firstNonzeroFourierAxis_iff (L : ℕ) (h : ℤ) :
    h ∈ firstNonzeroFourierAxis L ↔ 0 < h.natAbs ∧ h.natAbs ≤ L := by
  rw [firstNonzeroFourierAxis, mem_filter]
  have hb : h ∈ Icc (-(L : ℤ)) (L : ℤ) ↔ h.natAbs ≤ L := by
    rw [mem_Icc, ← abs_le, ← Int.natCast_natAbs]
    exact_mod_cast (Iff.rfl : h.natAbs ≤ L ↔ h.natAbs ≤ L)
  rw [hb, Int.natAbs_pos, and_comm]
end H1Tail.TypeIII
end
end
/- H1BTypeIIIAbelTensor -/
section
noncomputable section
open Finset
open scoped SchwartzMap FourierTransform
namespace H1Tail.TypeIII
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
end H1Tail.TypeIII
end
end
/- H1BTypeIIIExceptionalWeights -/
section
noncomputable section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Tail.TypeIII
private theorem shifted_divisor_power_moment_le
    (S : Finset ℕ) {N : ℕ} (hS : S ⊆ Ioc 0 N) (d k : ℕ) (hN : 1 ≤ N+d) :
    (∑ n ∈ S, (fouvryTau 2 (n+d) : ℝ)^k) ≤
      (N+d : ℝ)*(1+Real.log (N+d))^(2^k-1) := by
  let e : ℕ ↪ ℕ := ⟨fun n => n+d, fun _ _ h => Nat.add_right_cancel h⟩
  have hmap : S.map e ⊆ Ioc 0 (N+d) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_map.mp hn
    obtain ⟨hm0, hmN⟩ := mem_Ioc.mp (hS hm)
    exact mem_Ioc.mpr ⟨hm0.trans_le (Nat.le_add_right m d),
      Nat.add_le_add_right hmN d⟩
  have hR : (1 : ℝ) ≤ ((N+d : ℕ) : ℝ) := by exact_mod_cast hN
  calc
    _ = ∑ n ∈ S.map e, (fouvryTau 2 n : ℝ)^k := (sum_map S e _).symm
    _ ≤ ∑ n ∈ Ioc 0 (N+d), (fouvryTau 2 n : ℝ)^k :=
      sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => by positivity)
    _ ≤ _ := by
      have hb := sum_fouvryTau_pow_le_real (by norm_num : 1 ≤ (2 : ℕ)) k hR
      rw [Nat.floor_natCast] at hb
      simpa only [Nat.cast_pow, Nat.cast_add] using hb
theorem markedDivisorWeights_exceptional_set_sq_le
    (S : Finset ℕ) {N : ℕ} (hS : S ⊆ Ioc 0 N) (a b : ℕ) :
    let K := max (2^(4*a)-1) (2^(4*b)-1)
    (∑ n ∈ S, (n.divisors.card : ℝ)^a*((n+2).divisors.card : ℝ)^b)^2 ≤
      (S.card : ℝ) * ((N : ℝ)+2) * (1+Real.log ((N : ℝ)+2))^K := by
  let K := max (2^(4*a)-1) (2^(4*b)-1)
  let F (n : ℕ) := (fouvryTau 2 n : ℝ)^a*(fouvryTau 2 (n+2) : ℝ)^b
  let L := 1+Real.log ((N : ℝ)+2)
  have hN : 1 ≤ N+2 := by omega
  have hnR : (1 : ℝ) ≤ (N : ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hL : 1 ≤ L := by
    change 1 ≤ 1+Real.log ((N : ℝ)+2)
    linarith [Real.log_nonneg hnR]
  have hS' : S ⊆ Ioc 0 (N+2) := by
    intro n hn
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp (hS hn)).1,
      (mem_Ioc.mp (hS hn)).2.trans (Nat.le_add_right _ _)⟩
  have hL₁ : (∑ n ∈ S, (fouvryTau 2 n : ℝ)^(4*a)) ≤ ((N : ℝ)+2)*L^K := by
    have ha := shifted_divisor_power_moment_le S hS' 0 (4*a) (by simpa only [add_zero] using hN)
    have hb := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (le_max_left (2^(4*a)-1) (2^(4*b)-1))) (by positivity : 0 ≤ (N : ℝ)+2)
    exact (by simpa only [Nat.cast_add, Nat.cast_zero, Nat.cast_ofNat, add_zero, L] using ha :
      (∑ n ∈ S, (fouvryTau 2 n : ℝ)^(4*a)) ≤ ((N : ℝ)+2)*L^(2^(4*a)-1)).trans hb
  have hL₂ : (∑ n ∈ S, (fouvryTau 2 (n+2) : ℝ)^(4*b)) ≤ ((N : ℝ)+2)*L^K := by
    have ha := shifted_divisor_power_moment_le S hS 2 (4*b) hN
    have hb := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (le_max_right (2^(4*a)-1) (2^(4*b)-1))) (by positivity : 0 ≤ (N : ℝ)+2)
    exact (by simpa only [Nat.cast_add, Nat.cast_ofNat] using ha :
      (∑ n ∈ S, (fouvryTau 2 (n+2) : ℝ)^(4*b)) ≤ ((N : ℝ)+2)*L^(2^(4*b)-1)).trans hb
  have hFn (n : ℕ) : F n^2 ≤
      ((fouvryTau 2 n : ℝ)^(4*a)+(fouvryTau 2 (n+2) : ℝ)^(4*b))/2 := by
    have hpow (x : ℝ) (c : ℕ) : x^(4*c) = ((x^c)^2)^2 := by
      simp only [← pow_mul]
      congr 1
      omega
    rw [hpow, hpow]
    dsimp only [F]
    nlinarith [sq_nonneg (((fouvryTau 2 n : ℝ)^a)^2 - ((fouvryTau 2 (n+2) : ℝ)^b)^2)]
  have hMass : (∑ n ∈ S, F n^2) ≤ ((N : ℝ)+2)*L^K := by
    refine (sum_le_sum (fun n _ => hFn n)).trans ?_
    simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
    linarith only [hL₁, hL₂]
  have hCS := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) F
  change _ ≤ (S.card : ℝ)*((N : ℝ)+2)*L^K
  simp only [← fouvryTau_two]
  change (∑ n ∈ S, F n)^2 ≤ _
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hCS
  calc
    _ ≤ (S.card : ℝ) * ∑ n ∈ S, F n^2 := hCS
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hMass (Nat.cast_nonneg _)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIRoughHardTransfer -/
section
noncomputable section
open Finset Filter
open AnalyticNumberTheory.Mertens
open H1Transfer.TwoDivisor
open scoped Topology
namespace H1Tail.TypeIII
private def hardBandResidueWeight (qr : ℕ × ℕ) (n : ℕ) : ℝ :=
  if (n : ZMod (qr.1*qr.2)) = -2 then 1 else 0
private def hardBandPrincipalWeight (qr : ℕ × ℕ) (n : ℕ) : ℝ :=
  if n.Coprime (qr.1*qr.2) then ((qr.1*qr.2).totient : ℝ)⁻¹ else 0
theorem hardBandWeights_cast_sub_eq (qr : ℕ × ℕ) (n : ℕ) :
    (hardBandResidueWeight qr n : ℂ)-(hardBandPrincipalWeight qr n : ℂ) =
      ((if (n : ZMod (qr.1*qr.2)) = -2 then (1 : ℂ) else 0) -
        (if n.Coprime (qr.1*qr.2) then ((qr.1*qr.2).totient : ℂ)⁻¹ else 0)) := by
  unfold hardBandResidueWeight hardBandPrincipalWeight
  split_ifs <;> push_cast <;> rfl
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardSchwartzApprox -/
section
noncomputable section
open Finset Set Filter MeasureTheory
open scoped SchwartzMap FourierTransform Topology BigOperators ContDiff Classical
namespace H1Tail.TypeIII
private def hardSchwartzAxisWeight (a b δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t-a)/δ) - Real.smoothTransition ((t-(b-δ))/δ)
private theorem hardSchwartzAffine_contDiff (c δ : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => (t-c)/δ) := by fun_prop
theorem hardSchwartzAxisWeight_contDiff (a b δ : ℝ) :
    ContDiff ℝ ∞ (hardSchwartzAxisWeight a b δ) := by
  exact (Real.smoothTransition.contDiff.comp (hardSchwartzAffine_contDiff a δ)).sub
    (Real.smoothTransition.contDiff.comp (hardSchwartzAffine_contDiff (b-δ) δ))
theorem hardSchwartzAxisWeight_nonneg {a b δ : ℝ} (hδ : 0 < δ)
    (hgap : a+δ ≤ b) (t : ℝ) : 0 ≤ hardSchwartzAxisWeight a b δ t := by
  unfold hardSchwartzAxisWeight
  apply sub_nonneg.mpr
  apply Real.smoothTransition.monotone
  exact div_le_div_of_nonneg_right (by linarith) hδ.le
theorem hardSchwartzAxisWeight_le_one (a b δ t : ℝ) :
    hardSchwartzAxisWeight a b δ t ≤ 1 := by
  unfold hardSchwartzAxisWeight
  exact sub_le_iff_le_add.mpr
    ((Real.smoothTransition.le_one _).trans
      (le_add_of_nonneg_right (Real.smoothTransition.nonneg _)))
theorem hardSchwartzAxisWeight_zero_of_le {a b δ t : ℝ}
    (hδ : 0 < δ) (hgap : a+δ ≤ b) (ht : t ≤ a) :
    hardSchwartzAxisWeight a b δ t = 0 := by
  have h₁ : (t-a)/δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h₂ : (t-(b-δ))/δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  simp only [hardSchwartzAxisWeight, Real.smoothTransition.zero_of_nonpos h₁,
    Real.smoothTransition.zero_of_nonpos h₂, sub_self]
theorem hardSchwartzAxisWeight_zero_of_ge {a b δ t : ℝ}
    (hδ : 0 < δ) (hgap : a+δ ≤ b) (ht : b ≤ t) :
    hardSchwartzAxisWeight a b δ t = 0 := by
  have h₁ : 1 ≤ (t-a)/δ := (le_div_iff₀ hδ).mpr (by linarith)
  have h₂ : 1 ≤ (t-(b-δ))/δ := (le_div_iff₀ hδ).mpr (by linarith)
  simp only [hardSchwartzAxisWeight, Real.smoothTransition.one_of_one_le h₁,
    Real.smoothTransition.one_of_one_le h₂, sub_self]
theorem hardSchwartzAxisWeight_support_subset {a b δ : ℝ}
    (hδ : 0 < δ) (hgap : a+δ ≤ b) :
    Function.support (hardSchwartzAxisWeight a b δ) ⊆ Set.Ioo a b := by
  intro t ht
  exact ⟨lt_of_not_ge (fun h => ht (hardSchwartzAxisWeight_zero_of_le hδ hgap h)),
    lt_of_not_ge (fun h => ht (hardSchwartzAxisWeight_zero_of_ge hδ hgap h))⟩
theorem hardSchwartzAxisWeight_hasCompactSupport {a b δ : ℝ}
    (hδ : 0 < δ) (hgap : a+δ ≤ b) : HasCompactSupport (hardSchwartzAxisWeight a b δ) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal ((hardSchwartzAxisWeight_support_subset hδ hgap).trans
      Set.Ioo_subset_Icc_self) isClosed_Icc)
private def hardSchwartzAxis (a b δ : ℝ) (hδ : 0 < δ) (hgap : a+δ ≤ b) : 𝓢(ℝ, ℂ) :=
  ((hardSchwartzAxisWeight_hasCompactSupport hδ hgap).comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (hardSchwartzAxisWeight_contDiff a b δ))
@[simp]
theorem hardSchwartzAxis_apply (a b δ : ℝ) (hδ : 0 < δ) (hgap : a+δ ≤ b) (t : ℝ) :
    hardSchwartzAxis a b δ hδ hgap t = (hardSchwartzAxisWeight a b δ t : ℂ) := rfl
theorem hardSchwartzAxis_zero_of_negative {a b δ : ℝ} (ha : 0 ≤ a)
    (hδ : 0 < δ) (hgap : a+δ ≤ b) {t : ℝ} (ht : t < 0) :
    hardSchwartzAxis a b δ hδ hgap t = 0 := by
  simp only [hardSchwartzAxis_apply,
    hardSchwartzAxisWeight_zero_of_le hδ hgap (ht.le.trans ha), Complex.ofReal_zero]
private def hardSchwartzAxisNatSupport (N a b : ℝ) : Finset ℕ :=
  Ioc ⌊a*N⌋₊ ⌊b*N⌋₊
theorem mem_hardSchwartzAxisNatSupport_iff {N a b : ℝ} (hN : 0 < N)
    (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    n ∈ hardSchwartzAxisNatSupport N a b ↔ a < (n : ℝ)/N ∧ (n : ℝ)/N ≤ b := by
  rw [hardSchwartzAxisNatSupport, Finset.mem_Ioc,
    Nat.floor_lt (mul_nonneg ha hN.le), Nat.le_floor_iff (mul_nonneg (ha.trans hab) hN.le),
    lt_div_iff₀ hN, div_le_iff₀ hN]
theorem hardSchwartzAxis_mem_natSupport_of_ne_zero {N a b δ : ℝ}
    (hN : 0 < N) (ha : 0 ≤ a) (hδ : 0 < δ) (hgap : a+δ ≤ b) (n : ℕ)
    (hn : hardSchwartzAxis a b δ hδ hgap ((n : ℝ)/N) ≠ 0) :
    n ∈ hardSchwartzAxisNatSupport N a b := by
  have hn' : (n : ℝ)/N ∈ Function.support (hardSchwartzAxisWeight a b δ) := by
    exact fun h => hn (by simp only [hardSchwartzAxis_apply, h, Complex.ofReal_zero])
  obtain ⟨hlo,hhi⟩ := hardSchwartzAxisWeight_support_subset hδ hgap hn'
  exact (mem_hardSchwartzAxisNatSupport_iff hN ha (by linarith) n).mpr ⟨hlo,hhi.le⟩
private def hardSchwartzStep (t : ℝ) : ℂ := (Real.smoothTransition t : ℂ)
private theorem hardSchwartzStep_contDiff : ContDiff ℝ ∞ hardSchwartzStep :=
  Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff
private theorem hardSchwartzStep_affine_contDiff (c δ : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => hardSchwartzStep ((t-c)/δ)) := by
  exact hardSchwartzStep_contDiff.comp (hardSchwartzAffine_contDiff c δ)
private theorem hardSchwartz_finite_order_le (j : ℕ) : (j : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
private theorem hardSchwartzStep_deriv_bound (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖iteratedDeriv j hardSchwartzStep t‖ ≤ C := by
  cases j with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    intro t
    simpa only [iteratedDeriv_zero, hardSchwartzStep,
      Complex.norm_of_nonneg (Real.smoothTransition.nonneg t)] using Real.smoothTransition.le_one t
  | succ j =>
    let g (t : ℝ) := ‖iteratedDeriv (j+1) hardSchwartzStep t‖
    have hg : Continuous g :=
      (ContDiff.continuous_iteratedDeriv (j+1) hardSchwartzStep_contDiff
        (hardSchwartz_finite_order_le _)).norm
    have hI : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
    obtain ⟨z,hz,hmax⟩ := hI.exists_isMaxOn ⟨0,by norm_num⟩ hg.continuousOn
    refine ⟨g z+1,add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one,?_⟩
    intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · exact (hmax ht).trans (le_add_of_nonneg_right zero_le_one)
    · have hv : iteratedDeriv (j+1) hardSchwartzStep t = 0 := by
        by_cases ht₀ : t < 0
        · have he : hardSchwartzStep =ᶠ[𝓝 t] (fun _ => (0 : ℂ)) := by
            filter_upwards [Iio_mem_nhds ht₀] with y hy
            simp only [hardSchwartzStep, Real.smoothTransition.zero_of_nonpos hy.le,
              Complex.ofReal_zero]
          simpa only [iteratedDeriv_const, Nat.succ_ne_zero, if_false] using
            Filter.EventuallyEq.iteratedDeriv_eq (j+1) he
        · have ht₁ : 1 < t := lt_of_not_ge (fun h => ht ⟨le_of_not_gt ht₀,h⟩)
          have he : hardSchwartzStep =ᶠ[𝓝 t] (fun _ => (1 : ℂ)) := by
            filter_upwards [Ioi_mem_nhds ht₁] with y hy
            simp only [hardSchwartzStep, Real.smoothTransition.one_of_one_le hy.le,
              Complex.ofReal_one]
          simpa only [iteratedDeriv_const, Nat.succ_ne_zero, if_false] using
            Filter.EventuallyEq.iteratedDeriv_eq (j+1) he
      rw [hv, norm_zero]
      exact add_nonneg (norm_nonneg _) zero_le_one
private theorem hardSchwartzStep_deriv_translate_dilate (j : ℕ) (c δ t : ℝ) :
    iteratedDeriv j (fun x : ℝ => hardSchwartzStep ((x-c)/δ)) t =
      (δ⁻¹)^j • iteratedDeriv j hardSchwartzStep ((t-c)/δ) := by
  have h : ContDiff ℝ (↑j) hardSchwartzStep := hardSchwartzStep_contDiff.of_le (hardSchwartz_finite_order_le j)
  have hc := iteratedDeriv_comp_sub_const j (fun y : ℝ => hardSchwartzStep (δ⁻¹*y)) c
  have hd := iteratedDeriv_comp_const_smul h δ⁻¹
  calc
    _ = iteratedDeriv j (fun y : ℝ => hardSchwartzStep (δ⁻¹*y)) (t-c) := by
      simpa only [div_eq_mul_inv, mul_comm] using congrFun hc t
    _ = _ := by
      simpa only [div_eq_mul_inv, mul_comm] using congrFun hd (t-c)
theorem hardSchwartzAxis_deriv_bound (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b δ : ℝ) (hδ : 0 < δ) (hgap : a+δ ≤ b) (t : ℝ),
      ‖iteratedDeriv j (hardSchwartzAxis a b δ hδ hgap : ℝ → ℂ) t‖ ≤ C*(δ⁻¹)^j := by
  obtain ⟨C,hC,hbound⟩ := hardSchwartzStep_deriv_bound j
  refine ⟨2*C,by positivity,?_⟩
  intro a b δ hδ hgap t
  have he : (hardSchwartzAxis a b δ hδ hgap : ℝ → ℂ) =
      fun x => hardSchwartzStep ((x-a)/δ) - hardSchwartzStep ((x-(b-δ))/δ) := by
    funext x
    simp only [hardSchwartzAxis_apply, hardSchwartzAxisWeight, hardSchwartzStep, Complex.ofReal_sub]
  rw [he, iteratedDeriv_fun_sub
    ((hardSchwartzStep_affine_contDiff a δ).of_le (hardSchwartz_finite_order_le j)).contDiffAt
    ((hardSchwartzStep_affine_contDiff (b-δ) δ).of_le (hardSchwartz_finite_order_le j)).contDiffAt,
    hardSchwartzStep_deriv_translate_dilate, hardSchwartzStep_deriv_translate_dilate]
  calc
    _ ≤ ‖(δ⁻¹)^j • iteratedDeriv j hardSchwartzStep ((t-a)/δ)‖ +
        ‖(δ⁻¹)^j • iteratedDeriv j hardSchwartzStep ((t-(b-δ))/δ)‖ := norm_sub_le _ _
    _ ≤ (δ⁻¹)^j*C+(δ⁻¹)^j*C := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (δ⁻¹)^j by positivity)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hbound _) (by positivity))
        (mul_le_mul_of_nonneg_left (hbound _) (by positivity))
    _ = _ := by ring
private theorem hardSchwartzAxis_deriv_zero_outside {a b δ : ℝ} (hδ : 0 < δ)
    (hgap : a+δ ≤ b) (j : ℕ) {t : ℝ} (ht : t ∉ Set.Icc a b) :
    iteratedDeriv j (hardSchwartzAxis a b δ hδ hgap : ℝ → ℂ) t = 0 := by
  have h : (hardSchwartzAxis a b δ hδ hgap : ℝ → ℂ) =ᶠ[𝓝 t] (fun _ => 0) := by
    by_cases ht₀ : t < a
    · filter_upwards [Iio_mem_nhds ht₀] with y hy
      simp only [hardSchwartzAxis_apply, hardSchwartzAxisWeight_zero_of_le hδ hgap hy.le,
        Complex.ofReal_zero]
    · have ht₁ : b < t := lt_of_not_ge (fun h => ht ⟨le_of_not_gt ht₀,h⟩)
      filter_upwards [Ioi_mem_nhds ht₁] with y hy
      simp only [hardSchwartzAxis_apply, hardSchwartzAxisWeight_zero_of_ge hδ hgap hy.le,
        Complex.ofReal_zero]
  simpa using Filter.EventuallyEq.iteratedDeriv_eq j h
theorem hardSchwartzAxis_input_seminorm (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (a b δ : ℝ), 0 ≤ a → b ≤ 4 →
      ∀ (hδ : 0 < δ) (hgap : a+δ ≤ b),
      SchwartzMap.seminorm ℂ k j (hardSchwartzAxis a b δ hδ hgap) ≤ C*4^k*(δ⁻¹)^j := by
  obtain ⟨C,hC,hbound⟩ := hardSchwartzAxis_deriv_bound j
  refine ⟨C,hC,?_⟩
  intro k a b δ ha hb hδ hgap
  apply SchwartzMap.seminorm_le_bound' ℂ k j _ (by positivity)
  intro t
  by_cases ht : t ∈ Set.Icc a b
  · have h₀ : 0 ≤ t := ha.trans ht.1
    have ht' : |t| ≤ 4 := by rw [abs_of_nonneg h₀]; exact ht.2.trans hb
    calc
      _ ≤ (4 : ℝ)^k*(C*(δ⁻¹)^j) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht' k) (hbound _ _ _ hδ hgap t)
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [hardSchwartzAxis_deriv_zero_outside hδ hgap j ht, norm_zero, mul_zero]
    positivity
private theorem hardSchwartzAxis_one_le_inv {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 ≤ δ⁻¹ := by
  rw [← one_div]
  exact (le_div_iff₀ hδ).2 (by simpa using hδ₁)
theorem hardSchwartzAxis_fourier_seminorm (n k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b δ : ℝ), 0 ≤ a → b ≤ 4 → δ ≤ 1 →
      ∀ (hδ : 0 < δ) (hgap : a+δ ≤ b),
      SchwartzMap.seminorm ℂ n k (𝓕 (hardSchwartzAxis a b δ hδ hgap)) ≤
        C*(δ⁻¹)^n := by
  classical
  choose D hD haxis using hardSchwartzAxis_input_seminorm
  let μ : Measure ℝ := volume
  let d : ℕ := μ.integrablePower
  let A : ℝ := (2 : ℝ)^d *
    (∫ x : ℝ, (1+‖x‖)^(-(d : ℝ)) ∂μ)
  have hA : 0 ≤ A := by
    apply mul_nonneg (by positivity)
    exact integral_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
  let B : ℝ := ∑ l ∈ Finset.range (n+1), D l
  have hB : 0 ≤ B := Finset.sum_nonneg (fun l _ => (hD l).le)
  let P := (Finset.range (k+1)).product (Finset.range (n+1))
  let F : ℝ := (2*Real.pi)^k*(2*(k : ℝ)+2)^n
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let K : ℝ := (P.card : ℝ) * (A*(B*(1+(4 : ℝ)^(k+d))))
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg hA (mul_nonneg hB (by positivity)))
  refine ⟨1+F*K, by linarith [mul_nonneg hF hK], ?_⟩
  intro a b δ ha hb hδ₁ hδ hgap
  let f := hardSchwartzAxis a b δ hδ hgap
  have hδinv := hardSchwartzAxis_one_le_inv hδ hδ₁
  have hterm (p : ℕ × ℕ) (hp : p ∈ P) :
      (∫ x : ℝ, ‖x‖^p.1*‖iteratedFDeriv ℝ p.2 f x‖ ∂μ) ≤
        A*(B*(1+(4 : ℝ)^(k+d)))*(δ⁻¹)^n := by
    obtain ⟨hp₀, hp₁⟩ := Finset.mem_product.mp hp
    have hk : p.1 ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hp₀)
    have hn : p.2 ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hp₁)
    have hDle : D p.2 ≤ B :=
      Finset.single_le_sum (fun l _ => (hD l).le) hp₁
    have hfour : (4 : ℝ)^(p.1+d) ≤ (4 : ℝ)^(k+d) :=
      pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hk d)
    have hinv : (δ⁻¹)^p.2 ≤ (δ⁻¹)^n := pow_le_pow_right₀ hδinv hn
    have hprod : D p.2*(1+(4 : ℝ)^(p.1+d)) ≤ B*(1+(4 : ℝ)^(k+d)) :=
      mul_le_mul hDle (add_le_add (le_refl (1 : ℝ)) hfour) (by positivity) hB
    calc
      _ ≤ A*(SchwartzMap.seminorm ℂ 0 p.2 f +
            SchwartzMap.seminorm ℂ (p.1+d) p.2 f) :=
        SchwartzMap.integral_pow_mul_iteratedFDeriv_le ℂ μ f p.1 p.2
      _ ≤ A*(D p.2*4^0*(δ⁻¹)^p.2 + D p.2*4^(p.1+d)*(δ⁻¹)^p.2) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (haxis p.2 0 a b δ ha hb hδ hgap)
          (haxis p.2 (p.1+d) a b δ ha hb hδ hgap)) hA
      _ = A*(D p.2*(1+(4 : ℝ)^(p.1+d))*(δ⁻¹)^p.2) := by ring
      _ ≤ A*(B*(1+(4 : ℝ)^(k+d))*(δ⁻¹)^n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hprod hinv (by positivity) (mul_nonneg hB (by positivity))) hA
      _ = _ := by ring
  have hsum :
      (∑ p ∈ P, ∫ x : ℝ, ‖x‖^p.1*‖iteratedFDeriv ℝ p.2 f x‖ ∂μ) ≤
        K*(δ⁻¹)^n := by
    calc
      _ ≤ ∑ _p ∈ P, A*(B*(1+(4 : ℝ)^(k+d)))*(δ⁻¹)^n :=
        Finset.sum_le_sum hterm
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, K]
        ring
  apply SchwartzMap.seminorm_le_bound ℂ n k (𝓕 f)
    (mul_nonneg (by linarith [mul_nonneg hF hK]) (by positivity))
  intro y
  rw [SchwartzMap.fourier_coe]
  calc
    _ ≤ F*(∑ p ∈ P, ∫ x : ℝ, ‖x‖^p.1*‖iteratedFDeriv ℝ p.2 f x‖ ∂μ) :=
      Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := (k : ℕ∞)) (N := (n : ℕ∞))
        (f.smooth n) (fun u v _ _ => SchwartzMap.integrable_pow_mul_iteratedFDeriv μ f u v)
        (k := k) (n := n) le_rfl le_rfl y
    _ ≤ F*(K*(δ⁻¹)^n) := mul_le_mul_of_nonneg_left hsum hF
    _ = (F*K)*(δ⁻¹)^n := by ring
    _ ≤ (1+F*K)*(δ⁻¹)^n :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
theorem hardSchwartzAxis_rapid_fourier_bound (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b δ : ℝ), 0 ≤ a → b ≤ 4 → δ ≤ 1 →
      ∀ (hδ : 0 < δ) (hgap : a+δ ≤ b) (y : ℝ),
      ‖(𝓕 (hardSchwartzAxis a b δ hδ hgap)) y‖ ≤
        (C*(δ⁻¹)^j)/(1+|y|)^j := by
  obtain ⟨C₀,hC₀,hzero⟩ := hardSchwartzAxis_fourier_seminorm 0 0
  obtain ⟨Cj,hCj,hweight⟩ := hardSchwartzAxis_fourier_seminorm j 0
  refine ⟨(2 : ℝ)^j*(C₀+Cj), by positivity, ?_⟩
  intro a b δ ha hb hδ₁ hδ hgap y
  let F := 𝓕 (hardSchwartzAxis a b δ hδ hgap)
  have h₀ : ‖F y‖ ≤ C₀ := (SchwartzMap.norm_le_seminorm ℂ F y).trans
    (by simpa only [pow_zero, mul_one] using hzero a b δ ha hb hδ₁ hδ hgap)
  have hj : |y|^j*‖F y‖ ≤ Cj*(δ⁻¹)^j := by
    simpa only [iteratedDeriv_zero] using (SchwartzMap.le_seminorm' ℂ j 0 F y).trans
      (hweight a b δ ha hb hδ₁ hδ hgap)
  have hδpow : 1 ≤ (δ⁻¹)^j := by
    simpa only [pow_zero] using pow_le_pow_right₀ (hardSchwartzAxis_one_le_inv hδ hδ₁)
      (Nat.zero_le j)
  have hδpow₀ : 0 ≤ (δ⁻¹)^j := by positivity
  apply (le_div_iff₀ (by positivity : 0 < (1+|y|)^j)).2
  rw [mul_comm ‖F y‖]
  rcases le_or_gt |y| 1 with hy | hy
  · have hyj : (1+|y|)^j ≤ (2 : ℝ)^j :=
      pow_le_pow_left₀ (by positivity) (by linarith) j
    calc
      _ ≤ (2 : ℝ)^j*C₀ := mul_le_mul hyj h₀ (norm_nonneg _) (by positivity)
      _ ≤ (2 : ℝ)^j*(C₀+Cj)*(δ⁻¹)^j := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          C₀ ≤ C₀*(δ⁻¹)^j := by simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hδpow hC₀.le
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hδpow₀
  · have hyj : (1+|y|)^j ≤ (2 : ℝ)^j*|y|^j := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) j
    calc
      _ ≤ ((2 : ℝ)^j*|y|^j)*‖F y‖ :=
        mul_le_mul_of_nonneg_right hyj (norm_nonneg _)
      _ = (2 : ℝ)^j*(|y|^j*‖F y‖) := by ring
      _ ≤ (2 : ℝ)^j*(Cj*(δ⁻¹)^j) := mul_le_mul_of_nonneg_left hj (by positivity)
      _ ≤ (2 : ℝ)^j*(C₀+Cj)*(δ⁻¹)^j := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith) hδpow₀) (by positivity)
theorem hardSchwartzAxis_rapid_fourier_log_bound (j B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x a b δ : ℝ), 1 ≤ x → 0 ≤ a → b ≤ 4 → δ ≤ 1 →
      ∀ (hδ : 0 < δ) (hgap : a+δ ≤ b), δ⁻¹ ≤ (1+Real.log x)^B → ∀ y : ℝ,
      ‖(𝓕 (hardSchwartzAxis a b δ hδ hgap)) y‖ ≤
        C*(1+Real.log x)^(B*j)/(1+|y|)^j := by
  obtain ⟨C,hC,haxis⟩ := hardSchwartzAxis_rapid_fourier_bound j
  refine ⟨C,hC,?_⟩
  intro x a b δ hx ha hb hδ₁ hδ hgap hδlog y
  have hpow : (δ⁻¹)^j ≤ (1+Real.log x)^(B*j) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) hδlog j
  have hden : 0 ≤ (1+|y|)^j := by positivity
  exact (haxis a b δ ha hb hδ₁ hδ hgap y).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) hden)
private def hardSchwartzClippedAxis (a b δ : ℝ) (hδ : 0 < δ) : 𝓢(ℝ, ℂ) :=
  if hgap : a+δ ≤ b then hardSchwartzAxis a b δ hδ hgap else 0
private def hardSchwartzClippedAxisWeight (a b δ t : ℝ) : ℝ :=
  if a+δ ≤ b then hardSchwartzAxisWeight a b δ t else 0
@[simp]
theorem hardSchwartzClippedAxis_apply (a b δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    hardSchwartzClippedAxis a b δ hδ t = (hardSchwartzClippedAxisWeight a b δ t : ℂ) := by
  by_cases hgap : a+δ ≤ b <;> simp [hardSchwartzClippedAxis,hardSchwartzClippedAxisWeight,hgap]
theorem hardSchwartzClippedAxisWeight_mem_Icc {a b δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    hardSchwartzClippedAxisWeight a b δ t ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hgap : a+δ ≤ b
  · rw [hardSchwartzClippedAxisWeight, if_pos hgap]
    exact ⟨hardSchwartzAxisWeight_nonneg hδ hgap t,hardSchwartzAxisWeight_le_one a b δ t⟩
  · rw [hardSchwartzClippedAxisWeight, if_neg hgap]
    exact ⟨le_rfl,zero_le_one⟩
theorem hardSchwartzClippedAxis_norm_le_one {a b δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    ‖hardSchwartzClippedAxis a b δ hδ t‖ ≤ 1 := by
  obtain ⟨h₀,h₁⟩ := hardSchwartzClippedAxisWeight_mem_Icc (a := a) (b := b) hδ t
  rw [hardSchwartzClippedAxis_apply, Complex.norm_of_nonneg h₀]
  exact h₁
theorem hardSchwartzClippedAxis_zero_of_negative {a b δ : ℝ} (ha : 0 ≤ a)
    (hδ : 0 < δ) {t : ℝ} (ht : t < 0) :
    hardSchwartzClippedAxis a b δ hδ t = 0 := by
  by_cases hgap : a+δ ≤ b
  · rw [hardSchwartzClippedAxis, dif_pos hgap]
    exact hardSchwartzAxis_zero_of_negative ha hδ hgap ht
  · simp only [hardSchwartzClippedAxis, dif_neg hgap, SchwartzMap.zero_apply]
theorem hardSchwartzClippedAxis_mem_natSupport_of_ne_zero {N a b δ : ℝ}
    (hN : 0 < N) (ha : 0 ≤ a) (hδ : 0 < δ) (n : ℕ)
    (hn : hardSchwartzClippedAxis a b δ hδ ((n : ℝ)/N) ≠ 0) :
    n ∈ hardSchwartzAxisNatSupport N a b := by
  by_cases hgap : a+δ ≤ b
  · apply hardSchwartzAxis_mem_natSupport_of_ne_zero hN ha hδ hgap n
    simpa only [hardSchwartzClippedAxis,dif_pos hgap] using hn
  · exact (hn (by simp only [hardSchwartzClippedAxis,dif_neg hgap,SchwartzMap.zero_apply])).elim
theorem hardSchwartzClippedAxis_rapid_fourier_log_bound (j B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x a b δ : ℝ), 1 ≤ x → 0 ≤ a → b ≤ 4 → δ ≤ 1 →
      ∀ (hδ : 0 < δ), δ⁻¹ ≤ (1+Real.log x)^B → ∀ y : ℝ,
      ‖(𝓕 (hardSchwartzClippedAxis a b δ hδ)) y‖ ≤
        C*(1+Real.log x)^(B*j)/(1+|y|)^j := by
  obtain ⟨C,hC,haxis⟩ := hardSchwartzAxis_rapid_fourier_log_bound j B
  refine ⟨C,hC,?_⟩
  intro x a b δ hx ha hb hδ₁ hδ hδlog y
  by_cases hgap : a+δ ≤ b
  · rw [hardSchwartzClippedAxis,dif_pos hgap]
    exact haxis x a b δ hx ha hb hδ₁ hδ hgap hδlog y
  · simp only [hardSchwartzClippedAxis,dif_neg hgap,FourierTransform.fourier_zero,
      SchwartzMap.zero_apply,norm_zero]
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
    positivity
private theorem hardSchwartzCard_realInterval
    (S : Finset ℕ) {lo hi : ℝ} (h₀ : lo ≤ hi)
    (hS : ∀ n ∈ S, lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi) :
    (S.card : ℝ) ≤ hi-lo+1 := by
  by_cases hne : S.Nonempty
  · let m := S.min' hne
    have hm : m ∈ S := S.min'_mem hne
    have hmap : Set.MapsTo (fun n : ℕ => n-m) (↑S : Set ℕ)
        (↑(Finset.range (⌊hi-lo⌋₊+1)) : Set ℕ) := by
      intro n hn
      change n ∈ S at hn
      change n-m ∈ Finset.range (⌊hi-lo⌋₊+1)
      apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      refine (Nat.le_floor_iff (sub_nonneg.mpr h₀)).2 ?_
      rw [Nat.cast_sub (S.min'_le n hn)]
      linarith [(hS m hm).1,(hS n hn).2]
    have hinj : Set.InjOn (fun n : ℕ => n-m) (↑S : Set ℕ) := by
      intro u hu v hv huv
      have hmu : m ≤ u := S.min'_le u hu
      have hmv : m ≤ v := S.min'_le v hv
      change u-m = v-m at huv
      omega
    have hcard := Finset.card_le_card_of_injOn (fun n : ℕ => n-m) hmap hinj
    rw [Finset.card_range] at hcard
    calc
      (S.card : ℝ) ≤ (⌊hi-lo⌋₊ : ℝ)+1 := by exact_mod_cast hcard
      _ ≤ _ := add_le_add (Nat.floor_le (sub_nonneg.mpr h₀)) (le_refl (1 : ℝ))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty,Nat.cast_zero]
    linarith
theorem hardSchwartzAxisNatSupport_card_le {N a b : ℝ}
    (hN : 0 < N) (ha : 0 ≤ a) (hab : a ≤ b) :
    ((hardSchwartzAxisNatSupport N a b).card : ℝ) ≤ (b-a)*N+1 := by
  calc
    _ ≤ b*N-a*N+1 := by
      apply hardSchwartzCard_realInterval _ (mul_le_mul_of_nonneg_right hab hN.le)
      intro v hv
      obtain ⟨h₁,h₂⟩ := (mem_hardSchwartzAxisNatSupport_iff hN ha hab v).mp hv
      exact ⟨((lt_div_iff₀ hN).1 h₁).le,(div_le_iff₀ hN).1 h₂⟩
    _ = _ := by ring
private def hardSchwartzLogWidth (B : ℕ) (x : ℝ) : ℝ := ((1+Real.log x)^B)⁻¹
theorem hardSchwartzLogWidth_spec (B : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    0 < hardSchwartzLogWidth B x ∧ hardSchwartzLogWidth B x ≤ 1 ∧
      (hardSchwartzLogWidth B x)⁻¹ = (1+Real.log x)^B := by
  have hlog := Real.log_nonneg hx
  have hp : 0 < (1+Real.log x)^B := by positivity
  have hp₁ : 1 ≤ (1+Real.log x)^B := by
    simpa only [one_pow] using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1)
      (show (1 : ℝ) ≤ 1+Real.log x by linarith) B
  refine ⟨inv_pos.mpr hp,?_,inv_inv _⟩
  unfold hardSchwartzLogWidth
  rw [← one_div]
  exact (div_le_iff₀ hp).2 (by simpa only [one_mul] using hp₁)
theorem hardSchwartzClippedAxis_fourier_seminorm (n k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b δ : ℝ), 0 ≤ a → b ≤ 4 → δ ≤ 1 →
      ∀ (hδ : 0 < δ),
      SchwartzMap.seminorm ℂ n k (𝓕 (hardSchwartzClippedAxis a b δ hδ)) ≤
        C*(δ⁻¹)^n := by
  obtain ⟨C,hC,haxis⟩ := hardSchwartzAxis_fourier_seminorm n k
  refine ⟨C,hC,?_⟩
  intro a b δ ha hb hδ₁ hδ
  by_cases hgap : a+δ ≤ b
  · rw [hardSchwartzClippedAxis,dif_pos hgap]
    exact haxis a b δ ha hb hδ₁ hδ hgap
  · simp only [hardSchwartzClippedAxis,dif_neg hgap,FourierTransform.fourier_zero,map_zero]
    positivity
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardAssembly -/
section
noncomputable section
open Finset Filter
open H1Transfer.TwoDivisor
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators
namespace H1Tail.TypeIII
private structure HardAssemblyAxisData (D : Fin 3 → Finset ℕ) where
  N : Fin 3 → ℝ
  a : Fin 3 → ℝ
  b : Fin 3 → ℝ
  positive : ∀ i, 0 < N i
  nonnegLeft : ∀ i, 0 ≤ a i
  endpoints : ∀ i, a i ≤ b i
  boundedRight : ∀ i, b i ≤ 2
  support : ∀ i, D i = hardSchwartzAxisNatSupport (N i) (a i) (b i)
  le_value : ∀ i n, n ∈ D i → N i ≤ (n : ℝ)
private def hardAssemblyClippedWeights {D : Fin 3 → Finset ℕ} (B : HardAssemblyAxisData D)
    (δ : Fin 3 → ℝ) (hδ : ∀ i, 0 < δ i) : Fin 3 → ℕ → ℂ :=
  fun i n => hardSchwartzClippedAxis (B.a i) (B.b i) (δ i) (hδ i) ((n : ℝ)/B.N i)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualFirstFourierTail -/
section
noncomputable section
open Finset
open scoped BigOperators SchwartzMap FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Tail.TypeIII
theorem firstPoissonTail_floor_scale_le {J W w N : ℝ}
    (hJ : 0 ≤ J) (hw : 0 < w) (hwW : w ≤ W) (hN : 0 < N) :
    J ≤ (N/w)*((⌊J*W/N⌋₊+1 : ℕ) : ℝ) := by
  have hW : 0 < W := hw.trans_le hwW
  have hfloor : J*W/N < ((⌊J*W/N⌋₊+1 : ℕ) : ℝ) :=
    (Nat.floor_lt (by positivity : 0 ≤ J*W/N)).mp (Nat.lt_succ_self _)
  have hnum : J*w ≤ ((⌊J*W/N⌋₊+1 : ℕ) : ℝ)*N :=
    (mul_le_mul_of_nonneg_left hwW hJ).trans ((div_lt_iff₀ hN).mp hfloor).le
  calc
    _ ≤ (((⌊J*W/N⌋₊+1 : ℕ) : ℝ)*N)/w := (le_div_iff₀ hw).mpr hnum
    _ = _ := by ring
private theorem firstPoissonTail_scaled_error_le {x η t C : ℝ} {L j : ℕ}
    (hx : 1 ≤ x) (hC : 0 ≤ C)
    (hscale : x^η ≤ t*((L+1 : ℕ) : ℝ)) :
    2*C/(1+t*((L+1 : ℕ) : ℝ))^j ≤
      2*C*x^(-(η*(j : ℝ))) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hJ : 0 < x^η := Real.rpow_pos_of_pos hx₀ _
  have hp : (x^η)^j ≤ (1+t*((L+1 : ℕ) : ℝ))^j :=
    pow_le_pow_left₀ hJ.le (by linarith) j
  have he : (x^η)^j = x^(η*(j : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx₀.le]
  calc
    _ ≤ 2*C/(x^η)^j := div_le_div_of_nonneg_left (by positivity) (pow_pos hJ _) hp
    _ = _ := by rw [he, Real.rpow_neg hx₀.le, div_eq_mul_inv]
theorem markedThreeAxisFirstCompletion_weighted_tail
    (B C : Fin 3 → ℝ) (hB : ∀ a, 0 ≤ B a) (hC : ∀ a, 0 ≤ C a)
    {η E A : ℝ} (hη : 0 < η) (hE : 0 ≤ E) (hA : 0 ≤ A) :
    let j := ⌈(A+10*E)/η⌉₊
    ∃ Ctotal : ℝ, 0 < Ctotal ∧
      ∀ {I : Type*} (S : Finset I) (x : ℝ), 1 ≤ x →
        (S.card : ℝ) ≤ x^E →
        ∀ (w m : ↥S → ℕ) [∀ i : ↥S, NeZero (w i)]
          (h₂ : ∀ i, Nat.Coprime 2 (w i)) (hm : ∀ i, (m i).Coprime (w i))
          (W : ↥S → ℝ) (N : ↥S → Fin 3 → ℝ) (D : ↥S → Fin 3 → Finset ℕ)
          (c : ↥S → ℂ) (ψ : ↥S → Fin 3 → 𝓢(ℝ, ℂ)),
          (∀ i, (w i : ℝ) ≤ W i ∧ (w i : ℝ) ≤ x^E ∧ ‖c i‖ ≤ x^E) →
          (∀ i a, 0 < N i a ∧ ((D i a).card : ℝ) ≤ x^E) →
          (∀ i a y, y < 0 → ψ i a y = 0) →
          (∀ i a (n : ℕ), ψ i a ((n : ℝ)/N i a) ≠ 0 → n ∈ D i a) →
          (∀ i a y, ‖ψ i a y‖ ≤ B a*x^E) →
          (∀ i a y, ‖(𝓕 (ψ i a)) y‖ ≤ (C a*x^E)/(1+|y|)^(j+2)) →
      let L (i : ↥S) (a : Fin 3) := ⌊x^η*W i/N i a⌋₊
      ‖∑ i ∈ S.attach, c i *
        (markedThreeAxisBox (w i) (m i) (D i) (fun a n => ψ i a ((n : ℝ)/N i a)) -
          threeAxisHomogeneousDiscrepancy (markedThreeAxisResidue (h₂ i) (hm i)) (ψ i) (N i) (L i))‖ ≤
        Ctotal*x^(-A) := by
  let j := ⌈(A+10*E)/η⌉₊
  have hj : A+10*E ≤ η*(j : ℝ) := by
    have h := (div_le_iff₀ hη).mp (Nat.le_ceil ((A+10*E)/η))
    simpa only [j, mul_comm] using h
  let K := ∑ i : Fin 3, (B i + 2*C i)
  let V := 2*C 0+2*C 1+2*C 2
  have hK : 0 ≤ K := sum_nonneg (fun i _ => add_nonneg (hB i) (by have hi := hC i; positivity))
  have hV : 0 ≤ V := by
    have h₀ := hC 0
    have h₁ := hC 1
    have h₂ := hC 2
    dsimp only [V]
    positivity
  let C₀ := 1+2*K^2*V
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀, hC₀, ?_⟩
  intro I S x hx hS w m _ h₂ hm W N D c ψ hdata hN hneg hD hBψ hCψ
  let L (i : ↥S) (a : Fin 3) := ⌊x^η*W i/N i a⌋₊
  let e (i : ↥S) (a : Fin 3) :=
    2*(C a*x^E)/(1+(N i a/(w i : ℝ))*((L i a+1 : ℕ) : ℝ))^j
  let U (i : ↥S) := ∑ a : Fin 3, (((D i a).card : ℝ)*(B a*x^E) + e i a)
  let Err (i : ↥S) :=
    markedThreeAxisBox (w i) (m i) (D i) (fun a n => ψ i a ((n : ℝ)/N i a)) -
      threeAxisHomogeneousDiscrepancy (markedThreeAxisResidue (h₂ i) (hm i)) (ψ i) (N i) (L i)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hηj : 0 ≤ η*(j : ℝ) := by positivity
  have hxeta : 0 < x^η := Real.rpow_pos_of_pos hx₀ _
  have hB₀ (a : Fin 3) : 0 ≤ B a*x^E := mul_nonneg (hB a) (Real.rpow_nonneg hx₀.le _)
  have hC₀' (a : Fin 3) : 0 ≤ C a*x^E := mul_nonneg (hC a) (Real.rpow_nonneg hx₀.le _)
  have he₀ (i : ↥S) (a : Fin 3) : 0 ≤ e i a := by
    have hna := (hN i a).1
    have hca := hC₀' a
    dsimp only [e]
    positivity
  have he (i : ↥S) (a : Fin 3) : e i a ≤ 2*C a*x^(E-η*(j : ℝ)) := by
    have hw : (0 : ℝ) < (w i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    calc
      _ ≤ 2*(C a*x^E)*x^(-(η*(j : ℝ))) :=
        firstPoissonTail_scaled_error_le hx (hC₀' a)
          (firstPoissonTail_floor_scale_le hxeta.le hw (hdata i).1 (hN i a).1)
      _ = _ := by
        rw [sub_eq_add_neg, Real.rpow_add hx₀]
        ring
  have hU₀ (i : ↥S) : 0 ≤ U i := by
    apply sum_nonneg
    intro a _
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB₀ a)) (he₀ i a)
  have hU (i : ↥S) : U i ≤ x^(2*E)*K := by
    have hxj : x^(E-η*(j : ℝ)) ≤ x^(2*E) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    have hsquare : x^E*x^E = x^(2*E) := by
      rw [← Real.rpow_add hx₀, show E+E = 2*E by ring]
    dsimp only [U, K]
    rw [mul_sum]
    apply sum_le_sum
    intro a _
    calc
      _ ≤ x^E*(B a*x^E) + 2*C a*x^(2*E) :=
        add_le_add (mul_le_mul_of_nonneg_right (hN i a).2 (hB₀ a))
          ((he i a).trans (mul_le_mul_of_nonneg_left hxj (by have hi := hC a; positivity)))
      _ = _ := by rw [← hsquare]; ring
  have hEaxis (i : ↥S) : e i 0+e i 1+e i 2 ≤ V*x^(E-η*(j : ℝ)) := by
    calc
      _ ≤ 2*C 0*x^(E-η*(j : ℝ))+2*C 1*x^(E-η*(j : ℝ))+2*C 2*x^(E-η*(j : ℝ)) :=
        add_le_add (add_le_add (he i 0) (he i 1)) (he i 2)
      _ = _ := by dsimp only [V]; ring
  have hb (i : ↥S) : ‖Err i‖ ≤ 2*K^2*V*x^(8*E-η*(j : ℝ)) := by
    have h0 := markedThreeAxisFirstCompletion_homogeneous_error (h₂ i) (hm i)
      (ψ i) (N i) (fun a => C a*x^E) (fun a => B a*x^E) (D i) (L i) j
      (fun a => (hN i a).1) hC₀' hB₀ (hneg i) (hD i)
      (fun a n _ => hBψ i a ((n : ℝ)/N i a)) (hCψ i)
    have hφ : ((w i).totient : ℝ) ≤ x^E :=
      (Nat.cast_le.mpr (Nat.totient_le _)).trans (hdata i).2.1
    have hφpow : ((w i).totient : ℝ)^3 ≤ (x^E)^3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hφ 3
    have hUpow : (U i)^2 ≤ (x^(2*E)*K)^2 :=
      pow_le_pow_left₀ (hU₀ i) (hU i) 2
    have hp₃ : (x^E)^3 = x^(E*3) := by
      rw [← Real.rpow_natCast (x^E) 3, ← Real.rpow_mul hx₀.le] <;> norm_num
    have hp₂ : (x^(2*E))^2 = x^((2*E)*2) := by
      rw [← Real.rpow_natCast (x^(2*E)) 2, ← Real.rpow_mul hx₀.le] <;> norm_num
    have hprod' : x^(E*3)*x^((2*E)*2)*x^(E-η*(j : ℝ)) = x^(8*E-η*(j : ℝ)) := by
      rw [← Real.rpow_add hx₀, ← Real.rpow_add hx₀]
      congr 1
      ring
    calc
      _ ≤ 2*((w i).totient : ℝ)^3*(U i)^2*(e i 0+e i 1+e i 2) := h0
      _ ≤ 2*(x^E)^3*(x^(2*E)*K)^2*(V*x^(E-η*(j : ℝ))) :=
        mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hφpow (by norm_num)) hUpow
            (sq_nonneg _) (by positivity)) (hEaxis i)
          (add_nonneg (add_nonneg (he₀ i 0) (he₀ i 1)) (he₀ i 2)) (by positivity)
      _ = _ := by
        rw [mul_pow, hp₃, hp₂, ← hprod']
        ring
  change ‖∑ i ∈ S.attach, c i*Err i‖ ≤ C₀*x^(-A)
  calc
    _ ≤ ∑ i ∈ S.attach, ‖c i*Err i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ S.attach, x^E*(2*K^2*V*x^(8*E-η*(j : ℝ))) := by
      apply sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (hdata i).2.2 (hb i) (norm_nonneg _) (by positivity)
    _ = (S.card : ℝ)*(x^E*(2*K^2*V*x^(8*E-η*(j : ℝ)))) := by
      simp only [sum_const, nsmul_eq_mul, card_attach]
    _ ≤ x^E*(x^E*(2*K^2*V*x^(8*E-η*(j : ℝ)))) :=
      mul_le_mul_of_nonneg_right hS (by positivity)
    _ = (2*K^2*V)*x^(10*E-η*(j : ℝ)) := by
      have hprod : x^E*x^E*x^(8*E-η*(j : ℝ)) = x^(10*E-η*(j : ℝ)) := by
        rw [← Real.rpow_add hx₀, ← Real.rpow_add hx₀]
        congr 1
        ring
      rw [← hprod]
      ring
    _ ≤ (2*K^2*V)*x^(-A) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx₀.le _)
      dsimp only [C₀]
      linarith
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualCutoffScale -/
section
noncomputable section
namespace H1Tail.TypeIII
private def originalThreeAxisCutoff (x η W : ℝ) (N : Fin 3 → ℝ) (i : Fin 3) : ℕ :=
  ⌊x^η*W/N i⌋₊
private theorem positive_of_one_lt {x : ℝ} (hx : 1 < x) : 0 < x :=
  zero_lt_one.trans hx
theorem originalThreeAxisCutoff_at_marked_prime
    {x η W t d κ ε ρ : ℝ} {N : Fin 3 → ℝ} {w q : ℕ}
    (hx : 1 < x) (ht : t ≤ 2/5) (hκ : 0 < κ)
    (hη : η ≤ κ/100) (hε : ε ≤ κ/100) (hρ : ρ ≤ κ/100)
    (hd : d ≤ (2-4*t)/3-κ)
    (hw : 0 < w) (hwW : (w : ℝ) ≤ W) (hW : W ≤ x^(t+d+ρ))
    (hN : ∀ i, x^(1-2*t-κ/10-ε) ≤ N i)
    (hq : x^(t-κ/4) ≤ (q : ℝ)) :
    ∀ i, let L := originalThreeAxisCutoff x η W N i
      L < q ∧ (L : ℝ) ≤ x^η*W/N i ∧
      x^η ≤ (N i/(w : ℝ))*((L+1 : ℕ) : ℝ) := by
  intro i
  dsimp only
  have hx₀ := positive_of_one_lt hx
  have hw₀ : 0 < (w : ℝ) := Nat.cast_pos.mpr hw
  have hW₀ : 0 < W := hw₀.trans_le hwW
  have hN₀ : 0 < N i := (Real.rpow_pos_of_pos hx₀ _).trans_le (hN i)
  let z := x^η*W/N i
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hl : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le hz
  have hsucc : z < ((⌊z⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one z
  have hexp : η+(t+d+ρ)-(1-2*t-κ/10-ε) < t-κ/4 := by linarith
  have hzq : z < (q : ℝ) := calc
    _ ≤ (x^η*W)/x^(1-2*t-κ/10-ε) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx₀ _) (hN i)
    _ ≤ (x^η*x^(t+d+ρ))/x^(1-2*t-κ/10-ε) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hW (Real.rpow_nonneg hx₀.le _))
        (Real.rpow_nonneg hx₀.le _)
    _ = x^(η+(t+d+ρ)-(1-2*t-κ/10-ε)) := by
      rw [Real.rpow_sub hx₀ (η+(t+d+ρ)) (1-2*t-κ/10-ε),
        Real.rpow_add hx₀ η (t+d+ρ)]
    _ < x^(t-κ/4) := Real.rpow_lt_rpow_of_exponent_lt hx hexp
    _ ≤ (q : ℝ) := hq
  change ⌊z⌋₊ < q ∧ (⌊z⌋₊ : ℝ) ≤ z ∧ _
  refine ⟨?_, hl, ?_⟩
  · exact_mod_cast (hl.trans_lt hzq)
  · have hzD := (div_lt_iff₀ hN₀).mp hsucc
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hw₀).mpr
    calc
      x^η*(w : ℝ) ≤ x^η*W := mul_le_mul_of_nonneg_left hwW (Real.rpow_nonneg hx₀.le _)
      _ ≤ ((⌊z⌋₊+1 : ℕ) : ℝ)*N i := hzD.le
      _ = N i*((⌊z⌋₊+1 : ℕ) : ℝ) := mul_comm _ _
theorem extractedCofactor_lt_markedPrime
    {x t d κ : ℝ} {r q : ℕ}
    (hx : 1 < x) (ht : 1/3 ≤ t) (hκ : 0 < κ)
    (hd : d ≤ (2-4*t)/3-κ)
    (hr : 0 < r) (hq : q.Prime)
    (hrScale : (r : ℝ) ≤ x^(d+κ/4))
    (hqScale : x^(t-κ/4) ≤ (q : ℝ)) :
    r < q ∧ q.Coprime r := by
  have hlt : r < q := by
    exact_mod_cast (hrScale.trans_lt
      ((Real.rpow_lt_rpow_of_exponent_lt hx
        (show d+κ/4 < t-κ/4 by linarith)).trans_le hqScale))
  exact ⟨hlt, hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr hlt)⟩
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
private def threeAxisHomogeneousCoprime (w : ℕ) [NeZero w]
    (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ) (L : Fin 3 → ℕ) : ℂ :=
  threeAxisFirstPoissonPrefix w N *
    ∑ h₁ ∈ firstNonzeroFourierAxis (L 0), ∑ h₂ ∈ firstNonzeroFourierAxis (L 1),
      ∑ h₃ ∈ firstNonzeroFourierAxis (L 2),
        threeAxisHomogeneousWeight w ψ N h₁ h₂ h₃ *
          threeAxisCoprimeTransform (h₁ : ZMod w) (h₂ : ZMod w) (h₃ : ZMod w)
theorem threeAxisHomogeneousDiscrepancy_eq_congruence_sub_coprime {w : ℕ} [NeZero w]
    (a : (ZMod w)ˣ) (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ) (L : Fin 3 → ℕ) :
    threeAxisHomogeneousDiscrepancy a ψ N L =
      threeAxisHomogeneousCongruence a ψ N L - threeAxisHomogeneousCoprime w ψ N L := by
  simp only [threeAxisHomogeneousDiscrepancy, threeAxisHomogeneousCongruence,
    threeAxisHomogeneousCoprime, threeAxisDiscrepancyTransform, mul_sub, sum_sub_distrib]
theorem firstNonzeroFourierAxis_card (L : ℕ) :
    (firstNonzeroFourierAxis L).card = 2*L := by
  have h0 : (0 : ℤ) ∈ Icc (-(L : ℤ)) (L : ℤ) := by
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hAxis : firstNonzeroFourierAxis L = (Icc (-(L : ℤ)) (L : ℤ)).erase 0 := by
    ext h
    simp only [firstNonzeroFourierAxis, mem_filter, mem_erase, and_comm]
  rw [hAxis, card_erase_of_mem h0, Int.card_Icc]
  omega
private theorem firstNonzeroFourierAxis_intCast_ne_zero {q L : ℕ} {h : ℤ}
    (hL : L < q) (hh : h ∈ firstNonzeroFourierAxis L) : (h : ZMod q) ≠ 0 := by
  obtain ⟨hp, hhi⟩ := (mem_firstNonzeroFourierAxis_iff L h).mp hh
  intro hz
  have hd : q ∣ h.natAbs := by
    simpa only [Int.natAbs_natCast] using
      Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd h q).mp hz)
  exact (not_le_of_gt (hhi.trans_lt hL)) (Nat.le_of_dvd hp hd)
theorem threeAxisHomogeneousCoprime_norm_le
    {q r s : ℕ} [NeZero (r*s)] [NeZero (q*(r*s))]
    (hq : q.Prime) (hc : q.Coprime (r*s))
    (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N B : Fin 3 → ℝ) (L : Fin 3 → ℕ)
    (hN : ∀ i, 0 < N i) (hB : ∀ i, 0 ≤ B i)
    (hψ : ∀ i y, ‖(𝓕 (ψ i)) y‖ ≤ B i) (hL : ∀ i, L i < q) :
    ‖threeAxisHomogeneousCoprime (q*(r*s)) ψ N L‖ ≤
      (N 0*N 1*N 2/((q*(r*s) : ℕ) : ℝ)^3) *
        ((2*(L 0 : ℝ))*(2*(L 1 : ℝ))*(2*(L 2 : ℝ))) *
        (B 0*B 1*B 2) * (((r*s : ℕ) : ℝ)^3/((q : ℝ)-1)) := by
  letI : Fact q.Prime := ⟨hq⟩
  let w := q*(r*s)
  let U := B 0*B 1*B 2
  let A := ((r*s : ℕ) : ℝ)^3/((q : ℝ)-1)
  have hU : 0 ≤ U := mul_nonneg (mul_nonneg (hB 0) (hB 1)) (hB 2)
  have hw (h₁ h₂ h₃ : ℤ) : ‖threeAxisHomogeneousWeight w ψ N h₁ h₂ h₃‖ ≤ U := by
    simp only [threeAxisHomogeneousWeight, norm_mul]
    calc
      _ ≤ B 0*(B 1*B 2) :=
        mul_le_mul (hψ 0 _) (mul_le_mul (hψ 1 _) (hψ 2 _) (norm_nonneg _) (hB 1))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hB 0)
      _ = _ := by dsimp only [U]; ring
  let T (h₁ h₂ h₃ : ℤ) := threeAxisHomogeneousWeight w ψ N h₁ h₂ h₃ *
    threeAxisCoprimeTransform (h₁ : ZMod w) (h₂ : ZMod w) (h₃ : ZMod w)
  have hT (h₁ h₂ h₃ : ℤ)
      (hh₁ : h₁ ∈ firstNonzeroFourierAxis (L 0))
      (hh₂ : h₂ ∈ firstNonzeroFourierAxis (L 1))
      (hh₃ : h₃ ∈ firstNonzeroFourierAxis (L 2)) : ‖T h₁ h₂ h₃‖ ≤ U*A := by
    have hker := threeAxisCoprimeTransform_intCast_norm_le hc h₁ h₂ h₃
      (firstNonzeroFourierAxis_intCast_ne_zero (hL 0) hh₁)
      (firstNonzeroFourierAxis_intCast_ne_zero (hL 1) hh₂)
      (firstNonzeroFourierAxis_intCast_ne_zero (hL 2) hh₃)
    simp only [T, norm_mul]
    exact mul_le_mul (hw h₁ h₂ h₃) hker (norm_nonneg _) hU
  have hsum : ‖∑ h₁ ∈ firstNonzeroFourierAxis (L 0), ∑ h₂ ∈ firstNonzeroFourierAxis (L 1),
      ∑ h₃ ∈ firstNonzeroFourierAxis (L 2), T h₁ h₂ h₃‖ ≤
        ((2*(L 0 : ℝ))*(2*(L 1 : ℝ))*(2*(L 2 : ℝ)))*(U*A) := by
    calc
      _ ≤ ∑ h₁ ∈ firstNonzeroFourierAxis (L 0), ∑ h₂ ∈ firstNonzeroFourierAxis (L 1),
          ∑ h₃ ∈ firstNonzeroFourierAxis (L 2), ‖T h₁ h₂ h₃‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _))
      _ ≤ ∑ _h₁ ∈ firstNonzeroFourierAxis (L 0), ∑ _h₂ ∈ firstNonzeroFourierAxis (L 1),
          ∑ _h₃ ∈ firstNonzeroFourierAxis (L 2), U*A :=
        sum_le_sum fun h₁ hh₁ => sum_le_sum fun h₂ hh₂ => sum_le_sum fun h₃ hh₃ =>
          hT h₁ h₂ h₃ hh₁ hh₂ hh₃
      _ = _ := by simp only [sum_const, nsmul_eq_mul, firstNonzeroFourierAxis_card,
        Nat.cast_mul, Nat.cast_ofNat]; ring
  let P := N 0*N 1*N 2/(w : ℝ)^3
  have hn₀ := hN 0
  have hn₁ := hN 1
  have hn₂ := hN 2
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  rw [threeAxisHomogeneousCoprime, norm_mul, threeAxisFirstPoissonPrefix,
    Complex.norm_of_nonneg hP]
  calc
    _ ≤ P*(((2*(L 0 : ℝ))*(2*(L 1 : ℝ))*(2*(L 2 : ℝ)))*(U*A)) :=
      mul_le_mul_of_nonneg_left hsum hP
    _ = _ := by dsimp only [P, w, U, A]; ring
private theorem cast_card_le_twice_dyadic (S : Finset ℕ) {X : ℝ} (hX : 0 < X)
    (hS : ∀ d ∈ S, X ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2*X) : (S.card : ℝ) ≤ 2*X := by
  have hs : S ⊆ Icc 1 ⌊2*X⌋₊ := fun d hd =>
    mem_Icc.mpr ⟨Nat.cast_pos.mp (hX.trans_le (hS d hd).1), Nat.le_floor (hS d hd).2⟩
  calc
    _ ≤ ((Icc 1 ⌊2*X⌋₊).card : ℝ) := Nat.cast_le.mpr (card_le_card hs)
    _ = (⌊2*X⌋₊ : ℝ) := by simp [Nat.card_Icc]
    _ ≤ _ := Nat.floor_le (by positivity)
theorem threeAxisHomogeneousCoprime_marked_sum_le
    (P R S : Finset ℕ) (s : ℕ)
    [∀ r : ↥R, NeZero (r.val*s)] [∀ q : ↥P, ∀ r : ↥R, NeZero (q.val*(r.val*s))]
    (Q X M J V : ℝ) (hQ : 0 < Q) (hX : 0 < X) (hM : 0 ≤ M)
    (hs : 0 < s) (hJ : 0 ≤ J) (hV : 0 ≤ V)
    (hP : ∀ q ∈ P, q.Prime ∧ Q ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*Q)
    (hR : ∀ r ∈ R, X ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2*X)
    (hS : (S.card : ℝ) ≤ 2*M)
    (hc : ∀ q ∈ P, ∀ r ∈ R, q.Coprime (r*s))
    (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N B : Fin 3 → ℝ) (L : Fin 3 → ℕ)
    (hN : ∀ i, 0 < N i) (hB : ∀ i, 0 ≤ B i)
    (hψ : ∀ i y, ‖(𝓕 (ψ i)) y‖ ≤ B i)
    (hL : ∀ q ∈ P, ∀ i, L i < q)
    (hcut : ∀ i, N i*(L i : ℝ) ≤ J*Q*X*(s : ℝ))
    (c : ℕ → ℕ → ℕ → ℂ) (hcoef : ∀ q ∈ P, ∀ r ∈ R, ∀ m ∈ S, ‖c q r m‖ ≤ V) :
    ‖∑ q ∈ P.attach, ∑ r ∈ R.attach, ∑ m ∈ S, c q.val r.val m *
        threeAxisHomogeneousCoprime (q.val*(r.val*s)) ψ N L‖ ≤
      128*V*(B 0*B 1*B 2)*J^3*X^4*M*(s : ℝ)^3 := by
  let K := B 0*B 1*B 2
  let D := 16*V*K*J^3*X^3*(s : ℝ)^3/Q
  let W := J*Q*X*(s : ℝ)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (hB 0) (hB 1)) (hB 2)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hn₀ := hN 0
  have hn₁ := hN 1
  have hn₂ := hN 2
  have hprod : (N 0*N 1*N 2)*((L 0 : ℝ)*(L 1 : ℝ)*(L 2 : ℝ)) ≤ W^3 := by
    calc
      _ = (N 0*(L 0 : ℝ))*(N 1*(L 1 : ℝ))*(N 2*(L 2 : ℝ)) := by ring
      _ ≤ W*W*W := mul_le_mul
        (mul_le_mul (hcut 0) (hcut 1) (by positivity) hW) (hcut 2) (by positivity)
        (mul_nonneg hW hW)
      _ = _ := by ring
  have hterm (q : ↥P) (r : ↥R) (m : ℕ) (hm : m ∈ S) :
      ‖c q.val r.val m * threeAxisHomogeneousCoprime (q.val*(r.val*s)) ψ N L‖ ≤ D := by
    obtain ⟨hq',hqlo,hqhi⟩ := hP q.val q.property
    have hq₂ : (2 : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast hq'.two_le
    have hq₀ : (0 : ℝ) < (q.val : ℝ) := hQ.trans_le hqlo
    have hq₁ : (0 : ℝ) < (q.val : ℝ)-1 := by linarith
    have hr₀ : (0 : ℝ) < (r.val : ℝ) := hX.trans_le (hR r.val r.property).1
    have hs₀ : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    let A := (q.val : ℝ)^3*((q.val : ℝ)-1)
    have hA : 0 < A := mul_pos (pow_pos hq₀ _) hq₁
    have hden : Q^4 ≤ 2*A := by
      calc
        _ ≤ (q.val : ℝ)^4 := pow_le_pow_left₀ hQ.le hqlo 4
        _ = (q.val : ℝ)^3*(q.val : ℝ) := by ring
        _ ≤ (q.val : ℝ)^3*(2*((q.val : ℝ)-1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by dsimp only [A]; ring
    have hinv : A⁻¹ ≤ 2/Q^4 := by
      apply (le_div_iff₀ (show 0 < Q^4 from pow_pos hQ _)).mpr
      have hh : Q^4/A ≤ 2 := (div_le_iff₀ hA).mpr hden
      simpa only [div_eq_mul_inv, mul_comm] using hh
    have hraw := threeAxisHomogeneousCoprime_norm_le (r := r.val) (s := s)
      hq' (hc q.val q.property r.val r.property) ψ N B L hN hB hψ (hL q.val q.property)
    have hnormalized : ‖threeAxisHomogeneousCoprime (q.val*(r.val*s)) ψ N L‖ ≤
        8*K*((N 0*N 1*N 2)*((L 0 : ℝ)*(L 1 : ℝ)*(L 2 : ℝ)))*A⁻¹ := by
      refine hraw.trans_eq ?_
      simp only [K, A, Nat.cast_mul]
      field_simp [hq₀.ne', hr₀.ne', hs₀.ne', hq₁.ne'] <;> ring
    have hsmall : ‖threeAxisHomogeneousCoprime (q.val*(r.val*s)) ψ N L‖ ≤
        16*K*J^3*X^3*(s : ℝ)^3/Q := by
      calc
        _ ≤ _ := hnormalized
        _ ≤ (8*K*W^3)*(2/Q^4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hprod (by positivity)) hinv
            (by positivity) (by positivity)
        _ = _ := by dsimp only [W]; field_simp [hQ.ne'] <;> ring
    rw [norm_mul]
    refine (mul_le_mul (hcoef q.val q.property r.val r.property m hm) hsmall (norm_nonneg _) hV).trans_eq ?_
    dsimp only [D]
    ring
  have hPc := cast_card_le_twice_dyadic P hQ (fun q hq => (hP q hq).2)
  have hRc := cast_card_le_twice_dyadic R hX hR
  calc
    _ ≤ ∑ q ∈ P.attach, ∑ r ∈ R.attach, ∑ m ∈ S,
        ‖c q.val r.val m * threeAxisHomogeneousCoprime (q.val*(r.val*s)) ψ N L‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ _q ∈ P.attach, ∑ _r ∈ R.attach, ∑ _m ∈ S, D :=
      sum_le_sum fun q _ => sum_le_sum fun r _ => sum_le_sum fun m hm => hterm q r m hm
    _ = ((P.card : ℝ)*(R.card : ℝ)*(S.card : ℝ))*D := by
      simp only [sum_const, nsmul_eq_mul, card_attach]
      ring
    _ ≤ ((2*Q)*(2*X)*(2*M))*D :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul hPc hRc (by positivity) (by positivity)) hS
          (by positivity) (by positivity)) hD
    _ = _ := by dsimp only [D, K]; field_simp [hQ.ne'] <;> ring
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
private def actualCompletedFourierSeminorm (ψ : Fin 3 → 𝓢(ℝ, ℂ)) : ℝ :=
  completionAbelSeminorm (𝓕 (ψ 0)) *
    (completionAbelSeminorm (𝓕 (ψ 1))*completionAbelSeminorm (𝓕 (ψ 2)))
section
set_option maxRecDepth 6000 in
set_option maxHeartbeats 7500000 in
theorem actualMarkedTypeIIICompletedCongruence_power (hJoint : CoreData) {κ : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) :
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
        actualCompletedFourierSeminorm ψ*(1+Real.log x)^254 :=
  by
    obtain ⟨C,hC,h⟩ := hJoint.poisson κ hκ hκmax
    refine ⟨C,hC,?_⟩
    intro x t d μ hx ht ht' hd hμ Q R M s hs
    exact h x t d μ hx ht ht' hd hμ Q R M s hs
end
end H1Tail.TypeIII
end
end
/- H1BTypeIIIOriginalWeightedError -/
section
noncomputable section
open Finset
open scoped BigOperators SchwartzMap FourierTransform
namespace H1Tail.TypeIII
private def actualMarkedTypeIIIWeightedSum (s : ℕ) (Q R M : Finset ℕ)
    (D : Fin 3 → Finset ℕ) (f : Fin 3 → ℕ → ℂ)
    (c : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ Q, ∑ r ∈ R, ∑ m ∈ M,
    c q r m * markedThreeAxisBox ((q*r)*s) m D f
private def actualMarkedTypeIIICompletedCoprime
    (s : ℕ) (Q R M : Finset ℕ) (ψ : Fin 3 → 𝓢(ℝ, ℂ))
    (N : Fin 3 → ℝ) (L : Fin 3 → ℕ) (c : ℕ → ℕ → ℕ → ℂ) : ℂ := by
  classical
  exact ∑ q ∈ Q, ∑ r ∈ R, ∑ m ∈ M, c q r m *
    if h : 0 < ((q*r)*s) ∧ Nat.Coprime 2 ((q*r)*s) ∧ m.Coprime ((q*r)*s) then
      letI : NeZero ((q*r)*s) := ⟨h.1.ne'⟩
      threeAxisHomogeneousCoprime ((q*r)*s) ψ N L
    else 0
theorem actualMarkedTypeIIICompleted_split
    (s : ℕ) (Q R M : Finset ℕ) (ψ : Fin 3 → 𝓢(ℝ, ℂ))
    (N : Fin 3 → ℝ) (L : Fin 3 → ℕ) (c : ℕ → ℕ → ℕ → ℂ) :
    actualMarkedTypeIIICompletedCongruence s Q R M ψ N L c -
        actualMarkedTypeIIICompletedCoprime s Q R M ψ N L c =
      ∑ q ∈ Q, ∑ r ∈ R, ∑ m ∈ M, c q r m *
        if h : 0 < ((q*r)*s) ∧ Nat.Coprime 2 ((q*r)*s) ∧ m.Coprime ((q*r)*s) then
          letI : NeZero ((q*r)*s) := ⟨h.1.ne'⟩
          threeAxisHomogeneousDiscrepancy (markedThreeAxisResidue h.2.1 h.2.2) ψ N L
        else 0 := by
  classical
  simp only [actualMarkedTypeIIICompletedCongruence, actualMarkedTypeIIICompletedCoprime,
    ← sum_sub_distrib, ← mul_sub]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro m hm
  by_cases h : 0 < ((q*r)*s) ∧ Nat.Coprime 2 ((q*r)*s) ∧ m.Coprime ((q*r)*s)
  · simp only [dif_pos h, threeAxisHomogeneousDiscrepancy_eq_congruence_sub_coprime]
  · simp only [dif_neg h, sub_zero]
theorem actualMarkedTypeIIIWeightedSum_le_of_completed
    (s : ℕ) (Q R M : Finset ℕ) (ψ : Fin 3 → 𝓢(ℝ, ℂ))
    (N : Fin 3 → ℝ) (L : Fin 3 → ℕ) (D : Fin 3 → Finset ℕ)
    (c : ℕ → ℕ → ℕ → ℂ) {Efirst Econ Epr : ℝ}
    (hfirst :
      ‖actualMarkedTypeIIIWeightedSum s Q R M D (fun i n => ψ i ((n : ℝ)/N i)) c -
        (actualMarkedTypeIIICompletedCongruence s Q R M ψ N L c -
          actualMarkedTypeIIICompletedCoprime s Q R M ψ N L c)‖ ≤ Efirst)
    (hcon : ‖actualMarkedTypeIIICompletedCongruence s Q R M ψ N L c‖ ≤ Econ)
    (hpr : ‖actualMarkedTypeIIICompletedCoprime s Q R M ψ N L c‖ ≤ Epr) :
    ‖actualMarkedTypeIIIWeightedSum s Q R M D (fun i n => ψ i ((n : ℝ)/N i)) c‖ ≤
      Econ+Epr+Efirst := by
  let S := actualMarkedTypeIIIWeightedSum s Q R M D (fun i n => ψ i ((n : ℝ)/N i)) c
  let G := actualMarkedTypeIIICompletedCongruence s Q R M ψ N L c
  let P := actualMarkedTypeIIICompletedCoprime s Q R M ψ N L c
  change ‖S‖ ≤ Econ+Epr+Efirst
  calc
    _ = ‖(G-P)+(S-(G-P))‖ := by rw [add_comm, sub_add_cancel]
    _ ≤ ‖G-P‖+‖S-(G-P)‖ := norm_add_le _ _
    _ ≤ (‖G‖+‖P‖)+‖S-(G-P)‖ := add_le_add (norm_sub_le _ _) (le_refl _)
    _ ≤ _ := add_le_add (add_le_add hcon hpr) hfirst
theorem actualMarkedTypeIIIWeightedSum_first_tail
    (B C : Fin 3 → ℝ) (hB : ∀ i, 0 ≤ B i) (hC : ∀ i, 0 ≤ C i)
    {η E A : ℝ} (hη : 0 < η) (hE : 0 ≤ E) (hA : 0 ≤ A) :
    let j := ⌈(A+10*E)/η⌉₊
    ∃ Ctotal : ℝ, 0 < Ctotal ∧
    ∀ {x W : ℝ} (hx : 1 ≤ x) (s : ℕ) (Q R M : Finset ℕ)
      (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ) (D : Fin 3 → Finset ℕ)
      (c : ℕ → ℕ → ℕ → ℂ)
      (hCount : (Q.card : ℝ)*(R.card : ℝ)*(M.card : ℝ) ≤ x^E)
      (hw : ∀ q ∈ Q, ∀ r ∈ R, 0 < (q*r)*s ∧ Nat.Coprime 2 ((q*r)*s) ∧
        (((q*r)*s : ℕ) : ℝ) ≤ W ∧ (((q*r)*s : ℕ) : ℝ) ≤ x^E)
      (hc : ∀ q ∈ Q, ∀ r ∈ R, ∀ m ∈ M, ‖c q r m‖ ≤ x^E)
      (hN : ∀ i, 0 < N i ∧ ((D i).card : ℝ) ≤ x^E)
      (hneg : ∀ i y, y < 0 → ψ i y = 0)
      (hD : ∀ i (n : ℕ), ψ i ((n : ℝ)/N i) ≠ 0 → n ∈ D i)
      (hψ : ∀ i y, ‖ψ i y‖ ≤ B i*x^E)
      (hdecay : ∀ i y, ‖(𝓕 (ψ i)) y‖ ≤ (C i*x^E)/(1+|y|)^(j+2)),
    let L := originalThreeAxisCutoff x η W N
    ‖actualMarkedTypeIIIWeightedSum s Q R M D (fun i n => ψ i ((n : ℝ)/N i)) c -
      (actualMarkedTypeIIICompletedCongruence s Q R M ψ N L c -
        actualMarkedTypeIIICompletedCoprime s Q R M ψ N L c)‖ ≤ Ctotal*x^(-A) := by
  classical
  dsimp only
  obtain ⟨Ctotal,hCtotal,hTail⟩ :=
    markedThreeAxisFirstCompletion_weighted_tail B C hB hC hη hE hA
  refine ⟨Ctotal,hCtotal,?_⟩
  intro x W hx s Q R M ψ N D c hCount hw hc hN hneg hD hψ hdecay
  let U := Q ×ˢ (R ×ˢ M)
  let w (a : ℕ × ℕ × ℕ) := (a.1*a.2.1)*s
  let G (a : ℕ × ℕ × ℕ) : Prop :=
    0 < w a ∧ Nat.Coprime 2 (w a) ∧ a.2.2.Coprime (w a)
  let S := U.filter G
  have hS : (S.card : ℝ) ≤ x^E := by
    have hle : S.card ≤ U.card := card_filter_le _ _
    have hleR : (S.card : ℝ) ≤ U.card := by exact_mod_cast hle
    refine hleR.trans ?_
    simpa only [U, card_product, Nat.cast_mul, mul_assoc] using hCount
  have hGood (i : ↥S) : G i.val := (mem_filter.mp i.property).2
  have hMem (i : ↥S) :
      i.val.1 ∈ Q ∧ i.val.2.1 ∈ R ∧ i.val.2.2 ∈ M := by
    have hu : i.val ∈ U := (mem_filter.mp i.property).1
    simpa only [U, mem_product] using hu
  let w' (i : ↥S) := w i.val
  let m' (i : ↥S) := i.val.2.2
  let c' (i : ↥S) := c i.val.1 i.val.2.1 i.val.2.2
  letI : ∀ i : ↥S, NeZero (w' i) := fun i => ⟨(hGood i).1.ne'⟩
  have hData (i : ↥S) : (w' i : ℝ) ≤ W ∧ (w' i : ℝ) ≤ x^E ∧ ‖c' i‖ ≤ x^E := by
    obtain ⟨hq,hr,hm⟩ := hMem i
    exact ⟨(hw i.val.1 hq i.val.2.1 hr).2.2.1,
      (hw i.val.1 hq i.val.2.1 hr).2.2.2, hc _ hq _ hr _ hm⟩
  have h := hTail S x hx hS w' m'
    (fun i => (hGood i).2.1) (fun i => (hGood i).2.2)
    (fun _ => W) (fun _ => N) (fun _ => D) c' (fun _ => ψ) hData
    (fun _ => hN) (fun _ => hneg) (fun _ => hD) (fun _ => hψ) (fun _ => hdecay)
  dsimp only at h ⊢
  let L := originalThreeAxisCutoff x η W N
  let f (i : Fin 3) (n : ℕ) := ψ i ((n : ℝ)/N i)
  let F (a : ℕ × ℕ × ℕ) : ℂ :=
    c a.1 a.2.1 a.2.2 *
      (markedThreeAxisBox (w a) a.2.2 D f -
        if hu : G a then
          letI : NeZero (w a) := ⟨hu.1.ne'⟩
          threeAxisHomogeneousDiscrepancy (markedThreeAxisResidue hu.2.1 hu.2.2) ψ N L
        else 0)
  have hattach :
      ‖∑ a ∈ S, F a‖ ≤ Ctotal*x^(-A) := by
    rw [← sum_attach]
    have he (i : ↥S) (hi : i ∈ S.attach) : F i.val =
        c' i * (markedThreeAxisBox (w' i) (m' i) D f -
          threeAxisHomogeneousDiscrepancy
            (markedThreeAxisResidue (hGood i).2.1 (hGood i).2.2) ψ N L) := by
      simp only [F, dif_pos (hGood i), c', w', m']
    rw [sum_congr rfl he]
    exact h
  change ‖actualMarkedTypeIIIWeightedSum s Q R M D f c -
      (actualMarkedTypeIIICompletedCongruence s Q R M ψ N L c -
        actualMarkedTypeIIICompletedCoprime s Q R M ψ N L c)‖ ≤ _
  rw [actualMarkedTypeIIICompleted_split]
  unfold actualMarkedTypeIIIWeightedSum
  simp only [← sum_sub_distrib, ← mul_sub]
  have hEq :
      (∑ q ∈ Q, ∑ r ∈ R, ∑ m ∈ M, F (q,r,m)) = ∑ a ∈ S, F a := by
    simp only [S, U, sum_filter, sum_product]
    apply sum_congr rfl
    intro q hq
    apply sum_congr rfl
    intro r hr
    apply sum_congr rfl
    intro m hm
    by_cases hu : G (q,r,m)
    · rw [if_pos hu]
    · rw [if_neg hu]
      have hwr := hw q hq r hr
      letI : NeZero ((q*r)*s) := ⟨hwr.1.ne'⟩
      have hmu : ¬ m.Coprime ((q*r)*s) := fun hm' => hu ⟨hwr.1,hwr.2.1,hm'⟩
      simp only [F, dif_neg hu, w, markedThreeAxisBox_nonunit hwr.2.1 hmu,
        sub_zero, mul_zero]
  change ‖∑ q ∈ Q, ∑ r ∈ R, ∑ m ∈ M, F (q,r,m)‖ ≤ _
  rw [hEq]
  exact hattach
theorem actualMarkedTypeIIICompletedCoprime_le
    (s : ℕ) (hs : 0 < s) (P R S : Finset ℕ)
    (Q X M J V : ℝ) (hQ : 0 < Q) (hX : 0 < X) (hM : 0 ≤ M)
    (hJ : 0 ≤ J) (hV : 0 ≤ V)
    (hP : ∀ q ∈ P, q.Prime ∧ Q ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*Q)
    (hR : ∀ r ∈ R, X ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2*X)
    (hS : (S.card : ℝ) ≤ 2*M)
    (hqr : ∀ q ∈ P, ∀ r ∈ R, q.Coprime (r*s))
    (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N B : Fin 3 → ℝ) (L : Fin 3 → ℕ)
    (hN : ∀ i, 0 < N i) (hB : ∀ i, 0 ≤ B i)
    (hψ : ∀ i y, ‖(𝓕 (ψ i)) y‖ ≤ B i)
    (hL : ∀ q ∈ P, ∀ i, L i < q)
    (hcut : ∀ i, N i*(L i : ℝ) ≤ J*Q*X*(s : ℝ))
    (c : ℕ → ℕ → ℕ → ℂ) (hcoef : ∀ q ∈ P, ∀ r ∈ R, ∀ m ∈ S, ‖c q r m‖ ≤ V) :
    ‖actualMarkedTypeIIICompletedCoprime s P R S ψ N L c‖ ≤
      128*V*(B 0*B 1*B 2)*J^3*X^4*M*(s : ℝ)^3 := by
  classical
  let G (q r m : ℕ) := 0 < ((q*r)*s) ∧ Nat.Coprime 2 ((q*r)*s) ∧ m.Coprime ((q*r)*s)
  let c' (q r m : ℕ) := if G q r m then c q r m else 0
  have hposR (r : ↥R) : 0 < r.val*s :=
    Nat.mul_pos (Nat.cast_pos.mp (hX.trans_le (hR r.val r.property).1)) hs
  have hpos (q : ↥P) (r : ↥R) : 0 < q.val*(r.val*s) :=
    Nat.mul_pos (hP q.val q.property).1.pos (hposR r)
  letI : ∀ r : ↥R, NeZero (r.val*s) := fun r => ⟨(hposR r).ne'⟩
  letI : ∀ q : ↥P, ∀ r : ↥R, NeZero (q.val*(r.val*s)) := fun q r => ⟨(hpos q r).ne'⟩
  have hc' : ∀ q ∈ P, ∀ r ∈ R, ∀ m ∈ S, ‖c' q r m‖ ≤ V := by
    intro q hq r hr m hm
    by_cases h : G q r m
    · simpa only [c', if_pos h] using hcoef q hq r hr m hm
    · simpa only [c', if_neg h, norm_zero] using hV
  have h := threeAxisHomogeneousCoprime_marked_sum_le P R S s Q X M J V hQ hX hM hs hJ hV
    hP hR hS hqr ψ N B L hN hB hψ hL hcut c' hc'
  have hEq : actualMarkedTypeIIICompletedCoprime s P R S ψ N L c =
      ∑ q ∈ P.attach, ∑ r ∈ R.attach, ∑ m ∈ S, c' q.val r.val m *
        threeAxisHomogeneousCoprime (q.val*(r.val*s)) ψ N L := by
    unfold actualMarkedTypeIIICompletedCoprime
    rw [← sum_attach P]
    apply sum_congr rfl
    intro q hq
    rw [← sum_attach R]
    apply sum_congr rfl
    intro r hr
    apply sum_congr rfl
    intro m hm
    by_cases hg : G q.val r.val m
    · simp only [G] at hg
      simp only [c', G, if_pos hg, dif_pos hg]
      congr 1
      have hmod : (q.val*r.val)*s = q.val*(r.val*s) := Nat.mul_assoc _ _ _
      have hchange {a b : ℕ} [NeZero a] [NeZero b] (he : a = b) :
          threeAxisHomogeneousCoprime a ψ N L = threeAxisHomogeneousCoprime b ψ N L := by
        subst b
        rfl
      letI : NeZero ((q.val*r.val)*s) := ⟨hg.1.ne'⟩
      exact hchange hmod
    · have hBad : ¬(0 < ((q.val*r.val)*s) ∧
        Nat.Coprime 2 ((q.val*r.val)*s) ∧ m.Coprime ((q.val*r.val)*s)) := hg
      simp only [c', if_neg hg, dif_neg hBad, mul_zero, zero_mul]
  rw [hEq]
  exact h
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualCompletionScaleAdapter -/
section
noncomputable section
open Finset
open scoped SchwartzMap FourierTransform
namespace H1Tail.TypeIII
private def actualUpperDyadicNatBox (B : ℕ) : Finset ℕ :=
  (Ioc 0 B).filter fun n => B ≤ 2*n
theorem actualUpperDyadicNatBox_data {B n : ℕ} (hn : n ∈ actualUpperDyadicNatBox B) :
    0 < n ∧ n ≤ B ∧ (B : ℝ)/2 ≤ (n : ℝ) := by
  obtain ⟨hi,hlo⟩ := mem_filter.mp hn
  refine ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2,(div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ?_⟩
  rw [mul_comm (n : ℝ)]
  exact_mod_cast hlo
private def actualCompletionScalePad (κ K : ℝ) : ℝ := K^((κ/1000)⁻¹)
private def actualCompletionScaleThreshold (κ K : ℝ) : ℝ :=
  max 2 ((actualCompletionScalePad κ K)^((κ/1000)⁻¹))
private theorem actualCompletionScalePad_apply {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    (actualCompletionScalePad κ K)^(κ/1000) = K := by
  unfold actualCompletionScalePad
  rw [← Real.rpow_mul (zero_le_one.trans hK),
    inv_mul_cancel₀ (show (κ/1000 : ℝ) ≠ 0 by positivity), Real.rpow_one]
private theorem actualCompletionScalePow_rpow_nat {x a : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x^a)^n = x^(a*(n : ℝ)) := by rw [Real.rpow_mul hx,Real.rpow_natCast]
theorem actualCompletionScaleThreshold_gt_one (κ K : ℝ) :
    1 < actualCompletionScaleThreshold κ K :=
  (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
theorem actualCompletionSquarefull_logCutoff {κ : ℝ} (hκ : 0 < κ) (F : ℕ) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ {x : ℝ}, x₀ ≤ x → (1+Real.log x)^F ≤ x^(κ/1000) := by
  let a := κ/2000
  have ha : 0 < a := by dsimp only [a]; positivity
  obtain ⟨C,hC,hPower⟩ := powerSaving_absorbs_logLoss ha 0 F
  let B := max 1 C
  let x₀ := B^(a⁻¹)
  have hB : 1 ≤ B := le_max_left _ _
  have hx₀ : 1 ≤ x₀ := Real.one_le_rpow hB (inv_nonneg.mpr ha.le)
  refine ⟨x₀,hx₀,?_⟩
  intro x hx
  have hx₁ : 1 ≤ x := hx₀.trans hx
  have hx' : 0 < x := zero_lt_one.trans_le hx₁
  have hCx : C ≤ x^a := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hB) _) hx ha.le
    change (B^(a⁻¹))^a ≤ _ at h
    rw [Real.rpow_inv_rpow (zero_le_one.trans hB) ha.ne'] at h
    exact (le_max_right 1 C).trans h
  have hl : (1+Real.log x)^F ≤ C*x^a := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hx' (1-a))).mp
    have heq : x^(1-a)*x^a = x := by rw [← Real.rpow_add hx',sub_add_cancel,Real.rpow_one]
    calc
      _ = x^(1-a)*(1+Real.log x)^F := mul_comm _ _
      _ ≤ C*x := by simpa only [pow_zero,div_one] using hPower hx₁
      _ = C*(x^(1-a)*x^a) := congrArg (C * ·) heq.symm
      _ = x^(1-a)*(C*x^a) := mul_left_comm _ _ _
      _ = _ := mul_comm _ _
  calc
    _ ≤ C*x^a := hl
    _ ≤ x^a*x^a := mul_le_mul_of_nonneg_right hCx (by positivity)
    _ = _ := by rw [← Real.rpow_add hx']; congr 1; dsimp only [a]; ring
section
set_option maxHeartbeats 3000000 in
theorem actualMarkedTypeIIICompletedCongruence_from_original_scales (hJoint : CoreData)
    {κ K : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) (hK : 2 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {x t d η εN εM W : ℝ} (hx : actualCompletionScaleThreshold κ K ≤ x)
        (ht : 1/3 ≤ t) (ht' : t ≤ 2/5) (hd : d ≤ (2-4*t)/3-κ)
        (hη : 0 < η) (hηmax : η ≤ κ/1000)
        (hεN : εN ≤ κ/100) (hεM₀ : 0 ≤ εM) (hεM : εM ≤ κ/100)
        (Q R M s : ℕ) [NeZero s] (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hM : 1 ≤ M)
        (hQlo : x^t/K ≤ (Q : ℝ)) (hQhi : (Q : ℝ) ≤ K*x^t)
        (hRs : (R : ℝ)*s ≤ K*x^d) (hMhi : (M : ℝ) ≤ K*x^(κ+εM))
        (hS : (s : ℝ) ≤ K*x^(κ/1000))
        (hWlo : (Q : ℝ)*R*s ≤ W) (hWhi : W ≤ K*((Q : ℝ)*R*s))
        (Qbox Rbox Mbox : Finset ℕ) (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ)
        (hN : ∀ i, x^(1-2*t-κ/10-εN)/K ≤ N i)
        (hMass : x/K ≤ (M : ℝ)*N 0*N 1*N 2)
        (hQbox : Qbox ⊆ actualUpperDyadicNatBox Q) (hRbox : Rbox ⊆ actualUpperDyadicNatBox R)
        (hq : ∀ q ∈ Qbox, q.Prime) (hr : ∀ r ∈ Rbox, Squarefree r)
        (hrs : ∀ r ∈ Rbox, r.Coprime s) (hm : ∀ m ∈ Mbox, 0 < m ∧ m ≤ M)
        (c : ℕ → ℕ → ℕ → ℂ) (hc : ∀ q ∈ Qbox, ∀ r ∈ Rbox, ∀ m ∈ Mbox, ‖c q r m‖ ≤ 1),
      ‖actualMarkedTypeIIICompletedCongruence s Qbox Rbox Mbox ψ N
          (originalThreeAxisCutoff x η W N) c‖ ≤
        C*x^(-κ/8)*(N 0*N 1*N 2*(M : ℝ))*(s : ℝ)^7*
          actualCompletedFourierSeminorm ψ*(1+Real.log x)^254 := by
  let e := κ/1000
  let B := actualCompletionScalePad κ K
  have he : 0 < e := by dsimp only [e]; positivity
  have he₁ : e ≤ 1 := by dsimp only [e]; linarith
  have hK₁ : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 2).trans hK
  have hK₀ : 0 < K := zero_lt_one.trans_le hK₁
  have hB₁ : 1 ≤ B := Real.one_le_rpow hK₁ (inv_nonneg.mpr he.le)
  have hB₀ : 0 < B := zero_lt_one.trans_le hB₁
  have hBp : B^e = K := actualCompletionScalePad_apply hκ hK₁
  have hKB : K ≤ B := by
    rw [← hBp]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB₁ he₁
  obtain ⟨C,hC,hCore⟩ := actualMarkedTypeIIICompletedCongruence_power hJoint hκ hκmax
  have hcB : 0 < 1+Real.log B := by linarith [Real.log_nonneg hB₁]
  let cB := (1+Real.log B)^254
  have hcBpos : 0 < cB := pow_pos hcB _
  refine ⟨C*cB, mul_pos hC hcBpos, ?_⟩
  intro x t d η εN εM W hx ht ht' hd hη hηmax hεN hεM₀ hεM Q R M s _ hQ hR hM
    hQlo hQhi hRs hMhi hS hWlo hWhi Qbox Rbox Mbox ψ N hN hMass hQbox hRbox hq hr hrs hm c hc
  let X := B*x
  let dMax := (2-4*t)/3-κ
  let μ := κ+εM
  let L := originalThreeAxisCutoff x η W N
  have hx₂ : 2 ≤ x := (le_max_left _ _).trans hx
  have hx₁ : 1 < x := lt_of_lt_of_le (by norm_num) hx₂
  have hx₀ : 0 < x := zero_lt_one.trans hx₁
  have hXX : x ≤ X := le_mul_of_one_le_left hx₀.le hB₁
  have hX₁ : 1 ≤ X := hx₁.le.trans hXX
  have hX₀ : 0 < X := zero_lt_one.trans_le hX₁
  have hPadded : B^(e⁻¹) ≤ x := (le_max_right _ _).trans hx
  have hBx : B ≤ x^e := by
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hB₀.le _) hPadded he.le
    rw [← Real.rpow_mul hB₀.le, inv_mul_cancel₀ he.ne', Real.rpow_one] at hh
    exact hh
  have hKx : K ≤ x^e := hKB.trans hBx
  have hXe : X^e = K*x^e := by rw [Real.mul_rpow hB₀.le hx₀.le,hBp]
  have hBsq : B^2 ≤ x^(2*e) := by
    calc
      _ ≤ (x^e)^2 := pow_le_pow_left₀ hB₀.le hBx 2
      _ = _ := by rw [actualCompletionScalePow_rpow_nat hx₀.le]; push_cast; congr 1; ring
  have hBK : B*K ≤ x^(κ/2) :=
    ((mul_le_mul_of_nonneg_left hKB hB₀.le).trans
      (by simpa only [pow_two] using hBsq)).trans
        (Real.rpow_le_rpow_of_exponent_le hx₁.le (by dsimp only [e]; linarith))
  have h2K : 2*K ≤ x^(κ/4) :=
    ((mul_le_mul (hK.trans hKB) hKB hK₀.le hB₀.le).trans
      (by simpa only [pow_two] using hBsq)).trans
        (Real.rpow_le_rpow_of_exponent_le hx₁.le (by dsimp only [e]; linarith))
  have hKsmall : K ≤ x^(e*e) := by
    rw [← hBp,Real.rpow_mul hx₀.le]
    exact Real.rpow_le_rpow hB₀.le hBx he.le
  have hKfour : K^4 ≤ x^e := by
    have hle : (e*e)*4 ≤ e := by
      have he₄ : 4*e ≤ 1 := by dsimp only [e]; linarith
      nlinarith [mul_le_mul_of_nonneg_right he₄ he.le]
    calc
      _ ≤ (x^(e*e))^4 := pow_le_pow_left₀ hK₀.le hKsmall 4
      _ = x^((e*e)*4) := by rw [actualCompletionScalePow_rpow_nat hx₀.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx₁.le hle
  have hWraw : W ≤ K^3*x^(t+d) := calc
    _ ≤ K*((Q : ℝ)*((R : ℝ)*s)) := by simpa only [mul_assoc] using hWhi
    _ ≤ K*((K*x^t)*(K*x^d)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hQhi hRs (by positivity) (by positivity)) hK₀.le
    _ = _ := by rw [Real.rpow_add hx₀]; ring
  have hWplus : K*W ≤ x^(t+d+e) := calc
    _ ≤ K*(K^3*x^(t+d)) := mul_le_mul_of_nonneg_left hWraw hK₀.le
    _ = K^4*x^(t+d) := by ring
    _ ≤ x^e*x^(t+d) := mul_le_mul_of_nonneg_right hKfour (by positivity)
    _ = _ := by rw [← Real.rpow_add hx₀, add_comm]
  have hN₀ (i : Fin 3) : 0 < N i := (div_pos (Real.rpow_pos_of_pos hx₀ _) hK₀).trans_le (hN i)
  have hW₀ : 0 < W := (show 0 < (Q : ℝ)*R*s by
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hQ))
      (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hR)))
      (Nat.cast_pos.mpr (NeZero.pos s))).trans_le hWlo
  have hq_data (q : ℕ) (hq' : q ∈ Qbox) := actualUpperDyadicNatBox_data (hQbox hq')
  have hr_data (r : ℕ) (hr' : r ∈ Rbox) := actualUpperDyadicNatBox_data (hRbox hr')
  have hqLower (q : ℕ) (hq' : q ∈ Qbox) : x^(t-κ/4) ≤ (q : ℝ) := calc
    _ = x^t/x^(κ/4) := by rw [Real.rpow_sub hx₀]
    _ ≤ x^t/(2*K) := div_le_div_of_nonneg_left (by positivity) (by positivity) h2K
    _ = (x^t/K)/2 := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ (Q : ℝ)/2 := div_le_div_of_nonneg_right hQlo (by norm_num)
    _ ≤ _ := (hq_data q hq').2.2
  have hQlo' : X^(t-κ/2) ≤ (Q : ℝ) := by
    refine (?_ : X^(t-κ/2) ≤ x^t/K).trans hQlo
    apply (le_div_iff₀ hK₀).mpr
    have hBe : B^(t-κ/2) ≤ B := by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hB₁ (show t-κ/2 ≤ (1 : ℝ) by linarith)
    calc
      _ = (B^(t-κ/2)*(x^t/x^(κ/2)))*K := by
        rw [Real.mul_rpow hB₀.le hx₀.le,Real.rpow_sub hx₀]
      _ ≤ (B*(x^t/x^(κ/2)))*K := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hBe (by positivity)) hK₀.le
      _ = x^t*((B*K)/x^(κ/2)) := by simp only [div_eq_mul_inv]; ring
      _ ≤ x^t*1 := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (Real.rpow_pos_of_pos hx₀ _)).mpr (by simpa only [one_mul] using hBK))
        (by positivity)
      _ = _ := mul_one _
  have hPadScale {Z a : ℝ} (ha : e ≤ a) (hZ : Z ≤ K*x^a) : Z ≤ X^a := calc
    _ ≤ K*x^a := hZ
    _ ≤ B^a*x^a := mul_le_mul_of_nonneg_right (hBp ▸ Real.rpow_le_rpow_of_exponent_le hB₁ ha)
      (by positivity)
    _ = _ := (Real.mul_rpow hB₀.le hx₀.le).symm
  have hQx' : (Q : ℝ) ≤ X^t := hPadScale (by dsimp only [e]; linarith) hQhi
  have hRs₀ : (R : ℝ) ≤ K*x^d := by
    have hs₁ : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (NeZero.pos s)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg R) hs₁).trans hRs
  have hRx' : (R : ℝ) ≤ X^dMax :=
    hPadScale (by dsimp only [e,dMax]; linarith)
      (hRs₀.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx₁.le hd) hK₀.le))
  have hMx' : (M : ℝ) ≤ X^μ := hPadScale (by dsimp only [e,μ]; linarith) hMhi
  have hSx' : (s : ℝ) ≤ X^e := hPadScale le_rfl hS
  have hMass' : X ≤ X^e*(M : ℝ)*N 0*N 1*N 2 := by
    have hm : x ≤ K*((M : ℝ)*N 0*N 1*N 2) := by
      simpa only [mul_comm ((M : ℝ)*N 0*N 1*N 2)] using (div_le_iff₀ hK₀).mp hMass
    calc
      _ ≤ x^e*(K*((M : ℝ)*N 0*N 1*N 2)) :=
        mul_le_mul hBx hm hx₀.le (by positivity)
      _ = _ := by rw [hXe]; ring
  have hLmul (i : Fin 3) : (L i : ℝ)*N i ≤ X^e*(Q : ℝ)*R*s := by
    have hf : (L i : ℝ) ≤ x^η*W/N i :=
      Nat.floor_le (div_nonneg (mul_nonneg (Real.rpow_nonneg hx₀.le _) hW₀.le) (hN₀ i).le)
    calc
      _ ≤ x^η*W := (le_div_iff₀ (hN₀ i)).mp hf
      _ ≤ x^e*(K*((Q : ℝ)*R*s)) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx₁.le hηmax) hWhi hW₀.le (by positivity)
      _ = _ := by rw [hXe]; ring
  let Nplus (i : Fin 3) := K*N i
  let Wplus := K*W
  have hNplus (i : Fin 3) : x^(1-2*t-κ/10-εN) ≤ Nplus i := by
    simpa only [Nplus,mul_comm (K : ℝ)] using (div_le_iff₀ hK₀).mp (hN i)
  have hScaleSame : originalThreeAxisCutoff x η Wplus Nplus = L := by
    funext i
    unfold originalThreeAxisCutoff
    change ⌊x^η*(K*W)/(K*N i)⌋₊ = ⌊x^η*W/N i⌋₊
    congr 1
    field_simp [hK₀.ne',(hN₀ i).ne'] <;> ring
  have hwCap : 0 < Q*R*s := Nat.mul_pos (Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one hQ)
    (lt_of_lt_of_le Nat.zero_lt_one hR)) (NeZero.pos s)
  have hwPlus : ((Q*R*s : ℕ) : ℝ) ≤ Wplus := by
    simp only [Nat.cast_mul]
    exact hWlo.trans (le_mul_of_one_le_left hW₀.le hK₁)
  have hLq (q : ℕ) (hq' : q ∈ Qbox) (i : Fin 3) : L i < q := by
    have h := originalThreeAxisCutoff_at_marked_prime (w := Q*R*s) (ρ := e) hx₁ ht' hκ
      (hηmax.trans (by linarith)) hεN (by dsimp only [e]; linarith)
      hd hwCap hwPlus hWplus hNplus (hqLower q hq') i
    rw [← hScaleSame]
    exact h.1
  have hqr (q : ℕ) (hq' : q ∈ Qbox) (r : ℕ) (hr' : r ∈ Rbox) : q.Coprime r := by
    have hRscale : (r : ℝ) ≤ x^(d+κ/4) := calc
      _ ≤ (R : ℝ) := Nat.cast_le.mpr (hr_data r hr').2.1
      _ ≤ K*x^d := hRs₀
      _ ≤ x^e*x^d := mul_le_mul_of_nonneg_right hKx (by positivity)
      _ = x^(e+d) := (Real.rpow_add hx₀ _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx₁.le (by dsimp only [e]; linarith)
    exact (extractedCofactor_lt_markedPrime hx₁ ht hκ hd (hr_data r hr').1 (hq q hq')
      hRscale (hqLower q hq')).2
  have hqs (q : ℕ) (hq' : q ∈ Qbox) : q.Coprime s := by
    have hsmall : (s : ℝ) < (q : ℝ) := calc
      _ ≤ K*x^e := hS
      _ ≤ x^e*x^e := mul_le_mul_of_nonneg_right hKx (by positivity)
      _ = x^(e+e) := (Real.rpow_add hx₀ _ _).symm
      _ < x^(t-κ/4) := Real.rpow_lt_rpow_of_exponent_lt hx₁ (by dsimp only [e]; linarith)
      _ ≤ _ := hqLower q hq'
    exact (hq q hq').coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (NeZero.pos s) (Nat.cast_lt.mp hsmall))
  by_cases hne : Qbox.Nonempty
  · obtain ⟨q₀,hq₀⟩ := hne
    have hLQ (i : Fin 3) : L i ≤ Q := (hLq q₀ hq₀ i).le.trans (hq_data q₀ hq₀).2.1
    have hp := hCore hX₁ ht ht' (show dMax ≤ (2-t)/3-κ-t by dsimp only [dMax]; linarith)
      (show μ ≤ κ+κ/100 by dsimp only [μ]; linarith)
      Q R M s hQ hR hM hQlo' hQx' hRx' hMx' hSx'
      Qbox Rbox Mbox ψ N L hN₀ hLmul hLQ hMass'
      (fun r hr' => ⟨(hr_data r hr').1,(hr_data r hr').2.1,hr r hr'⟩)
      (fun r hr' => (hr_data r hr').2.2) hrs
      (fun q hq' => ⟨hq q hq',(hq_data q hq').2.1,(hq_data q hq').2.2⟩)
      hqs hqr hLq hm c hc
    let V := (N 0*N 1*N 2*(M : ℝ))*(s : ℝ)^7*actualCompletedFourierSeminorm ψ
    have hV : 0 ≤ V := by
      have hsem (i : Fin 3) := (completionAbelSeminorm_pos (𝓕 (ψ i))).le
      have hsem' : 0 ≤ actualCompletedFourierSeminorm ψ :=
        mul_nonneg (hsem 0) (mul_nonneg (hsem 1) (hsem 2))
      dsimp only [V]
      exact mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (hN₀ 0).le (hN₀ 1).le) (hN₀ 2).le) (Nat.cast_nonneg _))
        (by positivity)) hsem'
    have hxPow : X^(-κ/8) ≤ x^(-κ/8) :=
      Real.rpow_le_rpow_of_nonpos hx₀ hXX (by linarith)
    have hlx : 0 ≤ Real.log x := Real.log_nonneg hx₁.le
    have hlog : 1+Real.log X ≤ (1+Real.log B)*(1+Real.log x) := by
      have hlB := Real.log_nonneg hB₁
      have heq : (1+Real.log B)*(1+Real.log x) =
          (1+Real.log B+Real.log x)+Real.log B*Real.log x := by ring
      dsimp only [X]
      rw [Real.log_mul hB₀.ne' hx₀.ne', heq]
      linarith [mul_nonneg hlB hlx]
    have hlogX : 0 ≤ 1+Real.log X := by linarith [Real.log_nonneg hX₁]
    have hlogpow := pow_le_pow_left₀ hlogX hlog 254
    have hlogSplit : ((1+Real.log B)*(1+Real.log x))^254 =
        cB*(1+Real.log x)^254 := mul_pow _ _ _
    have hmul (a b n p f l r : ℝ) :
        a*b*(n*p*f)*(l*r) = (a*l)*b*n*p*f*r := by ring
    calc
      _ ≤ C*X^(-κ/8)*V*(1+Real.log X)^254 := by
        simpa only [V,mul_assoc] using hp
      _ ≤ C*x^(-κ/8)*V*((1+Real.log B)*(1+Real.log x))^254 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxPow hC.le) hV)
          hlogpow (pow_nonneg hlogX _) (mul_nonneg
            (mul_nonneg hC.le (Real.rpow_nonneg hx₀.le _)) hV)
      _ = _ := by
        rw [hlogSplit]
        exact hmul C (x^(-κ/8)) (N 0*N 1*N 2*(M : ℝ)) ((s : ℝ)^7)
          (actualCompletedFourierSeminorm ψ) cB ((1+Real.log x)^254)
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp only [actualMarkedTypeIIICompletedCongruence,sum_empty,norm_zero]
    have hsem (i : Fin 3) := (completionAbelSeminorm_pos (𝓕 (ψ i))).le
    have hh : 0 ≤ actualCompletedFourierSeminorm ψ :=
      mul_nonneg (hsem 0) (mul_nonneg (hsem 1) (hsem 2))
    have hn₀ := (hN₀ 0).le
    have hn₁ := (hN₀ 1).le
    have hn₂ := (hN₀ 2).le
    have hl : 0 ≤ 1+Real.log x := by linarith [Real.log_nonneg hx₁.le]
    have hNprod : 0 ≤ N 0*N 1*N 2*(M : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg hn₀ hn₁) hn₂) (Nat.cast_nonneg _)
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hC.le hcBpos.le)
        (Real.rpow_nonneg hx₀.le _)) hNprod) (pow_nonneg (Nat.cast_nonneg _) _)) hh)
      (pow_nonneg hl _)
end
end H1Tail.TypeIII
end
end
/- H1BTypeIIIFixedSquarefullWeighted -/
section
noncomputable section
open Finset
open scoped BigOperators SchwartzMap FourierTransform
namespace H1Tail.TypeIII
section
theorem actualMarkedTypeIIIWeightedSum_dyadic_power (hJoint : CoreData)
    {κ K η E A : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) (hK : 2 ≤ K)
    (hη : 0 < η) (hηmax : η ≤ κ/1000) (hE : 0 ≤ E) (hA : 0 ≤ A)
    (B C Bf : Fin 3 → ℝ)
    (hB : ∀ a, 0 ≤ B a) (hC : ∀ a, 0 ≤ C a) (hBf : ∀ a, 0 ≤ Bf a) :
    let j := ⌈(A+10*E)/η⌉₊
    ∃ Ccon Ctail : ℝ, 0 < Ccon ∧ 0 < Ctail ∧
    ∀ {x t d εN εM W : ℝ} (hx : actualCompletionScaleThreshold κ K ≤ x)
      (ht : 1/3 ≤ t) (ht' : t ≤ 2/5) (hd : d ≤ (2-4*t)/3-κ)
      (hεN : εN ≤ κ/100) (hεM₀ : 0 ≤ εM) (hεM : εM ≤ κ/100)
      (Q R M s : ℕ) [NeZero s] (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hM : 1 ≤ M)
      (hQlo : x^t/K ≤ (Q : ℝ)) (hQhi : (Q : ℝ) ≤ K*x^t)
      (hRs : (R : ℝ)*s ≤ K*x^d) (hMhi : (M : ℝ) ≤ K*x^(κ+εM))
      (hS : (s : ℝ) ≤ K*x^(κ/1000))
      (hWlo : (Q : ℝ)*R*s ≤ W) (hWhi : W ≤ K*((Q : ℝ)*R*s)) (hWE : W ≤ x^E)
      (Qbox Rbox Mbox : Finset ℕ) (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ)
      (D : Fin 3 → Finset ℕ)
      (hN : ∀ i, x^(1-2*t-κ/10-εN)/K ≤ N i)
      (hMass : x/K ≤ (M : ℝ)*N 0*N 1*N 2)
      (hQbox : Qbox ⊆ actualUpperDyadicNatBox Q) (hRbox : Rbox ⊆ actualUpperDyadicNatBox R)
      (hq : ∀ q ∈ Qbox, q.Prime) (hr : ∀ r ∈ Rbox, Squarefree r)
      (hrs : ∀ r ∈ Rbox, r.Coprime s) (hm : ∀ m ∈ Mbox, 0 < m ∧ m ≤ M)
      (hodd : ∀ q ∈ Qbox, ∀ r ∈ Rbox, Nat.Coprime 2 ((q*r)*s))
      (hqr : ∀ q ∈ Qbox, ∀ r ∈ Rbox, q.Coprime (r*s))
      (hCut : ∀ q ∈ Qbox, ∀ i, originalThreeAxisCutoff x η W N i < q)
      (c : ℕ → ℕ → ℕ → ℂ) (hc : ∀ q ∈ Qbox, ∀ r ∈ Rbox, ∀ m ∈ Mbox, ‖c q r m‖ ≤ 1)
      (hCount : (Qbox.card : ℝ)*(Rbox.card : ℝ)*(Mbox.card : ℝ) ≤ x^E)
      (hCard : ∀ i, ((D i).card : ℝ) ≤ x^E)
      (hneg : ∀ i y, y < 0 → ψ i y = 0)
      (hD : ∀ i (n : ℕ), ψ i ((n : ℝ)/N i) ≠ 0 → n ∈ D i)
      (hψ : ∀ i y, ‖ψ i y‖ ≤ B i*x^E)
      (hdecay : ∀ i y, ‖(𝓕 (ψ i)) y‖ ≤ (C i*x^E)/(1+|y|)^(j+2))
      (hFourier : ∀ i y, ‖(𝓕 (ψ i)) y‖ ≤ Bf i),
    ‖actualMarkedTypeIIIWeightedSum s Qbox Rbox Mbox D
      (fun i n => ψ i ((n : ℝ)/N i)) c‖ ≤
      Ccon*x^(-κ/8)*(N 0*N 1*N 2*(M : ℝ))*(s : ℝ)^7*
        actualCompletedFourierSeminorm ψ*(1+Real.log x)^254 +
      128*(Bf 0*Bf 1*Bf 2)*(4*K*x^η)^3*((R : ℝ)/2)^4*(M : ℝ)*(s : ℝ)^3 +
      Ctail*x^(-A) := by
  classical
  dsimp only
  obtain ⟨Ccon,hCcon,hCong⟩ :=
    actualMarkedTypeIIICompletedCongruence_from_original_scales hJoint hκ hκmax hK
  obtain ⟨Ctail,hCtail,hTail⟩ :=
    actualMarkedTypeIIIWeightedSum_first_tail B C hB hC hη hE hA
  refine ⟨Ccon,Ctail,hCcon,hCtail,?_⟩
  intro x t d εN εM W hx ht ht' hd hεN hεM₀ hεM Q R M s hzs hQ hR hM
    hQlo hQhi hRs hMhi hS hWlo hWhi hWE Qbox Rbox Mbox ψ N D hN hMass
    hQbox hRbox hq hr hrs hm hodd hqr hCut c hc hCount hCard hneg hD hψ hdecay hFourier
  let L := originalThreeAxisCutoff x η W N
  have hx₂ : 2 ≤ x := (le_max_left _ _).trans hx
  have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx₂
  have hx₀ : 0 < x := zero_lt_one.trans_le hx₁
  have hK₀ : 0 < K := (by norm_num : (0 : ℝ) < 2).trans_le hK
  have hs : 0 < s := NeZero.pos s
  have hN₀ (i : Fin 3) : 0 < N i :=
    (div_pos (Real.rpow_pos_of_pos hx₀ _) hK₀).trans_le (hN i)
  have hP₀ : 0 < (Q : ℝ)/2 := by positivity
  have hX₀ : 0 < (R : ℝ)/2 := by positivity
  have hP (q : ℕ) (hQb : q ∈ Qbox) :
      q.Prime ∧ (Q : ℝ)/2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*((Q : ℝ)/2) := by
    have hb := actualUpperDyadicNatBox_data (hQbox hQb)
    have hqhi : (q : ℝ) ≤ Q := Nat.cast_le.mpr hb.2.1
    exact ⟨hq q hQb, hb.2.2, by linarith⟩
  have hX (r : ℕ) (hRb : r ∈ Rbox) :
      (R : ℝ)/2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2*((R : ℝ)/2) := by
    have hb := actualUpperDyadicNatBox_data (hRbox hRb)
    have hrhi : (r : ℝ) ≤ R := Nat.cast_le.mpr hb.2.1
    exact ⟨hb.2.2, by linarith⟩
  have hMod (q : ℕ) (hQb : q ∈ Qbox) (r : ℕ) (hRb : r ∈ Rbox) :
      0 < (q*r)*s ∧ Nat.Coprime 2 ((q*r)*s) ∧
        (((q*r)*s : ℕ) : ℝ) ≤ W ∧ (((q*r)*s : ℕ) : ℝ) ≤ x^E := by
    have hq' : q ≤ Q := by exact_mod_cast (show (q : ℝ) ≤ Q by linarith [(hP q hQb).2.2])
    have hr' : r ≤ R := by exact_mod_cast (show (r : ℝ) ≤ R by linarith [(hX r hRb).2])
    have hposr : 0 < r := Nat.cast_pos.mp (hX₀.trans_le (hX r hRb).1)
    have hposw := Nat.mul_pos (Nat.mul_pos (hq q hQb).pos hposr) hs
    have hle : (((q*r)*s : ℕ) : ℝ) ≤ W :=
      (show (((q*r)*s : ℕ) : ℝ) ≤ (Q : ℝ)*R*s by
        exact_mod_cast Nat.mul_le_mul_right s (Nat.mul_le_mul hq' hr')).trans hWlo
    exact ⟨hposw,hodd q hQb r hRb,hle,hle.trans hWE⟩
  have hMcard : (Mbox.card : ℝ) ≤ 2*(M : ℝ) := by
    have hsub : Mbox ⊆ Icc 1 M := fun m hm' =>
      mem_Icc.mpr ⟨Nat.succ_le_iff.mpr (hm m hm').1,(hm m hm').2⟩
    have hcard : Mbox.card ≤ M := by
      simpa [Nat.card_Icc] using card_le_card hsub
    have hcardR : (Mbox.card : ℝ) ≤ M := by exact_mod_cast hcard
    linarith only [hcardR, Nat.cast_nonneg (α := ℝ) M]
  have hWpos : 0 < W := (show 0 < (Q : ℝ)*R*s by positivity).trans_le hWlo
  let J := 4*K*x^η
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hLN (i : Fin 3) : N i*(L i : ℝ) ≤ J*((Q : ℝ)/2)*((R : ℝ)/2)*(s : ℝ) := by
    have hz : 0 ≤ x^η*W/N i := by have hi := hN₀ i; positivity
    have hfloor : (L i : ℝ) ≤ x^η*W/N i := Nat.floor_le hz
    calc
      _ ≤ x^η*W := by
        simpa only [mul_comm (N i)] using (le_div_iff₀ (hN₀ i)).mp hfloor
      _ ≤ x^η*(K*((Q : ℝ)*R*s)) := mul_le_mul_of_nonneg_left hWhi (Real.rpow_nonneg hx₀.le _)
      _ = _ := by dsimp only [J]; ring
  have h1 := hCong hx ht ht' hd hη hηmax hεN hεM₀ hεM Q R M s hQ hR hM
    hQlo hQhi hRs hMhi hS hWlo hWhi Qbox Rbox Mbox ψ N hN hMass hQbox hRbox hq hr hrs hm c hc
  have h2 := actualMarkedTypeIIICompletedCoprime_le s hs Qbox Rbox Mbox
    ((Q : ℝ)/2) ((R : ℝ)/2) (M : ℝ) J 1 hP₀ hX₀ (Nat.cast_nonneg _) hJ zero_le_one
    hP hX hMcard hqr ψ N Bf L hN₀ hBf hFourier hCut hLN c hc
  have hCe (q : ℕ) (hQa : q ∈ Qbox) (r : ℕ) (hRa : r ∈ Rbox)
      (m : ℕ) (hMa : m ∈ Mbox) : ‖c q r m‖ ≤ x^E :=
    (hc q hQa r hRa m hMa).trans (Real.one_le_rpow hx₁ hE)
  have h3 := hTail hx₁ s Qbox Rbox Mbox ψ N D c hCount hMod hCe
    (fun i => ⟨hN₀ i,hCard i⟩) hneg hD hψ hdecay
  simpa only [J, mul_one] using
    actualMarkedTypeIIIWeightedSum_le_of_completed s Qbox Rbox Mbox ψ N L D c h3 h1 h2
end
theorem actualMarkedTypeIIIWeightedSum_scale_signed
    (s : ℕ) (Q R M : Finset ℕ) (D : Fin 3 → Finset ℕ)
    (f : Fin 3 → ℕ → ℂ) (c : ℕ → ℕ → ℕ → ℂ) (V : ℝ) (hV : 0 < V) :
    actualMarkedTypeIIIWeightedSum s Q R M D f c =
      (V : ℂ)*actualMarkedTypeIIIWeightedSum s Q R M D f
        (fun q r m => c q r m/(V : ℂ)) := by
  have hV' : (V : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
  simp only [actualMarkedTypeIIIWeightedSum, mul_sum]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro m hm
  field_simp [hV'] <;> ring
end H1Tail.TypeIII
end
end
/- H1BTypeIIISmoothWeightedLogSaving -/
section
noncomputable section
open Finset Filter
open scoped BigOperators SchwartzMap FourierTransform Topology
namespace H1Tail.TypeIII
private theorem smoothWeighted_rpow_nat {x a : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x^a)^n = x^(a*(n : ℝ)) := by
  rw [Real.rpow_mul hx,Real.rpow_natCast]
private theorem smoothWeighted_logPow_le_rpow {a : ℝ} (ha : 0 < a) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 1 ≤ x →
      (1+Real.log x)^J ≤ C*x^a := by
  obtain ⟨C,hC,hp⟩ := powerSaving_absorbs_logLoss ha 0 J
  refine ⟨C,hC,?_⟩
  intro x hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have he : x^(1-a)*x^a = x := by rw [← Real.rpow_add hx₀,sub_add_cancel,Real.rpow_one]
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hx₀ (1-a))).mp
  calc
    _ = x^(1-a)*(1+Real.log x)^J := mul_comm _ _
    _ ≤ C*x := by simpa only [pow_zero,div_one] using hp hx
    _ = C*(x^(1-a)*x^a) := congrArg (C * ·) he.symm
    _ = x^(1-a)*(C*x^a) := mul_left_comm _ _ _
    _ = _ := mul_comm _ _
theorem actualSmoothWeighted_coprime_power
    {x K κ t d ε η R M s : ℝ} (hx : 1 ≤ x) (hK : 0 ≤ K)
    (ht : (1 : ℝ)/3 ≤ t) (hd : d ≤ (2-4*t)/3-κ)
    (hε : ε ≤ κ/100) (hη : η ≤ κ/1000)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hs : 1 ≤ s)
    (hRs : R*s ≤ K*x^d) (hMhi : M ≤ K*x^(κ+ε)) :
    128*(4*K*x^η)^3*(R/2)^4*M*s^3 ≤
      512*K^8*x^(8/9-(2987/1000)*κ) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hs₀ : 0 ≤ s := zero_le_one.trans hs
  have hRsPow : R^4*s^3 ≤ K^4*x^(d*4) := by
    calc
      _ ≤ (R*s)^4 := by
        rw [mul_pow,show s^4 = s^3*s by ring]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (pow_nonneg hs₀ 3) hs)
          (pow_nonneg hR 4)
      _ ≤ (K*x^d)^4 := pow_le_pow_left₀ (mul_nonneg hR hs₀) hRs 4
      _ = _ := by rw [mul_pow,smoothWeighted_rpow_nat hx₀.le] <;> norm_num
  have hηPow : (x^η)^3 = x^(η*3) := by
    simpa only [Nat.cast_ofNat] using smoothWeighted_rpow_nat (a := η) hx₀.le 3
  have hExp : η*3+d*4+(κ+ε) ≤ 8/9-(2987/1000)*κ := by
    linarith only [ht,hd,hε,hη]
  calc
    _ = (512*K^3*(x^η)^3)*((R^4*s^3)*M) := by ring
    _ ≤ (512*K^3*(x^η)^3)*((K^4*x^(d*4))*(K*x^(κ+ε))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hRsPow hMhi hM (by positivity)) (by positivity)
    _ = 512*K^8*(x^(η*3)*x^(d*4)*x^(κ+ε)) := by rw [hηPow]; ring
    _ = 512*K^8*x^(η*3+d*4+(κ+ε)) := by rw [← Real.rpow_add hx₀,← Real.rpow_add hx₀]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hExp) (by positivity)
set_option maxHeartbeats 3000000 in
theorem actualSmoothWeighted_threeTerms_power
    {x K κ t d ε η R M s P Sem V Ccon Ctail CS CV G0 : ℝ}
    (hx : 1 ≤ x) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hκmax : κ ≤ 1/1000)
    (ht : (1 : ℝ)/3 ≤ t) (hd : d ≤ (2-4*t)/3-κ)
    (hε : ε ≤ κ/100) (hη : η ≤ κ/1000)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hs : 1 ≤ s)
    (hRs : R*s ≤ K*x^d) (hMhi : M ≤ K*x^(κ+ε))
    (hP₀ : 0 ≤ P) (hP : P ≤ K*x)
    (hSem₀ : 0 ≤ Sem) (hV₀ : 0 ≤ V) (hCV : 0 ≤ CV)
    (hV : V ≤ CV*x^(κ/16))
    (hCcon : 0 ≤ Ccon) (hCtail : 0 ≤ Ctail) (hCS : 0 ≤ CS) (hG0 : 0 ≤ G0)
    (F JS JF : ℕ)
    (hS : s ≤ (1+Real.log x)^F) (hSem : Sem ≤ CS*(1+Real.log x)^JS) :
    let J := 1+Real.log x
    let Γ := G0*J^JF
    let L := F*7+JS+254
    V*Γ^3*(Ccon*x^(-κ/8)*P*s^7*Sem*J^254 +
      128*(4*K*x^η)^3*(R/2)^4*M*s^3 + Ctail*x^(-1 : ℝ)) ≤
      (CV*G0^3*(Ccon*K*CS+512*K^8+Ctail))*
        (x^(1-κ/16)*J^(JF*3+L)) := by
  let J := 1+Real.log x
  let Γ := G0*J^JF
  let L := F*7+JS+254
  let Z := x^(1-κ/8)*J^L
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hJ : 1 ≤ J := by dsimp only [J]; linarith [Real.log_nonneg hx]
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  have hJpow : 1 ≤ J^L := by
    simpa only [pow_zero] using pow_le_pow_right₀ hJ (Nat.zero_le L)
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hxZ : x^(1-κ/8) ≤ Z := by
    exact le_mul_of_one_le_right (by positivity) hJpow
  have hS7 : s^7 ≤ J^(F*7) := calc
    _ ≤ (J^F)^7 := pow_le_pow_left₀ (zero_le_one.trans hs) hS 7
    _ = _ := by rw [pow_mul]
  have hXcon : x^(-κ/8)*x = x^(1-κ/8) := by
    calc
      _ = x^(-κ/8)*x^(1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx₀]; congr 1; ring
  have hJcon : J^(F*7)*J^JS*J^254 = J^L := by
    dsimp only [L]
    rw [pow_add J (F*7+JS) 254,pow_add J (F*7) JS]
  have hcon :
      Ccon*x^(-κ/8)*P*s^7*Sem*J^254 ≤ Ccon*K*CS*Z := by
    have hnormalize (a b c d e f g h : ℝ) :
        a*b*(c*d)*e*(f*g)*h = (a*c*f)*((b*d)*(e*g*h)) := by ring
    calc
      _ ≤ Ccon*x^(-κ/8)*(K*x)*J^(F*7)*(CS*J^JS)*J^254 := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hJ₀ _)
        refine mul_le_mul ?_ hSem hSem₀ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hP (by positivity)) hS7
          (pow_nonneg (zero_le_one.trans hs) _) (by positivity)
      _ = (Ccon*K*CS)*((x^(-κ/8)*x)*(J^(F*7)*J^JS*J^254)) :=
        hnormalize Ccon (x^(-κ/8)) K x (J^(F*7)) CS (J^JS) (J^254)
      _ = _ := by simp only [hXcon,hJcon,Z]
  have hcop : 128*(4*K*x^η)^3*(R/2)^4*M*s^3 ≤ (512*K^8)*Z := by
    refine (actualSmoothWeighted_coprime_power hx hK ht hd hε hη hR hM hs hRs hMhi).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hκ,hκmax])).trans hxZ
  have htail : Ctail*x^(-1 : ℝ) ≤ Ctail*Z :=
    mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hκmax])).trans hxZ) hCtail
  have hfactor : V*Γ^3 ≤ (CV*G0^3)*(x^(κ/16)*J^(JF*3)) := by
    calc
      _ ≤ (CV*x^(κ/16))*Γ^3 := mul_le_mul_of_nonneg_right hV (by dsimp only [Γ]; positivity)
      _ = _ := by dsimp only [Γ]; rw [mul_pow,pow_mul]; ring
  have hpowers : (x^(κ/16)*J^(JF*3))*Z = x^(1-κ/16)*J^(JF*3+L) := by
    dsimp only [Z]
    calc
      _ = (x^(κ/16)*x^(1-κ/8))*(J^(JF*3)*J^L) := by ring
      _ = x^(κ/16+(1-κ/8))*J^(JF*3+L) := by
        rw [Real.rpow_add hx₀ (κ/16) (1-κ/8),pow_add J (JF*3) L]
      _ = _ := by rw [show κ/16+(1-κ/8) = 1-κ/16 by ring]
  change V*Γ^3*(Ccon*x^(-κ/8)*P*s^7*Sem*J^254 +
      128*(4*K*x^η)^3*(R/2)^4*M*s^3 + Ctail*x^(-1 : ℝ)) ≤ _
  calc
    _ ≤ V*Γ^3*((Ccon*K*CS)*Z+(512*K^8)*Z+Ctail*Z) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hcon hcop) htail)
        (by dsimp only [Γ]; positivity)
    _ = V*Γ^3*((Ccon*K*CS+512*K^8+Ctail)*Z) := by ring
    _ ≤ ((CV*G0^3)*(x^(κ/16)*J^(JF*3)))*((Ccon*K*CS+512*K^8+Ctail)*Z) :=
      mul_le_mul_of_nonneg_right hfactor (by positivity)
    _ = (CV*G0^3*(Ccon*K*CS+512*K^8+Ctail))*((x^(κ/16)*J^(JF*3))*Z) := by ring
    _ = _ := by rw [hpowers]
theorem actualMarkedTypeIIIWeightedSum_scale_long
    (s : ℕ) (Q R M : Finset ℕ) (D : Fin 3 → Finset ℕ)
    (f : Fin 3 → ℕ → ℂ) (c : ℕ → ℕ → ℕ → ℂ) (z : ℂ) :
    actualMarkedTypeIIIWeightedSum s Q R M D (fun i n => z*f i n) c =
      z^3*actualMarkedTypeIIIWeightedSum s Q R M D f c := by
  simp only [actualMarkedTypeIIIWeightedSum,markedThreeAxisBox,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  ring
private theorem smoothWeighted_scaled_apply_norm (f : 𝓢(ℝ, ℂ)) {a : ℝ}
    (ha : 0 ≤ a) (y : ℝ) :
    ‖((a : ℂ) • f) y‖ = a*‖f y‖ := by
  rw [SchwartzMap.smul_apply,smul_eq_mul,norm_mul,Complex.norm_of_nonneg ha]
private theorem smoothWeighted_scaled_fourier_norm (f : 𝓢(ℝ, ℂ)) {a : ℝ}
    (ha : 0 ≤ a) (y : ℝ) :
    ‖(𝓕 ((a : ℂ) • f)) y‖ = a*‖(𝓕 f) y‖ := by
  rw [FourierSMul.fourier_smul,smoothWeighted_scaled_apply_norm _ ha y]
private theorem smoothWeighted_AbelSeminorm_contract (f : 𝓢(ℝ, ℂ)) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    completionAbelSeminorm ((a : ℂ) • f) ≤ completionAbelSeminorm f := by
  have h0 : 0 ≤ SchwartzMap.seminorm ℂ 0 0 f :=
    (norm_nonneg _).trans (SchwartzMap.norm_le_seminorm ℂ f 0)
  have h1 : 0 ≤ SchwartzMap.seminorm ℂ 1 1 f := by
    simpa only [abs_zero,pow_one,zero_mul] using SchwartzMap.le_seminorm' ℂ 1 1 f 0
  have hh0 := mul_le_mul_of_nonneg_right ha' h0
  have hh1 := mul_le_mul_of_nonneg_right ha' h1
  simp only [completionAbelSeminorm,SeminormClass.map_smul_eq_mul,
    Complex.norm_of_nonneg ha]
  linarith only [hh0,hh1]
theorem actualSmoothWeighted_fourierSeminorm_contract (ψ : Fin 3 → 𝓢(ℝ, ℂ)) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    actualCompletedFourierSeminorm (fun i => (a : ℂ) • ψ i) ≤
      actualCompletedFourierSeminorm ψ := by
  have h (i : Fin 3) :
      completionAbelSeminorm (𝓕 ((a : ℂ) • ψ i)) ≤ completionAbelSeminorm (𝓕 (ψ i)) := by
    rw [FourierSMul.fourier_smul]
    exact smoothWeighted_AbelSeminorm_contract _ ha ha'
  have h₀ (i : Fin 3) : 0 ≤ completionAbelSeminorm (𝓕 ((a : ℂ) • ψ i)) :=
    (completionAbelSeminorm_pos _).le
  have h₁ (i : Fin 3) : 0 ≤ completionAbelSeminorm (𝓕 (ψ i)) :=
    (completionAbelSeminorm_pos _).le
  unfold actualCompletedFourierSeminorm
  exact mul_le_mul (h 0) (mul_le_mul (h 1) (h 2) (h₀ 2) (h₁ 1))
    (mul_nonneg (h₀ 1) (h₀ 2)) (h₁ 0)
theorem actualSmoothWeighted_norm_restore
    (s : ℕ) (Q R M : Finset ℕ) (D : Fin 3 → Finset ℕ)
    (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ)
    (c : ℕ → ℕ → ℕ → ℂ) {V Γ : ℝ} (hV : 0 < V) (hΓ : 0 < Γ) :
    let Ψ (i : Fin 3) := ((Γ⁻¹ : ℝ) : ℂ) • ψ i
    let c' (q r m : ℕ) := c q r m/(V : ℂ)
    ‖actualMarkedTypeIIIWeightedSum s Q R M D (fun i n => ψ i ((n : ℝ)/N i)) c‖ =
      (V*Γ^3)*‖actualMarkedTypeIIIWeightedSum s Q R M D (fun i n => Ψ i ((n : ℝ)/N i)) c'‖ := by
  let Ψ (i : Fin 3) := ((Γ⁻¹ : ℝ) : ℂ) • ψ i
  let c' (q r m : ℕ) := c q r m/(V : ℂ)
  have hpoint :
      (fun i (n : ℕ) => ψ i ((n : ℝ)/N i)) =
      fun i (n : ℕ) => (Γ : ℂ)*Ψ i ((n : ℝ)/N i) := by
    funext i n
    have hi : (Γ : ℂ)*((Γ⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul,mul_inv_cancel₀ hΓ.ne',Complex.ofReal_one]
    simp only [Ψ,SchwartzMap.smul_apply,smul_eq_mul,← mul_assoc,hi,one_mul]
  have hsum :
      actualMarkedTypeIIIWeightedSum s Q R M D (fun i n => ψ i ((n : ℝ)/N i)) c' =
      (Γ : ℂ)^3*actualMarkedTypeIIIWeightedSum s Q R M D (fun i n => Ψ i ((n : ℝ)/N i)) c' := by
    rw [hpoint,actualMarkedTypeIIIWeightedSum_scale_long]
  dsimp only
  rw [actualMarkedTypeIIIWeightedSum_scale_signed s Q R M D _ c V hV]
  change ‖(V : ℂ)*actualMarkedTypeIIIWeightedSum s Q R M D
      (fun i n => ψ i ((n : ℝ)/N i)) c'‖ = _
  rw [hsum,norm_mul,norm_mul,norm_pow,Complex.norm_of_nonneg hV.le,
    Complex.norm_of_nonneg hΓ.le,mul_assoc]
section
theorem actualMarkedTypeIIIWeightedSum_dyadic_logSaving (hJoint : CoreData)
    {κ K η E : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) (hK : 2 ≤ K)
    (hη : 0 < η) (hηmax : η ≤ κ/1000) (hE : 0 < E)
    (A F JS JF JD : ℕ) (B : Fin 3 → ℝ) (hB : ∀ i, 0 ≤ B i)
    {CS CF CD CV : ℝ} (hCS : 0 ≤ CS) (hCF : 0 ≤ CF) (hCD : 0 ≤ CD) (hCV : 0 < CV) :
    let j := ⌈(1+10*E)/η⌉₊
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    ∀ {t d εN εM W : ℝ}
      (ht : 1/3 ≤ t) (ht' : t ≤ 2/5) (hd : d ≤ (2-4*t)/3-κ)
      (hεN : εN ≤ κ/100) (hεM₀ : 0 ≤ εM) (hεM : εM ≤ κ/100)
      (Q R M s : ℕ) [NeZero s] (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hM : 1 ≤ M)
      (hQlo : x^t/K ≤ (Q : ℝ)) (hQhi : (Q : ℝ) ≤ K*x^t)
      (hRs : (R : ℝ)*s ≤ K*x^d) (hMhi : (M : ℝ) ≤ K*x^(κ+εM))
      (hS : (s : ℝ) ≤ (1+Real.log x)^F)
      (hWlo : (Q : ℝ)*R*s ≤ W) (hWhi : W ≤ K*((Q : ℝ)*R*s)) (hWE : W ≤ x^E)
      (Qbox Rbox Mbox : Finset ℕ) (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ)
      (D : Fin 3 → Finset ℕ)
      (hN : ∀ i, x^(1-2*t-κ/10-εN)/K ≤ N i)
      (hMass : x/K ≤ (M : ℝ)*N 0*N 1*N 2)
      (hMassHi : N 0*N 1*N 2*(M : ℝ) ≤ K*x)
      (hQbox : Qbox ⊆ actualUpperDyadicNatBox Q) (hRbox : Rbox ⊆ actualUpperDyadicNatBox R)
      (hq : ∀ q ∈ Qbox, q.Prime) (hr : ∀ r ∈ Rbox, Squarefree r)
      (hrs : ∀ r ∈ Rbox, r.Coprime s) (hm : ∀ m ∈ Mbox, 0 < m ∧ m ≤ M)
      (hodd : ∀ q ∈ Qbox, ∀ r ∈ Rbox, Nat.Coprime 2 ((q*r)*s))
      (hqr : ∀ q ∈ Qbox, ∀ r ∈ Rbox, q.Coprime (r*s))
      (hCut : ∀ q ∈ Qbox, ∀ i, originalThreeAxisCutoff x η W N i < q)
      (c : ℕ → ℕ → ℕ → ℂ) {V : ℝ} (hV : 0 < V) (hVhi : V ≤ CV*x^(κ/16))
      (hc : ∀ q ∈ Qbox, ∀ r ∈ Rbox, ∀ m ∈ Mbox, ‖c q r m‖ ≤ V)
      (hCount : (Qbox.card : ℝ)*(Rbox.card : ℝ)*(Mbox.card : ℝ) ≤ x^E)
      (hCard : ∀ i, ((D i).card : ℝ) ≤ x^E)
      (hneg : ∀ i y, y < 0 → ψ i y = 0)
      (hD : ∀ i (n : ℕ), ψ i ((n : ℝ)/N i) ≠ 0 → n ∈ D i)
      (hψ : ∀ i y, ‖ψ i y‖ ≤ B i)
      (hdecay : ∀ i y, ‖(𝓕 (ψ i)) y‖ ≤ (CD*(1+Real.log x)^JD)/(1+|y|)^(j+2))
      (hFourier : ∀ i y, ‖(𝓕 (ψ i)) y‖ ≤ CF*(1+Real.log x)^JF)
      (hSem : actualCompletedFourierSeminorm ψ ≤ CS*(1+Real.log x)^JS),
    ‖actualMarkedTypeIIIWeightedSum s Qbox Rbox Mbox D
      (fun i n => ψ i ((n : ℝ)/N i)) c‖ ≤ C*x/(1+Real.log x)^A := by
  classical
  dsimp only
  obtain ⟨Cdec,hCdec,hLogDec⟩ := smoothWeighted_logPow_le_rpow hE JD
  obtain ⟨xS,_,hSlog⟩ := actualCompletionSquarefull_logCutoff hκ F
  obtain ⟨Ccon,Ctail,hCcon,hCtail,hPower⟩ :=
    actualMarkedTypeIIIWeightedSum_dyadic_power hJoint (A := (1 : ℝ))
      hκ hκmax hK hη hηmax hE.le zero_le_one B (fun _ => CD*Cdec) (fun _ => 1)
      hB (fun _ => mul_nonneg hCD hCdec.le) (fun _ => zero_le_one)
  let L := JF*3+(F*7+JS+254)
  obtain ⟨Cabs,hCabs,hAbs⟩ := powerSaving_absorbs_logLoss
    (show (0 : ℝ) < κ/16 by positivity) A L
  let C0 := CV*(1+CF)^3*(Ccon*K*CS+512*K^8+Ctail)
  have hC0 : 0 < C0 := by dsimp only [C0]; positivity
  refine ⟨C0*Cabs,mul_pos hC0 hCabs,?_⟩
  filter_upwards [eventually_ge_atTop (actualCompletionScaleThreshold κ K),
    eventually_ge_atTop xS] with x hxScale hxS
  intro t d εN εM W ht ht' hd hεN hεM₀ hεM Q R M s _ hQ hR hM
    hQlo hQhi hRs hMhi hS hWlo hWhi hWE Qbox Rbox Mbox ψ N D hN hMass hMassHi
    hQbox hRbox hq hr hrs hm hodd hqr hCut c V hV hVhi hc hCount hCard hneg hD hψ
    hdecay hFourier hSem
  let J := 1+Real.log x
  let Γ := (1+CF)*J^JF
  let Ψ (i : Fin 3) := ((Γ⁻¹ : ℝ) : ℂ) • ψ i
  let c' (q r m : ℕ) := c q r m/(V : ℂ)
  have hx : 1 ≤ x := (actualCompletionScaleThreshold_gt_one κ K).le.trans hxScale
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hJ : 1 ≤ J := by dsimp only [J]; linarith [Real.log_nonneg hx]
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  have hJF : 1 ≤ J^JF := by
    simpa only [pow_zero] using pow_le_pow_right₀ hJ (Nat.zero_le JF)
  have hΓ₁ : 1 ≤ Γ := by
    simpa only [one_mul,Γ] using
      mul_le_mul (show (1 : ℝ) ≤ 1+CF by linarith) hJF zero_le_one (by positivity)
  have hΓ : 0 < Γ := zero_lt_one.trans_le hΓ₁
  have hΓinv : 0 ≤ Γ⁻¹ := inv_nonneg.mpr hΓ.le
  have hΓinv₁ : Γ⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_one hΓ).2 hΓ₁
  have hK₁ : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 2).trans hK
  have hK₀ : 0 < K := zero_lt_one.trans_le hK₁
  have hNP (i : Fin 3) : 0 < N i :=
    (div_pos (Real.rpow_pos_of_pos hx₀ _) hK₀).trans_le (hN i)
  have hSpower : (s : ℝ) ≤ K*x^(κ/1000) :=
    hS.trans ((hSlog hxS).trans (le_mul_of_one_le_left (by positivity) hK₁))
  have hc' (q : ℕ) (hq' : q ∈ Qbox) (r : ℕ) (hr' : r ∈ Rbox)
      (m : ℕ) (hm' : m ∈ Mbox) : ‖c' q r m‖ ≤ 1 := by
    dsimp only [c']
    rw [norm_div,Complex.norm_of_nonneg hV.le,div_le_one hV]
    exact hc q hq' r hr' m hm'
  have hneg' (i : Fin 3) (y : ℝ) (hy : y < 0) : Ψ i y = 0 := by
    simp only [Ψ,SchwartzMap.smul_apply,hneg i y hy,smul_zero]
  have hD' (i : Fin 3) (n : ℕ) (hn : Ψ i ((n : ℝ)/N i) ≠ 0) : n ∈ D i := by
    apply hD i n
    intro h
    exact hn (by simp only [Ψ,SchwartzMap.smul_apply,h,smul_zero])
  have hψ' (i : Fin 3) (y : ℝ) : ‖Ψ i y‖ ≤ B i*x^E := by
    change ‖(((Γ⁻¹ : ℝ) : ℂ) • ψ i) y‖ ≤ _
    rw [smoothWeighted_scaled_apply_norm _ hΓinv]
    calc
      _ ≤ ‖ψ i y‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hΓinv₁ (norm_nonneg (ψ i y))
      _ ≤ B i := hψ i y
      _ ≤ _ := le_mul_of_one_le_right (hB i) (Real.one_le_rpow hx hE.le)
  have hdecay' (i : Fin 3) (y : ℝ) :
      ‖(𝓕 (Ψ i)) y‖ ≤ ((CD*Cdec)*x^E)/(1+|y|)^(⌈(1+10*E)/η⌉₊+2) := by
    change ‖(𝓕 (((Γ⁻¹ : ℝ) : ℂ) • ψ i)) y‖ ≤ _
    rw [smoothWeighted_scaled_fourier_norm _ hΓinv]
    calc
      _ ≤ ‖(𝓕 (ψ i)) y‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hΓinv₁ (norm_nonneg ((𝓕 (ψ i)) y))
      _ ≤ _ := (hdecay i y).trans (by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hLogDec hx) hCD)
  have hFourier' (i : Fin 3) (y : ℝ) : ‖(𝓕 (Ψ i)) y‖ ≤ 1 := by
    change ‖(𝓕 (((Γ⁻¹ : ℝ) : ℂ) • ψ i)) y‖ ≤ _
    rw [smoothWeighted_scaled_fourier_norm _ hΓinv]
    have hF : ‖(𝓕 (ψ i)) y‖ ≤ Γ :=
      (hFourier i y).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    calc
      _ ≤ Γ⁻¹*Γ := mul_le_mul_of_nonneg_left hF hΓinv
      _ = 1 := inv_mul_cancel₀ hΓ.ne'
  have hSem' : actualCompletedFourierSeminorm Ψ ≤ CS*J^JS :=
    (actualSmoothWeighted_fourierSeminorm_contract ψ hΓinv hΓinv₁).trans hSem
  have hSem₀ : 0 ≤ actualCompletedFourierSeminorm Ψ := by
    unfold actualCompletedFourierSeminorm
    exact mul_nonneg (completionAbelSeminorm_pos _).le
      (mul_nonneg (completionAbelSeminorm_pos _).le (completionAbelSeminorm_pos _).le)
  have hraw := hPower hxScale ht ht' hd hεN hεM₀ hεM Q R M s hQ hR hM
    hQlo hQhi hRs hMhi hSpower hWlo hWhi hWE Qbox Rbox Mbox Ψ N D hN hMass
    hQbox hRbox hq hr hrs hm hodd hqr hCut c' hc' hCount hCard hneg' hD' hψ' hdecay' hFourier'
  simp only [one_mul,mul_one] at hraw
  have hM₀ : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have hR₀ : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast NeZero.pos s
  have hP₀ : 0 ≤ N 0*N 1*N 2*(M : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (hNP 0).le (hNP 1).le) (hNP 2).le) hM₀
  have hbudget := actualSmoothWeighted_threeTerms_power hx hK₀.le hκ.le hκmax ht hd
    hεM hηmax hR₀ hM₀ hs₁ hRs hMhi hP₀ hMassHi hSem₀ hV.le hCV.le hVhi
    hCcon.le hCtail.le hCS (show 0 ≤ 1+CF by positivity) F JS JF hS hSem'
  calc
    _ = (V*Γ^3)*‖actualMarkedTypeIIIWeightedSum s Qbox Rbox Mbox D
        (fun i n => Ψ i ((n : ℝ)/N i)) c'‖ :=
      actualSmoothWeighted_norm_restore s Qbox Rbox Mbox D ψ N c hV hΓ
    _ ≤ (V*Γ^3)*(Ccon*x^(-κ/8)*(N 0*N 1*N 2*(M : ℝ))*(s : ℝ)^7*
          actualCompletedFourierSeminorm Ψ*J^254 +
        128*(4*K*x^η)^3*((R : ℝ)/2)^4*(M : ℝ)*(s : ℝ)^3 + Ctail*x^(-1 : ℝ)) :=
      mul_le_mul_of_nonneg_left hraw (by positivity)
    _ ≤ C0*(x^(1-κ/16)*J^L) := hbudget
    _ ≤ C0*(Cabs*x/J^A) := mul_le_mul_of_nonneg_left (hAbs hx) hC0.le
    _ = _ := by dsimp only [J]; ring
end
theorem actualSmoothWeighted_unshift_log {x C U : ℝ} (hx : 1 < x) (hC : 0 ≤ C) (A : ℕ)
    (hU : U ≤ C*x/(1+Real.log x)^A) : U ≤ C*x/(Real.log x)^A := by
  have hl : 0 < Real.log x := Real.log_pos hx
  have hpow : (Real.log x)^A ≤ (1+Real.log x)^A :=
    pow_le_pow_left₀ hl.le (by linarith) A
  exact hU.trans (div_le_div_of_nonneg_left (mul_nonneg hC (zero_lt_one.trans hx).le)
    (pow_pos hl _) hpow)
theorem actualSmoothWeighted_logDyadic_prime_inputs
    {κ K η : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) (hK : 2 ≤ K)
    (hη : η ≤ κ/1000) (F : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ {t d εN W : ℝ},
      1/3 ≤ t → t ≤ 2/5 → d ≤ (2-4*t)/3-κ → εN ≤ κ/100 →
      ∀ (Q R s : ℕ) [NeZero s], 1 ≤ Q → 1 ≤ R →
      x^t/K ≤ (Q : ℝ) → (Q : ℝ) ≤ K*x^t → (R : ℝ)*s ≤ K*x^d →
      (s : ℝ) ≤ (1+Real.log x)^F →
      (Q : ℝ)*R*s ≤ W → W ≤ K*((Q : ℝ)*R*s) →
      ∀ (Qbox Rbox : Finset ℕ) (N : Fin 3 → ℝ),
      Qbox ⊆ actualUpperDyadicNatBox Q → Rbox ⊆ actualUpperDyadicNatBox R →
      (∀ q ∈ Qbox, q.Prime) →
      (∀ i, x^(1-2*t-κ/10-εN)/K ≤ N i) →
      (∀ q ∈ Qbox, ∀ r ∈ Rbox, q.Coprime (r*s)) ∧
      (∀ q ∈ Qbox, ∀ i, originalThreeAxisCutoff x η W N i < q) := by
  let a : ℝ := 1/30
  let C := 2*K^5
  let x₀ := C^(a⁻¹)
  have ha : 0 < a := by norm_num [a]
  have hK₁ : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 2).trans hK
  have hK₀ : 0 < K := zero_lt_one.trans_le hK₁
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨xS,_,hSlog⟩ := actualCompletionSquarefull_logCutoff hκ F
  filter_upwards [eventually_ge_atTop (2 : ℝ),eventually_ge_atTop x₀,
    eventually_ge_atTop xS] with x hx₂ hxT hxS
  intro t d εN W ht ht' hd hεN Q R s _ hQ hR hQlo hQhi hRs hS hWlo hWhi
    Qbox Rbox N hQbox hRbox hq hN
  have hx : 1 < x := (by norm_num : (1 : ℝ) < 2).trans_le hx₂
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hCx : C ≤ x^a := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hC _) hxT ha.le
    change (C^(a⁻¹))^a ≤ x^a at h
    rw [Real.rpow_inv_rpow hC ha.ne'] at h
    exact h
  have hKx : 2*K^2 ≤ x^a :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK₁ (by decide : (2 : ℕ) ≤ 5))
      (by norm_num : (0 : ℝ) ≤ 2)).trans hCx
  have hqlo (q : ℕ) (hq' : q ∈ Qbox) : x^t/(2*K) ≤ (q : ℝ) := by
    calc
      _ = (x^t/K)/2 := by simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
      _ ≤ (Q : ℝ)/2 := div_le_div_of_nonneg_right hQlo (by norm_num)
      _ ≤ _ := (actualUpperDyadicNatBox_data (hQbox hq')).2.2
  have hsmall {z e : ℝ} (hz : z ≤ K*x^e) (he : a+e < t) : z < x^t/(2*K) := by
    apply (lt_div_iff₀ (by positivity : 0 < 2*K)).2
    calc
      _ ≤ (K*x^e)*(2*K) := mul_le_mul_of_nonneg_right hz (by positivity)
      _ = (2*K^2)*x^e := by ring
      _ ≤ x^a*x^e := mul_le_mul_of_nonneg_right hKx (by positivity)
      _ = x^(a+e) := (Real.rpow_add hx₀ _ _).symm
      _ < x^t := Real.rpow_lt_rpow_of_exponent_lt hx he
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast NeZero.pos s
  have hS' : (s : ℝ) ≤ K*x^(κ/1000) :=
    hS.trans ((hSlog hxS).trans (le_mul_of_one_le_left (by positivity) hK₁))
  have hR' : (R : ℝ) ≤ K*x^d :=
    (le_mul_of_one_le_right (Nat.cast_nonneg R) hs₁).trans hRs
  constructor
  · intro q hq' r hr
    have hr₀ := (actualUpperDyadicNatBox_data (hRbox hr)).1
    have hrx : (r : ℝ) ≤ K*x^d :=
      (Nat.cast_le.mpr (actualUpperDyadicNatBox_data (hRbox hr)).2.1).trans hR'
    have hrq : r < q := Nat.cast_lt.mp ((hsmall hrx (by dsimp [a]; linarith)).trans_le (hqlo q hq'))
    have hsq : s < q := Nat.cast_lt.mp ((hsmall hS'
      (by dsimp [a]; linarith)).trans_le (hqlo q hq'))
    exact Nat.coprime_mul_iff_right.mpr
      ⟨(hq q hq').coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr₀ hrq),
        (hq q hq').coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos s) hsq)⟩
  · intro q hq' i
    let ν := 1-2*t-κ/10-εN
    have hNbase : 0 < x^ν/K := div_pos (Real.rpow_pos_of_pos hx₀ _) hK₀
    have hNi : 0 < N i := hNbase.trans_le (hN i)
    have hW₀ : 0 ≤ W := (by positivity : 0 ≤ (Q : ℝ)*R*s).trans hWlo
    have hWup : W ≤ K^3*x^(t+d) := by
      calc
        _ ≤ K*((Q : ℝ)*((R : ℝ)*s)) := by simpa only [mul_assoc] using hWhi
        _ ≤ K*((K*x^t)*(K*x^d)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hQhi hRs (by positivity) (by positivity)) hK₀.le
        _ = _ := by rw [Real.rpow_add hx₀]; ring
    have hCut :
        (originalThreeAxisCutoff x η W N i : ℝ) ≤ K^4*x^(η+(t+d)-ν) := by
      calc
        _ ≤ x^η*W/N i := Nat.floor_le (by positivity)
        _ ≤ x^η*(K^3*x^(t+d))/N i :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hWup (by positivity)) hNi.le
        _ ≤ x^η*(K^3*x^(t+d))/(x^ν/K) :=
          div_le_div_of_nonneg_left (by positivity) hNbase (hN i)
        _ = K^4*((x^η*x^(t+d))/x^ν) := by
          field_simp [hK₀.ne',(Real.rpow_pos_of_pos hx₀ ν).ne'] <;> ring
        _ = _ := by rw [← Real.rpow_add hx₀,← Real.rpow_sub hx₀]
    have hExp : a+(η+(t+d)-ν) < t := by dsimp only [a,ν]; linarith
    have hCut' : (originalThreeAxisCutoff x η W N i : ℝ) < x^t/(2*K) := by
      apply (lt_div_iff₀ (by positivity : 0 < 2*K)).2
      calc
        _ ≤ (K^4*x^(η+(t+d)-ν))*(2*K) := mul_le_mul_of_nonneg_right hCut (by positivity)
        _ = C*x^(η+(t+d)-ν) := by dsimp only [C]; ring
        _ ≤ x^a*x^(η+(t+d)-ν) := mul_le_mul_of_nonneg_right hCx (by positivity)
        _ = x^(a+(η+(t+d)-ν)) := (Real.rpow_add hx₀ _ _).symm
        _ < x^t := Real.rpow_lt_rpow_of_exponent_lt hx hExp
    exact Nat.cast_lt.mp (hCut'.trans_le (hqlo q hq'))
end H1Tail.TypeIII
end
end
/- H1BTypeIIISquarefullTail -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
private theorem squarefull_exponent_split {a : ℕ} (ha : 2 ≤ a) :
    2*((a-3*(a%2))/2)+3*(a%2) = a := by
  have h : a%2 = 0 ∨ a%2 = 1 := by omega
  rcases h with h | h
  · simp only [h, mul_zero, tsub_zero, add_zero]
    omega
  · simp only [h, mul_one]
    have h' : (a-3)%2 = 0 := by omega
    omega
theorem squarefull_exists_square_mul_cube {n : ℕ} (hn : 0 < n)
    (h : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) :
    ∃ b c : ℕ, 0 < b ∧ 0 < c ∧ n = b^2*c^3 := by
  classical
  let A (p : ℕ) := (n.factorization p-3*(n.factorization p%2))/2
  let B (p : ℕ) := n.factorization p%2
  let b := ∏ p ∈ n.primeFactors, p^(A p)
  let c := ∏ p ∈ n.primeFactors, p^(B p)
  have hb : 0 < b :=
    prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hc : 0 < c :=
    prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  refine ⟨b,c,hb,hc,?_⟩
  calc
    _ = ∏ p ∈ n.primeFactors, p^(n.factorization p) := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self hn.ne').symm
    _ = ∏ p ∈ n.primeFactors, (p^(A p))^2*(p^(B p))^3 := by
      apply prod_congr rfl
      intro p hp
      rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm (A p), mul_comm (B p)]
      exact congrArg (p ^ ·) (squarefull_exponent_split (h p hp)).symm
    _ = _ := by rw [prod_mul_distrib, ← prod_pow, ← prod_pow] <;> rfl
theorem squarefull_reciprocal_tail_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) {Y : ℝ}, 1 ≤ Y →
      (∀ n ∈ S, Y < (n : ℝ) ∧ ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) →
      (∑ n ∈ S, (n : ℝ)⁻¹) ≤ C*Y^(-1/4 : ℝ) := by
  classical
  let A (n : ℕ) := (n : ℝ)^(-3/2 : ℝ)
  let B (n : ℕ) := (n : ℝ)^(-9/4 : ℝ)
  have ha : Summable A := Real.summable_nat_rpow.mpr (by norm_num)
  have hb : Summable B := Real.summable_nat_rpow.mpr (by norm_num)
  have hA (n : ℕ) : 0 ≤ A n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hB (n : ℕ) : 0 ≤ B n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let KA := 1+∑' n, A n
  let KB := 1+∑' n, B n
  have hsumA : 0 ≤ ∑' n, A n := by
    simpa only [sum_empty] using ha.sum_le_tsum (∅ : Finset ℕ) (fun n _ => hA n)
  have hsumB : 0 ≤ ∑' n, B n := by
    simpa only [sum_empty] using hb.sum_le_tsum (∅ : Finset ℕ) (fun n _ => hB n)
  have hKA : 0 < KA := add_pos_of_pos_of_nonneg zero_lt_one hsumA
  have hKB : 0 < KB := add_pos_of_pos_of_nonneg zero_lt_one hsumB
  refine ⟨KA*KB, mul_pos hKA hKB, ?_⟩
  intro S Y hY hS
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hex (i : ↥S) : ∃ b c : ℕ, 0 < b ∧ 0 < c ∧ i.val = b^2*c^3 :=
    squarefull_exists_square_mul_cube (Nat.cast_pos.mp (hY₀.trans (hS i.val i.property).1))
      (hS i.val i.property).2
  choose b c hbp hcp heq using hex
  let e : ↥S ↪ (ℕ × ℕ) :=
    ⟨fun n => (b n,c n), fun n m h => Subtype.ext (by
      have hbn : b n = b m := congrArg Prod.fst h
      have hcn : c n = c m := congrArg Prod.snd h
      calc
        n.val = (b n)^2*(c n)^3 := heq n
        _ = (b m)^2*(c m)^3 := by rw [hbn, hcn]
        _ = m.val := (heq m).symm)⟩
  let V := (univ : Finset ↥S).map e
  let B₁ := V.image Prod.fst
  let B₂ := V.image Prod.snd
  have hProd : V ⊆ B₁ ×ˢ B₂ := fun v hv =>
    mem_product.mpr ⟨mem_image_of_mem _ hv, mem_image_of_mem _ hv⟩
  have hpoint (n : ↥S) : (n.val : ℝ)⁻¹ ≤ Y^(-1/4 : ℝ)*(A (b n)*B (c n)) := by
    have hnv : Y < (n.val : ℝ) := (hS n.val n.property).1
    have hn₀ : 0 < (n.val : ℝ) := hY₀.trans hnv
    have hnCast : (n.val : ℝ) = (b n : ℝ)^2*(c n : ℝ)^3 := by exact_mod_cast (heq n)
    have h1 : (n.val : ℝ)^(-1/4 : ℝ) ≤ Y^(-1/4 : ℝ) := by
      rw [show (-1/4 : ℝ) = -(1/4 : ℝ) by norm_num, Real.rpow_neg hn₀.le, Real.rpow_neg hY₀.le]
      simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hY₀ _)
        (Real.rpow_le_rpow hY₀.le hnv.le (by norm_num : (0 : ℝ) ≤ 1/4))
    have h2 : (n.val : ℝ)^(-3/4 : ℝ) = A (b n)*B (c n) := by
      rw [hnCast, Real.mul_rpow (by positivity) (by positivity)]
      dsimp only [A, B]
      have hb' : (((b n : ℝ)^2)^(-3/4 : ℝ)) = (b n : ℝ)^(-3/2 : ℝ) := by
        rw [← Real.rpow_natCast (b n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg (b n))]
        norm_num
      have hc' : (((c n : ℝ)^3)^(-3/4 : ℝ)) = (c n : ℝ)^(-9/4 : ℝ) := by
        rw [← Real.rpow_natCast (c n : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg (c n))]
        norm_num
      rw [hb', hc']
    calc
      _ = (n.val : ℝ)^(-1/4 : ℝ)*(n.val : ℝ)^(-3/4 : ℝ) := by
        rw [← Real.rpow_add hn₀, show ((-1/4)+(-3/4) : ℝ) = -1 by norm_num,
          Real.rpow_neg hn₀.le, Real.rpow_one]
      _ ≤ _ := by
        rw [← h2]
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn₀.le _)
  have hBound (T : Finset ℕ) : (∑ n ∈ T, A n) ≤ KA :=
    (ha.sum_le_tsum T (fun n _ => hA n)).trans (by dsimp only [KA]; linarith)
  have hBound' (T : Finset ℕ) : (∑ n ∈ T, B n) ≤ KB :=
    (hb.sum_le_tsum T (fun n _ => hB n)).trans (by dsimp only [KB]; linarith)
  calc
    _ = ∑ n : ↥S, (n.val : ℝ)⁻¹ := (Finset.sum_coe_sort S (fun n => (n : ℝ)⁻¹)).symm
    _ ≤ ∑ n : ↥S, Y^(-1/4 : ℝ)*(A (b n)*B (c n)) := sum_le_sum fun n _ => hpoint n
    _ = Y^(-1/4 : ℝ)*(∑ z ∈ V, A z.1*B z.2) := by
      rw [Finset.mul_sum, sum_map]
      rfl
    _ ≤ Y^(-1/4 : ℝ)*(∑ z ∈ B₁ ×ˢ B₂, A z.1*B z.2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hProd
        (fun z _ _ => mul_nonneg (hA _) (hB _))) (Real.rpow_nonneg hY₀.le _)
    _ = Y^(-1/4 : ℝ)*((∑ n ∈ B₁, A n)*(∑ n ∈ B₂, B n)) := by
      rw [sum_product, sum_mul]
      simp_rw [mul_sum]
    _ ≤ Y^(-1/4 : ℝ)*(KA*KB) := mul_le_mul_of_nonneg_left
      (mul_le_mul (hBound B₁) (hBound' B₂) (sum_nonneg fun _ _ => hB _) hKA.le)
      (Real.rpow_nonneg hY₀.le _)
    _ = _ := by ring
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualSquarefullTail -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
theorem dyadicReciprocal_sum_le_two (S : Finset ℕ) {X : ℝ} (hX : 0 < X)
    (hS : ∀ n ∈ S, X < (n : ℝ) ∧ (n : ℝ) ≤ 2*X) :
    (∑ n ∈ S, (n : ℝ)⁻¹) ≤ 2 := by
  have hn (n : ℕ) (hn : n ∈ S) : 0 < n := Nat.cast_pos.mp (hX.trans (hS n hn).1)
  have hmap (n : ℕ) (hm : n ∈ S) : n-1 ∈ range ⌊2*X⌋₊ := by
    have hp := hn n hm
    have ht := Nat.le_floor (hS n hm).2
    exact mem_range.mpr (by omega)
  have hinj : Set.InjOn (fun n : ℕ => n-1) (↑S : Set ℕ) := by
    intro n hn' m hm' h
    have hp := hn n hn'
    have hq := hn m hm'
    change n-1 = m-1 at h
    omega
  have hcard : S.card ≤ ⌊2*X⌋₊ :=
    (card_le_card_of_injOn (fun n : ℕ => n-1) hmap hinj).trans_eq (card_range _)
  have hcard' : (S.card : ℝ) ≤ 2*X :=
    (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
  calc
    _ ≤ ∑ _n ∈ S, X⁻¹ := sum_le_sum fun n hm => by
      simpa only [one_div] using one_div_le_one_div_of_le hX (hS n hm).1.le
    _ = (S.card : ℝ)*X⁻¹ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2*X)*X⁻¹ := mul_le_mul_of_nonneg_right hcard' (inv_nonneg.mpr hX.le)
    _ = 2 := by rw [mul_assoc, mul_inv_cancel₀ hX.ne', mul_one]
theorem squarefullMarkedDyadicReciprocal_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P S : Finset ℕ) (R : ℕ → ℕ → Finset ℕ) {Q X Y : ℝ},
        0 < Q → 0 < X → 1 ≤ Y →
        (∀ q ∈ P, Q < (q : ℝ) ∧ (q : ℝ) ≤ 2*Q) →
        (∀ s ∈ S, Y < (s : ℝ) ∧ ∀ p ∈ s.primeFactors, 2 ≤ s.factorization p) →
        (∀ q ∈ P, ∀ s ∈ S, ∀ r ∈ R q s,
          X < ((r*s : ℕ) : ℝ) ∧ ((r*s : ℕ) : ℝ) ≤ 2*X) →
      (∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ R q s, ((q*r*s : ℕ) : ℝ)⁻¹) ≤
        C*Y^(-1/4 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := squarefull_reciprocal_tail_le
  refine ⟨4*C, by positivity, ?_⟩
  intro P S R Q X Y hQ hX hY hP hS hR
  have hq := dyadicReciprocal_sum_le_two P hQ hP
  have hs := hb S hY hS
  have hterm (q : ℕ) (hq : q ∈ P) (s : ℕ) (hs : s ∈ S) :
      (∑ r ∈ R q s, ((q*r*s : ℕ) : ℝ)⁻¹) ≤ (q : ℝ)⁻¹*((s : ℝ)⁻¹*2) := by
    have hs' : (0 : ℝ) < (s : ℝ) := (zero_lt_one.trans_le hY).trans (hS s hs).1
    have hrr : (∑ r ∈ R q s, (r : ℝ)⁻¹) ≤ 2 := by
      apply dyadicReciprocal_sum_le_two (X := X/(s : ℝ)) _ (div_pos hX hs')
      intro r hr
      obtain ⟨hlo,hhi⟩ := hR q hq s hs r hr
      rw [Nat.cast_mul] at hlo hhi
      refine ⟨(div_lt_iff₀ hs').mpr hlo, ?_⟩
      rw [show 2*(X/(s : ℝ)) = (2*X)/(s : ℝ) by ring]
      exact (le_div_iff₀ hs').mpr hhi
    calc
      _ = (q : ℝ)⁻¹*((s : ℝ)⁻¹*(∑ r ∈ R q s, (r : ℝ)⁻¹)) := by
        simp only [mul_sum]
        apply sum_congr rfl
        intro r _
        simp only [Nat.cast_mul, mul_inv_rev] <;> ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrr (by positivity))
        (by positivity)
  calc
    _ ≤ ∑ q ∈ P, ∑ s ∈ S, (q : ℝ)⁻¹*((s : ℝ)⁻¹*2) :=
      sum_le_sum fun q hq => sum_le_sum fun s hs => hterm q hq s hs
    _ = ∑ q ∈ P, (q : ℝ)⁻¹*((∑ s ∈ S, (s : ℝ)⁻¹)*2) := by simp only [sum_mul, mul_sum]
    _ = (∑ q ∈ P, (q : ℝ)⁻¹)*((∑ s ∈ S, (s : ℝ)⁻¹)*2) := (sum_mul _ _ _).symm
    _ ≤ 2*((C*Y^(-1/4 : ℝ))*2) :=
      mul_le_mul hq (mul_le_mul_of_nonneg_right hs (by norm_num))
        (by positivity) (by norm_num)
    _ = _ := by ring
private def markedShiftedCount (N w : ℕ) : ℕ :=
  ((Ioc 0 N).filter fun n => w ∣ n+2).card
theorem markedShiftedCount_le (N w : ℕ) (hw : 0 < w) :
    (markedShiftedCount N w : ℝ) ≤ ((N+2 : ℕ) : ℝ)*(w : ℝ)⁻¹ := by
  let S := (Ioc 0 N).filter fun n => w ∣ n+2
  let e (n : ℕ) := (n+2)/w-1
  have hpos (n : ℕ) (hn : n ∈ S) : 0 < (n+2)/w := by
    have h := Nat.div_mul_cancel (mem_filter.mp hn).2
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_mul] at h
    omega
  have hmap (n : ℕ) (hn : n ∈ S) : e n ∈ range ((N+2)/w) := by
    have hN : (n+2)/w ≤ (N+2)/w :=
      Nat.div_le_div_right (Nat.add_le_add_right (mem_Ioc.mp (mem_filter.mp hn).1).2 2)
    have hp := hpos n hn
    exact mem_range.mpr (by dsimp only [e]; omega)
  have hinj : Set.InjOn e (↑S : Set ℕ) := by
    intro n hn m hm he
    have hp := hpos n hn
    have hq := hpos m hm
    dsimp only [e] at he
    have h : (n+2)/w = (m+2)/w := by omega
    have h' := congrArg (fun u : ℕ => u*w) h
    rw [Nat.div_mul_cancel (mem_filter.mp hn).2, Nat.div_mul_cancel (mem_filter.mp hm).2] at h'
    exact Nat.add_right_cancel h'
  have hc : markedShiftedCount N w ≤ (N+2)/w :=
    (card_le_card_of_injOn e hmap hinj).trans_eq (card_range _)
  calc
    _ ≤ (((N+2)/w : ℕ) : ℝ) := Nat.cast_le.mpr hc
    _ = (((N+2)/w : ℕ) : ℝ)*(w : ℝ)*(w : ℝ)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ (Nat.cast_pos.mpr hw).ne', mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.div_mul_le_self (N+2) w) (by positivity)
theorem squarefullMarkedDyadicShiftedCount_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (P S : Finset ℕ) (R : ℕ → ℕ → Finset ℕ) {Q X Y : ℝ},
        0 < Q → 0 < X → 1 ≤ Y →
        (∀ q ∈ P, Q < (q : ℝ) ∧ (q : ℝ) ≤ 2*Q) →
        (∀ s ∈ S, Y < (s : ℝ) ∧ ∀ p ∈ s.primeFactors, 2 ≤ s.factorization p) →
        (∀ q ∈ P, ∀ s ∈ S, ∀ r ∈ R q s,
          X < ((r*s : ℕ) : ℝ) ∧ ((r*s : ℕ) : ℝ) ≤ 2*X) →
      (∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ R q s, (markedShiftedCount N (q*r*s) : ℝ)) ≤
        C*((N+2 : ℕ) : ℝ)*Y^(-1/4 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := squarefullMarkedDyadicReciprocal_le
  refine ⟨C, hC, ?_⟩
  intro N P S R Q X Y hQ hX hY hP hS hR
  calc
    _ ≤ ∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ R q s, ((N+2 : ℕ) : ℝ)*((q*r*s : ℕ) : ℝ)⁻¹ := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro s hs
      apply sum_le_sum
      intro r hr
      have hq₀ : 0 < q := Nat.cast_pos.mp (hQ.trans (hP q hq).1)
      have hrs₀ : 0 < r*s := Nat.cast_pos.mp (hX.trans (hR q hq s hs r hr).1)
      exact markedShiftedCount_le N (q*r*s) (by rw [Nat.mul_assoc]; exact Nat.mul_pos hq₀ hrs₀)
    _ = ((N+2 : ℕ) : ℝ)*(∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ R q s, ((q*r*s : ℕ) : ℝ)⁻¹) := by
      simp only [mul_sum]
    _ ≤ ((N+2 : ℕ) : ℝ)*(C*Y^(-1/4 : ℝ)) :=
      mul_le_mul_of_nonneg_left (hb P S R hQ hX hY hP hS hR) (by positivity)
    _ = _ := by ring
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualSquarefullWeights -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
private def markedSquarefullRow (P S : Finset ℕ) (R : ℕ → ℕ → Finset ℕ) (n : ℕ) : ℕ :=
  ∑ q ∈ P, ∑ s ∈ S, ((R q s).filter fun r => q*r*s ∣ n+2).card
private theorem shifted_factor_mem_divisors {n q r s : ℕ} (h : q*r*s ∣ n+2) :
    q ∈ (n+2).divisors ∧ r ∈ (n+2).divisors ∧ s ∈ (n+2).divisors := by
  obtain ⟨d, hd⟩ := h
  have hn : n+2 ≠ 0 := by omega
  refine ⟨Nat.mem_divisors.mpr ⟨⟨r*s*d, ?_⟩, hn⟩,
    Nat.mem_divisors.mpr ⟨⟨q*s*d, ?_⟩, hn⟩, Nat.mem_divisors.mpr ⟨⟨q*r*d, ?_⟩, hn⟩⟩ <;>
    rw [hd] <;> ring
theorem markedSquarefullRow_le_divisorCube
    (P S : Finset ℕ) (R : ℕ → ℕ → Finset ℕ) (n : ℕ) :
    markedSquarefullRow P S R n ≤ ((n+2).divisors.card)^3 := by
  classical
  let D := (n+2).divisors
  let d := D.card
  let J (q s : ℕ) := (R q s).filter fun r => q*r*s ∣ n+2
  have hJ (q s : ℕ) : J q s ⊆ D := fun r hr =>
    (shifted_factor_mem_divisors (mem_filter.mp hr).2).2.1
  have hzero (q s : ℕ) (h : q ∉ D ∨ s ∉ D) : (J q s).card = 0 := by
    have hempty : J q s = ∅ := by
      ext r
      constructor
      · intro hr
        obtain ⟨hq, _, hs⟩ := shifted_factor_mem_divisors (mem_filter.mp hr).2
        exact False.elim (h.elim (fun hnq => hnq hq) (fun hns => hns hs))
      · intro hr
        simp at hr
    rw [hempty, card_empty]
  have hq (q : ℕ) :
      (∑ s ∈ S, (J q s).card) ≤ (if q ∈ D then d*d else 0) := by
    by_cases h : q ∈ D
    · rw [if_pos h]
      calc
        _ ≤ ∑ s ∈ S, (if s ∈ D then d else 0) := by
          apply sum_le_sum
          intro s _
          by_cases hs : s ∈ D
          · simpa only [if_pos hs] using card_le_card (hJ q s)
          · rw [if_neg hs, hzero q s (Or.inr hs)]
        _ = (S.filter (fun s => s ∈ D)).card*d := by
          rw [← sum_filter, sum_const, nsmul_eq_mul] <;> simp
        _ ≤ d*d := Nat.mul_le_mul_right d
          (card_le_card (fun _ hs => (mem_filter.mp hs).2))
    · rw [if_neg h]
      exact (sum_eq_zero fun s _ => hzero q s (Or.inl h)).le
  change (∑ q ∈ P, ∑ s ∈ S, (J q s).card) ≤ d^3
  calc
    _ ≤ ∑ q ∈ P, (if q ∈ D then d*d else 0) := sum_le_sum (fun q _ => hq q)
    _ = (P.filter (fun q => q ∈ D)).card*(d*d) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul] <;> simp
    _ ≤ d*(d*d) := Nat.mul_le_mul_right _ (card_le_card (fun _ hq => (mem_filter.mp hq).2))
    _ = _ := by ring
theorem markedSquarefullRow_sum_eq
    (N : ℕ) (P S : Finset ℕ) (R : ℕ → ℕ → Finset ℕ) :
    (∑ n ∈ Ioc 0 N, markedSquarefullRow P S R n) =
      ∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ R q s, markedShiftedCount N (q*r*s) := by
  let G (n q s r : ℕ) := if q*r*s ∣ n+2 then (1 : ℕ) else 0
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ R q s, G n q s r := by
      simp only [markedSquarefullRow, G, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_id]
    _ = ∑ q ∈ P, ∑ n ∈ Ioc 0 N, ∑ s ∈ S, ∑ r ∈ R q s, G n q s r := sum_comm
    _ = ∑ q ∈ P, ∑ s ∈ S, ∑ n ∈ Ioc 0 N, ∑ r ∈ R q s, G n q s r :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ R q s, ∑ n ∈ Ioc 0 N, G n q s r :=
      sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_comm))
    _ = _ := by
      simp only [markedShiftedCount, G, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_id]
theorem squarefullMarkedDyadic_shiftedWeight_sq_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N a b : ℕ) (P S : Finset ℕ) (R : ℕ → ℕ → Finset ℕ) {Q X Y : ℝ},
        0 < Q → 0 < X → 1 ≤ Y →
        (∀ q ∈ P, Q < (q : ℝ) ∧ (q : ℝ) ≤ 2*Q) →
        (∀ s ∈ S, Y < (s : ℝ) ∧ ∀ p ∈ s.primeFactors, 2 ≤ s.factorization p) →
        (∀ q ∈ P, ∀ s ∈ S, ∀ r ∈ R q s,
          X < ((r*s : ℕ) : ℝ) ∧ ((r*s : ℕ) : ℝ) ≤ 2*X) →
        ∀ (V : ℝ), 0 ≤ V → ∀ W : ℕ → ℕ → ℕ → ℕ → ℂ,
        (∀ n ∈ Ioc 0 N, ∀ q ∈ P, ∀ s ∈ S, ∀ r ∈ R q s, q*r*s ∣ n+2 →
          ‖W n q s r‖ ≤ V*(n.divisors.card : ℝ)^a*((n+2).divisors.card : ℝ)^b) →
      let K := max (2^(4*a)-1) (2^(4*(b+3))-1)
      ‖∑ n ∈ Ioc 0 N, ∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ (R q s).filter (fun r => q*r*s ∣ n+2),
          W n q s r‖^2 ≤
        C*V^2*((N : ℝ)+2)^2*(1+Real.log ((N : ℝ)+2))^K*Y^(-1/4 : ℝ) := by
  classical
  obtain ⟨C, hC, hcount⟩ := squarefullMarkedDyadicShiftedCount_le
  refine ⟨C, hC, ?_⟩
  intro N a b P S R Q X Y hQ hX hY hP hS hR V hV W hW
  let E := (Ioc 0 N).filter fun n => 0 < markedSquarefullRow P S R n
  let G (n : ℕ) := ∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ (R q s).filter (fun r => q*r*s ∣ n+2), W n q s r
  let A (n : ℕ) := V*(n.divisors.card : ℝ)^a*((n+2).divisors.card : ℝ)^b
  let F (n : ℕ) := (n.divisors.card : ℝ)^a*((n+2).divisors.card : ℝ)^(b+3)
  let K := max (2^(4*a)-1) (2^(4*(b+3))-1)
  let L := 1+Real.log ((N : ℝ)+2)
  have hL : 0 ≤ L := by
    dsimp only [L]
    linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N] : (1 : ℝ) ≤ (N : ℝ)+2)]
  have hrow (n : ℕ) (hn : n ∈ Ioc 0 N) : ‖G n‖ ≤ A n*(markedSquarefullRow P S R n : ℝ) := by
    calc
      _ ≤ ∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ (R q s).filter (fun r => q*r*s ∣ n+2), ‖W n q s r‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _))
      _ ≤ ∑ q ∈ P, ∑ s ∈ S, ∑ _r ∈ (R q s).filter (fun r => q*r*s ∣ n+2), A n := by
        apply sum_le_sum
        intro q hq
        apply sum_le_sum
        intro s hs
        exact sum_le_sum fun r hr => hW n hn q hq s hs r (mem_filter.mp hr).1 (mem_filter.mp hr).2
      _ = _ := by
        simp only [markedSquarefullRow, Nat.cast_sum, sum_const, nsmul_eq_mul, mul_sum]
        exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => mul_comm _ _))
  have hpoint (n : ℕ) (hn : n ∈ Ioc 0 N) : ‖G n‖ ≤ V*F n := by
    have hb : (markedSquarefullRow P S R n : ℝ) ≤ ((n+2).divisors.card : ℝ)^3 := by
      exact_mod_cast markedSquarefullRow_le_divisorCube P S R n
    calc
      _ ≤ _ := hrow n hn
      _ ≤ A n*((n+2).divisors.card : ℝ)^3 :=
        mul_le_mul_of_nonneg_left hb (by dsimp only [A]; positivity)
      _ = _ := by simp only [A, F, pow_add]; ring
  have hE : E ⊆ Ioc 0 N := filter_subset _ _
  have hzero (n : ℕ) (hn : n ∈ Ioc 0 N) (hnot : n ∉ E) : G n = 0 := by
    have h : markedSquarefullRow P S R n = 0 := Nat.eq_zero_of_not_pos
      (fun hp => hnot (mem_filter.mpr ⟨hn,hp⟩))
    have h₀ := hrow n hn
    rw [h, Nat.cast_zero, mul_zero] at h₀
    exact norm_eq_zero.mp (le_antisymm h₀ (norm_nonneg _))
  have hsize : (E.card : ℝ) ≤ C*((N : ℝ)+2)*Y^(-1/4 : ℝ) := by
    have hcard : E.card ≤ ∑ n ∈ Ioc 0 N, markedSquarefullRow P S R n := by
      calc
        _ = ∑ _n ∈ E, (1 : ℕ) := by simp
        _ ≤ ∑ n ∈ E, markedSquarefullRow P S R n :=
          sum_le_sum fun _ hn => Nat.succ_le_iff.mpr (mem_filter.mp hn).2
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => Nat.zero_le _)
    rw [markedSquarefullRow_sum_eq] at hcard
    have hcast : (E.card : ℝ) ≤
        ∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ R q s, (markedShiftedCount N (q*r*s) : ℝ) := by
      exact_mod_cast hcard
    have hcount' := hcount N P S R hQ hX hY hP hS hR
    exact hcast.trans (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hcount')
  have hmom := markedDivisorWeights_exceptional_set_sq_le E hE a (b+3)
  change (∑ n ∈ E, F n)^2 ≤ (E.card : ℝ)*((N : ℝ)+2)*L^K at hmom
  have hsum : ‖∑ n ∈ Ioc 0 N, G n‖ ≤ V*(∑ n ∈ E, F n) := by
    rw [← sum_subset hE hzero]
    calc
      _ ≤ ∑ n ∈ E, ‖G n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ E, V*F n := sum_le_sum (fun n hn => hpoint n (hE hn))
      _ = _ := (mul_sum _ _ _).symm
  change ‖∑ n ∈ Ioc 0 N, G n‖^2 ≤ C*V^2*((N : ℝ)+2)^2*L^K*Y^(-1/4 : ℝ)
  calc
    _ ≤ (V*(∑ n ∈ E, F n))^2 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    _ = V^2*(∑ n ∈ E, F n)^2 := by ring
    _ ≤ V^2*((E.card : ℝ)*((N : ℝ)+2)*L^K) := mul_le_mul_of_nonneg_left hmom (sq_nonneg _)
    _ ≤ V^2*((C*((N : ℝ)+2)*Y^(-1/4 : ℝ))*((N : ℝ)+2)*L^K) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsize (by positivity)) (by positivity))
        (sq_nonneg _)
    _ = _ := by ring
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualSquarefullMain -/
section
noncomputable section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Tail.TypeIII
private def markedModuli (P S : Finset ℕ) (R : ℕ → ℕ → Finset ℕ) :
    Finset (ℕ × ℕ × ℕ) :=
  P.biUnion fun q =>
    (S.biUnion fun s => (R q s).image (Prod.mk s)).image (Prod.mk q)
private theorem mem_markedModuli (P S : Finset ℕ) (R : ℕ → ℕ → Finset ℕ)
    (t : ℕ × ℕ × ℕ) :
    t ∈ markedModuli P S R ↔ t.1 ∈ P ∧ t.2.1 ∈ S ∧ t.2.2 ∈ R t.1 t.2.1 := by
  unfold markedModuli
  constructor
  · intro ht
    obtain ⟨q, hq, hq'⟩ := mem_biUnion.mp ht
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hq'
    obtain ⟨s, hs, hs'⟩ := mem_biUnion.mp ha
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hs'
    exact ⟨hq,hs,hr⟩
  · intro ht
    exact mem_biUnion.mpr ⟨t.1,ht.1,mem_image.mpr ⟨t.2,
      mem_biUnion.mpr ⟨t.2.1,ht.2.1,mem_image.mpr ⟨t.2.2,ht.2.2,rfl⟩⟩, rfl⟩⟩
private theorem sum_markedModuli (P S : Finset ℕ) (R : ℕ → ℕ → Finset ℕ)
    (F : ℕ × ℕ × ℕ → ℝ) :
    (∑ t ∈ markedModuli P S R, F t) = ∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ R q s, F (q,s,r) := by
  let J (q : ℕ) := S.biUnion fun s => (R q s).image (Prod.mk s)
  have hJ (q : ℕ) (a : ℕ × ℕ) : a ∈ J q ↔ a.1 ∈ S ∧ a.2 ∈ R q a.1 := by
    constructor
    · intro ha
      obtain ⟨s,hs,hs'⟩ := mem_biUnion.mp ha
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hs'
      exact ⟨hs,hr⟩
    · rintro ⟨hs,hr⟩
      exact mem_biUnion.mpr ⟨a.1,hs,mem_image.mpr ⟨a.2,hr,rfl⟩⟩
  calc
    _ = ∑ q ∈ P, ∑ u ∈ J q, F (q,u) := by
      apply sum_finset_product
      intro t
      rw [mem_markedModuli, hJ]
    _ = _ := by
      apply sum_congr rfl
      intro q _
      exact sum_finset_product (J q) S (R q) (hJ q)
private def markedModulus (t : ℕ × ℕ × ℕ) := t.1*t.2.2*t.2.1
private theorem markedModuli_fiber_card_le (T : Finset (ℕ × ℕ × ℕ))
    {w : ℕ} (hw : w ≠ 0) :
    (T.filter (fun t => markedModulus t = w)).card ≤ w.divisors.card^3 := by
  let D := w.divisors
  have hT : T.filter (fun t => markedModulus t = w) ⊆ D ×ˢ (D ×ˢ D) := by
    intro t ht
    have ht' : t.1*t.2.2*t.2.1 = w := (mem_filter.mp ht).2
    have hq : t.1 ∣ w := ⟨t.2.2*t.2.1, by rw [← ht']; ac_rfl⟩
    have hs : t.2.1 ∣ w := ⟨t.1*t.2.2, by rw [← ht']; ac_rfl⟩
    have hr : t.2.2 ∣ w := ⟨t.1*t.2.1, by rw [← ht']; ac_rfl⟩
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hq,hw⟩, mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hs,hw⟩, Nat.mem_divisors.mpr ⟨hr,hw⟩⟩⟩
  calc
    _ ≤ (D ×ˢ (D ×ˢ D)).card := card_le_card hT
    _ = _ := by simp only [card_product, D]; ring
private theorem markedModuli_divisorHarmonic_le
    (T : Finset (ℕ × ℕ × ℕ)) (c : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hT : ∀ t ∈ T, 0 < markedModulus t ∧ (markedModulus t : ℝ) ≤ B) :
    (∑ t ∈ T, ((markedModulus t).divisors.card : ℝ)^c/(markedModulus t : ℝ)) ≤
      (1+Real.log B)^(2^(c+3)) := by
  classical
  let V := T.image markedModulus
  let p (w : ℕ) := (w.divisors.card : ℝ)^c/(w : ℝ)
  have hV (w : ℕ) (hw : w ∈ V) : 0 < w ∧ (w : ℝ) ≤ B := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
    exact hT t ht
  calc
    _ = ∑ w ∈ V, ∑ t ∈ T.filter (fun t => markedModulus t = w), p w :=
      (sum_fiberwise_of_maps_to' (fun _ ht => mem_image_of_mem markedModulus ht) p).symm
    _ = ∑ w ∈ V, ((T.filter fun t => markedModulus t = w).card : ℝ)*p w := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ V, (w.divisors.card : ℝ)^(c+3)/(w : ℝ) := by
      apply sum_le_sum
      intro w hw
      have hb : ((T.filter fun t => markedModulus t = w).card : ℝ) ≤
          (w.divisors.card : ℝ)^3 := by
        exact_mod_cast markedModuli_fiber_card_le T (hV w hw).1.ne'
      calc
        _ ≤ (w.divisors.card : ℝ)^3*p w := mul_le_mul_of_nonneg_right hb (by dsimp only [p]; positivity)
        _ = _ := by simp only [p, pow_add, div_eq_mul_inv]; ring
    _ ≤ ∑ w ∈ Ioc 0 ⌊B⌋₊, (fouvryTau (2^(c+3)) w : ℝ)/(w : ℝ) := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg
        (fun w hw => mem_Ioc.mpr ⟨(hV w hw).1, Nat.le_floor (hV w hw).2⟩)
        (fun _ _ _ => by positivity))
      apply sum_le_sum
      intro w hw
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [← fouvryTau_two]
      exact_mod_cast fouvryTau_pow_le 2 (c+3) (hV w hw).1.ne'
    _ ≤ _ := sum_fouvryTau_div_le_real _ hB
private theorem markedModuli_totientMass_sq_le
    (T : Finset (ℕ × ℕ × ℕ)) (b : ℕ) {B U : ℝ} (hB : 1 ≤ B) (hU : 0 ≤ U)
    (hT : ∀ t ∈ T, 0 < markedModulus t ∧ (markedModulus t : ℝ) ≤ B)
    (hrecip : (∑ t ∈ T, (markedModulus t : ℝ)⁻¹) ≤ U) :
    (∑ t ∈ T, (((markedModulus t).divisors.card : ℝ)^b)/((markedModulus t).totient : ℝ))^2 ≤
      U*(1+Real.log B)^(2^(2*(b+1)+3)) := by
  let a (t : ℕ × ℕ × ℕ) := Real.sqrt ((markedModulus t : ℝ)⁻¹)
  let d (t : ℕ × ℕ × ℕ) := (((markedModulus t).divisors.card : ℝ)^(b+1))*a t
  have ha (t : ℕ × ℕ × ℕ) : (a t)^2 = (markedModulus t : ℝ)⁻¹ := by
    exact Real.sq_sqrt (by positivity)
  have hd (t : ℕ × ℕ × ℕ) : (d t)^2 =
      (((markedModulus t).divisors.card : ℝ)^(2*(b+1)))/(markedModulus t : ℝ) := by
    dsimp only [d]
    rw [mul_pow, ha, ← pow_mul, Nat.mul_comm (b+1), div_eq_mul_inv]
  have hpoint (t : ℕ × ℕ × ℕ) (ht : t ∈ T) :
      (((markedModulus t).divisors.card : ℝ)^b)/((markedModulus t).totient : ℝ) ≤ a t*d t := by
    let w := markedModulus t
    have hw : 0 < w := (hT t ht).1
    have hdiv : (w.totient : ℝ)⁻¹ ≤ (w.divisors.card : ℝ)/(w : ℝ) := by
      simpa only [fouvryTau_order_one hw.ne', Nat.cast_one, mul_one, fouvryTau_two, one_div] using
        fouvryTau_div_totient_le 1 w
    calc
      _ ≤ (w.divisors.card : ℝ)^b*((w.divisors.card : ℝ)/(w : ℝ)) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (w.divisors.card : ℝ)^(b+1)*(a t)^2 := by
        rw [pow_succ, ha]
        dsimp only [w]
        ring
      _ = _ := by dsimp only [d, w]; ring
  have hS := sum_mul_sq_le_sq_mul_sq T a d
  have hMa : (∑ t ∈ T, (a t)^2) ≤ U := by simpa only [ha] using hrecip
  have hMd : (∑ t ∈ T, (d t)^2) ≤ (1+Real.log B)^(2^(2*(b+1)+3)) := by
    simpa only [hd] using markedModuli_divisorHarmonic_le T (2*(b+1)) hB hT
  calc
    _ ≤ (∑ t ∈ T, a t*d t)^2 := pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity))
      (sum_le_sum hpoint) 2
    _ ≤ (∑ t ∈ T, (a t)^2)*(∑ t ∈ T, (d t)^2) := hS
    _ ≤ _ := mul_le_mul hMa hMd (sum_nonneg (fun _ _ => sq_nonneg _)) hU
theorem squarefullMarkedDyadic_totientMass_sq_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P S : Finset ℕ) (R : ℕ → ℕ → Finset ℕ) (b : ℕ) {Q X Y : ℝ},
        0 < Q → 0 < X → 1 ≤ Y →
        (∀ q ∈ P, Q < (q : ℝ) ∧ (q : ℝ) ≤ 2*Q) →
        (∀ s ∈ S, Y < (s : ℝ) ∧ ∀ p ∈ s.primeFactors, 2 ≤ s.factorization p) →
        (∀ q ∈ P, ∀ s ∈ S, ∀ r ∈ R q s,
          X < ((r*s : ℕ) : ℝ) ∧ ((r*s : ℕ) : ℝ) ≤ 2*X) →
      (∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ R q s,
        ((q*r*s).divisors.card : ℝ)^b/((q*r*s).totient : ℝ))^2 ≤
        C*Y^(-1/4 : ℝ)*(1+Real.log (max 1 (4*Q*X)))^(2^(2*(b+1)+3)) := by
  obtain ⟨C, hC, hrecip⟩ := squarefullMarkedDyadicReciprocal_le
  refine ⟨C, hC, ?_⟩
  intro P S R b Q X Y hQ hX hY hP hS hR
  let T := markedModuli P S R
  let F (t : ℕ × ℕ × ℕ) :=
    ((markedModulus t).divisors.card : ℝ)^b/((markedModulus t).totient : ℝ)
  let B := max 1 (4*Q*X)
  have hT (t : ℕ × ℕ × ℕ) (ht : t ∈ T) : 0 < markedModulus t ∧ (markedModulus t : ℝ) ≤ B := by
    obtain ⟨hp,hs,hr⟩ := (mem_markedModuli P S R t).mp ht
    obtain ⟨hqlo,hqhi⟩ := hP t.1 hp
    obtain ⟨hrlo,hrhi⟩ := hR t.1 hp t.2.1 hs t.2.2 hr
    have hmul : (markedModulus t : ℝ) = (t.1 : ℝ)*((t.2.2*t.2.1 : ℕ) : ℝ) := by
      simp only [markedModulus, Nat.cast_mul, mul_assoc]
    refine ⟨Nat.cast_pos.mp (by rw [hmul]; exact mul_pos (hQ.trans hqlo) (hX.trans hrlo)), ?_⟩
    rw [hmul]
    calc
      _ ≤ (2*Q)*(2*X) := mul_le_mul hqhi hrhi (by positivity) (by positivity)
      _ = 4*Q*X := by ring
      _ ≤ _ := le_max_right _ _
  have hU : (∑ t ∈ T, (markedModulus t : ℝ)⁻¹) ≤ C*Y^(-1/4 : ℝ) := by
    rw [sum_markedModuli P S R (fun t => (markedModulus t : ℝ)⁻¹)]
    exact hrecip P S R hQ hX hY hP hS hR
  change (∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ R q s, F (q,s,r))^2 ≤ _
  rw [← sum_markedModuli P S R F]
  exact markedModuli_totientMass_sq_le T b (show 1 ≤ B from le_max_left _ _)
    (by positivity) hT hU
theorem squarefullMarkedDyadic_coprimeWeight_sq_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N a b : ℕ) (P S : Finset ℕ) (R : ℕ → ℕ → Finset ℕ) {Q X Y : ℝ},
        0 < Q → 0 < X → 1 ≤ Y →
        (∀ q ∈ P, Q < (q : ℝ) ∧ (q : ℝ) ≤ 2*Q) →
        (∀ s ∈ S, Y < (s : ℝ) ∧ ∀ p ∈ s.primeFactors, 2 ≤ s.factorization p) →
        (∀ q ∈ P, ∀ s ∈ S, ∀ r ∈ R q s,
          X < ((r*s : ℕ) : ℝ) ∧ ((r*s : ℕ) : ℝ) ≤ 2*X) →
        ∀ (V : ℝ), 0 ≤ V → ∀ W : ℕ → ℕ → ℕ → ℕ → ℂ,
        (∀ n ∈ Ioc 0 N, ∀ q ∈ P, ∀ s ∈ S, ∀ r ∈ R q s,
          ‖W n q s r‖ ≤ V*(n.divisors.card : ℝ)^a*((q*r*s).divisors.card : ℝ)^b) →
      ‖∑ n ∈ Ioc 0 N, ∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ R q s,
          ((if n.Coprime (q*r*s) then ((q*r*s).totient : ℝ)⁻¹ else 0 : ℝ) : ℂ)*W n q s r‖^2 ≤
        C*V^2*((N : ℝ)+1)^2*(1+Real.log ((N : ℝ)+1))^(2*2^a)*
          (1+Real.log (max 1 (4*Q*X)))^(2^(2*(b+1)+3))*Y^(-1/4 : ℝ) := by
  classical
  obtain ⟨C, hC, hmass⟩ := squarefullMarkedDyadic_totientMass_sq_le
  refine ⟨C, hC, ?_⟩
  intro N a b P S R Q X Y hQ hX hY hP hS hR V hV W hW
  let F (n : ℕ) := (n.divisors.card : ℝ)^a
  let G (q s r : ℕ) := ((q*r*s).divisors.card : ℝ)^b/((q*r*s).totient : ℝ)
  let A (n q s r : ℕ) : ℂ :=
    ((if n.Coprime (q*r*s) then ((q*r*s).totient : ℝ)⁻¹ else 0 : ℝ) : ℂ)*W n q s r
  let Fsum := ∑ n ∈ Ioc 0 N, F n
  let Gsum := ∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ R q s, G q s r
  let B := (N : ℝ)+1
  let K := (1+Real.log B)^(2^a)
  let L := (1+Real.log (max 1 (4*Q*X)))^(2^(2*(b+1)+3))
  have hB : 1 ≤ B := by dsimp only [B]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hpoint (n : ℕ) (hn : n ∈ Ioc 0 N) (q : ℕ) (hq : q ∈ P)
      (s : ℕ) (hs : s ∈ S) (r : ℕ) (hr : r ∈ R q s) :
      ‖A n q s r‖ ≤ V*F n*G q s r := by
    by_cases hc : n.Coprime (q*r*s)
    · have hh : (0 : ℝ) ≤ ((q*r*s).totient : ℝ)⁻¹ := by positivity
      simp only [A, if_pos hc, norm_mul, Complex.norm_of_nonneg hh]
      calc
        _ ≤ ((q*r*s).totient : ℝ)⁻¹*(V*(n.divisors.card : ℝ)^a*((q*r*s).divisors.card : ℝ)^b) :=
          mul_le_mul_of_nonneg_left (hW n hn q hq s hs r hr) hh
        _ = _ := by simp only [F, G, div_eq_mul_inv]; ring
    · simp only [A, if_neg hc, Complex.ofReal_zero, zero_mul, norm_zero]
      dsimp only [F, G]
      positivity
  have hsum : ‖∑ n ∈ Ioc 0 N, ∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ R q s, A n q s r‖ ≤ V*Fsum*Gsum := by
    calc
      _ ≤ ∑ n ∈ Ioc 0 N, ∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ R q s, ‖A n q s r‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
            (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)))
      _ ≤ ∑ n ∈ Ioc 0 N, ∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ R q s, V*F n*G q s r :=
        sum_le_sum fun n hn => sum_le_sum fun q hq =>
          sum_le_sum fun s hs => sum_le_sum fun r hr => hpoint n hn q hq s hs r hr
      _ = ∑ n ∈ Ioc 0 N, V*F n*Gsum := by simp only [Gsum, mul_sum]
      _ = _ := by simp only [Fsum, sum_mul, mul_sum]
  have hFsum : Fsum ≤ B*K := by
    have hsub : Ioc (0 : ℕ) N ⊆ Ioc 0 (N+1) := fun n hn =>
      mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans (Nat.le_succ _)⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by dsimp only [F]; positivity)).trans ?_
    have hN : (1 : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by
      simpa only [B, Nat.cast_add, Nat.cast_one] using hB
    have hm := sum_fouvryTau_pow_le_real (by norm_num : 1 ≤ (2 : ℕ)) a hN
    rw [Nat.floor_natCast] at hm
    calc
      _ ≤ B*(1+Real.log B)^(2^a-1) := by
        simpa only [F, B, Nat.cast_add, Nat.cast_one, fouvryTau_two] using hm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)) (by positivity)
  have hGsum : Gsum^2 ≤ C*Y^(-1/4 : ℝ)*L := hmass P S R b hQ hX hY hP hS hR
  have hFnonneg : 0 ≤ Fsum := sum_nonneg (fun _ _ => by dsimp only [F]; positivity)
  have hKsq : K^2 = (1+Real.log B)^(2*2^a) := by
    dsimp only [K]
    rw [← pow_mul, Nat.mul_comm (2^a)]
  change ‖∑ n ∈ Ioc 0 N, ∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ R q s, A n q s r‖^2 ≤
    C*V^2*B^2*(1+Real.log B)^(2*2^a)*L*Y^(-1/4 : ℝ)
  calc
    _ ≤ (V*Fsum*Gsum)^2 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    _ = V^2*(Fsum^2*Gsum^2) := by ring
    _ ≤ V^2*((B*K)^2*(C*Y^(-1/4 : ℝ)*L)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ hFnonneg hFsum 2) hGsum (sq_nonneg _) (sq_nonneg _))
        (sq_nonneg _)
    _ = _ := by rw [mul_pow, hKsq]; ring
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualSquarefullSplit -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
private def markedSquarefreePart (u : ℕ) : ℕ :=
  (u.factorization.filter (fun p => u.factorization p < 2)).prod (fun p e => p^e)
private def markedSquarefullPart (u : ℕ) : ℕ :=
  (u.factorization.filter (fun p => 2 ≤ u.factorization p)).prod (fun p e => p^e)
private theorem marked_factorization_filter_le (u : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    u.factorization.filter P ≤ u.factorization := by
  apply Finsupp.le_def.mpr
  intro p
  rw [Finsupp.filter_apply]
  split_ifs <;> omega
theorem markedSquarefreePart_factorization (u : ℕ) :
    (markedSquarefreePart u).factorization =
      u.factorization.filter (fun p => u.factorization p < 2) :=
  Nat.factorization_prod_pow_eq_self_of_le_factorization
    (marked_factorization_filter_le u (fun p => u.factorization p < 2))
theorem markedSquarefullPart_factorization (u : ℕ) :
    (markedSquarefullPart u).factorization =
      u.factorization.filter (fun p => 2 ≤ u.factorization p) :=
  Nat.factorization_prod_pow_eq_self_of_le_factorization
    (marked_factorization_filter_le u (fun p => 2 ≤ u.factorization p))
theorem markedSquarefullPart_decomposition {u : ℕ} (hu : 0 < u) :
    let r := markedSquarefreePart u
    let s := markedSquarefullPart u
    0 < r ∧ 0 < s ∧ r*s = u ∧ r.Coprime s ∧ Squarefree r ∧
      ∀ p ∈ s.primeFactors, 2 ≤ s.factorization p := by
  let r := markedSquarefreePart u
  let s := markedSquarefullPart u
  let a := u.factorization.filter (fun p => u.factorization p < 2)
  let b := u.factorization.filter (fun p => 2 ≤ u.factorization p)
  have hra : r.factorization = a := markedSquarefreePart_factorization u
  have hsb : s.factorization = b := markedSquarefullPart_factorization u
  have hrd : r ∣ u := Nat.prod_pow_dvd_of_le_factorization
    (marked_factorization_filter_le u (fun p => u.factorization p < 2))
  have hsd : s ∣ u := Nat.prod_pow_dvd_of_le_factorization
    (marked_factorization_filter_le u (fun p => 2 ≤ u.factorization p))
  have hr : r ≠ 0 := fun h => hu.ne' (zero_dvd_iff.mp (h ▸ hrd))
  have hs : s ≠ 0 := fun h => hu.ne' (zero_dvd_iff.mp (h ▸ hsd))
  have hprod : r*s = u := by
    apply Nat.eq_of_factorization_eq' (Nat.mul_ne_zero hr hs) hu.ne'
    rw [Nat.factorization_mul hr hs, hra, hsb]
    ext p
    simp only [a, b, Finsupp.add_apply, Finsupp.filter_apply]
    by_cases hp : u.factorization p < 2
    · simp only [if_pos hp, if_neg (not_le_of_gt hp), add_zero]
    · simp only [if_neg hp, if_pos (le_of_not_gt hp), zero_add]
  have hcop : r.Coprime s := by
    change r.gcd s = 1
    apply Nat.eq_of_factorization_eq'
      (fun h => hr (Nat.gcd_eq_zero_iff.mp h).1) (by decide)
    rw [Nat.factorization_gcd hr hs, hra, hsb, Nat.factorization_one]
    ext p
    change min (a p) (b p) = (0 : ℕ)
    dsimp only [a, b]
    simp only [Finsupp.filter_apply]
    by_cases hp : u.factorization p < 2
    · rw [if_pos hp, if_neg (not_le_of_gt hp)]
      simp
    · rw [if_neg hp, if_pos (le_of_not_gt hp)]
      simp
  have hrf : Squarefree r := by
    apply Nat.squarefree_of_factorization_le_one hr
    intro p
    rw [hra]
    simp only [a, Finsupp.filter_apply]
    split_ifs <;> omega
  refine ⟨Nat.pos_of_ne_zero hr,Nat.pos_of_ne_zero hs,hprod,hcop,hrf,?_⟩
  intro p hp
  have hp' : p ∈ s.factorization.support := by
    rwa [Nat.support_factorization]
  have hne : s.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp'
  change 2 ≤ s.factorization p
  by_cases h : 2 ≤ u.factorization p
  · simpa only [hsb, b, Finsupp.filter_apply, if_pos h] using h
  · exact (hne (by simp only [hsb, b, Finsupp.filter_apply, if_neg h])).elim
private def markedSquarefreeFibre (R : Finset ℕ) (s : ℕ) : Finset ℕ :=
  (R.filter (fun u => markedSquarefullPart u = s)).image markedSquarefreePart
private def markedSquarefullLabels (P : Finset ℕ) (R : ℕ → Finset ℕ) : Finset ℕ :=
  P.biUnion fun q => (R q).image markedSquarefullPart
theorem markedWeightedSum_squarefull_reindex
    (P : Finset ℕ) (R : ℕ → Finset ℕ) (M : ℕ → ℕ → Finset ℕ)
    (c G : ℕ → ℕ → ℕ → ℂ) (hR : ∀ q ∈ P, ∀ u ∈ R q, 0 < u) :
    (∑ q ∈ P, ∑ u ∈ R q, ∑ m ∈ M q u, c q u m*G q u m) =
      ∑ s ∈ markedSquarefullLabels P R, ∑ q ∈ P, ∑ r ∈ markedSquarefreeFibre (R q) s,
        ∑ m ∈ M q (r*s), c q (r*s) m*G q (r*s) m := by
  classical
  let S := markedSquarefullLabels P R
  let F (q u : ℕ) := ∑ m ∈ M q u, c q u m*G q u m
  have hmap (q : ℕ) (hq : q ∈ P) (u : ℕ) (hu : u ∈ R q) : markedSquarefullPart u ∈ S :=
    mem_biUnion.mpr ⟨q,hq,mem_image_of_mem _ hu⟩
  have hfibre (q : ℕ) (hq : q ∈ P) (s : ℕ) :
      (∑ u ∈ (R q).filter (fun u => markedSquarefullPart u = s), F q u) =
      ∑ r ∈ markedSquarefreeFibre (R q) s, F q (r*s) := by
    let T := (R q).filter (fun u => markedSquarefullPart u = s)
    have hprod (u : ℕ) (hu : u ∈ T) : markedSquarefreePart u*s = u := by
      obtain ⟨_,_,he,_,_,_⟩ := markedSquarefullPart_decomposition (hR q hq u (mem_filter.mp hu).1)
      rw [← (mem_filter.mp hu).2]
      exact he
    calc
      _ = ∑ u ∈ T, F q (markedSquarefreePart u*s) :=
        sum_congr rfl (fun u hu => by rw [hprod u hu])
      _ = _ := by
        symm
        apply sum_image
        intro u hu v hv he
        calc
          u = markedSquarefreePart u*s := (hprod u hu).symm
          _ = markedSquarefreePart v*s := by rw [he]
          _ = v := hprod v hv
  calc
    _ = ∑ q ∈ P, ∑ s ∈ S, ∑ u ∈ (R q).filter (fun u => markedSquarefullPart u = s), F q u :=
      sum_congr rfl (fun q hq => (sum_fiberwise_of_maps_to (hmap q hq) (F q)).symm)
    _ = ∑ q ∈ P, ∑ s ∈ S, ∑ r ∈ markedSquarefreeFibre (R q) s, F q (r*s) :=
      sum_congr rfl (fun q hq => sum_congr rfl (fun s _ => hfibre q hq s))
    _ = _ := sum_comm
theorem markedSquarefreeFibre_data {R : Finset ℕ} (hR : ∀ u ∈ R, 0 < u)
    {r s : ℕ} (h : r ∈ markedSquarefreeFibre R s) :
    r*s ∈ R ∧ 0 < r ∧ 0 < s ∧ r.Coprime s ∧ Squarefree r ∧
      ∀ p ∈ s.primeFactors, 2 ≤ s.factorization p := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  obtain ⟨hr,hs,hprod,hcop,hsf,hfull⟩ := markedSquarefullPart_decomposition (hR u (mem_filter.mp hu).1)
  rw [← (mem_filter.mp hu).2]
  exact ⟨hprod.symm ▸ (mem_filter.mp hu).1,hr,hs,hcop,hsf,hfull⟩
private def markedWeightedSmallSquarefullSum (P : Finset ℕ) (R : ℕ → Finset ℕ)
    (M : ℕ → ℕ → Finset ℕ) (c G : ℕ → ℕ → ℕ → ℂ) (Y : ℝ) : ℂ :=
  ∑ q ∈ P, ∑ u ∈ (R q).filter (fun u => (markedSquarefullPart u : ℝ) ≤ Y),
    ∑ m ∈ M q u, c q u m*G q u m
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualSquarefullOriginalTail -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
private def markedLargeSquarefullCofactors (R : Finset ℕ) (Y : ℝ) : Finset ℕ :=
  R.filter (fun u => Y < (markedSquarefullPart u : ℝ))
theorem markedWeightedSum_squarefull_cutoff_split
    (P : Finset ℕ) (R : ℕ → Finset ℕ) (M : ℕ → ℕ → Finset ℕ)
    (c G : ℕ → ℕ → ℕ → ℂ) (Y : ℝ) :
    (∑ q ∈ P, ∑ u ∈ R q, ∑ m ∈ M q u, c q u m*G q u m) =
      markedWeightedSmallSquarefullSum P R M c G Y +
        ∑ q ∈ P, ∑ u ∈ markedLargeSquarefullCofactors (R q) Y,
          ∑ m ∈ M q u, c q u m*G q u m := by
  classical
  unfold markedWeightedSmallSquarefullSum markedLargeSquarefullCofactors
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  by_cases h : (markedSquarefullPart u : ℝ) ≤ Y
  · simp only [if_pos h, if_neg (not_lt_of_ge h), add_zero]
  · simp only [if_neg h, if_pos (lt_of_not_ge h), zero_add]
theorem markedNestedSum_squarefull_reindex
    (A P : Finset ℕ) (R : ℕ → Finset ℕ) (F : ℕ → ℕ → ℕ → ℂ)
    (hR : ∀ q ∈ P, ∀ u ∈ R q, 0 < u) :
    (∑ n ∈ A, ∑ q ∈ P, ∑ u ∈ R q, F n q u) =
      ∑ n ∈ A, ∑ q ∈ P, ∑ s ∈ markedSquarefullLabels P R,
        ∑ r ∈ markedSquarefreeFibre (R q) s, F n q (r*s) := by
  apply sum_congr rfl
  intro n _
  calc
    _ = ∑ s ∈ markedSquarefullLabels P R, ∑ q ∈ P,
        ∑ r ∈ markedSquarefreeFibre (R q) s, F n q (r*s) := by
      simpa only [sum_singleton, mul_one] using
        markedWeightedSum_squarefull_reindex P R (fun _ _ => {0}) (fun q u _ => F n q u)
          (fun _ _ _ => 1) hR
    _ = _ := sum_comm
private theorem markedLargeSquarefullLabels_data
    (P : Finset ℕ) (R : ℕ → Finset ℕ) {Y : ℝ}
    (hR : ∀ q ∈ P, ∀ u ∈ R q, 0 < u) :
    ∀ s ∈ markedSquarefullLabels P (fun q => markedLargeSquarefullCofactors (R q) Y),
      Y < (s : ℝ) ∧ ∀ p ∈ s.primeFactors, 2 ≤ s.factorization p := by
  intro s hs
  obtain ⟨q,hq,hs'⟩ := mem_biUnion.mp hs
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hs'
  obtain ⟨hu',huY⟩ := mem_filter.mp hu
  obtain ⟨_,_,_,_,_,hfull⟩ := markedSquarefullPart_decomposition (hR q hq u hu')
  exact ⟨huY,hfull⟩
theorem markedOriginalLargeSquarefull_shiftedWeight_sq_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N a b : ℕ) (P : Finset ℕ) (R : ℕ → Finset ℕ) {Q X Y : ℝ},
        0 < Q → 0 < X → 1 ≤ Y →
        (∀ q ∈ P, Q < (q : ℝ) ∧ (q : ℝ) ≤ 2*Q) →
        (∀ q ∈ P, ∀ u ∈ R q, X < (u : ℝ) ∧ (u : ℝ) ≤ 2*X) →
        ∀ (V : ℝ), 0 ≤ V → ∀ W : ℕ → ℕ → ℕ → ℂ,
        (∀ n ∈ Ioc 0 N, ∀ q ∈ P, ∀ u ∈ R q, q*u ∣ n+2 →
          ‖W n q u‖ ≤ V*(n.divisors.card : ℝ)^a*((n+2).divisors.card : ℝ)^b) →
      let K := max (2^(4*a)-1) (2^(4*(b+3))-1)
      ‖∑ n ∈ Ioc 0 N, ∑ q ∈ P, ∑ u ∈ markedLargeSquarefullCofactors (R q) Y,
          if q*u ∣ n+2 then W n q u else 0‖^2 ≤
        C*V^2*((N : ℝ)+2)^2*(1+Real.log ((N : ℝ)+2))^K*Y^(-1/4 : ℝ) := by
  classical
  obtain ⟨C,hC,hb⟩ := squarefullMarkedDyadic_shiftedWeight_sq_le
  refine ⟨C,hC,?_⟩
  intro N a b P R Q X Y hQ hX hY hP hR V hV W hW
  let R' (q : ℕ) := markedLargeSquarefullCofactors (R q) Y
  let S := markedSquarefullLabels P R'
  let T (q s : ℕ) := markedSquarefreeFibre (R' q) s
  have hpos (q : ℕ) (hq : q ∈ P) (u : ℕ) (hu : u ∈ R q) : 0 < u :=
    Nat.cast_pos.mp (hX.trans (hR q hq u hu).1)
  have hpos' (q : ℕ) (hq : q ∈ P) (u : ℕ) (hu : u ∈ R' q) : 0 < u :=
    hpos q hq u (mem_filter.mp hu).1
  have hmem (q : ℕ) (hq : q ∈ P) (r s : ℕ) (hr : r ∈ T q s) : r*s ∈ R q :=
    (mem_filter.mp (markedSquarefreeFibre_data (hpos' q hq) hr).1).1
  have h := hb N a b P S T hQ hX hY hP (markedLargeSquarefullLabels_data P R hpos)
    (fun q hq s _ r hr => hR q hq (r*s) (hmem q hq r s hr))
    V hV (fun n q s r => W n q (r*s)) (by
      intro n hn q hq s _ r hr hd
      exact hW n hn q hq (r*s) (hmem q hq r s hr) (by simpa only [← Nat.mul_assoc] using hd))
  rw [markedNestedSum_squarefull_reindex (Ioc 0 N) P R'
    (fun n q u => if q*u ∣ n+2 then W n q u else 0) hpos']
  simpa only [S, T, sum_filter, Nat.mul_assoc] using h
theorem markedOriginalLargeSquarefull_coprimeWeight_sq_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N a b : ℕ) (P : Finset ℕ) (R : ℕ → Finset ℕ) {Q X Y : ℝ},
        0 < Q → 0 < X → 1 ≤ Y →
        (∀ q ∈ P, Q < (q : ℝ) ∧ (q : ℝ) ≤ 2*Q) →
        (∀ q ∈ P, ∀ u ∈ R q, X < (u : ℝ) ∧ (u : ℝ) ≤ 2*X) →
        ∀ (V : ℝ), 0 ≤ V → ∀ W : ℕ → ℕ → ℕ → ℂ,
        (∀ n ∈ Ioc 0 N, ∀ q ∈ P, ∀ u ∈ R q,
          ‖W n q u‖ ≤ V*(n.divisors.card : ℝ)^a*((q*u).divisors.card : ℝ)^b) →
      ‖∑ n ∈ Ioc 0 N, ∑ q ∈ P, ∑ u ∈ markedLargeSquarefullCofactors (R q) Y,
          ((if n.Coprime (q*u) then ((q*u).totient : ℝ)⁻¹ else 0 : ℝ) : ℂ)*W n q u‖^2 ≤
        C*V^2*((N : ℝ)+1)^2*(1+Real.log ((N : ℝ)+1))^(2*2^a)*
          (1+Real.log (max 1 (4*Q*X)))^(2^(2*(b+1)+3))*Y^(-1/4 : ℝ) := by
  classical
  obtain ⟨C,hC,hb⟩ := squarefullMarkedDyadic_coprimeWeight_sq_le
  refine ⟨C,hC,?_⟩
  intro N a b P R Q X Y hQ hX hY hP hR V hV W hW
  let R' (q : ℕ) := markedLargeSquarefullCofactors (R q) Y
  let S := markedSquarefullLabels P R'
  let T (q s : ℕ) := markedSquarefreeFibre (R' q) s
  have hpos (q : ℕ) (hq : q ∈ P) (u : ℕ) (hu : u ∈ R q) : 0 < u :=
    Nat.cast_pos.mp (hX.trans (hR q hq u hu).1)
  have hpos' (q : ℕ) (hq : q ∈ P) (u : ℕ) (hu : u ∈ R' q) : 0 < u :=
    hpos q hq u (mem_filter.mp hu).1
  have hmem (q : ℕ) (hq : q ∈ P) (r s : ℕ) (hr : r ∈ T q s) : r*s ∈ R q :=
    (mem_filter.mp (markedSquarefreeFibre_data (hpos' q hq) hr).1).1
  have h := hb N a b P S T hQ hX hY hP (markedLargeSquarefullLabels_data P R hpos)
    (fun q hq s _ r hr => hR q hq (r*s) (hmem q hq r s hr))
    V hV (fun n q s r => W n q (r*s)) (by
      intro n hn q hq s _ r hr
      simpa only [Nat.mul_assoc] using hW n hn q hq (r*s) (hmem q hq r s hr))
  rw [markedNestedSum_squarefull_reindex (Ioc 0 N) P R'
    (fun n q u => ((if n.Coprime (q*u) then ((q*u).totient : ℝ)⁻¹ else 0 : ℝ) : ℂ)*W n q u)
    hpos']
  simpa only [S, T, Nat.mul_assoc] using h
theorem markedSquarefullTail_logCutoff_of_sq
    (u : ℂ) {B X L : ℝ} (hB : 0 ≤ B) (hX : 0 ≤ X) (hL : 1 ≤ L) (K A : ℕ)
    (h : ‖u‖^2 ≤ B*X^2*L^K*(L^(4*(K+2*A)))^(-1/4 : ℝ)) :
    ‖u‖ ≤ Real.sqrt B*X/L^A := by
  have hL₀ := zero_lt_one.trans_le hL
  have hY : (L^(4*(K+2*A)))^(-1/4 : ℝ) =
      L^(((4*(K+2*A) : ℕ) : ℝ)*(-1/4 : ℝ)) := by
    rw [← Real.rpow_natCast L (4*(K+2*A)), ← Real.rpow_mul hL₀.le]
  have hpow : L^K*(L^(4*(K+2*A)))^(-1/4 : ℝ) = ((L^A)^2)⁻¹ := by
    rw [hY, ← Real.rpow_natCast L K, ← Real.rpow_add hL₀,
      ← pow_mul, ← Real.rpow_natCast L (A*2), ← Real.rpow_neg hL₀.le]
    congr 1
    push_cast
    ring
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ _ := h
    _ = B*X^2*(L^K*(L^(4*(K+2*A)))^(-1/4 : ℝ)) := by ring
    _ = _ := by
      rw [hpow, div_pow, mul_pow, Real.sq_sqrt hB, div_eq_mul_inv]
end H1Tail.TypeIII
end
end
/- H1BTypeIIISquarefullDyadicReturn -/
section
noncomputable section
open Finset Filter
open scoped BigOperators SchwartzMap FourierTransform Topology
namespace H1Tail.TypeIII
private def squarefullDyadicIndex (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else Nat.log 2 (n-1)+1
private def squarefullDyadicCap (j : ℕ) : ℕ := 2^j
private def squarefullDyadicBucket (S : Finset ℕ) (j : ℕ) : Finset ℕ :=
  S.filter (fun n => squarefullDyadicIndex n = j)
private def squarefullDyadicTags (S : Finset ℕ) : Finset ℕ :=
  S.image squarefullDyadicIndex
theorem squarefullDyadicIndex_data {n : ℕ} (hn : 0 < n) :
    squarefullDyadicCap (squarefullDyadicIndex n) < 2*n ∧
      n ≤ squarefullDyadicCap (squarefullDyadicIndex n) := by
  by_cases hh : n ≤ 1
  · have he : n = 1 := by omega
    simp [he,squarefullDyadicIndex,squarefullDyadicCap]
  · have hsub : n-1 ≠ 0 := by omega
    have hlo := Nat.pow_log_le_self 2 hsub
    have hhi := Nat.lt_pow_succ_log_self (show (1 : ℕ) < 2 by decide) (n-1)
    simp only [squarefullDyadicIndex,if_neg hh,squarefullDyadicCap]
    constructor
    · rw [pow_succ]
      omega
    · omega
theorem squarefullDyadicBucket_data {S : Finset ℕ} {j n : ℕ}
    (hS : ∀ n ∈ S, 0 < n) (hn : n ∈ squarefullDyadicBucket S j) :
    0 < n ∧ squarefullDyadicCap j < 2*n ∧ n ≤ squarefullDyadicCap j := by
  obtain ⟨hnS,hj⟩ := Finset.mem_filter.mp hn
  have h := squarefullDyadicIndex_data (hS n hnS)
  rw [hj] at h
  exact ⟨hS n hnS,h⟩
theorem squarefullDyadicBucket_subset_upper {S : Finset ℕ}
    (hS : ∀ n ∈ S, 0 < n) (j : ℕ) :
    squarefullDyadicBucket S j ⊆ actualUpperDyadicNatBox (squarefullDyadicCap j) := by
  intro n hn
  obtain ⟨h₀,h₁,h₂⟩ := squarefullDyadicBucket_data hS hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h₀,h₂⟩,h₁.le⟩
theorem squarefullDyadicBucket_nonempty_of_mem_tags {S : Finset ℕ} {j : ℕ}
    (hj : j ∈ squarefullDyadicTags S) : (squarefullDyadicBucket S j).Nonempty := by
  obtain ⟨n,hn,he⟩ := Finset.mem_image.mp hj
  exact ⟨n,Finset.mem_filter.mpr ⟨hn,he⟩⟩
theorem squarefullDyadicTags_card_le_log (S : Finset ℕ) {X : ℝ} (hX : 1 ≤ X)
    (hS : ∀ n ∈ S, (n : ℝ) ≤ X) :
    ((squarefullDyadicTags S).card : ℝ) ≤ 2+Real.log X/Real.log 2 := by
  let B := ⌊X⌋₊
  have hB : 1 ≤ B := Nat.le_floor (by simpa only [Nat.cast_one] using hX)
  have hBpos : 0 < B := (by decide : (0 : ℕ) < 1).trans_le hB
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hsub : squarefullDyadicTags S ⊆ Finset.range (Nat.log 2 B+2) := by
    intro j hj
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hj
    have hnB : n ≤ B := Nat.le_floor (hS n hn)
    apply Finset.mem_range.mpr
    unfold squarefullDyadicIndex
    split_ifs with hh
    · omega
    · have he : Nat.log 2 (n-1) ≤ Nat.log 2 B :=
        Nat.log_mono_right ((Nat.sub_le n 1).trans hnB)
      omega
  have hlogNat :
      ((Nat.log 2 B : ℕ) : ℝ)*Real.log 2 ≤ Real.log X := by
    have hpow : (2 : ℝ)^(Nat.log 2 B) ≤ (B : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hBpos.ne'
    have hBup : (B : ℝ) ≤ X := Nat.floor_le (zero_le_one.trans hX)
    have h := Real.log_le_log (by positivity : 0 < (2 : ℝ)^(Nat.log 2 B)) (hpow.trans hBup)
    simpa only [Real.log_pow] using h
  have hN := Finset.card_le_card hsub
  rw [Finset.card_range] at hN
  calc
    _ ≤ (Nat.log 2 B : ℝ)+2 := by exact_mod_cast hN
    _ ≤ _ := by
      linarith only [(le_div_iff₀ hlog2).mpr hlogNat]
theorem squarefullDyadicTags_card_le_log_scale
    (S : Finset ℕ) {x e : ℝ} (hx : 1 ≤ x) (he : 0 ≤ e)
    (hS : ∀ n ∈ S, (n : ℝ) ≤ x^e) :
    ((squarefullDyadicTags S).card : ℝ) ≤ (2+e/Real.log 2)*(1+Real.log x) := by
  have hlog := Real.log_nonneg hx
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h := squarefullDyadicTags_card_le_log S (Real.one_le_rpow hx he) hS
  refine h.trans ?_
  rw [Real.log_rpow (zero_lt_one.trans_le hx)]
  have h₀ : 0 ≤ e/Real.log 2 := div_nonneg he hlog2.le
  calc
    _ = 2+(e/Real.log 2)*Real.log x := by ring
    _ ≤ _ := by nlinarith only [h₀,hlog]
theorem actualMarkedTypeIIIWeightedSum_dyadic_partition
    (s : ℕ) (Q R M : Finset ℕ) (D : Fin 3 → Finset ℕ)
    (f : Fin 3 → ℕ → ℂ) (c : ℕ → ℕ → ℕ → ℂ) :
    actualMarkedTypeIIIWeightedSum s Q R M D f c =
      ∑ j ∈ squarefullDyadicTags Q, ∑ k ∈ squarefullDyadicTags R,
        actualMarkedTypeIIIWeightedSum s (squarefullDyadicBucket Q j)
          (squarefullDyadicBucket R k) M D f c := by
  classical
  unfold actualMarkedTypeIIIWeightedSum
  let F (q r : ℕ) := ∑ m ∈ M, c q r m*markedThreeAxisBox ((q*r)*s) m D f
  have hQ : ∀ q ∈ Q, squarefullDyadicIndex q ∈ squarefullDyadicTags Q :=
    fun q hq => Finset.mem_image_of_mem _ hq
  have hR : ∀ r ∈ R, squarefullDyadicIndex r ∈ squarefullDyadicTags R :=
    fun r hr => Finset.mem_image_of_mem _ hr
  change (∑ q ∈ Q, ∑ r ∈ R, F q r) =
    ∑ j ∈ squarefullDyadicTags Q, ∑ k ∈ squarefullDyadicTags R,
      ∑ q ∈ squarefullDyadicBucket Q j, ∑ r ∈ squarefullDyadicBucket R k, F q r
  calc
    _ = ∑ j ∈ squarefullDyadicTags Q, ∑ q ∈ squarefullDyadicBucket Q j, ∑ r ∈ R, F q r :=
      (Finset.sum_fiberwise_of_maps_to hQ (fun q => ∑ r ∈ R, F q r)).symm
    _ = ∑ j ∈ squarefullDyadicTags Q, ∑ q ∈ squarefullDyadicBucket Q j,
        ∑ k ∈ squarefullDyadicTags R, ∑ r ∈ squarefullDyadicBucket R k, F q r := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_congr rfl
        (fun q _ => (Finset.sum_fiberwise_of_maps_to hR (F q)).symm)
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
theorem squarefullDyadicFibre_scale {S : Finset ℕ} {j s : ℕ}
    (hS : ∀ u ∈ S, 0 < u) (hs : 0 < s) :
    let B := squarefullDyadicCap j
    let R := B/s
    let T := markedSquarefreeFibre (squarefullDyadicBucket S j) s
    R*s ≤ B ∧ T ⊆ actualUpperDyadicNatBox R ∧
      (T.Nonempty → 1 ≤ R ∧ B < 2*(R*s)) ∧
      ∀ r ∈ T, r*s ∈ squarefullDyadicBucket S j ∧ r.Coprime s ∧ Squarefree r := by
  let B := squarefullDyadicCap j
  let R := B/s
  let T := markedSquarefreeFibre (squarefullDyadicBucket S j) s
  have hraw (u : ℕ) (hu : u ∈ squarefullDyadicBucket S j) : 0 < u :=
    (squarefullDyadicBucket_data hS hu).1
  have hm : R*s ≤ B := Nat.div_mul_le_self B s
  have hT (r : ℕ) (hr : r ∈ T) :
      r*s ∈ squarefullDyadicBucket S j ∧ 0 < r ∧ r ≤ R ∧ R < 2*r ∧
        r.Coprime s ∧ Squarefree r := by
    obtain ⟨hmem,hr₀,_,hcop,hsf,_⟩ := markedSquarefreeFibre_data hraw hr
    obtain ⟨_,hlo,hhi⟩ := squarefullDyadicBucket_data hS hmem
    have hr₁ : r ≤ R := (Nat.le_div_iff_mul_le hs).2 hhi
    have hr₂ : R < 2*r := by
      by_contra! he
      have he' := Nat.mul_le_mul_right s he
      have hmul : (2*r)*s = 2*(r*s) := Nat.mul_assoc _ _ _
      rw [hmul] at he'
      exact (not_le_of_gt hlo) (he'.trans hm)
    exact ⟨hmem,hr₀,hr₁,hr₂,hcop,hsf⟩
  refine ⟨hm,?_,?_,?_⟩
  · intro r hr
    obtain ⟨_,hr₀,hr₁,hr₂,_,_⟩ := hT r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hr₀,hr₁⟩,hr₂.le⟩
  · rintro ⟨r,hr⟩
    obtain ⟨hmem,hr₀,hr₁,_,_,_⟩ := hT r hr
    have hlo := (squarefullDyadicBucket_data hS hmem).2.1
    exact ⟨hr₀.trans_le hr₁,hlo.trans_le
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right s hr₁))⟩
  · intro r hr
    obtain ⟨hmem,_,_,_,hcop,hsf⟩ := hT r hr
    exact ⟨hmem,hcop,hsf⟩
private def squarefullDyadicSmallLabels (Q R : Finset ℕ) (Y : ℝ) : Finset ℕ :=
  (markedSquarefullLabels Q (fun _ => R)).filter (fun s => (s : ℝ) ≤ Y)
theorem squarefullDyadicSmallLabels_data {Q R : Finset ℕ} {Y : ℝ} {s : ℕ}
    (hR : ∀ u ∈ R, 0 < u) (hs : s ∈ squarefullDyadicSmallLabels Q R Y) :
    0 < s ∧ (s : ℝ) ≤ Y ∧ (markedSquarefreeFibre R s).Nonempty := by
  obtain ⟨hlabel,hsY⟩ := Finset.mem_filter.mp hs
  obtain ⟨q,hq,hu⟩ := Finset.mem_biUnion.mp hlabel
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hu
  have hpos := (markedSquarefullPart_decomposition (hR u hu)).2.1
  have hf : markedSquarefreePart u ∈ markedSquarefreeFibre R s :=
    Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,he⟩,rfl⟩
  exact ⟨by rw [← he]; exact hpos,hsY,⟨markedSquarefreePart u,hf⟩⟩
theorem squarefullDyadicSmallLabels_card_le {Q R : Finset ℕ} {Y : ℝ} (hY : 0 ≤ Y)
    (hR : ∀ u ∈ R, 0 < u) : ((squarefullDyadicSmallLabels Q R Y).card : ℝ) ≤ Y := by
  have hsub : squarefullDyadicSmallLabels Q R Y ⊆ Finset.Icc 1 ⌊Y⌋₊ := by
    intro s hs
    obtain ⟨hs₀,hsY,_⟩ := squarefullDyadicSmallLabels_data hR hs
    exact Finset.mem_Icc.mpr ⟨hs₀,Nat.le_floor hsY⟩
  calc
    _ ≤ (((Finset.Icc 1 ⌊Y⌋₊).card : ℕ) : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ = (⌊Y⌋₊ : ℝ) := by simp [Nat.card_Icc]
    _ ≤ _ := Nat.floor_le hY
private theorem squarefullDyadicSmallLabels_cutoff_eq (Q R : Finset ℕ) (Y : ℝ) :
    markedSquarefullLabels Q
      (fun _ => R.filter (fun u => (markedSquarefullPart u : ℝ) ≤ Y)) =
      squarefullDyadicSmallLabels Q R Y := by
  ext s
  constructor
  · intro hs
    obtain ⟨q,hq,hsq⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hsq
    obtain ⟨huR,huY⟩ := Finset.mem_filter.mp hu
    rw [← he]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_image_of_mem _ huR⟩,huY⟩
  · intro hs
    obtain ⟨hlabel,hY⟩ := Finset.mem_filter.mp hs
    obtain ⟨q,hq,hsq⟩ := Finset.mem_biUnion.mp hlabel
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hsq
    rw [← he] at hY ⊢
    exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨hu,hY⟩)⟩
private theorem squarefullDyadicFibre_cutoff_eq {R : Finset ℕ} {Y : ℝ} {s : ℕ}
    (hs : (s : ℝ) ≤ Y) :
    markedSquarefreeFibre (R.filter (fun u => (markedSquarefullPart u : ℝ) ≤ Y)) s =
      markedSquarefreeFibre R s := by
  ext r
  constructor
  · intro hr
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hu,he⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,he⟩,rfl⟩
  · intro hr
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hu,he⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hu,by rw [he]; exact hs⟩,he⟩,rfl⟩
theorem actualMarkedTypeIIIWeightedSum_squarefull_partition
    (Q R M : Finset ℕ) (D : Fin 3 → Finset ℕ) (f : Fin 3 → ℕ → ℂ)
    (c : ℕ → ℕ → ℕ → ℂ) (Y : ℝ) (hR : ∀ u ∈ R, 0 < u) :
    actualMarkedTypeIIIWeightedSum 1 Q R M D f c =
      (∑ s ∈ squarefullDyadicSmallLabels Q R Y,
        actualMarkedTypeIIIWeightedSum s Q (markedSquarefreeFibre R s) M D f
          (fun q r m => c q (r*s) m)) +
      actualMarkedTypeIIIWeightedSum 1 Q (markedLargeSquarefullCofactors R Y) M D f c := by
  classical
  let G (q u m : ℕ) := markedThreeAxisBox (q*u) m D f
  let R' := R.filter (fun u => (markedSquarefullPart u : ℝ) ≤ Y)
  have hSmall :
      markedWeightedSmallSquarefullSum Q (fun _ => R) (fun _ _ => M) c G Y =
      ∑ s ∈ squarefullDyadicSmallLabels Q R Y,
        actualMarkedTypeIIIWeightedSum s Q (markedSquarefreeFibre R s) M D f
          (fun q r m => c q (r*s) m) := by
    unfold markedWeightedSmallSquarefullSum
    change (∑ q ∈ Q, ∑ u ∈ R', ∑ m ∈ M, c q u m*G q u m) = _
    rw [markedWeightedSum_squarefull_reindex Q (fun _ => R') (fun _ _ => M) c G
      (fun _ _ u hu => hR u (Finset.mem_filter.mp hu).1)]
    rw [squarefullDyadicSmallLabels_cutoff_eq Q R Y]
    apply Finset.sum_congr rfl
    intro s hs
    have hsY : (s : ℝ) ≤ Y := (Finset.mem_filter.mp hs).2
    rw [squarefullDyadicFibre_cutoff_eq hsY]
    simp only [actualMarkedTypeIIIWeightedSum,G,Nat.mul_assoc]
  have h := markedWeightedSum_squarefull_cutoff_split Q (fun _ => R) (fun _ _ => M) c G Y
  rw [hSmall] at h
  simpa only [actualMarkedTypeIIIWeightedSum,Nat.mul_one,G] using h
theorem actualMarkedTypeIIIWeightedSum_dyadic_squarefull_partition
    (Q R M : Finset ℕ) (D : Fin 3 → Finset ℕ) (f : Fin 3 → ℕ → ℂ)
    (c : ℕ → ℕ → ℕ → ℂ) (Y : ℝ) (hR : ∀ u ∈ R, 0 < u) :
    actualMarkedTypeIIIWeightedSum 1 Q R M D f c =
      ∑ j ∈ squarefullDyadicTags Q, ∑ k ∈ squarefullDyadicTags R,
        let Qj := squarefullDyadicBucket Q j
        let Rk := squarefullDyadicBucket R k
        (∑ s ∈ squarefullDyadicSmallLabels Qj Rk Y,
          actualMarkedTypeIIIWeightedSum s Qj (markedSquarefreeFibre Rk s) M D f
            (fun q r m => c q (r*s) m)) +
        actualMarkedTypeIIIWeightedSum 1 Qj (markedLargeSquarefullCofactors Rk Y) M D f c := by
  rw [actualMarkedTypeIIIWeightedSum_dyadic_partition]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ =>
    actualMarkedTypeIIIWeightedSum_squarefull_partition _ _ M D f c Y
      (fun u hu => (squarefullDyadicBucket_data hR hu).1)))
theorem actualMarkedTypeIIIWeightedSum_dyadic_squarefull_le
    (Q R M : Finset ℕ) (D : Fin 3 → Finset ℕ) (f : Fin 3 → ℕ → ℂ)
    (c : ℕ → ℕ → ℕ → ℂ) {Y U B : ℝ} (hY : 0 ≤ Y) (hU : 0 ≤ U)
    (hR : ∀ u ∈ R, 0 < u)
    (hSmall : ∀ j ∈ squarefullDyadicTags Q, ∀ k ∈ squarefullDyadicTags R,
      let Qj := squarefullDyadicBucket Q j
      let Rk := squarefullDyadicBucket R k
      ∀ s ∈ squarefullDyadicSmallLabels Qj Rk Y,
        ‖actualMarkedTypeIIIWeightedSum s Qj (markedSquarefreeFibre Rk s) M D f
          (fun q r m => c q (r*s) m)‖ ≤ U)
    (hBig : ∀ j ∈ squarefullDyadicTags Q, ∀ k ∈ squarefullDyadicTags R,
      let Qj := squarefullDyadicBucket Q j
      let Rk := squarefullDyadicBucket R k
      ‖actualMarkedTypeIIIWeightedSum 1 Qj (markedLargeSquarefullCofactors Rk Y) M D f c‖ ≤ B) :
    ‖actualMarkedTypeIIIWeightedSum 1 Q R M D f c‖ ≤
      ((squarefullDyadicTags Q).card : ℝ)*((squarefullDyadicTags R).card : ℝ)*(Y*U+B) := by
  rw [actualMarkedTypeIIIWeightedSum_dyadic_squarefull_partition Q R M D f c Y hR]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ squarefullDyadicTags Q, ∑ k ∈ squarefullDyadicTags R, (Y*U+B) := by
      apply Finset.sum_le_sum
      intro j hj
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      let Qj := squarefullDyadicBucket Q j
      let Rk := squarefullDyadicBucket R k
      let T := squarefullDyadicSmallLabels Qj Rk Y
      let F (s : ℕ) := actualMarkedTypeIIIWeightedSum s Qj (markedSquarefreeFibre Rk s)
        M D f (fun q r m => c q (r*s) m)
      let G := actualMarkedTypeIIIWeightedSum 1 Qj (markedLargeSquarefullCofactors Rk Y) M D f c
      have hT : (T.card : ℝ) ≤ Y :=
        squarefullDyadicSmallLabels_card_le hY (fun u hu => (squarefullDyadicBucket_data hR hu).1)
      change ‖(∑ s ∈ T, F s)+G‖ ≤ Y*U+B
      calc
        _ ≤ ‖∑ s ∈ T, F s‖+‖G‖ := norm_add_le _ _
        _ ≤ (∑ s ∈ T, ‖F s‖)+B := add_le_add (norm_sum_le _ _) (hBig j hj k hk)
        _ ≤ (∑ _s ∈ T, U)+B := add_le_add (Finset.sum_le_sum (hSmall j hj k hk)) (le_refl B)
        _ = (T.card : ℝ)*U+B := by simp
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hT hU) (le_refl B)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,mul_assoc]
private theorem squarefullDyadic_card_le_cap {S : Finset ℕ} {N : ℕ}
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ N) : S.card ≤ N := by
  have hs : S ⊆ Finset.Ioc 0 N := fun n hn => Finset.mem_Ioc.mpr (hS n hn)
  simpa only [Nat.card_Ioc,Nat.sub_zero] using Finset.card_le_card hs
section
theorem eventually_actualSquarefullDyadic_retained_component_logSaving (hJoint : CoreData)
    {κ K η E : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) (hK : 2 ≤ K)
    (hη : 0 < η) (hηmax : η ≤ κ/1000) (hE : 0 < E)
    (A F JS JF JD : ℕ) (B : Fin 3 → ℝ) (hB : ∀ i, 0 ≤ B i)
    {CS CF CD CV : ℝ} (hCS : 0 ≤ CS) (hCF : 0 ≤ CF) (hCD : 0 ≤ CD) (hCV : 0 < CV) :
    let jtail := ⌈(1+10*E)/η⌉₊
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    ∀ (Q R Mbox : Finset ℕ) (j k M s : ℕ)
      (hQ : ∀ q ∈ Q, q.Prime) (hR : ∀ u ∈ R, 0 < u)
      (hm : ∀ m ∈ Mbox, 0 < m ∧ m ≤ M) (hM : 1 ≤ M)
      (hodd : ∀ q ∈ Q, ∀ u ∈ R, Nat.Coprime 2 (q*u)),
      let Qj := squarefullDyadicBucket Q j
      let Rk := squarefullDyadicBucket R k
      let Q₀ := squarefullDyadicCap j
      let R₀ := squarefullDyadicCap k
      let R₁ := R₀/s
      let W : ℝ := (Q₀ : ℝ)*R₁*s
      s ∈ squarefullDyadicSmallLabels Qj Rk ((1+Real.log x)^F) →
      ∀ {t d εN εM : ℝ}, 1/3 ≤ t → t ≤ 2/5 → d ≤ (2-4*t)/3-κ →
      εN ≤ κ/100 → 0 ≤ εM → εM ≤ κ/100 →
      x^t/K ≤ (Q₀ : ℝ) → (Q₀ : ℝ) ≤ K*x^t → (R₀ : ℝ) ≤ K*x^d →
      (M : ℝ) ≤ K*x^(κ+εM) → (Q₀ : ℝ)*R₀*M ≤ x^E →
      ∀ (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (N : Fin 3 → ℝ) (D : Fin 3 → Finset ℕ),
      (∀ i, x^(1-2*t-κ/10-εN)/K ≤ N i) →
      x/K ≤ (M : ℝ)*N 0*N 1*N 2 → N 0*N 1*N 2*(M : ℝ) ≤ K*x →
      ∀ (c : ℕ → ℕ → ℕ → ℂ) {V : ℝ}, 0 < V → V ≤ CV*x^(κ/16) →
      (∀ q ∈ Q, ∀ u ∈ R, ∀ m ∈ Mbox, ‖c q u m‖ ≤ V) →
      (∀ i, ((D i).card : ℝ) ≤ x^E) →
      (∀ i y, y < 0 → ψ i y = 0) →
      (∀ i (n : ℕ), ψ i ((n : ℝ)/N i) ≠ 0 → n ∈ D i) →
      (∀ i y, ‖ψ i y‖ ≤ B i) →
      (∀ i y, ‖(𝓕 (ψ i)) y‖ ≤ (CD*(1+Real.log x)^JD)/(1+|y|)^(jtail+2)) →
      (∀ i y, ‖(𝓕 (ψ i)) y‖ ≤ CF*(1+Real.log x)^JF) →
      actualCompletedFourierSeminorm ψ ≤ CS*(1+Real.log x)^JS →
    ‖actualMarkedTypeIIIWeightedSum s Qj (markedSquarefreeFibre Rk s) Mbox D
      (fun i n => ψ i ((n : ℝ)/N i)) (fun q r m => c q (r*s) m)‖ ≤
      C*x/(1+Real.log x)^A := by
  dsimp only
  obtain ⟨C,hC,hSave⟩ := actualMarkedTypeIIIWeightedSum_dyadic_logSaving hJoint hκ hκmax hK
    hη hηmax hE A F JS JF JD B hB hCS hCF hCD hCV
  refine ⟨C,hC,?_⟩
  filter_upwards [hSave,actualSmoothWeighted_logDyadic_prime_inputs hκ hκmax hK hηmax F,
    eventually_ge_atTop (1 : ℝ)] with x hsave hprime hx
  intro Q R Mbox j k M s hQ hR hm hM hodd hs
    t d εN εM ht ht' hd hεN hεM₀ hεM hQlo hQhi hRcap hMhi hP ψ N D
    hN hMass hMassHi c V hV hVhi hc hCard hneg hD hψ hdecay hFourier hSem
  let Qj := squarefullDyadicBucket Q j
  let Rk := squarefullDyadicBucket R k
  let Rbox := markedSquarefreeFibre Rk s
  let Q₀ := squarefullDyadicCap j
  let R₀ := squarefullDyadicCap k
  let R₁ := R₀/s
  let W : ℝ := (Q₀ : ℝ)*R₁*s
  have hQpos : ∀ q ∈ Q, 0 < q := fun q hq => (hQ q hq).pos
  have hQsub : Qj ⊆ actualUpperDyadicNatBox Q₀ := squarefullDyadicBucket_subset_upper hQpos j
  have hraw (u : ℕ) (hu : u ∈ Rk) : 0 < u := (squarefullDyadicBucket_data hR hu).1
  obtain ⟨hs₀,hsY,hne⟩ := squarefullDyadicSmallLabels_data hraw hs
  letI : NeZero s := ⟨hs₀.ne'⟩
  obtain ⟨hcap,hRsub,hRn,hFibre⟩ := squarefullDyadicFibre_scale (j := k) hR hs₀
  have hR₁ : 1 ≤ R₁ := (hRn hne).1
  have hQ₀ : 1 ≤ Q₀ := Nat.succ_le_of_lt (by dsimp only [Q₀,squarefullDyadicCap]; positivity)
  have hK₁ : (1 : ℝ) ≤ K := (by norm_num : (1 : ℝ) ≤ 2).trans hK
  have hcapR : (R₁ : ℝ)*s ≤ R₀ := by exact_mod_cast hcap
  have hRs : (R₁ : ℝ)*s ≤ K*x^d := hcapR.trans hRcap
  have hW₀ : 0 ≤ W := by dsimp only [W]; positivity
  have hWhi : W ≤ K*((Q₀ : ℝ)*R₁*s) := le_mul_of_one_le_left hW₀ hK₁
  have hWcap : W ≤ (Q₀ : ℝ)*R₀ := by
    unfold W
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hcapR (Nat.cast_nonneg _)
  have hWEXP : W ≤ x^E :=
    hWcap.trans ((le_mul_of_one_le_right (by positivity) (by exact_mod_cast hM : (1 : ℝ) ≤ M)).trans hP)
  have hqd (q : ℕ) (hq : q ∈ Qj) : q.Prime := hQ q (Finset.mem_filter.mp hq).1
  have hud (r : ℕ) (hr : r ∈ Rbox) : r*s ∈ R := (Finset.mem_filter.mp (hFibre r hr).1).1
  have hQcard : Qj.card ≤ Q₀ :=
    squarefullDyadic_card_le_cap (fun q hq =>
      ⟨(actualUpperDyadicNatBox_data (hQsub hq)).1,
        (actualUpperDyadicNatBox_data (hQsub hq)).2.1⟩)
  have hRcard : Rbox.card ≤ R₁ :=
    squarefullDyadic_card_le_cap (fun r hr =>
      ⟨(actualUpperDyadicNatBox_data (hRsub hr)).1,
        (actualUpperDyadicNatBox_data (hRsub hr)).2.1⟩)
  have hMcard : Mbox.card ≤ M := squarefullDyadic_card_le_cap hm
  have hRle : R₁ ≤ R₀ := Nat.div_le_self _ _
  have hCount : (Qj.card : ℝ)*(Rbox.card : ℝ)*(Mbox.card : ℝ) ≤ x^E := by
    have hNat := Nat.mul_le_mul (Nat.mul_le_mul hQcard (hRcard.trans hRle)) hMcard
    exact (show (Qj.card : ℝ)*(Rbox.card : ℝ)*(Mbox.card : ℝ) ≤ (Q₀ : ℝ)*R₀*M by
      exact_mod_cast hNat).trans hP
  obtain ⟨hqr,hCut⟩ := hprime ht ht' hd hεN Q₀ R₁ s hQ₀ hR₁ hQlo hQhi hRs hsY
    (show (Q₀ : ℝ)*R₁*s ≤ W from le_rfl) hWhi Qj Rbox N hQsub hRsub hqd hN
  exact hsave ht ht' hd hεN hεM₀ hεM Q₀ R₁ M s hQ₀ hR₁ hM hQlo hQhi hRs hMhi
    hsY (show (Q₀ : ℝ)*R₁*s ≤ W from le_rfl) hWhi hWEXP Qj Rbox Mbox ψ N D hN hMass hMassHi
    hQsub hRsub hqd (fun r hr => (hFibre r hr).2.2) (fun r hr => (hFibre r hr).2.1) hm
    (fun q hq r hr => by
      simpa only [Nat.mul_assoc] using hodd q (Finset.mem_filter.mp hq).1 (r*s) (hud r hr))
    hqr hCut (fun q r m => c q (r*s) m) hV hVhi
    (fun q hq r hr m hm' => hc q (Finset.mem_filter.mp hq).1 (r*s) (hud r hr) m hm')
    hCount hCard hneg hD hψ hdecay hFourier hSem
end
theorem actualMarkedTypeIIIWeightedSum_logSaving_of_dyadic_squarefull
    (Q R M : Finset ℕ) (D : Fin 3 → Finset ℕ) (f : Fin 3 → ℕ → ℂ)
    (c : ℕ → ℕ → ℕ → ℂ) {x eQ eR Cs Cb : ℝ}
    (hx : 1 ≤ x) (heQ : 0 ≤ eQ) (heR : 0 ≤ eR) (hCs : 0 ≤ Cs) (hCb : 0 ≤ Cb)
    (A F : ℕ) (hQcap : ∀ q ∈ Q, (q : ℝ) ≤ x^eQ)
    (hRcap : ∀ r ∈ R, (r : ℝ) ≤ x^eR) (hR : ∀ r ∈ R, 0 < r) :
    let L := 1+Real.log x
    let Y := L^F
    (∀ j ∈ squarefullDyadicTags Q, ∀ k ∈ squarefullDyadicTags R,
      let Qj := squarefullDyadicBucket Q j
      let Rk := squarefullDyadicBucket R k
      ∀ s ∈ squarefullDyadicSmallLabels Qj Rk Y,
        ‖actualMarkedTypeIIIWeightedSum s Qj (markedSquarefreeFibre Rk s) M D f
          (fun q r m => c q (r*s) m)‖ ≤ Cs*x/L^(A+2+F)) →
    (∀ j ∈ squarefullDyadicTags Q, ∀ k ∈ squarefullDyadicTags R,
      let Qj := squarefullDyadicBucket Q j
      let Rk := squarefullDyadicBucket R k
      ‖actualMarkedTypeIIIWeightedSum 1 Qj (markedLargeSquarefullCofactors Rk Y) M D f c‖ ≤
        Cb*x/L^(A+2)) →
    ‖actualMarkedTypeIIIWeightedSum 1 Q R M D f c‖ ≤
      ((2+eQ/Real.log 2)*(2+eR/Real.log 2)*(Cs+Cb))*x/L^A := by
  dsimp only
  let L := 1+Real.log x
  let Kq := 2+eQ/Real.log 2
  let Kr := 2+eR/Real.log 2
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have hL : 0 < L := by dsimp only [L]; positivity
  have hl₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hKq : 0 ≤ Kq := by dsimp only [Kq]; positivity
  have hKr : 0 ≤ Kr := by dsimp only [Kr]; positivity
  have hqx := squarefullDyadicTags_card_le_log_scale Q hx heQ hQcap
  have hrx := squarefullDyadicTags_card_le_log_scale R hx heR hRcap
  intro hs hb
  have hnum := actualMarkedTypeIIIWeightedSum_dyadic_squarefull_le Q R M D f c
    (show 0 ≤ L^F by positivity) (show 0 ≤ Cs*x/L^(A+2+F) by positivity) hR hs hb
  have h₀ : 0 ≤ L^F*(Cs*x/L^(A+2+F))+Cb*x/L^(A+2) := by positivity
  calc
    _ ≤ ((squarefullDyadicTags Q).card : ℝ)*((squarefullDyadicTags R).card : ℝ)*
        (L^F*(Cs*x/L^(A+2+F))+Cb*x/L^(A+2)) := hnum
    _ ≤ (Kq*L)*(Kr*L)*(L^F*(Cs*x/L^(A+2+F))+Cb*x/L^(A+2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hqx hrx (Nat.cast_nonneg _) (by positivity)) h₀
    _ = _ := by
      change (Kq*L)*(Kr*L)*(L^F*(Cs*x/L^(A+2+F))+Cb*x/L^(A+2)) =
        (Kq*Kr*(Cs+Cb))*x/L^A
      rw [pow_add L (A+2) F,pow_add L A 2]
      field_simp [hL.ne'] <;> ring
private def squarefullDyadicLongBox (M : Finset ℕ) (D : Fin 3 → Finset ℕ) :
    Finset (ℕ × ℕ × ℕ × ℕ) :=
  M ×ˢ (D 0 ×ˢ (D 1 ×ˢ D 2))
private def squarefullDyadicOriginalProduct (v : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  v.1*(v.2.1*v.2.2.1*v.2.2.2)
private def squarefullDyadicProductRow (M : Finset ℕ) (D : Fin 3 → Finset ℕ)
    (f : Fin 3 → ℕ → ℂ) (c : ℕ → ℕ → ℕ → ℂ) (n q u : ℕ) : ℂ :=
  ∑ v ∈ (squarefullDyadicLongBox M D).filter (fun v => squarefullDyadicOriginalProduct v = n),
    c q u v.1*(f 0 v.2.1*(f 1 v.2.2.1*f 2 v.2.2.2))
private theorem squarefullDyadic_divisors_mono {k n : ℕ} (hn : n ≠ 0) (hk : k ∣ n) :
    k.divisors.card ≤ n.divisors.card :=
  Finset.card_le_card (fun _ hd => Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans hk,hn⟩)
private theorem squarefullDyadic_product_fibre_card_le (M : Finset ℕ)
    (D : Fin 3 → Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    ((squarefullDyadicLongBox M D).filter (fun v => squarefullDyadicOriginalProduct v = n)).card ≤
      n.divisors.card^4 := by
  let S := n.divisors
  have hsub : (squarefullDyadicLongBox M D).filter (fun v => squarefullDyadicOriginalProduct v = n) ⊆
      S ×ˢ (S ×ˢ (S ×ˢ S)) := by
    intro v hv
    have he := (Finset.mem_filter.mp hv).2
    have h₀ : v.1 ∣ n := ⟨v.2.1*v.2.2.1*v.2.2.2,he.symm⟩
    have h₁ : v.2.1 ∣ n := ⟨v.1*v.2.2.1*v.2.2.2,by
      rw [← he,squarefullDyadicOriginalProduct]; ac_rfl⟩
    have h₂ : v.2.2.1 ∣ n := ⟨v.1*v.2.1*v.2.2.2,by
      rw [← he,squarefullDyadicOriginalProduct]; ac_rfl⟩
    have h₃ : v.2.2.2 ∣ n := ⟨v.1*v.2.1*v.2.2.1,by
      rw [← he,squarefullDyadicOriginalProduct]; ac_rfl⟩
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h₀,hn⟩,
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h₁,hn⟩,
        Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h₂,hn⟩,
          Nat.mem_divisors.mpr ⟨h₃,hn⟩⟩⟩⟩
  calc
    _ ≤ (S ×ˢ (S ×ˢ (S ×ˢ S))).card := Finset.card_le_card hsub
    _ = _ := by simp only [Finset.card_product,S]; ring
theorem squarefullDyadicProductRow_norm_le
    (M : Finset ℕ) (D : Fin 3 → Finset ℕ) (f : Fin 3 → ℕ → ℂ)
    (c : ℕ → ℕ → ℕ → ℂ) (a b : ℕ) (q u : ℕ) {n : ℕ} (hn : n ≠ 0)
    {C : ℝ} (hC : 0 ≤ C) (B : Fin 3 → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hf : ∀ i v, v ∈ D i → ‖f i v‖ ≤ B i)
    (hc : ∀ m ∈ M, ‖c q u m‖ ≤ C*(m.divisors.card : ℝ)^a*((q*u).divisors.card : ℝ)^b) :
    ‖squarefullDyadicProductRow M D f c n q u‖ ≤
      (C*(B 0*B 1*B 2))*(n.divisors.card : ℝ)^(a+4)*((q*u).divisors.card : ℝ)^b := by
  let S := (squarefullDyadicLongBox M D).filter (fun v => squarefullDyadicOriginalProduct v = n)
  let U := (C*(B 0*B 1*B 2))*(n.divisors.card : ℝ)^a*((q*u).divisors.card : ℝ)^b
  have hU : 0 ≤ U := by
    dsimp only [U]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC (mul_nonneg (mul_nonneg (hB 0) (hB 1)) (hB 2)))
      (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg (Nat.cast_nonneg _) _)
  have hterm (v : ℕ × ℕ × ℕ × ℕ) (hv : v ∈ S) :
      ‖c q u v.1*(f 0 v.2.1*(f 1 v.2.2.1*f 2 v.2.2.2))‖ ≤ U := by
    obtain ⟨hvT,he⟩ := Finset.mem_filter.mp hv
    have hv' : v.1 ∈ M ∧ v.2.1 ∈ D 0 ∧ v.2.2.1 ∈ D 1 ∧ v.2.2.2 ∈ D 2 := by
      simpa only [squarefullDyadicLongBox,Finset.mem_product] using hvT
    obtain ⟨hm,h₀,h₁,h₂⟩ := hv'
    have hd : v.1 ∣ n := ⟨v.2.1*v.2.2.1*v.2.2.2,he.symm⟩
    have hdn : (v.1.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast squarefullDyadic_divisors_mono hn hd
    have hc' : ‖c q u v.1‖ ≤ C*(n.divisors.card : ℝ)^a*((q*u).divisors.card : ℝ)^b :=
      (hc v.1 hm).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hdn a) hC) (by positivity))
    simp only [norm_mul]
    calc
      _ ≤ (C*(n.divisors.card : ℝ)^a*((q*u).divisors.card : ℝ)^b)*(B 0*(B 1*B 2)) := by
        apply mul_le_mul hc' _ (by positivity) (by positivity)
        exact mul_le_mul (hf 0 _ h₀) (mul_le_mul (hf 1 _ h₁) (hf 2 _ h₂) (norm_nonneg _) (hB 1))
          (by positivity) (hB 0)
      _ = U := by dsimp only [U]; ring
  have hcS : (S.card : ℝ) ≤ (n.divisors.card : ℝ)^4 := by
    exact_mod_cast squarefullDyadic_product_fibre_card_le M D hn
  unfold squarefullDyadicProductRow
  calc
    _ ≤ ∑ v ∈ S, ‖c q u v.1*(f 0 v.2.1*(f 1 v.2.2.1*f 2 v.2.2.2))‖ := norm_sum_le _ _
    _ ≤ ∑ _v ∈ S, U := Finset.sum_le_sum hterm
    _ = (S.card : ℝ)*U := by simp
    _ ≤ (n.divisors.card : ℝ)^4*U := mul_le_mul_of_nonneg_right hcS hU
    _ = _ := by rw [pow_add]; dsimp only [U]; ring
private theorem squarefullDyadic_residue_iff_dvd (n w : ℕ) :
    (n : ZMod w) = -2 ↔ w ∣ n+2 := by
  rw [← ZMod.natCast_eq_zero_iff (n+2) w,Nat.cast_add,Nat.cast_ofNat]
  constructor
  · intro h
    rw [h,neg_add_cancel]
  · intro h
    calc
      (n : ZMod w) = ((n : ZMod w)+2)-2 := (add_sub_cancel_right _ _).symm
      _ = -2 := by rw [h,zero_sub]
theorem actualMarkedTypeIIIWeightedSum_originalProduct_reindex
    (Q R M : Finset ℕ) (D : Fin 3 → Finset ℕ) (f : Fin 3 → ℕ → ℂ)
    (c : ℕ → ℕ → ℕ → ℂ) (Z : ℕ)
    (hZ : ∀ m ∈ M, ∀ n₀ ∈ D 0, ∀ n₁ ∈ D 1, ∀ n₂ ∈ D 2,
      m*(n₀*n₁*n₂) ∈ Finset.Ioc 0 Z) :
    actualMarkedTypeIIIWeightedSum 1 Q R M D f c =
      (∑ n ∈ Finset.Ioc 0 Z, ∑ q ∈ Q, ∑ u ∈ R,
        if q*u ∣ n+2 then squarefullDyadicProductRow M D f c n q u else 0) -
      (∑ n ∈ Finset.Ioc 0 Z, ∑ q ∈ Q, ∑ u ∈ R,
        ((hardBandPrincipalWeight (q,u) n : ℝ) : ℂ)*
          squarefullDyadicProductRow M D f c n q u) := by
  classical
  let T := squarefullDyadicLongBox M D
  let n := squarefullDyadicOriginalProduct
  let A (q u : ℕ) (v : ℕ × ℕ × ℕ × ℕ) :=
    c q u v.1*(f 0 v.2.1*(f 1 v.2.2.1*f 2 v.2.2.2))
  let K (q u k : ℕ) : ℂ :=
    (hardBandResidueWeight (q,u) k : ℂ)-(hardBandPrincipalWeight (q,u) k : ℂ)
  let G := squarefullDyadicProductRow M D f c
  have hT : ∀ v ∈ T, n v ∈ Finset.Ioc 0 Z := by
    intro v hv
    have hmem : v.1 ∈ M ∧ v.2.1 ∈ D 0 ∧ v.2.2.1 ∈ D 1 ∧ v.2.2.2 ∈ D 2 := by
      simpa only [T,squarefullDyadicLongBox,Finset.mem_product] using hv
    exact hZ _ hmem.1 _ hmem.2.1 _ hmem.2.2.1 _ hmem.2.2.2
  have hOne (q u : ℕ) :
      (∑ m ∈ M, c q u m*markedThreeAxisBox (q*u) m D f) =
        ∑ k ∈ Finset.Ioc 0 Z, K q u k*G k q u := by
    calc
      _ = ∑ v ∈ T, K q u (n v)*A q u v := by
        simp only [T,squarefullDyadicLongBox,Finset.sum_product,
          markedThreeAxisBox,Finset.mul_sum,K,A,n,squarefullDyadicOriginalProduct]
        apply Finset.sum_congr rfl
        intro m _
        apply Finset.sum_congr rfl
        intro n₀ _
        apply Finset.sum_congr rfl
        intro n₁ _
        apply Finset.sum_congr rfl
        intro n₂ _
        rw [hardBandWeights_cast_sub_eq]
        simp only [Prod.fst,Prod.snd]
        ring
      _ = ∑ k ∈ Finset.Ioc 0 Z, ∑ v ∈ T.filter (fun v => n v = k), K q u (n v)*A q u v :=
        (Finset.sum_fiberwise_of_maps_to hT (fun v => K q u (n v)*A q u v)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [G,squarefullDyadicProductRow]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v hv
        have he : n v = k := (Finset.mem_filter.mp hv).2
        rw [he]
  calc
    _ = ∑ q ∈ Q, ∑ u ∈ R, ∑ k ∈ Finset.Ioc 0 Z, K q u k*G k q u := by
      simp only [actualMarkedTypeIIIWeightedSum,Nat.mul_one]
      exact Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun u _ => hOne q u))
    _ = ∑ k ∈ Finset.Ioc 0 Z, ∑ q ∈ Q, ∑ u ∈ R, K q u k*G k q u := by
      calc
        _ = ∑ q ∈ Q, ∑ k ∈ Finset.Ioc 0 Z, ∑ u ∈ R, K q u k*G k q u :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    _ = _ := by
      simp only [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro u _
      simp only [K,sub_mul,G,hardBandResidueWeight,Prod.fst,Prod.snd]
      by_cases h : q*u ∣ k+2
      · have h' := (squarefullDyadic_residue_iff_dvd k (q*u)).mpr h
        simp only [if_pos h, if_pos h', Complex.ofReal_one, one_mul]
      · have h' := mt (squarefullDyadic_residue_iff_dvd k (q*u)).mp h
        simp only [if_neg h, if_neg h', Complex.ofReal_zero, zero_mul]
private def squarefullDyadicLargeLogLoss (a b : ℕ) : ℕ :=
  max (max (2^(4*(a+4))-1) (2^(4*(b+3))-1)) (2*2^(a+4)+2^(2*(b+1)+3))
private def squarefullDyadicLogCutoffOrder (A a b : ℕ) : ℕ :=
  4*(squarefullDyadicLargeLogLoss a b+2*(A+2))
private theorem squarefullDyadic_scale_sq (H : ℕ) {C V T P D L Y x : ℝ}
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hY : 0 ≤ Y)
    (hPup : P ≤ (D*L)^H) (hT : 0 ≤ T) (hTup : T ≤ 4*x) :
    C*V^2*T^2*P*Y^(-1/4 : ℝ) ≤ (16*C*V^2*D^H)*x^2*L^H*Y^(-1/4 : ℝ) := by
  have hCV : 0 ≤ C*V^2 := mul_nonneg hC (sq_nonneg _)
  calc
    _ ≤ (C*V^2*(4*x)^2)*(D*L)^H*Y^(-1/4 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT hTup 2) hCV)
          hPup hP (mul_nonneg hCV (sq_nonneg _))) (Real.rpow_nonneg hY _)
    _ = _ := by rw [mul_pow D L]; ring
theorem actualMarkedTypeIIIWeightedSum_largeSquarefull_dyadic_logSaving
    (A a b : ℕ) {eQ eR Cw : ℝ} (heQ : 0 ≤ eQ) (heR : 0 ≤ eR) (hCw : 0 ≤ Cw)
    (B : Fin 3 → ℝ) (hB : ∀ i, 0 ≤ B i) :
    ∃ Cbig : ℝ, 0 < Cbig ∧ ∀ {x : ℝ}, 1 ≤ x →
      ∀ (Q R M : Finset ℕ) (D : Fin 3 → Finset ℕ) (f : Fin 3 → ℕ → ℂ)
        (c : ℕ → ℕ → ℕ → ℂ) (Z : ℕ) (j k : ℕ),
      j ∈ squarefullDyadicTags Q → k ∈ squarefullDyadicTags R →
      (∀ q ∈ Q, 0 < q ∧ (q : ℝ) ≤ x^eQ) →
      (∀ u ∈ R, 0 < u ∧ (u : ℝ) ≤ x^eR) →
      (Z : ℝ) ≤ 2*x →
      (∀ m ∈ M, ∀ n₀ ∈ D 0, ∀ n₁ ∈ D 1, ∀ n₂ ∈ D 2, m*(n₀*n₁*n₂) ∈ Finset.Ioc 0 Z) →
      (∀ i v, v ∈ D i → ‖f i v‖ ≤ B i) →
      (∀ q ∈ Q, ∀ u ∈ R, ∀ m ∈ M,
        ‖c q u m‖ ≤ Cw*(m.divisors.card : ℝ)^a*((q*u).divisors.card : ℝ)^b) →
      let L := 1+Real.log x
      let Y := L^(squarefullDyadicLogCutoffOrder A a b)
      let Qj := squarefullDyadicBucket Q j
      let Rk := squarefullDyadicBucket R k
      ‖actualMarkedTypeIIIWeightedSum 1 Qj (markedLargeSquarefullCofactors Rk Y) M D f c‖ ≤
        Cbig*x/L^(A+2) := by
  classical
  obtain ⟨Cm,hCm,hMarked⟩ := markedOriginalLargeSquarefull_shiftedWeight_sq_le
  obtain ⟨Cp,hCp,hPrincipal⟩ := markedOriginalLargeSquarefull_coprimeWeight_sq_le
  let a₀ := a+4
  let K₁ := max (2^(4*a₀)-1) (2^(4*(b+3))-1)
  let K₂ := 2*2^a₀
  let K₃ := 2^(2*(b+1)+3)
  let H := squarefullDyadicLargeLogLoss a b
  let e := eQ+eR+1
  let Dlog := 1+Real.log 4+e
  let V := Cw*(B 0*B 1*B 2)
  let Pm := 16*Cm*V^2*Dlog^H
  let Pp := 16*Cp*V^2*Dlog^H
  let Cbig := 1+Real.sqrt Pm+Real.sqrt Pp
  have hlog4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have he : 1 ≤ e := by dsimp only [e]; linarith
  have hDlog : 1 ≤ Dlog := by dsimp only [Dlog]; linarith
  have hD₀ : 0 ≤ Dlog := zero_le_one.trans hDlog
  have hV : 0 ≤ V := mul_nonneg hCw (mul_nonneg (mul_nonneg (hB 0) (hB 1)) (hB 2))
  have hPm : 0 ≤ Pm :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCm.le) (sq_nonneg _)) (pow_nonneg hD₀ _)
  have hPp : 0 ≤ Pp :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCp.le) (sq_nonneg _)) (pow_nonneg hD₀ _)
  refine ⟨Cbig, add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg Pm)) (Real.sqrt_nonneg Pp), ?_⟩
  intro x hx Q R M D f c Z j k hj hk hQ hR hZ hprod hf hc
  let L := 1+Real.log x
  let Y := L^(squarefullDyadicLogCutoffOrder A a b)
  let Qj := squarefullDyadicBucket Q j
  let Rk := squarefullDyadicBucket R k
  let Qlo : ℝ := (squarefullDyadicCap j : ℝ)/2
  let Rlo : ℝ := (squarefullDyadicCap k : ℝ)/2
  let Rbig := markedLargeSquarefullCofactors Rk Y
  let G := squarefullDyadicProductRow M D f c
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hlog := Real.log_nonneg hx
  have hL₁ : 1 ≤ L := by dsimp only [L]; linarith
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hY : 1 ≤ Y := by
    simpa only [Y,pow_zero] using pow_le_pow_right₀ hL₁ (Nat.zero_le (squarefullDyadicLogCutoffOrder A a b))
  have hYL : Y = L^(4*(H+2*(A+2))) := rfl
  have hQlo : 0 < Qlo := by dsimp only [Qlo,squarefullDyadicCap]; positivity
  have hRlo : 0 < Rlo := by dsimp only [Rlo,squarefullDyadicCap]; positivity
  have hData (S : Finset ℕ) (i : ℕ) (hS : ∀ n ∈ S, 0 < n)
      (n : ℕ) (hn : n ∈ squarefullDyadicBucket S i) :
      (squarefullDyadicCap i : ℝ)/2 < (n : ℝ) ∧ (n : ℝ) ≤ 2*((squarefullDyadicCap i : ℝ)/2) := by
    obtain ⟨_,hlo,hhi⟩ := squarefullDyadicBucket_data hS hn
    have hl : (squarefullDyadicCap i : ℝ) < 2*(n : ℝ) := by exact_mod_cast hlo
    have hup : (n : ℝ) ≤ (squarefullDyadicCap i : ℝ) := Nat.cast_le.mpr hhi
    exact ⟨(div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by linarith),
      by linarith only [hup]⟩
  have hQband (q : ℕ) (hq : q ∈ Qj) : Qlo < (q : ℝ) ∧ (q : ℝ) ≤ 2*Qlo :=
    hData Q j (fun q hq' => (hQ q hq').1) q hq
  have hRband (q : ℕ) (_ : q ∈ Qj) (u : ℕ) (hu : u ∈ Rk) :
      Rlo < (u : ℝ) ∧ (u : ℝ) ≤ 2*Rlo :=
    hData R k (fun u hu' => (hR u hu').1) u hu
  have hCapQ : (squarefullDyadicCap j : ℝ) ≤ 2*x^eQ := by
    obtain ⟨q,hq⟩ := squarefullDyadicBucket_nonempty_of_mem_tags hj
    have hl := (hData Q j (fun q hq' => (hQ q hq').1) q hq).1
    linarith [hl,(hQ q (Finset.mem_filter.mp hq).1).2]
  have hCapR : (squarefullDyadicCap k : ℝ) ≤ 2*x^eR := by
    obtain ⟨u,hu⟩ := squarefullDyadicBucket_nonempty_of_mem_tags hk
    have hl := (hData R k (fun u hu' => (hR u hu').1) u hu).1
    linarith [hl,(hR u (Finset.mem_filter.mp hu).1).2]
  have hArg : max 1 (4*Qlo*Rlo) ≤ 4*x^e := by
    apply max_le
    · have h := Real.one_le_rpow hx (zero_le_one.trans he)
      nlinarith only [h]
    · calc
        _ = (squarefullDyadicCap j : ℝ)*(squarefullDyadicCap k : ℝ) := by
          dsimp only [Qlo,Rlo]; ring
        _ ≤ (2*x^eQ)*(2*x^eR) :=
          mul_le_mul hCapQ hCapR (Nat.cast_nonneg _) (by positivity)
        _ = 4*x^(eQ+eR) := by rw [Real.rpow_add hx₀]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx (by dsimp only [e]; linarith)) (by norm_num)
  have hlogX (y : ℝ) (hy : 1 ≤ y) (hy' : y ≤ 4*x^e) :
      1+Real.log y ≤ Dlog*L := by
    have hp := Real.log_le_log (zero_lt_one.trans_le hy) hy'
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx₀ _).ne',
      Real.log_rpow hx₀] at hp
    dsimp only [Dlog,L]
    nlinarith only [hp,hlog4,he,mul_nonneg (add_nonneg hlog4 (zero_le_one.trans he)) hlog]
  have hDL : 1 ≤ Dlog*L := by
    simpa only [one_mul] using mul_le_mul hDlog hL₁ zero_le_one hD₀
  have hZ₁ : 1 ≤ (Z : ℝ)+1 := by linarith only [Nat.cast_nonneg (α := ℝ) Z]
  have hZ₂ : 1 ≤ (Z : ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) Z]
  have hZ₄ : (Z : ℝ)+2 ≤ 4*x := by linarith
  have hZarg : (Z : ℝ)+2 ≤ 4*x^e :=
    hZ₄.trans (mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx he) (by norm_num))
  have hZarg₁ : (Z : ℝ)+1 ≤ 4*x^e := (by linarith : (Z : ℝ)+1 ≤ (Z : ℝ)+2).trans hZarg
  have hP₁ : (1+Real.log ((Z : ℝ)+2))^K₁ ≤ (Dlog*L)^H :=
    (pow_le_pow_left₀ (by linarith [Real.log_nonneg hZ₂]) (hlogX _ hZ₂ hZarg) K₁).trans
      (pow_le_pow_right₀ hDL (show K₁ ≤ H from le_max_left K₁ (K₂+K₃)))
  have hP₂ : (1+Real.log ((Z : ℝ)+1))^K₂*(1+Real.log (max 1 (4*Qlo*Rlo)))^K₃ ≤
      (Dlog*L)^H := by
    have hArg₁ : 1 ≤ max 1 (4*Qlo*Rlo) := le_max_left _ _
    have h₀ : 0 ≤ 1+Real.log (max 1 (4*Qlo*Rlo)) := by linarith [Real.log_nonneg hArg₁]
    calc
      _ ≤ (Dlog*L)^K₂*(Dlog*L)^K₃ :=
        mul_le_mul
          (pow_le_pow_left₀ (by linarith [Real.log_nonneg hZ₁])
            (hlogX _ hZ₁ hZarg₁) K₂)
          (pow_le_pow_left₀ h₀ (hlogX _ hArg₁ hArg) K₃) (pow_nonneg h₀ _)
          (pow_nonneg (zero_le_one.trans hDL) _)
      _ = (Dlog*L)^(K₂+K₃) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hDL (show K₂+K₃ ≤ H from le_max_right K₁ (K₂+K₃))
  have hEnv (n : ℕ) (hn : n ∈ Finset.Ioc 0 Z) (q : ℕ) (hq : q ∈ Qj)
      (u : ℕ) (hu : u ∈ Rk) :
      ‖G n q u‖ ≤ V*(n.divisors.card : ℝ)^a₀*((q*u).divisors.card : ℝ)^b :=
    squarefullDyadicProductRow_norm_le M D f c a b q u (Finset.mem_Ioc.mp hn).1.ne'
      hCw B hB hf (hc q (Finset.mem_filter.mp hq).1 u (Finset.mem_filter.mp hu).1)
  have hEnvShift (n : ℕ) (hn : n ∈ Finset.Ioc 0 Z) (q : ℕ) (hq : q ∈ Qj)
      (u : ℕ) (hu : u ∈ Rk) (hd : q*u ∣ n+2) :
      ‖G n q u‖ ≤ V*(n.divisors.card : ℝ)^a₀*((n+2).divisors.card : ℝ)^b := by
    have hmono : ((q*u).divisors.card : ℝ) ≤ ((n+2).divisors.card : ℝ) := by
      exact_mod_cast squarefullDyadic_divisors_mono (by omega : n+2 ≠ 0) hd
    exact (hEnv n hn q hq u hu).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hmono b)
        (mul_nonneg hV (pow_nonneg (Nat.cast_nonneg _) _)))
  let U₁ := ∑ n ∈ Finset.Ioc 0 Z, ∑ q ∈ Qj, ∑ u ∈ Rbig,
    if q*u ∣ n+2 then G n q u else 0
  let U₂ := ∑ n ∈ Finset.Ioc 0 Z, ∑ q ∈ Qj, ∑ u ∈ Rbig,
    ((hardBandPrincipalWeight (q,u) n : ℝ) : ℂ)*G n q u
  have hRaw₁ : ‖U₁‖^2 ≤ Cm*V^2*((Z : ℝ)+2)^2*(1+Real.log ((Z : ℝ)+2))^K₁*Y^(-1/4 : ℝ) :=
    hMarked Z a₀ b Qj (fun _ => Rk) hQlo hRlo hY hQband hRband V hV G hEnvShift
  have hRaw₂ : ‖U₂‖^2 ≤ Cp*V^2*((Z : ℝ)+1)^2*(1+Real.log ((Z : ℝ)+1))^K₂*
      (1+Real.log (max 1 (4*Qlo*Rlo)))^K₃*Y^(-1/4 : ℝ) :=
    hPrincipal Z a₀ b Qj (fun _ => Rk) hQlo hRlo hY hQband hRband V hV G hEnv
  have hSq₁ : ‖U₁‖^2 ≤ Pm*x^2*L^H*(L^(4*(H+2*(A+2))))^(-1/4 : ℝ) := by
    rw [← hYL]
    have hT : 0 ≤ (Z : ℝ)+2 := zero_le_one.trans hZ₂
    have h1log : 0 ≤ 1+Real.log ((Z : ℝ)+2) :=
      add_nonneg zero_le_one (Real.log_nonneg hZ₂)
    exact hRaw₁.trans (squarefullDyadic_scale_sq H hCm.le (pow_nonneg h1log _)
      (zero_le_one.trans hY) hP₁ hT hZ₄)
  have hSq₂ : ‖U₂‖^2 ≤ Pp*x^2*L^H*(L^(4*(H+2*(A+2))))^(-1/4 : ℝ) := by
    rw [← hYL]
    have hnon : 0 ≤ (1+Real.log ((Z : ℝ)+1))^K₂*
        (1+Real.log (max 1 (4*Qlo*Rlo)))^K₃ := by
      have hG := Real.log_nonneg (show 1 ≤ max 1 (4*Qlo*Rlo) from le_max_left _ _)
      have hlogZ := Real.log_nonneg hZ₁
      exact mul_nonneg (pow_nonneg (add_nonneg zero_le_one hlogZ) _)
        (pow_nonneg (add_nonneg zero_le_one hG) _)
    refine hRaw₂.trans ?_
    rw [mul_assoc (Cp*V^2*((Z : ℝ)+1)^2)]
    exact squarefullDyadic_scale_sq H hCp.le hnon (zero_le_one.trans hY) hP₂
      (zero_le_one.trans hZ₁) (by linarith only [hZ₄])
  have hU₁ := markedSquarefullTail_logCutoff_of_sq U₁ hPm hx₀.le hL₁ H (A+2) hSq₁
  have hU₂ := markedSquarefullTail_logCutoff_of_sq U₂ hPp hx₀.le hL₁ H (A+2) hSq₂
  calc
    _ = ‖U₁-U₂‖ := congrArg norm
      (actualMarkedTypeIIIWeightedSum_originalProduct_reindex Qj Rbig M D f c Z hprod)
    _ ≤ ‖U₁‖+‖U₂‖ := norm_sub_le _ _
    _ ≤ Real.sqrt Pm*x/L^(A+2)+Real.sqrt Pp*x/L^(A+2) := add_le_add hU₁ hU₂
    _ = (Real.sqrt Pm+Real.sqrt Pp)*x/L^(A+2) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp only [Cbig]; linarith only []) hx₀.le)
      (pow_nonneg hL₀.le _)
section
theorem eventually_actualMarkedTypeIIIWeightedSum_logSaving_of_dyadic_data (hJoint : CoreData)
    {κ K η E eQ eR : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) (hK : 2 ≤ K)
    (hη : 0 < η) (hηmax : η ≤ κ/1000) (hE : 0 < E) (heQ : 0 ≤ eQ) (heR : 0 ≤ eR)
    (A a b JS JF JD : ℕ) (B : Fin 3 → ℝ) (hB : ∀ i, 0 ≤ B i)
    {CS CF CD CV Cw : ℝ} (hCS : 0 ≤ CS) (hCF : 0 ≤ CF)
    (hCD : 0 ≤ CD) (hCV : 0 < CV) (hCw : 0 ≤ Cw) :
    let jtail := ⌈(1+10*E)/η⌉₊
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    ∀ (Q R Mbox : Finset ℕ) (M Z : ℕ) (ψ : Fin 3 → 𝓢(ℝ, ℂ))
      (N : Fin 3 → ℝ) (D : Fin 3 → Finset ℕ) (c : ℕ → ℕ → ℕ → ℂ) {V : ℝ},
      (∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ x^eQ) →
      (∀ u ∈ R, 0 < u ∧ (u : ℝ) ≤ x^eR) →
      (∀ q ∈ Q, ∀ u ∈ R, Nat.Coprime 2 (q*u)) →
      (∀ m ∈ Mbox, 0 < m ∧ m ≤ M) → 1 ≤ M →
      (Z : ℝ) ≤ 2*x →
      (∀ m ∈ Mbox, ∀ n₀ ∈ D 0, ∀ n₁ ∈ D 1, ∀ n₂ ∈ D 2, m*(n₀*n₁*n₂) ∈ Finset.Ioc 0 Z) →
      x/K ≤ (M : ℝ)*N 0*N 1*N 2 → N 0*N 1*N 2*(M : ℝ) ≤ K*x →
      0 < V → V ≤ CV*x^(κ/16) →
      (∀ q ∈ Q, ∀ u ∈ R, ∀ m ∈ Mbox, ‖c q u m‖ ≤ V) →
      (∀ q ∈ Q, ∀ u ∈ R, ∀ m ∈ Mbox,
        ‖c q u m‖ ≤ Cw*(m.divisors.card : ℝ)^a*((q*u).divisors.card : ℝ)^b) →
      (∀ i, ((D i).card : ℝ) ≤ x^E) →
      (∀ i y, y < 0 → ψ i y = 0) →
      (∀ i (n : ℕ), ψ i ((n : ℝ)/N i) ≠ 0 → n ∈ D i) →
      (∀ i y, ‖ψ i y‖ ≤ B i) →
      (∀ i y, ‖(𝓕 (ψ i)) y‖ ≤ (CD*(1+Real.log x)^JD)/(1+|y|)^(jtail+2)) →
      (∀ i y, ‖(𝓕 (ψ i)) y‖ ≤ CF*(1+Real.log x)^JF) →
      actualCompletedFourierSeminorm ψ ≤ CS*(1+Real.log x)^JS →
      (∀ j ∈ squarefullDyadicTags Q, ∀ k ∈ squarefullDyadicTags R,
        let Qj := squarefullDyadicBucket Q j
        let Rk := squarefullDyadicBucket R k
        let Q₀ := squarefullDyadicCap j
        let R₀ := squarefullDyadicCap k
        (∀ q ∈ Qj, ∀ u ∈ Rk, ∀ m ∈ Mbox, c q u m = 0) ∨
        ∃ t d εN εM : ℝ, 1/3 ≤ t ∧ t ≤ 2/5 ∧ d ≤ (2-4*t)/3-κ ∧
          εN ≤ κ/100 ∧ 0 ≤ εM ∧ εM ≤ κ/100 ∧
          x^t/K ≤ (Q₀ : ℝ) ∧ (Q₀ : ℝ) ≤ K*x^t ∧ (R₀ : ℝ) ≤ K*x^d ∧
          (M : ℝ) ≤ K*x^(κ+εM) ∧ (Q₀ : ℝ)*R₀*M ≤ x^E ∧
          (∀ i, x^(1-2*t-κ/10-εN)/K ≤ N i)) →
    ‖actualMarkedTypeIIIWeightedSum 1 Q R Mbox D
      (fun i n => ψ i ((n : ℝ)/N i)) c‖ ≤ C*x/(1+Real.log x)^A := by
  dsimp only
  let F := squarefullDyadicLogCutoffOrder A a b
  obtain ⟨Cs,hCs,hSmall⟩ := eventually_actualSquarefullDyadic_retained_component_logSaving hJoint
    hκ hκmax hK hη hηmax hE (A+2+F) F JS JF JD B hB hCS hCF hCD hCV
  obtain ⟨Cb,hCb,hBig⟩ := actualMarkedTypeIIIWeightedSum_largeSquarefull_dyadic_logSaving
    A a b heQ heR hCw B hB
  let C := (2+eQ/Real.log 2)*(2+eR/Real.log 2)*(Cs+Cb)
  have hl₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hSmall,eventually_ge_atTop (1 : ℝ)] with x hsmall hx
  intro Q R Mbox M Z ψ N D c V hQ hR hodd hm hM hZ hprod hMass hMassHi
    hV hVhi hc hcArith hCard hneg hD hψ hdecay hFourier hSem hData
  let L := 1+Real.log x
  let Y := L^F
  let f (i : Fin 3) (n : ℕ) := ψ i ((n : ℝ)/N i)
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hQ' (q : ℕ) (hq : q ∈ Q) : 0 < q ∧ (q : ℝ) ≤ x^eQ :=
    ⟨(hQ q hq).1.pos,(hQ q hq).2⟩
  apply actualMarkedTypeIIIWeightedSum_logSaving_of_dyadic_squarefull Q R Mbox D f c
    hx heQ heR hCs.le hCb.le A F (fun q hq => (hQ q hq).2)
    (fun u hu => (hR u hu).2) (fun u hu => (hR u hu).1)
  · dsimp only
    intro j hj k hk s hs
    obtain hzero | hnum := hData j hj k hk
    · let Rk := squarefullDyadicBucket R k
      have hraw : ∀ u ∈ Rk, 0 < u := fun u hu => (hR u (Finset.mem_filter.mp hu).1).1
      have hterm (q : ℕ) (hq : q ∈ squarefullDyadicBucket Q j)
          (r : ℕ) (hr : r ∈ markedSquarefreeFibre Rk s) (m : ℕ) (hm : m ∈ Mbox) :
          c q (r*s) m*markedThreeAxisBox ((q*r)*s) m D f = 0 := by
        rw [hzero q hq (r*s) (markedSquarefreeFibre_data hraw hr).1 m hm,zero_mul]
      have hEq : actualMarkedTypeIIIWeightedSum s (squarefullDyadicBucket Q j)
          (markedSquarefreeFibre Rk s) Mbox D f (fun q r m => c q (r*s) m) = 0 := by
        unfold actualMarkedTypeIIIWeightedSum
        exact Finset.sum_eq_zero (fun q hq => Finset.sum_eq_zero (fun r hr =>
          Finset.sum_eq_zero (hterm q hq r hr)))
      change ‖actualMarkedTypeIIIWeightedSum s (squarefullDyadicBucket Q j)
        (markedSquarefreeFibre Rk s) Mbox D f (fun q r m => c q (r*s) m)‖ ≤ _
      rw [hEq,norm_zero]
      positivity
    · obtain ⟨t,d,εN,εM,ht,ht',hd,hεN,hεM₀,hεM,hQlo,hQhi,hRhi,hMhi,hP,hN⟩ := hnum
      exact hsmall Q R Mbox j k M s (fun q hq => (hQ q hq).1)
        (fun u hu => (hR u hu).1) hm hM hodd hs
        ht ht' hd hεN hεM₀ hεM hQlo hQhi hRhi hMhi hP ψ N D hN hMass hMassHi
        c hV hVhi hc hCard hneg hD hψ hdecay hFourier hSem
  · dsimp only
    intro j hj k hk
    exact hBig hx Q R Mbox D f c Z j k hj hk hQ' hR hZ hprod
      (fun i n _ => hψ i ((n : ℝ)/N i)) hcArith
end
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardCellFourierProfile -/
section
noncomputable section
open Finset
open scoped SchwartzMap FourierTransform
namespace H1Tail.TypeIII
private def hardCellSchwartzAxes {D : Fin 3 → Finset ℕ} (S : HardAssemblyAxisData D)
    (δ : Fin 3 → ℝ) (hδ : ∀ i, 0 < δ i) : Fin 3 → 𝓢(ℝ, ℂ) :=
  fun i => hardSchwartzClippedAxis (S.a i) (S.b i) (δ i) (hδ i)
private structure HardCellFourierProfile {D : Fin 3 → Finset ℕ} (S : HardAssemblyAxisData D)
    (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (L : ℝ) (widthOrder j : ℕ) (C00 C11 Cdec : ℝ) : Prop where
  support_real : ∀ i, Function.support (ψ i : ℝ → ℂ) ⊆ Set.Ioo (S.a i) (S.b i)
  zero_of_negative : ∀ i y, y < 0 → ψ i y = 0
  integer_support : ∀ i (n : ℕ), ψ i ((n : ℝ)/S.N i) ≠ 0 → n ∈ D i
  spatial_norm : ∀ i y, ‖ψ i y‖ ≤ 1
  seminorm00 : ∀ i, SchwartzMap.seminorm ℂ 0 0 (𝓕 (ψ i)) ≤ C00
  seminorm11 : ∀ i, SchwartzMap.seminorm ℂ 1 1 (𝓕 (ψ i)) ≤ C11*L^widthOrder
  fourier_norm : ∀ i y, ‖(𝓕 (ψ i)) y‖ ≤ C00
  rapid_decay : ∀ i y,
    ‖(𝓕 (ψ i)) y‖ ≤ (Cdec*L^(widthOrder*(j+2)))/(1+|y|)^(j+2)
  abel_product : actualCompletedFourierSeminorm ψ ≤ (1+C00+C11)^3*L^(widthOrder*3)
  axis_card : ∀ i, ((D i).card : ℝ) ≤ (S.b i-S.a i)*S.N i+1
private theorem hardCellClippedAxis_support_subset {a b δ : ℝ} (hδ : 0 < δ) :
    Function.support (hardSchwartzClippedAxis a b δ hδ : ℝ → ℂ) ⊆ Set.Ioo a b := by
  intro y hy
  change hardSchwartzClippedAxis a b δ hδ y ≠ 0 at hy
  by_cases hgap : a+δ ≤ b
  · apply hardSchwartzAxisWeight_support_subset hδ hgap
    change hardSchwartzAxisWeight a b δ y ≠ 0
    intro he
    exact hy (by simp only [hardSchwartzClippedAxis,dif_pos hgap,
      hardSchwartzAxis_apply,he,Complex.ofReal_zero])
  · exact (hy (by simp only [hardSchwartzClippedAxis,dif_neg hgap,SchwartzMap.zero_apply])).elim
theorem hardCellFourierProfile_uniform (W j : ℕ) :
    ∃ C00 C11 Cdec : ℝ, 0 < C00 ∧ 0 < C11 ∧ 0 < Cdec ∧
      ∀ (x : ℝ), 1 ≤ x → ∀ {D : Fin 3 → Finset ℕ} (S : HardAssemblyAxisData D)
        (δ : Fin 3 → ℝ) (hδ : ∀ i, 0 < δ i),
        (∀ i, δ i ≤ 1) → (∀ i, (δ i)⁻¹ ≤ (1+Real.log x)^W) →
        HardCellFourierProfile S (hardCellSchwartzAxes S δ hδ) (1+Real.log x) W j C00 C11 Cdec := by
  obtain ⟨C00,hC00,h00⟩ := hardSchwartzClippedAxis_fourier_seminorm 0 0
  obtain ⟨C11,hC11,h11⟩ := hardSchwartzClippedAxis_fourier_seminorm 1 1
  obtain ⟨Cdec,hCdec,hdec⟩ := hardSchwartzClippedAxis_rapid_fourier_log_bound (j+2) W
  refine ⟨C00,C11,Cdec,hC00,hC11,hCdec,?_⟩
  intro x hx D S δ hδ hδ₁ hδlog
  let L := 1+Real.log x
  let ψ := hardCellSchwartzAxes S δ hδ
  have hL : 1 ≤ L := by dsimp only [L]; linarith [Real.log_nonneg hx]
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hLp : 1 ≤ L^W := by
    simpa only [one_pow] using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hL W
  have hRight (i : Fin 3) : S.b i ≤ 4 :=
    (S.boundedRight i).trans (by norm_num)
  have hc00 (i : Fin 3) : SchwartzMap.seminorm ℂ 0 0 (𝓕 (ψ i)) ≤ C00 := by
    simpa only [ψ, hardCellSchwartzAxes, pow_zero, mul_one] using
      h00 (S.a i) (S.b i) (δ i) (S.nonnegLeft i) (hRight i) (hδ₁ i) (hδ i)
  have hc11 (i : Fin 3) : SchwartzMap.seminorm ℂ 1 1 (𝓕 (ψ i)) ≤ C11*L^W := by
    have hi := h11 (S.a i) (S.b i) (δ i) (S.nonnegLeft i) (hRight i) (hδ₁ i) (hδ i)
    simp only [pow_one] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (hδlog i) hC11.le)
  have hab (i : Fin 3) : completionAbelSeminorm (𝓕 (ψ i)) ≤ (1+C00+C11)*L^W := by
    unfold completionAbelSeminorm
    calc
      _ ≤ 1+C00+C11*L^W := add_le_add (add_le_add (le_refl (1 : ℝ)) (hc00 i)) (hc11 i)
      _ ≤ (1+C00)*L^W+C11*L^W := by
        refine add_le_add ?_ (le_refl (C11*L^W))
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hLp (by positivity : 0 ≤ 1+C00)
      _ = _ := by ring
  have hAb₀ (i : Fin 3) : 0 ≤ completionAbelSeminorm (𝓕 (ψ i)) :=
    (completionAbelSeminorm_pos _).le
  have hAb : 0 ≤ (1+C00+C11)*L^W := by positivity
  have hprod :
      actualCompletedFourierSeminorm ψ ≤ (1+C00+C11)^3*L^(W*3) := by
    unfold actualCompletedFourierSeminorm
    calc
      _ ≤ ((1+C00+C11)*L^W)*(((1+C00+C11)*L^W)*((1+C00+C11)*L^W)) :=
        mul_le_mul (hab 0) (mul_le_mul (hab 1) (hab 2) (hAb₀ 2) hAb)
          (mul_nonneg (hAb₀ 1) (hAb₀ 2)) hAb
      _ = ((1+C00+C11)*L^W)^3 := by ring
      _ = _ := by rw [mul_pow,pow_mul]
  refine ⟨fun i => hardCellClippedAxis_support_subset (hδ i),?_,?_,?_,hc00,hc11,?_,?_,hprod,?_⟩
  · intro i y hy
    exact hardSchwartzClippedAxis_zero_of_negative (S.nonnegLeft i) (hδ i) hy
  · intro i n hn
    rw [S.support i]
    exact hardSchwartzClippedAxis_mem_natSupport_of_ne_zero (S.positive i) (S.nonnegLeft i) (hδ i) n hn
  · intro i y
    exact hardSchwartzClippedAxis_norm_le_one (hδ i) y
  · intro i y
    exact (SchwartzMap.norm_le_seminorm ℂ (𝓕 (ψ i)) y).trans (hc00 i)
  · intro i y
    exact hdec x (S.a i) (S.b i) (δ i) hx (S.nonnegLeft i) (hRight i) (hδ₁ i) (hδ i) (hδlog i) y
  · intro i
    rw [S.support i]
    exact hardSchwartzAxisNatSupport_card_le (S.positive i) (S.nonnegLeft i) (S.endpoints i)
theorem hardCellFourierProfile_assembly (W j : ℕ) :
    ∃ C00 C11 Cdec : ℝ, 0 < C00 ∧ 0 < C11 ∧ 0 < Cdec ∧
      ∀ (x : ℝ) (hx : 1 ≤ x) {D : Fin 3 → Finset ℕ} (S : HardAssemblyAxisData D),
      let δ : Fin 3 → ℝ := fun _ => hardSchwartzLogWidth W x
      let hδ : ∀ i, 0 < δ i := fun _ => (hardSchwartzLogWidth_spec W hx).1
      HardCellFourierProfile S (hardCellSchwartzAxes S δ hδ) (1+Real.log x) W j C00 C11 Cdec := by
  obtain ⟨C00,C11,Cdec,hC00,hC11,hCdec,hprofile⟩ := hardCellFourierProfile_uniform W j
  refine ⟨C00,C11,Cdec,hC00,hC11,hCdec,?_⟩
  intro x hx D S
  have h := hardSchwartzLogWidth_spec W hx
  exact hprofile x hx S (fun _ => hardSchwartzLogWidth W x)
    (fun _ => h.1) (fun _ => h.2.1) (fun _ => h.2.2.le)
theorem hardCellAxis_member_pos {D : Fin 3 → Finset ℕ} (S : HardAssemblyAxisData D)
    (i : Fin 3) {n : ℕ} (hn : n ∈ D i) : 0 < n :=
  Nat.cast_pos.mp ((S.positive i).trans_le (S.le_value i n hn))
theorem hardCellAxis_card_le_real_cap {D : Fin 3 → Finset ℕ} (S : HardAssemblyAxisData D)
    {U : ℝ} (hU : 0 ≤ U) (hCap : ∀ i n, n ∈ D i → (n : ℝ) ≤ U) (i : Fin 3) :
    ((D i).card : ℝ) ≤ U := by
  have hsub : D i ⊆ Finset.Ioc 0 ⌊U⌋₊ := fun n hn =>
    Finset.mem_Ioc.mpr ⟨hardCellAxis_member_pos S i hn,Nat.le_floor (hCap i n hn)⟩
  have hn : (D i).card ≤ ⌊U⌋₊ := by
    simpa only [Nat.card_Ioc,Nat.sub_zero] using Finset.card_le_card hsub
  exact (Nat.cast_le.mpr hn).trans (Nat.floor_le hU)
theorem hardCellAxis_le_of_product_shell {D : Fin 3 → Finset ℕ}
    (M : Finset ℕ) (hM : M.Nonempty) (hD : ∀ i, (D i).Nonempty) (Z : ℕ)
    (hprod : ∀ m ∈ M, ∀ n₀ ∈ D 0, ∀ n₁ ∈ D 1, ∀ n₂ ∈ D 2,
      m*(n₀*n₁*n₂) ∈ Finset.Ioc 0 Z) :
    ∀ i n, n ∈ D i → n ≤ Z := by
  obtain ⟨m,hm⟩ := hM
  obtain ⟨u₀,hu₀⟩ := hD 0
  obtain ⟨u₁,hu₁⟩ := hD 1
  obtain ⟨u₂,hu₂⟩ := hD 2
  intro i n hn
  fin_cases i
  · obtain ⟨hp₀,hp⟩ := Finset.mem_Ioc.mp (hprod m hm n hn u₁ hu₁ u₂ hu₂)
    have hd : n ∣ m*(n*u₁*u₂) := ⟨m*u₁*u₂,by ac_rfl⟩
    exact (Nat.le_of_dvd hp₀ hd).trans hp
  · obtain ⟨hp₀,hp⟩ := Finset.mem_Ioc.mp (hprod m hm u₀ hu₀ n hn u₂ hu₂)
    have hd : n ∣ m*(u₀*n*u₂) := ⟨m*u₀*u₂,by ac_rfl⟩
    exact (Nat.le_of_dvd hp₀ hd).trans hp
  · obtain ⟨hp₀,hp⟩ := Finset.mem_Ioc.mp (hprod m hm u₀ hu₀ u₁ hu₁ n hn)
    have hd : n ∣ m*(u₀*u₁*n) := ⟨m*u₀*u₁,by ac_rfl⟩
    exact (Nat.le_of_dvd hp₀ hd).trans hp
theorem hardCellAxis_card_le_of_product_shell {D : Fin 3 → Finset ℕ}
    (S : HardAssemblyAxisData D) (M : Finset ℕ) (hM : M.Nonempty)
    (hD : ∀ i, (D i).Nonempty) (Z : ℕ)
    (hprod : ∀ m ∈ M, ∀ n₀ ∈ D 0, ∀ n₁ ∈ D 1, ∀ n₂ ∈ D 2,
      m*(n₀*n₁*n₂) ∈ Finset.Ioc 0 Z) (i : Fin 3) :
    ((D i).card : ℝ) ≤ Z := by
  exact hardCellAxis_card_le_real_cap S (Nat.cast_nonneg Z)
    (fun i n hn => Nat.cast_le.mpr (hardCellAxis_le_of_product_shell M hM hD Z hprod i n hn)) i
theorem hardCellAxis_card_le_power_of_product_shell {D : Fin 3 → Finset ℕ}
    (S : HardAssemblyAxisData D) (M : Finset ℕ) (hM : M.Nonempty)
    (hD : ∀ i, (D i).Nonempty) (Z : ℕ)
    (hprod : ∀ m ∈ M, ∀ n₀ ∈ D 0, ∀ n₁ ∈ D 1, ∀ n₂ ∈ D 2,
      m*(n₀*n₁*n₂) ∈ Finset.Ioc 0 Z)
    {x E : ℝ} (hx : 2 ≤ x) (hE : 2 ≤ E) (hZ : (Z : ℝ) ≤ 2*x) :
    ∀ i, ((D i).card : ℝ) ≤ x^E := by
  have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have hx₀ : 0 ≤ x := zero_le_one.trans hx₁
  have hxp : 2*x ≤ x^(2 : ℝ) := by
    simpa only [Real.rpow_two,pow_two] using mul_le_mul_of_nonneg_right hx hx₀
  intro i
  exact (hardCellAxis_card_le_of_product_shell S M hM hD Z hprod i).trans
    (hZ.trans (hxp.trans (Real.rpow_le_rpow_of_exponent_le hx₁ hE)))
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardCellWeightedCore -/
section
noncomputable section
open Finset Filter
open scoped BigOperators SchwartzMap FourierTransform Topology
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Tail.TypeIII
section
private theorem hardCellWeightedCore_divisorPow_of_cap (hJoint : CoreData) (k : ℕ) {ε K d : ℝ}
    (hε : 0 < ε) (hK : 0 < K) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 1 ≤ x → ∀ {n : ℕ}, 0 < n →
      (n : ℝ) ≤ K*x^d → (n.divisors.card : ℝ)^k ≤ C*x^ε :=
  hJoint.dpow k hε hK hd
end
private theorem hardCellWeightedCore_zero_axis
    (Q R M : Finset ℕ) (D : Fin 3 → Finset ℕ)
    (f : Fin 3 → ℕ → ℂ) (c : ℕ → ℕ → ℕ → ℂ)
    (i : Fin 3) (hi : D i = ∅) :
    actualMarkedTypeIIIWeightedSum 1 Q R M D f c = 0 := by
  fin_cases i
  · change D 0 = ∅ at hi
    simp [actualMarkedTypeIIIWeightedSum, markedThreeAxisBox, hi]
  · change D 1 = ∅ at hi
    simp [actualMarkedTypeIIIWeightedSum, markedThreeAxisBox, hi]
  · change D 2 = ∅ at hi
    simp [actualMarkedTypeIIIWeightedSum, markedThreeAxisBox, hi]
private theorem hardCellWeightedCore_short_le_shell {D : Fin 3 → Finset ℕ} (M : Finset ℕ)
    (hD : ∀ i, (D i).Nonempty) (Z : ℕ)
    (hprod : ∀ m ∈ M, ∀ n₀ ∈ D 0, ∀ n₁ ∈ D 1, ∀ n₂ ∈ D 2,
      m*(n₀*n₁*n₂) ∈ Finset.Ioc 0 Z) :
    ∀ m ∈ M, m ≤ Z := by
  obtain ⟨n₀,hn₀⟩ := hD 0
  obtain ⟨n₁,hn₁⟩ := hD 1
  obtain ⟨n₂,hn₂⟩ := hD 2
  intro m hm
  obtain ⟨hpos,hup⟩ := Finset.mem_Ioc.mp (hprod m hm n₀ hn₀ n₁ hn₁ n₂ hn₂)
  exact (Nat.le_of_dvd hpos ⟨n₀*n₁*n₂,rfl⟩).trans hup
section
theorem eventually_hardCellWeightedCore_logSaving (hJoint : CoreData)
    {κ K η E eQ eR : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) (hK : 2 ≤ K)
    (hη : 0 < η) (hηmax : η ≤ κ/1000) (hE : 2 ≤ E) (heQ : 0 ≤ eQ) (heR : 0 ≤ eR)
    (A a b W : ℕ) {Cw : ℝ} (hCw : 0 ≤ Cw) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    ∀ (hx : 1 ≤ x) (Q R Mbox : Finset ℕ) (M Z : ℕ)
      {D : Fin 3 → Finset ℕ} (S : HardAssemblyAxisData D) (c : ℕ → ℕ → ℕ → ℂ),
      (∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ x^eQ) →
      (∀ u ∈ R, 0 < u ∧ (u : ℝ) ≤ x^eR) →
      (∀ q ∈ Q, ∀ u ∈ R, Nat.Coprime 2 (q*u)) →
      (∀ m ∈ Mbox, 0 < m ∧ m ≤ M) → 1 ≤ M →
      (Z : ℝ) ≤ 2*x →
      (∀ m ∈ Mbox, ∀ n₀ ∈ D 0, ∀ n₁ ∈ D 1, ∀ n₂ ∈ D 2, m*(n₀*n₁*n₂) ∈ Finset.Ioc 0 Z) →
      x/K ≤ (M : ℝ)*S.N 0*S.N 1*S.N 2 → S.N 0*S.N 1*S.N 2*(M : ℝ) ≤ K*x →
      (∀ q ∈ Q, ∀ u ∈ R, ∀ m ∈ Mbox,
        ‖c q u m‖ ≤ Cw*(m.divisors.card : ℝ)^a*((q*u).divisors.card : ℝ)^b) →
      (∀ j ∈ squarefullDyadicTags Q, ∀ k ∈ squarefullDyadicTags R,
        let Qj := squarefullDyadicBucket Q j
        let Rk := squarefullDyadicBucket R k
        let Q₀ := squarefullDyadicCap j
        let R₀ := squarefullDyadicCap k
        (∀ q ∈ Qj, ∀ u ∈ Rk, ∀ m ∈ Mbox, c q u m = 0) ∨
        ∃ t d εN εM : ℝ, 1/3 ≤ t ∧ t ≤ 2/5 ∧ d ≤ (2-4*t)/3-κ ∧
          εN ≤ κ/100 ∧ 0 ≤ εM ∧ εM ≤ κ/100 ∧
          x^t/K ≤ (Q₀ : ℝ) ∧ (Q₀ : ℝ) ≤ K*x^t ∧ (R₀ : ℝ) ≤ K*x^d ∧
          (M : ℝ) ≤ K*x^(κ+εM) ∧ (Q₀ : ℝ)*R₀*M ≤ x^E ∧
          (∀ i, x^(1-2*t-κ/10-εN)/K ≤ S.N i)) →
      let δ : Fin 3 → ℝ := fun _ => hardSchwartzLogWidth W x
      let hδ : ∀ i, 0 < δ i := fun _ => (hardSchwartzLogWidth_spec W hx).1
      ‖actualMarkedTypeIIIWeightedSum 1 Q R Mbox D (hardAssemblyClippedWeights S δ hδ) c‖ ≤
        C*x/(Real.log x)^A := by
  classical
  let jtail := ⌈(1+10*E)/η⌉₊
  obtain ⟨CF,C11,CD,hCF,hC11,hCD,hprofile⟩ := hardCellFourierProfile_assembly W jtail
  let CS := (1+CF+C11)^3
  have hCS : 0 ≤ CS := by dsimp only [CS]; positivity
  let ε := κ/32
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨Cm,hCm,hmPow⟩ := hardCellWeightedCore_divisorPow_of_cap hJoint a hε
    (show (0 : ℝ) < 2 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
  obtain ⟨Cu,hCu,huPow⟩ := hardCellWeightedCore_divisorPow_of_cap hJoint b hε
    (show (0 : ℝ) < 1 by norm_num) (add_nonneg heQ heR)
  let CV := (1+Cw)*Cm*Cu
  have hCV : 0 < CV := by dsimp only [CV]; positivity
  have hE₀ : 0 < E := (by norm_num : (0 : ℝ) < 2).trans_le hE
  obtain ⟨C,hC,hsave⟩ := eventually_actualMarkedTypeIIIWeightedSum_logSaving_of_dyadic_data hJoint
    hκ hκmax hK hη hηmax hE₀ heQ heR A a b (W*3) 0 (W*(jtail+2)) (fun _ => 1)
    (fun _ => zero_le_one) hCS hCF.le hCD.le hCV hCw
  refine ⟨C,hC,?_⟩
  filter_upwards [hsave,eventually_ge_atTop (2 : ℝ)] with x hSave hx₂
  intro hx Q R Mbox M Z D S c hQ hR hodd hm hM hZ hprod hMass hMassHi hc hData
  let δ : Fin 3 → ℝ := fun _ => hardSchwartzLogWidth W x
  let hδ : ∀ i, 0 < δ i := fun _ => (hardSchwartzLogWidth_spec W hx).1
  change ‖actualMarkedTypeIIIWeightedSum 1 Q R Mbox D
    (hardAssemblyClippedWeights S δ hδ) c‖ ≤ _
  let ψ := hardCellSchwartzAxes S δ hδ
  let V := CV*x^(κ/16)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hx' : 1 < x := (by norm_num : (1 : ℝ) < 2).trans_le hx₂
  have hlog : 0 < Real.log x := Real.log_pos hx'
  by_cases hMne : Mbox.Nonempty
  swap
  · have hzero : Mbox = ∅ := Finset.not_nonempty_iff_eq_empty.mp hMne
    simp only [actualMarkedTypeIIIWeightedSum,hzero,Finset.sum_empty,Finset.sum_const_zero,norm_zero]
    positivity
  by_cases hDne : ∀ i, (D i).Nonempty
  swap
  · obtain ⟨i,hi⟩ := not_forall.mp hDne
    have hzero : D i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hi
    rw [hardCellWeightedCore_zero_axis Q R Mbox D _ c i hzero,norm_zero]
    positivity
  have hV : 0 < V := mul_pos hCV (Real.rpow_pos_of_pos hx₀ _)
  have hShort : ∀ m ∈ Mbox, m ≤ Z := hardCellWeightedCore_short_le_shell Mbox hDne Z hprod
  have hcSmall (q : ℕ) (hq : q ∈ Q) (u : ℕ) (hu : u ∈ R) (m : ℕ) (hm' : m ∈ Mbox) :
      ‖c q u m‖ ≤ V := by
    have hmcap : (m : ℝ) ≤ 2*x^((1 : ℝ)) := by
      rw [Real.rpow_one]
      exact (Nat.cast_le.mpr (hShort m hm')).trans hZ
    have hucap : ((q*u : ℕ) : ℝ) ≤ 1*x^(eQ+eR) := by
      rw [Nat.cast_mul,one_mul,Real.rpow_add hx₀]
      exact mul_le_mul (hQ q hq).2 (hR u hu).2 (Nat.cast_nonneg _) (by positivity)
    have hm'bound := hmPow hx (hm m hm').1 hmcap
    have hu'bound := huPow hx (Nat.mul_pos (hQ q hq).1.pos (hR u hu).1) hucap
    have hm₀ : 0 ≤ (m.divisors.card : ℝ)^a := by positivity
    have hu₀ : 0 ≤ ((q*u).divisors.card : ℝ)^b := by positivity
    calc
      _ ≤ Cw*(m.divisors.card : ℝ)^a*((q*u).divisors.card : ℝ)^b := hc q hq u hu m hm'
      _ ≤ ((1+Cw)*(Cm*x^ε))*(Cu*x^ε) :=
        mul_le_mul (mul_le_mul (by linarith) hm'bound hm₀ (by positivity))
          hu'bound hu₀ (by positivity)
      _ = CV*(x^ε*x^ε) := by dsimp only [CV]; ring
      _ = V := by
        rw [← Real.rpow_add hx₀,show ε+ε = κ/16 by dsimp only [ε]; ring]
  have hcard := hardCellAxis_card_le_power_of_product_shell S Mbox hMne hDne Z hprod hx₂ hE hZ
  have hprof : HardCellFourierProfile S ψ (1+Real.log x) W jtail CF C11 CD :=
    hprofile x hx S
  have hnorm := hSave Q R Mbox M Z ψ S.N D c hQ hR hodd hm hM hZ hprod hMass hMassHi
    hV (show V ≤ CV*x^(κ/16) from le_rfl) hcSmall hc hcard
    hprof.zero_of_negative hprof.integer_support hprof.spatial_norm hprof.rapid_decay
    (fun i y => by simpa only [pow_zero,mul_one] using hprof.fourier_norm i y)
    hprof.abel_product hData
  exact actualSmoothWeighted_unshift_log hx' hC.le A hnorm
end
end H1Tail.TypeIII
end
end

end TypeIIIMovingCore
open Filter Finset Real
open scoped Classical Topology BigOperators
open scoped SchwartzMap FourierTransform

open Filter Finset Real
open scoped Classical Topology BigOperators SchwartzMap FourierTransform
open TypeIIIMovingCore.H1Tail.TypeIII
set_option maxRecDepth 6000 in
set_option maxHeartbeats 7500000 in
theorem weightedCellFromCompletionInputs (hJoint : TypeIIIMovingCore.CoreData) :
  ∀ κ K E e r:ℝ,0<κ→κ≤1/1000→2≤K→2≤E→0≤e→0≤r→
    ∀ A a b W:ℕ,∀ B:ℝ,0≤B→∃ C>0,∀ᶠ x:ℝ in atTop,
    ∀ (Q R T:Finset ℕ)(M Z:ℕ)(N l u:Fin 3→ℝ)(D:Fin 3→Finset ℕ)(c:ℕ→ℕ→ℕ→ℂ),
    1≤x→(∀ i,0<N i)→(∀ i,0≤l i)→(∀ i,l i≤u i)→(∀ i,u i≤2)→
    (∀ i,D i=Ioc ⌊l i*N i⌋₊ ⌊u i*N i⌋₊)→(∀ i,∀ n∈D i,N i≤(n:ℝ))→
    (∀ q∈Q,q.Prime∧(q:ℝ)≤x^e)→(∀ v∈R,0<v∧(v:ℝ)≤x^r)→
    (∀ q∈Q,∀ v∈R,Nat.Coprime 2 (q*v))→(∀ m∈T,0< m∧m≤M)→1≤M→(Z:ℝ)≤2*x→
    (∀ m∈T,∀ h∈D 0,∀ i∈D 1,∀ j∈D 2,m*(h*i*j)∈Ioc 0 Z)→
    x/K≤(M:ℝ)*N 0*N 1*N 2→N 0*N 1*N 2*M≤K*x→
    (∀ q∈Q,∀ v∈R,∀ m∈T,‖c q v m‖≤B*(m.divisors.card:ℝ)^a*((q*v).divisors.card:ℝ)^b)→
    let I(n:ℕ):=if n≤1 then 0 else Nat.log 2 (n-1)+1;
    (∀ j∈Q.image I,∀ k∈R.image I,
    let U:=((2^j:ℕ):ℝ); let V:=((2^k:ℕ):ℝ);
    (∀ q∈Q.filter (fun n=>I n=j),∀ v∈R.filter (fun n=>I n=k),∀ m∈T,c q v m=0)∨
    ∃ t d h s:ℝ,1/3≤t∧t≤2/5∧d≤(2-4*t)/3-κ∧h≤κ/100∧0≤ s∧s≤κ/100∧
    x^t/K≤U∧U≤K*x^t∧V≤K*x^d∧(M:ℝ)≤K*x^(κ+s)∧U*V*M≤x^E∧
    ∀ i,x^(1-2*t-κ/10-h)/K≤N i)→
    let δ:=((1+log x)^W)⁻¹; let g:=Real.smoothTransition;
    let f(i:Fin 3)(n:ℕ):ℂ:=let y:=(n:ℝ)/N i;
    ((if l i+δ≤u i then g ((y-l i)/δ)-g ((y-(u i-δ))/δ) else 0:ℝ):ℂ);
    ‖∑ q∈Q,∑ v∈R,∑ m∈T,c q v m*
    (∑ h∈D 0,∑ i∈D 1,∑ j∈D 2,let n:=m*(h*i*j);let w:=(q*v)*1;
    ((if (n:ZMod w) = -2 then (1:ℂ) else 0)-
    (if n.Coprime w then (w.totient:ℂ)⁻¹ else 0))*(f 0 h*(f 1 i*f 2 j)))‖≤C*x/(log x)^A := by
  intro κ K E e r hκ hκmax hK hE he hr A a b W B hB
  obtain ⟨C,hC,ht⟩ := eventually_hardCellWeightedCore_logSaving hJoint
    hκ hκmax hK (η := κ/1000) (by positivity) le_rfl hE he hr A a b W hB
  refine ⟨C,hC,ht.mono ?_⟩
  intro x hh Q R T M Z N l u D c hx hN hl hlu hu hSupp hVal hQ hR hodd hm hM hZ hprod hlo hhi hc I hData
  let S : HardAssemblyAxisData D := ⟨N,l,u,hN,hl,hlu,hu,hSupp,hVal⟩
  have bound := hh hx Q R T M Z S c hQ hR hodd hm hM hZ hprod hlo hhi hc hData
  dsimp only [actualMarkedTypeIIIWeightedSum,markedThreeAxisBox,hardAssemblyClippedWeights] at bound
  simp only [hardSchwartzClippedAxis_apply] at bound
  exact bound
end

section
/-!
A divisor power is absorbed by an arbitrarily small power saving on polynomial ranges.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace TypeIIIMovingGrowth
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k
theorem fouvryTau_multiplicative (k : ℕ) : (fouvryTau k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow
@[simp]
theorem fouvryTau_one (k : ℕ) : fouvryTau k 1 = 1 :=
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
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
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
/- H1BTypeIIIDivisorSubpower -/
section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section
namespace H1Tail.TypeIII
private theorem valuation_succ_le_two_pow (e : ℕ) : e+1 ≤ (2 : ℕ)^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    omega
private theorem divisor_small_prime_factor {δ : ℝ} (hδ : 0 < δ)
    {L : ℕ} (hL : 0 < L) (hLinv : δ⁻¹ ≤ (L : ℝ))
    {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (e : ℝ)+1 ≤ (L : ℝ)*((p^e : ℕ) : ℝ)^δ := by
  have hL₀ : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have he : ((e/L : ℕ) : ℝ) ≤ δ*(e : ℝ) := by
    have hq : δ⁻¹*((e/L : ℕ) : ℝ) ≤ (e : ℝ) := calc
      _ ≤ (L : ℝ)*((e/L : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hLinv (Nat.cast_nonneg _)
      _ ≤ _ := by exact_mod_cast
        (show L*(e/L) ≤ e by rw [Nat.mul_comm]; exact Nat.div_mul_le_self e L)
    calc
      _ = δ*(δ⁻¹*((e/L : ℕ) : ℝ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hδ.le
  have hh : e+1 ≤ L*(e/L+1) := Nat.succ_le_iff.mpr (Nat.lt_mul_div_succ e hL)
  have h2 : ((e/L : ℕ) : ℝ)+1 ≤ (2 : ℝ)^(e/L) := by
    exact_mod_cast valuation_succ_le_two_pow (e/L)
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  calc
    _ ≤ (L : ℝ)*(((e/L : ℕ) : ℝ)+1) := by exact_mod_cast hh
    _ ≤ (L : ℝ)*(2 : ℝ)^(e/L) := mul_le_mul_of_nonneg_left h2 hL₀
    _ = (L : ℝ)*(2 : ℝ)^((e/L : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ (L : ℝ)*(2 : ℝ)^((e : ℝ)*δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa only [mul_comm δ] using he)) hL₀
    _ ≤ (L : ℝ)*(p : ℝ)^((e : ℝ)*δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) hp' (mul_nonneg (Nat.cast_nonneg _) hδ.le)) hL₀
    _ = _ := by rw [Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast, Nat.cast_pow]
private theorem divisor_large_prime_factor {δ : ℝ} {p : ℕ}
    (hp : (2 : ℝ) ≤ (p : ℝ)^δ) (e : ℕ) :
    (e : ℝ)+1 ≤ ((p^e : ℕ) : ℝ)^δ := by
  calc
    _ ≤ (2 : ℝ)^e := by exact_mod_cast valuation_succ_le_two_pow e
    _ ≤ ((p : ℝ)^δ)^e := pow_le_pow_left₀ (by norm_num) hp e
    _ = _ := by rw [Real.rpow_pow_comm (Nat.cast_nonneg p), Nat.cast_pow]
private theorem divisor_prod_rpow_natCast (S : Finset ℕ) (f : ℕ → ℕ) (δ : ℝ) :
    (∏ p ∈ S, (f p : ℝ)^δ) = ((∏ p ∈ S, f p : ℕ) : ℝ)^δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, prod_insert hp, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
theorem fouvryTau_two_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau 2 n : ℝ) ≤ C*(n : ℝ)^δ := by
  classical
  let L : ℕ := ⌈δ⁻¹⌉₊
  let T : ℕ := ⌈(2 : ℝ)^δ⁻¹⌉₊
  have hLinv : δ⁻¹ ≤ (L : ℝ) := Nat.le_ceil _
  have hL : 0 < L := Nat.cast_pos.mp ((inv_pos.mpr hδ).trans_le hLinv)
  have hL₁ : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L from hL)
  have hT : (2 : ℝ) ≤ (T : ℝ)^δ := by
    have hceil : (2 : ℝ)^δ⁻¹ ≤ (T : ℝ) := Nat.le_ceil _
    calc
      (2 : ℝ) = ((2 : ℝ)^δ⁻¹)^δ := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          inv_mul_cancel₀ hδ.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hceil hδ.le
  refine ⟨(L : ℝ)^T, pow_pos (Nat.cast_pos.mpr hL) _, ?_⟩
  intro n hn
  let e (p : ℕ) := n.factorization p
  let w (p : ℕ) : ℝ := if p < T then (L : ℝ) else 1
  have hTau : (fouvryTau 2 n : ℝ) = ∏ p ∈ n.primeFactors, ((e p : ℝ)+1) := by
    rw [(fouvryTau_multiplicative 2).multiplicative_factorization _ hn.ne']
    simp only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    refine prod_congr rfl ?_
    intro p hp
    rw [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp), Nat.multichoose_eq]
    rw [show 2+n.factorization p-1 = n.factorization p+1 by omega,
      Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
  have hsmallCard : (n.primeFactors.filter fun p => p < T).card ≤ T := by
    have hsub : (n.primeFactors.filter fun p => p < T) ⊆ range T :=
      fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa only [card_range] using card_le_card hsub
  have hsmall : (∏ p ∈ n.primeFactors, w p) ≤ (L : ℝ)^T := by
    dsimp only [w]
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hL₁ hsmallCard
  have hpoint (p : ℕ) (hp : p ∈ n.primeFactors) :
      (e p : ℝ)+1 ≤ w p*((p^e p : ℕ) : ℝ)^δ := by
    by_cases hpT : p < T
    · simp only [w, if_pos hpT]
      exact divisor_small_prime_factor hδ hL hLinv (Nat.prime_of_mem_primeFactors hp).two_le _
    · simp only [w, if_neg hpT, one_mul]
      have hTp : (T : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_of_not_gt hpT : T ≤ p)
      exact divisor_large_prime_factor
        (hT.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hTp hδ.le)) _
  have hprod : (∏ p ∈ n.primeFactors, p^e p) = n := by
    simpa only [e, Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
  calc
    _ = ∏ p ∈ n.primeFactors, ((e p : ℝ)+1) := hTau
    _ ≤ ∏ p ∈ n.primeFactors, w p*((p^e p : ℕ) : ℝ)^δ :=
      prod_le_prod (fun _ _ => by positivity) hpoint
    _ = (∏ p ∈ n.primeFactors, w p)*(∏ p ∈ n.primeFactors, ((p^e p : ℕ) : ℝ)^δ) := by
      rw [prod_mul_distrib]
    _ ≤ (L : ℝ)^T*(∏ p ∈ n.primeFactors, ((p^e p : ℕ) : ℝ)^δ) :=
      mul_le_mul_of_nonneg_right hsmall (prod_nonneg fun _ _ => by positivity)
    _ = _ := by rw [divisor_prod_rpow_natCast n.primeFactors (fun p => p^e p) δ, hprod]
private theorem fouvryTau_order_succ_le_two_pow (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    fouvryTau (k+1) n ≤ (fouvryTau 2 n)^k := by
  induction k generalizing n with
  | zero => simp [fouvryTau_order_one hn]
  | succ k ih =>
    have hmono (d : ℕ) (hd : d ∈ n.divisors) : fouvryTau 2 d ≤ fouvryTau 2 n := by
      rw [fouvryTau_two, fouvryTau_two]
      apply card_le_card
      intro u hu
      exact Nat.mem_divisors.mpr
        ⟨(Nat.dvd_of_mem_divisors hu).trans (Nat.dvd_of_mem_divisors hd), hn⟩
    rw [fouvryTau_succ]
    calc
      _ ≤ ∑ _d ∈ n.divisors, (fouvryTau 2 n)^k := by
        refine sum_le_sum fun d hd => ?_
        exact (ih (Nat.pos_of_mem_divisors hd).ne').trans
          (pow_le_pow_left₀ (Nat.zero_le _) (hmono d hd) k)
      _ = n.divisors.card*(fouvryTau 2 n)^k := by simp [nsmul_eq_mul]
      _ = _ := by rw [← fouvryTau_two, pow_succ, mul_comm]
theorem fouvryTau_subpower (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau k n : ℝ) ≤ C*(n : ℝ)^δ := by
  cases k with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro n hn
    have hτ : fouvryTau 0 n ≤ 1 := by
      rw [fouvryTau, pow_zero, ArithmeticFunction.one_apply]
      split_ifs <;> norm_num
    have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    simpa only [one_mul] using
      (show (fouvryTau 0 n : ℝ) ≤ 1 by exact_mod_cast hτ).trans (Real.one_le_rpow hn₁ hδ.le)
  | succ k =>
    let ρ : ℝ := δ/((k : ℝ)+1)
    have hρ : 0 < ρ := by dsimp only [ρ]; positivity
    obtain ⟨C,hC,hτ⟩ := fouvryTau_two_subpower hρ
    refine ⟨C^k,pow_pos hC _,?_⟩
    intro n hn
    have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hρk : ρ*(k : ℝ) ≤ δ := by
      change (δ/((k : ℝ)+1))*(k : ℝ) ≤ δ
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (show 0 < (k : ℝ)+1 by positivity)).mpr
      nlinarith
    calc
      _ ≤ (fouvryTau 2 n : ℝ)^k := by exact_mod_cast fouvryTau_order_succ_le_two_pow k hn.ne'
      _ ≤ (C*(n : ℝ)^ρ)^k := pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ n hn) k
      _ = C^k*(n : ℝ)^(ρ*(k : ℝ)) := by
        rw [mul_pow, Real.rpow_mul hn₀, Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ hρk)
        (pow_nonneg hC.le _)
theorem fouvryTau_rpow_subpower (k : ℕ) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau k n : ℝ)^A ≤ C*(n : ℝ)^ε := by
  obtain ⟨C,hC,hτ⟩ := fouvryTau_subpower k (div_pos hε hA)
  refine ⟨C^A, Real.rpow_pos_of_pos hC _, ?_⟩
  intro n hn
  calc
    _ ≤ (C*(n : ℝ)^(ε/A))^A :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (hτ n hn) hA.le
    _ = _ := by
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        ← Real.rpow_mul (Nat.cast_nonneg n), div_mul_cancel₀ ε hA.ne']
private theorem fixed_log_power_subpower (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 1 ≤ x → (1+Real.log x)^B ≤ C*x^δ := by
  obtain ⟨C,hC,hbound⟩ := powerSaving_absorbs_logLoss hδ 0 B
  refine ⟨C,hC,?_⟩
  intro x hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hpow : x^(1-δ)*(C*x^δ) = C*x := calc
    _ = C*(x^(1-δ)*x^δ) := by ring
    _ = _ := by rw [← Real.rpow_add hx₀, show 1-δ+δ = 1 by ring, Real.rpow_one]
  have hb : x^(1-δ)*(1+Real.log x)^B ≤ C*x := by
    simpa only [pow_zero, div_one] using hbound hx
  exact (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hx₀ (1-δ))).mp (hb.trans_eq hpow.symm)
theorem fouvryTau_log_rpow_of_cap (k B : ℕ) {A ε K d : ℝ}
    (hA : 0 < A) (hε : 0 < ε) (hK : 0 < K) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 0 < n)
      (hcap : (n : ℝ) ≤ K*x^d),
      (fouvryTau k n : ℝ)^A*(1+Real.log x)^B ≤ C*x^ε := by
  let δ := ε/(d+1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨C,hC,hτ⟩ := fouvryTau_rpow_subpower k hA hδ
  obtain ⟨L,hL,hlog⟩ := fixed_log_power_subpower B hδ
  refine ⟨(C*K^δ)*L, by positivity, ?_⟩
  intro x hx n hn hcap
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hbound : (fouvryTau k n : ℝ)^A ≤ (C*K^δ)*x^(d*δ) := calc
    _ ≤ C*(n : ℝ)^δ := hτ n hn
    _ ≤ C*(K*x^d)^δ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hcap hδ.le) hC.le
    _ = _ := by rw [Real.mul_rpow hK.le (Real.rpow_nonneg hx₀.le _), ← Real.rpow_mul hx₀.le, mul_assoc]
  have htotal : d*δ+δ = ε := calc
    _ = δ*(d+1) := by ring
    _ = ε := div_mul_cancel₀ _ (show d+1 ≠ 0 by linarith)
  have hln : 0 ≤ (1+Real.log x)^B := pow_nonneg (by linarith [Real.log_nonneg hx]) _
  calc
    _ ≤ ((C*K^δ)*x^(d*δ))*(L*x^δ) := mul_le_mul hbound (hlog hx) hln (by positivity)
    _ = ((C*K^δ)*L)*(x^(d*δ)*x^δ) := by ring
    _ = _ := by rw [← Real.rpow_add hx₀, htotal]
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardCellWeightedCore -/
section
noncomputable section
open Finset Filter
open scoped BigOperators SchwartzMap FourierTransform Topology
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Tail.TypeIII
private theorem hardCellWeightedCore_divisorPow_of_cap (k : ℕ) {ε K d : ℝ}
    (hε : 0 < ε) (hK : 0 < K) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 1 ≤ x → ∀ {n : ℕ}, 0 < n →
      (n : ℝ) ≤ K*x^d → (n.divisors.card : ℝ)^k ≤ C*x^ε := by
  have hk : (0 : ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
  obtain ⟨C,hC,hpow⟩ := fouvryTau_log_rpow_of_cap 2 0 hk hε hK hd
  refine ⟨C,hC,?_⟩
  intro x hx n hn hcap
  have hcard : 0 < n.divisors.card :=
    Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩
  have hcardR : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hcard
  calc
    _ ≤ (n.divisors.card : ℝ)^(k+1) :=
      pow_le_pow_right₀ hcardR (Nat.le_succ k)
    _ ≤ _ := by
      simpa only [fouvryTau_two,Real.rpow_natCast,pow_zero,mul_one] using hpow hx hn hcap
end H1Tail.TypeIII
end
end

end TypeIIIMovingGrowth
set_option maxRecDepth 6000 in
set_option maxHeartbeats 7500000 in
theorem movingTerminal_DivisorSubpower :
∀ k:ℕ,∀ {ε K d:ℝ},0<ε→0<K→0≤d→∃ C>0,∀ {x:ℝ},1≤x→∀ {n:ℕ},0<n→
  (n:ℝ)≤K*x^d→(n.divisors.card:ℝ)^k≤C*x^ε :=
  TypeIIIMovingGrowth.H1Tail.TypeIII.hardCellWeightedCore_divisorPow_of_cap
end

open Filter Finset Real
open scoped Classical Topology BigOperators SchwartzMap FourierTransform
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

open Filter Finset Real
open scoped Classical BigOperators Topology SchwartzMap FourierTransform

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h
  exact weightedCellFromCompletionInputs
    ⟨movingTerminal_DivisorSubpower, ShortCompletion127.estimate_of_uniform h⟩
