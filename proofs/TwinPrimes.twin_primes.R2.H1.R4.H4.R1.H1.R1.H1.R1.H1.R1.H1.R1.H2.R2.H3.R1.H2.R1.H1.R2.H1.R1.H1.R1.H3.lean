import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2_H1_R1_H1_R1
import Mathlib

/-!
Recover both positions of the logarithm from smooth cells and weighted replacement.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace TypeIIIMovingJoint
section
open Filter Finset Real
open scoped Classical Topology BigOperators
private structure MovingData : Prop where
  replace : ∀ η:ℝ,0<η→∀ A a b k:ℕ,∀ B:ℝ,0≤B→∃ C>0,∀ᶠ x:ℝ in atTop,
    ∀ (ι:Type)(T:Finset ι)(n:ι→ℕ)(F G:ι→ℂ),
    let z:=x^(1/log (log x));
    let P:=((range (⌊z⌋₊+1)).filter Nat.Prime |>.filter (fun p:ℕ=>(p:ℝ)<z)).prod id;
    let E:=(P.divisors.filter (fun d=>⌊x^η⌋₊<d)).biUnion (fun d=>(Ioc 0 ⌊2*x⌋₊).filter (fun n=>d∣n));
    (∀ i∈T,n i∉E→F i=G i)→
    (∀ m∈E,(∑ i∈T.filter (fun j=>n j=m),‖F i-G i‖)≤
    (B*(log x)^k)*((m.divisors.card:ℝ)^a*((m+2).divisors.card:ℝ)^b))→
    ‖(∑ i∈T,F i)-(∑ i∈T,G i)‖≤C*x/(log x)^A
  cell : ∀ κ K E e r:ℝ,0<κ→κ≤1/1000→2≤K→2≤E→0≤e→0≤r→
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
    (if n.Coprime w then (w.totient:ℂ)⁻¹ else 0))*(f 0 h*(f 1 i*f 2 j)))‖≤C*x/(log x)^A
end
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace BombieriVinogradov.PrimeCountingConversion
end BombieriVinogradov.PrimeCountingConversion
namespace BombieriVinogradov.WeightedBombieriVinogradov
end BombieriVinogradov.WeightedBombieriVinogradov
namespace H1ShellCounts
end H1ShellCounts
namespace H1Transfer
end H1Transfer
namespace H1Transfer.TwoDivisor
end H1Transfer.TwoDivisor
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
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
/- H1BTypeIIIAbelBoxes -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
theorem complex_box_abel {R Q : ℕ} (hRQ : R ≤ Q) (F W : ℕ → ℂ) :
    (∑ n ∈ Ioc R Q, F n*W n) =
      (∑ n ∈ Ioc R Q, F n)*W Q +
        ∑ k ∈ Ico R Q, (∑ n ∈ Ioc R k, F n)*(W k-W (k+1)) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    rw [sum_Ioc_succ_top hRQ, sum_Ico_succ_top hRQ, sum_Ioc_succ_top hRQ, ih]
    ring
theorem complex_box_abel_norm_le {R Q : ℕ} (hRQ : R ≤ Q) (F W : ℕ → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ k ∈ Icc R Q, ‖∑ n ∈ Ioc R k, F n‖ ≤ B) :
    ‖∑ n ∈ Ioc R Q, F n*W n‖ ≤
      B*(‖W Q‖ + ∑ k ∈ Ico R Q, ‖W k-W (k+1)‖) := by
  rw [complex_box_abel hRQ]
  calc
    _ ≤ ‖(∑ n ∈ Ioc R Q, F n)*W Q‖ +
        ‖∑ k ∈ Ico R Q, (∑ n ∈ Ioc R k, F n)*(W k-W (k+1))‖ := norm_add_le _ _
    _ ≤ B*‖W Q‖ + ∑ k ∈ Ico R Q, B*‖W k-W (k+1)‖ := by
      simp only [norm_mul]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (h Q (mem_Icc.mpr ⟨hRQ, le_rfl⟩)) (norm_nonneg _)
      · refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
        rw [norm_mul]
        obtain ⟨hkR,hkQ⟩ := mem_Ico.mp hk
        exact mul_le_mul_of_nonneg_right (h k (mem_Icc.mpr ⟨hkR,hkQ.le⟩)) (norm_nonneg _)
    _ = _ := by rw [mul_add, mul_sum]
end H1Tail.TypeIII
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryMainTerm -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
theorem sum_moebius_divisors (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) =
      if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
  simpa only [ArithmeticFunction.coe_zeta_mul_apply,
    ArithmeticFunction.intCoe_apply, ArithmeticFunction.one_apply] using h
theorem coprime_indicator_eq_moebius {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    (if m.Coprime q then (1 : ℝ) else 0) =
      ∑ d ∈ q.divisors, if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  have hg : m.gcd q ≠ 0 :=
    (Nat.gcd_pos_of_pos_right m (Nat.pos_of_ne_zero hq)).ne'
  have hd : q.divisors.filter (fun d => d ∣ m) = (m.gcd q).divisors := by
    ext d
    simp [Nat.mem_divisors, hq, hg, Nat.dvd_gcd_iff, and_comm]
  rw [← Finset.sum_filter, hd, sum_moebius_divisors]
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- AnalyticNumberTheory.Mertens.Basic -/
section
namespace AnalyticNumberTheory.Mertens
open Finset Real
private def primesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime
@[simp]
theorem mem_primesUpTo {p x : ℕ} : p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ x := by
  simp [primesUpTo, and_comm]
end AnalyticNumberTheory.Mertens
end
/- H1BFIPrimePowers -/
section
open ArithmeticFunction Finset Real
open MathlibNt.SieveTheory.LiLiuPrereqWF
open BombieriVinogradov.WeightedBombieriVinogradov
open BombieriVinogradov.PrimeCountingConversion
namespace H1Transfer
noncomputable section
theorem bfiResidue_iff_dvd (d n : ℕ) : (-2 : ZMod d) = (n : ZMod d) ↔ d ∣ n+2 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    rw [← h]
    ring
  · intro h
    calc
      (-2 : ZMod d) = ((n : ZMod d)+2)-2 := by rw [h]; ring
      _ = _ := by ring
end
end H1Transfer
end
/- H1TailEndpoints -/
section
open Finset Filter Real H1ShellCounts H1Transfer
open scoped Topology
namespace H1Tail
noncomputable section
private def tailPrimeBand (x : ℝ) : Finset ℕ :=
  (Icc 0 ⌊2*x+2⌋₊).filter fun q =>
    q.Prime ∧ x < (q : ℝ)^3 ∧ (q : ℝ)^5 ≤ (2*x)^2
end
end H1Tail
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
/- H1BTypeIIIOriginalResidue -/
section
noncomputable section
namespace H1Tail.TypeIII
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
private def markedThreeAxisBox (w m : ℕ) (D : Fin 3 → Finset ℕ) (f : Fin 3 → ℕ → ℂ) : ℂ :=
  ∑ u ∈ D 0, ∑ v ∈ D 1, ∑ z ∈ D 2,
    ((if ((m*(u*v*z) : ℕ) : ZMod w) = -2 then (1 : ℂ) else 0) -
      (if (m*(u*v*z)).Coprime w then (w.totient : ℂ)⁻¹ else 0)) *
      (f 0 u*(f 1 v*f 2 z))
theorem markedThreeAxisBox_nonunit {w m : ℕ} [NeZero w]
    (h₂ : Nat.Coprime 2 w) (hm : ¬m.Coprime w)
    (D : Fin 3 → Finset ℕ) (f : Fin 3 → ℕ → ℂ) :
    markedThreeAxisBox w m D f = 0 := by
  simp only [markedThreeAxisBox, markedShortProduct_discrepancy_nonunit h₂ hm,
    zero_mul, sum_const_zero]
end H1Tail.TypeIII
end
end
/- H1SmoothTruncation -/
section
noncomputable section
open Finset Real
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
namespace H1Transfer.TwoDivisor
private def truncationExceptions (P D N : ℕ) : Finset ℕ :=
  (P.divisors.filter (fun d => D < d)).biUnion
    (fun d => (Ioc 0 N).filter (fun n => d ∣ n))
theorem coprime_indicator_eq_truncated_of_not_exception {P D N n : ℕ}
    (hP : P ≠ 0) (hn : n ∈ Ioc 0 N) (hex : n ∉ truncationExceptions P D N) :
    (if n.Coprime P then (1 : ℝ) else 0) =
      ∑ d ∈ P.divisors.filter (fun d => d ≤ D),
        if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  rw [coprime_indicator_eq_moebius hP]
  symm
  apply sum_subset (filter_subset _ _)
  intro d hd hcut
  have hdD : D < d := lt_of_not_ge fun h => hcut (mem_filter.mpr ⟨hd, h⟩)
  have hdn : ¬ d ∣ n := fun h => hex (mem_biUnion.mpr
    ⟨d, mem_filter.mpr ⟨hd, hdD⟩, mem_filter.mpr ⟨hn, h⟩⟩)
  rw [if_neg hdn]
end H1Transfer.TwoDivisor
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
private def roughCoprimeWeight (P n : ℕ) : ℝ :=
  if n.Coprime P then 1 else 0
private def roughTruncatedWeight (P D n : ℕ) : ℝ :=
  ∑ d ∈ P.divisors.filter (fun d => d ≤ D),
    if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0
private theorem roughWeight_eq_of_not_exception_of_dvd {P D N n k : ℕ}
    (hP : P ≠ 0) (hn : n ∈ Ioc 0 N) (hk : k ∣ n)
    (he : n ∉ truncationExceptions P D N) :
    roughCoprimeWeight P k = roughTruncatedWeight P D k := by
  obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hn
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hk hn0
  have hkN : k ≤ N := (Nat.le_of_dvd hn0 hk).trans hnN
  have hek : k ∉ truncationExceptions P D N := by
    intro h
    obtain ⟨d, hd, hdk⟩ := mem_biUnion.mp h
    exact he (mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨hn, (mem_filter.mp hdk).2.trans hk⟩⟩)
  exact coprime_indicator_eq_truncated_of_not_exception hP (mem_Ioc.mpr ⟨hk0, hkN⟩) hek
theorem roughTriple_eq_of_not_exception {P D N n n₁ n₂ n₃ : ℕ}
    (hP : P ≠ 0) (hn : n ∈ Ioc 0 N) (h₁ : n₁ ∣ n) (h₂ : n₂ ∣ n) (h₃ : n₃ ∣ n)
    (he : n ∉ truncationExceptions P D N) :
    roughCoprimeWeight P n₁ * roughCoprimeWeight P n₂ * roughCoprimeWeight P n₃ =
      roughTruncatedWeight P D n₁ * roughTruncatedWeight P D n₂ * roughTruncatedWeight P D n₃ := by
  rw [roughWeight_eq_of_not_exception_of_dvd hP hn h₁ he,
    roughWeight_eq_of_not_exception_of_dvd hP hn h₂ he,
    roughWeight_eq_of_not_exception_of_dvd hP hn h₃ he]
theorem signedShortProduct_regroup {ι : Type*} (T : Finset ι) (t : ι → ℕ)
    (a : ι → ℂ) (W : ℕ → ℂ) :
    (∑ i ∈ T, a i * W (t i)) =
      ∑ s ∈ T.image t, (∑ i ∈ T.filter (fun i => t i = s), a i) * W s := by
  classical
  calc
    _ = ∑ i ∈ T, ∑ s ∈ T.image t, if t i = s then a i * W s else 0 := by
      apply sum_congr rfl
      intro i hi
      simp [Finset.sum_ite_eq, mem_image_of_mem t hi]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s hs
      rw [sum_mul, sum_filter]
private def roughSiftingThreshold (x : ℝ) : ℝ :=
  x ^ (1 / Real.log (Real.log x))
private theorem markedHardInterval_dvd_card_eq {a b w : ℕ} (hab : a ≤ b) :
    ((Ioc a b).filter (fun n => w ∣ n+2)).card = (b+2)/w - (a+2)/w := by
  let e : ℕ ↪ ℕ := ⟨fun n => n+2, fun _ _ h => Nat.add_right_cancel h⟩
  have he : ((Ioc a b).filter (fun n => w ∣ n+2)).map e =
      (Ioc (a+2) (b+2)).filter (fun n => w ∣ n) := by
    ext n
    constructor
    · intro hn
      obtain ⟨m, hm, rfl⟩ := mem_map.mp hn
      obtain ⟨hmI, hd⟩ := mem_filter.mp hm
      obtain ⟨hma, hmb⟩ := mem_Ioc.mp hmI
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by change a+2 < m+2; omega,
        by change m+2 ≤ b+2; omega⟩, hd⟩
    · intro hn
      obtain ⟨hnI, hd⟩ := mem_filter.mp hn
      obtain ⟨hna, hnb⟩ := mem_Ioc.mp hnI
      have hn' : n-2+2 = n := by omega
      exact mem_map.mpr ⟨n-2, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩,
        by rw [hn']; exact hd⟩, hn'⟩
  let U := (Ioc 0 (b+2)).filter (fun n => w ∣ n)
  let L := (Ioc 0 (a+2)).filter (fun n => w ∣ n)
  have hsub : L ⊆ U := by
    intro n hn
    obtain ⟨hnI, hd⟩ := mem_filter.mp hn
    obtain ⟨hn0, hna⟩ := mem_Ioc.mp hnI
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn0, by omega⟩, hd⟩
  have hdifference : U \ L = (Ioc (a+2) (b+2)).filter (fun n => w ∣ n) := by
    ext n
    simp only [U, L, Finset.mem_sdiff, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hn0, hnb⟩, hd⟩, hnot⟩
      have hna : a+2 < n := lt_of_not_ge fun h => hnot ⟨⟨hn0, h⟩, hd⟩
      exact ⟨⟨hna, hnb⟩, hd⟩
    · rintro ⟨⟨hna, hnb⟩, hd⟩
      exact ⟨⟨⟨by omega, hnb⟩, hd⟩, fun h => (not_le_of_gt hna) h.1.2⟩
  calc
    _ = (((Ioc a b).filter (fun n => w ∣ n+2)).map e).card := (card_map e).symm
    _ = (U \ L).card := by rw [he, hdifference]
    _ = U.card - L.card := card_sdiff_of_subset hsub
    _ = _ := by simp only [L, U, Nat.Ioc_filter_dvd_card_eq_div]
private theorem markedHardResidue_iff_dvd (n w : ℕ) :
    (n : ZMod w) = -2 ↔ w ∣ n+2 := by
  rw [← ZMod.natCast_eq_zero_iff (n+2) w, Nat.cast_add, Nat.cast_ofNat]
  constructor
  · intro h
    rw [h, neg_add_cancel]
  · intro h
    calc
      (n : ZMod w) = ((n : ZMod w)+2)-2 := (add_sub_cancel_right _ _).symm
      _ = -2 := by rw [h, zero_sub]
private theorem markedHardInterval_residue_filter {a b w : ℕ} :
    (Ioc a b).filter (fun n : ℕ => (n : ZMod w) = -2) =
      (Ioc a b).filter (fun n => w ∣ n+2) := by
  ext n
  simp only [mem_filter, markedHardResidue_iff_dvd]
theorem markedHardInterval_card_eq {a b w : ℕ} (hab : a ≤ b) :
    ((Ioc a b).filter (fun n : ℕ => (n : ZMod w) = -2)).card = (b+2)/w - (a+2)/w := by
  rw [markedHardInterval_residue_filter, markedHardInterval_dvd_card_eq hab]
theorem markedHardInterval_card_le {a b w : ℕ} (hab : a ≤ b) (hw : 0 < w) :
    (((Ioc a b).filter (fun n : ℕ => (n : ZMod w) = -2)).card : ℝ) ≤
      ((b : ℝ)-(a : ℝ))/(w : ℝ)+1 := by
  rw [markedHardInterval_card_eq hab,
    Nat.cast_sub (Nat.div_le_div_right (show a+2 ≤ b+2 by omega))]
  have hwR : 0 < (w : ℝ) := by exact_mod_cast hw
  have hu : (((b+2)/w : ℕ) : ℝ) * (w : ℝ) ≤ (b : ℝ)+2 := by
    exact_mod_cast Nat.div_mul_le_self (b+2) w
  have hlN : a+2 ≤ ((a+2)/w) * w + w := by
    have hh := Nat.mod_add_div (a+2) w
    have hm := Nat.mod_lt (a+2) hw
    rw [mul_comm w] at hh
    omega
  have hl : (a : ℝ)+2 ≤ (((a+2)/w : ℕ) : ℝ) * (w : ℝ) + (w : ℝ) := by
    exact_mod_cast hlN
  suffices h : (((b+2)/w : ℕ) : ℝ) - (((a+2)/w : ℕ) : ℝ) ≤
      (((b : ℝ)-(a : ℝ))+(w : ℝ))/(w : ℝ) by
    simpa only [add_div, div_self hwR.ne'] using h
  exact (le_div_iff₀ hwR).2 (by nlinarith only [hu, hl])
private theorem divisorsCard_mono_of_dvd {m n : ℕ} (hn : n ≠ 0) (hm : m ∣ n) :
    m.divisors.card ≤ n.divisors.card := by
  apply card_le_card
  intro d hd
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans hm, hn⟩
theorem roughTruncatedWeight_abs_le {P D n : ℕ} (hn : n ≠ 0) :
    |roughTruncatedWeight P D n| ≤ (n.divisors.card : ℝ) := by
  let S := (P.divisors.filter (fun d => d ≤ D)).filter (fun d => d ∣ n)
  have hS : S ⊆ n.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn⟩
  rw [show roughTruncatedWeight P D n = ∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ) by
    rw [roughTruncatedWeight]
    simp only [S, sum_filter]]
  calc
    _ ≤ ∑ d ∈ S, |(ArithmeticFunction.moebius d : ℝ)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le S (fun d => (ArithmeticFunction.moebius d : ℝ)))
    _ ≤ ∑ _d ∈ S, (1 : ℝ) :=
      sum_le_sum (fun d _ => by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d)))
    _ = (S.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast card_le_card hS
theorem roughTriple_weight_diff_abs_le {P D n n₁ n₂ n₃ : ℕ}
    (hn : n ≠ 0) (h₁ : n₁ ∣ n) (h₂ : n₂ ∣ n) (h₃ : n₃ ∣ n) :
    |roughCoprimeWeight P n₁ * roughCoprimeWeight P n₂ * roughCoprimeWeight P n₃ -
      roughTruncatedWeight P D n₁ * roughTruncatedWeight P D n₂ *
        roughTruncatedWeight P D n₃| ≤ 2 * (n.divisors.card : ℝ)^3 := by
  let u := (n.divisors.card : ℝ)
  have hu : 1 ≤ u := by
    have h : 0 < n.divisors.card := card_pos.mpr
      ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn⟩⟩
    change (1 : ℝ) ≤ (n.divisors.card : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt h)
  have ha (j : ℕ) : |roughCoprimeWeight P j| ≤ u := by
    have hj : |roughCoprimeWeight P j| ≤ 1 := by
      unfold roughCoprimeWeight
      split_ifs <;> norm_num
    exact hj.trans hu
  have hb (j : ℕ) (hj : j ∣ n) : |roughTruncatedWeight P D j| ≤ u := by
    have hpos := Nat.pos_of_dvd_of_pos hj (Nat.pos_of_ne_zero hn)
    exact (roughTruncatedWeight_abs_le hpos.ne').trans
      (by change (j.divisors.card : ℝ) ≤ (n.divisors.card : ℝ)
          exact_mod_cast divisorsCard_mono_of_dvd hn hj)
  have hmul {f : ℕ → ℝ} (h : ∀ j ∈ ({n₁, n₂, n₃} : Finset ℕ), |f j| ≤ u) :
      |f n₁ * f n₂ * f n₃| ≤ u^3 := by
    rw [abs_mul, abs_mul, pow_succ, pow_two]
    exact mul_le_mul
      (mul_le_mul (h n₁ (by simp)) (h n₂ (by simp)) (abs_nonneg _) (by linarith))
      (h n₃ (by simp)) (abs_nonneg _) (by positivity)
  have hA : |roughCoprimeWeight P n₁ * roughCoprimeWeight P n₂ *
      roughCoprimeWeight P n₃| ≤ u^3 := hmul (fun j _ => ha j)
  have hB : |roughTruncatedWeight P D n₁ * roughTruncatedWeight P D n₂ *
      roughTruncatedWeight P D n₃| ≤ u^3 := by
    apply hmul
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact hb _ h₁
    · exact hb _ h₂
    · exact hb _ h₃
  have htriangle :
      |roughCoprimeWeight P n₁ * roughCoprimeWeight P n₂ * roughCoprimeWeight P n₃ -
        roughTruncatedWeight P D n₁ * roughTruncatedWeight P D n₂ *
          roughTruncatedWeight P D n₃| ≤
      |roughCoprimeWeight P n₁ * roughCoprimeWeight P n₂ * roughCoprimeWeight P n₃| +
        |roughTruncatedWeight P D n₁ * roughTruncatedWeight P D n₂ *
          roughTruncatedWeight P D n₃| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le
      (roughCoprimeWeight P n₁ * roughCoprimeWeight P n₂ * roughCoprimeWeight P n₃)
      (roughTruncatedWeight P D n₁ * roughTruncatedWeight P D n₂ * roughTruncatedWeight P D n₃)
  exact htriangle.trans (by change _ ≤ 2*u^3; linarith)
theorem relativeCell_compare_of_away {t n n' b b' : ℝ} (ht : 1 ≤ t)
    (hn : 0 ≤ n) (hb : 0 ≤ b)
    (hn₁ : n ≤ t*n') (hn₂ : n' ≤ t*n) (hb₁ : b ≤ t*b') (hb₂ : b' ≤ t*b)
    (haway : t^2*n < b ∨ t^2*b < n) :
    (n ≤ b ↔ n' ≤ b') ∧ (n < b ↔ n' < b') := by
  have ht₀ : 0 < t := by linarith
  have ht₂ : 1 ≤ t^2 := by nlinarith
  rcases haway with hlo | hhi
  · have hnb : n < b :=
      (by simpa using mul_le_mul_of_nonneg_right ht₂ hn : n ≤ t^2*n).trans_lt hlo
    have hnb' : n' < b' := by
      apply hn₂.trans_lt
      apply (mul_lt_mul_iff_right₀ ht₀).1
      have h := hlo.trans_le hb₁
      rwa [show t * (t*n) = t^2*n by ring]
    exact ⟨iff_of_true hnb.le hnb'.le, iff_of_true hnb hnb'⟩
  · have hbn : b < n :=
      (by simpa using mul_le_mul_of_nonneg_right ht₂ hb : b ≤ t^2*b).trans_lt hhi
    have hbn' : b' < n' := by
      apply hb₂.trans_lt
      apply (mul_lt_mul_iff_right₀ ht₀).1
      have h := hhi.trans_le hn₁
      rwa [show t * (t*b) = t^2*b by ring]
    exact ⟨iff_of_false (not_le_of_gt hbn) (not_le_of_gt hbn'),
      iff_of_false hbn.not_gt hbn'.not_gt⟩
private def originalTypeIIIHardShell (x Y : ℝ) (n q : ℕ) : Prop :=
  x < (n : ℝ) ∧ (n : ℝ) ≤ Y ∧ q^5 ≤ n^2 ∧ n < q^3
theorem originalTypeIIIHardMark_agrees_of_away {n n' q q' : ℕ} {t : ℝ} (ht : 1 ≤ t)
    (h₅ : (q : ℝ)^5 ≤ t*(q' : ℝ)^5) (h₅' : (q' : ℝ)^5 ≤ t*(q : ℝ)^5)
    (h₂ : (n : ℝ)^2 ≤ t*(n' : ℝ)^2) (h₂' : (n' : ℝ)^2 ≤ t*(n : ℝ)^2)
    (h₃ : (q : ℝ)^3 ≤ t*(q' : ℝ)^3) (h₃' : (q' : ℝ)^3 ≤ t*(q : ℝ)^3)
    (h₁ : (n : ℝ) ≤ t*(n' : ℝ)) (h₁' : (n' : ℝ) ≤ t*(n : ℝ))
    (ha₅ : t^2*(q : ℝ)^5 < (n : ℝ)^2 ∨ t^2*(n : ℝ)^2 < (q : ℝ)^5)
    (ha₃ : t^2*(n : ℝ) < (q : ℝ)^3 ∨ t^2*(q : ℝ)^3 < (n : ℝ)) :
    (q^5 ≤ n^2 ∧ n < q^3) ↔ (q'^5 ≤ n'^2 ∧ n' < q'^3) := by
  have hfive := (relativeCell_compare_of_away ht (by positivity) (by positivity)
    h₅ h₅' h₂ h₂' ha₅).1
  have hthree := (relativeCell_compare_of_away ht (by positivity) (by positivity)
    h₁ h₁' h₃ h₃' ha₃).2
  exact_mod_cast and_congr hfive hthree
private def hardBandResidueWeight (qr : ℕ × ℕ) (n : ℕ) : ℝ :=
  if (n : ZMod (qr.1*qr.2)) = -2 then 1 else 0
private def hardBandPrincipalWeight (qr : ℕ × ℕ) (n : ℕ) : ℝ :=
  if n.Coprime (qr.1*qr.2) then ((qr.1*qr.2).totient : ℝ)⁻¹ else 0
private theorem hardBandResidueWeight_nonneg (qr : ℕ × ℕ) (n : ℕ) :
    0 ≤ hardBandResidueWeight qr n := by
  unfold hardBandResidueWeight
  split_ifs <;> norm_num
private theorem hardBandPrincipalWeight_nonneg (qr : ℕ × ℕ) (n : ℕ) :
    0 ≤ hardBandPrincipalWeight qr n := by
  unfold hardBandPrincipalWeight
  split_ifs <;> positivity
theorem originalHardBand_mass_le (S : Finset (ℕ × ℕ)) (B : ℕ × ℕ → Finset ℕ)
    (a b : ℕ → ℕ)
    (hab : ∀ qr ∈ S, a qr.1 ≤ b qr.1)
    (hw : ∀ qr ∈ S, 0 < qr.1*qr.2)
    (hB : ∀ qr ∈ S, B qr ⊆ Ioc (a qr.1) (b qr.1)) :
    ((∑ qr ∈ S, ∑ n ∈ B qr, hardBandResidueWeight qr n) ≤
       ∑ qr ∈ S, (((b qr.1 : ℝ)-(a qr.1 : ℝ))/((qr.1*qr.2 : ℕ) : ℝ)+1)) ∧
    ((∑ qr ∈ S, ∑ n ∈ B qr, hardBandPrincipalWeight qr n) ≤
      ∑ qr ∈ S, ((b qr.1 : ℝ)-(a qr.1 : ℝ))*((qr.1*qr.2).totient : ℝ)⁻¹) := by
  classical
  constructor
  · apply sum_le_sum
    intro qr hqr
    let C := (B qr).filter (fun n : ℕ => (n : ZMod (qr.1*qr.2)) = -2)
    have hC : C ⊆ (Ioc (a qr.1) (b qr.1)).filter
        (fun n : ℕ => (n : ZMod (qr.1*qr.2)) = -2) := by
      intro n hn
      obtain ⟨hnb, hnc⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hB qr hqr hnb, hnc⟩
    calc
      _ = (C.card : ℝ) := by
        unfold hardBandResidueWeight
        rw [← sum_filter]
        simp [C]
      _ ≤ (((Ioc (a qr.1) (b qr.1)).filter
          (fun n : ℕ => (n : ZMod (qr.1*qr.2)) = -2)).card : ℝ) := by
        exact_mod_cast card_le_card hC
      _ ≤ _ := markedHardInterval_card_le (hab qr hqr) (hw qr hqr)
  · apply sum_le_sum
    intro qr hqr
    let φ := ((qr.1*qr.2).totient : ℝ)⁻¹
    have hφ : 0 ≤ φ := by dsimp [φ]; positivity
    have hcount : ((B qr).card : ℝ) ≤ (b qr.1 : ℝ)-(a qr.1 : ℝ) := by
      rw [← Nat.cast_sub (hab qr hqr), ← Nat.card_Ioc]
      exact_mod_cast card_le_card (hB qr hqr)
    calc
      _ ≤ ∑ _n ∈ B qr, φ := sum_le_sum fun n _ => by
        unfold hardBandPrincipalWeight
        split_ifs <;> first | exact le_rfl | exact hφ
      _ = ((B qr).card : ℝ)*φ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount hφ
private theorem norm_signedWeightedSigmaSum_sq_le {ι : Type*} {κ : ι → Type*}
    (S : Finset ι) (B : (i : ι) → Finset (κ i)) (μ : (i : ι) → κ i → ℝ)
    (F : (i : ι) → κ i → ℂ) (hμ : ∀ i ∈ S, ∀ j ∈ B i, 0 ≤ μ i j) :
    ‖∑ i ∈ S, ∑ j ∈ B i, (μ i j : ℂ)*F i j‖^2 ≤
      (∑ i ∈ S, ∑ j ∈ B i, μ i j) *
        (∑ i ∈ S, ∑ j ∈ B i, μ i j * ‖F i j‖^2) := by
  classical
  simp only [Finset.sum_sigma']
  let T := S.sigma B
  let w (ij : Sigma κ) := μ ij.1 ij.2
  let G (ij : Sigma κ) := F ij.1 ij.2
  have hw (ij : Sigma κ) (hij : ij ∈ T) : 0 ≤ w ij := by
    obtain ⟨hi, hj⟩ := mem_sigma.mp hij
    exact hμ ij.1 hi ij.2 hj
  have hNorm : ‖∑ ij ∈ T, (w ij : ℂ) * G ij‖ ≤ ∑ ij ∈ T, w ij * ‖G ij‖ := by
    calc
      _ ≤ ∑ ij ∈ T, ‖(w ij : ℂ)*G ij‖ := norm_sum_le _ _
      _ = _ := sum_congr rfl (fun ij hij => by
        rw [norm_mul, Complex.norm_of_nonneg (hw ij hij)])
  exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans
    (sum_sq_le_sum_mul_sum_of_sq_le_mul T hw
      (fun ij hij => mul_nonneg (hw ij hij) (sq_nonneg _))
      (fun ij _ => le_of_eq (by ring)))
theorem originalHardBand_discrepancy_sq_le (S : Finset (ℕ × ℕ))
    (B : ℕ × ℕ → Finset ℕ) (F : (ℕ × ℕ) → ℕ → ℂ) (a b : ℕ → ℕ)
    (hab : ∀ qr ∈ S, a qr.1 ≤ b qr.1)
    (hw : ∀ qr ∈ S, 0 < qr.1*qr.2)
    (hB : ∀ qr ∈ S, B qr ⊆ Ioc (a qr.1) (b qr.1)) :
    let M₀ := ∑ qr ∈ S, (((b qr.1 : ℝ)-(a qr.1 : ℝ))/((qr.1*qr.2 : ℕ) : ℝ)+1)
    let M₁ := ∑ qr ∈ S, ((b qr.1 : ℝ)-(a qr.1 : ℝ))*((qr.1*qr.2).totient : ℝ)⁻¹
    let V₀ := ∑ qr ∈ S, ∑ n ∈ B qr, hardBandResidueWeight qr n * ‖F qr n‖^2
    let V₁ := ∑ qr ∈ S, ∑ n ∈ B qr, hardBandPrincipalWeight qr n * ‖F qr n‖^2
    ‖∑ qr ∈ S, ∑ n ∈ B qr,
      ((hardBandResidueWeight qr n : ℂ)-(hardBandPrincipalWeight qr n : ℂ)) * F qr n‖^2 ≤
      2*(M₀*V₀+M₁*V₁) := by
  let H₀ := ∑ qr ∈ S, ∑ n ∈ B qr, (hardBandResidueWeight qr n : ℂ)*F qr n
  let H₁ := ∑ qr ∈ S, ∑ n ∈ B qr, (hardBandPrincipalWeight qr n : ℂ)*F qr n
  let M₀ := ∑ qr ∈ S, (((b qr.1 : ℝ)-(a qr.1 : ℝ))/((qr.1*qr.2 : ℕ) : ℝ)+1)
  let M₁ := ∑ qr ∈ S, ((b qr.1 : ℝ)-(a qr.1 : ℝ))*((qr.1*qr.2).totient : ℝ)⁻¹
  let V₀ := ∑ qr ∈ S, ∑ n ∈ B qr, hardBandResidueWeight qr n * ‖F qr n‖^2
  let V₁ := ∑ qr ∈ S, ∑ n ∈ B qr, hardBandPrincipalWeight qr n * ‖F qr n‖^2
  have hv₀ : 0 ≤ V₀ := sum_nonneg fun qr _ => sum_nonneg fun n _ =>
    mul_nonneg (hardBandResidueWeight_nonneg qr n) (sq_nonneg _)
  have hv₁ : 0 ≤ V₁ := sum_nonneg fun qr _ => sum_nonneg fun n _ =>
    mul_nonneg (hardBandPrincipalWeight_nonneg qr n) (sq_nonneg _)
  obtain ⟨hm₀, hm₁⟩ := originalHardBand_mass_le S B a b hab hw hB
  have h₀ : ‖H₀‖^2 ≤ M₀*V₀ :=
    (norm_signedWeightedSigmaSum_sq_le S B hardBandResidueWeight F
      (fun qr _ n _ => hardBandResidueWeight_nonneg qr n)).trans
      (mul_le_mul_of_nonneg_right hm₀ hv₀)
  have h₁ : ‖H₁‖^2 ≤ M₁*V₁ :=
    (norm_signedWeightedSigmaSum_sq_le S B hardBandPrincipalWeight F
      (fun qr _ n _ => hardBandPrincipalWeight_nonneg qr n)).trans
      (mul_le_mul_of_nonneg_right hm₁ hv₁)
  change ‖∑ qr ∈ S, ∑ n ∈ B qr,
    ((hardBandResidueWeight qr n : ℂ)-(hardBandPrincipalWeight qr n : ℂ))*F qr n‖^2 ≤
      2*(M₀*V₀+M₁*V₁)
  simp only [sub_mul, sum_sub_distrib]
  change ‖H₀-H₁‖^2 ≤ 2*(M₀*V₀+M₁*V₁)
  calc
    _ ≤ (‖H₀‖+‖H₁‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    _ ≤ 2*(‖H₀‖^2+‖H₁‖^2) := by nlinarith only [sq_nonneg (‖H₀‖-‖H₁‖)]
    _ ≤ _ := by linarith
private def roughShortTupleProduct (v : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  v.1 * v.2.1 * v.2.2.1 * v.2.2.2
private def roughShortMobiusAtom (α : ℕ → ℂ) (v : ℕ × ℕ × ℕ × ℕ) : ℂ :=
  α v.1 * (ArithmeticFunction.moebius v.2.1 : ℂ) *
    (ArithmeticFunction.moebius v.2.2.1 : ℂ) *
    (ArithmeticFunction.moebius v.2.2.2 : ℂ)
private def roughShortMobiusCoefficient (T : Finset (ℕ × ℕ × ℕ × ℕ))
    (α : ℕ → ℂ) (s : ℕ) : ℂ :=
  ∑ v ∈ T.filter (fun v => roughShortTupleProduct v = s), roughShortMobiusAtom α v
private theorem norm_moebius_complex_le_one (d : ℕ) :
    ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp [h]
private theorem roughShortTupleProduct_fiber_card_le
    (T : Finset (ℕ × ℕ × ℕ × ℕ)) {s : ℕ} (hs : s ≠ 0) :
    (T.filter (fun v => roughShortTupleProduct v = s)).card ≤ s.divisors.card^3 := by
  let U := T.filter (fun v => roughShortTupleProduct v = s)
  let V := s.divisors ×ˢ (s.divisors ×ˢ s.divisors)
  suffices h : U.card ≤ V.card by
    simpa only [U, V, card_product, pow_succ, pow_zero, one_mul, Nat.mul_assoc] using h
  apply card_le_card_of_injOn Prod.snd
  · intro v hv
    have hs' := (mem_filter.mp (show v ∈ U from hv)).2
    have h₁ : v.2.1 ∣ s := ⟨v.1 * v.2.2.1 * v.2.2.2, by
      rw [← hs', roughShortTupleProduct]; ac_rfl⟩
    have h₂ : v.2.2.1 ∣ s := ⟨v.1 * v.2.1 * v.2.2.2, by
      rw [← hs', roughShortTupleProduct]; ac_rfl⟩
    have h₃ : v.2.2.2 ∣ s := ⟨v.1 * v.2.1 * v.2.2.1, by
      rw [← hs', roughShortTupleProduct]; ac_rfl⟩
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h₁, hs⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h₂, hs⟩, Nat.mem_divisors.mpr ⟨h₃, hs⟩⟩⟩
  · intro u hu v hv huv
    obtain ⟨m, d⟩ := u
    obtain ⟨m', d'⟩ := v
    change d = d' at huv
    subst d'
    let p := d.1*d.2.1*d.2.2
    have hm : m*p = s := by
      have h := (mem_filter.mp (show (m,d) ∈ U from hu)).2
      simpa only [p, roughShortTupleProduct, Nat.mul_assoc] using h
    have hm' : m'*p = s := by
      have h := (mem_filter.mp (show (m',d) ∈ U from hv)).2
      simpa only [p, roughShortTupleProduct, Nat.mul_assoc] using h
    have hp : p ≠ 0 := by
      intro he
      rw [he, mul_zero] at hm
      exact hs hm.symm
    rw [mul_right_cancel₀ hp (hm.trans hm'.symm)]
theorem roughShortMobiusCoefficient_norm_le
    (T : Finset (ℕ × ℕ × ℕ × ℕ)) (α : ℕ → ℂ) (k : ℕ) {s : ℕ} (hs : s ≠ 0)
    {C : ℝ} (hC : 0 ≤ C) (hα : ∀ m, ‖α m‖ ≤ C*(m.divisors.card : ℝ)^k) :
    ‖roughShortMobiusCoefficient T α s‖ ≤ C*(s.divisors.card : ℝ)^(k+3) := by
  let U := T.filter (fun v => roughShortTupleProduct v = s)
  let W := C*(s.divisors.card : ℝ)^k
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hcard : (U.card : ℝ) ≤ (s.divisors.card : ℝ)^3 := by
    exact_mod_cast roughShortTupleProduct_fiber_card_le T hs
  have hterm (v : ℕ × ℕ × ℕ × ℕ) (hv : v ∈ U) : ‖roughShortMobiusAtom α v‖ ≤ W := by
    have hprod := (mem_filter.mp hv).2
    have hm : v.1 ∣ s := ⟨v.2.1*v.2.2.1*v.2.2.2, by
      rw [← hprod, roughShortTupleProduct]; ac_rfl⟩
    have hτ : (v.1.divisors.card : ℝ) ≤ (s.divisors.card : ℝ) := by
      exact_mod_cast divisorsCard_mono_of_dvd hs hm
    have ha : ‖α v.1‖ ≤ W := (hα _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ k) hC)
    have h₁ := mul_le_mul ha (norm_moebius_complex_le_one v.2.1) (norm_nonneg _) hW
    simp only [mul_one] at h₁
    have h₂ := mul_le_mul h₁ (norm_moebius_complex_le_one v.2.2.1) (norm_nonneg _) hW
    simp only [mul_one] at h₂
    have h₃ := mul_le_mul h₂ (norm_moebius_complex_le_one v.2.2.2) (norm_nonneg _) hW
    simpa only [roughShortMobiusAtom, norm_mul, mul_one] using h₃
  calc
    _ ≤ ∑ v ∈ U, ‖roughShortMobiusAtom α v‖ := norm_sum_le _ _
    _ ≤ ∑ _v ∈ U, W := sum_le_sum hterm
    _ = (U.card : ℝ)*W := by simp
    _ ≤ (s.divisors.card : ℝ)^3*W := mul_le_mul_of_nonneg_right hcard hW
    _ = _ := by dsimp [W]; rw [pow_add]; ring
theorem hardBandWeights_cast_sub_eq (qr : ℕ × ℕ) (n : ℕ) :
    (hardBandResidueWeight qr n : ℂ)-(hardBandPrincipalWeight qr n : ℂ) =
      ((if (n : ZMod (qr.1*qr.2)) = -2 then (1 : ℂ) else 0) -
        (if n.Coprime (qr.1*qr.2) then ((qr.1*qr.2).totient : ℂ)⁻¹ else 0)) := by
  unfold hardBandResidueWeight hardBandPrincipalWeight
  split_ifs <;> push_cast <;> rfl
theorem originalHardBand_secondMoments_le (S : Finset (ℕ × ℕ))
    (B : ℕ × ℕ → Finset ℕ) (F : (ℕ × ℕ) → ℕ → ℂ) (N a b : ℕ)
    (hB : ∀ qr ∈ S, B qr ⊆ Ioc 0 N) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ qr ∈ S, ∀ n ∈ B qr,
      ‖F qr n‖^2 ≤ C*((n.divisors.card : ℝ)^a*((qr.1*qr.2).divisors.card : ℝ)^b)) :
    ((∑ qr ∈ S, ∑ n ∈ B qr, hardBandResidueWeight qr n * ‖F qr n‖^2) ≤
      C * ∑ n ∈ Ioc 0 N, (n.divisors.card : ℝ)^a * ((n+2).divisors.card : ℝ)^(b+2)) ∧
    ((∑ qr ∈ S, ∑ n ∈ B qr, hardBandPrincipalWeight qr n * ‖F qr n‖^2) ≤
      C * (∑ qr ∈ S, ((qr.1*qr.2).divisors.card : ℝ)^b *
        ((qr.1*qr.2).totient : ℝ)⁻¹) * (∑ n ∈ Ioc 0 N, (n.divisors.card : ℝ)^a)) := by
  classical
  let W (qr : ℕ × ℕ) (n : ℕ) :=
    (n.divisors.card : ℝ)^a * ((qr.1*qr.2).divisors.card : ℝ)^b
  have hEnvelope (μ : (ℕ × ℕ) → ℕ → ℝ) (hμ : ∀ qr n, 0 ≤ μ qr n) :
      (∑ qr ∈ S, ∑ n ∈ B qr, μ qr n * ‖F qr n‖^2) ≤
        C * ∑ qr ∈ S, ∑ n ∈ Ioc 0 N, μ qr n * W qr n := by
    rw [mul_sum]
    apply sum_le_sum
    intro qr hqr
    calc
      _ ≤ ∑ n ∈ B qr, C*(μ qr n * W qr n) := by
        apply sum_le_sum
        intro n hn
        calc
          _ ≤ μ qr n * (C * W qr n) := mul_le_mul_of_nonneg_left (hF qr hqr n hn) (hμ qr n)
          _ = _ := by ring
      _ = C * ∑ n ∈ B qr, μ qr n * W qr n := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (hB qr hqr) (fun n _ _ =>
          mul_nonneg (hμ qr n) (by dsimp [W]; positivity))) hC
  have hmarked (n : ℕ) :
      (∑ qr ∈ S, hardBandResidueWeight qr n * W qr n) ≤
        (n.divisors.card : ℝ)^a * ((n+2).divisors.card : ℝ)^(b+2) := by
    let U := S.filter (fun qr => qr.1*qr.2 ∣ n+2)
    let V := (n+2).divisors ×ˢ (n+2).divisors
    have hU : U ⊆ V := by
      intro qr hqr
      have hd := (mem_filter.mp hqr).2
      have hq : qr.1 ∣ qr.1*qr.2 := ⟨qr.2, rfl⟩
      have hr : qr.2 ∣ qr.1*qr.2 := ⟨qr.1, Nat.mul_comm _ _⟩
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hq.trans hd, by omega⟩,
        Nat.mem_divisors.mpr ⟨hr.trans hd, by omega⟩⟩
    have hcount : (U.card : ℝ) ≤ ((n+2).divisors.card : ℝ)^2 := by
      have h := card_le_card hU
      simp only [V, card_product, ← pow_two] at h
      exact_mod_cast h
    calc
      _ = ∑ qr ∈ U, W qr n := by
        simp only [U, sum_filter]
        apply sum_congr rfl
        intro qr _
        simp only [hardBandResidueWeight, markedHardResidue_iff_dvd, ite_mul, one_mul, zero_mul]
      _ ≤ ∑ _qr ∈ U, (n.divisors.card : ℝ)^a*((n+2).divisors.card : ℝ)^b := by
        apply sum_le_sum
        intro qr hqr
        have hd := (mem_filter.mp hqr).2
        have hτ : ((qr.1*qr.2).divisors.card : ℝ) ≤ ((n+2).divisors.card : ℝ) := by
          exact_mod_cast divisorsCard_mono_of_dvd (by omega : n+2 ≠ 0) hd
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ b) (by positivity)
      _ = (U.card : ℝ)*((n.divisors.card : ℝ)^a*((n+2).divisors.card : ℝ)^b) := by simp
      _ ≤ ((n+2).divisors.card : ℝ)^2 *
          ((n.divisors.card : ℝ)^a*((n+2).divisors.card : ℝ)^b) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = _ := by rw [pow_add]; ring
  let H := ∑ qr ∈ S, ((qr.1*qr.2).divisors.card : ℝ)^b*((qr.1*qr.2).totient : ℝ)⁻¹
  have hprincipal (n : ℕ) :
      (∑ qr ∈ S, hardBandPrincipalWeight qr n * W qr n) ≤ H*(n.divisors.card : ℝ)^a := by
    rw [show H*(n.divisors.card : ℝ)^a =
      ∑ qr ∈ S, (((qr.1*qr.2).divisors.card : ℝ)^b*((qr.1*qr.2).totient : ℝ)⁻¹) *
         (n.divisors.card : ℝ)^a by rw [← sum_mul]]
    apply sum_le_sum
    intro qr hqr
    have ht : hardBandPrincipalWeight qr n ≤ ((qr.1*qr.2).totient : ℝ)⁻¹ := by
      unfold hardBandPrincipalWeight
      split_ifs <;> first | exact le_rfl | positivity
    calc
      _ ≤ ((qr.1*qr.2).totient : ℝ)⁻¹ * W qr n :=
        mul_le_mul_of_nonneg_right ht (by dsimp [W]; positivity)
      _ = _ := by dsimp [W]; ring
  constructor
  · calc
      _ ≤ C * ∑ qr ∈ S, ∑ n ∈ Ioc 0 N, hardBandResidueWeight qr n * W qr n :=
        hEnvelope hardBandResidueWeight hardBandResidueWeight_nonneg
      _ = C * ∑ n ∈ Ioc 0 N, ∑ qr ∈ S, hardBandResidueWeight qr n * W qr n := by
        rw [sum_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => hmarked n) hC
  · calc
      _ ≤ C * ∑ qr ∈ S, ∑ n ∈ Ioc 0 N, hardBandPrincipalWeight qr n * W qr n :=
        hEnvelope hardBandPrincipalWeight hardBandPrincipalWeight_nonneg
      _ = C * ∑ n ∈ Ioc 0 N, ∑ qr ∈ S, hardBandPrincipalWeight qr n * W qr n := by
        rw [sum_comm]
      _ ≤ C * ∑ n ∈ Ioc 0 N, H*(n.divisors.card : ℝ)^a :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => hprincipal n) hC
      _ = _ := by rw [← mul_sum]; change C*(H*_) = C*H*_; ring
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardOriginalAsymptotic -/
section
noncomputable section
open Finset Filter
open AnalyticNumberTheory.Mertens
open H1Transfer.TwoDivisor
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Topology
namespace H1Tail.TypeIII
private def roughSiftingPrimeProduct (z : ℝ) : ℕ :=
  ∏ p ∈ (primesUpTo ⌊z⌋₊).filter (fun p : ℕ => (p : ℝ) < z), p
theorem originalHardBand_dyadic_endpointSums_le
    (S : Finset (ℕ × ℕ)) (a b : ℕ → ℕ)
    {Q R : ℕ} (hQ : 0 < Q) (hR : 0 < R)
    (hS : S ⊆ (Ioc Q (2*Q)) ×ˢ (Ico R (2*R)))
    {H : ℝ} (hH : 0 ≤ H) (hWidth : ∀ qr ∈ S, ((b qr.1 : ℝ)-(a qr.1 : ℝ)) ≤ H) :
    ((∑ qr ∈ S, (((b qr.1 : ℝ)-(a qr.1 : ℝ))/((qr.1*qr.2 : ℕ) : ℝ)+1)) ≤
      H+((Q*R : ℕ) : ℝ)) ∧
    ((∑ qr ∈ S, ((b qr.1 : ℝ)-(a qr.1 : ℝ))*((qr.1*qr.2).totient : ℝ)⁻¹) ≤
      H * ∑ qr ∈ S, ((qr.1*qr.2).totient : ℝ)⁻¹) := by
  have hprod : ∀ qr ∈ S, Q*R ≤ qr.1*qr.2 := by
    intro qr hqr
    obtain ⟨hq, hr⟩ := mem_product.mp (hS hqr)
    exact Nat.mul_le_mul (mem_Ioc.mp hq).1.le (mem_Ico.mp hr).1
  have hQR : 0 < Q*R := Nat.mul_pos hQ hR
  have hQRreal : 0 < ((Q*R : ℕ) : ℝ) := by exact_mod_cast hQR
  have hcard : (S.card : ℝ) ≤ ((Q*R : ℕ) : ℝ) := by
    exact_mod_cast (by
      simpa only [card_product, Nat.card_Ioc, Nat.card_Ico, show 2*Q-Q = Q by omega,
        show 2*R-R = R by omega] using (card_le_card hS) : S.card ≤ Q*R)
  have hRecip :
      (∑ qr ∈ S, (1 : ℝ)/((qr.1*qr.2 : ℕ) : ℝ)) ≤ 1 := by
    calc
      _ ≤ ∑ _qr ∈ S, (1 : ℝ)/((Q*R : ℕ) : ℝ) := by
        apply sum_le_sum
        intro qr hqr
        exact one_div_le_one_div_of_le hQRreal (by exact_mod_cast hprod qr hqr)
      _ = (S.card : ℝ)*(1 / ((Q*R : ℕ) : ℝ)) := by simp
      _ ≤ ((Q*R : ℕ) : ℝ)*(1 / ((Q*R : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 := by field_simp
  constructor
  · calc
       _ ≤ ∑ qr ∈ S, (H/((qr.1*qr.2 : ℕ) : ℝ)+1) := by
        apply sum_le_sum
        intro qr hqr
        exact add_le_add_left
          (div_le_div_of_nonneg_right (hWidth qr hqr) (Nat.cast_nonneg _)) 1
      _ = H*(∑ qr ∈ S, (1 : ℝ)/((qr.1*qr.2 : ℕ) : ℝ)) + (S.card : ℝ) := by
        rw [mul_sum, sum_add_distrib]
        simp only [mul_one_div, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by simpa using add_le_add (mul_le_mul_of_nonneg_left hRecip hH) hcard
  · rw [mul_sum]
    exact sum_le_sum fun qr hqr => mul_le_mul_of_nonneg_right (hWidth qr hqr) (by positivity)
private theorem hardOriginal_log_aux {x : ℝ} (hx : 1 ≤ x) (hlog : 1 ≤ Real.log x) :
    1+Real.log (4*x) ≤ (2+Real.log 4)*Real.log x := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have h4 : 0 ≤ 1+Real.log (4 : ℝ) := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hm : 1+Real.log (4 : ℝ) ≤ (1+Real.log (4 : ℝ))*Real.log x := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog h4
  rw [Real.log_mul (by norm_num) hx₀.ne']
  linarith only [hm]
section
theorem eventually_originalRoughReplacement_logSaving (hJoint : MovingData)
    (η : ℝ) (hη : 0 < η) (A a b k : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ (ι : Type) (T : Finset ι) (n : ι → ℕ) (F G : ι → ℂ),
      let N := ⌊2*x⌋₊
      let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
      let E := truncationExceptions P ⌊x^η⌋₊ N
      (∀ i ∈ T, n i ∉ E → F i = G i) →
      (∀ m ∈ E, (∑ i ∈ T.filter (fun i => n i = m), ‖F i-G i‖) ≤
        (C₀*(Real.log x)^k)*((m.divisors.card : ℝ)^a*((m+2).divisors.card : ℝ)^b)) →
      ‖(∑ i ∈ T, F i)-(∑ i ∈ T, G i)‖ ≤ C*x/(Real.log x)^A :=
  hJoint.replace η hη A a b k C₀ hC₀
end
private theorem originalMixedDivisorMoment_le (N a b : ℕ) :
    let K := max (2^(4*a)-1) (2^(4*b)-1)
    (∑ n ∈ Ioc 0 N, (n.divisors.card : ℝ)^a*((n+2).divisors.card : ℝ)^b) ≤
      ((N : ℝ)+2) * (1+Real.log ((N : ℝ)+2))^K := by
  let K := max (2^(4*a)-1) (2^(4*b)-1)
  let W := 1+Real.log ((N : ℝ)+2)
  have hW : 1 ≤ W := by
    dsimp only [W]
    linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N] : (1 : ℝ) ≤ (N : ℝ)+2)]
  have hp : 1 ≤ W^K := by
    simpa only [one_pow] using (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hW K)
  have hW₀ : 0 ≤ W := zero_le_one.trans hW
  have hS := markedDivisorWeights_exceptional_set_sq_le (Ioc 0 N) (by exact Subset.rfl) a b
  dsimp only at hS
  rw [Nat.card_Ioc, Nat.sub_zero] at hS
  change _ ≤ (N+2 : ℝ)*W^K
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ (N : ℝ)*((N : ℝ)+2)*W^K := hS
    _ ≤ ((N : ℝ)+2)*((N : ℝ)+2)*(W^K * W^K) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ W^K)
      · positivity
      · positivity
    _ = _ := by ring
private theorem originalDyadicPairs_totientDivisorMass_le (S : Finset (ℕ × ℕ)) (b : ℕ)
    {X : ℝ} (hX : 1 ≤ X)
    (hS : ∀ qr ∈ S, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ X) :
    (∑ qr ∈ S, ((qr.1*qr.2).divisors.card : ℝ)^b *((qr.1*qr.2).totient : ℝ)⁻¹) ≤
      (1+Real.log X)^(2^(b+3)) := by
  let w (qr : ℕ × ℕ) := qr.1*qr.2
  let V := S.image w
  let p (u : ℕ) := (u.divisors.card : ℝ)^(b+1)/(u : ℝ)
  have hV (u : ℕ) (hu : u ∈ V) : 0 < u ∧ (u : ℝ) ≤ X := by
    obtain ⟨qr,hqr,rfl⟩ := mem_image.mp hu
    exact hS qr hqr
  have hCard (u : ℕ) (hu : u ∈ V) :
      ((S.filter fun qr => w qr = u).card : ℝ) ≤ (u.divisors.card : ℝ)^2 := by
    have hs : (S.filter fun qr => w qr = u) ⊆ u.divisors ×ˢ u.divisors := by
      intro qr hqr
      have hw : qr.1*qr.2 = u := (mem_filter.mp hqr).2
      have hd₁ : qr.1 ∣ u := ⟨qr.2, hw.symm⟩
      have hd₂ : qr.2 ∣ u := ⟨qr.1, by rw [← hw, Nat.mul_comm]⟩
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁, (hV u hu).1.ne'⟩,
        Nat.mem_divisors.mpr ⟨hd₂, (hV u hu).1.ne'⟩⟩
    have h := card_le_card hs
    rw [card_product, ← pow_two] at h
    exact_mod_cast h
  have hpoint (qr : ℕ × ℕ) (hqr : qr ∈ S) :
      ((qr.1*qr.2).divisors.card : ℝ)^b *((qr.1*qr.2).totient : ℝ)⁻¹ ≤ p (w qr) := by
    have hv := (hS qr hqr).1.ne'
    have ht : (((qr.1*qr.2).totient : ℕ) : ℝ)⁻¹ ≤
        ((qr.1*qr.2).divisors.card : ℝ)/((qr.1*qr.2 : ℕ) : ℝ) := by
      simpa only [fouvryTau_order_one hv, Nat.cast_one, mul_one, fouvryTau_two, one_div] using
        fouvryTau_div_totient_le 1 (qr.1*qr.2)
    calc
      _ ≤ ((qr.1*qr.2).divisors.card : ℝ)^b*
          (((qr.1*qr.2).divisors.card : ℝ)/((qr.1*qr.2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by simp only [p, w, pow_succ, div_eq_mul_inv, mul_assoc]
  calc
    _ ≤ ∑ qr ∈ S, p (w qr) := sum_le_sum hpoint
    _ = ∑ u ∈ V, ∑ qr ∈ S.filter (fun qr => w qr = u), p u :=
      (sum_fiberwise_of_maps_to' (fun _ hqr => mem_image_of_mem w hqr) p).symm
    _ = ∑ u ∈ V, ((S.filter fun qr => w qr = u).card : ℝ)*p u := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ V, (u.divisors.card : ℝ)^(b+3)/(u : ℝ) := by
      apply sum_le_sum
      intro u hu
      calc
        _ ≤ (u.divisors.card : ℝ)^2*p u :=
          mul_le_mul_of_nonneg_right (hCard u hu) (by dsimp only [p]; positivity)
        _ = _ := by
          rw [show b+3 = 2+(b+1) by omega, pow_add]
          simp only [p, div_eq_mul_inv, mul_assoc]
    _ ≤ ∑ u ∈ Ioc 0 ⌊X⌋₊, (fouvryTau (2^(b+3)) u : ℝ)/(u : ℝ) := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg
        (fun u hu => mem_Ioc.mpr ⟨(hV u hu).1, Nat.le_floor (hV u hu).2⟩)
        (fun _ _ _ => by positivity))
      apply sum_le_sum
      intro u hu
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [← fouvryTau_two]
      exact_mod_cast fouvryTau_pow_le 2 (b+3) (hV u hu).1.ne'
    _ ≤ _ := sum_fouvryTau_div_le_real _ hX
private theorem eventually_power_le_originalHardBandWidth (θ : ℝ) (hθ : θ < 1) (J : ℕ) :
    ∀ᶠ x : ℝ in atTop, x^θ ≤ x/(Real.log x)^J := by
  obtain ⟨W, hW, hPower⟩ := powerSaving_absorbs_logLoss (sub_pos.mpr hθ) (J+1) 0
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop W] with x hx hlog hlogW
  let L := Real.log x
  let L₁ := 1+L
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hL : 0 < L := by dsimp only [L]; linarith
  have hL₁ : 0 < L₁ := by dsimp [L₁]; positivity
  have hlim : x^θ ≤ W*x/L₁^(J+1) := by
    simpa only [L₁, L, show 1-(1-θ) = θ by ring, pow_zero, mul_one] using hPower (x := x) hx
  refine hlim.trans ?_
  apply (div_le_div_iff₀ (pow_pos hL₁ _) (pow_pos hL _)).2
  have hp : L^J ≤ L₁^J := pow_le_pow_left₀ hL.le (by dsimp [L₁]; linarith) _
  have hw : W ≤ L₁ := by dsimp [L₁, L]; linarith
  calc
    W*x*L^J = x*(W*L^J) := by ring
    _ ≤ x*(L₁*L₁^J) := mul_le_mul_of_nonneg_left
      (mul_le_mul hw hp (by positivity) hL₁.le) hx₀.le
    _ = x*L₁^(J+1) := by rw [pow_succ]; ring
theorem eventually_originalHardBand_discrepancy_logSaving
    (θ : ℝ) (hθ : θ < 1) (A u v d : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ J : ℕ, ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∀ (Q R : ℕ) (S : Finset (ℕ × ℕ)) (B : ℕ × ℕ → Finset ℕ)
        (F : (ℕ × ℕ) → ℕ → ℂ) (a b : ℕ → ℕ),
        0 < Q → 0 < R → ((Q*R : ℕ) : ℝ) ≤ x^θ →
        S ⊆ (Ioc Q (2*Q)) ×ˢ (Ico R (2*R)) →
        (∀ qr ∈ S, a qr.1 ≤ b qr.1) →
        (∀ qr ∈ S, (b qr.1 : ℝ)-(a qr.1 : ℝ) ≤ x/(Real.log x)^J) →
        (∀ qr ∈ S, B qr ⊆ Ioc (a qr.1) (b qr.1)) →
        (∀ qr ∈ S, B qr ⊆ Ioc 0 ⌊2*x⌋₊) →
        (∀ qr ∈ S, ∀ n ∈ B qr, ‖F qr n‖^2 ≤
          (C₀*(Real.log x)^d)*((n.divisors.card : ℝ)^u*((qr.1*qr.2).divisors.card : ℝ)^v)) →
        ‖∑ qr ∈ S, ∑ n ∈ B qr,
          ((if (n : ZMod (qr.1*qr.2)) = -2 then (1 : ℂ) else 0) -
            (if n.Coprime (qr.1*qr.2) then ((qr.1*qr.2).totient : ℂ)⁻¹ else 0)) * F qr n‖
          ≤ C*x/(Real.log x)^A := by
  let K := max (2^(4*u)-1) (2^(4*(v+2))-1)
  let P := 2^(v+3)
  let E := K+P+8+d
  let J := A*2+E
  let D := 2+Real.log (4 : ℝ)
  let C := Real.sqrt (24*(C₀+1)*D^E)
  have hD : 0 < D := by dsimp [D]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨J,C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    eventually_power_le_originalHardBandWidth θ hθ J]
    with x hx hlog hPower Q R S B F a b hQ hR hQR hS hab hWidth hB₁ hB₂ hF
  let L := Real.log x
  let X := 4*x
  let U := 1+Real.log X
  let H := x/L^J
  let N := ⌊2*x⌋₊
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hL : 0 < L := by dsimp only [L]; linarith
  have hX : 1 ≤ X := by dsimp [X]; linarith
  have hU : 1 ≤ U := by dsimp [U]; linarith [Real.log_nonneg hX]
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hLU : L ≤ U := by
    dsimp [L, U, X]
    rw [Real.log_mul (by norm_num) hx₀.ne']
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hBase : U ≤ D*L := hardOriginal_log_aux hx hlog
  have hN : (N : ℝ) ≤ 2*x := Nat.floor_le (by positivity)
  have hN₂ : (N : ℝ)+2 ≤ X := by dsimp [X]; linarith
  have hQRx : ((Q*R : ℕ) : ℝ) ≤ x := hQR.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hθ.le)
  have hQRH : ((Q*R : ℕ) : ℝ) ≤ H := hQR.trans hPower
  have hmod (qr : ℕ × ℕ) (hqr : qr ∈ S) :
      0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ X := by
    obtain ⟨hq, hr⟩ := mem_product.mp (hS hqr)
    have hqhi : (qr.1 : ℝ) ≤ 2*(Q : ℝ) := by exact_mod_cast (mem_Ioc.mp hq).2
    have hrhi : (qr.2 : ℝ) ≤ 2*(R : ℝ) := by exact_mod_cast (mem_Ico.mp hr).2.le
    refine ⟨Nat.mul_pos (hQ.trans (mem_Ioc.mp hq).1) (hR.trans_le (mem_Ico.mp hr).1), ?_⟩
    calc
      _ ≤ (2*(Q : ℝ))*(2*(R : ℝ)) := by
        rw [Nat.cast_mul]
        exact mul_le_mul hqhi hrhi (Nat.cast_nonneg _) (by positivity)
      _ = 4*((Q*R : ℕ) : ℝ) := by rw [Nat.cast_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hQRx (by norm_num)
  have hHarm₀ : (∑ qr ∈ S, ((qr.1*qr.2).totient : ℝ)⁻¹) ≤ U^8 := by
    simpa only [U, pow_zero, one_mul, show (2 : ℕ)^(0+3) = 8 by norm_num] using
      originalDyadicPairs_totientDivisorMass_le S 0 hX hmod
  have hHarm₁ : (∑ qr ∈ S,
      ((qr.1*qr.2).divisors.card : ℝ)^v*((qr.1*qr.2).totient : ℝ)⁻¹) ≤ U^P :=
    originalDyadicPairs_totientDivisorMass_le S v hX hmod
  let T := ∑ n ∈ Ioc 0 N, (n.divisors.card : ℝ)^u*((n+2).divisors.card : ℝ)^(v+2)
  have hT : T ≤ 4*x*U^K := by
    have hMoment := originalMixedDivisorMoment_le N u (v+2)
    have hM₀ : 0 ≤ 1+Real.log ((N : ℝ)+2) := by
      linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N] :
        (1 : ℝ) ≤ (N : ℝ)+2)]
    have hM : 1+Real.log ((N : ℝ)+2) ≤ U :=
      add_le_add_right (Real.log_le_log (by positivity) hN₂) 1
    calc
      _ ≤ ((N : ℝ)+2)*(1+Real.log ((N : ℝ)+2))^K := hMoment
      _ ≤ _ := mul_le_mul hN₂ (pow_le_pow_left₀ hM₀ hM K) (by positivity) (by positivity)
  have hUnshifted : (∑ n ∈ Ioc 0 N, (n.divisors.card : ℝ)^u) ≤ 4*x*U^K := by
    refine (show (∑ n ∈ Ioc 0 N, (n.divisors.card : ℝ)^u) ≤ T from ?_).trans hT
    apply sum_le_sum
    intro n hn
    have hp : (1 : ℝ) ≤ ((n+2).divisors.card : ℝ) := by
      exact_mod_cast (card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩⟩ :
        0 < (n+2).divisors.card)
    have hpow : (1 : ℝ) ≤ ((n+2).divisors.card : ℝ)^(v+2) := by
      simpa only [one_pow] using (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hp (v+2))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow
      (by positivity : 0 ≤ (n.divisors.card : ℝ)^u)
  let M₀ := ∑ qr ∈ S, (((b qr.1 : ℝ)-(a qr.1 : ℝ))/((qr.1*qr.2 : ℕ) : ℝ)+1)
  let M₁ := ∑ qr ∈ S, ((b qr.1 : ℝ)-(a qr.1 : ℝ))*((qr.1*qr.2).totient : ℝ)⁻¹
  let V₀ := ∑ qr ∈ S, ∑ n ∈ B qr, hardBandResidueWeight qr n*‖F qr n‖^2
  let V₁ := ∑ qr ∈ S, ∑ n ∈ B qr, hardBandPrincipalWeight qr n*‖F qr n‖^2
  have hV₀₀ : 0 ≤ V₀ := sum_nonneg fun qr _ => sum_nonneg fun n _ => by
    unfold hardBandResidueWeight
    split_ifs <;> positivity
  have hV₁₀ : 0 ≤ V₁ := sum_nonneg fun qr _ => sum_nonneg fun n _ => by
    unfold hardBandPrincipalWeight
    split_ifs <;> positivity
  obtain ⟨hMass₀, hMass₁⟩ := originalHardBand_dyadic_endpointSums_le
    S a b hQ hR hS hH hWidth
  have hF' (qr : ℕ × ℕ) (hqr : qr ∈ S) (n : ℕ) (hn : n ∈ B qr) :
      ‖F qr n‖^2 ≤
        (C₀*U^d)*((n.divisors.card : ℝ)^u*((qr.1*qr.2).divisors.card : ℝ)^v) :=
    (hF qr hqr n hn).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hLU d) hC₀) (by positivity))
  obtain ⟨hV₀, hV₁⟩ := originalHardBand_secondMoments_le S B F N u v hB₂
    (show 0 ≤ C₀*U^d by positivity) hF'
  have hM₀ : M₀ ≤ 2*H := hMass₀.trans (by linarith only [hQRH])
  have hM₁ : M₁ ≤ H*U^8 := hMass₁.trans (mul_le_mul_of_nonneg_left hHarm₀ hH)
  have hV₀' : V₀ ≤ (C₀*U^d)*(4*x*U^K) := hV₀.trans
    (mul_le_mul_of_nonneg_left hT (by positivity))
  have hV₁' : V₁ ≤ (C₀*U^d)*U^P*(4*x*U^K) := hV₁.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hHarm₁ (by positivity)) hUnshifted
      (sum_nonneg fun _ _ => by positivity) (by positivity))
  have hE₀ : K+d ≤ E := by
    change K+d ≤ K+P+8+d
    exact Nat.add_le_add_right ((Nat.le_add_right K P).trans (Nat.le_add_right (K+P) 8)) d
  have hProd₀ : M₀*V₀ ≤ 8*C₀*H*x*U^E := by
    calc
      _ ≤ (2*H)*((C₀*U^d)*(4*x*U^K)) := mul_le_mul hM₀ hV₀' hV₀₀ (by positivity)
      _ = 8*C₀*H*x*U^(K+d) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU hE₀)
        (by positivity)
  have hProd₁ : M₁*V₁ ≤ 4*C₀*H*x*U^E := by
    calc
      _ ≤ (H*U^8)*((C₀*U^d)*U^P*(4*x*U^K)) := mul_le_mul hM₁ hV₁' hV₁₀ (by positivity)
      _ = _ := by dsimp only [E]; simp only [pow_add]; ring
  have hConst : 24*C₀*D^E ≤ C^2 := by
    dsimp only [C]
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [show 0 ≤ D^E by positivity]
  simp_rw [← hardBandWeights_cast_sub_eq]
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ 2*(M₀*V₀+M₁*V₁) := originalHardBand_discrepancy_sq_le S B F a b hab
      (fun qr hqr => (hmod qr hqr).1) hB₁
    _ ≤ 24*C₀*H*x*U^E := by linarith only [hProd₀, hProd₁]
    _ ≤ 24*C₀*H*x*(D*L)^E := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hU₀ hBase E) (by positivity)
    _ = (24*C₀*D^E)*(x/L^A)^2 := by
      have hPow : L^J = (L^A)^2*L^E := by dsimp only [J]; rw [pow_add, pow_mul]
      dsimp only [H]
      rw [hPow, mul_pow D, div_pow]
      field_simp [hL.ne'] <;> ring
    _ ≤ C^2*(x/L^A)^2 := mul_le_mul_of_nonneg_right hConst (sq_nonneg _)
    _ = _ := by ring
private theorem abs_sub_mem_integerHardBand {n : ℕ} {c δ : ℝ} (hn : 0 < n)
    (h : |(n : ℝ)-c| ≤ δ) :
    n ∈ Ioc ⌊c-δ-1⌋₊ ⌊c+δ⌋₊ := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  refine mem_Ioc.mpr ⟨?_, Nat.le_floor (by linarith)⟩
  by_cases hc : 0 ≤ c-δ-1
  · have hh : (⌊c-δ-1⌋₊ : ℝ) < (n : ℝ) := (Nat.floor_le hc).trans_lt (by linarith)
    exact_mod_cast hh
  · rw [Nat.floor_of_nonpos (le_of_lt (lt_of_not_ge hc))]
    exact hn
private theorem integerHardBand_width_le {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) :
    (⌊c+δ⌋₊ : ℝ)-(⌊c-δ-1⌋₊ : ℝ) ≤ 2*δ+2 := by
  have ha : c-δ-1 < (⌊c-δ-1⌋₊ : ℝ)+1 := Nat.lt_floor_add_one (c-δ-1)
  have hb : (⌊c+δ⌋₊ : ℝ) ≤ c+δ := Nat.floor_le (add_nonneg hc hδ)
  linarith
theorem eventually_originalMarkEndpoint_bands_logSaving
    (θ : ℝ) (hθ : θ < 1) (A u v d : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ J : ℕ, ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∀ (Q R : ℕ) (S : Finset (ℕ × ℕ)) (B : ℕ × ℕ → Finset ℕ)
        (F : (ℕ × ℕ) → ℕ → ℂ),
        0 < Q → 0 < R → ((Q*R : ℕ) : ℝ) ≤ x^θ →
        S ⊆ (Ioc Q (2*Q)) ×ˢ (Ico R (2*R)) →
        (∀ qr ∈ S, B qr ⊆ Ioc 0 ⌊2*x⌋₊) →
        (∀ qr ∈ S, ∀ n ∈ B qr,
          |(n : ℝ)-Real.sqrt ((qr.1 : ℝ)^5)| ≤ (x/(Real.log x)^J)/4 ∨
          |(n : ℝ)-(qr.1 : ℝ)^3| ≤ (x/(Real.log x)^J)/4) →
        (∀ qr ∈ S, ∀ n ∈ B qr, ‖F qr n‖^2 ≤
          (C₀*(Real.log x)^d)*((n.divisors.card : ℝ)^u*((qr.1*qr.2).divisors.card : ℝ)^v)) →
        ‖∑ qr ∈ S, ∑ n ∈ B qr,
          ((if (n : ZMod (qr.1*qr.2)) = -2 then (1 : ℂ) else 0) -
            (if n.Coprime (qr.1*qr.2) then ((qr.1*qr.2).totient : ℂ)⁻¹ else 0)) * F qr n‖
          ≤ C*x/(Real.log x)^A := by
  obtain ⟨J,C,hC,hMain⟩ := eventually_originalHardBand_discrepancy_logSaving θ hθ A u v d hC₀
  refine ⟨J,2*C,by positivity,?_⟩
  filter_upwards [hMain, eventually_power_le_originalHardBandWidth (1/2) (by norm_num) J,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).eventually_ge_atTop 4]
    with x hx hPow h4 Q R S B F hQ hR hQR hS hN hBands hF
  classical
  let H := x/(Real.log x)^J
  let δ := H/4
  have hH : 4 ≤ H := h4.trans hPow
  have hδ : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδwidth : 2*δ+2 ≤ H := by dsimp only [δ]; linarith
  let c₁ (q : ℕ) := Real.sqrt ((q : ℝ)^5)
  let c₂ (q : ℕ) := (q : ℝ)^3
  let a₁ (q : ℕ) := ⌊c₁ q-δ-1⌋₊
  let a₂ (q : ℕ) := ⌊c₂ q-δ-1⌋₊
  let b₁ (q : ℕ) := ⌊c₁ q+δ⌋₊
  let b₂ (q : ℕ) := ⌊c₂ q+δ⌋₊
  let B₁ (qr : ℕ × ℕ) := (B qr).filter (fun n => n ∈ Ioc (a₁ qr.1) (b₁ qr.1))
  let B₂ (qr : ℕ × ℕ) := (B qr).filter (fun n => n ∉ Ioc (a₁ qr.1) (b₁ qr.1))
  have hEnd₁ (q : ℕ) : a₁ q ≤ b₁ q :=
    Nat.floor_mono (show c₁ q-δ-1 ≤ c₁ q+δ by linarith)
  have hEnd₂ (q : ℕ) : a₂ q ≤ b₂ q :=
    Nat.floor_mono (show c₂ q-δ-1 ≤ c₂ q+δ by linarith)
  have hWid₁ (q : ℕ) : (b₁ q : ℝ)-(a₁ q : ℝ) ≤ H :=
    (integerHardBand_width_le (Real.sqrt_nonneg _) hδ).trans hδwidth
  have hWid₂ (q : ℕ) : (b₂ q : ℝ)-(a₂ q : ℝ) ≤ H :=
    (integerHardBand_width_le (show 0 ≤ c₂ q by dsimp [c₂]; positivity) hδ).trans hδwidth
  have hB₂ (qr : ℕ × ℕ) (hqr : qr ∈ S) : B₂ qr ⊆ Ioc (a₂ qr.1) (b₂ qr.1) := by
    intro n hn
    obtain ⟨hnB, hnNot⟩ := mem_filter.mp hn
    have hn0 := (mem_Ioc.mp (hN qr hqr hnB)).1
    rcases hBands qr hqr n hnB with h₁ | h₂
    · exact (hnNot (abs_sub_mem_integerHardBand hn0 h₁)).elim
    · exact abs_sub_mem_integerHardBand hn0 h₂
  have hRes₁ := hx Q R S B₁ F a₁ b₁ hQ hR hQR hS
    (fun qr _ => hEnd₁ qr.1) (fun qr _ => hWid₁ qr.1)
    (fun qr _ n hn => (mem_filter.mp hn).2)
    (fun qr hqr n hn => hN qr hqr (mem_filter.mp hn).1)
    (fun qr hqr n hn => hF qr hqr n (mem_filter.mp hn).1)
  have hRes₂ := hx Q R S B₂ F a₂ b₂ hQ hR hQR hS
    (fun qr _ => hEnd₂ qr.1) (fun qr _ => hWid₂ qr.1) hB₂
    (fun qr hqr n hn => hN qr hqr (mem_filter.mp hn).1)
    (fun qr hqr n hn => hF qr hqr n (mem_filter.mp hn).1)
  let G (qr : ℕ × ℕ) (n : ℕ) : ℂ :=
    ((if (n : ZMod (qr.1*qr.2)) = -2 then (1 : ℂ) else 0) -
      (if n.Coprime (qr.1*qr.2) then ((qr.1*qr.2).totient : ℂ)⁻¹ else 0))*F qr n
  have hsplit (qr : ℕ × ℕ) : (∑ n ∈ B qr, G qr n) =
      (∑ n ∈ B₁ qr, G qr n)+(∑ n ∈ B₂ qr, G qr n) :=
    (sum_filter_add_sum_filter_not (s := B qr) (fun n => n ∈ Ioc (a₁ qr.1) (b₁ qr.1))
      (G qr)).symm
  change ‖∑ qr ∈ S, ∑ n ∈ B qr, G qr n‖ ≤ (2*C)*x/(Real.log x)^A
  calc
    _ = ‖(∑ qr ∈ S, ∑ n ∈ B₁ qr, G qr n)+(∑ qr ∈ S, ∑ n ∈ B₂ qr, G qr n)‖ := by
      simp_rw [hsplit, sum_add_distrib]
    _ ≤ ‖∑ qr ∈ S, ∑ n ∈ B₁ qr, G qr n‖ + ‖∑ qr ∈ S, ∑ n ∈ B₂ qr, G qr n‖ :=
      norm_add_le _ _
    _ ≤ C*x/(Real.log x)^A + C*x/(Real.log x)^A := add_le_add hRes₁ hRes₂
    _ = _ := by ring
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardRectanglePartition -/
section
noncomputable section
open Finset
open scoped Classical
namespace H1Tail.TypeIII
private abbrev HardOriginalAtom := (ℕ × ℕ) × ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))
private abbrev HardOriginalCell := ℕ × ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))
private def originalLogCellIndex (h : ℝ) (n : ℕ) : ℕ :=
  ⌊Real.log (n : ℝ) / Real.log (1+h)⌋₊
private def hardOriginalShortCellIndex (h : ℝ) (v : ℕ × ℕ × ℕ × ℕ) :
    ℕ × ℕ × ℕ × ℕ :=
  (originalLogCellIndex h v.1, originalLogCellIndex h v.2.1,
    originalLogCellIndex h v.2.2.1, originalLogCellIndex h v.2.2.2)
private def hardOriginalCellIndex (h : ℝ) (z : HardOriginalAtom) : HardOriginalCell :=
  (originalLogCellIndex h z.1.1, hardOriginalShortCellIndex h z.2.1,
    originalLogCellIndex h z.2.2.1, originalLogCellIndex h z.2.2.2.1,
    originalLogCellIndex h z.2.2.2.2)
private def hardOriginalProduct (v : ℕ × ℕ × ℕ × ℕ) (k : ℕ × ℕ × ℕ) : ℕ :=
  roughShortTupleProduct v * (k.1*k.2.1*k.2.2)
private def hardOriginalFreeProduct (v : ℕ × ℕ × ℕ × ℕ) (k : ℕ × ℕ × ℕ) :
    Fin 3 → ℕ :=
  ![v.2.1*k.1, v.2.2.1*k.2.1, v.2.2.2*k.2.2]
private def hardOriginalGate (x Y : ℝ) (lo hi : Fin 3 → ℕ)
    (weakOrder strictOrder : Finset (Fin 3 × Fin 3)) (z : HardOriginalAtom) : Prop :=
  originalTypeIIIHardShell x Y (hardOriginalProduct z.2.1 z.2.2) z.1.1 ∧
  (∀ i, lo i < hardOriginalFreeProduct z.2.1 z.2.2 i ∧
    hardOriginalFreeProduct z.2.1 z.2.2 i ≤ hi i) ∧
  (∀ ij ∈ weakOrder, hardOriginalFreeProduct z.2.1 z.2.2 ij.1 ≤
    hardOriginalFreeProduct z.2.1 z.2.2 ij.2) ∧
  (∀ ij ∈ strictOrder, hardOriginalFreeProduct z.2.1 z.2.2 ij.1 <
    hardOriginalFreeProduct z.2.1 z.2.2 ij.2)
private def hardOriginalDomain (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (L₁ L₂ L₃ : Finset ℕ) : Finset HardOriginalAtom :=
  W ×ˢ (V ×ˢ (L₁ ×ˢ (L₂ ×ˢ L₃)))
private def hardOriginalCellPairs (h : ℝ) (W : Finset (ℕ × ℕ)) (t : HardOriginalCell) :
    Finset (ℕ × ℕ) :=
  W.filter fun qr => originalLogCellIndex h qr.1 = t.1
private def hardOriginalCellShorts (h : ℝ) (V : Finset (ℕ × ℕ × ℕ × ℕ)) (t : HardOriginalCell) :
    Finset (ℕ × ℕ × ℕ × ℕ) :=
  V.filter fun v => hardOriginalShortCellIndex h v = t.2.1
private def hardOriginalCellAxis (h : ℝ) (L : Finset ℕ) (j : ℕ) : Finset ℕ :=
  L.filter fun n => originalLogCellIndex h n = j
private def hardCompleteCells {ι κ : Type*} [DecidableEq κ]
    (T : Finset ι) (tag : ι → κ) (gate : ι → Prop) : Finset κ :=
  (T.image tag).filter fun c => ∀ a ∈ T, tag a = c → gate a
private def hardBoundaryPoints {ι κ : Type*}
    (T : Finset ι) (tag : ι → κ) (gate : ι → Prop) : Finset ι :=
  T.filter fun a => gate a ∧ ∃ a' ∈ T, tag a' = tag a ∧ ¬ gate a'
private theorem sum_hardGate_eq_cells_add_boundary {ι κ : Type*} [DecidableEq κ]
    (T : Finset ι) (tag : ι → κ) (gate : ι → Prop) (F : ι → ℂ) :
    (∑ a ∈ T.filter gate, F a) =
      (∑ c ∈ hardCompleteCells T tag gate, ∑ a ∈ T.filter (fun a => tag a = c), F a) +
      (∑ a ∈ hardBoundaryPoints T tag gate, F a) := by
  classical
  let C := hardCompleteCells T tag gate
  let E (a : ι) := gate a ∧ ∃ a' ∈ T, tag a' = tag a ∧ ¬ gate a'
  have hsplit (a : ι) (ha : a ∈ T) :
      (if gate a then F a else 0) =
        (if tag a ∈ C then F a else 0)+(if E a then F a else 0) := by
    by_cases hc : tag a ∈ C
    · have hAll := (mem_filter.mp hc).2
      have hg := hAll a ha rfl
      have hE : ¬ E a := by
        rintro ⟨_, a', ha', htag, hfalse⟩
        exact hfalse (hAll a' ha' htag)
      simp only [hg, hc, hE, if_true, if_false, add_zero]
    · by_cases hg : gate a
      · have hcounter : ∃ a' ∈ T, tag a' = tag a ∧ ¬ gate a' := by
          by_contra hn
          apply hc
          refine mem_filter.mpr ⟨mem_image_of_mem tag ha, ?_⟩
          intro a' ha' he
          by_contra hgate
          exact hn ⟨a', ha', he, hgate⟩
        have hE : E a := ⟨hg, hcounter⟩
        simp only [hg, hc, hE, if_true, if_false, zero_add]
      · have hE : ¬ E a := fun h => hg h.1
        simp only [hg, hc, hE, if_false, add_zero]
  have hfiber :
      (∑ a ∈ T, if tag a ∈ C then F a else 0) =
        ∑ c ∈ C, ∑ a ∈ T.filter (fun a => tag a = c), F a := by
    calc
      _ = ∑ a ∈ T, ∑ c ∈ C, if tag a = c then F a else 0 := by
        apply sum_congr rfl
        intro a ha
        by_cases hc : tag a ∈ C
        · rw [if_pos hc, sum_eq_single_of_mem (tag a) hc]
          · simp
          · intro t ht hne
            rw [if_neg hne.symm]
        · rw [if_neg hc]
          symm
          apply sum_eq_zero
          intro t ht
          rw [if_neg (fun he : tag a = t => hc (he.symm ▸ ht))]
      _ = _ := by rw [sum_comm]; simp only [sum_filter]
  calc
    _ = ∑ a ∈ T, if gate a then F a else 0 := by rw [sum_filter]
    _ = (∑ a ∈ T, if tag a ∈ C then F a else 0)+
        (∑ a ∈ T, if E a then F a else 0) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl hsplit
    _ = _ := by
      rw [hfiber]
      congr 1
      simp only [hardBoundaryPoints, sum_filter]
      apply sum_congr rfl
      intro a _
      by_cases he : gate a ∧ ∃ a' ∈ T, tag a' = tag a ∧ ¬gate a'
      · simp only [E, if_pos he]
      · simp only [E, if_neg he]
private theorem hardOriginalCell_fiber_eq (h : ℝ)
    (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (L₁ L₂ L₃ : Finset ℕ) (t : HardOriginalCell) :
    (hardOriginalDomain W V L₁ L₂ L₃).filter (fun z => hardOriginalCellIndex h z = t) =
      hardOriginalDomain (hardOriginalCellPairs h W t) (hardOriginalCellShorts h V t)
        (hardOriginalCellAxis h L₁ t.2.2.1) (hardOriginalCellAxis h L₂ t.2.2.2.1)
        (hardOriginalCellAxis h L₃ t.2.2.2.2) := by
  obtain ⟨j,s,j₁,j₂,j₃⟩ := t
  ext z
  obtain ⟨qr,v,k₁,k₂,k₃⟩ := z
  simp only [hardOriginalDomain, hardOriginalCellPairs, hardOriginalCellShorts,
    hardOriginalCellAxis, hardOriginalCellIndex, mem_filter, mem_product, Prod.mk.injEq]
  tauto
private def hardOriginalAtomWeight (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ)
    (g₁ g₂ g₃ : ℕ → ℂ) (z : HardOriginalAtom) : ℂ :=
  let w := z.1.1*z.1.2
  let n := hardOriginalProduct z.2.1 z.2.2
  c z.1 * ((g₁ z.2.2.1*g₂ z.2.2.2.1*g₃ z.2.2.2.2) *
    (β z.2.1 * ((if (n : ZMod w) = -2 then 1 else 0) -
      (if n.Coprime w then (w.totient : ℂ)⁻¹ else 0))))
theorem hardOriginalGated_sum_eq_rectangles_add_boundary
    (x Y h : ℝ) (lo hi : Fin 3 → ℕ) (weakOrder strictOrder : Finset (Fin 3 × Fin 3))
    (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ)) (L₁ L₂ L₃ : Finset ℕ)
    (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ) (g₁ g₂ g₃ : ℕ → ℂ) :
    let T := hardOriginalDomain W V L₁ L₂ L₃
    let G := hardOriginalGate x Y lo hi weakOrder strictOrder
    let tag := hardOriginalCellIndex h
    let F := hardOriginalAtomWeight c β g₁ g₂ g₃
    (∑ z ∈ T.filter G, F z) =
      (∑ t ∈ hardCompleteCells T tag G,
        ∑ qr ∈ hardOriginalCellPairs h W t,
        ∑ v ∈ hardOriginalCellShorts h V t,
        ∑ k₁ ∈ hardOriginalCellAxis h L₁ t.2.2.1,
        ∑ k₂ ∈ hardOriginalCellAxis h L₂ t.2.2.2.1,
        ∑ k₃ ∈ hardOriginalCellAxis h L₃ t.2.2.2.2,
          F (qr,v,k₁,k₂,k₃)) +
      (∑ z ∈ hardBoundaryPoints T tag G, F z) := by
  dsimp only
  rw [sum_hardGate_eq_cells_add_boundary (hardOriginalDomain W V L₁ L₂ L₃)
    (hardOriginalCellIndex h) (hardOriginalGate x Y lo hi weakOrder strictOrder)
    (hardOriginalAtomWeight c β g₁ g₂ g₃)]
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [hardOriginalCell_fiber_eq h W V L₁ L₂ L₃ t]
  simp only [hardOriginalDomain, sum_product]
theorem originalLogCellIndex_mono {h : ℝ} (hh : 0 < h) {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) :
    originalLogCellIndex h m ≤ originalLogCellIndex h n := by
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (Nat.cast_pos.mpr hm) (by exact_mod_cast hmn))
    (Real.log_pos (by linarith)).le
theorem originalLogCellIndex_same_relative {h : ℝ} (hh : 0 < h)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (he : originalLogCellIndex h m = originalLogCellIndex h n) :
    (m : ℝ) ≤ (1+h)*(n : ℝ) ∧ (n : ℝ) ≤ (1+h)*(m : ℝ) := by
  let a := Real.log (1+h)
  have ha : 0 < a := Real.log_pos (by linarith)
  have hBase : 0 < 1+h := by linarith
  have both {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
      (huv : originalLogCellIndex h u = originalLogCellIndex h v) :
      (u : ℝ) ≤ (1+h)*(v : ℝ) := by
    have hlower : (originalLogCellIndex h v : ℝ) ≤ Real.log (v : ℝ)/a :=
      Nat.floor_le (div_nonneg (Real.log_natCast_nonneg _) ha.le)
    have hupper : Real.log (u : ℝ)/a < (originalLogCellIndex h u : ℝ)+1 :=
      Nat.lt_floor_add_one _
    have hl := (le_div_iff₀ ha).1 hlower
    have hr := (div_lt_iff₀ ha).1 hupper
    rw [huv] at hr
    have hlog : Real.log (u : ℝ) ≤ Real.log (v : ℝ) + a := by nlinarith only [hl, hr]
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (Nat.cast_pos.mpr hu), Real.exp_add,
      Real.exp_log (Nat.cast_pos.mpr hv)] at hexp
    simpa only [a, Real.exp_log hBase, mul_comm] using hexp
  exact ⟨both hm hn he, both hn hm he.symm⟩
theorem hardOriginalCellAxis_interval {h : ℝ} (hh : 0 < h) (a b j : ℕ)
    (hne : (hardOriginalCellAxis h (Ioc a b) j).Nonempty) :
    ∃ l u, hardOriginalCellAxis h (Ioc a b) j = Icc l u := by
  let C := hardOriginalCellAxis h (Ioc a b) j
  let l := C.min' hne
  let u := C.max' hne
  have hl : l ∈ C := min'_mem C hne
  have hu : u ∈ C := max'_mem C hne
  have hlo := (mem_Ioc.mp (mem_filter.mp hl).1).1
  have hhi := (mem_Ioc.mp (mem_filter.mp hu).1).2
  have hlj := (mem_filter.mp hl).2
  have huj := (mem_filter.mp hu).2
  refine ⟨l,u,?_⟩
  ext n
  change n ∈ C ↔ n ∈ Icc l u
  constructor
  · intro hn
    exact mem_Icc.mpr ⟨min'_le C n hn, le_max' C n hn⟩
  · intro hn
    obtain ⟨hnl, hnu⟩ := mem_Icc.mp hn
    have hlpos : 0 < l := (Nat.zero_le a).trans_lt hlo
    have hnpos : 0 < n := hlpos.trans_le hnl
    have h₁ := originalLogCellIndex_mono hh hlpos hnl
    have h₂ := originalLogCellIndex_mono hh hnpos hnu
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo.trans_le hnl, hnu.trans hhi⟩,
      le_antisymm (h₂.trans_eq huj) (hlj.symm.trans_le h₁)⟩
private def hardOriginalRefinedCoordinates (z : HardOriginalAtom) : Finset ℕ :=
  {z.1.1, z.2.1.1, z.2.1.2.1, z.2.1.2.2.1, z.2.1.2.2.2,
    z.2.2.1, z.2.2.2.1, z.2.2.2.2}
private theorem hardOriginalLog_le_of_width {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) :
    h/2 ≤ Real.log (1+h) := by
  have hp : 0 < 1+h := by linarith
  have hrat : h/(1+h) ≤ Real.log (1+h) := by
    convert Real.one_sub_inv_le_log_of_pos hp using 1
    field_simp [hp.ne']
    ring
  exact (div_le_div_of_nonneg_left hh.le hp (by linarith : 1+h ≤ 2)).trans hrat
theorem hardOriginalCompleteCells_card_le {h X : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hX : 1 ≤ X)
    (A : Finset HardOriginalAtom) (G : HardOriginalAtom → Prop)
    (hA : ∀ z ∈ A, ∀ n ∈ hardOriginalRefinedCoordinates z, 0 < n ∧ (n : ℝ) ≤ X) :
    ((hardCompleteCells A (hardOriginalCellIndex h) G).card : ℝ) ≤
      (1+2*Real.log X/h)^8 := by
  let a := Real.log (1+h)
  let M := ⌊Real.log X/a⌋₊+1
  let R := range M
  let R₄ := R ×ˢ (R ×ˢ (R ×ˢ R))
  let R₃ := R ×ˢ (R ×ˢ R)
  have ha : 0 < a := Real.log_pos (by linarith)
  have hinside (z : HardOriginalAtom) (hz : z ∈ A) (n : ℕ)
      (hn : n ∈ hardOriginalRefinedCoordinates z) :
      originalLogCellIndex h n ∈ R := by
    obtain ⟨hn₀, hnX⟩ := hA z hz n hn
    exact mem_range.mpr ((Nat.floor_mono (div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr hn₀) hnX) ha.le)).trans_lt (Nat.lt_succ_self _))
  have hTag : A.image (hardOriginalCellIndex h) ⊆ R ×ˢ (R₄ ×ˢ R₃) := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    have hC := hinside z hz
    exact mem_product.mpr ⟨hC _ (by simp [hardOriginalRefinedCoordinates]),
      mem_product.mpr ⟨mem_product.mpr ⟨hC _ (by simp [hardOriginalRefinedCoordinates]),
        mem_product.mpr ⟨hC _ (by simp [hardOriginalRefinedCoordinates]),
          mem_product.mpr ⟨hC _ (by simp [hardOriginalRefinedCoordinates]),
            hC _ (by simp [hardOriginalRefinedCoordinates])⟩⟩⟩,
      mem_product.mpr ⟨hC _ (by simp [hardOriginalRefinedCoordinates]),
        mem_product.mpr ⟨hC _ (by simp [hardOriginalRefinedCoordinates]),
          hC _ (by simp [hardOriginalRefinedCoordinates])⟩⟩⟩⟩
  have hCount : (hardCompleteCells A (hardOriginalCellIndex h) G).card ≤ M^8 := by
    calc
      _ ≤ (A.image (hardOriginalCellIndex h)).card := card_le_card (filter_subset _ _)
      _ ≤ (R ×ˢ (R₄ ×ˢ R₃)).card := card_le_card hTag
      _ = _ := by simp only [R₄,R₃,R,card_product,card_range]; ring
  have hM : (M : ℝ) ≤ 1+2*Real.log X/h := by
    have hFloor : (⌊Real.log X/a⌋₊ : ℝ) ≤ Real.log X/a :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hX) ha.le)
    have hDiv : Real.log X/a ≤ Real.log X/(h/2) :=
      div_le_div_of_nonneg_left (Real.log_nonneg hX) (by positivity) (hardOriginalLog_le_of_width hh hh₁)
    have hEq : Real.log X/(h/2) = 2*Real.log X/h := by field_simp
    dsimp only [M]
    push_cast
    linarith only [hFloor, hDiv, hEq]
  exact (by exact_mod_cast hCount :
    ((hardCompleteCells A (hardOriginalCellIndex h) G).card : ℝ) ≤ (M : ℝ)^8).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hM 8)
theorem hardOriginalCompleteCells_card_log_le {x : ℝ}
    (hx : 1 ≤ x) (hL : 1 ≤ Real.log x) (J : ℕ)
    (A : Finset HardOriginalAtom) (G : HardOriginalAtom → Prop)
    (hA : ∀ z ∈ A, ∀ n ∈ hardOriginalRefinedCoordinates z, 0 < n ∧ (n : ℝ) ≤ 4*x) :
    ((hardCompleteCells A (hardOriginalCellIndex ((Real.log x)^J)⁻¹) G).card : ℝ) ≤
      (3+2*Real.log 4)^8 * (Real.log x)^(8*(J+1)) := by
  let L := Real.log x
  let h := (L^J)⁻¹
  have hL₀ : 0 < L := by dsimp only [L]; linarith
  have hp : 1 ≤ L^J := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hL J
  have hh : 0 < h := inv_pos.mpr (pow_pos hL₀ _)
  have hh₁ : h ≤ 1 := by
    dsimp only [h]
    rw [← one_div]
    exact (div_le_one (pow_pos hL₀ _)).2 hp
  have hX : 1 ≤ 4*x := by linarith
  have hlogPos := Real.log_nonneg hX
  have hD : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog : Real.log (4*x) ≤ (1+Real.log (4 : ℝ))*L := by
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hx).ne']
    have hu := mul_le_mul_of_nonneg_left hL hD
    change Real.log (4 : ℝ)+L ≤ _
    linarith only [hu]
  have hu : 1 ≤ L^(J+1) := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hL (J+1)
  have hs : 1+2*Real.log (4*x)/h ≤ (3+2*Real.log (4 : ℝ))*L^(J+1) := by
    dsimp only [h]
    rw [div_inv_eq_mul]
    have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog
      (by norm_num : (0 : ℝ) ≤ 2)) (by positivity : 0 ≤ L^J)
    rw [pow_succ] at hu ⊢
    nlinarith only [hw,hu]
  calc
    _ ≤ (1+2*Real.log (4*x)/h)^8 := hardOriginalCompleteCells_card_le hh hh₁ hX A G hA
    _ ≤ ((3+2*Real.log (4 : ℝ))*L^(J+1))^8 :=
      pow_le_pow_left₀ (by positivity) hs 8
    _ = _ := by
      rw [mul_pow, ← pow_mul]
      rw [Nat.mul_comm (J+1) 8]
private def originalWithinRelative (t : ℝ) (a a' : ℕ) : Prop :=
  (a : ℝ) ≤ t*(a' : ℝ) ∧ (a' : ℝ) ≤ t*(a : ℝ)
private theorem originalWithinRelative_mul {t u : ℝ} {a a' b b' : ℕ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (ha : originalWithinRelative t a a')
    (hb : originalWithinRelative u b b') :
    originalWithinRelative (t*u) (a*b) (a'*b') := by
  constructor
  · push_cast
    calc
      _ ≤ (t*(a' : ℝ))*(u*(b' : ℝ)) :=
        mul_le_mul ha.1 hb.1 (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  · push_cast
    calc
      _ ≤ (t*(a : ℝ))*(u*(b : ℝ)) :=
        mul_le_mul ha.2 hb.2 (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
private theorem originalWithinRelative_pow {t : ℝ} {a a' : ℕ}
    (h : originalWithinRelative t a a') (j : ℕ) :
    originalWithinRelative (t^j) (a^j) (a'^j) := by
  constructor
  · push_cast
    simpa only [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) a) h.1 j
  · push_cast
    simpa only [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) a') h.2 j
private theorem originalWithinRelative_mono {t u : ℝ} {a a' : ℕ}
    (h : originalWithinRelative t a a') (htu : t ≤ u) :
    originalWithinRelative u a a' :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right htu (Nat.cast_nonneg _)),
    h.2.trans (mul_le_mul_of_nonneg_right htu (Nat.cast_nonneg _))⟩
private def hardOriginalCoordinateVector (z : HardOriginalAtom) : Fin 8 → ℕ :=
  ![z.1.1, z.2.1.1, z.2.1.2.1, z.2.1.2.2.1, z.2.1.2.2.2,
    z.2.2.1, z.2.2.2.1, z.2.2.2.2]
private def hardOriginalCellVector (t : HardOriginalCell) : Fin 8 → ℕ :=
  ![t.1, t.2.1.1, t.2.1.2.1, t.2.1.2.2.1, t.2.1.2.2.2,
    t.2.2.1, t.2.2.2.1, t.2.2.2.2]
private theorem hardOriginalCellIndex_coordinate (h : ℝ) (z : HardOriginalAtom) (i : Fin 8) :
    originalLogCellIndex h (hardOriginalCoordinateVector z i) =
      hardOriginalCellVector (hardOriginalCellIndex h z) i := by
  fin_cases i <;> rfl
private theorem hardOriginalCoordinate_mem (z : HardOriginalAtom) (i : Fin 8) :
    hardOriginalCoordinateVector z i ∈ hardOriginalRefinedCoordinates z := by
  fin_cases i <;> simp [hardOriginalCoordinateVector, hardOriginalRefinedCoordinates]
private theorem hardOriginalCell_productBounds {h : ℝ} (hh : 0 < h)
    {z z' : HardOriginalAtom}
    (hz : ∀ n ∈ hardOriginalRefinedCoordinates z, 0 < n)
    (hz' : ∀ n ∈ hardOriginalRefinedCoordinates z', 0 < n)
    (he : hardOriginalCellIndex h z = hardOriginalCellIndex h z') :
    let t := (1+h)^14
    let n := hardOriginalProduct z.2.1 z.2.2
    let n' := hardOriginalProduct z'.2.1 z'.2.2
    originalWithinRelative t n n' ∧
      originalWithinRelative t (n^2) (n'^2) ∧
      originalWithinRelative t (z.1.1^5) (z'.1.1^5) ∧
      originalWithinRelative t (z.1.1^3) (z'.1.1^3) ∧
      ∀ i, originalWithinRelative t (hardOriginalFreeProduct z.2.1 z.2.2 i)
        (hardOriginalFreeProduct z'.2.1 z'.2.2 i) := by
  let s := 1+h
  have hs₁ : 1 ≤ s := by dsimp only [s]; linarith
  have hs₀ := zero_le_one.trans hs₁
  have hvec (i : Fin 8) :
      originalWithinRelative s (hardOriginalCoordinateVector z i)
        (hardOriginalCoordinateVector z' i) := by
    exact originalLogCellIndex_same_relative hh (hz _ (hardOriginalCoordinate_mem z i))
      (hz' _ (hardOriginalCoordinate_mem z' i)) (by rw [hardOriginalCellIndex_coordinate,
        hardOriginalCellIndex_coordinate, he])
  have hf₀ : originalWithinRelative (s^2) (hardOriginalFreeProduct z.2.1 z.2.2 0)
      (hardOriginalFreeProduct z'.2.1 z'.2.2 0) := by
    simpa [hardOriginalFreeProduct, hardOriginalCoordinateVector, pow_two] using
      originalWithinRelative_mul hs₀ hs₀ (hvec 2) (hvec 5)
  have hf₁ : originalWithinRelative (s^2) (hardOriginalFreeProduct z.2.1 z.2.2 1)
      (hardOriginalFreeProduct z'.2.1 z'.2.2 1) := by
    simpa [hardOriginalFreeProduct, hardOriginalCoordinateVector, pow_two] using
      originalWithinRelative_mul hs₀ hs₀ (hvec 3) (hvec 6)
  have hf₂ : originalWithinRelative (s^2) (hardOriginalFreeProduct z.2.1 z.2.2 2)
      (hardOriginalFreeProduct z'.2.1 z'.2.2 2) := by
    simpa [hardOriginalFreeProduct, hardOriginalCoordinateVector, pow_two] using
      originalWithinRelative_mul hs₀ hs₀ (hvec 4) (hvec 7)
  have hN₀ := originalWithinRelative_mul hs₀ (by positivity) (hvec 1)
    (originalWithinRelative_mul (by positivity) (by positivity) hf₀
      (originalWithinRelative_mul (by positivity) (by positivity) hf₁ hf₂))
  have hFactor : s*(s^2*(s^2*s^2)) = s^7 := by ring
  rw [hFactor] at hN₀
  have hValue (a : HardOriginalAtom) : hardOriginalProduct a.2.1 a.2.2 =
      hardOriginalCoordinateVector a 1 *
        (hardOriginalFreeProduct a.2.1 a.2.2 0 *
          (hardOriginalFreeProduct a.2.1 a.2.2 1 * hardOriginalFreeProduct a.2.1 a.2.2 2)) := by
    simp [hardOriginalProduct, roughShortTupleProduct, hardOriginalCoordinateVector,
      hardOriginalFreeProduct] <;> ac_rfl
  rw [← hValue z, ← hValue z'] at hN₀
  have hq : originalWithinRelative s z.1.1 z'.1.1 := hvec 0
  have hN₂ := originalWithinRelative_pow hN₀ 2
  rw [← pow_mul, show 7*2 = (14 : ℕ) by norm_num] at hN₂
  dsimp only
  refine ⟨originalWithinRelative_mono hN₀
    (pow_le_pow_right₀ hs₁ (by norm_num : (7 : ℕ) ≤ 14)), hN₂,
    originalWithinRelative_mono (originalWithinRelative_pow hq 5)
      (pow_le_pow_right₀ hs₁ (by norm_num : (5 : ℕ) ≤ 14)),
    originalWithinRelative_mono (originalWithinRelative_pow hq 3)
      (pow_le_pow_right₀ hs₁ (by norm_num : (3 : ℕ) ≤ 14)), ?_⟩
  intro i
  fin_cases i
  · exact originalWithinRelative_mono hf₀ (pow_le_pow_right₀ hs₁ (by norm_num : (2 : ℕ) ≤ 14))
  · exact originalWithinRelative_mono hf₁ (pow_le_pow_right₀ hs₁ (by norm_num : (2 : ℕ) ≤ 14))
  · exact originalWithinRelative_mono hf₂ (pow_le_pow_right₀ hs₁ (by norm_num : (2 : ℕ) ≤ 14))
private def originalHardCompareAway (t a b : ℝ) : Prop :=
  t^2*a < b ∨ t^2*b < a
private def hardOriginalAwayFromEndpoints (x Y t : ℝ) (lo hi : Fin 3 → ℕ)
    (weakOrder strictOrder : Finset (Fin 3 × Fin 3)) (z : HardOriginalAtom) : Prop :=
  let n := (hardOriginalProduct z.2.1 z.2.2 : ℝ)
  let q := (z.1.1 : ℝ)
  let l (i : Fin 3) := (hardOriginalFreeProduct z.2.1 z.2.2 i : ℝ)
  originalHardCompareAway t x n ∧ originalHardCompareAway t n Y ∧
    originalHardCompareAway t (q^5) (n^2) ∧ originalHardCompareAway t n (q^3) ∧
    (∀ i, originalHardCompareAway t (lo i : ℝ) (l i) ∧
      originalHardCompareAway t (l i) (hi i : ℝ)) ∧
    (∀ ij ∈ weakOrder, originalHardCompareAway t (l ij.1) (l ij.2)) ∧
    (∀ ij ∈ strictOrder, originalHardCompareAway t (l ij.1) (l ij.2))
private theorem originalWithinRelative_compare {t : ℝ} {a a' b b' : ℕ}
    (ht : 1 ≤ t) (ha : originalWithinRelative t a a') (hb : originalWithinRelative t b b')
    (haway : originalHardCompareAway t (a : ℝ) (b : ℝ)) :
    (a ≤ b ↔ a' ≤ b') ∧ (a < b ↔ a' < b') := by
  have h := relativeCell_compare_of_away ht (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    ha.1 ha.2 hb.1 hb.2 haway
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
private theorem originalWithinRelative_same {t : ℝ} (ht : 1 ≤ t) (n : ℕ) :
    originalWithinRelative t n n := by
  have h : (n : ℝ) ≤ t*(n : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) n)
  exact ⟨h,h⟩
theorem hardOriginalGate_agrees_of_away {x Y h : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y)
    (hh : 0 < h) (lo hi : Fin 3 → ℕ) (weakOrder strictOrder : Finset (Fin 3 × Fin 3))
    {z z' : HardOriginalAtom}
    (hz : ∀ n ∈ hardOriginalRefinedCoordinates z, 0 < n)
    (hz' : ∀ n ∈ hardOriginalRefinedCoordinates z', 0 < n)
    (he : hardOriginalCellIndex h z = hardOriginalCellIndex h z')
    (haway : hardOriginalAwayFromEndpoints x Y ((1+h)^14) lo hi weakOrder strictOrder z) :
    hardOriginalGate x Y lo hi weakOrder strictOrder z ↔
      hardOriginalGate x Y lo hi weakOrder strictOrder z' := by
  let t := (1+h)^14
  let n := hardOriginalProduct z.2.1 z.2.2
  let n' := hardOriginalProduct z'.2.1 z'.2.2
  let l (i : Fin 3) := hardOriginalFreeProduct z.2.1 z.2.2 i
  let l' (i : Fin 3) := hardOriginalFreeProduct z'.2.1 z'.2.2 i
  have ht : 1 ≤ t := by
    simpa only [t, one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith : 1 ≤ (1+h : ℝ)) 14
  obtain ⟨hn, hn₂, hq₅, hq₃, hl⟩ := hardOriginalCell_productBounds hh hz hz' he
  obtain ⟨hax, haY, haq₅, haq₃, haAxes, haWeak, haStrict⟩ := haway
  have hxx : x ≤ t*x := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht hx
  have hYY : Y ≤ t*Y := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht hY
  have hx' : (x < (n : ℝ) ↔ x < (n' : ℝ)) :=
    (relativeCell_compare_of_away ht hx (Nat.cast_nonneg _) hxx hxx hn.1 hn.2 hax).2
  have hY' : ((n : ℝ) ≤ Y ↔ (n' : ℝ) ≤ Y) :=
    (relativeCell_compare_of_away ht (Nat.cast_nonneg _) hY hn.1 hn.2 hYY hYY haY).1
  have hQ₅ : (z.1.1 : ℝ)^5 ≤ t*(z'.1.1 : ℝ)^5 ∧
      (z'.1.1 : ℝ)^5 ≤ t*(z.1.1 : ℝ)^5 := by
    simpa only [originalWithinRelative, Nat.cast_pow] using hq₅
  have hQ₃ : (z.1.1 : ℝ)^3 ≤ t*(z'.1.1 : ℝ)^3 ∧
      (z'.1.1 : ℝ)^3 ≤ t*(z.1.1 : ℝ)^3 := by
    simpa only [originalWithinRelative, Nat.cast_pow] using hq₃
  have hN₂ : (n : ℝ)^2 ≤ t*(n' : ℝ)^2 ∧ (n' : ℝ)^2 ≤ t*(n : ℝ)^2 := by
    simpa only [originalWithinRelative, Nat.cast_pow] using hn₂
  have hm := originalTypeIIIHardMark_agrees_of_away ht hQ₅.1 hQ₅.2 hN₂.1 hN₂.2
    hQ₃.1 hQ₃.2 hn.1 hn.2 haq₅ haq₃
  have hShell : originalTypeIIIHardShell x Y n z.1.1 ↔
      originalTypeIIIHardShell x Y n' z'.1.1 :=
    and_congr hx' (and_congr hY' hm)
  have hAxes : (∀ i, lo i < l i ∧ l i ≤ hi i) ↔ (∀ i, lo i < l' i ∧ l' i ≤ hi i) := by
    apply forall_congr'
    intro i
    exact and_congr
      (originalWithinRelative_compare ht (originalWithinRelative_same ht (lo i)) (hl i)
        (haAxes i).1).2
      (originalWithinRelative_compare ht (hl i) (originalWithinRelative_same ht (hi i))
        (haAxes i).2).1
  have hWeak : (∀ ij ∈ weakOrder, l ij.1 ≤ l ij.2) ↔
      (∀ ij ∈ weakOrder, l' ij.1 ≤ l' ij.2) := by
    apply forall_congr'
    intro ij
    apply forall_congr'
    intro hij
    exact (originalWithinRelative_compare ht (hl ij.1) (hl ij.2) (haWeak ij hij)).1
  have hStrict : (∀ ij ∈ strictOrder, l ij.1 < l ij.2) ↔
      (∀ ij ∈ strictOrder, l' ij.1 < l' ij.2) := by
    apply forall_congr'
    intro ij
    apply forall_congr'
    intro hij
    exact (originalWithinRelative_compare ht (hl ij.1) (hl ij.2) (haStrict ij hij)).2
  exact and_congr hShell (and_congr hAxes (and_congr hWeak hStrict))
theorem hardOriginalBoundary_mem_endpointBands {x Y h : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y)
    (hh : 0 < h) (lo hi : Fin 3 → ℕ) (weakOrder strictOrder : Finset (Fin 3 × Fin 3))
    (A : Finset HardOriginalAtom)
    (hA : ∀ z ∈ A, ∀ n ∈ hardOriginalRefinedCoordinates z, 0 < n)
    {z : HardOriginalAtom}
    (hz : z ∈ hardBoundaryPoints A (hardOriginalCellIndex h)
      (hardOriginalGate x Y lo hi weakOrder strictOrder)) :
    ¬ hardOriginalAwayFromEndpoints x Y ((1+h)^14) lo hi weakOrder strictOrder z := by
  unfold hardBoundaryPoints at hz
  simp only [mem_filter] at hz
  obtain ⟨hzA, hg, z', hz'A, he, hg'⟩ := hz
  intro haway
  exact hg' ((hardOriginalGate_agrees_of_away hx hY hh lo hi weakOrder strictOrder
    (hA z hzA) (hA z' hz'A) he.symm haway).mp hg)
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
theorem hardSchwartzAxisWeight_one_of_interior {a b δ t : ℝ}
    (hδ : 0 < δ) (ha : a+δ ≤ t) (hb : t ≤ b-δ) :
    hardSchwartzAxisWeight a b δ t = 1 := by
  have h₁ : 1 ≤ (t-a)/δ := (le_div_iff₀ hδ).mpr (by linarith)
  have h₂ : (t-(b-δ))/δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  simp only [hardSchwartzAxisWeight, Real.smoothTransition.one_of_one_le h₁,
    Real.smoothTransition.zero_of_nonpos h₂, sub_zero]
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
private def hardSchwartzAxisNatSupport (N a b : ℝ) : Finset ℕ :=
  Ioc ⌊a*N⌋₊ ⌊b*N⌋₊
theorem mem_hardSchwartzAxisNatSupport_iff {N a b : ℝ} (hN : 0 < N)
    (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    n ∈ hardSchwartzAxisNatSupport N a b ↔ a < (n : ℝ)/N ∧ (n : ℝ)/N ≤ b := by
  rw [hardSchwartzAxisNatSupport, Finset.mem_Ioc,
    Nat.floor_lt (mul_nonneg ha hN.le), Nat.le_floor_iff (mul_nonneg (ha.trans hab) hN.le),
    lt_div_iff₀ hN, div_le_iff₀ hN]
private def hardSchwartzAxisBoundary (a b δ : ℝ) : Set ℝ :=
  Icc a (a+δ) ∪ Icc (b-δ) b
theorem hardSchwartzAxisWeight_eq_indicator_of_away {a b δ t : ℝ}
    (hδ : 0 < δ) (hgap : a+δ ≤ b)
    (ht : t ∉ hardSchwartzAxisBoundary a b δ) :
    hardSchwartzAxisWeight a b δ t = if a < t ∧ t ≤ b then 1 else 0 := by
  by_cases ha : t ≤ a
  · rw [hardSchwartzAxisWeight_zero_of_le hδ hgap ha,
      if_neg (fun h => (not_lt_of_ge ha) h.1)]
  by_cases hb : b ≤ t
  · have hbt : b < t := by
      by_contra! he
      exact ht (Or.inr ⟨by linarith,he⟩)
    rw [hardSchwartzAxisWeight_zero_of_ge hδ hgap hb,
      if_neg (fun h => (not_le_of_gt hbt) h.2)]
  have ha' : a < t := lt_of_not_ge ha
  have hb' : t < b := lt_of_not_ge hb
  have hlo : a+δ ≤ t := by
    by_contra! h
    exact ht (Or.inl ⟨ha'.le,h.le⟩)
  have hhi : t ≤ b-δ := by
    by_contra! h
    exact ht (Or.inr ⟨h.le,hb'.le⟩)
  rw [hardSchwartzAxisWeight_one_of_interior hδ hlo hhi, if_pos ⟨ha',hb'.le⟩]
private def hardSchwartzClippedAxis (a b δ : ℝ) (hδ : 0 < δ) : 𝓢(ℝ, ℂ) :=
  if hgap : a+δ ≤ b then hardSchwartzAxis a b δ hδ hgap else 0
private def hardSchwartzClippedAxisWeight (a b δ t : ℝ) : ℝ :=
  if a+δ ≤ b then hardSchwartzAxisWeight a b δ t else 0
@[simp]
theorem hardSchwartzClippedAxis_apply (a b δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    hardSchwartzClippedAxis a b δ hδ t = (hardSchwartzClippedAxisWeight a b δ t : ℂ) := by
  by_cases hgap : a+δ ≤ b
  · rw [hardSchwartzClippedAxis, dif_pos hgap, hardSchwartzClippedAxisWeight, if_pos hgap]
    rfl
  · simp [hardSchwartzClippedAxis, hardSchwartzClippedAxisWeight, hgap]
theorem hardSchwartzClippedAxisWeight_mem_Icc {a b δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    hardSchwartzClippedAxisWeight a b δ t ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hgap : a+δ ≤ b
  · rw [hardSchwartzClippedAxisWeight, if_pos hgap]
    exact ⟨hardSchwartzAxisWeight_nonneg hδ hgap t,hardSchwartzAxisWeight_le_one a b δ t⟩
  · rw [hardSchwartzClippedAxisWeight, if_neg hgap]
    exact ⟨le_rfl,zero_le_one⟩
theorem hardSchwartzClippedAxisWeight_eq_one_of_away {a b δ t : ℝ}
    (hδ : 0 < δ) (hmem : a < t ∧ t ≤ b)
    (ht : t ∉ hardSchwartzAxisBoundary a b δ) :
    hardSchwartzClippedAxisWeight a b δ t = 1 := by
  have hgap : a+δ ≤ b := by
    by_contra! h
    exact ht (Or.inl ⟨hmem.1.le, hmem.2.trans h.le⟩)
  rw [hardSchwartzClippedAxisWeight, if_pos hgap,
    hardSchwartzAxisWeight_eq_indicator_of_away hδ hgap ht, if_pos hmem]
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
private def hardSchwartzAxisNatBoundary (N a b δ : ℝ) : Finset ℕ := by
  classical
  exact (hardSchwartzAxisNatSupport N a b).filter fun (v : ℕ) =>
    (v : ℝ)/N ∈ hardSchwartzAxisBoundary a b δ
theorem hardSchwartzAxisNatBoundary_card_le {N a b δ : ℝ} (hN : 0 < N) (hδ : 0 ≤ δ) :
    ((hardSchwartzAxisNatBoundary N a b δ).card : ℝ) ≤ 2*δ*N+2 := by
  classical
  let S := hardSchwartzAxisNatSupport N a b
  let S₁ := S.filter fun (v : ℕ) => (v : ℝ)/N ∈ Set.Icc a (a+δ)
  let S₂ := S.filter fun (v : ℕ) => (v : ℝ)/N ∈ Set.Icc (b-δ) b
  have heq : hardSchwartzAxisNatBoundary N a b δ = S₁ ∪ S₂ := by
    ext v
    simp only [hardSchwartzAxisNatBoundary,hardSchwartzAxisBoundary,S₁,S₂,S,
      Finset.mem_filter,Finset.mem_union,Set.mem_union]
    exact and_or_left
  have h₁ : (S₁.card : ℝ) ≤ δ*N+1 := by
    calc
      _ ≤ (a+δ)*N-a*N+1 := by
        apply hardSchwartzCard_realInterval _ (mul_le_mul_of_nonneg_right (by linarith) hN.le)
        intro v hv
        obtain ⟨hlo,hhi⟩ := (Finset.mem_filter.mp hv).2
        exact ⟨(le_div_iff₀ hN).1 hlo,(div_le_iff₀ hN).1 hhi⟩
      _ = _ := by ring
  have h₂ : (S₂.card : ℝ) ≤ δ*N+1 := by
    calc
      _ ≤ b*N-(b-δ)*N+1 := by
        apply hardSchwartzCard_realInterval _ (mul_le_mul_of_nonneg_right (by linarith) hN.le)
        intro v hv
        obtain ⟨hlo,hhi⟩ := (Finset.mem_filter.mp hv).2
        exact ⟨(le_div_iff₀ hN).1 hlo,(div_le_iff₀ hN).1 hhi⟩
      _ = _ := by ring
  have hcard : ((S₁ ∪ S₂).card : ℝ) ≤ (S₁.card : ℝ)+S₂.card := by
    exact_mod_cast Finset.card_union_le S₁ S₂
  rw [heq]
  linarith
private def hardSchwartzBoundaryTriples (N a b δ : Fin 3 → ℝ) : Finset (ℕ × ℕ × ℕ) :=
  let D (i : Fin 3) := hardSchwartzAxisNatSupport (N i) (a i) (b i)
  let E (i : Fin 3) := hardSchwartzAxisNatBoundary (N i) (a i) (b i) (δ i)
  (E 0 ×ˢ (D 1 ×ˢ D 2)) ∪
    (D 0 ×ˢ (E 1 ×ˢ D 2)) ∪ (D 0 ×ˢ (D 1 ×ˢ E 2))
private def hardSchwartzBoundaryProducts {ι : Type*} (V : Finset ι) (m : ι → ℕ)
    (N a b δ : Fin 3 → ℝ) : Finset ℕ :=
  (V ×ˢ hardSchwartzBoundaryTriples N a b δ).image
    fun v => m v.1 * (v.2.1*v.2.2.1*v.2.2.2)
theorem mem_hardSchwartzBoundaryProducts {ι : Type*} {V : Finset ι} {m : ι → ℕ}
    {N a b δ : Fin 3 → ℝ} {v : ι} {u₀ u₁ u₂ : ℕ}
    (hv : v ∈ V)
    (h₀ : u₀ ∈ hardSchwartzAxisNatSupport (N 0) (a 0) (b 0))
    (h₁ : u₁ ∈ hardSchwartzAxisNatSupport (N 1) (a 1) (b 1))
    (h₂ : u₂ ∈ hardSchwartzAxisNatSupport (N 2) (a 2) (b 2))
    (he : u₀ ∈ hardSchwartzAxisNatBoundary (N 0) (a 0) (b 0) (δ 0) ∨
      u₁ ∈ hardSchwartzAxisNatBoundary (N 1) (a 1) (b 1) (δ 1) ∨
      u₂ ∈ hardSchwartzAxisNatBoundary (N 2) (a 2) (b 2) (δ 2)) :
    m v * (u₀*u₁*u₂) ∈ hardSchwartzBoundaryProducts V m N a b δ := by
  apply Finset.mem_image.mpr
  refine ⟨(v,u₀,u₁,u₂),Finset.mem_product.mpr ⟨hv,?_⟩,rfl⟩
  unfold hardSchwartzBoundaryTriples
  rcases he with he | he | he
  · exact Finset.mem_union.mpr (Or.inl
      (Finset.mem_union.mpr (Or.inl (Finset.mem_product.mpr
        ⟨he,Finset.mem_product.mpr ⟨h₁,h₂⟩⟩))))
  · exact Finset.mem_union.mpr (Or.inl
      (Finset.mem_union.mpr (Or.inr (Finset.mem_product.mpr
        ⟨h₀,Finset.mem_product.mpr ⟨he,h₂⟩⟩))))
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_product.mpr
        ⟨h₀,Finset.mem_product.mpr ⟨h₁,he⟩⟩))
theorem hardSchwartzTripleNatWeight_sub_one_norm_le
    (N a b δ : Fin 3 → ℝ) (hN : ∀ i, 0 < N i) (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i ≤ b i) (hδ : ∀ i, 0 < δ i)
    (u₀ u₁ u₂ : ℕ)
    (h₀ : u₀ ∈ hardSchwartzAxisNatSupport (N 0) (a 0) (b 0))
    (h₁ : u₁ ∈ hardSchwartzAxisNatSupport (N 1) (a 1) (b 1))
    (h₂ : u₂ ∈ hardSchwartzAxisNatSupport (N 2) (a 2) (b 2)) :
    let f (i : Fin 3) (u : ℕ) := hardSchwartzClippedAxis (a i) (b i) (δ i)
      (hδ i) ((u : ℝ)/N i)
    let E (i : Fin 3) := hardSchwartzAxisNatBoundary (N i) (a i) (b i) (δ i)
    ‖f 0 u₀*(f 1 u₁*f 2 u₂)-1‖ ≤
      if u₀ ∈ E 0 ∨ u₁ ∈ E 1 ∨ u₂ ∈ E 2 then 1 else 0 := by
  let E (i : Fin 3) := hardSchwartzAxisNatBoundary (N i) (a i) (b i) (δ i)
  let f (i : Fin 3) (u : ℕ) := hardSchwartzClippedAxisWeight (a i) (b i) (δ i) ((u : ℝ)/N i)
  have hreal₀ (i : Fin 3) (u : ℕ) : 0 ≤ f i u :=
    (hardSchwartzClippedAxisWeight_mem_Icc (hδ i) ((u : ℝ)/N i)).1
  have hreal₁ (i : Fin 3) (u : ℕ) : f i u ≤ 1 :=
    (hardSchwartzClippedAxisWeight_mem_Icc (hδ i) ((u : ℝ)/N i)).2
  have hprod₀ : 0 ≤ f 0 u₀*(f 1 u₁*f 2 u₂) :=
    mul_nonneg (hreal₀ _ _) (mul_nonneg (hreal₀ _ _) (hreal₀ _ _))
  have hprod₁ : f 0 u₀*(f 1 u₁*f 2 u₂) ≤ 1 := by
    have h₂₃ : f 1 u₁*f 2 u₂ ≤ 1 := by
      simpa only [one_mul] using mul_le_mul (hreal₁ 1 u₁) (hreal₁ 2 u₂)
        (hreal₀ 2 u₂) (zero_le_one : (0 : ℝ) ≤ 1)
    simpa only [one_mul] using mul_le_mul (hreal₁ 0 u₀) h₂₃
      (mul_nonneg (hreal₀ 1 u₁) (hreal₀ 2 u₂)) (zero_le_one : (0 : ℝ) ≤ 1)
  dsimp only
  simp only [hardSchwartzClippedAxis_apply]
  change ‖(f 0 u₀ : ℂ)*((f 1 u₁ : ℂ)*(f 2 u₂ : ℂ))-1‖ ≤
    if u₀ ∈ E 0 ∨ u₁ ∈ E 1 ∨ u₂ ∈ E 2 then 1 else 0
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  by_cases he : u₀ ∈ E 0 ∨ u₁ ∈ E 1 ∨ u₂ ∈ E 2
  · rw [if_pos he]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [if_neg he]
    have hsingle (i : Fin 3) (u : ℕ)
        (hu : u ∈ hardSchwartzAxisNatSupport (N i) (a i) (b i))
        (he' : u ∉ E i) : f i u = 1 := by
      apply hardSchwartzClippedAxisWeight_eq_one_of_away (hδ i)
        ((mem_hardSchwartzAxisNatSupport_iff (hN i) (ha i) (hab i) u).mp hu)
      intro ht
      apply he'
      change u ∈ hardSchwartzAxisNatBoundary (N i) (a i) (b i) (δ i)
      rw [hardSchwartzAxisNatBoundary, Finset.mem_filter]
      exact ⟨hu,ht⟩
    rw [hsingle 0 u₀ h₀ (fun h => he (Or.inl h)),
      hsingle 1 u₁ h₁ (fun h => he (Or.inr (Or.inl h))),
      hsingle 2 u₂ h₂ (fun h => he (Or.inr (Or.inr h))), one_mul, one_mul, sub_self, abs_zero]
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
theorem hardOriginalAtomWeight_clipped_eq_of_not_boundary
    (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (N a b δ : Fin 3 → ℝ) (hN : ∀ i, 0 < N i) (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i ≤ b i) (hδ : ∀ i, 0 < δ i)
    (qr : ℕ × ℕ) (v : ℕ × ℕ × ℕ × ℕ) (u₀ u₁ u₂ : ℕ) (hv : v ∈ V)
    (h₀ : u₀ ∈ hardSchwartzAxisNatSupport (N 0) (a 0) (b 0))
    (h₁ : u₁ ∈ hardSchwartzAxisNatSupport (N 1) (a 1) (b 1))
    (h₂ : u₂ ∈ hardSchwartzAxisNatSupport (N 2) (a 2) (b 2))
    (he : hardOriginalProduct v (u₀,u₁,u₂) ∉
      hardSchwartzBoundaryProducts V roughShortTupleProduct N a b δ) :
    let f (i : Fin 3) (u : ℕ) := hardSchwartzClippedAxis (a i) (b i) (δ i)
      (hδ i) ((u : ℝ)/N i)
    hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1) (qr,v,u₀,u₁,u₂) =
      hardOriginalAtomWeight c β (f 0) (f 1) (f 2) (qr,v,u₀,u₁,u₂) := by
  let f (i : Fin 3) (u : ℕ) := hardSchwartzClippedAxis (a i) (b i) (δ i)
    (hδ i) ((u : ℝ)/N i)
  have hbad : ¬ (u₀ ∈ hardSchwartzAxisNatBoundary (N 0) (a 0) (b 0) (δ 0) ∨
      u₁ ∈ hardSchwartzAxisNatBoundary (N 1) (a 1) (b 1) (δ 1) ∨
      u₂ ∈ hardSchwartzAxisNatBoundary (N 2) (a 2) (b 2) (δ 2)) :=
    fun h => he (mem_hardSchwartzBoundaryProducts hv h₀ h₁ h₂ h)
  have hpoint : ‖f 0 u₀*(f 1 u₁*f 2 u₂)-1‖ ≤ 0 := by
    simpa only [if_neg hbad] using hardSchwartzTripleNatWeight_sub_one_norm_le
      N a b δ hN ha hab hδ u₀ u₁ u₂ h₀ h₁ h₂
  have hprod : f 0 u₀*f 1 u₁*f 2 u₂ = 1 := by
    rw [mul_assoc]
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hpoint (norm_nonneg _)))
  change hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1) (qr,v,u₀,u₁,u₂) =
    hardOriginalAtomWeight c β (f 0) (f 1) (f 2) (qr,v,u₀,u₁,u₂)
  simp only [hardOriginalAtomWeight, hprod,one_mul]
theorem hardOriginalCell_clipped_smoothing_error_sq_le
    (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ)
    (N a b δ : Fin 3 → ℝ) (hN : ∀ i, 0 < N i) (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i ≤ b i) (hδ : ∀ i, 0 < δ i)
    (X A B : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    let D (i : Fin 3) := hardSchwartzAxisNatSupport (N i) (a i) (b i)
    let E := hardSchwartzBoundaryProducts V roughShortTupleProduct N a b δ
    let T := hardOriginalDomain W V (D 0) (D 1) (D 2)
    let n (z : HardOriginalAtom) := hardOriginalProduct z.2.1 z.2.2
    let f (i : Fin 3) (u : ℕ) := hardSchwartzClippedAxis (a i) (b i) (δ i)
      (hδ i) ((u : ℝ)/N i)
    let F := hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1)
    let G := hardOriginalAtomWeight c β (f 0) (f 1) (f 2)
    let K := max (2^(4*A)-1) (2^(4*B)-1)
    E ⊆ Finset.Ioc 0 X →
    (∀ u ∈ E, (∑ z ∈ T.filter (fun z => n z = u), ‖F z-G z‖) ≤
      C*((u.divisors.card : ℝ)^A*((u+2).divisors.card : ℝ)^B)) →
    ‖(∑ z ∈ T, F z)-(∑ z ∈ T, G z)‖^2 ≤
      C^2*(E.card : ℝ)*((X : ℝ)+2)*(1+Real.log ((X : ℝ)+2))^K := by
  classical
  let D (i : Fin 3) := hardSchwartzAxisNatSupport (N i) (a i) (b i)
  let E := hardSchwartzBoundaryProducts V roughShortTupleProduct N a b δ
  let T := hardOriginalDomain W V (D 0) (D 1) (D 2)
  let n (z : HardOriginalAtom) := hardOriginalProduct z.2.1 z.2.2
  let f (i : Fin 3) (u : ℕ) := hardSchwartzClippedAxis (a i) (b i) (δ i)
    (hδ i) ((u : ℝ)/N i)
  let F := hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1)
  let G := hardOriginalAtomWeight c β (f 0) (f 1) (f 2)
  let uWeight (u : ℕ) := (u.divisors.card : ℝ)^A*((u+2).divisors.card : ℝ)^B
  have hEq (z : HardOriginalAtom) (hz : z ∈ T) (he : n z ∉ E) : F z = G z := by
    rcases z with ⟨qr,v,u₀,u₁,u₂⟩
    have hmem : qr ∈ W ∧ v ∈ V ∧ u₀ ∈ D 0 ∧ u₁ ∈ D 1 ∧ u₂ ∈ D 2 := by
      simpa only [T,hardOriginalDomain,Finset.mem_product] using hz
    obtain ⟨_,hv,h₀,h₁,h₂⟩ := hmem
    exact hardOriginalAtomWeight_clipped_eq_of_not_boundary c β V N a b δ hN ha hab hδ
      qr v u₀ u₁ u₂ hv h₀ h₁ h₂ he
  change E ⊆ Finset.Ioc 0 X →
    (∀ u ∈ E, (∑ z ∈ T.filter (fun z => n z = u), ‖F z-G z‖) ≤ C*uWeight u) →
    ‖(∑ z ∈ T, F z)-(∑ z ∈ T, G z)‖^2 ≤ _
  intro hE hFiber
  have hnorm : ‖(∑ z ∈ T, F z)-(∑ z ∈ T, G z)‖ ≤ C*∑ u ∈ E, uWeight u := by
    calc
      _ = ‖∑ z ∈ T, (F z-G z)‖ := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ z ∈ T, ‖F z-G z‖ := norm_sum_le _ _
      _ = ∑ z ∈ T, ∑ u ∈ E, if n z = u then ‖F z-G z‖ else 0 := by
        apply Finset.sum_congr rfl
        intro z hz
        by_cases he : n z ∈ E
        · simp [Finset.sum_ite_eq, he]
        · simp [hEq z hz he]
      _ = ∑ u ∈ E, ∑ z ∈ T.filter (fun z => n z = u), ‖F z-G z‖ := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_filter]
      _ ≤ ∑ u ∈ E, C*uWeight u := Finset.sum_le_sum hFiber
      _ = _ := by rw [Finset.mul_sum]
  calc
    _ ≤ (C*∑ u ∈ E, uWeight u)^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = C^2*(∑ u ∈ E, uWeight u)^2 := by ring
    _ ≤ C^2*((E.card : ℝ)*((X : ℝ)+2)*
        (1+Real.log ((X : ℝ)+2))^(max (2^(4*A)-1) (2^(4*B)-1))) :=
      mul_le_mul_of_nonneg_left (markedDivisorWeights_exceptional_set_sq_le E hE A B)
        (sq_nonneg C)
    _ = _ := by ring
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
private def hardAssemblyCellAxes (h : ℝ) (L : Fin 3 → Finset ℕ) (t : HardOriginalCell) :
    Fin 3 → Finset ℕ :=
  fun i => hardOriginalCellAxis h (L i) (![t.2.2.1,t.2.2.2.1,t.2.2.2.2] i)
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
private theorem hardAssembly_normalize_axis {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    (lo hi j : ℕ) (hne : (hardOriginalCellAxis h (Ioc lo hi) j).Nonempty) :
    ∃ N a b : ℝ, (lo : ℝ)+1 ≤ N ∧ 0 ≤ a ∧ a ≤ b ∧ b ≤ 2 ∧
      hardOriginalCellAxis h (Ioc lo hi) j = hardSchwartzAxisNatSupport N a b ∧
      (∀ n ∈ hardOriginalCellAxis h (Ioc lo hi) j, N ≤ (n : ℝ)) := by
  obtain ⟨l,u,haxis⟩ := hardOriginalCellAxis_interval hh lo hi j hne
  obtain ⟨v,hv⟩ := hne
  rw [haxis] at hv
  obtain ⟨hlv,hvu⟩ := mem_Icc.mp hv
  have hlu := hlv.trans hvu
  have hl : l ∈ hardOriginalCellAxis h (Ioc lo hi) j := by
    rw [haxis]
    exact mem_Icc.mpr ⟨le_rfl,hlu⟩
  have hu : u ∈ hardOriginalCellAxis h (Ioc lo hi) j := by
    rw [haxis]
    exact mem_Icc.mpr ⟨hlu,le_rfl⟩
  have hlo : lo < l := (mem_Ioc.mp (mem_filter.mp hl).1).1
  have hl₀ : 0 < l := (Nat.zero_le _).trans_lt hlo
  have hlR : (0 : ℝ) < l := Nat.cast_pos.mpr hl₀
  have hu₀ : 0 < u := hl₀.trans_le hlu
  have hi' : originalLogCellIndex h u = originalLogCellIndex h l :=
    (mem_filter.mp hu).2.trans (mem_filter.mp hl).2.symm
  have hrel := (originalLogCellIndex_same_relative hh hu₀ hl₀ hi').1
  refine ⟨(l : ℝ), ((l-1 : ℕ) : ℝ)/l, (u : ℝ)/l,
    ?_, div_nonneg (Nat.cast_nonneg _) hlR.le, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast Nat.succ_le_of_lt hlo
  · exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.sub_le l 1).trans hlu) hlR.le
  · exact (div_le_iff₀ hlR).2 (hrel.trans
      (mul_le_mul_of_nonneg_right (by linarith) hlR.le))
  · rw [haxis, hardSchwartzAxisNatSupport, div_mul_cancel₀ _ hlR.ne',
      div_mul_cancel₀ _ hlR.ne', Nat.floor_natCast, Nat.floor_natCast]
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  · intro n hn
    rw [haxis] at hn
    exact_mod_cast (mem_Icc.mp hn).1
theorem hardAssemblyAxisData_exists {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    (lo hi : Fin 3 → ℕ) (t : HardOriginalCell)
    (hne : ∀ i, (hardAssemblyCellAxes h (fun j => Ioc (lo j) (hi j)) t i).Nonempty) :
    ∃ B : HardAssemblyAxisData (hardAssemblyCellAxes h (fun j => Ioc (lo j) (hi j)) t),
      ∀ i, (lo i : ℝ)+1 ≤ B.N i := by
  have hAxis (i : Fin 3) := hardAssembly_normalize_axis hh hh₁ (lo i) (hi i)
    (![t.2.2.1,t.2.2.2.1,t.2.2.2.2] i) (hne i)
  choose N a b hN ha hab hb hs hmin using hAxis
  refine ⟨⟨N,a,b,fun i => ?_,ha,hab,hb,hs,hmin⟩,hN⟩
  linarith [Nat.cast_nonneg (α := ℝ) (lo i), hN i]
private def hardAssemblyClippedWeights {D : Fin 3 → Finset ℕ} (B : HardAssemblyAxisData D)
    (δ : Fin 3 → ℝ) (hδ : ∀ i, 0 < δ i) : Fin 3 → ℕ → ℂ :=
  fun i n => hardSchwartzClippedAxis (B.a i) (B.b i) (δ i) (hδ i) ((n : ℝ)/B.N i)
private def hardAssemblySchwartzCell
    {D : Fin 3 → Finset ℕ} (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ)
    (B : HardAssemblyAxisData D) (δ : Fin 3 → ℝ) (hδ : ∀ i, 0 < δ i) : ℂ :=
  let f := hardAssemblyClippedWeights B δ hδ
  ∑ z ∈ hardOriginalDomain W V (D 0) (D 1) (D 2), hardOriginalAtomWeight c β (f 0) (f 1) (f 2) z
theorem hardAssemblySchwartzBoundary_card_le {D : Fin 3 → Finset ℕ}
    (V : Finset (ℕ × ℕ × ℕ × ℕ)) (B : HardAssemblyAxisData D)
    (δ : Fin 3 → ℝ) (hδ : ∀ i, 0 ≤ δ i) (X : ℕ)
    (hE : hardSchwartzBoundaryProducts V roughShortTupleProduct B.N B.a B.b δ ⊆ Ioc 0 X) :
    ((hardSchwartzBoundaryProducts V roughShortTupleProduct B.N B.a B.b δ).card : ℝ) ≤
      (X : ℝ)*∑ i : Fin 3, (2*δ i*B.N i+2)/B.N i := by
  let E := hardSchwartzBoundaryProducts V roughShortTupleProduct B.N B.a B.b δ
  let U (i : Fin 3) := hardSchwartzAxisNatBoundary (B.N i) (B.a i) (B.b i) (δ i)
  let H (d : ℕ) := (Ioc 0 X).filter (fun n => d ∣ n)
  let S (i : Fin 3) := (U i).biUnion H
  have hsup : E ⊆ (univ : Finset (Fin 3)).biUnion S := by
    intro n hn
    have hnX := hE hn
    obtain ⟨⟨v,k₀,k₁,k₂⟩, hk, rfl⟩ := mem_image.mp hn
    have hk' := (mem_product.mp hk).2
    have hd₀ : k₀ ∣ roughShortTupleProduct v*(k₀*k₁*k₂) :=
      ⟨roughShortTupleProduct v*k₁*k₂, by ac_rfl⟩
    have hd₁ : k₁ ∣ roughShortTupleProduct v*(k₀*k₁*k₂) :=
      ⟨roughShortTupleProduct v*k₀*k₂, by ac_rfl⟩
    have hd₂ : k₂ ∣ roughShortTupleProduct v*(k₀*k₁*k₂) :=
      ⟨roughShortTupleProduct v*k₀*k₁, by ac_rfl⟩
    unfold hardSchwartzBoundaryTriples at hk'
    rcases mem_union.mp hk' with hleft | hright
    · rcases mem_union.mp hleft with h | h
      · exact mem_biUnion.mpr ⟨0,mem_univ _,mem_biUnion.mpr
          ⟨k₀,(mem_product.mp h).1,mem_filter.mpr ⟨hnX,hd₀⟩⟩⟩
      · exact mem_biUnion.mpr ⟨1,mem_univ _,mem_biUnion.mpr
          ⟨k₁,(mem_product.mp (mem_product.mp h).2).1,mem_filter.mpr ⟨hnX,hd₁⟩⟩⟩
    · exact mem_biUnion.mpr ⟨2,mem_univ _,mem_biUnion.mpr
        ⟨k₂,(mem_product.mp (mem_product.mp hright).2).2,mem_filter.mpr ⟨hnX,hd₂⟩⟩⟩
  have hcard (i : Fin 3) : ((S i).card : ℝ) ≤
      (X : ℝ)*((2*δ i*B.N i+2)/B.N i) := by
    calc
      _ ≤ ∑ d ∈ U i, ((H d).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := U i) (t := H))
      _ ≤ ∑ _d ∈ U i, (X : ℝ)/B.N i := by
        apply sum_le_sum
        intro d hd
        have hdD : d ∈ D i := by
          rw [B.support i]
          exact (mem_filter.mp hd).1
        have hle : B.N i ≤ (d : ℝ) := B.le_value i d hdD
        have hdpos : 0 < (d : ℝ) := (B.positive i).trans_le hle
        dsimp only [H]
        rw [Nat.Ioc_filter_dvd_card_eq_div]
        exact ((le_div_iff₀ hdpos).mpr (by exact_mod_cast Nat.div_mul_le_self X d)).trans
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (B.positive i) hle)
      _ = ((U i).card : ℝ)*((X : ℝ)/B.N i) := by simp
      _ ≤ (2*δ i*B.N i+2)*((X : ℝ)/B.N i) :=
        mul_le_mul_of_nonneg_right (hardSchwartzAxisNatBoundary_card_le (B.positive i) (hδ i))
          (div_nonneg (Nat.cast_nonneg _) (B.positive i).le)
      _ = _ := by ring
  calc
    _ ≤ (((univ : Finset (Fin 3)).biUnion S).card : ℝ) := by exact_mod_cast card_le_card hsup
    _ ≤ ∑ i : Fin 3, ((S i).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := (univ : Finset (Fin 3))) (t := S))
    _ ≤ ∑ i : Fin 3, (X : ℝ)*((2*δ i*B.N i+2)/B.N i) := sum_le_sum fun i _ => hcard i
    _ = _ := (mul_sum ..).symm
private theorem hardAssemblyCell_fiber
    (h : ℝ) (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (L : Fin 3 → Finset ℕ) (t : HardOriginalCell) :
    (hardOriginalDomain W V (L 0) (L 1) (L 2)).filter (fun z => hardOriginalCellIndex h z = t) =
      hardOriginalDomain (hardOriginalCellPairs h W t) (hardOriginalCellShorts h V t)
        (hardAssemblyCellAxes h L t 0) (hardAssemblyCellAxes h L t 1)
        (hardAssemblyCellAxes h L t 2) := by
  have h₀ : hardAssemblyCellAxes h L t 0 = hardOriginalCellAxis h (L 0) t.2.2.1 := rfl
  have h₁ : hardAssemblyCellAxes h L t 1 = hardOriginalCellAxis h (L 1) t.2.2.2.1 := rfl
  have h₂ : hardAssemblyCellAxes h L t 2 = hardOriginalCellAxis h (L 2) t.2.2.2.2 := rfl
  rw [h₀,h₁,h₂]
  obtain ⟨i,j,i₀,i₁,i₂⟩ := t
  ext z
  obtain ⟨qr,v,k₀,k₁,k₂⟩ := z
  simp only [hardOriginalDomain, hardOriginalCellPairs, hardOriginalCellShorts,
    hardOriginalCellAxis, hardOriginalCellIndex, mem_filter, mem_product, Prod.mk.injEq]
  tauto
theorem hardAssemblyCell_nonempty
    (h : ℝ) (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (L : Fin 3 → Finset ℕ) (G : HardOriginalAtom → Prop) (t : HardOriginalCell)
    (ht : t ∈ hardCompleteCells (hardOriginalDomain W V (L 0) (L 1) (L 2))
      (hardOriginalCellIndex h) G) :
    (hardOriginalCellPairs h W t).Nonempty ∧
      ∀ i, (hardAssemblyCellAxes h L t i).Nonempty := by
  obtain ⟨z,hz,he⟩ := mem_image.mp (mem_filter.mp ht).1
  have hz' : z ∈ hardOriginalDomain (hardOriginalCellPairs h W t) (hardOriginalCellShorts h V t)
      (hardAssemblyCellAxes h L t 0) (hardAssemblyCellAxes h L t 1)
      (hardAssemblyCellAxes h L t 2) := by
    rw [← hardAssemblyCell_fiber]
    exact mem_filter.mpr ⟨hz,he⟩
  obtain ⟨hq,_,h₀,h₁,h₂⟩ : z.1 ∈ hardOriginalCellPairs h W t ∧
      z.2.1 ∈ hardOriginalCellShorts h V t ∧ z.2.2.1 ∈ hardAssemblyCellAxes h L t 0 ∧
      z.2.2.2.1 ∈ hardAssemblyCellAxes h L t 1 ∧ z.2.2.2.2 ∈ hardAssemblyCellAxes h L t 2 := by
    simpa only [hardOriginalDomain,mem_product] using hz'
  refine ⟨⟨_,hq⟩,?_⟩
  intro i
  fin_cases i
  · exact ⟨_,h₀⟩
  · exact ⟨_,h₁⟩
  · exact ⟨_,h₂⟩
private theorem hardAssemblyBoundaryTriple_memAxes
    {D : Fin 3 → Finset ℕ} (B : HardAssemblyAxisData D) (δ : Fin 3 → ℝ)
    {k : ℕ × ℕ × ℕ} (hk : k ∈ hardSchwartzBoundaryTriples B.N B.a B.b δ) :
    k.1 ∈ D 0 ∧ k.2.1 ∈ D 1 ∧ k.2.2 ∈ D 2 := by
  rw [B.support 0,B.support 1,B.support 2]
  unfold hardSchwartzBoundaryTriples at hk
  rcases mem_union.mp hk with he | he
  · rcases mem_union.mp he with he | he
    · exact ⟨(mem_filter.mp (mem_product.mp he).1).1,
        (mem_product.mp (mem_product.mp he).2).1,
        (mem_product.mp (mem_product.mp he).2).2⟩
    · exact ⟨(mem_product.mp he).1,
        (mem_filter.mp (mem_product.mp (mem_product.mp he).2).1).1,
        (mem_product.mp (mem_product.mp he).2).2⟩
  · exact ⟨(mem_product.mp he).1,
      (mem_product.mp (mem_product.mp he).2).1,
      (mem_filter.mp (mem_product.mp (mem_product.mp he).2).2).1⟩
theorem hardAssemblySchwartzBoundary_subset
    (x Y h : ℝ) (hx : 0 ≤ x) (hY : Y ≤ 2*x)
    (lo hi : Fin 3 → ℕ) (weakOrder strictOrder : Finset (Fin 3 × Fin 3))
    (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (L : Fin 3 → Finset ℕ) (t : HardOriginalCell)
    (B : HardAssemblyAxisData (hardAssemblyCellAxes h L t)) (δ : Fin 3 → ℝ)
    (ht : t ∈ hardCompleteCells (hardOriginalDomain W V (L 0) (L 1) (L 2))
      (hardOriginalCellIndex h) (hardOriginalGate x Y lo hi weakOrder strictOrder)) :
    hardSchwartzBoundaryProducts (hardOriginalCellShorts h V t) roughShortTupleProduct
      B.N B.a B.b δ ⊆ Ioc 0 ⌊2*x⌋₊ := by
  obtain ⟨⟨qr,hqr⟩,_⟩ := hardAssemblyCell_nonempty h W V L
    (hardOriginalGate x Y lo hi weakOrder strictOrder) t ht
  intro n hn
  obtain ⟨⟨v,k⟩,hk,rfl⟩ := mem_image.mp hn
  obtain ⟨hv,hk⟩ := mem_product.mp hk
  obtain ⟨h₀,h₁,h₂⟩ := hardAssemblyBoundaryTriple_memAxes B δ hk
  have hz : ((qr,v,k) : HardOriginalAtom) ∈
      (hardOriginalDomain W V (L 0) (L 1) (L 2)).filter
        (fun z => hardOriginalCellIndex h z = t) := by
    rw [hardAssemblyCell_fiber]
    exact mem_product.mpr ⟨hqr,mem_product.mpr
      ⟨hv,mem_product.mpr ⟨h₀,mem_product.mpr ⟨h₁,h₂⟩⟩⟩⟩
  obtain ⟨hzT,hzt⟩ := mem_filter.mp hz
  have hg := (mem_filter.mp ht).2 (qr,v,k) hzT hzt
  have hlo : x < (hardOriginalProduct v k : ℝ) := hg.1.1
  have hhi : (hardOriginalProduct v k : ℝ) ≤ Y := hg.1.2.1
  exact mem_Ioc.mpr ⟨by exact_mod_cast hx.trans_lt hlo,
    Nat.le_floor (hhi.trans hY)⟩
private theorem eventually_hardAssembly_logPow_le_power (ν : ℝ) (hν : 0 < ν) (J : ℕ) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^J ≤ x^ν := by
  obtain ⟨K,hK,hBound⟩ := powerSaving_absorbs_logLoss
    (show 0 < ν/2 by linarith) 0 J
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show 0 < ν/2 by linarith)).eventually_ge_atTop K]
    with x hx hrad
  have hx₀ := zero_lt_one.trans_le hx
  have hp : 0 < x^(1-ν/2) := Real.rpow_pos_of_pos hx₀ _
  have hlog₀ := Real.log_nonneg hx
  have h₀ : (Real.log x)^J ≤ (1+Real.log x)^J :=
    pow_le_pow_left₀ hlog₀ (by linarith) _
  have h₁ : (1+Real.log x)^J ≤ K*x^(ν/2) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    have hh := hBound (x := x) hx
    simp only [pow_zero,div_one] at hh
    refine hh.trans_eq ?_
    rw [mul_left_comm (x^(1-ν/2)) K, ← Real.rpow_add hx₀, sub_add_cancel, Real.rpow_one]
  exact h₀.trans (h₁.trans (calc
    _ ≤ x^(ν/2)*x^(ν/2) := mul_le_mul_of_nonneg_right hrad (by positivity)
    _ = _ := by rw [← Real.rpow_add hx₀, show ν/2+ν/2 = ν by ring]))
theorem eventually_hardAssemblySchwartzCell_error_logSaving
    (ν : ℝ) (hν : 0 < ν) (A a b k : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ J : ℕ, ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∀ (hx : 1 ≤ x) (D : Fin 3 → Finset ℕ) (W : Finset (ℕ × ℕ))
        (V : Finset (ℕ × ℕ × ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ)
        (B : HardAssemblyAxisData D),
      let δ : Fin 3 → ℝ := fun _ => hardSchwartzLogWidth J x
      let hδ : ∀ i, 0 < δ i := fun _ => (hardSchwartzLogWidth_spec J hx).1
      let X := ⌊2*x⌋₊
      let E := hardSchwartzBoundaryProducts V roughShortTupleProduct B.N B.a B.b δ
      let T := hardOriginalDomain W V (D 0) (D 1) (D 2)
      let F := hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1)
      let f := hardAssemblyClippedWeights B δ hδ
      let G := hardOriginalAtomWeight c β (f 0) (f 1) (f 2)
      (∀ i, x^ν ≤ B.N i) → E ⊆ Ioc 0 X →
      (∀ s ∈ E, (∑ z ∈ T.filter (fun z => hardOriginalProduct z.2.1 z.2.2 = s),
        ‖F z-G z‖) ≤
          (C₀*(Real.log x)^k)*((s.divisors.card : ℝ)^a*((s+2).divisors.card : ℝ)^b)) →
      ‖(∑ z ∈ T, F z)-hardAssemblySchwartzCell W V c β B δ hδ‖ ≤ C*x/(Real.log x)^A := by
  let K := max (2^(4*a)-1) (2^(4*b)-1)
  let J := A*2+(k*2+K)
  let D₀ := 2+Real.log (4 : ℝ)
  have hD₀ : 0 < D₀ := by dsimp [D₀]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  let C := Real.sqrt (96*(C₀^2+1)*D₀^K)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨J,C,hC,?_⟩
  filter_upwards [(Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)),
    eventually_hardAssembly_logPow_le_power ν hν J] with x hlog hPow
  intro hx D W V c β B
  let L := Real.log x
  let δ : Fin 3 → ℝ := fun _ => hardSchwartzLogWidth J x
  let hδ : ∀ i, 0 < δ i := fun _ => (hardSchwartzLogWidth_spec J hx).1
  let X := ⌊2*x⌋₊
  let E := hardSchwartzBoundaryProducts V roughShortTupleProduct B.N B.a B.b δ
  let T := hardOriginalDomain W V (D 0) (D 1) (D 2)
  let F := hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1)
  let f := hardAssemblyClippedWeights B δ hδ
  let G := hardOriginalAtomWeight c β (f 0) (f 1) (f 2)
  change (∀ i, x^ν ≤ B.N i) → E ⊆ Ioc 0 X →
    (∀ s ∈ E, (∑ z ∈ T.filter (fun z => hardOriginalProduct z.2.1 z.2.2 = s),
      ‖F z-G z‖) ≤ (C₀*L^k)*((s.divisors.card : ℝ)^a*((s+2).divisors.card : ℝ)^b)) →
    ‖(∑ z ∈ T, F z)-(∑ z ∈ T, G z)‖ ≤ C*x/L^A
  intro hScale hE hFiber
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hL : 0 < L := by dsimp only [L]; linarith
  have hX : (X : ℝ) ≤ 2*x := Nat.floor_le (by positivity)
  have hX₂ : (X : ℝ)+2 ≤ 4*x := by linarith
  have hδle (i : Fin 3) : δ i ≤ 1/L^J := by
    have hh : L^J ≤ (1+L)^J := pow_le_pow_left₀ hL.le (by linarith) _
    simpa only [δ, hardSchwartzLogWidth, L, one_div] using
      one_div_le_one_div_of_le (pow_pos hL J) hh
  have hNinv (i : Fin 3) : 1/(B.N i) ≤ 1/L^J :=
    one_div_le_one_div_of_le (pow_pos hL J) (hPow.trans (hScale i))
  have hterm (i : Fin 3) : (2*δ i*B.N i+2)/B.N i ≤ 4/L^J := by
    calc
      _ = 2*δ i+2*(1/B.N i) := by field_simp [(B.positive i).ne'] <;> ring
      _ ≤ 4*(1/L^J) := by linarith only [hδle i,hNinv i]
      _ = _ := by ring
  have hCard : (E.card : ℝ) ≤ 24*x/L^J := by
    calc
      _ ≤ (X : ℝ)*∑ i : Fin 3, (2*δ i*B.N i+2)/B.N i :=
        hardAssemblySchwartzBoundary_card_le V B δ (fun i => (hδ i).le) X hE
      _ ≤ (2*x)*(∑ _i : Fin 3, 4/L^J) := mul_le_mul hX
        (sum_le_sum fun i _ => hterm i)
        (sum_nonneg fun i _ => div_nonneg
          (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hδ i).le) (B.positive i).le)
            (by norm_num)) (B.positive i).le)
        (by positivity)
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  have hlogUpper : 1+Real.log ((X : ℝ)+2) ≤ D₀*L := by
    have hl := Real.log_le_log (show 0 < (X : ℝ)+2 by positivity) hX₂
    rw [Real.log_mul (by norm_num) hx₀.ne'] at hl
    have hh := mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ 1+Real.log (4 : ℝ) by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)])
    dsimp only [D₀,L]
    nlinarith only [hl,hh]
  have hlogLower : 0 ≤ 1+Real.log ((X : ℝ)+2) := by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ (X : ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) X])
    linarith
  have hSq := hardOriginalCell_clipped_smoothing_error_sq_le W V c β B.N B.a B.b δ
    B.positive B.nonnegLeft B.endpoints hδ X a b (show 0 ≤ C₀*L^k by positivity)
  dsimp only at hSq
  simp only [← B.support 0,← B.support 1,← B.support 2] at hSq
  have hFirst : ‖(∑ z ∈ T, F z)-(∑ z ∈ T, G z)‖^2 ≤
      (C₀*L^k)^2*(E.card : ℝ)*((X:ℝ)+2)*(1+Real.log ((X:ℝ)+2))^K :=
    hSq hE hFiber
  have hPowId : (L^k)^2*L^K*(L^A)^2 = L^J := by
    rw [← pow_mul L k 2, ← pow_mul L A 2, ← pow_add, ← pow_add]
    congr 1
    dsimp only [J]
    omega
  have hConst : 96*C₀^2*D₀^K ≤ C^2 := by
    dsimp only [C]
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [show 0 ≤ D₀^K by positivity]
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ (C₀*L^k)^2*(E.card : ℝ)*((X:ℝ)+2)*(1+Real.log ((X:ℝ)+2))^K := hFirst
    _ ≤ (C₀*L^k)^2*(24*x/L^J)*(4*x)*(D₀*L)^K :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hCard (sq_nonneg _)) hX₂
          (by positivity) (by positivity)) (pow_le_pow_left₀ hlogLower hlogUpper K)
        (by positivity) (by positivity)
    _ = (96*C₀^2*D₀^K)*(x/L^A)^2 := by
      rw [hPowId.symm,mul_pow C₀,mul_pow D₀,div_pow]
      field_simp [hL.ne']
      ring
    _ ≤ C^2*(x/L^A)^2 := mul_le_mul_of_nonneg_right hConst (sq_nonneg _)
    _ = _ := by ring
private def hardAssemblyGatedSum
    (x Y : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ)) (L : Fin 3 → Finset ℕ)
    (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ) : ℂ :=
  ∑ z ∈ (hardOriginalDomain W V (L 0) (L 1) (L 2)).filter
    (hardOriginalGate x Y lo hi weak strict),
    hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1) z
private def hardAssemblyGatedBoundarySum
    (x Y h : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ)) (L : Fin 3 → Finset ℕ)
    (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ) : ℂ :=
  ∑ z ∈ hardBoundaryPoints (hardOriginalDomain W V (L 0) (L 1) (L 2))
    (hardOriginalCellIndex h) (hardOriginalGate x Y lo hi weak strict),
    hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1) z
private def hardAssemblyCellDomain
    (h : ℝ) (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (L : Fin 3 → Finset ℕ) (t : HardOriginalCell) : Finset HardOriginalAtom :=
  hardOriginalDomain (hardOriginalCellPairs h W t) (hardOriginalCellShorts h V t)
    (hardAssemblyCellAxes h L t 0) (hardAssemblyCellAxes h L t 1) (hardAssemblyCellAxes h L t 2)
private theorem hardAssemblyGatedSum_eq_cells_add_boundary
    (x Y h : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ)) (L : Fin 3 → Finset ℕ)
    (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ) :
    let T := hardOriginalDomain W V (L 0) (L 1) (L 2)
    let G := hardOriginalGate x Y lo hi weak strict
    let C := hardCompleteCells T (hardOriginalCellIndex h) G
    let F := hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1)
    hardAssemblyGatedSum x Y lo hi weak strict W V L c β =
      (∑ t ∈ C, ∑ z ∈ hardAssemblyCellDomain h W V L t, F z) +
        hardAssemblyGatedBoundarySum x Y h lo hi weak strict W V L c β := by
  dsimp only
  unfold hardAssemblyGatedSum hardAssemblyGatedBoundarySum
  rw [hardOriginalGated_sum_eq_rectangles_add_boundary x Y h]
  have h₀ (t : HardOriginalCell) : hardAssemblyCellAxes h L t 0 =
      hardOriginalCellAxis h (L 0) t.2.2.1 := rfl
  have h₁ (t : HardOriginalCell) : hardAssemblyCellAxes h L t 1 =
      hardOriginalCellAxis h (L 1) t.2.2.2.1 := rfl
  have h₂ (t : HardOriginalCell) : hardAssemblyCellAxes h L t 2 =
      hardOriginalCellAxis h (L 2) t.2.2.2.2 := rfl
  simp only [hardAssemblyCellDomain,h₀,h₁,h₂,hardOriginalDomain,sum_product]
theorem eventually_hardAssemblyGatedSum_logSaving
    (ν : ℝ) (hν : 0 < ν) (J A a b k : ℕ)
    {C₀ CBoundary CSingle : ℝ} (hC₀ : 0 ≤ C₀) (hBoundary₀ : 0 ≤ CBoundary)
    (hSingle₀ : 0 ≤ CSingle) :
    ∃ δOrder : ℕ, ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∀ (Y : ℝ) (hx : 1 ≤ x), Y ≤ 2*x →
      ∀ (lo hi baseLo baseHi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
        (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
        (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ),
      let L (i : Fin 3) := Ioc (baseLo i) (baseHi i)
      let h := ((Real.log x)^J)⁻¹
      let T := hardOriginalDomain W V (L 0) (L 1) (L 2)
      let G := hardOriginalGate x Y lo hi weak strict
      let Cset := hardCompleteCells T (hardOriginalCellIndex h) G
      let δ : Fin 3 → ℝ := fun _ => hardSchwartzLogWidth δOrder x
      let hδ : ∀ i, 0 < δ i := fun _ => (hardSchwartzLogWidth_spec δOrder hx).1
      (∀ z ∈ T, ∀ n ∈ hardOriginalRefinedCoordinates z, 0 < n ∧ (n : ℝ) ≤ 4*x) →
      (∀ i, x^ν ≤ (baseLo i : ℝ)+1) →
      ‖hardAssemblyGatedBoundarySum x Y h lo hi weak strict W V L c β‖ ≤
        CBoundary*x/(Real.log x)^A →
      (∀ t ∈ Cset, ∀ B : HardAssemblyAxisData (hardAssemblyCellAxes h L t),
        (∀ i, (baseLo i : ℝ)+1 ≤ B.N i) →
        let E := hardSchwartzBoundaryProducts (hardOriginalCellShorts h V t)
          roughShortTupleProduct B.N B.a B.b δ
        let f := hardAssemblyClippedWeights B δ hδ
        let F := hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1)
        let G' := hardOriginalAtomWeight c β (f 0) (f 1) (f 2)
        ∀ s ∈ E, (∑ z ∈ (hardAssemblyCellDomain h W V L t).filter
          (fun z => hardOriginalProduct z.2.1 z.2.2 = s), ‖F z-G' z‖) ≤
          (C₀*(Real.log x)^k)*((s.divisors.card : ℝ)^a*((s+2).divisors.card : ℝ)^b)) →
      (∀ t ∈ Cset, ∀ B : HardAssemblyAxisData (hardAssemblyCellAxes h L t),
        (∀ i, (baseLo i : ℝ)+1 ≤ B.N i) →
        ‖hardAssemblySchwartzCell (hardOriginalCellPairs h W t)
          (hardOriginalCellShorts h V t) c β B δ hδ‖ ≤
          CSingle*x/(Real.log x)^(A+8*(J+1))) →
      ‖hardAssemblyGatedSum x Y lo hi weak strict W V L c β‖ ≤ C*x/(Real.log x)^A := by
  let p := 8*(J+1)
  let H := (3+2*Real.log (4 : ℝ))^8
  have hH : 0 < H := pow_pos
    (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]) 8
  obtain ⟨δOrder, CE, hCE, hEdge⟩ := eventually_hardAssemblySchwartzCell_error_logSaving
    ν hν (A+p) a b k hC₀
  let C := H*(CE+CSingle)+CBoundary
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨δOrder,C,hC,?_⟩
  filter_upwards [hEdge, Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)]
    with x hEdgeX hlog Y hx hY lo hi baseLo baseHi weak strict W V c β
  let L (i : Fin 3) := Ioc (baseLo i) (baseHi i)
  let h := ((Real.log x)^J)⁻¹
  let T := hardOriginalDomain W V (L 0) (L 1) (L 2)
  let G := hardOriginalGate x Y lo hi weak strict
  let Cset := hardCompleteCells T (hardOriginalCellIndex h) G
  let δ : Fin 3 → ℝ := fun _ => hardSchwartzLogWidth δOrder x
  let hδ : ∀ i, 0 < δ i := fun _ => (hardSchwartzLogWidth_spec δOrder hx).1
  dsimp only
  intro hCoords hLong hBoundary hFiber hSingle
  have hlog₀ : 0 < Real.log x := by linarith
  have hh : 0 < h := inv_pos.mpr (pow_pos hlog₀ _)
  have hpow : 1 ≤ (Real.log x)^J := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog J
  have hh₁ : h ≤ 1 := by
    dsimp only [h]
    rw [← one_div]
    exact (div_le_one (pow_pos hlog₀ _)).2 hpow
  let F := hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1)
  let cell (t : HardOriginalCell) := ∑ z ∈ hardAssemblyCellDomain h W V L t, F z
  have hCell (t : HardOriginalCell) (ht : t ∈ Cset) :
      ‖cell t‖ ≤ (CE+CSingle)*x/(Real.log x)^(A+p) := by
    obtain ⟨_,hne⟩ := hardAssemblyCell_nonempty h W V L G t ht
    obtain ⟨B,hB⟩ := hardAssemblyAxisData_exists hh hh₁ baseLo baseHi t hne
    let sm := hardAssemblySchwartzCell (hardOriginalCellPairs h W t)
      (hardOriginalCellShorts h V t) c β B δ hδ
    have hCut := hEdgeX hx (hardAssemblyCellAxes h L t) (hardOriginalCellPairs h W t)
      (hardOriginalCellShorts h V t) c β B
      (fun i => (hLong i).trans (hB i))
      (hardAssemblySchwartzBoundary_subset x Y h (by linarith) hY lo hi weak strict
        W V L t B δ ht) (hFiber t ht B hB)
    have hSmooth : ‖sm‖ ≤ CSingle*x/(Real.log x)^(A+p) := hSingle t ht B hB
    calc
      _ = ‖(cell t-sm)+sm‖ := by rw [sub_add_cancel]
      _ ≤ ‖cell t-sm‖+‖sm‖ := norm_add_le _ _
      _ ≤ CE*x/(Real.log x)^(A+p)+CSingle*x/(Real.log x)^(A+p) :=
        add_le_add hCut hSmooth
      _ = _ := by ring
  have hCount : (Cset.card : ℝ) ≤ H*(Real.log x)^p :=
    hardOriginalCompleteCells_card_log_le hx hlog J T G hCoords
  have hEq : hardAssemblyGatedSum x Y lo hi weak strict W V L c β =
      (∑ t ∈ Cset, cell t)+hardAssemblyGatedBoundarySum x Y h lo hi weak strict W V L c β :=
    hardAssemblyGatedSum_eq_cells_add_boundary x Y h lo hi weak strict W V L c β
  rw [hEq]
  calc
    _ ≤ ‖∑ t ∈ Cset, cell t‖+
        ‖hardAssemblyGatedBoundarySum x Y h lo hi weak strict W V L c β‖ := norm_add_le _ _
    _ ≤ (∑ t ∈ Cset, ‖cell t‖)+CBoundary*x/(Real.log x)^A :=
      add_le_add (norm_sum_le _ _) hBoundary
    _ ≤ (∑ _t ∈ Cset, (CE+CSingle)*x/(Real.log x)^(A+p))+CBoundary*x/(Real.log x)^A :=
      add_le_add (sum_le_sum hCell) le_rfl
    _ = (Cset.card : ℝ)*((CE+CSingle)*x/(Real.log x)^(A+p))+CBoundary*x/(Real.log x)^A := by
      simp
    _ ≤ (H*(Real.log x)^p)*((CE+CSingle)*x/(Real.log x)^(A+p))+CBoundary*x/(Real.log x)^A :=
      add_le_add (mul_le_mul_of_nonneg_right hCount (by positivity)) le_rfl
    _ = _ := by
      dsimp only [C]
      rw [pow_add]
      field_simp [hlog₀.ne'] <;> ring
private def hardAssemblyAtomProduct (z : HardOriginalAtom) : ℕ :=
  hardOriginalProduct z.2.1 z.2.2
private theorem hardAssembly_product_pair_fiber_card_le
    (T : Finset HardOriginalAtom) (qr : ℕ × ℕ) {n : ℕ} (hn : n ≠ 0) :
    (T.filter (fun z => z.1 = qr ∧ hardAssemblyAtomProduct z = n)).card ≤
      n.divisors.card^7 := by
  let V := n.divisors
  let R := (V ×ˢ (V ×ˢ (V ×ˢ V))) ×ˢ (V ×ˢ (V ×ˢ V))
  let U := T.filter (fun z => z.1 = qr ∧ hardAssemblyAtomProduct z = n)
  have hMaps : Set.MapsTo Prod.snd (↑U : Set HardOriginalAtom) (↑R : Set _) := by
    intro z hz
    change z ∈ U at hz
    have hprod := (mem_filter.mp hz).2.2
    obtain ⟨w,⟨⟨m,d₀,d₁,d₂⟩,⟨k₀,k₁,k₂⟩⟩⟩ := z
    have he : m*d₀*d₁*d₂*(k₀*k₁*k₂) = n := hprod
    have hm : m ∣ n := ⟨d₀*d₁*d₂*k₀*k₁*k₂, by rw [← he]; ac_rfl⟩
    have hd₀ : d₀ ∣ n := ⟨m*d₁*d₂*k₀*k₁*k₂, by rw [← he]; ac_rfl⟩
    have hd₁ : d₁ ∣ n := ⟨m*d₀*d₂*k₀*k₁*k₂, by rw [← he]; ac_rfl⟩
    have hd₂ : d₂ ∣ n := ⟨m*d₀*d₁*k₀*k₁*k₂, by rw [← he]; ac_rfl⟩
    have hk₀ : k₀ ∣ n := ⟨m*d₀*d₁*d₂*k₁*k₂, by rw [← he]; ac_rfl⟩
    have hk₁ : k₁ ∣ n := ⟨m*d₀*d₁*d₂*k₀*k₂, by rw [← he]; ac_rfl⟩
    have hk₂ : k₂ ∣ n := ⟨m*d₀*d₁*d₂*k₀*k₁, by rw [← he]; ac_rfl⟩
    exact mem_product.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hm,hn⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₀,hn⟩,
        mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁,hn⟩,Nat.mem_divisors.mpr ⟨hd₂,hn⟩⟩⟩⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hk₀,hn⟩,
        mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hk₁,hn⟩,Nat.mem_divisors.mpr ⟨hk₂,hn⟩⟩⟩⟩
  have hInjective : Set.InjOn Prod.snd (↑U : Set HardOriginalAtom) := by
    intro z hz z' hz' he
    change z ∈ U at hz
    change z' ∈ U at hz'
    exact Prod.ext ((mem_filter.mp hz).2.1.trans (mem_filter.mp hz').2.1.symm) he
  calc
    _ ≤ R.card := card_le_card_of_injOn Prod.snd hMaps hInjective
    _ = _ := by simp only [R,V,card_product]; ring
private theorem hardAssembly_residue_negTwo_iff (w n : ℕ) :
    (n : ZMod w) = -2 ↔ w ∣ n+2 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    calc
      (n : ZMod w) = ((n : ZMod w)+2)-2 := by ring
      _ = _ := by rw [h,zero_sub]
private theorem hardAssembly_divisorCard_le_of_dvd {d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    d.divisors.card ≤ n.divisors.card :=
  card_le_card fun _ he => Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp he).1.trans hd,hn⟩
private theorem hardAssembly_residuePair_weight_le (W : Finset (ℕ × ℕ)) (n b : ℕ) :
    (∑ qr ∈ W, hardBandResidueWeight qr n * ((qr.1*qr.2).divisors.card : ℝ)^b) ≤
      ((n+2).divisors.card : ℝ)^(b+2) := by
  let U := W.filter (fun qr => qr.1*qr.2 ∣ n+2)
  let V := (n+2).divisors ×ˢ (n+2).divisors
  have hn : n+2 ≠ 0 := by omega
  have hU : U ⊆ V := by
    intro qr hqr
    have hd := (mem_filter.mp hqr).2
    have h₀ : qr.1 ∣ qr.1*qr.2 := ⟨qr.2,rfl⟩
    have h₁ : qr.2 ∣ qr.1*qr.2 := ⟨qr.1,Nat.mul_comm _ _⟩
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h₀.trans hd,hn⟩,
      Nat.mem_divisors.mpr ⟨h₁.trans hd,hn⟩⟩
  have hCard : (U.card : ℝ) ≤ ((n+2).divisors.card : ℝ)^2 := by
    have h := card_le_card hU
    simp only [V,card_product,← pow_two] at h
    exact_mod_cast h
  calc
    _ = ∑ qr ∈ U, ((qr.1*qr.2).divisors.card : ℝ)^b := by
      simp only [U,sum_filter,hardBandResidueWeight,hardAssembly_residue_negTwo_iff]
      apply sum_congr rfl
      intro qr hqr
      split_ifs <;> simp
    _ ≤ ∑ _qr ∈ U, ((n+2).divisors.card : ℝ)^b := by
      apply sum_le_sum
      intro qr hqr
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      exact_mod_cast hardAssembly_divisorCard_le_of_dvd hn (mem_filter.mp hqr).2
    _ = (U.card : ℝ)*((n+2).divisors.card : ℝ)^b := by simp
    _ ≤ ((n+2).divisors.card : ℝ)^2*((n+2).divisors.card : ℝ)^b :=
      mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by rw [pow_add]; ring
private theorem hardAssembly_principalPair_weight_le (W : Finset (ℕ × ℕ)) (n b : ℕ) :
    (∑ qr ∈ W, hardBandPrincipalWeight qr n * ((qr.1*qr.2).divisors.card : ℝ)^b) ≤
      ∑ qr ∈ W, ((qr.1*qr.2).divisors.card : ℝ)^b*((qr.1*qr.2).totient : ℝ)⁻¹ := by
  apply sum_le_sum
  intro qr hqr
  unfold hardBandPrincipalWeight
  split_ifs
  · exact le_of_eq (mul_comm _ _)
  · simp only [zero_mul]
    positivity
theorem hardAssemblyOriginalProduct_fiber_le
    (T : Finset HardOriginalAtom) (W : Finset (ℕ × ℕ)) (F : HardOriginalAtom → ℂ)
    (a b : ℕ) {C : ℝ} (hC : 0 ≤ C) (hW : ∀ z ∈ T, z.1 ∈ W)
    (hF : ∀ z ∈ T, ‖F z‖ ≤ C*((hardAssemblyAtomProduct z).divisors.card : ℝ)^a *
      ((z.1.1*z.1.2).divisors.card : ℝ)^b *
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)))
    {n : ℕ} (hn : n ≠ 0) :
    (∑ z ∈ T.filter (fun z => hardAssemblyAtomProduct z = n), ‖F z‖) ≤
      C*(n.divisors.card : ℝ)^(a+7) *
        (((n+2).divisors.card : ℝ)^(b+2) +
          ∑ qr ∈ W, ((qr.1*qr.2).divisors.card : ℝ)^b*((qr.1*qr.2).totient : ℝ)⁻¹) := by
  let U := T.filter (fun z => hardAssemblyAtomProduct z = n)
  let V (qr : ℕ × ℕ) := T.filter (fun z => z.1 = qr ∧ hardAssemblyAtomProduct z = n)
  let g (qr : ℕ × ℕ) := ((qr.1*qr.2).divisors.card : ℝ)^b *
    (hardBandResidueWeight qr n + hardBandPrincipalWeight qr n)
  let H := C*(n.divisors.card : ℝ)^a
  let H' := C*(n.divisors.card : ℝ)^(a+7)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hH' : 0 ≤ H' := by dsimp only [H']; positivity
  have hg (qr : ℕ × ℕ) : 0 ≤ g qr := by
    have h₀ : 0 ≤ hardBandResidueWeight qr n := by
      unfold hardBandResidueWeight
      split_ifs <;> norm_num
    have h₁ : 0 ≤ hardBandPrincipalWeight qr n := by
      unfold hardBandPrincipalWeight
      split_ifs <;> positivity
    exact mul_nonneg (by positivity) (add_nonneg h₀ h₁)
  have hSplit : (∑ z ∈ U, ‖F z‖) = ∑ qr ∈ W, ∑ z ∈ V qr, ‖F z‖ := by
    calc
      _ = ∑ z ∈ U, ∑ qr ∈ W, if z.1 = qr then ‖F z‖ else 0 := by
        apply sum_congr rfl
        intro z hz
        have hzW := hW z (mem_filter.mp hz).1
        simp [Finset.sum_ite_eq, hzW]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro qr hqr
        rw [← sum_filter]
        congr 1
        ext z
        simp only [U,V,mem_filter]
        tauto
  have hV (qr : ℕ × ℕ) :
      (∑ z ∈ V qr, ‖F z‖) ≤ H' * g qr := by
    have hCard : ((V qr).card : ℝ) ≤ (n.divisors.card : ℝ)^7 := by
      exact_mod_cast hardAssembly_product_pair_fiber_card_le T qr hn
    calc
      _ ≤ ∑ _z ∈ V qr, H*g qr := by
        apply sum_le_sum
        intro z hz
        obtain ⟨hzT,hqr,he⟩ := mem_filter.mp hz
        have hh := hF z hzT
        rw [hqr,he] at hh
        simpa only [H,g,mul_assoc] using hh
      _ = ((V qr).card : ℝ)*(H*g qr) := by simp
      _ ≤ (n.divisors.card : ℝ)^7*(H*g qr) :=
        mul_le_mul_of_nonneg_right hCard (mul_nonneg hH (hg qr))
      _ = _ := by simp only [H,H',pow_add]; ring
  calc
    _ = _ := hSplit
    _ ≤ ∑ qr ∈ W, H'*g qr := sum_le_sum fun qr _ => hV qr
    _ = H'*((∑ qr ∈ W, hardBandResidueWeight qr n*((qr.1*qr.2).divisors.card : ℝ)^b) +
        (∑ qr ∈ W, hardBandPrincipalWeight qr n*((qr.1*qr.2).divisors.card : ℝ)^b)) := by
      rw [← mul_sum, ← sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro qr hqr
      dsimp only [g]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (hardAssembly_residuePair_weight_le W n b)
        (hardAssembly_principalPair_weight_le W n b)) hH'
private theorem hardAssembly_pairTotient_harmonic_le (W : Finset (ℕ × ℕ)) (b : ℕ)
    {X : ℝ} (hX : 1 ≤ X)
    (hW : ∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ X) :
    (∑ qr ∈ W, ((qr.1*qr.2).divisors.card : ℝ)^b*((qr.1*qr.2).totient : ℝ)⁻¹) ≤
      (1+Real.log X)^(2^(b+3)) := by
  exact (by
      let w (qr : ℕ × ℕ) := qr.1*qr.2
      let V := W.image w
      let p (u : ℕ) := (u.divisors.card : ℝ)^(b+1)/(u : ℝ)
      have hV (u : ℕ) (hu : u ∈ V) : 0 < u ∧ (u : ℝ) ≤ X := by
        obtain ⟨qr,hqr,rfl⟩ := mem_image.mp hu
        exact hW qr hqr
      have hCard (u : ℕ) (hu : u ∈ V) :
          ((W.filter fun qr => w qr = u).card : ℝ) ≤ (u.divisors.card : ℝ)^2 := by
        have hsub : (W.filter fun qr => w qr = u) ⊆ u.divisors ×ˢ u.divisors := by
          intro qr hqr
          have he : qr.1*qr.2 = u := (mem_filter.mp hqr).2
          have hd₀ : qr.1 ∣ u := ⟨qr.2,he.symm⟩
          have hd₁ : qr.2 ∣ u := ⟨qr.1,by rw [← he,Nat.mul_comm]⟩
          exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₀,(hV u hu).1.ne'⟩,
            Nat.mem_divisors.mpr ⟨hd₁,(hV u hu).1.ne'⟩⟩
        have hh := card_le_card hsub
        rw [card_product,← pow_two] at hh
        exact_mod_cast hh
      calc
        _ ≤ ∑ qr ∈ W, p (w qr) := by
          apply sum_le_sum
          intro qr hqr
          let u := w qr
          have hu : u ≠ 0 := (hW qr hqr).1.ne'
          have hphi : (u.totient : ℝ)⁻¹ ≤ (u.divisors.card : ℝ)/(u : ℝ) := by
            simpa only [fouvryTau_order_one hu,Nat.cast_one,mul_one,fouvryTau_two,one_div] using
              fouvryTau_div_totient_le 1 u
          calc
            _ ≤ (u.divisors.card : ℝ)^b*((u.divisors.card : ℝ)/(u : ℝ)) :=
              mul_le_mul_of_nonneg_left hphi (by positivity)
            _ = _ := by simp only [p,u,w,pow_succ,div_eq_mul_inv,mul_assoc]
        _ = ∑ u ∈ V, ∑ qr ∈ W.filter (fun qr => w qr = u), p u :=
          (sum_fiberwise_of_maps_to' (fun _ hqr => mem_image_of_mem w hqr) p).symm
        _ = ∑ u ∈ V, ((W.filter fun qr => w qr = u).card : ℝ)*p u := by
          simp only [sum_const,nsmul_eq_mul]
        _ ≤ ∑ u ∈ V, (u.divisors.card : ℝ)^(b+3)/(u : ℝ) := by
          apply sum_le_sum
          intro u hu
          calc
            _ ≤ (u.divisors.card : ℝ)^2*p u :=
              mul_le_mul_of_nonneg_right (hCard u hu) (by dsimp only [p]; positivity)
            _ = _ := by rw [show b+3 = 2+(b+1) by omega,pow_add]; simp [p,div_eq_mul_inv,mul_assoc]
        _ ≤ ∑ u ∈ Ioc 0 ⌊X⌋₊, (fouvryTau (2^(b+3)) u : ℝ)/(u : ℝ) := by
          apply le_trans _ (sum_le_sum_of_subset_of_nonneg
            (fun u hu => mem_Ioc.mpr ⟨(hV u hu).1,Nat.le_floor (hV u hu).2⟩)
            (fun _ _ _ => by positivity))
          apply sum_le_sum
          intro u hu
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          rw [← fouvryTau_two]
          exact_mod_cast fouvryTau_pow_le 2 (b+3) (hV u hu).1.ne'
        _ ≤ _ := sum_fouvryTau_div_le_real _ hX)
theorem hardAssemblyOriginalProduct_fiber_logEnvelope
    {x : ℝ} (hx : 1 ≤ x) (hlog : 1 ≤ Real.log x)
    (T : Finset HardOriginalAtom) (W : Finset (ℕ × ℕ)) (F : HardOriginalAtom → ℂ)
    (a b k : ℕ) {C : ℝ} (hC : 0 ≤ C) (hW : ∀ z ∈ T, z.1 ∈ W)
    (hMod : ∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x)
    (hF : ∀ z ∈ T, ‖F z‖ ≤ (C*(Real.log x)^k)*((hardAssemblyAtomProduct z).divisors.card : ℝ)^a *
      ((z.1.1*z.1.2).divisors.card : ℝ)^b *
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)))
    {n : ℕ} (hn : n ≠ 0) :
    (∑ z ∈ T.filter (fun z => hardAssemblyAtomProduct z = n), ‖F z‖) ≤
      (C*(1+(2+Real.log 4)^(2^(b+3)))*(Real.log x)^(k+2^(b+3))) *
        ((n.divisors.card : ℝ)^(a+7)*((n+2).divisors.card : ℝ)^(b+2)) := by
  let L := Real.log x
  let P := 2^(b+3)
  let D := 2+Real.log (4 : ℝ)
  let W₀ := (n.divisors.card : ℝ)^(a+7)
  let W₁ := ((n+2).divisors.card : ℝ)^(b+2)
  have hLP : 1 ≤ L^P := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog P
  have hW₁ : 1 ≤ W₁ := by
    have hd : (1 : ℝ) ≤ ((n+2).divisors.card : ℝ) := by
      exact_mod_cast (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩ :
        0 < (n+2).divisors.card)
    simpa only [one_pow,W₁] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hd (b+2)
  have hD : 0 < D := by dsimp only [D]; linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  have hx₀ := zero_lt_one.trans_le hx
  have hU : 0 ≤ 1+Real.log (4*x) := by linarith [Real.log_nonneg (show 1 ≤ 4*x by linarith)]
  have hLUpper : 1+Real.log (4*x) ≤ D*L := by
    rw [Real.log_mul (by norm_num) hx₀.ne']
    have hh := mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ 1+Real.log (4:ℝ) by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)])
    dsimp only [D,L]
    nlinarith only [hh]
  have hHarm : (∑ qr ∈ W, ((qr.1*qr.2).divisors.card : ℝ)^b*
        ((qr.1*qr.2).totient : ℝ)⁻¹) ≤ D^P*L^P := by
    refine (hardAssembly_pairTotient_harmonic_le W b (by linarith : 1 ≤ 4*x) hMod).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ hU hLUpper P
  have hf := hardAssemblyOriginalProduct_fiber_le T W F a b
    (show 0 ≤ C*L^k by positivity) hW hF hn
  calc
    _ ≤ (C*L^k)*W₀*(W₁+(∑ qr ∈ W, ((qr.1*qr.2).divisors.card : ℝ)^b *
          ((qr.1*qr.2).totient : ℝ)⁻¹)) := hf
    _ ≤ (C*L^k)*W₀*(W₁+D^P*L^P) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hHarm) (by dsimp only [W₀]; positivity)
    _ ≤ (C*L^k)*W₀*(W₁*L^P+W₁*(D^P*L^P)) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp only [W₀]; positivity)
      exact add_le_add
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hLP (by positivity : 0 ≤ W₁))
        (by
          have hh := mul_le_mul_of_nonneg_right hW₁ (by positivity : 0 ≤ D^P*L^P)
          simpa only [one_mul] using hh)
    _ = _ := by simp only [L,D,P,W₀,W₁,pow_add]; ring
private theorem hardAssemblyDiscrepancy_norm_le (qr : ℕ × ℕ) (n : ℕ) :
    ‖(hardBandResidueWeight qr n : ℂ)-(hardBandPrincipalWeight qr n : ℂ)‖ ≤
      hardBandResidueWeight qr n + hardBandPrincipalWeight qr n := by
  have h₀ : 0 ≤ hardBandResidueWeight qr n := by
    unfold hardBandResidueWeight
    split_ifs <;> norm_num
  have h₁ : 0 ≤ hardBandPrincipalWeight qr n := by
    unfold hardBandPrincipalWeight
    split_ifs <;> positivity
  exact (norm_sub_le _ _).trans_eq (by rw [Complex.norm_of_nonneg h₀,Complex.norm_of_nonneg h₁])
private theorem hardAssemblySmoothAtom_difference_le {D : Fin 3 → Finset ℕ}
    (B : HardAssemblyAxisData D) (δ : Fin 3 → ℝ) (hδ : ∀ i, 0 < δ i)
    (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ) (z : HardOriginalAtom)
    (h₀ : z.2.2.1 ∈ D 0) (h₁ : z.2.2.2.1 ∈ D 1) (h₂ : z.2.2.2.2 ∈ D 2) :
    let f := hardAssemblyClippedWeights B δ hδ
    ‖hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1) z -
      hardOriginalAtomWeight c β (f 0) (f 1) (f 2) z‖ ≤
      ‖c z.1‖*‖β z.2.1‖*(hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
        hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)) := by
  let f := hardAssemblyClippedWeights B δ hδ
  let d := (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) : ℂ) -
    (hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z) : ℂ)
  let u := f 0 z.2.2.1*(f 1 z.2.2.2.1*f 2 z.2.2.2.2)
  have hnorm : ‖1-u‖ ≤ 1 := by
    rw [norm_sub_rev]
    have hh := hardSchwartzTripleNatWeight_sub_one_norm_le B.N B.a B.b δ
      B.positive B.nonnegLeft B.endpoints hδ z.2.2.1 z.2.2.2.1 z.2.2.2.2
      (B.support 0 ▸ h₀) (B.support 1 ▸ h₁) (B.support 2 ▸ h₂)
    refine hh.trans ?_
    split_ifs <;> norm_num
  have he : hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1) z -
      hardOriginalAtomWeight c β (f 0) (f 1) (f 2) z =
      c z.1*β z.2.1*d*(1-u) := by
    have hCore (g₀ g₁ g₂ : ℕ → ℂ) : hardOriginalAtomWeight c β g₀ g₁ g₂ z =
        c z.1*((g₀ z.2.2.1*g₁ z.2.2.2.1*g₂ z.2.2.2.2)*(β z.2.1*d)) := by
      simp only [hardOriginalAtomWeight, d, hardBandWeights_cast_sub_eq, hardAssemblyAtomProduct]
      first
      | rfl
      | by_cases hR : (hardOriginalProduct z.2.1 z.2.2 : ZMod (z.1.1*z.1.2)) = -2 <;>
          by_cases hP : (hardOriginalProduct z.2.1 z.2.2).Coprime (z.1.1*z.1.2) <;>
          simp only [hR,hP,if_true,if_false]
    simp only [hCore, u]
    ring
  change ‖hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1) z -
    hardOriginalAtomWeight c β (f 0) (f 1) (f 2) z‖ ≤ _
  rw [he]
  simp only [norm_mul]
  calc
    _ ≤ ‖c z.1‖*‖β z.2.1‖*‖d‖*1 := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left (hardAssemblyDiscrepancy_norm_le z.1
        (hardAssemblyAtomProduct z)) (by positivity)
theorem eventually_hardAssemblyGatedSum_of_atomEnvelope
    (ν : ℝ) (hν : 0 < ν) (J A a b k : ℕ)
    {C₀ CBoundary CSingle : ℝ} (hC₀ : 0 ≤ C₀) (hBoundary₀ : 0 ≤ CBoundary)
    (hSingle₀ : 0 ≤ CSingle) :
    ∃ δOrder : ℕ, ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∀ (Y : ℝ) (hx : 1 ≤ x), Y ≤ 2*x →
      ∀ (lo hi baseLo baseHi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
        (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
        (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ),
      let L (i : Fin 3) := Ioc (baseLo i) (baseHi i)
      let h := ((Real.log x)^J)⁻¹
      let T := hardOriginalDomain W V (L 0) (L 1) (L 2)
      let G := hardOriginalGate x Y lo hi weak strict
      let Cset := hardCompleteCells T (hardOriginalCellIndex h) G
      let δ : Fin 3 → ℝ := fun _ => hardSchwartzLogWidth δOrder x
      let hδ : ∀ i, 0 < δ i := fun _ => (hardSchwartzLogWidth_spec δOrder hx).1
      (∀ z ∈ T, ∀ n ∈ hardOriginalRefinedCoordinates z, 0 < n ∧ (n : ℝ) ≤ 4*x) →
      (∀ i, x^ν ≤ (baseLo i : ℝ)+1) →
      (∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x) →
      (∀ z ∈ T, ‖c z.1‖*‖β z.2.1‖ ≤
        (C₀*(Real.log x)^k)*((hardAssemblyAtomProduct z).divisors.card : ℝ)^a*
          ((z.1.1*z.1.2).divisors.card : ℝ)^b) →
      ‖hardAssemblyGatedBoundarySum x Y h lo hi weak strict W V L c β‖ ≤
        CBoundary*x/(Real.log x)^A →
      (∀ t ∈ Cset, ∀ B : HardAssemblyAxisData (hardAssemblyCellAxes h L t),
        (∀ i, (baseLo i : ℝ)+1 ≤ B.N i) →
        ‖hardAssemblySchwartzCell (hardOriginalCellPairs h W t)
          (hardOriginalCellShorts h V t) c β B δ hδ‖ ≤
          CSingle*x/(Real.log x)^(A+8*(J+1))) →
      ‖hardAssemblyGatedSum x Y lo hi weak strict W V L c β‖ ≤ C*x/(Real.log x)^A := by
  let P := 2^(b+3)
  let C₁ := C₀*(1+(2+Real.log (4 : ℝ))^P)
  have hC₁ : 0 ≤ C₁ := by
    have hbase : 0 ≤ 2+Real.log (4 : ℝ) := by
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    dsimp only [C₁]
    positivity
  obtain ⟨δOrder,C,hC,hMain⟩ := eventually_hardAssemblyGatedSum_logSaving ν hν J A
    (a+7) (b+2) (k+P) hC₁ hBoundary₀ hSingle₀
  refine ⟨δOrder,C,hC,?_⟩
  filter_upwards [hMain, Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)]
    with x hMainX hlog Y hx hY lo hi baseLo baseHi weak strict W V c β
  let h := ((Real.log x)^J)⁻¹
  let L (i : Fin 3) := Ioc (baseLo i) (baseHi i)
  let T := hardOriginalDomain W V (L 0) (L 1) (L 2)
  let G := hardOriginalGate x Y lo hi weak strict
  let δ : Fin 3 → ℝ := fun _ => hardSchwartzLogWidth δOrder x
  let hδ : ∀ i, 0 < δ i := fun _ => (hardSchwartzLogWidth_spec δOrder hx).1
  dsimp only
  intro hCoords hLong hMod hAtom hBoundary hSingle
  refine hMainX Y hx hY lo hi baseLo baseHi weak strict W V c β hCoords hLong hBoundary ?_ hSingle
  intro t ht B hScale
  dsimp only
  intro n hn
  let S := hardAssemblyCellDomain h W V L t
  let E := hardSchwartzBoundaryProducts (hardOriginalCellShorts h V t)
        roughShortTupleProduct B.N B.a B.b δ
  let f := hardAssemblyClippedWeights B δ hδ
  let F (z : HardOriginalAtom) :=
    hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1) z -
      hardOriginalAtomWeight c β (f 0) (f 1) (f 2) z
  have hn₀ : 0 < n := (mem_Ioc.mp
      (hardAssemblySchwartzBoundary_subset x Y h (zero_le_one.trans hx) hY
        lo hi weak strict W V L t B δ ht (show n ∈ E from hn))).1
  have hS : S ⊆ T := by
    intro z hz
    have hfiber := hardAssemblyCell_fiber h W V L t
    change z ∈ hardOriginalDomain (hardOriginalCellPairs h W t) (hardOriginalCellShorts h V t)
      (hardAssemblyCellAxes h L t 0) (hardAssemblyCellAxes h L t 1) (hardAssemblyCellAxes h L t 2) at hz
    rw [← hfiber] at hz
    exact (mem_filter.mp hz).1
  have hp (z : HardOriginalAtom) (hz : z ∈ S) :
      ‖F z‖ ≤ (C₀*(Real.log x)^k)*((hardAssemblyAtomProduct z).divisors.card : ℝ)^a*
        ((z.1.1*z.1.2).divisors.card : ℝ)^b *
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)) := by
    obtain ⟨_,_,h₀,h₁,h₂⟩ : z.1 ∈ hardOriginalCellPairs h W t ∧
        z.2.1 ∈ hardOriginalCellShorts h V t ∧
        z.2.2.1 ∈ hardAssemblyCellAxes h L t 0 ∧ z.2.2.2.1 ∈ hardAssemblyCellAxes h L t 1 ∧
        z.2.2.2.2 ∈ hardAssemblyCellAxes h L t 2 := by
      simpa only [S,hardAssemblyCellDomain,hardOriginalDomain,mem_product] using hz
    refine (hardAssemblySmoothAtom_difference_le B δ hδ c β z h₀ h₁ h₂).trans ?_
    exact mul_le_mul_of_nonneg_right (hAtom z (hS hz))
      ((norm_nonneg _).trans (hardAssemblyDiscrepancy_norm_le z.1 (hardAssemblyAtomProduct z)))
  exact hardAssemblyOriginalProduct_fiber_logEnvelope hx hlog S W F a b k hC₀
    (fun z hz => (mem_product.mp (hS hz)).1) hMod hp hn₀.ne'
private def hardAssemblyRoughDivisors (P D : ℕ) : Finset ℕ :=
  P.divisors.filter fun d => d ≤ D
private def hardAssemblyExtractedAxes (lo hi : Fin 3 → ℕ) (D : ℕ) : Fin 3 → Finset ℕ :=
  fun i => Ioc (lo i/D) (hi i)
private def hardAssemblyMöbiusShorts (M : Finset ℕ) (P D : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  let Q := hardAssemblyRoughDivisors P D
  M ×ˢ (Q ×ˢ (Q ×ˢ Q))
private def hardAssemblyMöbiusShortWeight (α : ℕ → ℂ) (v : ℕ × ℕ × ℕ × ℕ) : ℂ :=
  α v.1*(ArithmeticFunction.moebius v.2.1 : ℂ)*
    (ArithmeticFunction.moebius v.2.2.1 : ℂ)*(ArithmeticFunction.moebius v.2.2.2 : ℂ)
private theorem hardAssemblyDvdAxis_image_eq {d D lo hi : ℕ}
    (hd₀ : 0 < d) (hd : d ≤ D) (hD : 0 < D) :
    ((Ioc (lo/D) hi).filter (fun k => d*k ∈ Ioc lo hi)).image (fun k => d*k) =
      (Ioc lo hi).filter (fun n => d ∣ n) := by
  ext n
  constructor
  · intro hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    exact mem_filter.mpr ⟨(mem_filter.mp hk).2,dvd_mul_right _ _⟩
  · intro hn
    obtain ⟨hnI,hnd⟩ := mem_filter.mp hn
    obtain ⟨k,rfl⟩ := hnd
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hnI
    have hklo : lo/D < k := by
      apply lt_of_not_ge
      intro hcontra
      have hkd : k*D ≤ lo := (Nat.le_div_iff_mul_le hD).mp hcontra
      have hle : d*k ≤ lo := (Nat.mul_le_mul_right k hd).trans
        ((Nat.mul_comm D k).trans_le hkd)
      exact (not_le_of_gt hlo) hle
    have hkhi : k ≤ hi := by
      exact (by simpa only [one_mul] using
        Nat.mul_le_mul_right k (show 1 ≤ d by omega) : k ≤ d*k).trans hhi
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hklo,hkhi⟩,hnI⟩,rfl⟩
private def hardAssemblyTruncatedAxis (P D lo hi : ℕ) (F : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Ioc lo hi, (roughTruncatedWeight P D n : ℂ)*F n
private theorem hardAssemblyTruncatedAxis_expand {P D : ℕ} (hP : P ≠ 0) (hD : 0 < D)
    (lo hi : ℕ) (F : ℕ → ℂ) :
    hardAssemblyTruncatedAxis P D lo hi F =
      ∑ d ∈ hardAssemblyRoughDivisors P D, ∑ k ∈ Ioc (lo/D) hi,
        (if d*k ∈ Ioc lo hi then (ArithmeticFunction.moebius d : ℂ) else 0)*F (d*k) := by
  let Q := hardAssemblyRoughDivisors P D
  unfold hardAssemblyTruncatedAxis
  calc
    _ = ∑ n ∈ Ioc lo hi, ∑ d ∈ Q,
        if d ∣ n then (ArithmeticFunction.moebius d : ℂ)*F n else 0 := by
      apply sum_congr rfl
      intro n hn
      simp only [roughTruncatedWeight,Complex.ofReal_sum,sum_mul,Q,hardAssemblyRoughDivisors]
      apply sum_congr rfl
      intro d hd
      split_ifs <;> push_cast <;> simp
    _ = ∑ d ∈ Q, ∑ n ∈ Ioc lo hi,
        if d ∣ n then (ArithmeticFunction.moebius d : ℂ)*F n else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      obtain ⟨hdP,hdD⟩ := mem_filter.mp hd
      have hd₀ : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdP).1
        (Nat.pos_of_ne_zero hP)
      rw [← sum_filter, ← hardAssemblyDvdAxis_image_eq hd₀ hdD hD]
      rw [sum_image (fun _ _ _ _ he => mul_left_cancel₀ hd₀.ne' he),sum_filter]
      apply sum_congr rfl
      intro k hk
      split_ifs <;> simp
private def hardAssemblyRoughRawSum
    (x Y : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (W : Finset (ℕ × ℕ)) (M : Finset ℕ) (c : ℕ × ℕ → ℂ) (α : ℕ → ℂ)
    (f : ℕ → ℂ) : ℂ :=
  let V := M.image (fun m => (m,1,1,1))
  let T := hardOriginalDomain W V (Ioc (lo 0) (hi 0)) (Ioc (lo 1) (hi 1)) (Ioc (lo 2) (hi 2))
  ∑ z ∈ T.filter (hardOriginalGate x Y lo hi weak strict),
    hardOriginalAtomWeight c (fun v => α v.1) f f f z
private theorem hardAssemblyRaw_gate_substitution
    (x Y : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (qr : ℕ × ℕ) (m d₀ d₁ d₂ k₀ k₁ k₂ : ℕ) :
    hardOriginalGate x Y lo hi weak strict (qr,(m,1,1,1),d₀*k₀,d₁*k₁,d₂*k₂) ↔
      hardOriginalGate x Y lo hi weak strict (qr,(m,d₀,d₁,d₂),k₀,k₁,k₂) := by
  have hp :
      hardOriginalProduct (m,1,1,1) (d₀*k₀,d₁*k₁,d₂*k₂) =
        hardOriginalProduct (m,d₀,d₁,d₂) (k₀,k₁,k₂) := by
    simp only [hardOriginalProduct,roughShortTupleProduct,mul_one]
    ac_rfl
  let v (i : Fin 3) := (![d₀*k₀,d₁*k₁,d₂*k₂] : Fin 3 → ℕ) i
  let v' (i : Fin 3) := (![1*(d₀*k₀),1*(d₁*k₁),1*(d₂*k₂)] : Fin 3 → ℕ) i
  have hv : v' = v := by simp only [v',v,one_mul]
  change (originalTypeIIIHardShell x Y (hardOriginalProduct (m,1,1,1)
      (d₀*k₀,d₁*k₁,d₂*k₂)) qr.1 ∧
    (∀ i, lo i < v' i ∧ v' i ≤ hi i) ∧
    (∀ ij ∈ weak, v' ij.1 ≤ v' ij.2) ∧ (∀ ij ∈ strict, v' ij.1 < v' ij.2)) ↔
    (originalTypeIIIHardShell x Y (hardOriginalProduct (m,d₀,d₁,d₂) (k₀,k₁,k₂)) qr.1 ∧
    (∀ i, lo i < v i ∧ v i ≤ hi i) ∧
    (∀ ij ∈ weak, v ij.1 ≤ v ij.2) ∧ (∀ ij ∈ strict, v ij.1 < v ij.2))
  rw [hp,hv]
private theorem hardAssemblyTruncatedTriple_expand {P D : ℕ} (hP : P ≠ 0) (hD : 0 < D)
    (lo hi : Fin 3 → ℕ) (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ n₀ ∈ Ioc (lo 0) (hi 0), ∑ n₁ ∈ Ioc (lo 1) (hi 1), ∑ n₂ ∈ Ioc (lo 2) (hi 2),
      ((roughTruncatedWeight P D n₀ : ℂ)*(roughTruncatedWeight P D n₁ : ℂ)*
        (roughTruncatedWeight P D n₂ : ℂ))*F n₀ n₁ n₂) =
    ∑ d₀ ∈ hardAssemblyRoughDivisors P D, ∑ d₁ ∈ hardAssemblyRoughDivisors P D,
    ∑ d₂ ∈ hardAssemblyRoughDivisors P D, ∑ k₀ ∈ hardAssemblyExtractedAxes lo hi D 0,
    ∑ k₁ ∈ hardAssemblyExtractedAxes lo hi D 1, ∑ k₂ ∈ hardAssemblyExtractedAxes lo hi D 2,
      if d₀*k₀ ∈ Ioc (lo 0) (hi 0) ∧ d₁*k₁ ∈ Ioc (lo 1) (hi 1) ∧
        d₂*k₂ ∈ Ioc (lo 2) (hi 2) then
        (ArithmeticFunction.moebius d₀ : ℂ)*(ArithmeticFunction.moebius d₁ : ℂ)*
          (ArithmeticFunction.moebius d₂ : ℂ)*F (d₀*k₀) (d₁*k₁) (d₂*k₂)
      else 0 := by
  let Q := hardAssemblyRoughDivisors P D
  let L := hardAssemblyExtractedAxes lo hi D
  let μ (i : Fin 3) (d k : ℕ) : ℂ :=
    if d*k ∈ Ioc (lo i) (hi i) then (ArithmeticFunction.moebius d : ℂ) else 0
  let H (d₀ d₁ d₂ k₀ k₁ k₂ : ℕ) :=
    μ 0 d₀ k₀*(μ 1 d₁ k₁*(μ 2 d₂ k₂*F (d₀*k₀) (d₁*k₁) (d₂*k₂)))
  calc
    _ = hardAssemblyTruncatedAxis P D (lo 0) (hi 0) (fun n₀ =>
        hardAssemblyTruncatedAxis P D (lo 1) (hi 1) (fun n₁ =>
          hardAssemblyTruncatedAxis P D (lo 2) (hi 2) (F n₀ n₁))) := by
      simp only [hardAssemblyTruncatedAxis,mul_sum,mul_assoc]
    _ = ∑ d₀ ∈ Q, ∑ k₀ ∈ L 0, ∑ d₁ ∈ Q, ∑ k₁ ∈ L 1, ∑ d₂ ∈ Q, ∑ k₂ ∈ L 2,
          H d₀ d₁ d₂ k₀ k₁ k₂ := by
      simp only [hardAssemblyTruncatedAxis_expand hP hD,mul_sum,H,μ,Q,L,hardAssemblyExtractedAxes]
    _ = ∑ d₀ ∈ Q, ∑ d₁ ∈ Q, ∑ d₂ ∈ Q, ∑ k₀ ∈ L 0, ∑ k₁ ∈ L 1, ∑ k₂ ∈ L 2,
          H d₀ d₁ d₂ k₀ k₁ k₂ := by
      apply sum_congr rfl
      intro d₀ hd₀
      calc
        _ = ∑ d₁ ∈ Q, ∑ k₀ ∈ L 0, ∑ k₁ ∈ L 1, ∑ d₂ ∈ Q, ∑ k₂ ∈ L 2,
            H d₀ d₁ d₂ k₀ k₁ k₂ := sum_comm
        _ = ∑ d₁ ∈ Q, ∑ k₀ ∈ L 0, ∑ d₂ ∈ Q, ∑ k₁ ∈ L 1, ∑ k₂ ∈ L 2,
            H d₀ d₁ d₂ k₀ k₁ k₂ := by
          apply sum_congr rfl
          intro d₁ hd₁
          exact sum_congr rfl (fun k₀ hk₀ => sum_comm)
        _ = _ := sum_congr rfl (fun d₁ hd₁ => sum_comm)
    _ = _ := by
      apply sum_congr rfl
      intro d₀ hd₀
      apply sum_congr rfl
      intro d₁ hd₁
      apply sum_congr rfl
      intro d₂ hd₂
      apply sum_congr rfl
      intro k₀ hk₀
      apply sum_congr rfl
      intro k₁ hk₁
      apply sum_congr rfl
      intro k₂ hk₂
      by_cases h₀ : d₀*k₀ ∈ Ioc (lo 0) (hi 0) <;>
        by_cases h₁ : d₁*k₁ ∈ Ioc (lo 1) (hi 1) <;>
        by_cases h₂ : d₂*k₂ ∈ Ioc (lo 2) (hi 2) <;>
        simp only [H,μ,h₀,h₁,h₂,true_and,and_true,false_and,and_false,if_true,if_false,
          mul_zero,zero_mul,mul_assoc]
private def hardAssemblyRawKernel
    (x Y : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (c : ℕ × ℕ → ℂ) (α : ℕ → ℂ) (qr : ℕ × ℕ) (m n₀ n₁ n₂ : ℕ) : ℂ :=
  let z : HardOriginalAtom := (qr,(m,1,1,1),n₀,n₁,n₂)
  if hardOriginalGate x Y lo hi weak strict z then
    hardOriginalAtomWeight c (fun v => α v.1) (fun _ => 1) (fun _ => 1) (fun _ => 1) z else 0
theorem hardAssemblyRoughRawSum_truncated_eq_gated
    (x Y : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (W : Finset (ℕ × ℕ)) (M : Finset ℕ) (c : ℕ × ℕ → ℂ) (α : ℕ → ℂ)
    {P D : ℕ} (hP : P ≠ 0) (hD : 0 < D) :
    hardAssemblyRoughRawSum x Y lo hi weak strict W M c α
      (fun n => (roughTruncatedWeight P D n : ℂ)) =
    hardAssemblyGatedSum x Y lo hi weak strict W (hardAssemblyMöbiusShorts M P D)
      (hardAssemblyExtractedAxes lo hi D) c (hardAssemblyMöbiusShortWeight α) := by
  let U (qr : ℕ × ℕ) (m n₀ n₁ n₂ : ℕ) :=
    hardAssemblyRawKernel x Y lo hi weak strict c α qr m n₀ n₁ n₂
  have hRaw :
      hardAssemblyRoughRawSum x Y lo hi weak strict W M c α
        (fun n => (roughTruncatedWeight P D n : ℂ)) =
      ∑ qr ∈ W, ∑ m ∈ M, ∑ n₀ ∈ Ioc (lo 0) (hi 0), ∑ n₁ ∈ Ioc (lo 1) (hi 1),
        ∑ n₂ ∈ Ioc (lo 2) (hi 2),
          ((roughTruncatedWeight P D n₀ : ℂ)*(roughTruncatedWeight P D n₁ : ℂ)*
            (roughTruncatedWeight P D n₂ : ℂ))*U qr m n₀ n₁ n₂ := by
    unfold hardAssemblyRoughRawSum
    simp only [sum_filter,hardOriginalDomain,sum_product]
    apply sum_congr rfl
    intro qr hqr
    rw [sum_image (fun _ _ _ _ he => congrArg Prod.fst he)]
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro n₀ hn₀
    apply sum_congr rfl
    intro n₁ hn₁
    apply sum_congr rfl
    intro n₂ hn₂
    dsimp only [U,hardAssemblyRawKernel]
    split_ifs <;> simp only [hardOriginalAtomWeight,mul_zero,one_mul] <;> ring
  rw [hRaw]
  unfold hardAssemblyGatedSum
  simp only [sum_filter,hardOriginalDomain,hardAssemblyMöbiusShorts,sum_product]
  apply sum_congr rfl
  intro qr hqr
  apply sum_congr rfl
  intro m hm
  rw [hardAssemblyTruncatedTriple_expand hP hD (lo := lo) (hi := hi) (F := U qr m)]
  apply sum_congr rfl
  intro d₀ hd₀
  apply sum_congr rfl
  intro d₁ hd₁
  apply sum_congr rfl
  intro d₂ hd₂
  apply sum_congr rfl
  intro k₀ hk₀
  apply sum_congr rfl
  intro k₁ hk₁
  apply sum_congr rfl
  intro k₂ hk₂
  let z : HardOriginalAtom := (qr,(m,d₀,d₁,d₂),k₀,k₁,k₂)
  let z' : HardOriginalAtom := (qr,(m,1,1,1),d₀*k₀,d₁*k₁,d₂*k₂)
  have hG : hardOriginalGate x Y lo hi weak strict z' ↔ hardOriginalGate x Y lo hi weak strict z :=
    hardAssemblyRaw_gate_substitution x Y lo hi weak strict qr m d₀ d₁ d₂ k₀ k₁ k₂
  have hprod : hardAssemblyAtomProduct z' = hardAssemblyAtomProduct z := by
    simp only [z,z',hardAssemblyAtomProduct,hardOriginalProduct,roughShortTupleProduct,mul_one]
    ac_rfl
  by_cases hgate : hardOriginalGate x Y lo hi weak strict z
  · have hgate' := hG.mpr hgate
    change hardOriginalGate x Y lo hi weak strict (qr,(m,1,1,1),d₀*k₀,d₁*k₁,d₂*k₂) at hgate'
    have hAxis := hgate.2.1
    have h₀ : d₀*k₀ ∈ Ioc (lo 0) (hi 0) := mem_Ioc.mpr (hAxis 0)
    have h₁ : d₁*k₁ ∈ Ioc (lo 1) (hi 1) := mem_Ioc.mpr (hAxis 1)
    have h₂ : d₂*k₂ ∈ Ioc (lo 2) (hi 2) := mem_Ioc.mpr (hAxis 2)
    change hardOriginalGate x Y lo hi weak strict (qr,(m,d₀,d₁,d₂),k₀,k₁,k₂) at hgate
    simp only [h₀,h₁,h₂,and_self,if_true,if_pos hgate,U,hardAssemblyRawKernel,if_pos hgate']
    change (ArithmeticFunction.moebius d₀ : ℂ)*(ArithmeticFunction.moebius d₁ : ℂ)*
        (ArithmeticFunction.moebius d₂ : ℂ)*
          hardOriginalAtomWeight c (fun v => α v.1) (fun _ => 1) (fun _ => 1) (fun _ => 1) z' =
      hardOriginalAtomWeight c (hardAssemblyMöbiusShortWeight α) (fun _ => 1) (fun _ => 1)
        (fun _ => 1) z
    change hardOriginalProduct z'.2.1 z'.2.2 = hardOriginalProduct z.2.1 z.2.2 at hprod
    simp only [hardOriginalAtomWeight, hprod, hardAssemblyMöbiusShortWeight,z,z',one_mul]
    ring
  · have hgate' : ¬ hardOriginalGate x Y lo hi weak strict z' := fun h => hgate (hG.mp h)
    change ¬ hardOriginalGate x Y lo hi weak strict (qr,(m,1,1,1),d₀*k₀,d₁*k₁,d₂*k₂) at hgate'
    change ¬ hardOriginalGate x Y lo hi weak strict (qr,(m,d₀,d₁,d₂),k₀,k₁,k₂) at hgate
    simp only [if_neg hgate,U,hardAssemblyRawKernel,if_neg hgate',mul_zero,ite_self]
private theorem hardAssembly_atomFactor_dvd (z : HardOriginalAtom) :
    z.2.1.1 ∣ hardAssemblyAtomProduct z ∧ z.2.2.1 ∣ hardAssemblyAtomProduct z ∧
    z.2.2.2.1 ∣ hardAssemblyAtomProduct z ∧ z.2.2.2.2 ∣ hardAssemblyAtomProduct z := by
  obtain ⟨w,⟨⟨m,d₀,d₁,d₂⟩,⟨k₀,k₁,k₂⟩⟩⟩ := z
  dsimp only [hardAssemblyAtomProduct,hardOriginalProduct,roughShortTupleProduct]
  exact ⟨⟨d₀*d₁*d₂*k₀*k₁*k₂,by ac_rfl⟩,⟨m*d₀*d₁*d₂*k₁*k₂,by ac_rfl⟩,
    ⟨m*d₀*d₁*d₂*k₀*k₂,by ac_rfl⟩,⟨m*d₀*d₁*d₂*k₀*k₁,by ac_rfl⟩⟩
private theorem hardAssembly_roughAtom_sub_norm_le
    (P D : ℕ) (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ) (z : HardOriginalAtom)
    (hn : hardAssemblyAtomProduct z ≠ 0) :
    let ρ (u : ℕ) : ℂ := (roughCoprimeWeight P u : ℂ)
    let B (u : ℕ) : ℂ := (roughTruncatedWeight P D u : ℂ)
    ‖hardOriginalAtomWeight c β ρ ρ ρ z - hardOriginalAtomWeight c β B B B z‖ ≤
      ‖c z.1‖*‖β z.2.1‖*(2*((hardAssemblyAtomProduct z).divisors.card : ℝ)^3) *
      (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
        hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)) := by
  let n := hardAssemblyAtomProduct z
  let r : ℝ := roughCoprimeWeight P z.2.2.1*roughCoprimeWeight P z.2.2.2.1*
    roughCoprimeWeight P z.2.2.2.2
  let v : ℝ := roughTruncatedWeight P D z.2.2.1*roughTruncatedWeight P D z.2.2.2.1*
    roughTruncatedWeight P D z.2.2.2.2
  let Δ := (hardBandResidueWeight z.1 n : ℂ)-(hardBandPrincipalWeight z.1 n : ℂ)
  obtain ⟨_,h₀,h₁,h₂⟩ := hardAssembly_atomFactor_dvd z
  have hR : |r-v| ≤ 2*(n.divisors.card : ℝ)^3 :=
    roughTriple_weight_diff_abs_le hn h₀ h₁ h₂
  dsimp only
  have he :
      hardOriginalAtomWeight c β (fun u => (roughCoprimeWeight P u : ℂ))
        (fun u => (roughCoprimeWeight P u : ℂ)) (fun u => (roughCoprimeWeight P u : ℂ)) z -
      hardOriginalAtomWeight c β (fun u => (roughTruncatedWeight P D u : ℂ))
        (fun u => (roughTruncatedWeight P D u : ℂ)) (fun u => (roughTruncatedWeight P D u : ℂ)) z =
      c z.1*β z.2.1*((r-v : ℝ) : ℂ)*Δ := by
    simp only [hardOriginalAtomWeight,n,hardAssemblyAtomProduct,r,v,Δ,hardBandWeights_cast_sub_eq,
      Complex.ofReal_sub,Complex.ofReal_mul]
    ring
  rw [he]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hR (by positivity))
    (hardAssemblyDiscrepancy_norm_le _ _) (norm_nonneg _) (by positivity)
section
theorem eventually_hardAssemblyRoughRawSum_error_logSaving (hJoint : MovingData)
    (η : ℝ) (hη : 0 < η) (A a b k : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∀ (Y : ℝ), Y ≤ 2*x →
      ∀ (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
        (W : Finset (ℕ × ℕ)) (M : Finset ℕ) (c : ℕ × ℕ → ℂ) (α : ℕ → ℂ),
      let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
      let D := ⌊x^η⌋₊
      (∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x) →
      (∀ qr ∈ W, ∀ m ∈ M, ∀ n : ℕ, n ≠ 0 → m ∣ n →
        ‖c qr‖*‖α m‖ ≤ (C₀*(Real.log x)^k)*((n.divisors.card : ℝ)^a)*
          ((qr.1*qr.2).divisors.card : ℝ)^b) →
      ‖hardAssemblyRoughRawSum x Y lo hi weak strict W M c α
          (fun n => (roughCoprimeWeight P n : ℂ)) -
        hardAssemblyRoughRawSum x Y lo hi weak strict W M c α
          (fun n => (roughTruncatedWeight P D n : ℂ))‖ ≤ C*x/(Real.log x)^A := by
  let Bexp := 2^(b+3)
  let C₁ := (2*C₀)*(1+(2+Real.log (4 : ℝ))^Bexp)
  have hC₁ : 0 ≤ C₁ := by
    have hbase : 0 ≤ 2+Real.log (4 : ℝ) := by
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    dsimp only [C₁]
    positivity
  obtain ⟨C,hC,hMain⟩ := eventually_originalRoughReplacement_logSaving hJoint
    η hη A ((a+3)+7) (b+2) (k+Bexp) hC₁
  refine ⟨C,hC,?_⟩
  filter_upwards [hMain, eventually_ge_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)]
    with x hxMain hx hlog Y hY lo hi weak strict W M c α
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let D := ⌊x^η⌋₊
  let X := ⌊2*x⌋₊
  let E := truncationExceptions P D X
  let V := M.image (fun m => (m,1,1,1))
  let G := hardOriginalGate x Y lo hi weak strict
  let T := (hardOriginalDomain W V (Ioc (lo 0) (hi 0)) (Ioc (lo 1) (hi 1))
      (Ioc (lo 2) (hi 2))).filter G
  let β (v : ℕ × ℕ × ℕ × ℕ) := α v.1
  let ρ (n : ℕ) : ℂ := (roughCoprimeWeight P n : ℂ)
  let B (n : ℕ) : ℂ := (roughTruncatedWeight P D n : ℂ)
  let F₀ := hardOriginalAtomWeight c β ρ ρ ρ
  let F₁ := hardOriginalAtomWeight c β B B B
  dsimp only
  intro hW hCoeff
  have hT (z : HardOriginalAtom) (hz : z ∈ T) :
      z.1 ∈ W ∧ z.2.1.1 ∈ M ∧ hardAssemblyAtomProduct z ∈ Ioc 0 X := by
    obtain ⟨hz',hgate⟩ := mem_filter.mp hz
    have hqr := (mem_product.mp hz').1
    have hv := (mem_product.mp (mem_product.mp hz').2).1
    obtain ⟨m,hm,he⟩ := mem_image.mp hv
    have hm' : z.2.1.1 ∈ M := (congrArg Prod.fst he) ▸ hm
    have hn : x < (hardAssemblyAtomProduct z : ℝ) := hgate.1.1
    have hny : (hardAssemblyAtomProduct z : ℝ) ≤ Y := hgate.1.2.1
    exact ⟨hqr,hm',mem_Ioc.mpr ⟨by exact_mod_cast (zero_le_one.trans hx).trans_lt hn,
      Nat.le_floor (hny.trans hY)⟩⟩
  have hP : P ≠ 0 := by
    have hpos : 0 < P := by
      dsimp only [P,roughSiftingPrimeProduct]
      exact prod_pos fun p hp => (AnalyticNumberTheory.Mertens.mem_primesUpTo.mp (mem_filter.mp hp).1).1.pos
    exact hpos.ne'
  have hEq (z : HardOriginalAtom) (hz : z ∈ T) (he : hardAssemblyAtomProduct z ∉ E) :
      F₀ z = F₁ z := by
    obtain ⟨_,h₀,h₁,h₂⟩ := hardAssembly_atomFactor_dvd z
    have heq := roughTriple_eq_of_not_exception hP (hT z hz).2.2 h₀ h₁ h₂ he
    simp only [F₀,F₁,ρ,B,hardOriginalAtomWeight,← Complex.ofReal_mul,heq]
  have hF (z : HardOriginalAtom) (hz : z ∈ T) :
      ‖F₀ z-F₁ z‖ ≤ ((2*C₀)*(Real.log x)^k)*((hardAssemblyAtomProduct z).divisors.card : ℝ)^(a+3)*
        ((z.1.1*z.1.2).divisors.card : ℝ)^b *
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)) := by
    let n := hardAssemblyAtomProduct z
    let Z := (n.divisors.card : ℝ)
    let U := ((z.1.1*z.1.2).divisors.card : ℝ)^b
    let d := hardBandResidueWeight z.1 n + hardBandPrincipalWeight z.1 n
    have hn : n ≠ 0 := (mem_Ioc.mp (hT z hz).2.2).1.ne'
    have hd : 0 ≤ d := (norm_nonneg _).trans (hardAssemblyDiscrepancy_norm_le z.1 n)
    have hm := hCoeff z.1 (hT z hz).1 z.2.1.1 (hT z hz).2.1 n hn
      (hardAssembly_atomFactor_dvd z).1
    calc
      _ ≤ ‖c z.1‖*‖β z.2.1‖*(2*Z^3)*d :=
        hardAssembly_roughAtom_sub_norm_le P D c β z hn
      _ ≤ ((C₀*(Real.log x)^k)*Z^a*U)*(2*Z^3)*d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity)) hd
      _ = _ := by simp only [Z,U,d,n,pow_add]; ring
  have hFiber (n : ℕ) (hn : n ∈ E) :
      (∑ z ∈ T.filter (fun z => hardAssemblyAtomProduct z = n), ‖F₀ z-F₁ z‖) ≤
      (C₁*(Real.log x)^(k+Bexp))*
        ((n.divisors.card : ℝ)^((a+3)+7)*((n+2).divisors.card : ℝ)^(b+2)) := by
    have hn₀ : n ≠ 0 := by
      obtain ⟨d,hd,hdn⟩ := mem_biUnion.mp hn
      exact (mem_Ioc.mp (mem_filter.mp hdn).1).1.ne'
    exact hardAssemblyOriginalProduct_fiber_logEnvelope hx hlog T W (fun z => F₀ z-F₁ z)
      (a+3) b k (by positivity : 0 ≤ 2*C₀) (fun z hz => (hT z hz).1) hW hF hn₀
  exact hxMain HardOriginalAtom T hardAssemblyAtomProduct F₀ F₁ hEq hFiber
end
private theorem hardAssembly_moebius_norm_le (n : ℕ) :
    ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]
private theorem hardAssemblyMöbiusShortWeight_norm_le (α : ℕ → ℂ) (v : ℕ × ℕ × ℕ × ℕ) :
    ‖hardAssemblyMöbiusShortWeight α v‖ ≤ ‖α v.1‖ := by
  unfold hardAssemblyMöbiusShortWeight
  simp only [norm_mul]
  have h₀ := mul_le_mul_of_nonneg_left (hardAssembly_moebius_norm_le v.2.1)
    (norm_nonneg (α v.1))
  have h₁ := mul_le_mul h₀ (hardAssembly_moebius_norm_le v.2.2.1) (norm_nonneg _)
    (by positivity)
  have h₂ := mul_le_mul h₁ (hardAssembly_moebius_norm_le v.2.2.2) (norm_nonneg _)
    (by positivity)
  simpa only [mul_one] using h₂
section
theorem eventually_hardAssemblyOriginalSiftedSum_logSaving (hJoint : MovingData)
    (η ν : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1) (hν : 0 < ν)
    (J A a b k : ℕ) {C₀ CBoundary CSingle : ℝ}
    (hC₀ : 0 ≤ C₀) (hBoundary : 0 ≤ CBoundary) (hSingle : 0 ≤ CSingle) :
    ∃ δOrder : ℕ, ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∀ (Y : ℝ) (hx : 1 ≤ x), Y ≤ 2*x →
      ∀ (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
        (W : Finset (ℕ × ℕ)) (M : Finset ℕ) (c : ℕ × ℕ → ℂ) (α : ℕ → ℂ),
      let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
      let D := ⌊x^η⌋₊
      let h := ((Real.log x)^J)⁻¹
      let V := hardAssemblyMöbiusShorts M P D
      let L := hardAssemblyExtractedAxes lo hi D
      let β := hardAssemblyMöbiusShortWeight α
      let T := hardOriginalDomain W V (L 0) (L 1) (L 2)
      let G := hardOriginalGate x Y lo hi weak strict
      let Cset := hardCompleteCells T (hardOriginalCellIndex h) G
      let δ : Fin 3 → ℝ := fun _ => hardSchwartzLogWidth δOrder x
      let hδ : ∀ i, 0 < δ i := fun _ => (hardSchwartzLogWidth_spec δOrder hx).1
      (∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x) →
      (∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ 4*x) →
      (∀ i, (hi i : ℝ) ≤ 4*x) →
      (∀ i, x^ν ≤ ((lo i/D : ℕ) : ℝ)+1) →
      (∀ qr ∈ W, ∀ m ∈ M, ∀ n : ℕ, n ≠ 0 → m ∣ n →
        ‖c qr‖*‖α m‖ ≤ (C₀*(Real.log x)^k)*((n.divisors.card : ℝ)^a)*
          ((qr.1*qr.2).divisors.card : ℝ)^b) →
      ‖hardAssemblyGatedBoundarySum x Y h lo hi weak strict W V L c β‖ ≤
        CBoundary*x/(Real.log x)^A →
      (∀ t ∈ Cset, ∀ B : HardAssemblyAxisData (hardAssemblyCellAxes h L t),
        (∀ i, ((lo i/D : ℕ) : ℝ)+1 ≤ B.N i) →
        ‖hardAssemblySchwartzCell (hardOriginalCellPairs h W t)
          (hardOriginalCellShorts h V t) c β B δ hδ‖ ≤
          CSingle*x/(Real.log x)^(A+8*(J+1))) →
      ‖hardAssemblyRoughRawSum x Y lo hi weak strict W M c α
        (fun n => (roughCoprimeWeight P n : ℂ))‖ ≤ C*x/(Real.log x)^A := by
  obtain ⟨δOrder,CBox,hCBox,hBoxes⟩ := eventually_hardAssemblyGatedSum_of_atomEnvelope
    ν hν J A a b k hC₀ hBoundary hSingle
  obtain ⟨CRough,hCRough,hRough⟩ := eventually_hardAssemblyRoughRawSum_error_logSaving hJoint
    η hη A a b k hC₀
  refine ⟨δOrder,CBox+CRough,add_pos hCBox hCRough,?_⟩
  filter_upwards [hBoxes,hRough] with x hxBox hxRough Y hx hY lo hi weak strict W M c α
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let D := ⌊x^η⌋₊
  let h := ((Real.log x)^J)⁻¹
  let V := hardAssemblyMöbiusShorts M P D
  let L := hardAssemblyExtractedAxes lo hi D
  let β := hardAssemblyMöbiusShortWeight α
  let T := hardOriginalDomain W V (L 0) (L 1) (L 2)
  dsimp only
  intro hW hM hHi hLong hCoeff hBound hSmooth
  have hP : P ≠ 0 := by
    have hp : 0 < P := by
      dsimp only [P,roughSiftingPrimeProduct]
      exact prod_pos fun p hp =>
        (AnalyticNumberTheory.Mertens.mem_primesUpTo.mp (mem_filter.mp hp).1).1.pos
    exact hp.ne'
  have hD : 0 < D := by
    apply Nat.succ_le_iff.mp
    exact Nat.le_floor (by simpa using Real.one_le_rpow hx hη.le)
  have hDx : (D : ℝ) ≤ x := (Nat.floor_le (by positivity)).trans
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hη₁)
  have hDiv (d : ℕ) (hd : d ∈ hardAssemblyRoughDivisors P D) :
      0 < d ∧ (d : ℝ) ≤ 4*x := by
    obtain ⟨hdP,hdD⟩ := mem_filter.mp hd
    exact ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdP).1 (Nat.pos_of_ne_zero hP),
      (show (d : ℝ) ≤ (D : ℝ) by exact_mod_cast hdD).trans (hDx.trans (by linarith))⟩
  have hMember (z : HardOriginalAtom) (hz : z ∈ T) :
      z.1 ∈ W ∧ z.2.1.1 ∈ M ∧ z.2.1.2.1 ∈ hardAssemblyRoughDivisors P D ∧
      z.2.1.2.2.1 ∈ hardAssemblyRoughDivisors P D ∧
      z.2.1.2.2.2 ∈ hardAssemblyRoughDivisors P D ∧
      z.2.2.1 ∈ L 0 ∧ z.2.2.2.1 ∈ L 1 ∧ z.2.2.2.2 ∈ L 2 := by
    simpa only [T,V,hardOriginalDomain,hardAssemblyMöbiusShorts,mem_product,and_assoc] using hz
  have hCoords (z : HardOriginalAtom) (hz : z ∈ T) (n : ℕ)
      (hn : n ∈ hardOriginalRefinedCoordinates z) : 0 < n ∧ (n : ℝ) ≤ 4*x := by
    obtain ⟨hq,hm,hd₀,hd₁,hd₂,hk₀,hk₁,hk₂⟩ := hMember z hz
    have hq₀ : 0 < z.1.1 := Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) (hW z.1 hq).1
    have hqB : (z.1.1 : ℝ) ≤ 4*x := (by exact_mod_cast
      (Nat.le_of_dvd (hW z.1 hq).1 (dvd_mul_right _ _)) :
      (z.1.1 : ℝ) ≤ ((z.1.1*z.1.2 : ℕ) : ℝ)).trans (hW z.1 hq).2
    have hLA (i : Fin 3) (u : ℕ) (hu : u ∈ L i) : 0 < u ∧ (u : ℝ) ≤ 4*x := by
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hu
      exact ⟨(Nat.zero_le _).trans_lt hlo,(by exact_mod_cast hhi : (u : ℝ) ≤ (hi i : ℝ)).trans (hHi i)⟩
    simp only [hardOriginalRefinedCoordinates,mem_insert,mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hq₀,hqB⟩
    · exact hM _ hm
    · exact hDiv _ hd₀
    · exact hDiv _ hd₁
    · exact hDiv _ hd₂
    · exact hLA 0 _ hk₀
    · exact hLA 1 _ hk₁
    · exact hLA 2 _ hk₂
  have hAtom (z : HardOriginalAtom) (hz : z ∈ T) :
      ‖c z.1‖*‖β z.2.1‖ ≤
        (C₀*(Real.log x)^k)*((hardAssemblyAtomProduct z).divisors.card : ℝ)^a*
          ((z.1.1*z.1.2).divisors.card : ℝ)^b := by
    obtain ⟨hq,hm,_,_,_,_,_,_⟩ := hMember z hz
    have hp : 0 < hardAssemblyAtomProduct z := by
      have hf := hCoords z hz z.2.1.1 (by simp [hardOriginalRefinedCoordinates])
      have h₀ := hCoords z hz z.2.1.2.1 (by simp [hardOriginalRefinedCoordinates])
      have h₁ := hCoords z hz z.2.1.2.2.1 (by simp [hardOriginalRefinedCoordinates])
      have h₂ := hCoords z hz z.2.1.2.2.2 (by simp [hardOriginalRefinedCoordinates])
      have hk₀ := hCoords z hz z.2.2.1 (by simp [hardOriginalRefinedCoordinates])
      have hk₁ := hCoords z hz z.2.2.2.1 (by simp [hardOriginalRefinedCoordinates])
      have hk₂ := hCoords z hz z.2.2.2.2 (by simp [hardOriginalRefinedCoordinates])
      dsimp only [hardAssemblyAtomProduct,hardOriginalProduct,roughShortTupleProduct]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hf.1 h₀.1) h₁.1) h₂.1)
        (Nat.mul_pos (Nat.mul_pos hk₀.1 hk₁.1) hk₂.1)
    exact (mul_le_mul_of_nonneg_left (hardAssemblyMöbiusShortWeight_norm_le α z.2.1)
      (norm_nonneg _)).trans
        (hCoeff z.1 hq z.2.1.1 hm (hardAssemblyAtomProduct z) hp.ne'
          (hardAssembly_atomFactor_dvd z).1)
  have hBox := hxBox Y hx hY lo hi (fun i => lo i/D) hi weak strict W V c β
    hCoords hLong hW hAtom hBound hSmooth
  have hChange := hxRough Y hY lo hi weak strict W M c α hW hCoeff
  rw [hardAssemblyRoughRawSum_truncated_eq_gated x Y lo hi weak strict W M c α hP hD] at hChange
  let U := hardAssemblyRoughRawSum x Y lo hi weak strict W M c α
    (fun n => (roughCoprimeWeight P n : ℂ))
  let Z := hardAssemblyGatedSum x Y lo hi weak strict W V L c β
  change ‖U‖ ≤ (CBox+CRough)*x/(Real.log x)^A
  calc
    _ = ‖(U-Z)+Z‖ := by rw [sub_add_cancel]
    _ ≤ ‖U-Z‖+‖Z‖ := norm_add_le _ _
    _ ≤ CRough*x/(Real.log x)^A+CBox*x/(Real.log x)^A := add_le_add hChange hBox
    _ = _ := by ring
end
private def hardAssemblyOriginalFreeFactors (z : HardOriginalAtom) : Fin 3 → ℕ :=
  ![z.2.1.2.1*z.2.2.1, z.2.1.2.2.1*z.2.2.2.1, z.2.1.2.2.2*z.2.2.2.2]
private def hardAssemblyNearFixedEndpoint
    (x Y t : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (z : HardOriginalAtom) : Prop :=
  let n := (hardAssemblyAtomProduct z : ℝ)
  let u (i : Fin 3) := (hardAssemblyOriginalFreeFactors z i : ℝ)
  ¬ originalHardCompareAway t x n ∨ ¬ originalHardCompareAway t n Y ∨
  (∃ i, ¬ originalHardCompareAway t (lo i : ℝ) (u i) ∨
    ¬ originalHardCompareAway t (u i) (hi i : ℝ)) ∨
  (∃ ij ∈ weak, ¬ originalHardCompareAway t (u ij.1) (u ij.2)) ∨
  (∃ ij ∈ strict, ¬ originalHardCompareAway t (u ij.1) (u ij.2))
private theorem hardAssembly_band_abs_le {R a b : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a)
    (hab : a ≤ R*b) (hba : b ≤ R*a) :
    |a-b| ≤ (R-1)*a := by
  have hR₀ : 0 ≤ R-1 := sub_nonneg.mpr hR
  have hb : b-a ≤ (R-1)*a := by nlinarith only [hba]
  have ha' : a-b ≤ (R-1)*a := by
    by_cases hab' : b ≤ a
    · have hm := mul_le_mul_of_nonneg_left hab' hR₀
      nlinarith only [hab,hm]
    · exact (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hab'))).trans (mul_nonneg hR₀ ha)
  exact abs_le.mpr ⟨by linarith only [hb],ha'⟩
private theorem hardAssembly_mem_boundary {ι κ : Type*} {T : Finset ι}
    {tag : ι → κ} {gate : ι → Prop} {z : ι} (hz : z ∈ hardBoundaryPoints T tag gate) :
    z ∈ T ∧ gate z ∧ ∃ v ∈ T, tag v = tag z ∧ ¬ gate v := by
  simpa only [hardBoundaryPoints, mem_filter] using hz
theorem hardAssemblyMovingBoundary_radius
    {x Y h : ℝ} (hx : 0 ≤ x) (hY₀ : 0 ≤ Y) (hY : Y ≤ 2*x) (hh : 0 < h)
    (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (T : Finset HardOriginalAtom)
    (hCoords : ∀ z ∈ T, ∀ n ∈ hardOriginalRefinedCoordinates z, 0 < n)
    {z : HardOriginalAtom}
    (hz : z ∈ hardBoundaryPoints T (hardOriginalCellIndex h)
      (hardOriginalGate x Y lo hi weak strict))
    (hFixed : ¬ hardAssemblyNearFixedEndpoint x Y ((1+h)^14) lo hi weak strict z) :
    let n := (hardAssemblyAtomProduct z : ℝ)
    let q := (z.1.1 : ℝ)
    |n-Real.sqrt (q^5)| ≤ 2*((1+h)^14-1)*x ∨
      |n-q^3| ≤ 2*(((1+h)^14)^2-1)*x := by
  let n := (hardAssemblyAtomProduct z : ℝ)
  let q := (z.1.1 : ℝ)
  let t := (1+h)^14
  have ht : 1 ≤ t := by
    dsimp only [t]
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1)
      (by linarith : 1 ≤ 1+h) 14
  have hT₀ : 0 < t := by linarith
  have hq₀ : 0 ≤ q := Nat.cast_nonneg _
  have hn₀ : 0 ≤ n := Nat.cast_nonneg _
  have hg := (hardAssembly_mem_boundary hz).2.1
  have hnhi : n ≤ 2*x := hg.1.2.1.trans hY
  have haway := hardOriginalBoundary_mem_endpointBands hx hY₀ hh lo hi weak strict T hCoords hz
  have hmark : ¬ originalHardCompareAway t (q^5) (n^2) ∨
      ¬ originalHardCompareAway t n (q^3) := by
    by_contra! htwo
    apply haway
    refine ⟨?_,?_,htwo.1,htwo.2,?_,?_,?_⟩
    · exact not_not.mp (fun hn => hFixed (Or.inl hn))
    · exact not_not.mp (fun hn => hFixed (Or.inr (Or.inl hn)))
    · intro i
      constructor
      · exact not_not.mp (fun hn => hFixed (Or.inr (Or.inr (Or.inl ⟨i,Or.inl hn⟩))))
      · exact not_not.mp (fun hn => hFixed (Or.inr (Or.inr (Or.inl ⟨i,Or.inr hn⟩))))
    · intro ij hij
      exact not_not.mp (fun hn => hFixed (Or.inr (Or.inr (Or.inr (Or.inl ⟨ij,hij,hn⟩)))))
    · intro ij hij
      exact not_not.mp (fun hn => hFixed (Or.inr (Or.inr (Or.inr (Or.inr ⟨ij,hij,hn⟩)))))
  rcases hmark with hmark | hmark
  · left
    have h₀ : n^2 ≤ t^2*q^5 := le_of_not_gt (fun h => hmark (Or.inl h))
    have h₁ : q^5 ≤ t^2*n^2 := le_of_not_gt (fun h => hmark (Or.inr h))
    have hl : n ≤ t*Real.sqrt (q^5) := by
      apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      exact h₀
    have hu : Real.sqrt (q^5) ≤ t*n := by
      apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
      rw [Real.sq_sqrt (by positivity),mul_pow]
      exact h₁
    have hh' := (hardAssembly_band_abs_le ht hn₀ hl hu).trans
      (mul_le_mul_of_nonneg_left hnhi (sub_nonneg.mpr ht))
    simpa only [mul_comm,mul_left_comm,mul_assoc] using hh'
  · right
    have h₀ : q^3 ≤ t^2*n := le_of_not_gt (fun h => hmark (Or.inl h))
    have h₁ : n ≤ t^2*q^3 := le_of_not_gt (fun h => hmark (Or.inr h))
    have ht₂ : 1 ≤ t^2 := by
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) ht 2
    have hh' := (hardAssembly_band_abs_le ht₂ hn₀ h₁ h₀).trans
      (mul_le_mul_of_nonneg_left hnhi (sub_nonneg.mpr ht₂))
    simpa only [mul_comm,mul_left_comm,mul_assoc] using hh'
private theorem hardAssembly_one_add_pow_sub_le {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1)
    (j : ℕ) :
    (1+h)^j-1 ≤ (2^j-1)*h := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hp : (1+h)^j ≤ (2:ℝ)^j :=
      pow_le_pow_left₀ (by linarith) (by linarith) j
    have hp' := mul_le_mul_of_nonneg_right hp h₀
    rw [pow_succ,pow_succ]
    nlinarith only [ih,hp']
private theorem hardAssemblyMovingBoundary_width_bound {h x : ℝ}
    (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (hx : 0 ≤ x) :
    2*((1+h)^14-1)*x ≤ (2*(2^28-1))*h*x ∧
    2*(((1+h)^14)^2-1)*x ≤ (2*(2^28-1))*h*x := by
  have h14 := hardAssembly_one_add_pow_sub_le h₀ h₁ 14
  have h28 := hardAssembly_one_add_pow_sub_le h₀ h₁ 28
  have h14' : (1+h)^14-1 ≤ (2^28-1)*h :=
    h14.trans (mul_le_mul_of_nonneg_right (by norm_num) h₀)
  have h28' : ((1+h)^14)^2-1 ≤ (2^28-1)*h := by
    rw [← pow_mul,show 14*2 = (28:ℕ) by norm_num]
    exact h28
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right h14' hx]
  · nlinarith only [mul_le_mul_of_nonneg_right h28' hx]
private theorem hardAssembly_sum_fibers {ι κ : Type*} [DecidableEq κ]
    (T : Finset ι) (W : Finset κ) (p : ι → κ) (F : ι → ℂ)
    (hp : ∀ z ∈ T, p z ∈ W) :
    (∑ z ∈ T, F z) = ∑ i ∈ W, ∑ z ∈ T.filter (fun z => p z = i), F z := by
  calc
    _ = ∑ z ∈ T, ∑ i ∈ W, if p z = i then F z else 0 := by
      apply sum_congr rfl
      intro z hz
      simp [Finset.sum_ite_eq,hp z hz]
    _ = _ := by rw [sum_comm]; simp only [sum_filter]
private def hardAssemblyMovingBoundaryAtoms
    (x Y h : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (T : Finset HardOriginalAtom) : Finset HardOriginalAtom :=
  (hardBoundaryPoints T (hardOriginalCellIndex h) (hardOriginalGate x Y lo hi weak strict)).filter
    (fun z => ¬ hardAssemblyNearFixedEndpoint x Y ((1+h)^14) lo hi weak strict z)
private theorem hardAssembly_markedAtomSum_eq_pairProduct (S : Finset HardOriginalAtom)
    (W : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ)
    (hW : ∀ z ∈ S, z.1 ∈ W) :
    let U (qr : ℕ × ℕ) := S.filter fun z => z.1 = qr
    let B (qr : ℕ × ℕ) := (U qr).image hardAssemblyAtomProduct
    let F (qr : ℕ × ℕ) (n : ℕ) :=
      ∑ z ∈ (U qr).filter (fun z => hardAssemblyAtomProduct z = n), c qr*β z.2.1
    (∑ z ∈ S, hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1) z) =
    ∑ qr ∈ W, ∑ n ∈ B qr,
      ((if (n : ZMod (qr.1*qr.2)) = -2 then (1 : ℂ) else 0) -
        (if n.Coprime (qr.1*qr.2) then ((qr.1*qr.2).totient : ℂ)⁻¹ else 0))*F qr n := by
  let U (qr : ℕ × ℕ) := S.filter fun z => z.1 = qr
  let B (qr : ℕ × ℕ) := (U qr).image hardAssemblyAtomProduct
  let F (qr : ℕ × ℕ) (n : ℕ) :=
    ∑ z ∈ (U qr).filter (fun z => hardAssemblyAtomProduct z = n), c qr*β z.2.1
  let H := hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1)
  let Δ (qr : ℕ × ℕ) (n : ℕ) : ℂ :=
    ((if (n : ZMod (qr.1*qr.2)) = -2 then 1 else 0) -
      (if n.Coprime (qr.1*qr.2) then ((qr.1*qr.2).totient : ℂ)⁻¹ else 0))
  change (∑ z ∈ S, H z) = ∑ qr ∈ W, ∑ n ∈ B qr, Δ qr n * F qr n
  calc
    _ = ∑ qr ∈ W, ∑ z ∈ U qr, H z := hardAssembly_sum_fibers S W Prod.fst H hW
    _ = _ := by
      apply sum_congr rfl
      intro qr hqr
      rw [hardAssembly_sum_fibers (U qr) (B qr) hardAssemblyAtomProduct H
        (fun z hz => mem_image_of_mem hardAssemblyAtomProduct hz)]
      apply sum_congr rfl
      intro n hn
      dsimp only [F]
      rw [mul_sum]
      apply sum_congr rfl
      intro z hz
      have hq : z.1 = qr := (mem_filter.mp (mem_filter.mp hz).1).2
      have hp : hardAssemblyAtomProduct z = n := (mem_filter.mp hz).2
      dsimp only [H,hardOriginalAtomWeight,Δ]
      change c z.1*(1*1*1*(β z.2.1*Δ z.1 (hardAssemblyAtomProduct z))) = _
      rw [hq,hp]
      ring
theorem eventually_hardAssemblyMovingBoundary_logSaving
    (θ : ℝ) (hθ : θ < 1) (A a b k : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ J₀ : ℕ, ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∀ (J : ℕ), J₀ ≤ J → ∀ (Y : ℝ), 0 ≤ Y → Y ≤ 2*x →
      ∀ (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
        (Q R : ℕ) (W : Finset (ℕ × ℕ)) (T : Finset HardOriginalAtom)
        (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ),
      let h := ((Real.log x)^J)⁻¹
      let S := hardAssemblyMovingBoundaryAtoms x Y h lo hi weak strict T
      0 < Q → 0 < R → ((Q*R : ℕ) : ℝ) ≤ x^θ →
      W ⊆ (Ioc Q (2*Q)) ×ˢ (Ico R (2*R)) →
      (∀ z ∈ T, z.1 ∈ W) →
      (∀ z ∈ T, ∀ n ∈ hardOriginalRefinedCoordinates z, 0 < n) →
      (∀ z ∈ T, ‖c z.1‖*‖β z.2.1‖ ≤ (C₀*(Real.log x)^k)*
        ((hardAssemblyAtomProduct z).divisors.card : ℝ)^a*
        ((z.1.1*z.1.2).divisors.card : ℝ)^b) →
      ‖∑ z ∈ S, hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1) z‖ ≤
        C*x/(Real.log x)^A := by
  obtain ⟨J₀,C,hC,hMain⟩ := eventually_originalMarkEndpoint_bands_logSaving
    θ hθ A ((a+7)*2) (b*2) (k*2) (sq_nonneg C₀)
  let D : ℝ := 2*(2^28-1)
  have hD : 0 ≤ D := by norm_num [D]
  refine ⟨J₀+1,C,hC,?_⟩
  filter_upwards [hMain,eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max (1:ℝ) (4*D))]
    with x hMainX hx hlogbig J hJ Y hY₀ hY lo hi weak strict Q R W T c β
  let L := Real.log x
  let h := (L^J)⁻¹
  let S := hardAssemblyMovingBoundaryAtoms x Y h lo hi weak strict T
  let U (qr : ℕ × ℕ) := S.filter fun z => z.1 = qr
  let B (qr : ℕ × ℕ) := (U qr).image hardAssemblyAtomProduct
  let F (qr : ℕ × ℕ) (n : ℕ) :=
    ∑ z ∈ (U qr).filter (fun z => hardAssemblyAtomProduct z = n), c qr*β z.2.1
  dsimp only
  intro hQ hR hQR hW hQRlabel hCoords hPoint
  have hL : 1 ≤ L := (le_max_left _ _).trans hlogbig
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hPow : 1 ≤ L^J := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hL J
  have hh : 0 < h := inv_pos.mpr (pow_pos hL₀ _)
  have hh₁ : h ≤ 1 := by dsimp only [h]; rw [← one_div]; exact (div_le_one (pow_pos hL₀ J)).2 hPow
  have hBig : 4*D ≤ L := (le_max_right _ _).trans hlogbig
  have hPowBig : 4*D*L^J₀ ≤ L^J := by
    calc
      _ ≤ L*L^J₀ := mul_le_mul_of_nonneg_right hBig (by positivity)
      _ = L^(J₀+1) := by rw [pow_succ]; ring
      _ ≤ _ := pow_le_pow_right₀ hL hJ
  have hRadius : D*h*x ≤ (x/L^J₀)/4 := by
    have hCross : D*x*(L^J₀*4) ≤ x*L^J := by
      have hh := mul_le_mul_of_nonneg_left hPowBig (by positivity : 0 ≤ x)
      nlinarith only [hh]
    dsimp only [h]
    rw [show D*(L^J)⁻¹*x = (D*x)/L^J by rw [div_eq_mul_inv]; ring,div_div]
    exact (div_le_div_iff₀ (pow_pos hL₀ _) (mul_pos (pow_pos hL₀ _) (by norm_num))).2 hCross
  have hST : S ⊆ T := fun z hz => (hardAssembly_mem_boundary (mem_filter.mp hz).1).1
  have hnTrue (z : HardOriginalAtom) (hz : z ∈ S) :
      0 < hardAssemblyAtomProduct z ∧ hardAssemblyAtomProduct z ≤ ⌊2*x⌋₊ := by
    have hg := (hardAssembly_mem_boundary (mem_filter.mp hz).1).2.1
    exact ⟨by exact_mod_cast (zero_le_one.trans hx).trans_lt hg.1.1,
      Nat.le_floor (hg.1.2.1.trans hY)⟩
  have hB (qr : ℕ × ℕ) (hqr : qr ∈ W) : B qr ⊆ Ioc 0 ⌊2*x⌋₊ := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    exact mem_Ioc.mpr (hnTrue z (mem_filter.mp hz).1)
  have hband (qr : ℕ × ℕ) (hqr : qr ∈ W) (n : ℕ) (hn : n ∈ B qr) :
      |(n : ℝ)-Real.sqrt ((qr.1 : ℝ)^5)| ≤ (x/L^J₀)/4 ∨
      |(n : ℝ)-(qr.1 : ℝ)^3| ≤ (x/L^J₀)/4 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    obtain ⟨hz,hq⟩ := mem_filter.mp hz
    obtain ⟨hzBd,hnot⟩ := mem_filter.mp hz
    have he := hardAssemblyMovingBoundary_radius (zero_le_one.trans hx) hY₀ hY hh
      lo hi weak strict T hCoords hzBd hnot
    obtain ⟨hlo,hhi⟩ := hardAssemblyMovingBoundary_width_bound hh.le hh₁ (zero_le_one.trans hx)
    rcases he with he | he
    · exact Or.inl (by simpa only [hq] using he.trans (hlo.trans hRadius))
    · exact Or.inr (by simpa only [hq] using he.trans (hhi.trans hRadius))
  have hSq (qr : ℕ × ℕ) (hqr : qr ∈ W) (n : ℕ) (hn : n ∈ B qr) :
      ‖F qr n‖^2 ≤ (C₀^2*L^(k*2))*((n.divisors.card : ℝ)^((a+7)*2)*
        ((qr.1*qr.2).divisors.card : ℝ)^(b*2)) := by
    have hn₀ := (mem_Ioc.mp (hB qr hqr hn)).1.ne'
    let Z := (U qr).filter (fun z => hardAssemblyAtomProduct z = n)
    let K := (C₀*L^k)*(n.divisors.card : ℝ)^a*((qr.1*qr.2).divisors.card : ℝ)^b
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    have hZ : Z = S.filter (fun z => z.1 = qr ∧ hardAssemblyAtomProduct z = n) := by
      ext z
      simp only [Z,U,mem_filter]
      tauto
    have hcard : (Z.card : ℝ) ≤ (n.divisors.card : ℝ)^7 := by
      rw [hZ]
      exact_mod_cast hardAssembly_product_pair_fiber_card_le S qr hn₀
    have hpoint (z : HardOriginalAtom) (hz : z ∈ Z) : ‖c qr*β z.2.1‖ ≤ K := by
      have hz' : z ∈ S ∧ z.1 = qr ∧ hardAssemblyAtomProduct z = n := by
        simpa only [hZ, mem_filter] using hz
      obtain ⟨hzS,hq,hp⟩ := hz'
      have hh := hPoint z (hST hzS)
      rw [hq,hp] at hh
      simpa only [norm_mul,K] using hh
    have hNorm : ‖F qr n‖ ≤ (n.divisors.card : ℝ)^7*K := by
      calc
        _ ≤ ∑ z ∈ Z, ‖c qr*β z.2.1‖ := norm_sum_le _ _
        _ ≤ ∑ _z ∈ Z, K := sum_le_sum hpoint
        _ = (Z.card : ℝ)*K := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard hK
    calc
      _ ≤ ((n.divisors.card : ℝ)^7*K)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hNorm 2
      _ = _ := by simp only [K,pow_add,pow_mul,mul_pow]; ring
  rw [hardAssembly_markedAtomSum_eq_pairProduct S W c β (fun z hz => hQRlabel z (hST hz))]
  exact hMainX Q R W B F hQ hR hQR hW hB hband hSq
private theorem hardAssembly_projected_sum_sq_le
    (T : Finset HardOriginalAtom) (E : Finset ℕ) {X : ℕ} (hE : E ⊆ Ioc 0 X)
    (F : HardOriginalAtom → ℂ) (a b : ℕ) {C : ℝ}
    (hMaps : ∀ z ∈ T, hardAssemblyAtomProduct z ∈ E)
    (hFiber : ∀ n ∈ E, (∑ z ∈ T.filter (fun z => hardAssemblyAtomProduct z = n), ‖F z‖) ≤
      C*((n.divisors.card : ℝ)^a*((n+2).divisors.card : ℝ)^b)) :
    ‖∑ z ∈ T, F z‖^2 ≤
      C^2*(E.card : ℝ)*((X:ℝ)+2)*(1+Real.log ((X:ℝ)+2))^(max (2^(4*a)-1) (2^(4*b)-1)) := by
  let g (n : ℕ) := (n.divisors.card : ℝ)^a*((n+2).divisors.card : ℝ)^b
  have hNorm : ‖∑ z ∈ T, F z‖ ≤ C*∑ n ∈ E, g n := by
    calc
      _ ≤ ∑ z ∈ T, ‖F z‖ := norm_sum_le _ _
      _ = ∑ z ∈ T, ∑ n ∈ E, if hardAssemblyAtomProduct z = n then ‖F z‖ else 0 := by
        apply sum_congr rfl
        intro z hz
        simp [Finset.sum_ite_eq,hMaps z hz]
      _ = ∑ n ∈ E, ∑ z ∈ T.filter (fun z => hardAssemblyAtomProduct z = n), ‖F z‖ := by
        rw [sum_comm]
        simp only [sum_filter]
      _ ≤ ∑ n ∈ E, C*g n := sum_le_sum hFiber
      _ = _ := (mul_sum ..).symm
  calc
    _ ≤ (C*∑ n ∈ E, g n)^2 := pow_le_pow_left₀ (norm_nonneg _) hNorm _
    _ = C^2*(∑ n ∈ E, g n)^2 := by ring
    _ ≤ C^2*((E.card : ℝ)*((X:ℝ)+2)*(1+Real.log ((X:ℝ)+2))^
          (max (2^(4*a)-1) (2^(4*b)-1))) :=
      mul_le_mul_of_nonneg_left (markedDivisorWeights_exceptional_set_sq_le E hE a b) (sq_nonneg C)
    _ = _ := by ring
private def hardAssemblyFixedSavingDepth (A a b k : ℕ) : ℕ :=
  A*2+((k+2^(b+3))*2 + max (2^(4*(a+7))-1) (2^(4*(b+2))-1))
theorem hardAssemblyProjectedAtoms_logSaving (A a b k : ℕ) {C₀ CE : ℝ}
    (hC₀ : 0 ≤ C₀) (hCE : 0 ≤ CE) :
    ∃ C > 0, ∀ {x : ℝ}, 1 ≤ x → 1 ≤ Real.log x →
      ∀ (W : Finset (ℕ × ℕ)) (T : Finset HardOriginalAtom) (E : Finset ℕ)
        (F : HardOriginalAtom → ℂ),
      E ⊆ Ioc 0 ⌊2*x⌋₊ →
      (E.card : ℝ) ≤ CE*x/(Real.log x)^(hardAssemblyFixedSavingDepth A a b k) →
      (∀ z ∈ T, z.1 ∈ W) →
      (∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x) →
      (∀ z ∈ T, hardAssemblyAtomProduct z ∈ E) →
      (∀ z ∈ T, ‖F z‖ ≤ (C₀*(Real.log x)^k)*((hardAssemblyAtomProduct z).divisors.card : ℝ)^a *
        ((z.1.1*z.1.2).divisors.card : ℝ)^b *
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z))) →
      ‖∑ z ∈ T, F z‖ ≤ C*x/(Real.log x)^A := by
  let P := 2^(b+3)
  let k₁ := k+P
  let K := max (2^(4*(a+7))-1) (2^(4*(b+2))-1)
  let J := hardAssemblyFixedSavingDepth A a b k
  let D := 2+Real.log (4 : ℝ)
  let C₁ := C₀*(1+D^P)
  have hD : 0 < D := by dsimp only [D]; linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  let C := Real.sqrt (4*(C₁^2+1)*(CE+1)*D^K)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro x hx hlog W T E F hE hSize hW hMod hMaps hF
  let L := Real.log x
  let X := ⌊2*x⌋₊
  have hx₀ := zero_lt_one.trans_le hx
  have hL : 0 < L := zero_lt_one.trans_le hlog
  have hX : (X : ℝ) ≤ 2*x := Nat.floor_le (by positivity)
  have hX₂ : (X : ℝ)+2 ≤ 4*x := by linarith
  have hlog₀ : 0 ≤ 1+Real.log ((X:ℝ)+2) := by
    linarith [Real.log_nonneg (show (1:ℝ) ≤ (X:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) X])]
  have hlog₁ : 1+Real.log ((X:ℝ)+2) ≤ D*L := by
    have h := Real.log_le_log (show 0 < (X:ℝ)+2 by positivity) hX₂
    rw [Real.log_mul (by norm_num) hx₀.ne'] at h
    have hh := mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ 1+Real.log (4:ℝ) by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)])
    dsimp only [D,L]
    nlinarith only [h,hh]
  have hFiber (n : ℕ) (hn : n ∈ E) :
      (∑ z ∈ T.filter (fun z => hardAssemblyAtomProduct z = n), ‖F z‖) ≤
        (C₁*L^k₁)*((n.divisors.card : ℝ)^(a+7)*((n+2).divisors.card : ℝ)^(b+2)) :=
    hardAssemblyOriginalProduct_fiber_logEnvelope hx hlog T W F a b k hC₀ hW hMod hF
      (mem_Ioc.mp (hE hn)).1.ne'
  have hSq : ‖∑ z ∈ T, F z‖^2 ≤
      (C₁*L^k₁)^2*(E.card : ℝ)*((X:ℝ)+2)*(1+Real.log ((X:ℝ)+2))^K :=
    hardAssembly_projected_sum_sq_le T E hE F (a+7) (b+2) hMaps hFiber
  have hPow : (L^k₁)^2*L^K*(L^A)^2 = L^J := by
    have hExp : k₁*2+K+A*2 = J := by
      dsimp only [J,hardAssemblyFixedSavingDepth,k₁,P,K]
      omega
    rw [← pow_mul L k₁ 2, ← pow_mul L A 2, ← pow_add, ← pow_add, hExp]
  have hConst : 4*C₁^2*CE*D^K ≤ C^2 := by
    have hC₁plus : 0 ≤ C₁^2+1 := add_nonneg (sq_nonneg _) zero_le_one
    have hCEplus : 0 ≤ CE+1 := add_nonneg hCE zero_le_one
    have h4 : (0 : ℝ) ≤ 4 := by norm_num
    have hDK := pow_nonneg hD.le K
    dsimp only [C]
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg h4 hC₁plus) hCEplus) hDK)]
    have h₁ : 4*C₁^2 ≤ 4*(C₁^2+1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) h4
    have h₂ : 4*C₁^2*CE ≤ 4*(C₁^2+1)*(CE+1) :=
      mul_le_mul h₁ (le_add_of_nonneg_right zero_le_one) hCE (mul_nonneg h4 hC₁plus)
    exact mul_le_mul_of_nonneg_right h₂ hDK
  have hTarget : 0 ≤ C*x/L^A := div_nonneg (mul_nonneg hC.le hx₀.le) (pow_nonneg hL.le A)
  have hSized : 0 ≤ CE*x/L^J := div_nonneg (mul_nonneg hCE hx₀.le) (pow_nonneg hL.le J)
  have hMainTerm : 0 ≤ (C₁*L^k₁)^2*(CE*x/L^J)*(4*x) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hSized) (mul_nonneg (by norm_num) hx₀.le)
  refine le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hTarget ?_
  calc
    _ ≤ (C₁*L^k₁)^2*(E.card : ℝ)*((X:ℝ)+2)*(1+Real.log ((X:ℝ)+2))^K := hSq
    _ ≤ (C₁*L^k₁)^2*(CE*x/L^J)*(4*x)*(D*L)^K :=
       mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hSize (sq_nonneg _)) hX₂
           (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (mul_nonneg (sq_nonneg _) hSized))
         (pow_le_pow_left₀ hlog₀ hlog₁ K) (pow_nonneg hlog₀ K) hMainTerm
    _ = (4*C₁^2*CE*D^K)*(x/L^A)^2 := by
      rw [hPow.symm,mul_pow C₁,mul_pow D,div_pow]
      field_simp [hL.ne']
    _ ≤ C^2*(x/L^A)^2 := mul_le_mul_of_nonneg_right hConst (sq_nonneg _)
    _ = _ := by ring
private def hardAssemblyFixedBoundaryAtoms
    (x Y h : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (T : Finset HardOriginalAtom) : Finset HardOriginalAtom :=
  (hardBoundaryPoints T (hardOriginalCellIndex h) (hardOriginalGate x Y lo hi weak strict)).filter
    (hardAssemblyNearFixedEndpoint x Y ((1+h)^14) lo hi weak strict)
private def hardAssemblyFixedBoundaryProducts
    (x Y h : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (T : Finset HardOriginalAtom) : Finset ℕ :=
  (hardAssemblyFixedBoundaryAtoms x Y h lo hi weak strict T).image hardAssemblyAtomProduct
private theorem hardAssembly_sharpAtom_norm_le
    (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ) (z : HardOriginalAtom) :
    ‖hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1) z‖ ≤
      ‖c z.1‖*‖β z.2.1‖*(hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
        hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)) := by
  let n := hardAssemblyAtomProduct z
  let d := (hardBandResidueWeight z.1 n : ℂ)-(hardBandPrincipalWeight z.1 n : ℂ)
  have he : hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1) z =
      c z.1*(β z.2.1*d) := by
    simp only [hardOriginalAtomWeight,d,n,hardAssemblyAtomProduct,hardBandWeights_cast_sub_eq,one_mul]
  rw [he,norm_mul,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hardAssemblyDiscrepancy_norm_le _ _) (by positivity)
theorem eventually_hardAssemblyBoundary_logSaving_of_fixedCard
    (θ : ℝ) (hθ : θ < 1) (A a b k : ℕ) {C₀ CE : ℝ} (hC₀ : 0 ≤ C₀) (hCE : 0 ≤ CE) :
    ∃ J₀ : ℕ, ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∀ (J : ℕ), J₀ ≤ J → ∀ (Y : ℝ), 0 ≤ Y → Y ≤ 2*x →
      ∀ (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
        (Q R : ℕ) (W : Finset (ℕ × ℕ)) (T : Finset HardOriginalAtom)
        (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ),
      let h := ((Real.log x)^J)⁻¹
      0 < Q → 0 < R → ((Q*R : ℕ) : ℝ) ≤ x^θ →
      W ⊆ (Ioc Q (2*Q)) ×ˢ (Ico R (2*R)) →
      (∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x) →
      (∀ z ∈ T, z.1 ∈ W) →
      (∀ z ∈ T, ∀ n ∈ hardOriginalRefinedCoordinates z, 0 < n) →
      (∀ z ∈ T, ‖c z.1‖*‖β z.2.1‖ ≤ (C₀*(Real.log x)^k)*
        ((hardAssemblyAtomProduct z).divisors.card : ℝ)^a*
        ((z.1.1*z.1.2).divisors.card : ℝ)^b) →
      ((hardAssemblyFixedBoundaryProducts x Y h lo hi weak strict T).card : ℝ) ≤
        CE*x/(Real.log x)^(hardAssemblyFixedSavingDepth A a b k) →
      ‖∑ z ∈ hardBoundaryPoints T (hardOriginalCellIndex h)
        (hardOriginalGate x Y lo hi weak strict),
          hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1) z‖ ≤
        C*x/(Real.log x)^A := by
  obtain ⟨J₀,Cmove,hCmove,hMove⟩ := eventually_hardAssemblyMovingBoundary_logSaving
    θ hθ A a b k hC₀
  obtain ⟨Cfix,hCfix,hFix⟩ := hardAssemblyProjectedAtoms_logSaving A a b k hC₀ hCE
  refine ⟨J₀,Cfix+Cmove,add_pos hCfix hCmove,?_⟩
  filter_upwards [hMove,eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)]
    with x hxMove hx hlog J hJ Y hY₀ hY lo hi weak strict Q R W T c β
  let h := ((Real.log x)^J)⁻¹
  let U := hardBoundaryPoints T (hardOriginalCellIndex h) (hardOriginalGate x Y lo hi weak strict)
  let Sfix := hardAssemblyFixedBoundaryAtoms x Y h lo hi weak strict T
  let Smove := hardAssemblyMovingBoundaryAtoms x Y h lo hi weak strict T
  let E := hardAssemblyFixedBoundaryProducts x Y h lo hi weak strict T
  let F := hardOriginalAtomWeight c β (fun _ => 1) (fun _ => 1) (fun _ => 1)
  dsimp only
  intro hQ hR hQR hW hMod hLabel hCoords hCoeff hCard
  have hT : Sfix ⊆ T := fun z hz => (hardAssembly_mem_boundary (mem_filter.mp hz).1).1
  have hE : E ⊆ Ioc 0 ⌊2*x⌋₊ := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    have hg := (hardAssembly_mem_boundary (mem_filter.mp hz).1).2.1
    exact mem_Ioc.mpr ⟨by exact_mod_cast (zero_le_one.trans hx).trans_lt hg.1.1,
      Nat.le_floor (hg.1.2.1.trans hY)⟩
  have hEnv (z : HardOriginalAtom) (hz : z ∈ Sfix) :
      ‖F z‖ ≤ (C₀*(Real.log x)^k)*((hardAssemblyAtomProduct z).divisors.card : ℝ)^a*
        ((z.1.1*z.1.2).divisors.card : ℝ)^b *
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)) :=
    (hardAssembly_sharpAtom_norm_le c β z).trans (mul_le_mul_of_nonneg_right (hCoeff z (hT hz))
      ((norm_nonneg _).trans (hardAssemblyDiscrepancy_norm_le z.1 (hardAssemblyAtomProduct z))))
  have hf := hFix hx hlog W Sfix E F hE hCard (fun z hz => hLabel z (hT hz)) hMod
    (fun z hz => mem_image_of_mem hardAssemblyAtomProduct hz) hEnv
  have hm := hxMove J hJ Y hY₀ hY lo hi weak strict Q R W T c β hQ hR hQR hW hLabel hCoords hCoeff
  have hSplit : (∑ z ∈ U, F z) = (∑ z ∈ Sfix,F z)+(∑ z ∈ Smove,F z) :=
    (sum_filter_add_sum_filter_not (s := U)
      (hardAssemblyNearFixedEndpoint x Y ((1+h)^14) lo hi weak strict) F).symm
  change ‖∑ z ∈ U, F z‖ ≤ (Cfix+Cmove)*x/(Real.log x)^A
  rw [hSplit]
  exact (norm_add_le _ _).trans ((add_le_add hf hm).trans_eq (by ring))
private def hardAssembly_band (R c : ℝ) (X : ℕ) : Finset ℕ :=
  (Ioc 0 X).filter fun d => (d : ℝ) ≤ R*c ∧ c ≤ R*(d : ℝ)
private theorem hardAssembly_card_real_band (S : Finset ℕ) {c δ : ℝ}
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hS : ∀ d ∈ S, 0 < d ∧ |(d : ℝ)-c| ≤ δ) :
    (S.card : ℝ) ≤ 2*δ+2 := by
  let a := ⌊c-δ-1⌋₊
  let b := ⌊c+δ⌋₊
  have hsub : S ⊆ Ioc a b := by
    intro d hd
    obtain ⟨hd₀,hab⟩ := hS d hd
    obtain ⟨hl,hu⟩ := abs_le.mp hab
    refine mem_Ioc.mpr ⟨?_, Nat.le_floor (by linarith)⟩
    by_cases h : 0 ≤ c-δ-1
    · have hh : (a : ℝ) < (d : ℝ) := (Nat.floor_le h).trans_lt (by linarith)
      exact_mod_cast hh
    · have ha : a = 0 := Nat.floor_of_nonpos (le_of_not_ge h)
      rw [ha]
      exact hd₀
  have hab : a ≤ b := Nat.floor_mono (by linarith)
  have ha : c-δ-1 < (a : ℝ)+1 := Nat.lt_floor_add_one _
  have hb : (b : ℝ) ≤ c+δ := Nat.floor_le (add_nonneg hc hδ)
  calc
    _ ≤ ((Ioc a b).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ = (b : ℝ)-(a : ℝ) := by rw [Nat.card_Ioc,Nat.cast_sub hab]
    _ ≤ _ := by linarith
private theorem hardAssembly_band_card_le {R c : ℝ} (hR : 1 ≤ R) (hc : 0 ≤ c) (X : ℕ) :
    ((hardAssembly_band R c X).card : ℝ) ≤ 2*(R-1)*c+2 := by
  have hR₀ : 0 ≤ R-1 := sub_nonneg.mpr hR
  have h := hardAssembly_card_real_band (hardAssembly_band R c X) hc
    (mul_nonneg hR₀ hc) (fun d hd => by
      obtain ⟨hdI,hd₀,hd₁⟩ := mem_filter.mp hd
      exact ⟨(mem_Ioc.mp hdI).1, by
        simpa only [abs_sub_comm] using hardAssembly_band_abs_le hR hc hd₁ hd₀⟩)
  convert h using 1 <;> ring
private theorem hardAssembly_band_recip_le {R c L : ℝ} (hR : 1 ≤ R) (hc : L ≤ c)
    (hL : 0 < L) (X : ℕ) :
    (∑ d ∈ hardAssembly_band R c X, 1/(d : ℝ)) ≤ 2*R*(R-1)+2*R/L := by
  have hc₀ := hL.trans_le hc
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  calc
    _ ≤ ∑ _d ∈ hardAssembly_band R c X, R/c := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hdI,_,hd⟩ := mem_filter.mp hd
      have hd₀ : 0 < (d:ℝ) := by exact_mod_cast (mem_Ioc.mp hdI).1
      exact (div_le_div_iff₀ hd₀ hc₀).2 (by simpa only [one_mul] using hd)
    _ = ((hardAssembly_band R c X).card : ℝ)*(R/c) := by simp
    _ ≤ (2*(R-1)*c+2)*(R/c) :=
      mul_le_mul_of_nonneg_right (hardAssembly_band_card_le hR hc₀.le X) (div_nonneg hR₀ hc₀.le)
    _ = 2*R*(R-1)+2*R/c := by field_simp [hc₀.ne'] <;> ring
    _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hL hc)
private def hardAssembly_multiples (X : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion fun d => (Ioc 0 X).filter (fun n => d ∣ n)
private theorem hardAssembly_multiples_card_le {X : ℕ} (S : Finset ℕ)
    (hS : ∀ d ∈ S, 0 < d) :
    ((hardAssembly_multiples X S).card : ℝ) ≤ (X : ℝ)* ∑ d ∈ S, 1/(d : ℝ) := by
  have h := card_biUnion_le (s := S) (t := fun d => (Ioc 0 X).filter (fun n => d ∣ n))
  calc
    _ ≤ ∑ d ∈ S, (((Ioc 0 X).filter (fun n => d ∣ n)).card : ℝ) := by
      exact_mod_cast h
    _ ≤ ∑ d ∈ S, (X : ℝ)*(1/(d : ℝ)) := by
      apply sum_le_sum
      intro d hd
      rw [Nat.Ioc_filter_dvd_card_eq_div,mul_one_div]
      exact (le_div_iff₀ (Nat.cast_pos.mpr (hS d hd))).2
        (by exact_mod_cast Nat.div_mul_le_self X d)
    _ = _ := (mul_sum ..).symm
private def hardAssembly_orderEndpointProjection (R L : ℝ) (X : ℕ) : Finset ℕ :=
  ((Ioc 0 X).filter fun e : ℕ => L ≤ (e : ℝ)).biUnion fun e =>
    (hardAssembly_band R (e : ℝ) X).biUnion fun d =>
      (Ioc 0 X).filter (fun n => e*d ∣ n)
private theorem hardAssembly_orderEndpoint_card_le {R L : ℝ}
    (hR : 1 ≤ R) (hL : 0 < L) (X : ℕ) :
    ((hardAssembly_orderEndpointProjection R L X).card : ℝ) ≤
      (X : ℝ)*(2*R*(R-1)+2*R/L)*(∑ e ∈ Ioc 0 X, 1/(e : ℝ)) := by
  let U := (Ioc 0 X).filter fun e : ℕ => L ≤ (e : ℝ)
  let V (e : ℕ) := (hardAssembly_band R (e : ℝ) X).biUnion fun d =>
    (Ioc 0 X).filter (fun n => e*d ∣ n)
  let C := 2*R*(R-1)+2*R/L
  have hC : 0 ≤ C := by
    have hR₀ : 0 ≤ R := zero_le_one.trans hR
    have hR₁ : 0 ≤ R-1 := sub_nonneg.mpr hR
    dsimp only [C]
    positivity
  have hV (e : ℕ) (he : e ∈ U) : ((V e).card : ℝ) ≤ (X : ℝ)*C*(1/(e : ℝ)) := by
    obtain ⟨heI,heL⟩ := mem_filter.mp he
    have he₀ := (mem_Ioc.mp heI).1
    calc
      _ ≤ ∑ d ∈ hardAssembly_band R (e : ℝ) X,
          (((Ioc 0 X).filter (fun n => e*d ∣ n)).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := hardAssembly_band R (e : ℝ) X)
          (t := fun d => (Ioc 0 X).filter (fun n => e*d ∣ n)))
      _ ≤ ∑ d ∈ hardAssembly_band R (e : ℝ) X, ((X : ℝ)/(e : ℝ))*(1/(d : ℝ)) := by
        apply sum_le_sum
        intro d hd
        have hd₀ := (mem_Ioc.mp (mem_filter.mp hd).1).1
        rw [Nat.Ioc_filter_dvd_card_eq_div]
        calc
          _ ≤ (X : ℝ)/((e*d : ℕ) : ℝ) := (le_div_iff₀
            (Nat.cast_pos.mpr (Nat.mul_pos he₀ hd₀))).2
            (by exact_mod_cast Nat.div_mul_le_self X (e*d))
          _ = _ := by
            rw [Nat.cast_mul]
            have heR : 0 < (e:ℝ) := by exact_mod_cast he₀
            have hdR : 0 < (d:ℝ) := by exact_mod_cast hd₀
            field_simp [heR.ne',hdR.ne'] <;> ring
      _ = ((X : ℝ)/(e : ℝ))*(∑ d ∈ hardAssembly_band R (e : ℝ) X, 1/(d : ℝ)) :=
        (mul_sum ..).symm
      _ ≤ ((X : ℝ)/(e : ℝ))*C :=
        mul_le_mul_of_nonneg_left (hardAssembly_band_recip_le hR heL hL X) (by positivity)
      _ = _ := by rw [div_eq_mul_inv,one_div]; ring
  calc
    _ ≤ ∑ e ∈ U, ((V e).card : ℝ) := by exact_mod_cast (card_biUnion_le (s := U) (t := V))
    _ ≤ ∑ e ∈ U, (X : ℝ)*C*(1/(e : ℝ)) := sum_le_sum hV
    _ ≤ ∑ e ∈ Ioc 0 X, (X : ℝ)*C*(1/(e : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := (mul_sum ..).symm
private theorem hardAssembly_freeFactor_dvd (z : HardOriginalAtom) (i : Fin 3) :
    hardAssemblyOriginalFreeFactors z i ∣ hardAssemblyAtomProduct z := by
  obtain ⟨qr,⟨⟨m,d₀,d₁,d₂⟩,⟨k₀,k₁,k₂⟩⟩⟩ := z
  dsimp [hardAssemblyAtomProduct,hardOriginalProduct,roughShortTupleProduct]
  fin_cases i
  · exact ⟨m*d₁*d₂*k₁*k₂,by simp [hardAssemblyOriginalFreeFactors]; ac_rfl⟩
  · exact ⟨m*d₀*d₂*k₀*k₂,by simp [hardAssemblyOriginalFreeFactors]; ac_rfl⟩
  · exact ⟨m*d₀*d₁*k₀*k₁,by simp [hardAssemblyOriginalFreeFactors]; ac_rfl⟩
private theorem hardAssembly_freeFactorPair_dvd (z : HardOriginalAtom) (i j : Fin 3)
    (hij : i ≠ j) :
    hardAssemblyOriginalFreeFactors z i * hardAssemblyOriginalFreeFactors z j ∣
      hardAssemblyAtomProduct z := by
  obtain ⟨qr,⟨⟨m,d₀,d₁,d₂⟩,⟨k₀,k₁,k₂⟩⟩⟩ := z
  dsimp [hardAssemblyAtomProduct,hardOriginalProduct,roughShortTupleProduct]
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact (hij rfl).elim
    | exact ⟨m*d₀*k₀,by simp [hardAssemblyOriginalFreeFactors]; ac_rfl⟩
    | exact ⟨m*d₁*k₁,by simp [hardAssemblyOriginalFreeFactors]; ac_rfl⟩
    | exact ⟨m*d₂*k₂,by simp [hardAssemblyOriginalFreeFactors]; ac_rfl⟩
private theorem hardAssembly_notAway_band {t c : ℝ} {n X : ℕ}
    (hn : n ∈ Ioc 0 X) (h : ¬ originalHardCompareAway t c (n : ℝ)) :
    n ∈ hardAssembly_band (t^2) c X :=
  mem_filter.mpr ⟨hn,le_of_not_gt (fun hh => h (Or.inl hh)),
    le_of_not_gt (fun hh => h (Or.inr hh))⟩
private theorem hardAssembly_notAway_symm {t a b : ℝ}
    (h : ¬ originalHardCompareAway t a b) : ¬ originalHardCompareAway t b a :=
  fun h' => h (h'.elim Or.inr Or.inl)
theorem hardAssemblyFixedBoundary_card_le
    {x Y h L : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y) (hh : 0 ≤ h) (hL : 0 < L)
    (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (hlo : ∀ i, L ≤ (lo i : ℝ))
    (hOffdiag : ∀ ij ∈ weak ∪ strict, ij.1 ≠ ij.2) (T : Finset HardOriginalAtom) :
    let X := ⌊Y⌋₊
    let R := ((1+h)^14 : ℝ)^2
    let C := 2*R*(R-1)+2*R/L
    ((hardAssemblyFixedBoundaryProducts x Y h lo hi weak strict T).card : ℝ) ≤
      2*(R-1)*x+2 + (2*(R-1)*Y+2) +
        (X : ℝ)*(6+(∑ e ∈ Ioc 0 X, 1/(e : ℝ)))*C := by
  let X := ⌊Y⌋₊
  let t := (1+h)^14
  let R := t^2
  let C := 2*R*(R-1)+2*R/L
  have hR : 1 ≤ R := by
    have ht : 1 ≤ t := by
      dsimp only [t]
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1)
        (by linarith : 1 ≤ (1+h:ℝ)) 14
    simpa only [one_pow,R] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) ht 2
  have hC : 0 ≤ C := by
    have hR₀ := zero_le_one.trans hR
    have hR₁ := sub_nonneg.mpr hR
    dsimp only [C]
    positivity
  let Centers₀ := ((univ : Finset (Fin 3)).image lo) ∪ ((univ : Finset (Fin 3)).image hi)
  let Centers := Centers₀.filter (fun s : ℕ => L ≤ (s:ℝ))
  let Axis := Centers.biUnion fun s => hardAssembly_multiples X (hardAssembly_band R (s:ℝ) X)
  let Order := hardAssembly_orderEndpointProjection R L X
  have hAxis : (Axis.card : ℝ) ≤ 6*(X:ℝ)*C := by
    have hCenter : (Centers.card : ℝ) ≤ 6 := by
      have h : Centers.card ≤ 6 := by
        refine (card_le_card (filter_subset _ _)).trans ?_
        exact (card_union_le _ _).trans (by
          have h₁ := card_image_le (s := (univ : Finset (Fin 3))) (f := lo)
          have h₂ := card_image_le (s := (univ : Finset (Fin 3))) (f := hi)
          rw [card_univ,Fintype.card_fin] at h₁ h₂ <;> omega)
      exact_mod_cast h
    calc
      _ ≤ ∑ s ∈ Centers, ((hardAssembly_multiples X (hardAssembly_band R (s:ℝ) X)).card : ℝ) :=
        by exact_mod_cast (card_biUnion_le (s := Centers)
          (t := fun s => hardAssembly_multiples X (hardAssembly_band R (s:ℝ) X)))
      _ ≤ ∑ _s ∈ Centers, (X:ℝ)*C := by
        apply sum_le_sum
        intro s hs
        refine (hardAssembly_multiples_card_le (hardAssembly_band R (s:ℝ) X)
          (fun d hd => (mem_Ioc.mp (mem_filter.mp hd).1).1)).trans ?_
        exact mul_le_mul_of_nonneg_left
          (hardAssembly_band_recip_le hR (mem_filter.mp hs).2 hL X) (Nat.cast_nonneg _)
      _ = (Centers.card : ℝ)*((X:ℝ)*C) := by simp
      _ ≤ 6*((X:ℝ)*C) := mul_le_mul_of_nonneg_right hCenter (by positivity)
      _ = _ := by ring
  let E := hardAssemblyFixedBoundaryProducts x Y h lo hi weak strict T
  have hCover : E ⊆ ((hardAssembly_band R x X ∪ hardAssembly_band R Y X) ∪ Axis) ∪ Order := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    obtain ⟨hBad,hNear⟩ := mem_filter.mp hz
    have hG := (hardAssembly_mem_boundary hBad).2.1
    let n := hardAssemblyAtomProduct z
    have hnI : n ∈ Ioc 0 X := mem_Ioc.mpr
      ⟨by exact_mod_cast hx.trans_lt hG.1.1, Nat.le_floor hG.1.2.1⟩
    have huI (i : Fin 3) : hardAssemblyOriginalFreeFactors z i ∈ Ioc 0 X :=
      mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (hG.2.1 i).1,
        (Nat.le_of_dvd (mem_Ioc.mp hnI).1 (hardAssembly_freeFactor_dvd z i)).trans
          (mem_Ioc.mp hnI).2⟩
    have huL (i : Fin 3) : L ≤ (hardAssemblyOriginalFreeFactors z i : ℝ) :=
      (hlo i).trans (by exact_mod_cast (hG.2.1 i).1.le)
    have toOrder (ij : Fin 3 × Fin 3) (hne : ij.1 ≠ ij.2)
        (hOrder : ¬ originalHardCompareAway t (hardAssemblyOriginalFreeFactors z ij.1 : ℝ)
          (hardAssemblyOriginalFreeFactors z ij.2 : ℝ)) : n ∈ Order := by
      let e := hardAssemblyOriginalFreeFactors z ij.2
      let d := hardAssemblyOriginalFreeFactors z ij.1
      have he : e ∈ (Ioc 0 X).filter (fun e : ℕ => L ≤ (e:ℝ)) :=
        mem_filter.mpr ⟨huI ij.2,huL ij.2⟩
      have hd : d ∈ hardAssembly_band R (e:ℝ) X :=
        hardAssembly_notAway_band (huI ij.1) (hardAssembly_notAway_symm hOrder)
      have hf : e*d ∣ n := by simpa only [e,d,n,Nat.mul_comm] using
        hardAssembly_freeFactorPair_dvd z ij.1 ij.2 hne
      exact mem_biUnion.mpr ⟨e,he,mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨hnI,hf⟩⟩⟩
    rcases hNear with hhx | hhY | ⟨i,hlo'|hhi'⟩ | ⟨ij,hij,he⟩ | ⟨ij,hij,he⟩
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
        (mem_union.mpr (Or.inl (hardAssembly_notAway_band hnI hhx))))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
        (mem_union.mpr (Or.inr (hardAssembly_notAway_band hnI
          (hardAssembly_notAway_symm hhY)))))))
    · have hc : lo i ∈ Centers := mem_filter.mpr
        ⟨mem_union.mpr (Or.inl (mem_image_of_mem lo (mem_univ i))),hlo i⟩
      have he : n ∈ hardAssembly_multiples X (hardAssembly_band R (lo i:ℝ) X) :=
        mem_biUnion.mpr ⟨_,hardAssembly_notAway_band (huI i) hlo',
          mem_filter.mpr ⟨hnI,hardAssembly_freeFactor_dvd z i⟩⟩
      exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨_,hc,he⟩))))
    · have hc : hi i ∈ Centers := mem_filter.mpr
        ⟨mem_union.mpr (Or.inr (mem_image_of_mem hi (mem_univ i))),
          (huL i).trans (by exact_mod_cast (hG.2.1 i).2)⟩
      have he : n ∈ hardAssembly_multiples X (hardAssembly_band R (hi i:ℝ) X) :=
        mem_biUnion.mpr ⟨_,hardAssembly_notAway_band (huI i) (hardAssembly_notAway_symm hhi'),
          mem_filter.mpr ⟨hnI,hardAssembly_freeFactor_dvd z i⟩⟩
      exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨_,hc,he⟩))))
    · exact mem_union.mpr (Or.inr (toOrder ij (hOffdiag ij (mem_union.mpr (Or.inl hij))) he))
    · exact mem_union.mpr (Or.inr (toOrder ij (hOffdiag ij (mem_union.mpr (Or.inr hij))) he))
  have hShellX := hardAssembly_band_card_le hR hx X
  have hShellY := hardAssembly_band_card_le hR hY X
  have hOrder := hardAssembly_orderEndpoint_card_le hR hL X
  have hCount : (E.card : ℝ) ≤ ((hardAssembly_band R x X).card : ℝ)+
      ((hardAssembly_band R Y X).card : ℝ)+(Axis.card : ℝ)+Order.card := by
    exact_mod_cast (card_le_card hCover).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  nlinarith only [hCount,hShellX,hShellY,hAxis,hOrder]
theorem eventually_hardAssemblyFixedBoundary_card_logSaving
    (ν : ℝ) (hν : 0 < ν) (B : ℕ) :
    ∃ CE > 0, ∀ᶠ x : ℝ in atTop, ∀ J : ℕ, B+1 ≤ J →
      ∀ Y : ℝ, x ≤ Y → Y ≤ 2*x →
      ∀ lo hi : Fin 3 → ℕ, ∀ weak strict : Finset (Fin 3 × Fin 3),
      (∀ i, x^ν/2 ≤ (lo i : ℝ)) →
      (∀ ij ∈ weak ∪ strict, ij.1 ≠ ij.2) →
      ∀ T : Finset HardOriginalAtom,
      ((hardAssemblyFixedBoundaryProducts x Y ((Real.log x)^J)⁻¹
        lo hi weak strict T).card : ℝ) ≤ CE*x/(Real.log x)^B := by
  let D : ℝ := 2^28
  let F := 2*D^2+4*D
  let CE := 6*D+4+2*(8+Real.log (2:ℝ))*F
  have hD : 0 < D := by norm_num [D]
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hCE : 0 < CE := by
    have hlog₂ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    dsimp only [CE]
    positivity
  refine ⟨CE,hCE,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    eventually_hardAssembly_logPow_le_power ν hν (B+1),
    eventually_hardAssembly_logPow_le_power 1 (by norm_num) (B+1)]
    with x hx hlog hPowerν hPowerX J hJ Y hYlo hY lo hi weak strict hlo hOffdiag T
  let L := Real.log x
  let p := B+1
  let h := (L^J)⁻¹
  let X := ⌊Y⌋₊
  let R := ((1+h)^14 : ℝ)^2
  let U := x^ν/2
  have hx₀ := zero_lt_one.trans_le hx
  have hU : 0 < U := div_pos (Real.rpow_pos_of_pos hx₀ _) (by norm_num)
  have hL : 0 < L := zero_lt_one.trans_le hlog
  have hh₀ : 0 ≤ h := inv_nonneg.mpr (by positivity)
  have hh₁ : h ≤ 1 := by
    dsimp only [h]
    rw [← one_div]
    exact (div_le_one (pow_pos hL J)).2 (by
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hlog J)
  have hhSmall : h ≤ 1/L^p := by
    dsimp only [h]
    rw [← one_div]
    exact one_div_le_one_div_of_le (pow_pos hL p) (pow_le_pow_right₀ hlog hJ)
  have hR : R ≤ D := by
    dsimp only [R,D]
    rw [← pow_mul,show 14*2 = (28:ℕ) by norm_num]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hR₁ : 1 ≤ R := by
    dsimp only [R]
    rw [← pow_mul]
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1)
      (by linarith : 1 ≤ (1+h:ℝ)) (14*2)
  have hRsmall : R-1 ≤ D/L^p := by
    have hh₀' := hardAssembly_one_add_pow_sub_le hh₀ hh₁ 28
    have hh' : R-1 ≤ (D-1)*h := by
      dsimp only [R,D]
      rw [← pow_mul,show 14*2 = (28:ℕ) by norm_num]
      exact hh₀'
    calc
      _ ≤ (D-1)*h := hh'
      _ ≤ D*h := mul_le_mul_of_nonneg_right (by linarith) hh₀
      _ ≤ D*(1/L^p) := mul_le_mul_of_nonneg_left hhSmall hD.le
      _ = _ := mul_one_div _ _
  have hInvU : 1/U ≤ 2/L^p := by
    have hpν : L^p ≤ x^ν := hPowerν
    calc
      _ = 2/(x^ν) := by dsimp only [U]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (pow_pos hL _) hpν
  have hMass : 2*R*(R-1)+2*R/U ≤ F/L^p := by
    have hRpos : 0 ≤ R := zero_le_one.trans hR₁
    have hRnon : 0 ≤ R-1 := sub_nonneg.mpr hR₁
    calc
      _ = 2*R*(R-1)+2*R*(1/U) := by ring
      _ ≤ 2*D*(D/L^p)+2*D*(2/L^p) := add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hR (by norm_num)) hRsmall hRnon (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left hR (by norm_num)) hInvU (by positivity) (by positivity))
      _ = _ := by dsimp only [F]; ring
  have hX : (X:ℝ) ≤ 2*x := (Nat.floor_le (zero_le_one.trans (hx.trans hYlo))).trans hY
  have hXpos : 0 < X := Nat.succ_le_iff.mp (Nat.le_floor (by simpa using hx.trans hYlo))
  have hHarm : (∑ e ∈ Ioc 0 X, 1/(e : ℝ)) ≤ (2+Real.log (2 : ℝ))*L := by
    have hS : Ioc 0 X = Icc 1 X := by
      ext n
      simp only [mem_Ioc,mem_Icc]
      omega
    have hHar : (∑ e ∈ Ioc 0 X, 1/(e : ℝ)) ≤ 1+Real.log (X:ℝ) := by
      rw [hS]
      simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using
        harmonic_le_one_add_log X
    refine hHar.trans ?_
    have hlogX := Real.log_le_log (Nat.cast_pos.mpr hXpos) hX
    rw [Real.log_mul (by norm_num) hx₀.ne'] at hlogX
    have hh := mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ 1+Real.log (2:ℝ) by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)])
    dsimp only [L]
    nlinarith only [hlogX,hh]
  have hSum : (X:ℝ)*(6+(∑ e ∈ Ioc 0 X, 1/(e : ℝ)))*(2*R*(R-1)+2*R/U) ≤
      (2*x)*((8+Real.log (2:ℝ))*L)*(F/L^p) := by
    refine mul_le_mul (mul_le_mul hX ?_ (by positivity) (by positivity)) hMass ?_ (by positivity)
    · have hh := mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 6)
      linarith only [hHarm,hh]
    · have hR₀ := zero_le_one.trans hR₁
      have hRnon := sub_nonneg.mpr hR₁
      positivity
  have hShell : 2*(R-1)*x+2+(2*(R-1)*Y+2) ≤ 6*D*(x/L^p)+4 := by
    have h₀ := mul_le_mul_of_nonneg_right hRsmall hx₀.le
    have h₁ := mul_le_mul hRsmall hY (zero_le_one.trans (hx.trans hYlo)) (by positivity)
    simp only [div_eq_mul_inv] at h₀ h₁ ⊢
    nlinarith only [h₀,h₁]
  have hXL : x/L^p ≤ x/L^B :=
    div_le_div_of_nonneg_left hx₀.le (pow_pos hL _) (pow_le_pow_right₀ hlog (by dsimp only [p]; omega))
  have hpX : L^p ≤ x := by simpa only [Real.rpow_one] using hPowerX
  have hFour : 4 ≤ 4*(x/L^B) := by
    have hpB := (pow_le_pow_right₀ hlog (by show B ≤ p; dsimp only [p]; omega)).trans hpX
    have hxB : 1 ≤ x/L^B := (le_div_iff₀ (pow_pos hL _)).2 (by simpa only [one_mul] using hpB)
    have hh := mul_le_mul_of_nonneg_left hxB (by norm_num : (0:ℝ) ≤ 4)
    simpa only [mul_one] using hh
  have hCard := hardAssemblyFixedBoundary_card_le hx₀.le (zero_le_one.trans (hx.trans hYlo))
    hh₀ hU lo hi weak strict hlo hOffdiag T
  calc
    _ ≤ 6*D*(x/L^p)+4+(2*x)*((8+Real.log (2:ℝ))*L)*(F/L^p) :=
      hCard.trans (add_le_add hShell hSum)
    _ = 6*D*(x/L^p)+4+(2*(8+Real.log (2:ℝ))*F)*(x/L^B) := by
      dsimp only [p]
      rw [pow_succ]
      field_simp [hL.ne'] <;> ring
    _ ≤ 6*D*(x/L^B)+4*(x/L^B)+(2*(8+Real.log (2:ℝ))*F)*(x/L^B) := by
      have hs := mul_le_mul_of_nonneg_left hXL (by positivity : 0 ≤ 6*D)
      exact add_le_add (add_le_add hs hFour) le_rfl
    _ = _ := by
      change _ = CE*x/L^B
      dsimp only [CE]
      ring
section
theorem eventually_hardAssemblyOriginalSiftedSum_of_singleCell (hJoint : MovingData)
    (η ν θ : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1) (hν : 0 < ν) (hθ : θ < 1)
    (A a b k : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ J δOrder : ℕ, ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∀ (Y : ℝ) (hx : 1 ≤ x), x ≤ Y → Y ≤ 2*x →
      ∀ (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
        (Q R : ℕ) (W : Finset (ℕ × ℕ)) (M : Finset ℕ) (c : ℕ × ℕ → ℂ) (α : ℕ → ℂ),
      let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
      let D := ⌊x^η⌋₊
      let h := ((Real.log x)^J)⁻¹
      let V := hardAssemblyMöbiusShorts M P D
      let L := hardAssemblyExtractedAxes lo hi D
      let β := hardAssemblyMöbiusShortWeight α
      let T := hardOriginalDomain W V (L 0) (L 1) (L 2)
      let G := hardOriginalGate x Y lo hi weak strict
      let Cset := hardCompleteCells T (hardOriginalCellIndex h) G
      let δ : Fin 3 → ℝ := fun _ => hardSchwartzLogWidth δOrder x
      let hδ : ∀ i, 0 < δ i := fun _ => (hardSchwartzLogWidth_spec δOrder hx).1
      0 < Q → 0 < R → ((Q*R : ℕ) : ℝ) ≤ x^θ →
      W ⊆ (Ioc Q (2*Q)) ×ˢ (Ico R (2*R)) →
      (∀ ij ∈ weak ∪ strict, ij.1 ≠ ij.2) →
      (∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ 4*x) →
      (∀ i, (hi i : ℝ) ≤ 4*x) →
      (∀ i, x^ν ≤ ((lo i/D : ℕ) : ℝ)+1) →
      (∀ qr ∈ W, ∀ m ∈ M, ∀ n : ℕ, n ≠ 0 → m ∣ n →
        ‖c qr‖*‖α m‖ ≤ (C₀*(Real.log x)^k)*((n.divisors.card : ℝ)^a)*
          ((qr.1*qr.2).divisors.card : ℝ)^b) →
      (∀ t ∈ Cset, ∀ B : HardAssemblyAxisData (hardAssemblyCellAxes h L t),
        (∀ i, ((lo i/D : ℕ) : ℝ)+1 ≤ B.N i) →
        ‖hardAssemblySchwartzCell (hardOriginalCellPairs h W t)
          (hardOriginalCellShorts h V t) c β B δ hδ‖ ≤
          x/(Real.log x)^(A+8*(J+1))) →
      ‖hardAssemblyRoughRawSum x Y lo hi weak strict W M c α
        (fun n => (roughCoprimeWeight P n : ℂ))‖ ≤ C*x/(Real.log x)^A := by
  let p := hardAssemblyFixedSavingDepth A a b k
  obtain ⟨CE,hCE,hFixed⟩ := eventually_hardAssemblyFixedBoundary_card_logSaving ν hν p
  obtain ⟨J₀,CB,hCB,hBoundary⟩ := eventually_hardAssemblyBoundary_logSaving_of_fixedCard
    θ hθ A a b k hC₀ hCE.le
  let J := max J₀ (p+1)
  obtain ⟨δOrder,C,hC,hAssemble⟩ := eventually_hardAssemblyOriginalSiftedSum_logSaving hJoint
    η ν hη hη₁ hν J A a b k hC₀ hCB.le (zero_le_one : (0:ℝ) ≤ 1)
  refine ⟨J,δOrder,C,hC,?_⟩
  filter_upwards [hAssemble,hBoundary,hFixed,
    (tendsto_rpow_atTop hν).eventually_ge_atTop (2:ℝ)]
    with x hMain hBoundaryX hFixedX hLarge Y hx hYlo hY lo hi weak strict Q R W M c α
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let D := ⌊x^η⌋₊
  let h := ((Real.log x)^J)⁻¹
  let V := hardAssemblyMöbiusShorts M P D
  let L := hardAssemblyExtractedAxes lo hi D
  let β := hardAssemblyMöbiusShortWeight α
  let T := hardOriginalDomain W V (L 0) (L 1) (L 2)
  dsimp only
  intro hQ hR hQR hW hOrder hM hHi hLong hCoeff hSingle
  have hQRx : ((Q*R : ℕ) : ℝ) ≤ x := hQR.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hθ.le)
  have hMod (qr : ℕ × ℕ) (hqr : qr ∈ W) :
      0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x := by
    obtain ⟨hq,hr⟩ := mem_product.mp (hW hqr)
    refine ⟨Nat.mul_pos (hQ.trans (mem_Ioc.mp hq).1) (hR.trans_le (mem_Ico.mp hr).1),?_⟩
    have hp : qr.1*qr.2 ≤ (2*Q)*(2*R) := Nat.mul_le_mul (mem_Ioc.mp hq).2 (mem_Ico.mp hr).2.le
    calc
      _ ≤ (((2*Q)*(2*R) : ℕ) : ℝ) := by exact_mod_cast hp
      _ = 4*((Q*R : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hQRx (by norm_num)
  have hP : P ≠ 0 := by
    have hp : 0 < P := by
      dsimp only [P,roughSiftingPrimeProduct]
      exact prod_pos fun p hp =>
        (AnalyticNumberTheory.Mertens.mem_primesUpTo.mp (mem_filter.mp hp).1).1.pos
    exact hp.ne'
  have hMember (z : HardOriginalAtom) (hz : z ∈ T) :
      z.1 ∈ W ∧ z.2.1.1 ∈ M ∧ z.2.1.2.1 ∈ hardAssemblyRoughDivisors P D ∧
      z.2.1.2.2.1 ∈ hardAssemblyRoughDivisors P D ∧
      z.2.1.2.2.2 ∈ hardAssemblyRoughDivisors P D ∧
      z.2.2.1 ∈ L 0 ∧ z.2.2.2.1 ∈ L 1 ∧ z.2.2.2.2 ∈ L 2 := by
    simpa only [T,V,hardOriginalDomain,hardAssemblyMöbiusShorts,mem_product,and_assoc] using hz
  have hdpos (d : ℕ) (hd : d ∈ hardAssemblyRoughDivisors P D) : 0 < d :=
    Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 (Nat.pos_of_ne_zero hP)
  have hCoords (z : HardOriginalAtom) (hz : z ∈ T) (n : ℕ)
      (hn : n ∈ hardOriginalRefinedCoordinates z) : 0 < n := by
    obtain ⟨hq,hm,hd₀,hd₁,hd₂,hk₀,hk₁,hk₂⟩ := hMember z hz
    simp only [hardOriginalRefinedCoordinates,mem_insert,mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) (hMod _ hq).1
    · exact (hM _ hm).1
    · exact hdpos _ hd₀
    · exact hdpos _ hd₁
    · exact hdpos _ hd₂
    · exact (Nat.zero_le _).trans_lt (mem_Ioc.mp hk₀).1
    · exact (Nat.zero_le _).trans_lt (mem_Ioc.mp hk₁).1
    · exact (Nat.zero_le _).trans_lt (mem_Ioc.mp hk₂).1
  have hAtom (z : HardOriginalAtom) (hz : z ∈ T) :
      ‖c z.1‖*‖β z.2.1‖ ≤
        (C₀*(Real.log x)^k)*((hardAssemblyAtomProduct z).divisors.card : ℝ)^a*
          ((z.1.1*z.1.2).divisors.card : ℝ)^b := by
    obtain ⟨hq,hm,_,_,_,_,_,_⟩ := hMember z hz
    have hm₀ := hCoords z hz z.2.1.1 (by simp [hardOriginalRefinedCoordinates])
    have hd₀ := hCoords z hz z.2.1.2.1 (by simp [hardOriginalRefinedCoordinates])
    have hd₁ := hCoords z hz z.2.1.2.2.1 (by simp [hardOriginalRefinedCoordinates])
    have hd₂ := hCoords z hz z.2.1.2.2.2 (by simp [hardOriginalRefinedCoordinates])
    have hk₀ := hCoords z hz z.2.2.1 (by simp [hardOriginalRefinedCoordinates])
    have hk₁ := hCoords z hz z.2.2.2.1 (by simp [hardOriginalRefinedCoordinates])
    have hk₂ := hCoords z hz z.2.2.2.2 (by simp [hardOriginalRefinedCoordinates])
    have hp : 0 < hardAssemblyAtomProduct z := by
      dsimp only [hardAssemblyAtomProduct,hardOriginalProduct,roughShortTupleProduct]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (show 0 < z.2.1.1 from hm₀) hd₀) hd₁) hd₂)
        (Nat.mul_pos (Nat.mul_pos hk₀ hk₁) hk₂)
    exact (mul_le_mul_of_nonneg_left (hardAssemblyMöbiusShortWeight_norm_le α z.2.1)
      (norm_nonneg _)).trans
        (hCoeff z.1 hq z.2.1.1 hm (hardAssemblyAtomProduct z) hp.ne'
          (hardAssembly_atomFactor_dvd z).1)
  have hRawLo (i : Fin 3) : x^ν/2 ≤ (lo i : ℝ) := by
    have hd : ((lo i/D : ℕ) : ℝ) ≤ (lo i : ℝ) := by exact_mod_cast Nat.div_le_self (lo i) D
    linarith only [hLong i,hd,hLarge]
  have hCard := hFixedX J (le_max_right _ _) Y hYlo hY lo hi weak strict hRawLo hOrder T
  have hBound : ‖hardAssemblyGatedBoundarySum x Y h lo hi weak strict W V L c β‖ ≤
      CB*x/(Real.log x)^A :=
    hBoundaryX J (le_max_left _ _) Y (zero_le_one.trans (hx.trans hYlo)) hY lo hi weak strict
      Q R W T c β hQ hR hQR hW hMod (fun z hz => (hMember z hz).1) hCoords hAtom hCard
  exact hMain Y hx hY lo hi weak strict W M c α hMod hM hHi hLong hCoeff hBound
    (fun t ht B hB => by simpa only [one_mul] using hSingle t ht B hB)
end
theorem hardAssemblySchwartzCell_eq_markedBoxes
    {D : Fin 3 → Finset ℕ} (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ)
    (B : HardAssemblyAxisData D) (δ : Fin 3 → ℝ) (hδ : ∀ i, 0 < δ i)
    (hW : ∀ qr ∈ W, 0 < qr.1*qr.2 ∧ Nat.Coprime 2 (qr.1*qr.2)) :
    let f := hardAssemblyClippedWeights B δ hδ
    hardAssemblySchwartzCell W V c β B δ hδ =
      ∑ qr ∈ W,
        let w := qr.1*qr.2
        ∑ m ∈ (V.image roughShortTupleProduct).filter (fun m => m.Coprime w),
          c qr * ((∑ v ∈ V.filter (fun v => roughShortTupleProduct v = m), β v) *
            markedThreeAxisBox w m D f) := by
  let f := hardAssemblyClippedWeights B δ hδ
  dsimp only
  unfold hardAssemblySchwartzCell
  simp only [hardOriginalDomain,sum_product]
  apply sum_congr rfl
  intro qr hqr
  let w := qr.1*qr.2
  obtain ⟨hw,h₂⟩ := hW qr hqr
  letI : NeZero w := ⟨hw.ne'⟩
  let F (m : ℕ) := markedThreeAxisBox w m D f
  let S := V.image roughShortTupleProduct
  let α (m : ℕ) := ∑ v ∈ V.filter (fun v => roughShortTupleProduct v = m), β v
  have hV (v : ℕ × ℕ × ℕ × ℕ) :
      (∑ k₀ ∈ D 0, ∑ k₁ ∈ D 1, ∑ k₂ ∈ D 2,
        hardOriginalAtomWeight c β (f 0) (f 1) (f 2) (qr,v,k₀,k₁,k₂)) =
          c qr*(β v*F (roughShortTupleProduct v)) := by
    simp only [F,markedThreeAxisBox,mul_sum]
    apply sum_congr rfl
    intro k₀ hk₀
    apply sum_congr rfl
    intro k₁ hk₁
    apply sum_congr rfl
    intro k₂ hk₂
    dsimp only [hardOriginalAtomWeight,hardOriginalProduct,w]
    ring
  have hF (m : ℕ) (hm : ¬m.Coprime w) : F m = 0 := by
    dsimp only [F,markedThreeAxisBox]
    refine sum_eq_zero (fun u _ => sum_eq_zero (fun v _ => sum_eq_zero (fun z _ => ?_)))
    rw [markedShortProduct_discrepancy_nonunit (k := u*v*z) h₂ hm, zero_mul]
  change (∑ v ∈ V, ∑ k₀ ∈ D 0, ∑ k₁ ∈ D 1, ∑ k₂ ∈ D 2,
      hardOriginalAtomWeight c β (f 0) (f 1) (f 2) (qr,v,k₀,k₁,k₂)) =
    ∑ m ∈ S.filter (fun m => m.Coprime w), c qr*(α m*F m)
  calc
    _ = ∑ v ∈ V, c qr*(β v*F (roughShortTupleProduct v)) := sum_congr rfl (fun v _ => hV v)
    _ = c qr*(∑ v ∈ V, β v*F (roughShortTupleProduct v)) := (mul_sum ..).symm
    _ = c qr*(∑ m ∈ S, α m*F m) := by
      exact congrArg (fun z : ℂ => c qr*z)
        (signedShortProduct_regroup V roughShortTupleProduct β F)
    _ = _ := by
      rw [mul_sum,sum_filter]
      apply sum_congr rfl
      intro m hm
      by_cases hunit : m.Coprime w
      · rw [if_pos hunit]
      · rw [if_neg hunit,hF m hunit,mul_zero,mul_zero]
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
end H1Tail.TypeIII
end
end
/- H1BTypeIIIFixedSquarefullWeighted -/
section
noncomputable section
open Finset
open scoped BigOperators SchwartzMap FourierTransform
namespace H1Tail.TypeIII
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
theorem actualMarkedTypeIIIWeightedSum_pairSupport
    (s : ℕ) (W : Finset (ℕ × ℕ)) (M : Finset ℕ) (D : Fin 3 → Finset ℕ)
    (f : Fin 3 → ℕ → ℂ) (c : ℕ → ℕ → ℕ → ℂ) :
    (∑ qr ∈ W, ∑ m ∈ M, c qr.1 qr.2 m*markedThreeAxisBox ((qr.1*qr.2)*s) m D f) =
      actualMarkedTypeIIIWeightedSum s (W.image Prod.fst) (W.image Prod.snd) M D f
        (fun q r m => if (q,r) ∈ W then c q r m else 0) := by
  classical
  let Q := W.image Prod.fst
  let R := W.image Prod.snd
  let G (qr : ℕ × ℕ) :=
    ∑ m ∈ M, (if qr ∈ W then c qr.1 qr.2 m else 0)*
      markedThreeAxisBox ((qr.1*qr.2)*s) m D f
  have hsub : W ⊆ Q ×ˢ R := fun qr hqr =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hqr,Finset.mem_image_of_mem _ hqr⟩
  calc
    _ = ∑ qr ∈ W, G qr := by
      exact Finset.sum_congr rfl (fun qr hqr => by simp only [G,if_pos hqr])
    _ = ∑ qr ∈ Q ×ˢ R, G qr := by
      apply Finset.sum_subset hsub
      intro qr _ hqr
      simp only [G,if_neg hqr,zero_mul,Finset.sum_const_zero]
    _ = _ := by simp only [actualMarkedTypeIIIWeightedSum,Finset.sum_product,G,Q,R]
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardCellWeights -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace H1Tail.TypeIII
private def hardAssemblyMarkedCellCoeff
    (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ) (q u m : ℕ) : ℂ :=
  if (q,u) ∈ W then
    c (q,u) * ∑ v ∈ V.filter (fun v => roughShortTupleProduct v = m), β v
  else 0
theorem hardAssemblyMarkedCellCoeff_eq_zero
    (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ) {q u m : ℕ}
    (h : (q,u) ∉ W) :
    hardAssemblyMarkedCellCoeff W V c β q u m = 0 := by
  simp only [hardAssemblyMarkedCellCoeff, if_neg h]
theorem hardAssemblyMarkedCell_projection_coprime_two
    (W : Finset (ℕ × ℕ))
    (hW : ∀ qu ∈ W, Nat.Coprime 2 (qu.1*qu.2)) :
    ∀ q ∈ W.image Prod.fst, ∀ u ∈ W.image Prod.snd, Nat.Coprime 2 (q*u) := by
  intro q hq u hu
  obtain ⟨⟨q₀,u₀⟩, h₀, hq'⟩ := mem_image.mp hq
  obtain ⟨⟨q₁,u₁⟩, h₁, hu'⟩ := mem_image.mp hu
  change q₀ = q at hq'
  change u₁ = u at hu'
  subst q₀
  subst u₁
  exact Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_mul_iff_right.mp (hW (q,u₀) h₀)).1,
      (Nat.coprime_mul_iff_right.mp (hW (q₁,u) h₁)).2⟩
theorem hardAssemblySchwartzCell_eq_actualMarkedWeightedSum
    {D : Fin 3 → Finset ℕ} (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ)
    (B : HardAssemblyAxisData D) (δ : Fin 3 → ℝ) (hδ : ∀ i, 0 < δ i)
    (hW : ∀ qu ∈ W, 0 < qu.1*qu.2 ∧ Nat.Coprime 2 (qu.1*qu.2)) :
    hardAssemblySchwartzCell W V c β B δ hδ =
      actualMarkedTypeIIIWeightedSum 1 (W.image Prod.fst) (W.image Prod.snd)
        (V.image roughShortTupleProduct) D (hardAssemblyClippedWeights B δ hδ)
        (hardAssemblyMarkedCellCoeff W V c β) := by
  classical
  let f := hardAssemblyClippedWeights B δ hδ
  let c₁ (q u m : ℕ) :=
    c (q,u) * ∑ v ∈ V.filter (fun v => roughShortTupleProduct v = m), β v
  calc
    _ = ∑ qu ∈ W,
          ∑ m ∈ (V.image roughShortTupleProduct).filter (fun m => m.Coprime (qu.1*qu.2)),
            c qu * ((∑ v ∈ V.filter (fun v => roughShortTupleProduct v = m), β v) *
              markedThreeAxisBox (qu.1*qu.2) m D f) :=
      hardAssemblySchwartzCell_eq_markedBoxes W V c β B δ hδ hW
    _ = ∑ qu ∈ W, ∑ m ∈ V.image roughShortTupleProduct,
          c₁ qu.1 qu.2 m * markedThreeAxisBox (qu.1*qu.2) m D f := by
      apply sum_congr rfl
      intro qu hqu
      obtain ⟨hpos, hodd⟩ := hW qu hqu
      letI : NeZero (qu.1*qu.2) := ⟨hpos.ne'⟩
      rw [sum_filter]
      apply sum_congr rfl
      intro m _
      by_cases hm : m.Coprime (qu.1*qu.2)
      · rw [if_pos hm]
        dsimp only [c₁]
        exact (mul_assoc _ _ _).symm
      · rw [if_neg hm, markedThreeAxisBox_nonunit hodd hm D f, mul_zero]
    _ = _ := by
      have hc : (fun q u m => if (q,u) ∈ W then c₁ q u m else 0) =
          hardAssemblyMarkedCellCoeff W V c β := by
        funext q u m
        by_cases hm : (q,u) ∈ W <;> simp only [c₁, hardAssemblyMarkedCellCoeff, hm, if_true, if_false]
      rw [← hc]
      simpa only [Nat.mul_one] using
        actualMarkedTypeIIIWeightedSum_pairSupport 1 W (V.image roughShortTupleProduct) D f c₁
theorem hardAssemblyMarkedCellCoeff_div
    (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ) (L : ℂ) (q u m : ℕ) :
    hardAssemblyMarkedCellCoeff W V (fun qu => c qu / L) β q u m =
      hardAssemblyMarkedCellCoeff W V c β q u m / L := by
  by_cases h : (q,u) ∈ W
  · simp only [hardAssemblyMarkedCellCoeff, if_pos h, div_eq_mul_inv]
    ring
  · simp only [hardAssemblyMarkedCellCoeff, if_neg h, zero_div]
theorem hardAssemblySchwartzCell_eq_scaled_actualMarkedWeightedSum
    {D : Fin 3 → Finset ℕ} (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ)
    (B : HardAssemblyAxisData D) (δ : Fin 3 → ℝ) (hδ : ∀ i, 0 < δ i)
    (hW : ∀ qu ∈ W, 0 < qu.1*qu.2 ∧ Nat.Coprime 2 (qu.1*qu.2))
    (L : ℝ) (hL : 0 < L) :
    hardAssemblySchwartzCell W V c β B δ hδ =
      (L : ℂ) * actualMarkedTypeIIIWeightedSum 1 (W.image Prod.fst) (W.image Prod.snd)
        (V.image roughShortTupleProduct) D (hardAssemblyClippedWeights B δ hδ)
        (hardAssemblyMarkedCellCoeff W V (fun qu => c qu / (L : ℂ)) β) := by
  rw [hardAssemblySchwartzCell_eq_actualMarkedWeightedSum W V c β B δ hδ hW]
  have hc : hardAssemblyMarkedCellCoeff W V (fun qu => c qu / (L : ℂ)) β =
      (fun q u m => hardAssemblyMarkedCellCoeff W V c β q u m / (L : ℂ)) := by
    funext q u m
    exact hardAssemblyMarkedCellCoeff_div W V c β (L : ℂ) q u m
  rw [hc]
  exact actualMarkedTypeIIIWeightedSum_scale_signed 1 (W.image Prod.fst) (W.image Prod.snd)
    (V.image roughShortTupleProduct) D (hardAssemblyClippedWeights B δ hδ)
    (hardAssemblyMarkedCellCoeff W V c β) L hL
theorem hardAssemblyMarkedCellCoeff_norm_le
    (W : Finset (ℕ × ℕ)) (M : Finset ℕ) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (c : ℕ × ℕ → ℂ) (α : ℕ → ℂ) (a b : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ v ∈ V, v.1 ∈ M)
    (hCoeff : ∀ qu ∈ W, ∀ m₀ ∈ M, ∀ n : ℕ, n ≠ 0 → m₀ ∣ n →
      ‖c qu‖*‖α m₀‖ ≤ C*(n.divisors.card : ℝ)^a*((qu.1*qu.2).divisors.card : ℝ)^b)
    (q u : ℕ) {m : ℕ} (hm : m ≠ 0) :
    ‖hardAssemblyMarkedCellCoeff W V c (hardAssemblyMöbiusShortWeight α) q u m‖ ≤
      C*(m.divisors.card : ℝ)^(a+3)*((q*u).divisors.card : ℝ)^b := by
  classical
  by_cases hqu : (q,u) ∈ W
  · let E := C*(m.divisors.card : ℝ)^a*((q*u).divisors.card : ℝ)^b
    have hE : 0 ≤ E := by
      dsimp only [E]
      positivity
    let α' (n : ℕ) := if n ∈ M ∧ n ∣ m then c (q,u)*α n else 0
    have hα (n : ℕ) : ‖α' n‖ ≤ E := by
      by_cases hn : n ∈ M ∧ n ∣ m
      · simpa only [α', if_pos hn, norm_mul, E] using hCoeff (q,u) hqu n hn.1 m hm hn.2
      · simpa only [α', if_neg hn, norm_zero] using hE
    have heq :
        c (q,u) * (∑ v ∈ V.filter (fun v => roughShortTupleProduct v = m),
          hardAssemblyMöbiusShortWeight α v) =
          roughShortMobiusCoefficient V α' m := by
      rw [roughShortMobiusCoefficient, mul_sum]
      apply sum_congr rfl
      intro v hv
      obtain ⟨hvV, hvprod⟩ := mem_filter.mp hv
      have hdvd : v.1 ∣ m := ⟨v.2.1*v.2.2.1*v.2.2.2, by
        rw [← hvprod, roughShortTupleProduct]
        ac_rfl⟩
      have hv' : v.1 ∈ M ∧ v.1 ∣ m := ⟨hV v hvV, hdvd⟩
      change c (q,u)*hardAssemblyMöbiusShortWeight α v = hardAssemblyMöbiusShortWeight α' v
      simp only [hardAssemblyMöbiusShortWeight, α', if_pos hv']
      ring
    rw [hardAssemblyMarkedCellCoeff, if_pos hqu, heq]
    have hB := roughShortMobiusCoefficient_norm_le V α' 0 hm hE
      (fun n => by simpa only [pow_zero, mul_one] using hα n)
    calc
      _ ≤ E*(m.divisors.card : ℝ)^3 := by simpa only [zero_add] using hB
      _ = _ := by
        dsimp only [E]
        rw [pow_add]
        ring
  · rw [hardAssemblyMarkedCellCoeff_eq_zero W V c (hardAssemblyMöbiusShortWeight α) hqu,
      norm_zero]
    positivity
theorem hardAssemblyMarkedCellCoeff_div_norm_le
    (W : Finset (ℕ × ℕ)) (M : Finset ℕ) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (c : ℕ × ℕ → ℂ) (α : ℕ → ℂ) (a b : ℕ) {C L : ℝ}
    (hC : 0 ≤ C) (hL : 0 < L) (hV : ∀ v ∈ V, v.1 ∈ M)
    (hCoeff : ∀ qu ∈ W, ∀ m₀ ∈ M, ∀ n : ℕ, n ≠ 0 → m₀ ∣ n →
      ‖c qu‖*‖α m₀‖ ≤ (C*L)*(n.divisors.card : ℝ)^a*((qu.1*qu.2).divisors.card : ℝ)^b)
    (q u : ℕ) {m : ℕ} (hm : m ≠ 0) :
    ‖hardAssemblyMarkedCellCoeff W V (fun qu => c qu / (L : ℂ))
        (hardAssemblyMöbiusShortWeight α) q u m‖ ≤
      C*(m.divisors.card : ℝ)^(a+3)*((q*u).divisors.card : ℝ)^b := by
  apply hardAssemblyMarkedCellCoeff_norm_le W M V _ α a b hC hV _ q u hm
  intro qu hqu m₀ hm₀ n hn hd
  rw [norm_div, Complex.norm_of_nonneg hL.le]
  calc
    _ = (‖c qu‖*‖α m₀‖)/L := by ring
    _ ≤ ((C*L)*(n.divisors.card : ℝ)^a*((qu.1*qu.2).divisors.card : ℝ)^b)/L :=
      div_le_div_of_nonneg_right (hCoeff qu hqu m₀ hm₀ n hn hd) hL.le
    _ = _ := by field_simp [hL.ne'] <;> ring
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
set_option maxRecDepth 6000 in
set_option maxHeartbeats 7500000 in
theorem eventually_hardCellWeightedCore_logSaving (hJoint : MovingData)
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
        C*x/(Real.log x)^A :=
  by
    obtain ⟨C,hC,ht⟩ := hJoint.cell κ K E eQ eR hκ hκmax hK hE heQ heR A a b W Cw hCw
    refine ⟨C,hC,ht.mono ?_⟩
    intro x ht hx Q R Mbox M Z D S c hQ hR hodd hm hM hZ hprod hMass hMassHi hc hData
    have h := ht Q R Mbox M Z S.N S.a S.b D c hx S.positive S.nonnegLeft S.endpoints S.boundedRight
      S.support S.le_value hQ hR hodd hm hM hZ hprod hMass hMassHi hc hData
    dsimp only [actualMarkedTypeIIIWeightedSum,markedThreeAxisBox,hardAssemblyClippedWeights]
    simp only [hardSchwartzClippedAxis_apply]
    exact h
end
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardAssemblyScale -/
section
open Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
namespace H1Tail.TypeIII
theorem hardAssemblyScale_mem_cellDomain
    (h : ℝ) (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (L : Fin 3 → Finset ℕ) (t : HardOriginalCell) (z : HardOriginalAtom) :
    z ∈ hardAssemblyCellDomain h W V L t ↔
      z ∈ hardOriginalDomain W V (L 0) (L 1) (L 2) ∧ hardOriginalCellIndex h z = t := by
  obtain ⟨j,vj,j₀,j₁,j₂⟩ := t
  obtain ⟨qr,v,k₀,k₁,k₂⟩ := z
  change (qr,v,k₀,k₁,k₂) ∈ hardOriginalDomain
      (hardOriginalCellPairs h W (j,vj,j₀,j₁,j₂))
      (hardOriginalCellShorts h V (j,vj,j₀,j₁,j₂))
      (hardOriginalCellAxis h (L 0) j₀) (hardOriginalCellAxis h (L 1) j₁)
      (hardOriginalCellAxis h (L 2) j₂) ↔ _
  simp only [hardOriginalDomain, hardOriginalCellPairs, hardOriginalCellShorts,
    hardOriginalCellAxis, hardOriginalCellIndex, mem_filter, mem_product, Prod.mk.injEq]
  tauto
theorem hardAssemblyScale_completeCell
    (h : ℝ) (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (L : Fin 3 → Finset ℕ) (G : HardOriginalAtom → Prop) (t : HardOriginalCell)
    (ht : t ∈ hardCompleteCells (hardOriginalDomain W V (L 0) (L 1) (L 2))
      (hardOriginalCellIndex h) G) :
    (hardAssemblyCellDomain h W V L t).Nonempty ∧
      ∀ z ∈ hardAssemblyCellDomain h W V L t, G z := by
  obtain ⟨htImage, htGate⟩ := mem_filter.mp ht
  obtain ⟨z,hz,htz⟩ := mem_image.mp htImage
  refine ⟨⟨z,(hardAssemblyScale_mem_cellDomain h W V L t z).mpr ⟨hz,htz⟩⟩,?_⟩
  intro w hw
  obtain ⟨hwDomain,hwTag⟩ := (hardAssemblyScale_mem_cellDomain h W V L t w).mp hw
  exact htGate w hwDomain hwTag
private theorem hardAssemblyScale_cell_coordinates
    {h : ℝ} {W : Finset (ℕ × ℕ)} {V : Finset (ℕ × ℕ × ℕ × ℕ)}
    {L : Fin 3 → Finset ℕ} {t : HardOriginalCell} {z : HardOriginalAtom} :
    z ∈ hardAssemblyCellDomain h W V L t ↔
      z.1 ∈ hardOriginalCellPairs h W t ∧ z.2.1 ∈ hardOriginalCellShorts h V t ∧
        z.2.2.1 ∈ hardAssemblyCellAxes h L t 0 ∧
        z.2.2.2.1 ∈ hardAssemblyCellAxes h L t 1 ∧
        z.2.2.2.2 ∈ hardAssemblyCellAxes h L t 2 := by
  simp only [hardAssemblyCellDomain, hardOriginalDomain, mem_product]
private def hardAssemblyCellShortProducts (h : ℝ) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (t : HardOriginalCell) : Finset ℕ :=
  (hardOriginalCellShorts h V t).image roughShortTupleProduct
theorem hardAssemblyScale_mobiusShort_product {x K μ η : ℝ} (hx : 1 ≤ x) (hK : 0 < K)
    {P D : ℕ} (hP : 0 < P) (hDx : (D : ℝ) ≤ x^η)
    {M : Finset ℕ} (hm : ∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ K*x^μ)
    {v : ℕ × ℕ × ℕ × ℕ} (hv : v ∈ hardAssemblyMöbiusShorts M P D) :
    0 < roughShortTupleProduct v ∧ (roughShortTupleProduct v : ℝ) ≤ K*x^(μ+3*η) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hv' : v.1 ∈ M ∧ v.2.1 ∈ hardAssemblyRoughDivisors P D ∧
      v.2.2.1 ∈ hardAssemblyRoughDivisors P D ∧ v.2.2.2 ∈ hardAssemblyRoughDivisors P D := by
    simpa only [hardAssemblyMöbiusShorts, mem_product] using hv
  have hDiv (d : ℕ) (hd : d ∈ hardAssemblyRoughDivisors P D) :
      0 < d ∧ (d : ℝ) ≤ x^η := by
    obtain ⟨hp,hle⟩ := mem_filter.mp hd
    exact ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hp) hP,
      (Nat.cast_le.mpr hle).trans hDx⟩
  obtain ⟨hm₀,hmx⟩ := hm _ hv'.1
  obtain ⟨hd₀,hdx₀⟩ := hDiv _ hv'.2.1
  obtain ⟨hd₁,hdx₁⟩ := hDiv _ hv'.2.2.1
  obtain ⟨hd₂,hdx₂⟩ := hDiv _ hv'.2.2.2
  refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hm₀ hd₀) hd₁) hd₂,?_⟩
  simp only [roughShortTupleProduct, Nat.cast_mul]
  calc
    _ ≤ (K*x^μ)*x^η*x^η*x^η := by
      exact mul_le_mul (mul_le_mul (mul_le_mul hmx hdx₀ (Nat.cast_nonneg _) (by positivity))
        hdx₁ (Nat.cast_nonneg _) (by positivity)) hdx₂ (Nat.cast_nonneg _) (by positivity)
    _ = K*(x^μ*x^η*x^η*x^η) := by ring
    _ = _ := by
      rw [← Real.rpow_add hx₀, ← Real.rpow_add hx₀, ← Real.rpow_add hx₀]
      congr 1
      ring
theorem hardAssemblyScale_axis_at {D : Fin 3 → Finset ℕ}
    (B : HardAssemblyAxisData D) (i : Fin 3) {n : ℕ} (hn : n ∈ D i) :
    B.N i ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*B.N i ∧ B.a i < B.b i := by
  have hn' := hn
  rw [B.support i] at hn'
  obtain ⟨ha,hb⟩ :=
    (mem_hardSchwartzAxisNatSupport_iff (B.positive i) (B.nonnegLeft i) (B.endpoints i) n).mp hn'
  exact ⟨B.le_value i n hn,
    (div_le_iff₀ (B.positive i)).mp (hb.trans (B.boundedRight i)), ha.trans_le hb⟩
private structure HardAssemblyCellScaleData (x K μ η : ℝ) (S : Finset ℕ)
    {D : Fin 3 → Finset ℕ} (B : HardAssemblyAxisData D) where
  M : ℕ
  M_mem : M ∈ S
  M_pos : 0 < M
  shortSupport : ∀ m ∈ S, 0 < m ∧ m ≤ M
  shortUpper : (M : ℝ) ≤ K*x^(μ+3*η)
  massLower : x/8 ≤ (M : ℝ)*B.N 0*B.N 1*B.N 2
  massUpper : B.N 0*B.N 1*B.N 2*(M : ℝ) ≤ 2*x
  strictEndpoints : ∀ i, B.a i < B.b i
theorem hardAssemblyScale_completeCell_data
    {x Y h K μ η : ℝ} (hx : 1 ≤ x) (hY : Y ≤ 2*x) (hK : 0 < K)
    (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    {P D : ℕ} (hP : 0 < P) (hDx : (D : ℝ) ≤ x^η)
    (W : Finset (ℕ × ℕ)) (M : Finset ℕ)
    (hm : ∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ K*x^μ)
    (t : HardOriginalCell)
    (ht : t ∈ hardCompleteCells
      (hardOriginalDomain W (hardAssemblyMöbiusShorts M P D)
        (hardAssemblyExtractedAxes lo hi D 0) (hardAssemblyExtractedAxes lo hi D 1)
        (hardAssemblyExtractedAxes lo hi D 2))
      (hardOriginalCellIndex h) (hardOriginalGate x Y lo hi weak strict))
    (B : HardAssemblyAxisData (hardAssemblyCellAxes h (hardAssemblyExtractedAxes lo hi D) t)) :
    Nonempty (HardAssemblyCellScaleData x K μ η
      (hardAssemblyCellShortProducts h (hardAssemblyMöbiusShorts M P D) t) B) := by
  classical
  let V := hardAssemblyMöbiusShorts M P D
  let L := hardAssemblyExtractedAxes lo hi D
  let S := hardAssemblyCellShortProducts h V t
  have hComplete := hardAssemblyScale_completeCell h W V L (hardOriginalGate x Y lo hi weak strict) t ht
  obtain ⟨⟨z,hz⟩,hGate⟩ := hComplete
  obtain ⟨hqr,hv,h₀,h₁,h₂⟩ := hardAssemblyScale_cell_coordinates.mp hz
  have hSne : S.Nonempty := ⟨roughShortTupleProduct z.2.1, mem_image_of_mem _ hv⟩
  let M' := S.max' hSne
  have hM'mem : M' ∈ S := max'_mem S hSne
  obtain ⟨v,hv',hMv⟩ := mem_image.mp hM'mem
  let z' : HardOriginalAtom := (z.1,v,z.2.2)
  have hz' : z' ∈ hardAssemblyCellDomain h W V L t :=
    hardAssemblyScale_cell_coordinates.mpr ⟨hqr,hv',h₀,h₁,h₂⟩
  have hShell := (hGate z' hz').1
  have hExact : (hardOriginalProduct z'.2.1 z'.2.2 : ℝ) =
      (M' : ℝ)*(z.2.2.1 : ℝ)*(z.2.2.2.1 : ℝ)*(z.2.2.2.2 : ℝ) := by
    change (hardOriginalProduct v z.2.2 : ℝ) = _
    simp only [hardOriginalProduct,hMv,Nat.cast_mul]
    ring
  have hShort (m : ℕ) (hs : m ∈ S) : 0 < m ∧ m ≤ M' ∧ (m : ℝ) ≤ K*x^(μ+3*η) := by
    obtain ⟨v,hv,hmv⟩ := mem_image.mp hs
    have ha := hardAssemblyScale_mobiusShort_product hx hK hP hDx hm
      (mem_filter.mp hv).1
    exact ⟨hmv ▸ ha.1, le_max' S m hs, hmv ▸ ha.2⟩
  have hMass₁ : x < (M' : ℝ)*(z.2.2.1 : ℝ)*(z.2.2.2.1 : ℝ)*(z.2.2.2.2 : ℝ) :=
    hShell.1.trans_eq hExact
  have hMass₂ : (M' : ℝ)*(z.2.2.1 : ℝ)*(z.2.2.2.1 : ℝ)*(z.2.2.2.2 : ℝ) ≤ 2*x :=
    hExact.symm.le.trans (hShell.2.1.trans hY)
  have hk₀ := hardAssemblyScale_axis_at B 0 h₀
  have hk₁ := hardAssemblyScale_axis_at B 1 h₁
  have hk₂ := hardAssemblyScale_axis_at B 2 h₂
  have hBN₀ := B.positive 0
  have hBN₁ := B.positive 1
  have hMulLo :
      (M' : ℝ)*B.N 0*B.N 1*B.N 2 ≤
        (M' : ℝ)*(z.2.2.1 : ℝ)*(z.2.2.2.1 : ℝ)*(z.2.2.2.2 : ℝ) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hk₀.1 (Nat.cast_nonneg _))
      hk₁.1 (B.positive _).le (by positivity)) hk₂.1 (B.positive _).le (by positivity)
  have hMulHi :
      (M' : ℝ)*(z.2.2.1 : ℝ)*(z.2.2.2.1 : ℝ)*(z.2.2.2.2 : ℝ) ≤
        8*((M' : ℝ)*B.N 0*B.N 1*B.N 2) := by
    calc
      _ ≤ (M' : ℝ)*(2*B.N 0)*(2*B.N 1)*(2*B.N 2) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hk₀.2.1 (Nat.cast_nonneg _))
          hk₁.2.1 (Nat.cast_nonneg _) (by positivity))
          hk₂.2.1 (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨⟨M',hM'mem,(hShort _ hM'mem).1,fun m hm => ⟨(hShort m hm).1,(hShort m hm).2.1⟩,
    (hShort _ hM'mem).2.2,?_,?_,?_⟩⟩
  · exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
      (by simpa only [mul_comm (8 : ℝ)] using hMass₁.le.trans hMulHi)
  · calc
      _ = (M' : ℝ)*B.N 0*B.N 1*B.N 2 := by ring
      _ ≤ _ := hMulLo.trans hMass₂
  · intro i
    fin_cases i
    · exact hk₀.2.2
    · exact hk₁.2.2
    · exact hk₂.2.2
theorem HardAssemblyCellScaleData.mass_for_box {x K μ η K' : ℝ}
    {S : Finset ℕ} {D : Fin 3 → Finset ℕ} {B : HardAssemblyAxisData D}
    (C : HardAssemblyCellScaleData x K μ η S B) (hx : 0 ≤ x) (hK' : 8 ≤ K') :
    x/K' ≤ (C.M : ℝ)*B.N 0*B.N 1*B.N 2 ∧ B.N 0*B.N 1*B.N 2*(C.M : ℝ) ≤ K'*x := by
  refine ⟨(div_le_div_of_nonneg_left hx (by norm_num) hK').trans C.massLower, ?_⟩
  exact C.massUpper.trans (mul_le_mul_of_nonneg_right (by linarith) hx)
theorem hardAssemblyScale_extractedEndpoint_ratio {x η : ℝ}
    (hx : 0 < x) {D lo : ℕ}
    (hD : 0 < D) (hDx : (D : ℝ) ≤ x^η) :
    ((lo : ℝ)+1)/x^η ≤ ((lo/D : ℕ) : ℝ)+1 := by
  have hle : (lo : ℝ)+1 ≤ (D : ℝ)*(((lo/D : ℕ) : ℝ)+1) := by
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.lt_mul_div_succ lo hD)
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mpr
  exact hle.trans (by
    rw [mul_comm (((lo/D : ℕ) : ℝ)+1)]
    exact mul_le_mul_of_nonneg_right hDx (by positivity))
theorem hardAssemblyScale_extractedLower {x η g K : ℝ}
    (hx : 0 < x) (hK : 0 < K) {D lo : ℕ}
    (hD : 0 < D) (hDx : (D : ℝ) ≤ x^η) (hlo : x^g/K ≤ (lo : ℝ)+1) :
    x^(g-η)/K ≤ ((lo/D : ℕ) : ℝ)+1 := by
  have hxp : 0 < x^η := Real.rpow_pos_of_pos hx _
  have hScale : x^(g-η)/K = (x^g/K)/x^η := by
    rw [Real.rpow_sub hx]
    field_simp [hK.ne',hxp.ne'] <;> ring
  rw [hScale]
  exact (div_le_div_of_nonneg_right hlo hxp.le).trans
    (hardAssemblyScale_extractedEndpoint_ratio hx hD hDx)
theorem hardAssemblyScale_floorTruncation {x η : ℝ} (hx : 1 ≤ x) (hη : 0 ≤ η) :
    0 < ⌊x^η⌋₊ ∧ (⌊x^η⌋₊ : ℝ) ≤ x^η := by
  refine ⟨?_,Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hx) _)⟩
  exact Nat.succ_le_iff.mp (Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hx hη))
theorem hardAssemblyScale_long_from_HB {x η εN a t κ K : ℝ}
    (hx : 1 ≤ x) (hK : 0 < K) (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hηN : η ≤ εN)
    (ha : a ≤ t+κ/25) (lo : Fin 3 → ℕ) (N : Fin 3 → ℝ)
    (hlo : ∀ i, x^(1-2*a)/K ≤ (lo i : ℝ)+1)
    (hN : ∀ i, ((lo i/⌊x^η⌋₊ : ℕ) : ℝ)+1 ≤ N i) :
    ∀ i, x^(1-2*t-κ/10-εN)/K ≤ N i := by
  obtain ⟨hD,hDx⟩ := hardAssemblyScale_floorTruncation hx hη
  intro i
  refine (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hx (show 1-2*t-κ/10-εN ≤ 1-2*a-η by linarith))
    hK.le).trans ?_
  exact (hardAssemblyScale_extractedLower (zero_lt_one.trans_le hx) hK hD hDx (hlo i)).trans (hN i)
theorem eventually_hardAssemblyScale_outerLong {ν η ρ K : ℝ}
    (hη : 0 ≤ η) (hρ : 0 < ρ) (hK : 0 < K) :
    ∀ᶠ x : ℝ in atTop, ∀ g : ℝ, ν+η+ρ ≤ g → ∀ lo : ℕ,
      x^g/K ≤ (lo : ℝ)+1 → x^ν ≤ ((lo/⌊x^η⌋₊ : ℕ) : ℝ)+1 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (K^(ρ⁻¹))] with x hx hxK
  intro g hg lo hlo
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hKx : K ≤ x^ρ := by
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hK.le _) hxK hρ.le
    rw [← Real.rpow_mul hK.le, inv_mul_cancel₀ hρ.ne', Real.rpow_one] at hh
    exact hh
  obtain ⟨hD,hDx⟩ := hardAssemblyScale_floorTruncation hx hη
  refine le_trans ?_ (hardAssemblyScale_extractedLower hx₀ hK hD hDx hlo)
  apply (le_div_iff₀ hK).mpr
  calc
    _ ≤ x^ν*x^ρ := mul_le_mul_of_nonneg_left hKx (Real.rpow_nonneg hx₀.le _)
    _ = x^(ν+ρ) := (Real.rpow_add hx₀ _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
theorem hardAssemblyScale_HB_outer_margin {t a κ η : ℝ}
    (ht : t ≤ 2/5) (ha : a ≤ t+κ/25) (hκ : κ ≤ 1/1000)
    (hη : η ≤ κ/1000) : (1/8 : ℝ)+η+1/20 ≤ 1-2*a := by
  linarith
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardRawCoefficientCheck -/
section
open Finset
open scoped Classical
noncomputable section
namespace H1Tail.TypeIII
theorem hardRawCoefficient_cartesianFloorShell
    {x Y h : ℝ} (hx : 0 ≤ x) (lo hi : Fin 3 → ℕ)
    (weak strict : Finset (Fin 3 × Fin 3))
    (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (L : Fin 3 → Finset ℕ) (t : HardOriginalCell)
    (ht : t ∈ hardCompleteCells (hardOriginalDomain W V (L 0) (L 1) (L 2))
      (hardOriginalCellIndex h) (hardOriginalGate x Y lo hi weak strict))
    {M : Finset ℕ} (hM : M ⊆ hardAssemblyCellShortProducts h V t) :
    ∀ m ∈ M, ∀ n₀ ∈ hardAssemblyCellAxes h L t 0,
      ∀ n₁ ∈ hardAssemblyCellAxes h L t 1, ∀ n₂ ∈ hardAssemblyCellAxes h L t 2,
        m*(n₀*n₁*n₂) ∈ Finset.Ioc 0 ⌊Y⌋₊ := by
  obtain ⟨⟨z,hz⟩,hGate⟩ := hardAssemblyScale_completeCell h W V L
    (hardOriginalGate x Y lo hi weak strict) t ht
  have hz' : z ∈ (hardOriginalCellPairs h W t) ×ˢ
      ((hardOriginalCellShorts h V t) ×ˢ ((hardAssemblyCellAxes h L t 0) ×ˢ
        ((hardAssemblyCellAxes h L t 1) ×ˢ (hardAssemblyCellAxes h L t 2)))) := hz
  have hqr := (Finset.mem_product.mp hz').1
  intro m hm n₀ hn₀ n₁ hn₁ n₂ hn₂
  have hm' : m ∈ (hardOriginalCellShorts h V t).image roughShortTupleProduct := hM hm
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hm'
  let w : HardOriginalAtom := (z.1,v,n₀,n₁,n₂)
  have hw : w ∈ hardAssemblyCellDomain h W V L t :=
    Finset.mem_product.mpr ⟨hqr,Finset.mem_product.mpr ⟨hv,Finset.mem_product.mpr
      ⟨hn₀,Finset.mem_product.mpr ⟨hn₁,hn₂⟩⟩⟩⟩
  have hs := (hGate w hw).1
  have hlow : x < ((m*(n₀*n₁*n₂) : ℕ) : ℝ) := by
    simpa only [w,hardOriginalProduct,he,Nat.mul_assoc] using hs.1
  have hupp : ((m*(n₀*n₁*n₂) : ℕ) : ℝ) ≤ Y := by
    simpa only [w,hardOriginalProduct,he,Nat.mul_assoc] using hs.2.1
  exact Finset.mem_Ioc.mpr ⟨Nat.cast_pos.mp (hx.trans_lt hlow),Nat.le_floor hupp⟩
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardBucketScale -/
section
open Finset Filter
open scoped Topology
noncomputable section
namespace H1Tail.TypeIII
theorem hardBucket_pair_witness_or_zero (W : Finset (ℕ × ℕ))
    (Q U Mbox : Finset ℕ) (j k : ℕ) (c : ℕ → ℕ → ℕ → ℂ)
    (hOff : ∀ q ∈ Q, ∀ u ∈ U, ∀ m ∈ Mbox, (q,u) ∉ W → c q u m = 0) :
    (∀ q ∈ squarefullDyadicBucket Q j, ∀ u ∈ squarefullDyadicBucket U k,
      ∀ m ∈ Mbox, c q u m = 0) ∨
    ∃ q ∈ squarefullDyadicBucket Q j, ∃ u ∈ squarefullDyadicBucket U k,
      ∃ m ∈ Mbox, (q,u) ∈ W ∧ c q u m ≠ 0 := by
  classical
  by_cases hActive : ∃ q ∈ squarefullDyadicBucket Q j, ∃ u ∈ squarefullDyadicBucket U k,
      ∃ m ∈ Mbox, c q u m ≠ 0
  · obtain ⟨q,hq,u,hu,m,hm,hc⟩ := hActive
    have hW : (q,u) ∈ W := by
      by_contra hnot
      exact hc (hOff q (mem_filter.mp hq).1 u (mem_filter.mp hu).1 m hm hnot)
    exact Or.inr ⟨q,hq,u,hu,m,hm,hW,hc⟩
  · left
    intro q hq u hu m hm
    by_contra hc
    exact hActive ⟨q,hq,u,hu,m,hm,hc⟩
theorem hardBucketScale_of_pair {x K t d : ℝ} (hx : 0 < x) (hK : 0 < K)
    {Q U : Finset ℕ} {j k q u : ℕ}
    (hQ : q ∈ squarefullDyadicBucket Q j) (hU : u ∈ squarefullDyadicBucket U k)
    (hu : 0 < u)
    (hqlo : x^t/K ≤ (q : ℝ)) (hqhi : (q : ℝ) ≤ K*x^t)
    (hqu : ((q*u : ℕ) : ℝ) ≤ K*x^(t+d)) :
    let Q₀ := squarefullDyadicCap j
    let U₀ := squarefullDyadicCap k
    (Q₀ : ℝ)*U₀ ≤ 4*((q*u : ℕ) : ℝ) ∧
      (Q₀ : ℝ)*U₀ ≤ (4*K)*x^(t+d) ∧
      x^t/K ≤ (Q₀ : ℝ) ∧ (Q₀ : ℝ) ≤ (2*K)*x^t ∧ (U₀ : ℝ) ≤ (4*K^2)*x^d := by
  let Q₀ := squarefullDyadicCap j
  let U₀ := squarefullDyadicCap k
  have hxt : 0 < x^t := Real.rpow_pos_of_pos hx _
  have hxlo : 0 < x^t/K := div_pos hxt hK
  have hq : 0 < q := Nat.cast_pos.mp (hxlo.trans_le hqlo)
  have hqdi := squarefullDyadicIndex_data hq
  have hudi := squarefullDyadicIndex_data hu
  rw [(mem_filter.mp hQ).2] at hqdi
  rw [(mem_filter.mp hU).2] at hudi
  have hprodNat : Q₀*U₀ ≤ 4*(q*u) := calc
    _ ≤ (2*q)*(2*u) := Nat.mul_le_mul hqdi.1.le hudi.1.le
    _ = _ := by ring
  have hp : (Q₀ : ℝ)*U₀ ≤ 4*((q*u : ℕ) : ℝ) := by exact_mod_cast hprodNat
  have hpr : (Q₀ : ℝ)*U₀ ≤ (4*K)*x^(t+d) := calc
    _ ≤ 4*((q*u : ℕ) : ℝ) := hp
    _ ≤ 4*(K*x^(t+d)) := mul_le_mul_of_nonneg_left hqu (by norm_num)
    _ = _ := by ring
  have hQlo : x^t/K ≤ (Q₀ : ℝ) := hqlo.trans (Nat.cast_le.mpr hqdi.2)
  have hQhi : (Q₀ : ℝ) ≤ (2*K)*x^t := calc
    _ ≤ 2*(q : ℝ) := by exact_mod_cast hqdi.1.le
    _ ≤ 2*(K*x^t) := mul_le_mul_of_nonneg_left hqhi (by norm_num)
    _ = _ := by ring
  have hUhi : (U₀ : ℝ) ≤ (4*K^2)*x^d := calc
    _ ≤ (4*K)*x^(t+d)/(x^t/K) := (le_div_iff₀ hxlo).mpr (by
      have hh := (mul_le_mul_of_nonneg_right hQlo (Nat.cast_nonneg U₀)).trans hpr
      simpa only [mul_comm (x^t/K)] using hh)
    _ = _ := by
      rw [Real.rpow_add hx]
      field_simp [hK.ne',hxt.ne'] <;> ring
  exact ⟨hp,hpr,hQlo,hQhi,hUhi⟩
theorem hardBucketScale_countBound {x K Kshort t d μ σ E : ℝ}
    (hx : 1 ≤ x) (hK : 0 ≤ K) (hKshort : 0 ≤ Kshort)
    {M : ℕ} (hM : (M : ℝ) ≤ Kshort*x^μ)
    (hFixed : 4*K*Kshort ≤ x^σ) (hE : t+d+μ+σ ≤ E) :
    ((4*K)*x^(t+d))*(M : ℝ) ≤ x^E := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  calc
    _ ≤ ((4*K)*x^(t+d))*(Kshort*x^μ) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ = (4*K*Kshort)*x^(t+d+μ) := by rw [Real.rpow_add hx₀ (t+d) μ]; ring
    _ ≤ x^σ*x^(t+d+μ) := mul_le_mul_of_nonneg_right hFixed (by positivity)
    _ = x^(t+d+μ+σ) := by
      rw [← Real.rpow_add hx₀, show σ+(t+d+μ) = t+d+μ+σ by ring]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx hE
theorem eventually_hardBucketScale_countBound {K Kshort σ : ℝ}
    (hK : 0 ≤ K) (hKshort : 0 ≤ Kshort) (hσ : 0 < σ) :
    ∀ᶠ x : ℝ in atTop, ∀ {t d μ E : ℝ} {M : ℕ},
      (M : ℝ) ≤ Kshort*x^μ → t+d+μ+σ ≤ E →
      ((4*K)*x^(t+d))*(M : ℝ) ≤ x^E := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hσ).eventually_ge_atTop (4*K*Kshort)] with x hx hFixed
  intro t d μ E M hM hE
  exact hardBucketScale_countBound hx hK hKshort hM hFixed hE
theorem hardBucketScale_countExponent_room {t d κ εM : ℝ}
    (ht : 1/3 ≤ t) (hκmax : κ ≤ 1/1000)
    (hd : d ≤ (2-4*t)/3-κ) (hεM : εM ≤ κ/100) :
    t+d+(κ+εM)+1/4 ≤ 1 := by
  linarith
theorem hardBucketScale_for_dyadic_return
    {x K₀ K t d κ εN εM E : ℝ} (hx : 1 ≤ x) (hK₀ : 1 ≤ K₀)
    (hK : 4*K₀^2 ≤ K)
    (ht : 1/3 ≤ t) (ht' : t ≤ 2/5) (hd : d ≤ (2-4*t)/3-κ)
    (hεN : εN ≤ κ/100) (hεM₀ : 0 ≤ εM) (hεM : εM ≤ κ/100)
    (W : Finset (ℕ × ℕ)) (Q U Mbox : Finset ℕ) (M : ℕ)
    (N : Fin 3 → ℝ) (c : ℕ → ℕ → ℕ → ℂ)
    (hOff : ∀ q ∈ Q, ∀ u ∈ U, ∀ m ∈ Mbox, (q,u) ∉ W → c q u m = 0)
    (hW : ∀ qu ∈ W, 0 < qu.2 ∧ x^t/K₀ ≤ (qu.1 : ℝ) ∧ (qu.1 : ℝ) ≤ K₀*x^t ∧
      ((qu.1*qu.2 : ℕ) : ℝ) ≤ K₀*x^(t+d))
    (hM : (M : ℝ) ≤ K*x^(κ+εM))
    (hBudget : ((4*K₀)*x^(t+d))*(M : ℝ) ≤ x^E)
    (hN : ∀ i, x^(1-2*t-κ/10-εN)/K ≤ N i) :
    ∀ (j k : ℕ),
      let Qj := squarefullDyadicBucket Q j
      let Uk := squarefullDyadicBucket U k
      let Q₀ := squarefullDyadicCap j
      let U₀ := squarefullDyadicCap k
      (∀ q ∈ Qj, ∀ u ∈ Uk, ∀ m ∈ Mbox, c q u m = 0) ∨
      ∃ t d εN εM : ℝ, 1/3 ≤ t ∧ t ≤ 2/5 ∧ d ≤ (2-4*t)/3-κ ∧
        εN ≤ κ/100 ∧ 0 ≤ εM ∧ εM ≤ κ/100 ∧
        x^t/K ≤ (Q₀ : ℝ) ∧ (Q₀ : ℝ) ≤ K*x^t ∧ (U₀ : ℝ) ≤ K*x^d ∧
        (M : ℝ) ≤ K*x^(κ+εM) ∧ (Q₀ : ℝ)*U₀*M ≤ x^E ∧
        (∀ i, x^(1-2*t-κ/10-εN)/K ≤ N i) := by
  intro j k
  dsimp only
  obtain hzero | ⟨q,hq,u,hu,m,hm,hw,_⟩ :=
    hardBucket_pair_witness_or_zero W Q U Mbox j k c hOff
  · exact Or.inl hzero
  · have hK₀pos : 0 < K₀ := zero_lt_one.trans_le hK₀
    have hK₀sq : K₀ ≤ K₀^2 := by
      simpa only [pow_two] using le_mul_of_one_le_right hK₀pos.le hK₀
    have hK₂ : 2*K₀ ≤ K := by linarith
    have hK₀K : K₀ ≤ K := by linarith
    obtain ⟨hu₀,hqlo,hqhi,hqu⟩ := hW (q,u) hw
    have hx₀ : 0 < x := zero_lt_one.trans_le hx
    obtain ⟨_,hpr,hQlo,hQhi,hUhi⟩ :=
      hardBucketScale_of_pair hx₀ hK₀pos hq hu hu₀ hqlo hqhi hqu
    exact Or.inr ⟨t,d,εN,εM,ht,ht',hd,hεN,hεM₀,hεM,
      (div_le_div_of_nonneg_left (Real.rpow_nonneg hx₀.le _) hK₀pos hK₀K).trans hQlo,
      hQhi.trans (mul_le_mul_of_nonneg_right hK₂ (Real.rpow_nonneg hx₀.le _)),
      hUhi.trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hx₀.le _)),
      hM,(mul_le_mul_of_nonneg_right hpr (Nat.cast_nonneg M)).trans hBudget,hN⟩
theorem hardBucketScale_pairSupport_for_dyadic_return
    {x K₀ K t d κ εN εM E : ℝ} (hx : 1 ≤ x) (hK₀ : 1 ≤ K₀)
    (hK : 4*K₀^2 ≤ K)
    (ht : 1/3 ≤ t) (ht' : t ≤ 2/5) (hd : d ≤ (2-4*t)/3-κ)
    (hεN : εN ≤ κ/100) (hεM₀ : 0 ≤ εM) (hεM : εM ≤ κ/100)
    (W : Finset (ℕ × ℕ)) (Mbox : Finset ℕ) (M : ℕ) (N : Fin 3 → ℝ)
    (c : ℕ → ℕ → ℕ → ℂ)
    (hW : ∀ qu ∈ W, 0 < qu.2 ∧ x^t/K₀ ≤ (qu.1 : ℝ) ∧ (qu.1 : ℝ) ≤ K₀*x^t ∧
      ((qu.1*qu.2 : ℕ) : ℝ) ≤ K₀*x^(t+d))
    (hM : (M : ℝ) ≤ K*x^(κ+εM))
    (hBudget : ((4*K₀)*x^(t+d))*(M : ℝ) ≤ x^E)
    (hN : ∀ i, x^(1-2*t-κ/10-εN)/K ≤ N i) :
    ∀ j ∈ squarefullDyadicTags (W.image Prod.fst), ∀ k ∈ squarefullDyadicTags (W.image Prod.snd),
      let Qj := squarefullDyadicBucket (W.image Prod.fst) j
      let Uk := squarefullDyadicBucket (W.image Prod.snd) k
      let Q₀ := squarefullDyadicCap j
      let U₀ := squarefullDyadicCap k
      (∀ q ∈ Qj, ∀ u ∈ Uk, ∀ m ∈ Mbox, (if (q,u) ∈ W then c q u m else 0) = 0) ∨
      ∃ t d εN εM : ℝ, 1/3 ≤ t ∧ t ≤ 2/5 ∧ d ≤ (2-4*t)/3-κ ∧
        εN ≤ κ/100 ∧ 0 ≤ εM ∧ εM ≤ κ/100 ∧
        x^t/K ≤ (Q₀ : ℝ) ∧ (Q₀ : ℝ) ≤ K*x^t ∧ (U₀ : ℝ) ≤ K*x^d ∧
        (M : ℝ) ≤ K*x^(κ+εM) ∧ (Q₀ : ℝ)*U₀*M ≤ x^E ∧
        (∀ i, x^(1-2*t-κ/10-εN)/K ≤ N i) := by
  intro j _ k _
  exact hardBucketScale_for_dyadic_return hx hK₀ hK ht ht' hd hεN hεM₀ hεM
    W (W.image Prod.fst) (W.image Prod.snd) Mbox M N (fun q u m => if (q,u) ∈ W then c q u m else 0)
    (fun q _ u _ m _ h => if_neg h) hW hM hBudget hN j k
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardTopBounds -/
section
noncomputable section
open Finset Filter
open scoped Topology
namespace H1Tail.TypeIII
theorem hardTop_scaleConstant_data {K₀ K : ℝ}
    (hK₀ : 1 ≤ K₀) (hK : max (8 : ℝ) (4*K₀^2) ≤ K) :
    8 ≤ K ∧ 4*K₀^2 ≤ K ∧ K₀ ≤ K := by
  have hEight : (8 : ℝ) ≤ K := (le_max_left _ _).trans hK
  have hFour : 4*K₀^2 ≤ K := (le_max_right _ _).trans hK
  have hSquare : K₀ ≤ K₀^2 := by
    simpa only [pow_two] using le_mul_of_one_le_right (zero_le_one.trans hK₀) hK₀
  exact ⟨hEight, hFour, by linarith⟩
theorem hardTop_extractionSlacks {κ : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) :
    0 < κ/1000 ∧ κ/1000 ≤ 1 ∧ κ/1000 ≤ κ/100 ∧
      0 ≤ 3*(κ/1000) ∧ 3*(κ/1000) ≤ κ/100 := by
  refine ⟨by positivity, ?_, ?_, by positivity, ?_⟩ <;> linarith
theorem eventually_hardTop_originalModulusBounds {K₀ κ : ℝ}
    (hK₀ : 1 ≤ K₀) (hκ : 0 ≤ κ) :
    ∀ᶠ x : ℝ in atTop, ∀ t d : ℝ,
      1/3 ≤ t → d ≤ (2-4*t)/3-κ →
      ∀ (Q R : ℕ) (W : Finset (ℕ × ℕ)), W.Nonempty →
        W ⊆ (Ioc Q (2*Q)) ×ˢ (Ico R (2*R)) →
        (∀ qu ∈ W, 0 < qu.1 ∧ 0 < qu.2 ∧ ((qu.1*qu.2 : ℕ) : ℝ) ≤ K₀*x^(t+d)) →
        0 < Q ∧ 0 < R ∧ ((Q*R : ℕ) : ℝ) ≤ x^(2/3 : ℝ) ∧
          (∀ q ∈ W.image Prod.fst, (q : ℝ) ≤ x^2) ∧
          (∀ u ∈ W.image Prod.snd, (u : ℝ) ≤ x^2) := by
  filter_upwards [eventually_ge_atTop (K₀^(9 : ℝ))] with x hxK
  intro t d ht hd Q R W hne hbox hlabels
  have hx : 1 ≤ x := (Real.one_le_rpow hK₀ (by norm_num : (0 : ℝ) ≤ 9)).trans hxK
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hAbsorb := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hK₀) _) hxK
    (by norm_num : (0 : ℝ) ≤ 1/9)
  rw [← Real.rpow_mul (zero_le_one.trans hK₀),
    show (9 : ℝ)*(1/9) = 1 by norm_num, Real.rpow_one] at hAbsorb
  have hScale : K₀*x^(t+d) ≤ x^(2/3 : ℝ) := by
    calc
      _ ≤ x^(1/9 : ℝ)*x^(t+d) :=
        mul_le_mul_of_nonneg_right hAbsorb (Real.rpow_nonneg hx₀.le _)
      _ = x^(1/9+(t+d)) := (Real.rpow_add hx₀ _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hPair (qu : ℕ × ℕ) (hqu : qu ∈ W) : ((qu.1*qu.2 : ℕ) : ℝ) ≤ x^(2/3 : ℝ) :=
    (hlabels qu hqu).2.2.trans hScale
  have hSquare : x^(2/3 : ℝ) ≤ x^2 := by
    calc
      _ ≤ x^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = x := Real.rpow_one _
      _ ≤ _ := by simpa only [pow_two] using le_mul_of_one_le_right hx₀.le hx
  obtain ⟨qu,hqu⟩ := hne
  obtain ⟨hqW,huW⟩ := mem_product.mp (hbox hqu)
  obtain ⟨hQlo,hQhi⟩ := mem_Ioc.mp hqW
  obtain ⟨hRlo,hRhi⟩ := mem_Ico.mp huW
  have hQ : 0 < Q := by omega
  have hR : 0 < R := by omega
  have hCap : ((Q*R : ℕ) : ℝ) ≤ ((qu.1*qu.2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul hQlo.le hRlo
  refine ⟨hQ,hR,hCap.trans (hPair qu hqu),?_,?_⟩
  · intro q hq
    obtain ⟨⟨q',u⟩,hqu',he⟩ := mem_image.mp hq
    change q' = q at he
    subst q'
    have hU : 1 ≤ u := Nat.succ_le_iff.mpr (hlabels (q,u) hqu').2.1
    have hLe : q ≤ q*u := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left q hU
    exact (Nat.cast_le.mpr hLe).trans ((hPair (q,u) hqu').trans hSquare)
  · intro u hu
    obtain ⟨⟨q,u'⟩,hqu',he⟩ := mem_image.mp hu
    change u' = u at he
    subst u'
    have hQ' : 1 ≤ q := Nat.succ_le_iff.mpr (hlabels (q,u) hqu').1
    have hLe : u ≤ q*u := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right u hQ'
    exact (Nat.cast_le.mpr hLe).trans ((hPair (q,u) hqu').trans hSquare)
theorem eventually_hardTop_extractedLong {K₀ κ : ℝ}
    (hK₀ : 1 ≤ K₀) (hκ : 0 ≤ κ) (hκmax : κ ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ t a : ℝ, t ≤ 2/5 → a ≤ t+κ/25 →
      ∀ lo : Fin 3 → ℕ, (∀ i, x^(1-2*a)/K₀ ≤ (lo i : ℝ)+1) →
      ∀ i, x^(1/8 : ℝ) ≤ ((lo i/⌊x^(κ/1000)⌋₊ : ℕ) : ℝ)+1 := by
  have hη : 0 ≤ κ/1000 := div_nonneg hκ (by norm_num)
  have h := eventually_hardAssemblyScale_outerLong (ν := (1/8 : ℝ))
    (ρ := (1/20 : ℝ)) hη (by norm_num) (zero_lt_one.trans_le hK₀)
  filter_upwards [h] with x hLong
  intro t a ht ha lo hlo i
  exact hLong (1-2*a) (hardAssemblyScale_HB_outer_margin ht ha hκmax le_rfl) (lo i) (hlo i)
theorem hardTop_normalizedLong {x K₀ K κ t a : ℝ}
    (hx : 1 ≤ x) (hK₀ : 1 ≤ K₀) (hK : max (8 : ℝ) (4*K₀^2) ≤ K)
    (hκ : 0 ≤ κ) (ha : a ≤ t+κ/25) (lo : Fin 3 → ℕ) (N : Fin 3 → ℝ)
    (hlo : ∀ i, x^(1-2*a)/K₀ ≤ (lo i : ℝ)+1)
    (hN : ∀ i, ((lo i/⌊x^(κ/1000)⌋₊ : ℕ) : ℝ)+1 ≤ N i) :
    ∀ i, x^(1-2*t-κ/10-κ/1000)/K ≤ N i := by
  have hK₀pos : 0 < K₀ := zero_lt_one.trans_le hK₀
  have hη : 0 ≤ κ/1000 := div_nonneg hκ (by norm_num)
  have hLong := hardAssemblyScale_long_from_HB (εN := κ/1000)
    hx hK₀pos hκ hη le_rfl ha lo N hlo hN
  intro i
  exact (div_le_div_of_nonneg_left (Real.rpow_nonneg (zero_le_one.trans hx) _)
    hK₀pos (hardTop_scaleConstant_data hK₀ hK).2.2).trans (hLong i)
theorem hardTop_shortCap {x K₀ K κ μ : ℝ} (hx : 1 ≤ x)
    (hK₀ : 1 ≤ K₀) (hK : max (8 : ℝ) (4*K₀^2) ≤ K) (hμ : μ ≤ κ)
    {M : ℕ} (hM : (M : ℝ) ≤ K₀*x^(μ+3*(κ/1000))) :
    (M : ℝ) ≤ K*x^(κ+3*(κ/1000)) := by
  have hKle := (hardTop_scaleConstant_data hK₀ hK).2.2
  exact hM.trans (mul_le_mul hKle
    (Real.rpow_le_rpow_of_exponent_le hx (add_le_add hμ (le_refl (3*(κ/1000)))))
    (Real.rpow_nonneg (zero_le_one.trans hx) _) (zero_le_one.trans (hK₀.trans hKle)))
theorem eventually_hardTop_bucketBudget {K₀ K κ : ℝ}
    (hK₀ : 1 ≤ K₀) (hK : max (8 : ℝ) (4*K₀^2) ≤ K) (hκmax : κ ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ t d εM : ℝ, 1/3 ≤ t → d ≤ (2-4*t)/3-κ →
      εM ≤ κ/100 → ∀ M : ℕ, (M : ℝ) ≤ K*x^(κ+εM) →
      ((4*K₀)*x^(t+d))*(M : ℝ) ≤ x^(3 : ℝ) := by
  have hKpos : 0 ≤ K := zero_le_one.trans (hK₀.trans (hardTop_scaleConstant_data hK₀ hK).2.2)
  have h := eventually_hardBucketScale_countBound (σ := (1/4 : ℝ))
    (zero_le_one.trans hK₀) hKpos (by norm_num)
  filter_upwards [h] with x hBudget
  intro t d εM ht hd hεM M hM
  exact hBudget hM ((hardBucketScale_countExponent_room ht hκmax hd hεM).trans (by norm_num))
end H1Tail.TypeIII
end
end
/- H1BTypeIIIOriginalHardTypeIII -/
section
noncomputable section
open Finset Filter
open scoped Topology BigOperators
namespace H1Tail.TypeIII
private def originalHardTypeIIILabelData (x t d K₀ : ℝ) (W : Finset (ℕ × ℕ)) : Prop :=
  ∀ qu ∈ W, qu.1.Prime ∧ 0 < qu.2 ∧ Nat.Coprime 2 (qu.1*qu.2) ∧
    x^t/K₀ ≤ (qu.1 : ℝ) ∧ (qu.1 : ℝ) ≤ K₀*x^t ∧
    ((qu.1*qu.2 : ℕ) : ℝ) ≤ K₀*x^(t+d)
section
theorem eventually_originalHardTypeIII_singleCell (hJoint : MovingData)
    {κ K₀ : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) (hK₀ : 1 ≤ K₀)
    (A a b k δOrder : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∀ᶠ x : ℝ in atTop,
    ∀ (Y t d a₀ : ℝ) (hx : 1 ≤ x), Y ≤ 2*x →
      1/3 ≤ t → t ≤ 2/5 → d ≤ (2-4*t)/3-κ → a₀ ≤ t+κ/25 →
    ∀ (Q R : ℕ) (W : Finset (ℕ × ℕ)) (M : Finset ℕ)
      (c : ℕ × ℕ → ℂ) (α : ℕ → ℂ) (h : ℝ)
      (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3)),
      W.Nonempty → W ⊆ (Ioc Q (2*Q)) ×ˢ (Ico R (2*R)) →
      originalHardTypeIIILabelData x t d K₀ W →
      (∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ K₀*x^κ) →
      (∀ i, x^(1-2*a₀)/K₀ ≤ (lo i : ℝ)+1) →
      (∀ qu ∈ W, ∀ m ∈ M, ∀ n : ℕ, n ≠ 0 → m ∣ n →
        ‖c qu‖*‖α m‖ ≤ (C₀*(Real.log x)^k)*(n.divisors.card : ℝ)^a*
          ((qu.1*qu.2).divisors.card : ℝ)^b) →
      let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
      let D₀ := ⌊x^(κ/1000)⌋₊
      let V := hardAssemblyMöbiusShorts M P D₀
      let L := hardAssemblyExtractedAxes lo hi D₀
      let S := hardCompleteCells (hardOriginalDomain W V (L 0) (L 1) (L 2))
        (hardOriginalCellIndex h) (hardOriginalGate x Y lo hi weak strict)
      let δ : Fin 3 → ℝ := fun _ => hardSchwartzLogWidth δOrder x
      let hδ : ∀ i, 0 < δ i := fun _ => (hardSchwartzLogWidth_spec δOrder hx).1
      ∀ j ∈ S, ∀ B : HardAssemblyAxisData (hardAssemblyCellAxes h L j),
        (∀ i, ((lo i/D₀ : ℕ) : ℝ)+1 ≤ B.N i) →
        ‖hardAssemblySchwartzCell (hardOriginalCellPairs h W j)
          (hardOriginalCellShorts h V j) c (hardAssemblyMöbiusShortWeight α) B δ hδ‖ ≤
          x/(Real.log x)^A := by
  classical
  let K := max (8 : ℝ) (4*K₀^2)
  let η := κ/1000
  have hK : max (8 : ℝ) (4*K₀^2) ≤ K := le_rfl
  obtain ⟨hK8,hK4,hK₀K⟩ := hardTop_scaleConstant_data hK₀ hK
  have hK2 : 2 ≤ K := (by norm_num : (2 : ℝ) ≤ 8).trans hK8
  obtain ⟨hη,hη1,hηN,hηM0,hηM⟩ := hardTop_extractionSlacks hκ hκmax
  obtain ⟨C,hC,hCore⟩ := eventually_hardCellWeightedCore_logSaving hJoint
    (E := 3) (eQ := 2) (eR := 2) hκ hκmax hK2 hη (le_refl η)
    (by norm_num) (by norm_num) (by norm_num) (A+k+1) (a+3) b δOrder hC₀
  have hMod := eventually_hardTop_originalModulusBounds hK₀ hκ.le
  have hBudget := eventually_hardTop_bucketBudget hK₀ hK hκmax
  filter_upwards [hCore,hMod,hBudget,eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop C]
    with x hcore hmod hbudget hx₁ hlogC
  intro Y t d a₀ hx hY ht ht' hd ha Q R W M c α h lo hi weak strict hWne hWbox
    hlabels hm hlo hcoeff
  dsimp only
  intro j hj B hBlo
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let D₀ := ⌊x^η⌋₊
  let V := hardAssemblyMöbiusShorts M P D₀
  let L := hardAssemblyExtractedAxes lo hi D₀
  let Wj := hardOriginalCellPairs h W j
  let Vj := hardOriginalCellShorts h V j
  let Mj := Vj.image roughShortTupleProduct
  let β := hardAssemblyMöbiusShortWeight α
  let δ : Fin 3 → ℝ := fun _ => hardSchwartzLogWidth δOrder x
  let hδ : ∀ i, 0 < δ i := fun _ => (hardSchwartzLogWidth_spec δOrder hx).1
  let Λ := (Real.log x)^k
  let c₀ (qu : ℕ × ℕ) := c qu/(Λ : ℂ)
  let cj := hardAssemblyMarkedCellCoeff Wj Vj c₀ β
  have hlog : 0 < Real.log x := Real.log_pos hx₁
  have hΛ : 0 < Λ := pow_pos hlog k
  have hP : 0 < P := by
    dsimp only [P,roughSiftingPrimeProduct]
    exact prod_pos fun p hp =>
      (AnalyticNumberTheory.Mertens.mem_primesUpTo.mp (mem_filter.mp hp).1).1.pos
  have hD₀ : (D₀ : ℝ) ≤ x^η := Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hx) _)
  obtain ⟨Bscale⟩ := hardAssemblyScale_completeCell_data hx hY
    (zero_lt_one.trans_le hK₀) lo hi weak strict hP hD₀ W M hm j hj B
  have hWj : Wj ⊆ W := filter_subset _ _
  have hlabelj (qu : ℕ × ℕ) (hq : qu ∈ Wj) := hlabels qu (hWj hq)
  have hmodj (qu : ℕ × ℕ) (hq : qu ∈ Wj) :
      0 < qu.1*qu.2 ∧ Nat.Coprime 2 (qu.1*qu.2) :=
    ⟨Nat.mul_pos (hlabelj qu hq).1.pos (hlabelj qu hq).2.1,(hlabelj qu hq).2.2.1⟩
  obtain ⟨_,_,_,hQcap,hRcap⟩ := hmod t d ht hd Q R W hWne hWbox
    (fun qu hq => ⟨(hlabels qu hq).1.pos,(hlabels qu hq).2.1,(hlabels qu hq).2.2.2.2.2⟩)
  have hQ (q : ℕ) (hq : q ∈ Wj.image Prod.fst) : q.Prime ∧ (q : ℝ) ≤ x^(2 : ℝ) := by
    obtain ⟨qu,hqu,rfl⟩ := mem_image.mp hq
    refine ⟨(hlabelj qu hqu).1,?_⟩
    simpa only [Real.rpow_two, pow_two] using hQcap _ (mem_image_of_mem _ (hWj hqu))
  have hR (u : ℕ) (hu : u ∈ Wj.image Prod.snd) : 0 < u ∧ (u : ℝ) ≤ x^(2 : ℝ) := by
    obtain ⟨qu,hqu,rfl⟩ := mem_image.mp hu
    refine ⟨(hlabelj qu hqu).2.1,?_⟩
    simpa only [Real.rpow_two, pow_two] using hRcap _ (mem_image_of_mem _ (hWj hqu))
  have hN := hardTop_normalizedLong hx hK₀ hK hκ.le ha lo B.N hlo hBlo
  have hMcap := hardTop_shortCap hx hK₀ hK (le_refl κ) Bscale.shortUpper
  have hZ : ((⌊Y⌋₊ : ℕ) : ℝ) ≤ 2*x :=
    (Nat.cast_le.mpr (Nat.floor_mono hY)).trans (Nat.floor_le (by positivity))
  have hProd : ∀ m ∈ Mj, ∀ n₀ ∈ hardAssemblyCellAxes h L j 0,
      ∀ n₁ ∈ hardAssemblyCellAxes h L j 1, ∀ n₂ ∈ hardAssemblyCellAxes h L j 2,
        m*(n₀*n₁*n₂) ∈ Ioc 0 ⌊Y⌋₊ := by
    exact hardRawCoefficient_cartesianFloorShell (zero_le_one.trans hx)
      lo hi weak strict W V L j hj (fun _ hm => hm)
  have hCoeff (q u m : ℕ) (hm : m ∈ Mj) :
      ‖cj q u m‖ ≤ C₀*(m.divisors.card : ℝ)^(a+3)*((q*u).divisors.card : ℝ)^b :=
    hardAssemblyMarkedCellCoeff_div_norm_le Wj M Vj c α a b hC₀ hΛ
      (fun v hv => (mem_product.mp (mem_filter.mp hv).1).1)
      (fun qu hqu => hcoeff qu (hWj hqu)) q u (Bscale.shortSupport m hm).1.ne'
  have hData :=
    hardBucketScale_pairSupport_for_dyadic_return (εN := η) (εM := 3*η)
      hx hK₀ hK4 ht ht' hd hηN hηM0 hηM Wj Mj Bscale.M B.N
      (fun q u m => c₀ (q,u)*(∑ v ∈ Vj.filter (fun v => roughShortTupleProduct v = m), β v))
      (fun qu hq => ⟨(hlabelj qu hq).2.1,(hlabelj qu hq).2.2.2⟩)
      hMcap (hbudget t d (3*η) ht hd hηM Bscale.M hMcap) hN
  obtain ⟨hMass,hMassHi⟩ :=
    HardAssemblyCellScaleData.mass_for_box Bscale (zero_le_one.trans hx) hK8
  have hVal := hcore hx (Wj.image Prod.fst) (Wj.image Prod.snd) Mj Bscale.M ⌊Y⌋₊ B cj
    hQ hR (hardAssemblyMarkedCell_projection_coprime_two Wj (fun qu hqu => (hmodj qu hqu).2))
    Bscale.shortSupport (Nat.succ_le_iff.mpr Bscale.M_pos) hZ hProd hMass hMassHi
    (fun q _ u _ m hm => hCoeff q u m hm)
    (by simpa only [cj,hardAssemblyMarkedCellCoeff] using hData)
  change ‖hardAssemblySchwartzCell Wj Vj c β B δ hδ‖ ≤ _
  rw [hardAssemblySchwartzCell_eq_scaled_actualMarkedWeightedSum Wj Vj c β B δ hδ hmodj Λ hΛ,
    norm_mul,Complex.norm_of_nonneg hΛ.le]
  calc
    _ ≤ Λ*(C*x/(Real.log x)^(A+k+1)) := mul_le_mul_of_nonneg_left hVal hΛ.le
    _ = C*x/(Real.log x)^(A+1) := by
      rw [show A+k+1 = k+(A+1) by omega, pow_add]
      dsimp only [Λ]
      field_simp [hlog.ne'] <;> ring
    _ ≤ Real.log x*x/(Real.log x)^(A+1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlogC (zero_le_one.trans hx))
        (pow_nonneg hlog.le _)
    _ = _ := by rw [pow_succ]; field_simp [hlog.ne'] <;> ring
end
section
theorem eventually_originalHardTypeIII_logSaving (hJoint : MovingData)
    {κ K₀ : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) (hK₀ : 1 ≤ K₀)
    (A a b k : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    ∀ (Y t d a₀ : ℝ) (hx : 1 ≤ x), x ≤ Y → Y ≤ 2*x →
      1/3 ≤ t → t ≤ 2/5 → d ≤ (2-4*t)/3-κ → a₀ ≤ t+κ/25 →
    ∀ (Q R : ℕ) (W : Finset (ℕ × ℕ)) (M : Finset ℕ)
      (c : ℕ × ℕ → ℂ) (α : ℕ → ℂ)
      (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3)),
      W.Nonempty → W ⊆ (Ioc Q (2*Q)) ×ˢ (Ico R (2*R)) →
      originalHardTypeIIILabelData x t d K₀ W →
      (∀ ij ∈ weak ∪ strict, ij.1 ≠ ij.2) →
      (∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ K₀*x^κ) →
      (∀ i, (hi i : ℝ) ≤ 4*x) →
      (∀ i, x^(1-2*a₀)/K₀ ≤ (lo i : ℝ)+1) →
      (∀ qu ∈ W, ∀ m ∈ M, ∀ n : ℕ, n ≠ 0 → m ∣ n →
        ‖c qu‖*‖α m‖ ≤ (C₀*(Real.log x)^k)*(n.divisors.card : ℝ)^a*
          ((qu.1*qu.2).divisors.card : ℝ)^b) →
      let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
      ‖hardAssemblyRoughRawSum x Y lo hi weak strict W M c α
        (fun n => (roughCoprimeWeight P n : ℂ))‖ ≤ C*x/(Real.log x)^A := by
  classical
  obtain ⟨hη,hη₁,_,_,_⟩ := hardTop_extractionSlacks hκ hκmax
  obtain ⟨J,δOrder,C,hC,hAssembly⟩ := eventually_hardAssemblyOriginalSiftedSum_of_singleCell hJoint
    (κ/1000) (1/8) (2/3) hη hη₁ (by norm_num) (by norm_num) A a b k hC₀
  have hCell := eventually_originalHardTypeIII_singleCell hJoint hκ hκmax hK₀
    (A+8*(J+1)) a b k δOrder hC₀
  have hMod := eventually_hardTop_originalModulusBounds hK₀ hκ.le
  have hLong := eventually_hardTop_extractedLong hK₀ hκ.le hκmax
  have hConst : ∀ᶠ x : ℝ in atTop, K₀ ≤ x^(1/9 : ℝ) :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1/9 by norm_num)).eventually_ge_atTop K₀
  refine ⟨C,hC,?_⟩
  filter_upwards [hAssembly,hCell,hMod,hLong,hConst] with x hAssemble hcell hmod hlong hconst
  intro Y t d a₀ hx hYlo hY ht ht' hd ha Q R W M c α lo hi weak strict hWne hWbox
    hlabels hOrder hm hHi hlo hCoeff
  obtain ⟨hQ,hR,hQR,_,_⟩ := hmod t d ht hd Q R W hWne hWbox
    (fun qu hq => ⟨(hlabels qu hq).1.pos,(hlabels qu hq).2.1,(hlabels qu hq).2.2.2.2.2⟩)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hM (m : ℕ) (hm₀ : m ∈ M) : 0 < m ∧ (m : ℝ) ≤ 4*x := by
    refine ⟨(hm m hm₀).1,(hm m hm₀).2.trans ?_⟩
    calc
      K₀*x^κ ≤ x^(1/9 : ℝ)*x^κ :=
        mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hx₀.le _)
      _ = x^(1/9+κ) := (Real.rpow_add hx₀ _ _).symm
      _ ≤ x^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _ = x := Real.rpow_one x
      _ ≤ _ := by linarith
  have hOuterLong := hlong t a₀ ht' ha lo hlo
  have hSingle := hcell Y t d a₀ hx hY ht ht' hd ha Q R W M c α
    (((Real.log x)^J)⁻¹) lo hi weak strict hWne hWbox hlabels hm hlo hCoeff
  exact hAssemble Y hx hYlo hY lo hi weak strict Q R W M c α hQ hR hQR
    hWbox hOrder hM hHi hOuterLong hCoeff hSingle
end
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardLogWeightReturn -/
section
noncomputable section
open Finset Filter
open scoped Classical Topology BigOperators
namespace H1Tail.TypeIII
private def hardAssemblyOriginalAxisCap (hi : Fin 3 → ℕ) (i : Fin 3) (u : ℕ) :
    Fin 3 → ℕ :=
  fun j => if j = i then min (hi i) u else hi j
private theorem originalAxisCap_le (hi : Fin 3 → ℕ) (i : Fin 3) (u : ℕ) (j : Fin 3) :
    hardAssemblyOriginalAxisCap hi i u j ≤ hi j := by
  by_cases h : j = i
  · subst j
    simp only [hardAssemblyOriginalAxisCap,if_true,if_pos rfl,min_le_left]
  · simp only [hardAssemblyOriginalAxisCap,if_neg h,le_rfl]
private def hardLogLongFactor (z : HardOriginalAtom) : Fin 3 → ℕ :=
  ![z.2.2.1,z.2.2.2.1,z.2.2.2.2]
private def hardLogDivisorFactor (z : HardOriginalAtom) : Fin 3 → ℕ :=
  ![z.2.1.2.1,z.2.1.2.2.1,z.2.1.2.2.2]
theorem hardAssemblyOriginalFreeFactor_eq_mul (z : HardOriginalAtom) (i : Fin 3) :
    hardAssemblyOriginalFreeFactors z i = hardLogDivisorFactor z i*hardLogLongFactor z i := by
  fin_cases i <;> rfl
private theorem hardLog_originalGate_cap
    (x Y : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (i : Fin 3) (u : ℕ) (z : HardOriginalAtom) :
    hardOriginalGate x Y lo (hardAssemblyOriginalAxisCap hi i u) weak strict z ↔
      hardOriginalGate x Y lo hi weak strict z ∧ hardAssemblyOriginalFreeFactors z i ≤ u := by
  let n := hardAssemblyOriginalFreeFactors z
  let S := originalTypeIIIHardShell x Y (hardOriginalProduct z.2.1 z.2.2) z.1.1
  let A := ∀ ij ∈ weak, n ij.1 ≤ n ij.2
  let B := ∀ ij ∈ strict, n ij.1 < n ij.2
  change (S ∧ (∀ j, lo j < n j ∧ n j ≤ hardAssemblyOriginalAxisCap hi i u j) ∧ A ∧ B) ↔
    (S ∧ (∀ j, lo j < n j ∧ n j ≤ hi j) ∧ A ∧ B) ∧ n i ≤ u
  constructor
  · rintro ⟨hS,hI,hA,hB⟩
    refine ⟨⟨hS,fun j => ⟨(hI j).1,(hI j).2.trans (originalAxisCap_le hi i u j)⟩,hA,hB⟩,?_⟩
    have he : n i ≤ min (hi i) u := by
      simpa only [hardAssemblyOriginalAxisCap,if_true,if_pos rfl] using (hI i).2
    exact he.trans (min_le_right _ _)
  · rintro ⟨⟨hS,hI,hA,hB⟩,hu⟩
    refine ⟨hS,fun j => ⟨(hI j).1,?_⟩,hA,hB⟩
    by_cases h : j = i
    · subst j
      simpa only [hardAssemblyOriginalAxisCap,if_true,if_pos rfl,le_min_iff] using And.intro (hI i).2 hu
    · simpa only [hardAssemblyOriginalAxisCap,if_neg h] using (hI j).2
private theorem mem_hardLog_originalDomain
    (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (baseLo hi : Fin 3 → ℕ) (z : HardOriginalAtom) :
    z ∈ hardOriginalDomain W V (Ioc (baseLo 0) (hi 0)) (Ioc (baseLo 1) (hi 1))
      (Ioc (baseLo 2) (hi 2)) ↔
      z.1 ∈ W ∧ z.2.1 ∈ V ∧ ∀ i, hardLogLongFactor z i ∈ Ioc (baseLo i) (hi i) := by
  simp only [hardOriginalDomain,mem_product]
  constructor
  · rintro ⟨hW,hV,h₀,h₁,h₂⟩
    refine ⟨hW,hV,?_⟩
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · rintro ⟨hW,hV,hAxes⟩
    exact ⟨hW,hV,hAxes 0,hAxes 1,hAxes 2⟩
private def hardLogGatedDomain
    (x Y : ℝ) (lo hi baseLo : Fin 3 → ℕ)
    (weak strict : Finset (Fin 3 × Fin 3)) (W : Finset (ℕ × ℕ))
    (V : Finset (ℕ × ℕ × ℕ × ℕ)) : Finset HardOriginalAtom :=
  (hardOriginalDomain W V (Ioc (baseLo 0) (hi 0)) (Ioc (baseLo 1) (hi 1))
    (Ioc (baseLo 2) (hi 2))).filter (hardOriginalGate x Y lo hi weak strict)
private theorem hardLogGatedDomain_cap_eq
    (x Y : ℝ) (lo hi baseLo : Fin 3 → ℕ)
    (weak strict : Finset (Fin 3 × Fin 3)) (W : Finset (ℕ × ℕ))
    (V : Finset (ℕ × ℕ × ℕ × ℕ)) (i : Fin 3) (u : ℕ)
    (hV : ∀ z : HardOriginalAtom, z.2.1 ∈ V →
      hardLogLongFactor z i ≤ hardAssemblyOriginalFreeFactors z i) :
    hardLogGatedDomain x Y lo (hardAssemblyOriginalAxisCap hi i u) baseLo weak strict W V =
      (hardLogGatedDomain x Y lo hi baseLo weak strict W V).filter
        (fun z => hardAssemblyOriginalFreeFactors z i ≤ u) := by
  ext z
  constructor
  · intro hz
    obtain ⟨hD,hGate⟩ := mem_filter.mp hz
    obtain ⟨hW,hV',hAxis⟩ := (mem_hardLog_originalDomain ..).mp hD
    obtain ⟨hG,hcut⟩ := (hardLog_originalGate_cap x Y lo hi weak strict i u z).mp hGate
    have hD' := (mem_hardLog_originalDomain W V baseLo hi z).mpr
      ⟨hW,hV',fun j => mem_Ioc.mpr ⟨(mem_Ioc.mp (hAxis j)).1,
        (mem_Ioc.mp (hAxis j)).2.trans (originalAxisCap_le hi i u j)⟩⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hD',hG⟩,hcut⟩
  · intro hz
    obtain ⟨hz',hcut⟩ := mem_filter.mp hz
    obtain ⟨hD,hG⟩ := mem_filter.mp hz'
    obtain ⟨hW,hV',hAxis⟩ := (mem_hardLog_originalDomain W V baseLo hi z).mp hD
    have hD' : z ∈ hardOriginalDomain W V
        (Ioc (baseLo 0) (hardAssemblyOriginalAxisCap hi i u 0))
        (Ioc (baseLo 1) (hardAssemblyOriginalAxisCap hi i u 1))
        (Ioc (baseLo 2) (hardAssemblyOriginalAxisCap hi i u 2)) := by
      apply (mem_hardLog_originalDomain W V baseLo (hardAssemblyOriginalAxisCap hi i u) z).mpr
      refine ⟨hW,hV',fun j => mem_Ioc.mpr ⟨(mem_Ioc.mp (hAxis j)).1,?_⟩⟩
      by_cases heq : j = i
      · subst j
        have hu := (hV z hV').trans hcut
        simpa only [hardAssemblyOriginalAxisCap,if_true,if_pos rfl,le_min_iff] using
          And.intro (mem_Ioc.mp (hAxis i)).2 hu
      · simpa only [hardAssemblyOriginalAxisCap,if_neg heq] using (mem_Ioc.mp (hAxis j)).2
    exact mem_filter.mpr ⟨hD',(hardLog_originalGate_cap x Y lo hi weak strict i u z).mpr ⟨hG,hcut⟩⟩
private theorem originalNatLog_monotone : Monotone (fun n : ℕ => Real.log (n : ℝ)) := by
  intro m n hmn
  by_cases hm : m = 0
  · subst m
    simpa only [Nat.cast_zero,Real.log_zero] using Real.log_natCast_nonneg n
  · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) (by exact_mod_cast hmn)
private def hardLogPrefix {ι : Type*} (T : Finset ι) (p : ι → ℕ) (F : ι → ℂ) (u : ℕ) : ℂ :=
  ∑ z ∈ T.filter (fun z => p z ≤ u), F z
private theorem hardLog_fiber_weighted {ι : Type*} (T : Finset ι) (p : ι → ℕ)
    (F : ι → ℂ) (W : ℕ → ℂ) {R Q : ℕ} (hT : ∀ z ∈ T, p z ∈ Ioc R Q) :
    (∑ z ∈ T, F z*W (p z)) =
      ∑ n ∈ Ioc R Q, (∑ z ∈ T.filter (fun z => p z = n), F z)*W n := by
  calc
    _ = ∑ z ∈ T, ∑ n ∈ Ioc R Q, if p z = n then F z*W n else 0 := by
      apply sum_congr rfl
      intro z hz
      simp [Finset.sum_ite_eq,hT z hz]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      rw [sum_mul,sum_filter]
private theorem hardLog_fiber_prefix {ι : Type*} (T : Finset ι) (p : ι → ℕ)
    (F : ι → ℂ) {R : ℕ} (hT : ∀ z ∈ T, R < p z) (u : ℕ) :
    (∑ n ∈ Ioc R u, ∑ z ∈ T.filter (fun z => p z = n), F z) = hardLogPrefix T p F u := by
  calc
    _ = ∑ n ∈ Ioc R u, ∑ z ∈ T, if p z = n then F z else 0 := by simp only [sum_filter]
    _ = ∑ z ∈ T, ∑ n ∈ Ioc R u, if p z = n then F z else 0 := sum_comm
    _ = _ := by
      rw [hardLogPrefix,sum_filter]
      apply sum_congr rfl
      intro z hz
      simp only [Finset.sum_ite_eq,mem_Ioc,hT z hz,true_and]
private theorem hardLog_step_variation {R Q : ℕ} (hRQ : R ≤ Q) :
    (∑ u ∈ Ico R Q, ‖(Real.log (u:ℝ) : ℂ)-(Real.log ((u+1:ℕ):ℝ) : ℂ)‖) =
      Real.log (Q:ℝ)-Real.log (R:ℝ) := by
  calc
    _ = ∑ u ∈ Ico R Q, (Real.log ((u+1:ℕ):ℝ)-Real.log (u:ℝ)) := by
      apply sum_congr rfl
      intro u hu
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (originalNatLog_monotone (Nat.le_succ u))),neg_sub]
    _ = _ := by
      induction Q, hRQ using Nat.le_induction with
      | base => simp
      | succ Q hRQ ih =>
        rw [sum_Ico_succ_top hRQ,ih]
        ring
private theorem hardLog_atom_norm_le {ι : Type*} (T : Finset ι) (p : ι → ℕ)
    (F : ι → ℂ) {R Q : ℕ} (hRQ : R ≤ Q) (hT : ∀ z ∈ T, p z ∈ Ioc R Q)
    {B : ℝ} (hB : 0 ≤ B) (hPrefix : ∀ u ∈ Icc R Q, ‖hardLogPrefix T p F u‖ ≤ B) :
    ‖∑ z ∈ T, F z*(Real.log (p z : ℝ) : ℂ)‖ ≤ 2*B*Real.log (Q:ℝ) := by
  rw [hardLog_fiber_weighted T p F (fun n => (Real.log (n:ℝ) : ℂ)) hT]
  have hh := complex_box_abel_norm_le hRQ
    (fun n => ∑ z ∈ T.filter (fun z => p z = n),F z) (fun n => (Real.log (n:ℝ) : ℂ)) B hB
    (fun u hu => by
      rw [hardLog_fiber_prefix T p F (fun z hz => (mem_Ioc.mp (hT z hz)).1) u]
      exact hPrefix u hu)
  rw [Complex.norm_of_nonneg (Real.log_natCast_nonneg Q),hardLog_step_variation hRQ] at hh
  refine hh.trans ?_
  have hR := Real.log_natCast_nonneg R
  nlinarith only [mul_nonneg hB hR]
private theorem hardLogOriginalFactor_mem_Ioc
    {x Y : ℝ} {lo hi baseLo : Fin 3 → ℕ}
    {weak strict : Finset (Fin 3 × Fin 3)} {W : Finset (ℕ × ℕ)}
    {V : Finset (ℕ × ℕ × ℕ × ℕ)} {z : HardOriginalAtom}
    (hz : z ∈ hardLogGatedDomain x Y lo hi baseLo weak strict W V) (i : Fin 3) :
    hardAssemblyOriginalFreeFactors z i ∈ Ioc (lo i) (hi i) :=
  mem_Ioc.mpr ((mem_filter.mp hz).2.2.1 i)
private theorem hardLog_rawShort_divisor (M : Finset ℕ) (z : HardOriginalAtom)
    (hz : z.2.1 ∈ M.image (fun m => (m,1,1,1))) (i : Fin 3) :
    hardLogDivisorFactor z i = 1 := by
  obtain ⟨qr,v,k⟩ := z
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
  fin_cases i <;> rfl
private def hardAssemblyRoughRawLogSum
    (x Y : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (i : Fin 3) (W : Finset (ℕ × ℕ)) (M : Finset ℕ) (c : ℕ × ℕ → ℂ)
    (α : ℕ → ℂ) (f : ℕ → ℂ) : ℂ :=
  let V := M.image (fun m => (m,1,1,1))
  let T := hardLogGatedDomain x Y lo hi lo weak strict W V
  ∑ z ∈ T, hardOriginalAtomWeight c (fun v => α v.1) f f f z *
    (Real.log (hardAssemblyOriginalFreeFactors z i : ℝ) : ℂ)
private theorem hardLog_raw_prefix
    (x Y : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (i : Fin 3) (W : Finset (ℕ × ℕ)) (M : Finset ℕ) (c : ℕ × ℕ → ℂ)
    (α : ℕ → ℂ) (f : ℕ → ℂ) (u : ℕ) :
    hardLogPrefix (hardLogGatedDomain x Y lo hi lo weak strict W (M.image (fun m => (m,1,1,1))))
        (fun z => hardAssemblyOriginalFreeFactors z i)
        (hardOriginalAtomWeight c (fun v => α v.1) f f f) u =
      hardAssemblyRoughRawSum x Y lo (hardAssemblyOriginalAxisCap hi i u) weak strict W M c α f := by
  let V := M.image (fun m => (m,1,1,1))
  have hV (z : HardOriginalAtom) (hz : z.2.1 ∈ V) :
      hardLogLongFactor z i ≤ hardAssemblyOriginalFreeFactors z i := by
    rw [hardAssemblyOriginalFreeFactor_eq_mul,hardLog_rawShort_divisor M z hz i,one_mul]
  let F := hardOriginalAtomWeight c (fun v => α v.1) f f f
  change (∑ z ∈ (hardLogGatedDomain x Y lo hi lo weak strict W V).filter
      (fun z => hardAssemblyOriginalFreeFactors z i ≤ u), F z) =
    ∑ z ∈ hardLogGatedDomain x Y lo (hardAssemblyOriginalAxisCap hi i u) lo weak strict W V, F z
  rw [hardLogGatedDomain_cap_eq x Y lo hi lo weak strict W V i u hV]
theorem hardAssemblyRoughRawLogSum_norm_le_of_prefix
    (x Y : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (i : Fin 3) (W : Finset (ℕ × ℕ)) (M : Finset ℕ) (c : ℕ × ℕ → ℂ)
    (α : ℕ → ℂ) (f : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hPrefix : ∀ u ∈ Icc (lo i) (hi i), ‖hardAssemblyRoughRawSum x Y lo
      (hardAssemblyOriginalAxisCap hi i u) weak strict W M c α f‖ ≤ B) :
    ‖hardAssemblyRoughRawLogSum x Y lo hi weak strict i W M c α f‖ ≤
      2*B*Real.log (hi i : ℝ) := by
  let T := hardLogGatedDomain x Y lo hi lo weak strict W (M.image (fun m => (m,1,1,1)))
  let F := hardOriginalAtomWeight c (fun v => α v.1) f f f
  change ‖∑ z ∈ T, F z*(Real.log (hardAssemblyOriginalFreeFactors z i : ℝ) : ℂ)‖ ≤ _
  by_cases h : lo i ≤ hi i
  · apply hardLog_atom_norm_le T (fun z => hardAssemblyOriginalFreeFactors z i) F h
      (fun z hz => hardLogOriginalFactor_mem_Ioc hz i) hB
    intro u hu
    rw [hardLog_raw_prefix x Y lo hi weak strict i W M c α f u]
    exact hPrefix u hu
  · have hzero : (∑ z ∈ T, F z*(Real.log (hardAssemblyOriginalFreeFactors z i : ℝ) : ℂ)) = 0 := by
      apply sum_eq_zero
      intro z hz
      obtain ⟨hl,hh⟩ := mem_Ioc.mp (hardLogOriginalFactor_mem_Ioc hz i)
      exact (h (hl.le.trans hh)).elim
    rw [hzero,norm_zero]
    have hh := Real.log_natCast_nonneg (hi i)
    positivity
private def hardAssemblySingleCellBoundAtCap (η x Y : ℝ) (hx : 1 ≤ x) (A J δOrder : ℕ)
    (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (W : Finset (ℕ × ℕ)) (M : Finset ℕ) (c : ℕ × ℕ → ℂ) (α : ℕ → ℂ) : Prop :=
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let D := ⌊x^η⌋₊
  let h := ((Real.log x)^J)⁻¹
  let V := hardAssemblyMöbiusShorts M P D
  let L := hardAssemblyExtractedAxes lo hi D
  let β := hardAssemblyMöbiusShortWeight α
  let T := hardOriginalDomain W V (L 0) (L 1) (L 2)
  let G := hardOriginalGate x Y lo hi weak strict
  let Cset := hardCompleteCells T (hardOriginalCellIndex h) G
  let δ : Fin 3 → ℝ := fun _ => hardSchwartzLogWidth δOrder x
  let hδ : ∀ j, 0 < δ j := fun _ => (hardSchwartzLogWidth_spec δOrder hx).1
  ∀ t ∈ Cset, ∀ B : HardAssemblyAxisData (hardAssemblyCellAxes h L t),
    (∀ j, ((lo j/D : ℕ) : ℝ)+1 ≤ B.N j) →
    ‖hardAssemblySchwartzCell (hardOriginalCellPairs h W t)
      (hardOriginalCellShorts h V t) c β B δ hδ‖ ≤
      x/(Real.log x)^(A+8*(J+1))
private theorem hardLog_upperBound {n : ℕ} {x : ℝ}
    (hx : 1 ≤ x) (hlog : 1 ≤ Real.log x) (hn : (n : ℝ) ≤ 4*x) :
    Real.log (n : ℝ) ≤ (1+Real.log (4 : ℝ))*Real.log x := by
  have hlog4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  by_cases hn₀ : n = 0
  · rw [hn₀,Nat.cast_zero,Real.log_zero]
    exact mul_nonneg (by linarith) (zero_le_one.trans hlog)
  have hd : Real.log (n : ℝ) ≤ Real.log (4*x) :=
    Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)) hn
  rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hx).ne'] at hd
  have he := mul_le_mul_of_nonneg_left hlog hlog4
  nlinarith only [hd,he]
section
theorem eventually_hardAssemblyOriginalSiftedLogSum_of_singleCell (hJoint : MovingData)
    (η ν θ : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1) (hν : 0 < ν) (hθ : θ < 1)
    (A a b k : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ J δOrder : ℕ, ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∀ (Y : ℝ) (hx : 1 ≤ x), x ≤ Y → Y ≤ 2*x →
      ∀ (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
        (i : Fin 3) (Q R : ℕ) (W : Finset (ℕ × ℕ)) (M : Finset ℕ)
        (c : ℕ × ℕ → ℂ) (α : ℕ → ℂ),
      let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
      let D := ⌊x^η⌋₊
      0 < Q → 0 < R → ((Q*R : ℕ) : ℝ) ≤ x^θ →
      W ⊆ (Ioc Q (2*Q)) ×ˢ (Ico R (2*R)) →
      (∀ ij ∈ weak ∪ strict, ij.1 ≠ ij.2) →
      (∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ 4*x) →
      (∀ j, (hi j : ℝ) ≤ 4*x) →
      (∀ j, x^ν ≤ ((lo j/D : ℕ) : ℝ)+1) →
      (∀ qr ∈ W, ∀ m ∈ M, ∀ n : ℕ, n ≠ 0 → m ∣ n →
        ‖c qr‖*‖α m‖ ≤ (C₀*(Real.log x)^k)*((n.divisors.card : ℝ)^a)*
          ((qr.1*qr.2).divisors.card : ℝ)^b) →
      (∀ u ∈ Icc (lo i) (hi i), hardAssemblySingleCellBoundAtCap η x Y hx (A+1) J δOrder
        lo (hardAssemblyOriginalAxisCap hi i u) weak strict W M c α) →
      ‖hardAssemblyRoughRawLogSum x Y lo hi weak strict i W M c α
        (fun n => (roughCoprimeWeight P n : ℂ))‖ ≤ C*x/(Real.log x)^A := by
  obtain ⟨J,δOrder,B,hB,hMain⟩ := eventually_hardAssemblyOriginalSiftedSum_of_singleCell hJoint
    η ν θ hη hη₁ hν hθ (A+1) a b k hC₀
  let C := 2*B*(1+Real.log (4 : ℝ))
  have hC : 0 < C := by
    have h4 : 0 < 1+Real.log (4 : ℝ) := by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
    exact mul_pos (mul_pos (by norm_num) hB) h4
  refine ⟨J,δOrder,C,hC,?_⟩
  filter_upwards [hMain,Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)]
    with x hMainX hlog Y hx hYlo hY lo hi weak strict i Q R W M c α
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let D := ⌊x^η⌋₊
  let f (n : ℕ) : ℂ := (roughCoprimeWeight P n : ℂ)
  let L := Real.log x
  dsimp only
  intro hQ hR hQR hW hOrd hM hHi hLong hCoeff hSingle
  have hL : 0 < L := zero_lt_one.trans_le hlog
  have hPrefix (u : ℕ) (hu : u ∈ Icc (lo i) (hi i)) :
      ‖hardAssemblyRoughRawSum x Y lo (hardAssemblyOriginalAxisCap hi i u)
        weak strict W M c α f‖ ≤ B*x/L^(A+1) := by
    have hCap (j : Fin 3) : (hardAssemblyOriginalAxisCap hi i u j : ℝ) ≤ 4*x :=
      (by exact_mod_cast originalAxisCap_le hi i u j :
        (hardAssemblyOriginalAxisCap hi i u j : ℝ) ≤ (hi j : ℝ)).trans (hHi j)
    exact hMainX Y hx hYlo hY lo (hardAssemblyOriginalAxisCap hi i u) weak strict Q R W M c α
      hQ hR hQR hW hOrd hM hCap hLong hCoeff (hSingle u hu)
  have hLoss := hardAssemblyRoughRawLogSum_norm_le_of_prefix x Y lo hi weak strict i W M c α f
    (show 0 ≤ B*x/L^(A+1) by positivity) hPrefix
  change ‖hardAssemblyRoughRawLogSum x Y lo hi weak strict i W M c α f‖ ≤ C*x/L^A
  calc
    _ ≤ 2*(B*x/L^(A+1))*Real.log (hi i : ℝ) := hLoss
    _ ≤ 2*(B*x/L^(A+1))*((1+Real.log (4 : ℝ))*L) :=
      mul_le_mul_of_nonneg_left (hardLog_upperBound hx hlog (hHi i)) (by positivity)
    _ = _ := by
      rw [pow_succ]
      dsimp only [C]
      field_simp [hL.ne'] <;> ring
end
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBAdapter -/
section
noncomputable section
open Finset Filter
open scoped Classical Topology BigOperators
namespace H1Tail.TypeIII
private structure HardHBOriginalLogBox (Tag Short : Type*) where
  lo : Fin 3 → ℕ
  hi : Fin 3 → ℕ
  weak : Finset (Fin 3 × Fin 3)
  strict : Finset (Fin 3 × Fin 3)
  logAxis : Fin 3
  tags : Finset Tag
  mark : Tag → ℕ
  extra : Tag → ℕ
  sieve : Tag → ℕ
  sieveWeight : Tag → ℂ
  shorts : Finset Short
  shortProduct : Short → ℕ
  shortWeight : Short → ℂ
variable {Tag Short : Type*}
private def HardHBOriginalLogBox.modulusPair (B : HardHBOriginalLogBox Tag Short) (t : Tag) :
    ℕ × ℕ :=
  (B.mark t, B.extra t * B.sieve t)
private def HardHBOriginalLogBox.tailTags (B : HardHBOriginalLogBox Tag Short) (x : ℝ) :
    Finset Tag :=
  B.tags.filter (fun t => B.mark t ∈ H1Tail.tailPrimeBand x)
private def HardHBOriginalLogBox.modulusPairs (B : HardHBOriginalLogBox Tag Short) (x : ℝ) :
    Finset (ℕ × ℕ) :=
  (B.tailTags x).image B.modulusPair
private def HardHBOriginalLogBox.modulusCoefficient (B : HardHBOriginalLogBox Tag Short) (x : ℝ)
    (qr : ℕ × ℕ) : ℂ :=
  ∑ t ∈ (B.tailTags x).filter (fun t => B.modulusPair t = qr), B.sieveWeight t
private def HardHBOriginalLogBox.shortProducts (B : HardHBOriginalLogBox Tag Short) : Finset ℕ :=
  B.shorts.image B.shortProduct
private def HardHBOriginalLogBox.shortCoefficient (B : HardHBOriginalLogBox Tag Short) (P m : ℕ) : ℂ :=
  ∑ t ∈ B.shorts.filter (fun t => B.shortProduct t = m),
    B.shortWeight t * (roughCoprimeWeight P (B.shortProduct t) : ℂ)
private theorem hardHBLog_residue_negTwo_iff (w n : ℕ) :
    (n : ZMod w) = -2 ↔ w ∣ n+2 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    calc
      (n : ZMod w) = ((n : ZMod w)+2)-2 := by ring
      _ = _ := by rw [h,zero_sub]
private def hardHBOriginalMarkedLogKernel
    (x Y : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (i : Fin 3) (qr : ℕ × ℕ) (m : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ k ∈ Ioc (lo 0) (hi 0) ×ˢ (Ioc (lo 1) (hi 1) ×ˢ Ioc (lo 2) (hi 2)),
    if hardOriginalGate x Y lo hi weak strict (qr,(m,1,1,1),k) then
      let n := m * (k.1*k.2.1*k.2.2)
      let w := qr.1 * qr.2
      let ki := (![k.1,k.2.1,k.2.2] : Fin 3 → ℕ) i
      (f k.1 * f k.2.1 * f k.2.2) *
        ((if w ∣ n+2 then (1 : ℂ) else 0) -
         (if n.Coprime w then (w.totient : ℂ)⁻¹ else 0)) *
        (Real.log (ki : ℝ) : ℂ)
    else 0
private def hardHBOriginalMarkedLogSum (x Y : ℝ) (B : HardHBOriginalLogBox Tag Short)
    (P : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ t ∈ B.tailTags x, B.sieveWeight t *
    ∑ a ∈ B.shorts, (B.shortWeight a * (roughCoprimeWeight P (B.shortProduct a) : ℂ)) *
      hardHBOriginalMarkedLogKernel x Y B.lo B.hi B.weak B.strict B.logAxis
        (B.modulusPair t) (B.shortProduct a) f
private theorem hardHBLog_regroup {ι σ : Type*} [DecidableEq σ]
    (T : Finset ι) (p : ι → σ) (c : ι → ℂ) (F : σ → ℂ) :
    (∑ a ∈ T, c a * F (p a)) =
      ∑ b ∈ T.image p, (∑ a ∈ T.filter (fun a => p a = b), c a) * F b := by
  calc
    _ = ∑ a ∈ T, ∑ b ∈ T.image p, if p a = b then c a * F b else 0 := by
      apply sum_congr rfl
      intro a ha
      simp [Finset.sum_ite_eq,mem_image_of_mem p ha]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      rw [sum_mul,sum_filter]
private theorem hardHBLog_raw_eq_kernel
    (x Y : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (i : Fin 3) (W : Finset (ℕ × ℕ)) (M : Finset ℕ)
    (c : ℕ × ℕ → ℂ) (α f : ℕ → ℂ) :
    hardAssemblyRoughRawLogSum x Y lo hi weak strict i W M c α f =
      ∑ qr ∈ W, ∑ m ∈ M, (c qr * α m) *
        hardHBOriginalMarkedLogKernel x Y lo hi weak strict i qr m f := by
  classical
  let V := M.image (fun m => (m,1,1,1))
  let L := Ioc (lo 0) (hi 0) ×ˢ (Ioc (lo 1) (hi 1) ×ˢ Ioc (lo 2) (hi 2))
  change (∑ z ∈ (W ×ˢ (V ×ˢ L)).filter (hardOriginalGate x Y lo hi weak strict),
    hardOriginalAtomWeight c (fun v => α v.1) f f f z *
      (Real.log (hardAssemblyOriginalFreeFactors z i : ℝ) : ℂ)) = _
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro qr hqr
  rw [sum_product]
  change (∑ v ∈ M.image (fun m => (m,1,1,1)), ∑ k ∈ L,
    (if hardOriginalGate x Y lo hi weak strict (qr,v,k) then
      hardOriginalAtomWeight c (fun v => α v.1) f f f (qr,v,k) *
        (Real.log (hardAssemblyOriginalFreeFactors (qr,v,k) i : ℝ) : ℂ)
      else 0)) = _
  rw [sum_image]
  · apply sum_congr rfl
    intro m hm
    unfold hardHBOriginalMarkedLogKernel
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    by_cases hg : hardOriginalGate x Y lo hi weak strict (qr,(m,1,1,1),k)
    · have hp : hardOriginalProduct (m,1,1,1) k = m*(k.1*k.2.1*k.2.2) := by
        simp [hardOriginalProduct,roughShortTupleProduct]
      have hk' : hardAssemblyOriginalFreeFactors (qr,(m,1,1,1),k) i =
          (![k.1,k.2.1,k.2.2] : Fin 3 → ℕ) i := by
        rw [hardAssemblyOriginalFreeFactor_eq_mul]
        fin_cases i <;> simp [hardLogDivisorFactor,hardLogLongFactor]
      simp only [if_pos hg, hardOriginalAtomWeight, hp, hk', hardHBLog_residue_negTwo_iff]
      ring
    · simp only [if_neg hg,mul_zero]
  · intro k₁ hk₁ k₂ hk₂ h
    exact congrArg Prod.fst h
theorem hardHBOriginalMarkedLogSum_eq_rawLogSum
    (x Y : ℝ) (B : HardHBOriginalLogBox Tag Short) (P : ℕ) (f : ℕ → ℂ) :
    hardHBOriginalMarkedLogSum x Y B P f =
      hardAssemblyRoughRawLogSum x Y B.lo B.hi B.weak B.strict B.logAxis
        (B.modulusPairs x) B.shortProducts (B.modulusCoefficient x) (B.shortCoefficient P) f := by
  let K := fun qr m =>
    hardHBOriginalMarkedLogKernel x Y B.lo B.hi B.weak B.strict B.logAxis qr m f
  let w := fun a => B.shortWeight a * (roughCoprimeWeight P (B.shortProduct a) : ℂ)
  rw [hardHBLog_raw_eq_kernel]
  change
    (∑ t ∈ B.tailTags x, B.sieveWeight t *
      ∑ a ∈ B.shorts, w a * K (B.modulusPair t) (B.shortProduct a)) =
    ∑ qr ∈ B.modulusPairs x, ∑ m ∈ B.shortProducts,
      (B.modulusCoefficient x qr * B.shortCoefficient P m) * K qr m
  rw [hardHBLog_regroup (B.tailTags x) B.modulusPair B.sieveWeight
    (fun qr => ∑ a ∈ B.shorts, w a * K qr (B.shortProduct a))]
  refine sum_congr (by ext qr; simp only [HardHBOriginalLogBox.modulusPairs, mem_image]) ?_
  intro qr hqr
  rw [hardHBLog_regroup B.shorts B.shortProduct w (K qr), mul_sum]
  refine sum_congr (by ext m; simp only [HardHBOriginalLogBox.shortProducts, mem_image]) ?_
  intro m hm
  simp only [w,HardHBOriginalLogBox.modulusCoefficient,HardHBOriginalLogBox.shortCoefficient,
    mul_assoc]
private def hardHBOriginalLogUniformCells (η x Y : ℝ) (hx : 1 ≤ x) (A J δOrder : ℕ)
    (B : HardHBOriginalLogBox Tag Short) : Prop :=
  ∀ hi' : Fin 3 → ℕ, (∀ i, hi' i ≤ B.hi i) →
    hardAssemblySingleCellBoundAtCap η x Y hx (A+1) J δOrder B.lo hi' B.weak B.strict
      (B.modulusPairs x) B.shortProducts (B.modulusCoefficient x)
      (B.shortCoefficient (roughSiftingPrimeProduct (roughSiftingThreshold x)))
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBLabelReturn -/
section
noncomputable section
open Finset
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators
namespace H1Tail.TypeIII
variable {Tag Short Family : Type*}
private def hardHBCofactorDyadicIndex (s : ℕ) : ℕ := Nat.log 2 s
theorem hardHBCofactorDyadicIndex_mem {s : ℕ} (hs : 0 < s) :
    s ∈ Ico (2^hardHBCofactorDyadicIndex s) (2*2^hardHBCofactorDyadicIndex s) := by
  apply mem_Ico.mpr
  refine ⟨Nat.pow_log_le_self 2 hs.ne',?_⟩
  rw [← pow_succ']
  exact Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) s
private def HardHBOriginalLogBox.cofactorBox (B : HardHBOriginalLogBox Tag Short) (j : ℕ) :
    HardHBOriginalLogBox Tag Short :=
  { B with tags := B.tags.filter (fun t => hardHBCofactorDyadicIndex (B.modulusPair t).2 = j) }
@[simp] theorem HardHBOriginalLogBox.cofactorBox_modulusPair
    (B : HardHBOriginalLogBox Tag Short) (j : ℕ) (t : Tag) :
    (B.cofactorBox j).modulusPair t = B.modulusPair t := rfl
theorem HardHBOriginalLogBox.cofactorBox_tailTags (B : HardHBOriginalLogBox Tag Short)
    (x : ℝ) (j : ℕ) :
    (B.cofactorBox j).tailTags x =
      (B.tailTags x).filter (fun t => hardHBCofactorDyadicIndex (B.modulusPair t).2 = j) := by
  ext t
  change t ∈ (B.tags.filter (fun v => hardHBCofactorDyadicIndex (B.modulusPair v).2 = j)).filter
      (fun v => B.mark v ∈ H1Tail.tailPrimeBand x) ↔
    t ∈ (B.tags.filter (fun v => B.mark v ∈ H1Tail.tailPrimeBand x)).filter
      (fun v => hardHBCofactorDyadicIndex (B.modulusPair v).2 = j)
  simp only [mem_filter]
  tauto
theorem HardHBOriginalLogBox.cofactorBox_modulusPairs (B : HardHBOriginalLogBox Tag Short)
    (x : ℝ) (j : ℕ) :
    (B.cofactorBox j).modulusPairs x =
      (B.modulusPairs x).filter (fun qr => hardHBCofactorDyadicIndex qr.2 = j) := by
  ext qr
  simp only [HardHBOriginalLogBox.modulusPairs,cofactorBox_tailTags,
    cofactorBox_modulusPair,mem_filter,mem_image]
  constructor
  · rintro ⟨t,⟨ht,hj⟩,rfl⟩
    exact ⟨⟨t,ht,rfl⟩,hj⟩
  · rintro ⟨⟨t,ht,hqr⟩,hj⟩
    exact ⟨t,⟨ht,by simpa only [hqr] using hj⟩,hqr⟩
theorem HardHBOriginalLogBox.cofactorBox_modulusCoefficient
    (B : HardHBOriginalLogBox Tag Short) (x : ℝ) (j : ℕ) (qr : ℕ × ℕ) :
    (B.cofactorBox j).modulusCoefficient x qr =
      if hardHBCofactorDyadicIndex qr.2 = j then B.modulusCoefficient x qr else 0 := by
  classical
  have hF : ((B.cofactorBox j).tailTags x).filter
        (fun t => (B.cofactorBox j).modulusPair t = qr) =
      ((B.tailTags x).filter (fun t => B.modulusPair t = qr)).filter
        (fun _ => hardHBCofactorDyadicIndex qr.2 = j) := by
    ext t
    simp only [cofactorBox_tailTags,cofactorBox_modulusPair,mem_filter]
    constructor
    · rintro ⟨⟨ht,hj⟩,hqr⟩
      exact ⟨⟨ht,hqr⟩,by simpa only [hqr] using hj⟩
    · rintro ⟨⟨ht,hqr⟩,hj⟩
      exact ⟨⟨ht,by simpa only [hqr] using hj⟩,hqr⟩
  unfold HardHBOriginalLogBox.modulusCoefficient
  rw [hF]
  by_cases hj : hardHBCofactorDyadicIndex qr.2 = j
  · simp [hj,HardHBOriginalLogBox.cofactorBox]
  · simp [hj]
theorem HardHBOriginalLogBox.cofactorBox_modulusPairs_subset
    (B : HardHBOriginalLogBox Tag Short) {x : ℝ} {Q j : ℕ}
    (hSupport : ∀ qr ∈ B.modulusPairs x, qr.1 ∈ Ioc Q (2*Q) ∧ 0 < qr.2) :
    (B.cofactorBox j).modulusPairs x ⊆ (Ioc Q (2*Q)) ×ˢ (Ico (2^j) (2*2^j)) := by
  intro qr hqr
  rw [cofactorBox_modulusPairs] at hqr
  obtain ⟨hqr,hj⟩ := mem_filter.mp hqr
  obtain ⟨hQ,hs⟩ := hSupport qr hqr
  exact mem_product.mpr ⟨hQ,by simpa only [hj] using hardHBCofactorDyadicIndex_mem hs⟩
end H1Tail.TypeIII
end
end
/- H1BTypeIIIOriginalHardLogTypeIII -/
section
noncomputable section
open Finset Filter
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators
namespace H1Tail.TypeIII
variable {Tag Short : Type*}
private structure OriginalHardHBLogGeometry (x a₀ κ K₀ : ℝ)
    (B : HardHBOriginalLogBox Tag Short) : Prop where
  order : ∀ ij ∈ B.weak ∪ B.strict, ij.1 ≠ ij.2
  short : ∀ m ∈ B.shortProducts, 0 < m ∧ (m : ℝ) ≤ K₀*x^κ
  upper : ∀ i, (B.hi i : ℝ) ≤ 4*x
  lower : ∀ i, x^(1-2*a₀)/K₀ ≤ (B.lo i : ℝ)+1
theorem OriginalHardHBLogGeometry.cofactorBox
    {x a₀ κ K₀ : ℝ} {B : HardHBOriginalLogBox Tag Short}
    (G : OriginalHardHBLogGeometry x a₀ κ K₀ B) (j : ℕ) :
    OriginalHardHBLogGeometry x a₀ κ K₀ (B.cofactorBox j) :=
  ⟨G.order,G.short,G.upper,G.lower⟩
section
theorem eventually_originalHardTypeIII_singleCellBoundAtCap (hJoint : MovingData)
    {κ K₀ : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) (hK₀ : 1 ≤ K₀)
    (A a b k J δOrder : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (Y t d a₀ : ℝ) (hx : 1 ≤ x), Y ≤ 2*x →
        1/3 ≤ t → t ≤ 2/5 → d ≤ (2-4*t)/3-κ → a₀ ≤ t+κ/25 →
      ∀ (Q R : ℕ) (W : Finset (ℕ × ℕ)) (M : Finset ℕ) (c : ℕ × ℕ → ℂ) (α : ℕ → ℂ)
        (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3)),
        W ⊆ (Ioc Q (2*Q)) ×ˢ (Ico R (2*R)) →
        originalHardTypeIIILabelData x t d K₀ W →
        (∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ K₀*x^κ) →
        (∀ i, x^(1-2*a₀)/K₀ ≤ (lo i : ℝ)+1) →
        (∀ qu ∈ W, ∀ m ∈ M, ∀ n : ℕ, n ≠ 0 → m ∣ n →
          ‖c qu‖*‖α m‖ ≤ (C₀*(Real.log x)^k)*(n.divisors.card : ℝ)^a*
            ((qu.1*qu.2).divisors.card : ℝ)^b) →
        hardAssemblySingleCellBoundAtCap (κ/1000) x Y hx A J δOrder lo hi weak strict W M c α := by
  have hSingle := eventually_originalHardTypeIII_singleCell hJoint hκ hκmax hK₀
    (A+8*(J+1)) a b k δOrder hC₀
  filter_upwards [hSingle] with x hSingleX
  intro Y t d a₀ hx hY ht ht' hd ha Q R W M c α lo hi weak strict hW hLabels hM hlo hCoeff
  by_cases hn : W.Nonempty
  · exact hSingleX Y t d a₀ hx hY ht ht' hd ha Q R W M c α ((Real.log x)^J)⁻¹
      lo hi weak strict hn hW hLabels hM hlo hCoeff
  · have hW₀ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [hardAssemblySingleCellBoundAtCap,hardCompleteCells,hardOriginalDomain,hW₀]
end
section
theorem eventually_originalHardTypeIII_logUniformCells (hJoint : MovingData)
    {κ K₀ : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) (hK₀ : 1 ≤ K₀)
    (A a b k J δOrder : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (Y t d a₀ : ℝ) (hx : 1 ≤ x), Y ≤ 2*x →
        1/3 ≤ t → t ≤ 2/5 → d ≤ (2-4*t)/3-κ → a₀ ≤ t+κ/25 →
      ∀ (B : HardHBOriginalLogBox Tag Short) (Q R : ℕ),
        B.modulusPairs x ⊆ (Ioc Q (2*Q)) ×ˢ (Ico R (2*R)) →
        originalHardTypeIIILabelData x t d K₀ (B.modulusPairs x) →
        (∀ m ∈ B.shortProducts, 0 < m ∧ (m : ℝ) ≤ K₀*x^κ) →
        (∀ i, x^(1-2*a₀)/K₀ ≤ (B.lo i : ℝ)+1) →
        (∀ qu ∈ B.modulusPairs x, ∀ m ∈ B.shortProducts, ∀ n : ℕ, n ≠ 0 → m ∣ n →
          ‖B.modulusCoefficient x qu‖ *
            ‖B.shortCoefficient (roughSiftingPrimeProduct (roughSiftingThreshold x)) m‖ ≤
              (C₀*(Real.log x)^k)*(n.divisors.card : ℝ)^a*
                ((qu.1*qu.2).divisors.card : ℝ)^b) →
        hardHBOriginalLogUniformCells (κ/1000) x Y hx A J δOrder B := by
  have hSingle := eventually_originalHardTypeIII_singleCellBoundAtCap hJoint hκ hκmax hK₀
    (A+1) a b k J δOrder hC₀
  filter_upwards [hSingle] with x hSingleX
  intro Y t d a₀ hx hY ht ht' hd ha B Q R hW hLabels hM hlo hCoeff hi' hhi'
  exact hSingleX Y t d a₀ hx hY ht ht' hd ha Q R (B.modulusPairs x) B.shortProducts
    (B.modulusCoefficient x) (B.shortCoefficient (roughSiftingPrimeProduct (roughSiftingThreshold x)))
    B.lo hi' B.weak B.strict hW hLabels hM hlo hCoeff
end
private theorem hardHBOriginalMarkedLogSum_pairs_empty (x Y : ℝ)
    (B : HardHBOriginalLogBox Tag Short) (P : ℕ) (f : ℕ → ℂ)
    (hW : B.modulusPairs x = ∅) : hardHBOriginalMarkedLogSum x Y B P f = 0 := by
  have hT : B.tailTags x = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨t,ht⟩
    have he : B.modulusPair t ∈ B.modulusPairs x := mem_image_of_mem _ ht
    simpa [hW] using he
  simp [hardHBOriginalMarkedLogSum,hT]
private theorem hardHBLog_axisCap_le (hi : Fin 3 → ℕ) (i : Fin 3) (u : ℕ) :
    ∀ j, hardAssemblyOriginalAxisCap hi i u j ≤ hi j := by
  intro j
  by_cases h : j = i
  · subst j
    simp [hardAssemblyOriginalAxisCap]
  · simp [hardAssemblyOriginalAxisCap,h]
section
theorem eventually_hardHBOriginalMarkedLog_logSaving (hJoint : MovingData)
    {κ K₀ : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) (hK₀ : 1 ≤ K₀)
    (A a b k : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∀ (Y t d a₀ : ℝ) (hx : 1 ≤ x), x ≤ Y → Y ≤ 2*x →
        1/3 ≤ t → t ≤ 2/5 → d ≤ (2-4*t)/3-κ → a₀ ≤ t+κ/25 →
      ∀ (B : HardHBOriginalLogBox Tag Short) (Q R : ℕ),
      let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
      B.modulusPairs x ⊆ (Ioc Q (2*Q)) ×ˢ (Ico R (2*R)) →
      originalHardTypeIIILabelData x t d K₀ (B.modulusPairs x) →
      OriginalHardHBLogGeometry x a₀ κ K₀ B →
      (∀ qr ∈ B.modulusPairs x, ∀ m ∈ B.shortProducts, ∀ n : ℕ, n ≠ 0 → m ∣ n →
        ‖B.modulusCoefficient x qr‖*‖B.shortCoefficient P m‖ ≤
          (C₀*(Real.log x)^k)*(n.divisors.card : ℝ)^a*((qr.1*qr.2).divisors.card : ℝ)^b) →
      ‖hardHBOriginalMarkedLogSum x Y B P (fun n => (roughCoprimeWeight P n : ℂ))‖ ≤
        C*x/(Real.log x)^A := by
  obtain ⟨hη,hη₁,_,_,_⟩ := hardTop_extractionSlacks hκ hκmax
  obtain ⟨J,δOrder,C,hC,hOuter⟩ := eventually_hardAssemblyOriginalSiftedLogSum_of_singleCell hJoint
    (κ/1000) (1/8) (2/3) hη hη₁ (by norm_num) (by norm_num) A a b k hC₀
  have hCell := eventually_originalHardTypeIII_logUniformCells hJoint (Tag := Tag) (Short := Short)
    hκ hκmax hK₀ A a b k J δOrder hC₀
  have hMod := eventually_hardTop_originalModulusBounds hK₀ hκ.le
  have hLong := eventually_hardTop_extractedLong hK₀ hκ.le hκmax
  refine ⟨C,hC,?_⟩
  filter_upwards [hOuter,hCell,hMod,hLong,eventually_ge_atTop (K₀^(2 : ℝ))]
    with x hOuterX hCellX hModX hLongX hxK
  intro Y t d a₀ hx hYlo hY ht ht' hd ha B Q R
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let W := B.modulusPairs x
  dsimp only
  intro hW hLabels G hCoeff
  by_cases hWne : W.Nonempty
  · have hx₀ : 0 < x := zero_lt_one.trans_le hx
    have hK₀₀ : 0 ≤ K₀ := zero_le_one.trans hK₀
    have hAbsorb := Real.rpow_le_rpow (Real.rpow_nonneg hK₀₀ _) hxK
      (by norm_num : (0 : ℝ) ≤ 1/2)
    rw [← Real.rpow_mul hK₀₀,show (2 : ℝ)*(1/2) = 1 by norm_num,Real.rpow_one] at hAbsorb
    have hMscale : K₀*x^κ ≤ x := calc
      _ ≤ x^(1/2 : ℝ)*x^κ := mul_le_mul_of_nonneg_right hAbsorb (Real.rpow_nonneg hx₀.le _)
      _ = x^(1/2+κ) := (Real.rpow_add hx₀ _ _).symm
      _ ≤ x^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _ = x := Real.rpow_one _
    have hM (m : ℕ) (hm : m ∈ B.shortProducts) : 0 < m ∧ (m : ℝ) ≤ 4*x :=
      ⟨(G.short m hm).1,((G.short m hm).2.trans hMscale).trans (by linarith)⟩
    obtain ⟨hQ,hR,hQR,_,_⟩ := hModX t d ht hd Q R W hWne hW
      (fun qr hqr => ⟨(hLabels qr hqr).1.pos,(hLabels qr hqr).2.1,
        (hLabels qr hqr).2.2.2.2.2⟩)
    have hCaps := hCellX Y t d a₀ hx hY ht ht' hd ha B Q R hW hLabels G.short G.lower hCoeff
    rw [hardHBOriginalMarkedLogSum_eq_rawLogSum]
    exact hOuterX Y hx hYlo hY B.lo B.hi B.weak B.strict B.logAxis Q R W B.shortProducts
      (B.modulusCoefficient x) (B.shortCoefficient P) hQ hR hQR hW G.order hM G.upper
      (hLongX t a₀ ht' ha B.lo G.lower) hCoeff
      (fun u _ => hCaps _ (hardHBLog_axisCap_le B.hi B.logAxis u))
  · have hW₀ : B.modulusPairs x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hWne
    rw [hardHBOriginalMarkedLogSum_pairs_empty _ _ _ _ _ hW₀,norm_zero]
    exact div_nonneg (mul_nonneg hC.le (zero_le_one.trans hx)) (pow_nonneg (Real.log_nonneg hx) _)
end
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBPrimeWeightAudit -/
section
noncomputable section
open Finset Filter
open MathlibNt.SieveTheory.LiLiuPrereqWF
open BombieriVinogradov.WeightedBombieriVinogradov BombieriVinogradov.PrimeCountingConversion
open scoped Classical Topology BigOperators
namespace H1Tail.TypeIII
private def hardHBPrimeDiscrepancy (w n : ℕ) : ℝ :=
  (if w ∣ n+2 then 1 else 0) - (if n.Coprime w then (w.totient : ℝ)⁻¹ else 0)
theorem hardHBPrimeDiscrepancy_eq_negTwo (w n : ℕ) :
    hardHBPrimeDiscrepancy w n =
      (if (n : ZMod w) = -2 then 1 else 0) -
        (if n.Coprime w then (w.totient : ℝ)⁻¹ else 0) := by
  have h : (n : ZMod w) = -2 ↔ w ∣ n+2 :=
    eq_comm.trans (H1Transfer.bfiResidue_iff_dvd w n)
  simp only [hardHBPrimeDiscrepancy,h]
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBShortLogReturn -/
section
noncomputable section
open Finset Filter
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators ArithmeticFunction ArithmeticFunction.Moebius
namespace H1Tail.TypeIII
variable {Tag Short : Type*}
private def hardHBOriginalMarkedNoLongLogKernel
    (x Y : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (qr : ℕ × ℕ) (m : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ k ∈ Ioc (lo 0) (hi 0) ×ˢ (Ioc (lo 1) (hi 1) ×ˢ Ioc (lo 2) (hi 2)),
    if hardOriginalGate x Y lo hi weak strict (qr,(m,1,1,1),k) then
      (f k.1*f k.2.1*f k.2.2) *
        (hardHBPrimeDiscrepancy (qr.1*qr.2) (m*(k.1*k.2.1*k.2.2)) : ℂ)
    else 0
private def hardHBOriginalMarkedNoLongLogSum (x Y : ℝ) (B : HardHBOriginalLogBox Tag Short)
    (P : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ t ∈ B.tailTags x, B.sieveWeight t *
    ∑ s ∈ B.shorts, (B.shortWeight s * (roughCoprimeWeight P (B.shortProduct s) : ℂ)) *
      hardHBOriginalMarkedNoLongLogKernel x Y B.lo B.hi B.weak B.strict
        (B.modulusPair t) (B.shortProduct s) f
private theorem hardHBShortLog_sum_fibres {ι σ : Type*}
    (T : Finset ι) (p : ι → σ) (c : ι → ℂ) (F : σ → ℂ) :
    (∑ a ∈ T, c a * F (p a)) =
      ∑ b ∈ T.image p, (∑ a ∈ T.filter (fun a => p a = b), c a) * F b := by
  classical
  calc
    _ = ∑ a ∈ T, ∑ b ∈ T.image p, if p a = b then c a * F b else 0 := by
      apply sum_congr rfl
      intro a ha
      simp [Finset.sum_ite_eq,mem_image_of_mem p ha]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      rw [sum_mul,sum_filter]
private theorem hardHBNoLongLogRaw_eq_kernel
    (x Y : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (W : Finset (ℕ × ℕ)) (M : Finset ℕ) (c : ℕ × ℕ → ℂ) (α f : ℕ → ℂ) :
    hardAssemblyRoughRawSum x Y lo hi weak strict W M c α f =
      ∑ qr ∈ W, ∑ m ∈ M, (c qr*α m) *
        hardHBOriginalMarkedNoLongLogKernel x Y lo hi weak strict qr m f := by
  classical
  let V := M.image (fun m => (m,1,1,1))
  let L := Ioc (lo 0) (hi 0) ×ˢ (Ioc (lo 1) (hi 1) ×ˢ Ioc (lo 2) (hi 2))
  change (∑ z ∈ (W ×ˢ (V ×ˢ L)).filter (hardOriginalGate x Y lo hi weak strict),
    hardOriginalAtomWeight c (fun v => α v.1) f f f z) = _
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro qr hqr
  rw [sum_product]
  change (∑ v ∈ M.image (fun m => (m,1,1,1)), ∑ k ∈ L,
    (if hardOriginalGate x Y lo hi weak strict (qr,v,k) then
      hardOriginalAtomWeight c (fun v => α v.1) f f f (qr,v,k) else 0)) = _
  rw [sum_image]
  · apply sum_congr rfl
    intro m hm
    unfold hardHBOriginalMarkedNoLongLogKernel
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    by_cases hg : hardOriginalGate x Y lo hi weak strict (qr,(m,1,1,1),k)
    · have hp : hardOriginalProduct (m,1,1,1) k = m*(k.1*k.2.1*k.2.2) := by
        simp [hardOriginalProduct,roughShortTupleProduct]
      simp only [if_pos hg,hardOriginalAtomWeight,hp,hardHBPrimeDiscrepancy_eq_negTwo]
      split_ifs <;> push_cast <;> ring
    · simp only [if_neg hg,mul_zero]
  · intro m hm m' hm' he
    exact congrArg Prod.fst he
theorem hardHBOriginalMarkedNoLongLogSum_eq_rawSum
    (x Y : ℝ) (B : HardHBOriginalLogBox Tag Short) (P : ℕ) (f : ℕ → ℂ) :
    hardHBOriginalMarkedNoLongLogSum x Y B P f =
      hardAssemblyRoughRawSum x Y B.lo B.hi B.weak B.strict
        (B.modulusPairs x) B.shortProducts (B.modulusCoefficient x) (B.shortCoefficient P) f := by
  let K (qr : ℕ × ℕ) (m : ℕ) := hardHBOriginalMarkedNoLongLogKernel x Y B.lo B.hi B.weak B.strict qr m f
  let w := fun s => B.shortWeight s * (roughCoprimeWeight P (B.shortProduct s) : ℂ)
  rw [hardHBNoLongLogRaw_eq_kernel]
  change
    (∑ t ∈ B.tailTags x, B.sieveWeight t *
      ∑ s ∈ B.shorts, w s * K (B.modulusPair t) (B.shortProduct s)) =
    ∑ qr ∈ B.modulusPairs x, ∑ m ∈ B.shortProducts,
      (B.modulusCoefficient x qr*B.shortCoefficient P m)*K qr m
  rw [hardHBShortLog_sum_fibres (B.tailTags x) B.modulusPair B.sieveWeight
    (fun qr => ∑ s ∈ B.shorts, w s * K qr (B.shortProduct s))]
  simp only [HardHBOriginalLogBox.modulusPairs, HardHBOriginalLogBox.shortProducts]
  refine sum_congr (by ext qr; simp only [mem_image]) ?_
  intro qr _
  rw [hardHBShortLog_sum_fibres B.shorts B.shortProduct w (K qr),mul_sum]
  refine sum_congr (by ext m; simp only [mem_image]) ?_
  intro m _
  refine Eq.trans ?_ (mul_assoc (B.modulusCoefficient x qr) (B.shortCoefficient P m) (K qr m)).symm
  refine congrArg₂ (fun u v : ℂ => u * (v * K qr m)) ?_ ?_
  ·
    unfold HardHBOriginalLogBox.modulusCoefficient
    exact sum_congr (by ext a; simp only [mem_filter]) (fun _ _ => rfl)
  ·
    unfold HardHBOriginalLogBox.shortCoefficient
    exact sum_congr (by ext a; simp only [mem_filter]) (fun _ _ => rfl)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBMovingAxisBoundary -/
section
noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
private theorem card_positive_integer_band (S : Finset ℕ) {c H : ℝ}
    (hc : 0 ≤ c) (hH : 0 ≤ H) (hS : ∀ n ∈ S, 0 < n ∧ |(n : ℝ)-c| ≤ H) :
    (S.card : ℝ) ≤ 2*H+2 := by
  let a := ⌊c-H-1⌋₊
  let b := ⌊c+H⌋₊
  have hSub : S ⊆ Ioc a b := by
    intro n hn
    obtain ⟨hn₀,he⟩ := hS n hn
    obtain ⟨hl,hu⟩ := abs_le.mp he
    refine mem_Ioc.mpr ⟨?_,Nat.le_floor (by linarith)⟩
    by_cases h : 0 ≤ c-H-1
    · have he : (a : ℝ) < (n : ℝ) := (Nat.floor_le h).trans_lt (by linarith)
      exact_mod_cast he
    · have he : a = 0 := Nat.floor_of_nonpos (le_of_not_ge h)
      simpa only [he] using hn₀
  have hAB : a ≤ b := Nat.floor_mono (by linarith)
  have ha : c-H-1 < (a : ℝ)+1 := Nat.lt_floor_add_one _
  have hb : (b : ℝ) ≤ c+H := Nat.floor_le (add_nonneg hc hH)
  calc
    _ ≤ ((Ioc a b).card : ℝ) := by exact_mod_cast card_le_card hSub
    _ = (b : ℝ)-(a : ℝ) := by rw [Nat.card_Ioc,Nat.cast_sub hAB]
    _ ≤ _ := by linarith
private def hardHBMovingAxisFiber (N v : ℕ) (c H : ℝ) : Finset ℕ :=
  (Ioc 0 N).filter (fun n => v ∣ n ∧ |(n : ℝ)-c| ≤ H)
private theorem hardHBMovingAxisFiber_card (N : ℕ) {v : ℕ} (hv : 0 < v)
    {c H : ℝ} (hc : 0 ≤ c) (hH : 0 ≤ H) :
    ((hardHBMovingAxisFiber N v c H).card : ℝ) ≤ 2*H*(v : ℝ)⁻¹+2 := by
  let T := hardHBMovingAxisFiber N v c H
  let U := T.image (fun n => n/v)
  have hV : (0 : ℝ) < v := by exact_mod_cast hv
  have hMem (n : ℕ) (hn : n ∈ T) : 0 < n ∧ v ∣ n ∧ |(n : ℝ)-c| ≤ H := by
    obtain ⟨hI,hD,hBand⟩ := mem_filter.mp hn
    exact ⟨(mem_Ioc.mp hI).1,hD,hBand⟩
  have hCard : U.card = T.card := card_image_iff.mpr (by
    intro a ha b hb he
    have h := congrArg (fun j : ℕ => j*v) he
    simpa only [Nat.div_mul_cancel (hMem a ha).2.1,Nat.div_mul_cancel (hMem b hb).2.1] using h)
  have hShape (a : ℕ) (ha : a ∈ U) : 0 < a ∧ |(a : ℝ)-c/(v : ℝ)| ≤ H/(v : ℝ) := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    obtain ⟨hn₀,hDiv,hBand⟩ := hMem n hn
    have hMul := Nat.div_mul_cancel hDiv
    have hPos : 0 < n/v := Nat.pos_of_ne_zero (fun he =>
      hn₀.ne' (by simpa only [he,zero_mul] using hMul.symm))
    have hEq : ((n/v : ℕ) : ℝ) = (n : ℝ)/(v : ℝ) := by
      apply (eq_div_iff hV.ne').mpr
      exact_mod_cast hMul
    refine ⟨hPos,?_⟩
    rw [hEq,← sub_div,abs_div,abs_of_pos hV]
    exact div_le_div_of_nonneg_right hBand hV.le
  have h := card_positive_integer_band U (div_nonneg hc hV.le) (div_nonneg hH hV.le) hShape
  rw [hCard] at h
  simpa only [T,div_eq_mul_inv,mul_assoc] using h
private def hardHBMovingAxisBadProducts (N V : ℕ) (c : ℕ → ℝ) (H : ℝ) : Finset ℕ :=
  (Icc 1 V).biUnion (fun v => hardHBMovingAxisFiber N v (c v) H)
theorem hardHBMovingAxisBadProducts_mem {N V n : ℕ} {c : ℕ → ℝ} {H : ℝ} :
    n ∈ hardHBMovingAxisBadProducts N V c H ↔
      n ∈ Ioc 0 N ∧ ∃ v ∈ Icc 1 V, v ∣ n ∧ |(n : ℝ)-c v| ≤ H := by
  constructor
  · intro h
    obtain ⟨v,hv,hn⟩ := mem_biUnion.mp h
    exact ⟨(mem_filter.mp hn).1,v,hv,(mem_filter.mp hn).2⟩
  · rintro ⟨hn,v,hv,hDiv,hBand⟩
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hn,hDiv,hBand⟩⟩
theorem hardHBMovingAxisBadProducts_card (N V : ℕ) (c : ℕ → ℝ) {H : ℝ}
    (hc : ∀ v ∈ Icc 1 V, 0 ≤ c v) (hH : 0 ≤ H) :
    ((hardHBMovingAxisBadProducts N V c H).card : ℝ) ≤
      2*H*(1+Real.log (V : ℝ))+2*(V : ℝ) := by
  have hHarm : (∑ v ∈ Icc 1 V, (v : ℝ)⁻¹) ≤ 1+Real.log (V : ℝ) := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      harmonic_le_one_add_log V
  calc
    _ ≤ ∑ v ∈ Icc 1 V, ((hardHBMovingAxisFiber N v (c v) H).card : ℝ) := by
      exact_mod_cast (card_biUnion_le :
        (hardHBMovingAxisBadProducts N V c H).card ≤
          ∑ v ∈ Icc 1 V, (hardHBMovingAxisFiber N v (c v) H).card)
    _ ≤ ∑ v ∈ Icc 1 V, (2*H*(v : ℝ)⁻¹+2) :=
      sum_le_sum (fun v hv => hardHBMovingAxisFiber_card N
        (Nat.succ_le_iff.mp (mem_Icc.mp hv).1) (hc v hv) hH)
    _ = 2*H*(∑ v ∈ Icc 1 V, (v : ℝ)⁻¹)+2*(V : ℝ) := by
      rw [sum_add_distrib,← mul_sum]
      simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_comm (V : ℝ) (2 : ℝ)]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hHarm
      (mul_nonneg (by norm_num) hH)) le_rfl
theorem hardHBMovingAxis_inverse_band {x R α : ℝ} {n v : ℕ}
    (hx : 1 ≤ x) (hn : (n : ℝ) ≤ 2*x) (hR : 1 ≤ R) (hR' : R ≤ 2)
    (hα : 1/5 ≤ α) (hα' : α ≤ 2/5)
    (hl : (n : ℝ)^α ≤ R*(v : ℝ)) (hu : (v : ℝ) ≤ R*(n : ℝ)^α) :
    (v : ℝ) ≤ 4*x^(2/5 : ℝ) ∧
      |(n : ℝ)-(v : ℝ)^(1/α : ℝ)| ≤ 62*(R-1)*x := by
  have hα₀ : 0 < α := by linarith
  have hβ : 0 ≤ 1/α := by positivity
  have hβ' : 1/α ≤ 5 := (div_le_iff₀ hα₀).mpr (by linarith)
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hv₀ : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hInv : ((n : ℝ)^α)^(1/α : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_mul hn₀,show α*(1/α) = 1 by field_simp [hα₀.ne'],Real.rpow_one]
  have hRpow : R^(1/α : ℝ) ≤ R^5 :=
    (Real.rpow_le_rpow_of_exponent_le hR hβ').trans_eq (Real.rpow_natCast R 5)
  let c := (v : ℝ)^(1/α : ℝ)
  have hc : 0 ≤ c := Real.rpow_nonneg hv₀ _
  have hC : c ≤ R^5*(n : ℝ) := calc
    _ ≤ (R*(n : ℝ)^α)^(1/α : ℝ) := Real.rpow_le_rpow hv₀ hu hβ
    _ = R^(1/α : ℝ)*(n : ℝ) := by rw [Real.mul_rpow hR₀ (Real.rpow_nonneg hn₀ _),hInv]
    _ ≤ _ := mul_le_mul_of_nonneg_right hRpow hn₀
  have hN : (n : ℝ) ≤ R^5*c := calc
    _ = ((n : ℝ)^α)^(1/α : ℝ) := hInv.symm
    _ ≤ (R*(v : ℝ))^(1/α : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hn₀ _) hl hβ
    _ = R^(1/α : ℝ)*c := Real.mul_rpow hR₀ hv₀
    _ ≤ _ := mul_le_mul_of_nonneg_right hRpow hc
  have hRdiff : R^5-1 ≤ 31*(R-1) := by
    have h2 : R^2 ≤ (2 : ℝ)^2 := pow_le_pow_left₀ hR₀ hR' _
    have h3 : R^3 ≤ (2 : ℝ)^3 := pow_le_pow_left₀ hR₀ hR' _
    have h4 : R^4 ≤ (2 : ℝ)^4 := pow_le_pow_left₀ hR₀ hR' _
    norm_num at h2 h3 h4
    calc
      _ = (R-1)*(1+R+R^2+R^3+R^4) := by ring
      _ ≤ (R-1)*31 := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hR)
      _ = _ := mul_comm _ _
  have hRdiff₀ : 0 ≤ R^5-1 := sub_nonneg.mpr (by
    simpa only [one_pow] using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hR 5)
  have hSmall : (R^5-1)*(n : ℝ) ≤ 62*(R-1)*x := by
    calc
      _ ≤ (31*(R-1))*(2*x) := mul_le_mul hRdiff hn hn₀
        (mul_nonneg (by norm_num) (sub_nonneg.mpr hR))
      _ = _ := by ring
  constructor
  · have hTwo : (2 : ℝ)^α ≤ 2 := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (show α ≤ 1 by linarith))
    calc
      _ ≤ R*(n : ℝ)^α := hu
      _ ≤ 2*(2*x)^α :=
        mul_le_mul hR' (Real.rpow_le_rpow hn₀ hn hα₀.le) (Real.rpow_nonneg hn₀ _) (by norm_num)
      _ = 2*(2^α*x^α) := by rw [Real.mul_rpow (by norm_num) hx₀]
      _ ≤ 2*(2*x^α) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hx₀ _))
          (by norm_num)
      _ = 4*x^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hα') (by norm_num)
  · change |(n : ℝ)-c| ≤ 62*(R-1)*x
    apply abs_le.mpr
    constructor
    · nlinarith only [hSmall,hC]
    · by_cases h : c ≤ (n : ℝ)
      · have h' := (mul_le_mul_of_nonneg_left h hRdiff₀).trans hSmall
        nlinarith only [h',hN]
      · have hWidth : 0 ≤ 62*(R-1)*x := by positivity
        linarith only [lt_of_not_ge h,hWidth]
private theorem hardHB_ratioBand_of_changed_strict {R a a' b b' : ℝ}
    (hR : 1 ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha₁ : a ≤ R*a') (ha₂ : a' ≤ R*a) (hb₁ : b ≤ R*b') (hb₂ : b' ≤ R*b)
    (hChange : ¬(a < b ↔ a' < b')) :
    a ≤ R^2*b ∧ b ≤ R^2*a := by
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hR₂ : (1 : ℝ) ≤ R^2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hR 2
  by_cases h : a < b
  · have h' : b' ≤ a' := le_of_not_gt (fun h' => hChange (iff_of_true h h'))
    refine ⟨h.le.trans (le_mul_of_one_le_left hb hR₂),?_⟩
    calc
      _ ≤ R*b' := hb₁
      _ ≤ R*a' := mul_le_mul_of_nonneg_left h' hR₀
      _ ≤ R*(R*a) := mul_le_mul_of_nonneg_left ha₂ hR₀
      _ = _ := by ring
  · have h' : a' < b' := by
      by_contra! hh
      exact hChange (iff_of_false h (not_lt_of_ge hh))
    refine ⟨?_,(le_of_not_gt h).trans (le_mul_of_one_le_left ha hR₂)⟩
    calc
      _ ≤ R*a' := ha₁
      _ ≤ R*b' := mul_le_mul_of_nonneg_left h'.le hR₀
      _ ≤ R*(R*b) := mul_le_mul_of_nonneg_left hb₂ hR₀
      _ = _ := by ring
private theorem hardHB_power_comparable {R n n' α : ℝ} (hR : 1 ≤ R) (hn : 0 ≤ n) (hn' : 0 ≤ n')
    (hα : 0 ≤ α) (hα' : α ≤ 1) (h : n ≤ R*n') :
    n^α ≤ R*n'^α := calc
  _ ≤ (R*n')^α := Real.rpow_le_rpow hn h hα
  _ = R^α*n'^α := Real.mul_rpow (zero_le_one.trans hR) hn'
  _ ≤ _ := mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le hR hα').trans_eq (Real.rpow_one R))
    (Real.rpow_nonneg hn' _)
theorem hardHBMovingAxis_changed_mem_ratioBand {R n n' v v' α : ℝ}
    (hR : 1 ≤ R) (hn : 0 ≤ n) (hn' : 0 ≤ n') (hv : 0 ≤ v)
    (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hn₁ : n ≤ R*n') (hn₂ : n' ≤ R*n) (hv₁ : v ≤ R*v') (hv₂ : v' ≤ R*v)
    (hChange : ¬(n^α < v ↔ n'^α < v') ∨ ¬(v < n^α ↔ v' < n'^α)) :
    n^α ≤ R^2*v ∧ v ≤ R^2*n^α := by
  have h₁ := hardHB_power_comparable hR hn hn' hα hα' hn₁
  have h₂ := hardHB_power_comparable hR hn' hn hα hα' hn₂
  have ha := Real.rpow_nonneg hn α
  rcases hChange with h | h
  · exact hardHB_ratioBand_of_changed_strict hR ha hv h₁ h₂ hv₁ hv₂ h
  · exact (hardHB_ratioBand_of_changed_strict hR hv ha hv₁ hv₂ h₁ h₂ h).symm
theorem eventually_hardHBMovingAxis_products_logSaving (A : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ (R α : ℝ) (E : Finset ℕ),
      1 ≤ R → R ≤ 2 → R-1 ≤ ((Real.log x)^(A+1))⁻¹ →
      1/5 ≤ α → α ≤ 2/5 →
      (∀ n ∈ E, n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊ ∧ ∃ v : ℕ, v ∣ n ∧
        (n : ℝ)^α ≤ R*(v : ℝ) ∧ (v : ℝ) ≤ R*(n : ℝ)^α) →
      (E.card : ℝ) ≤ 628*x/(Real.log x)^A := by
  obtain ⟨W,hW,hPow⟩ := powerSaving_absorbs_logLoss
    (by norm_num : (0 : ℝ) < 3/5) (A+1) 0
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop W] with x hx hlog hlogW
  intro R α E hR hR' hMesh hα hα' hBad
  let L := Real.log x
  let H := 62*x/L^(A+1)
  let V := ⌊4*x^(2/5 : ℝ)⌋₊
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hL : 0 < L := zero_lt_one.trans_le hlog
  have hH : 0 ≤ H := div_nonneg (mul_nonneg (by norm_num) hx₀.le) (pow_nonneg hL.le _)
  have hV : (V : ℝ) ≤ 4*x^(2/5 : ℝ) := Nat.floor_le (by positivity)
  have hV₀ : 1 ≤ V := Nat.le_floor (calc
    _ ≤ 4*(1 : ℝ) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_rpow hx (by norm_num)) (by norm_num))
  have hLogV : 1+Real.log (V : ℝ) ≤ 5*L := by
    have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hV₀)) hV
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx₀ _).ne',Real.log_rpow hx₀] at h
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (4 : ℝ))
    dsimp only [L]
    linarith only [h,h4,hlog]
  have hScale : x^(2/5 : ℝ) ≤ x/L^A := by
    have hInitial : x^(2/5 : ℝ) ≤ W*x/(1+L)^(A+1) := by
      simpa only [L,show (1 : ℝ)-3/5 = 2/5 by norm_num,pow_zero,mul_one] using hPow (x := x) hx
    refine hInitial.trans ?_
    have hPos : 0 < 1+L := by linarith
    apply (div_le_div_iff₀ (pow_pos hPos _) (pow_pos hL _)).mpr
    have hW' : W ≤ 1+L := by dsimp only [L]; linarith
    have hLogPow : L^A ≤ (1+L)^A := pow_le_pow_left₀ hL.le (by linarith) _
    calc
      W*x*L^A = x*(W*L^A) := by ring
      _ ≤ x*((1+L)*(1+L)^A) := mul_le_mul_of_nonneg_left
        (mul_le_mul hW' hLogPow (pow_nonneg hL.le _) hPos.le) hx₀.le
      _ = _ := by rw [pow_succ]; ring
  have hSub : E ⊆ hardHBMovingAxisBadProducts ⌊2*x⌋₊ V (fun v => (v : ℝ)^(1/α : ℝ)) H := by
    intro n hn
    obtain ⟨hnI,v,hDiv,hLo,hHi⟩ := hBad n hn
    have hn₀ : 0 < n := (Nat.zero_le _).trans_lt (mem_Ioc.mp hnI).1
    have hn₂ : (n : ℝ) ≤ 2*x :=
      (Nat.cast_le.mpr (mem_Ioc.mp hnI).2).trans (Nat.floor_le (by positivity))
    obtain ⟨hUpper,hBand⟩ := hardHBMovingAxis_inverse_band hx hn₂ hR hR' hα hα' hLo hHi
    have hWidth : 62*(R-1)*x ≤ H := by
      calc
        _ = (62*x)*(R-1) := by ring
        _ ≤ (62*x)*(L^(A+1))⁻¹ := mul_le_mul_of_nonneg_left hMesh (by positivity)
        _ = _ := by simp only [H, div_eq_mul_inv]
    exact hardHBMovingAxisBadProducts_mem.mpr ⟨mem_Ioc.mpr ⟨hn₀,(mem_Ioc.mp hnI).2⟩,
      v,mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hDiv hn₀,Nat.le_floor hUpper⟩,hDiv,hBand.trans hWidth⟩
  have hMass := hardHBMovingAxisBadProducts_card ⌊2*x⌋₊ V
    (fun v => (v : ℝ)^(1/α : ℝ))
    (fun v _ => Real.rpow_nonneg (Nat.cast_nonneg v) _) hH
  change (E.card : ℝ) ≤ 628*x/L^A
  calc
    _ ≤ ((hardHBMovingAxisBadProducts ⌊2*x⌋₊ V (fun v => (v : ℝ)^(1/α : ℝ)) H).card : ℝ) := by
      exact_mod_cast card_le_card hSub
    _ ≤ 2*H*(1+Real.log (V : ℝ))+2*(V : ℝ) := hMass
    _ ≤ 2*H*(5*L)+2*(4*x^(2/5 : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hLogV (by positivity))
        (mul_le_mul_of_nonneg_left hV (by norm_num))
    _ ≤ 2*H*(5*L)+2*(4*(x/L^A)) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hScale (by norm_num : (0 : ℝ) ≤ 4)) (by norm_num : (0 : ℝ) ≤ 2))
    _ = _ := by
      dsimp only [H]
      rw [pow_succ]
      field_simp [hL.ne'] <;> ring
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBMovingAxisReturn -/
section
noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
private def hardHBMovingAxisGate (a : ℝ) (z : HardOriginalAtom) : Prop :=
  ∀ i : Fin 3,
    (hardAssemblyAtomProduct z : ℝ)^(1-2*a) < (hardAssemblyOriginalFreeFactors z i : ℝ) ∧
    ((z.2.1.1*hardAssemblyOriginalFreeFactors z i : ℕ) : ℝ) < (hardAssemblyAtomProduct z : ℝ)^a
theorem hardHBMovingAxis_atomProduct (z : HardOriginalAtom) :
    hardAssemblyAtomProduct z = z.2.1.1 *
      (hardAssemblyOriginalFreeFactors z 0*hardAssemblyOriginalFreeFactors z 1*
        hardAssemblyOriginalFreeFactors z 2) := by
  simp [hardAssemblyAtomProduct,hardOriginalProduct,roughShortTupleProduct,
    hardAssemblyOriginalFreeFactors] <;> ac_rfl
theorem hardHBMovingAxis_short_mul_dvd (z : HardOriginalAtom) (i : Fin 3) :
    z.2.1.1*hardAssemblyOriginalFreeFactors z i ∣ hardAssemblyAtomProduct z := by
  rw [hardHBMovingAxis_atomProduct]
  fin_cases i
  · refine ⟨hardAssemblyOriginalFreeFactors z 1*hardAssemblyOriginalFreeFactors z 2,?_⟩
    change _ = (z.2.1.1*hardAssemblyOriginalFreeFactors z 0) *
      (hardAssemblyOriginalFreeFactors z 1*hardAssemblyOriginalFreeFactors z 2)
    ac_rfl
  · refine ⟨hardAssemblyOriginalFreeFactors z 0*hardAssemblyOriginalFreeFactors z 2,?_⟩
    change _ = (z.2.1.1*hardAssemblyOriginalFreeFactors z 1) *
      (hardAssemblyOriginalFreeFactors z 0*hardAssemblyOriginalFreeFactors z 2)
    ac_rfl
  · refine ⟨hardAssemblyOriginalFreeFactors z 0*hardAssemblyOriginalFreeFactors z 1,?_⟩
    change _ = (z.2.1.1*hardAssemblyOriginalFreeFactors z 2) *
      (hardAssemblyOriginalFreeFactors z 0*hardAssemblyOriginalFreeFactors z 1)
    ac_rfl
theorem hardHBMovingAxis_free_dvd (z : HardOriginalAtom) (i : Fin 3) :
    hardAssemblyOriginalFreeFactors z i ∣ hardAssemblyAtomProduct z :=
  (dvd_mul_left _ _).trans (hardHBMovingAxis_short_mul_dvd z i)
private def hardHBAxisWithin (R : ℝ) (n n' : ℕ) : Prop :=
  (n : ℝ) ≤ R*(n' : ℝ) ∧ (n' : ℝ) ≤ R*(n : ℝ)
private theorem hardHBAxisWithin_mul {R R' : ℝ} {a b a' b' : ℕ}
    (hR : 0 ≤ R) (hR' : 0 ≤ R') (ha : hardHBAxisWithin R a a') (hb : hardHBAxisWithin R' b b') :
    hardHBAxisWithin (R*R') (a*b) (a'*b') := by
  constructor
  · push_cast
    calc
      _ ≤ (R*(a' : ℝ))*(R'*(b' : ℝ)) :=
        mul_le_mul ha.1 hb.1 (Nat.cast_nonneg _) (mul_nonneg hR (Nat.cast_nonneg _))
      _ = _ := by ring
  · push_cast
    calc
      _ ≤ (R*(a : ℝ))*(R'*(b : ℝ)) :=
        mul_le_mul ha.2 hb.2 (Nat.cast_nonneg _) (mul_nonneg hR (Nat.cast_nonneg _))
      _ = _ := by ring
private theorem hardHBAxisWithin_mono {R R' : ℝ} {a b : ℕ}
    (h : hardHBAxisWithin R a b) (hRR' : R ≤ R') :
    hardHBAxisWithin R' a b :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hRR' (Nat.cast_nonneg _)),
    h.2.trans (mul_le_mul_of_nonneg_right hRR' (Nat.cast_nonneg _))⟩
private def hardHBMovingAxisCoords (z : HardOriginalAtom) : Fin 7 → ℕ :=
  ![z.2.1.1,z.2.1.2.1,z.2.1.2.2.1,z.2.1.2.2.2,z.2.2.1,z.2.2.2.1,z.2.2.2.2]
private def hardHBMovingAxisCellCoords (t : HardOriginalCell) : Fin 7 → ℕ :=
  ![t.2.1.1,t.2.1.2.1,t.2.1.2.2.1,t.2.1.2.2.2,t.2.2.1,t.2.2.2.1,t.2.2.2.2]
private theorem hardHBMovingAxis_cell_comparable {h : ℝ} (hh : 0 < h)
    {z z' : HardOriginalAtom} (hz : ∀ n ∈ hardOriginalRefinedCoordinates z, 0 < n)
    (hz' : ∀ n ∈ hardOriginalRefinedCoordinates z', 0 < n)
    (he : hardOriginalCellIndex h z' = hardOriginalCellIndex h z) :
    let R := (1+h)^7
    hardHBAxisWithin R (hardAssemblyAtomProduct z) (hardAssemblyAtomProduct z') ∧
    ∀ i : Fin 3,
      hardHBAxisWithin R (hardAssemblyOriginalFreeFactors z i) (hardAssemblyOriginalFreeFactors z' i) ∧
      hardHBAxisWithin R (z.2.1.1*hardAssemblyOriginalFreeFactors z i) (z'.2.1.1*hardAssemblyOriginalFreeFactors z' i) := by
  let s := 1+h
  have hs : 1 ≤ s := by dsimp [s]; linarith
  have hs₀ := zero_le_one.trans hs
  have hIndex (w : HardOriginalAtom) (i : Fin 7) :
      originalLogCellIndex h (hardHBMovingAxisCoords w i) =
        hardHBMovingAxisCellCoords (hardOriginalCellIndex h w) i := by
    fin_cases i <;> rfl
  have hMem (w : HardOriginalAtom) (i : Fin 7) :
      hardHBMovingAxisCoords w i ∈ hardOriginalRefinedCoordinates w := by
    fin_cases i <;> simp [hardHBMovingAxisCoords,hardOriginalRefinedCoordinates]
  have hEach (i : Fin 7) :
      hardHBAxisWithin s (hardHBMovingAxisCoords z i) (hardHBMovingAxisCoords z' i) :=
    originalLogCellIndex_same_relative hh (hz _ (hMem z i)) (hz' _ (hMem z' i))
      (by rw [hIndex,hIndex,he])
  have hFree (i : Fin 3) :
      hardHBAxisWithin (s^2) (hardAssemblyOriginalFreeFactors z i)
        (hardAssemblyOriginalFreeFactors z' i) := by
    fin_cases i
    · simpa [hardHBMovingAxisCoords,hardAssemblyOriginalFreeFactors,pow_two] using
        hardHBAxisWithin_mul hs₀ hs₀ (hEach 1) (hEach 4)
    · simpa [hardHBMovingAxisCoords,hardAssemblyOriginalFreeFactors,pow_two] using
        hardHBAxisWithin_mul hs₀ hs₀ (hEach 2) (hEach 5)
    · simpa [hardHBMovingAxisCoords,hardAssemblyOriginalFreeFactors,pow_two] using
        hardHBAxisWithin_mul hs₀ hs₀ (hEach 3) (hEach 6)
  have hProd := hardHBAxisWithin_mul hs₀ (by positivity) (hEach 0)
    (hardHBAxisWithin_mul (by positivity) (by positivity)
      (hardHBAxisWithin_mul (by positivity) (by positivity) (hFree 0) (hFree 1)) (hFree 2))
  rw [show s*(s^2*s^2*s^2) = s^7 by ring] at hProd
  refine ⟨?_,?_⟩
  · change hardHBAxisWithin (s^7) (z.2.1.1 * (hardAssemblyOriginalFreeFactors z 0 *
        hardAssemblyOriginalFreeFactors z 1 * hardAssemblyOriginalFreeFactors z 2))
      (z'.2.1.1 * (hardAssemblyOriginalFreeFactors z' 0 * hardAssemblyOriginalFreeFactors z' 1 *
        hardAssemblyOriginalFreeFactors z' 2)) at hProd
    simpa only [hardHBMovingAxis_atomProduct, s] using hProd
  · intro i
    refine ⟨hardHBAxisWithin_mono (hFree i) (pow_le_pow_right₀ hs (by norm_num)),?_⟩
    have hS := hardHBAxisWithin_mul hs₀ (by positivity) (hEach 0) (hFree i)
    rw [show s*s^2 = s^3 by ring] at hS
    exact hardHBAxisWithin_mono hS (pow_le_pow_right₀ hs (by norm_num))
private theorem hardHBMovingAxis_boundary_divisor {a h : ℝ} (ha : 1/3 ≤ a) (ha' : a ≤ 2/5)
    (hh : 0 < h) {z z' : HardOriginalAtom} (hz : ∀ n ∈ hardOriginalRefinedCoordinates z, 0 < n)
    (hz' : ∀ n ∈ hardOriginalRefinedCoordinates z', 0 < n)
    (he : hardOriginalCellIndex h z' = hardOriginalCellIndex h z)
    (hG : hardHBMovingAxisGate a z) (hG' : ¬hardHBMovingAxisGate a z') :
    let n := hardAssemblyAtomProduct z
    let R := ((1+h)^7)^2
    (∃ v : ℕ, v ∣ n ∧ (n : ℝ)^(1-2*a) ≤ R*(v : ℝ) ∧ (v : ℝ) ≤ R*(n : ℝ)^(1-2*a)) ∨
    (∃ v : ℕ, v ∣ n ∧ (n : ℝ)^a ≤ R*(v : ℝ) ∧ (v : ℝ) ≤ R*(n : ℝ)^a) := by
  obtain ⟨hN,hV⟩ := hardHBMovingAxis_cell_comparable hh hz hz' he
  have hR : (1 : ℝ) ≤ (1+h)^7 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith : 1 ≤ 1+h) 7
  unfold hardHBMovingAxisGate at hG hG'
  obtain ⟨i,hi⟩ := not_forall.mp hG'
  rcases not_and_or.mp hi with hL | hU
  · left
    refine ⟨_,hardHBMovingAxis_free_dvd z i,?_⟩
    exact hardHBMovingAxis_changed_mem_ratioBand hR (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by linarith) (by linarith) hN.1 hN.2 (hV i).1.1 (hV i).1.2
      (Or.inl (fun h => hL (h.mp (hG i).1)))
  · right
    refine ⟨_,hardHBMovingAxis_short_mul_dvd z i,?_⟩
    exact hardHBMovingAxis_changed_mem_ratioBand hR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (by linarith) (by linarith) hN.1 hN.2 (hV i).2.1 (hV i).2.2
      (Or.inr (fun h => hU (h.mp (hG i).2)))
private theorem hardHBMovingAxis_sum_static_add_boundary {ι κ : Type*} [DecidableEq κ]
    (T : Finset ι) (key : ι → κ) (base moving : ι → Prop) (F : ι → ℂ) :
    let G := T.filter base
    let C := hardCompleteCells T key moving
    (∑ z ∈ G.filter moving, F z) =
      (∑ b ∈ C, ∑ z ∈ G.filter (fun z => key z = b), F z) +
      (∑ z ∈ G.filter (fun z => moving z ∧ key z ∉ C), F z) := by
  let G := T.filter base
  let C := hardCompleteCells T key moving
  let H := G.filter (fun z => key z ∈ C)
  have hTrue (z : ι) (hz : z ∈ G) (hC : key z ∈ C) : moving z :=
    (mem_filter.mp hC).2 z (mem_filter.mp hz).1 rfl
  have hGood : (G.filter moving).filter (fun z => key z ∈ C) = H := by
    ext z
    simp only [H,mem_filter]
    constructor
    · rintro ⟨⟨hG,_⟩,hz⟩
      exact ⟨hG,hz⟩
    · rintro ⟨hG,hz⟩
      exact ⟨⟨hG,hTrue z hG hz⟩,hz⟩
  have hBad : (G.filter moving).filter (fun z => key z ∉ C) =
      G.filter (fun z => moving z ∧ key z ∉ C) := by
    ext z
    simp only [mem_filter,and_assoc]
  have hMaps (z : ι) (hz : z ∈ H) : key z ∈ C := (mem_filter.mp hz).2
  have hFiber (b : κ) (hb : b ∈ C) :
      H.filter (fun z => key z = b) = G.filter (fun z => key z = b) := by
    ext z
    simp only [H,mem_filter]
    constructor
    · rintro ⟨⟨hG,_⟩,hz⟩
      exact ⟨hG,hz⟩
    · rintro ⟨hG,hz⟩
      exact ⟨⟨hG,hz.symm ▸ hb⟩,hz⟩
  have hSum : (∑ z ∈ H, F z) = ∑ b ∈ C, ∑ z ∈ G.filter (fun z => key z = b), F z := by
    refine (sum_fiberwise_of_maps_to hMaps F).symm.trans ?_
    apply sum_congr rfl
    intro b hb
    rw [hFiber b hb]
  change (∑ z ∈ G.filter moving, F z) = _
  rw [← hSum,← hGood,← hBad]
  exact (sum_filter_add_sum_filter_not (s := G.filter moving) (fun z => key z ∈ C) F).symm
theorem hardHBMovingAxis_staticBox_support_eq (h : ℝ)
    (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ)) (L₀ L₁ L₂ : Finset ℕ)
    (G : HardOriginalAtom → Prop) (box : HardOriginalCell) :
    ((hardOriginalDomain W V L₀ L₁ L₂).filter G).filter (fun z => hardOriginalCellIndex h z = box) =
      (hardOriginalDomain (hardOriginalCellPairs h W box) (hardOriginalCellShorts h V box)
        (hardOriginalCellAxis h L₀ box.2.2.1) (hardOriginalCellAxis h L₁ box.2.2.2.1)
        (hardOriginalCellAxis h L₂ box.2.2.2.2)).filter G := by
  obtain ⟨q,s,j₀,j₁,j₂⟩ := box
  ext z
  obtain ⟨qr,v,k₀,k₁,k₂⟩ := z
  simp only [hardOriginalDomain,hardOriginalCellPairs,hardOriginalCellShorts,hardOriginalCellAxis,
    hardOriginalCellIndex,mem_filter,mem_product,Prod.mk.injEq]
  tauto
private def hardHBMovingAxisLogWeight (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ)
    (g₀ g₁ g₂ : ℕ → ℂ) (i : Fin 3) (z : HardOriginalAtom) : ℂ :=
  hardOriginalAtomWeight c β g₀ g₁ g₂ z *
    (Real.log (hardAssemblyOriginalFreeFactors z i : ℝ) : ℂ)
theorem hardHBMovingAxis_originalAtom_norm_le
    (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ)
    (g₀ g₁ g₂ : ℕ → ℂ) (hg₀ : ∀ n, ‖g₀ n‖ ≤ 1) (hg₁ : ∀ n, ‖g₁ n‖ ≤ 1)
    (hg₂ : ∀ n, ‖g₂ n‖ ≤ 1) (z : HardOriginalAtom) :
    ‖hardOriginalAtomWeight c β g₀ g₁ g₂ z‖ ≤ (‖c z.1‖*‖β z.2.1‖)*
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)) := by
  let N := hardAssemblyAtomProduct z
  let M := hardBandResidueWeight z.1 N
  let P := hardBandPrincipalWeight z.1 N
  let d := (M : ℂ)-(P : ℂ)
  have hM : 0 ≤ M := by unfold M hardBandResidueWeight; split_ifs <;> norm_num
  have hP : 0 ≤ P := by unfold P hardBandPrincipalWeight; split_ifs <;> positivity
  have hd : ‖d‖ ≤ M+P :=
    (norm_sub_le _ _).trans_eq (by rw [Complex.norm_of_nonneg hM,Complex.norm_of_nonneg hP])
  have hg : ‖g₀ z.2.2.1‖*‖g₁ z.2.2.2.1‖*‖g₂ z.2.2.2.2‖ ≤ 1 := by
    have h01 : ‖g₀ z.2.2.1‖*‖g₁ z.2.2.2.1‖ ≤ 1 := by
      simpa only [mul_one] using mul_le_mul (hg₀ _) (hg₁ _) (norm_nonneg _) zero_le_one
    simpa only [mul_one] using mul_le_mul h01 (hg₂ _) (norm_nonneg _) zero_le_one
  have hEq : hardOriginalAtomWeight c β g₀ g₁ g₂ z =
      c z.1*((g₀ z.2.2.1*g₁ z.2.2.2.1*g₂ z.2.2.2.2)*(β z.2.1*d)) := by
    simp only [hardOriginalAtomWeight,d,M,P,N,hardAssemblyAtomProduct,hardBandWeights_cast_sub_eq]
  rw [hEq]
  simp only [norm_mul]
  calc
    _ ≤ ‖c z.1‖*(1*(‖β z.2.1‖*(M+P))) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact mul_le_mul hg (mul_le_mul_of_nonneg_left hd (norm_nonneg _)) (by positivity) zero_le_one
    _ = _ := by ring
theorem hardHBMovingAxisLogWeight_norm_le {x : ℝ} (hx : 1 ≤ x) (hL : 1 ≤ Real.log x)
    (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ)
    (g₀ g₁ g₂ : ℕ → ℂ) (hg₀ : ∀ n, ‖g₀ n‖ ≤ 1) (hg₁ : ∀ n, ‖g₁ n‖ ≤ 1)
    (hg₂ : ∀ n, ‖g₂ n‖ ≤ 1) (i : Fin 3) (z : HardOriginalAtom)
    (hn : 0 < hardAssemblyAtomProduct z) (hn' : (hardAssemblyAtomProduct z : ℝ) ≤ 2*x) :
    ‖hardHBMovingAxisLogWeight c β g₀ g₁ g₂ i z‖ ≤
      (2*Real.log x)*(‖c z.1‖*‖β z.2.1‖)*
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)) := by
  let u := hardAssemblyOriginalFreeFactors z i
  have hu : 0 < u := Nat.pos_of_dvd_of_pos (hardHBMovingAxis_free_dvd z i) hn
  have hu₁ : (1 : ℝ) ≤ u := by exact_mod_cast Nat.succ_le_iff.mpr hu
  have hlog : ‖(Real.log (u : ℝ) : ℂ)‖ ≤ 2*Real.log x := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hu₁)]
    have hU : (u : ℝ) ≤ 2*x := (Nat.cast_le.mpr
      (Nat.le_of_dvd hn (hardHBMovingAxis_free_dvd z i))).trans hn'
    have h := Real.log_le_log (Nat.cast_pos.mpr hu) hU
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hx).ne'] at h
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hAtom := hardHBMovingAxis_originalAtom_norm_le c β g₀ g₁ g₂ hg₀ hg₁ hg₂ z
  have hMu : 0 ≤ hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
      hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z) := by
    unfold hardBandResidueWeight hardBandPrincipalWeight
    split_ifs <;> positivity
  rw [hardHBMovingAxisLogWeight,norm_mul]
  exact (mul_le_mul hAtom hlog (norm_nonneg _)
    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hMu)).trans_eq (by ring)
private theorem hardHBMovingAxis_mesh_power {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (j : ℕ) :
    (1+h)^j-1 ≤ ((2 : ℝ)^j-1)*h := by
  induction j with
  | zero => norm_num
  | succ j ih =>
      have hp : (1+h)^j ≤ (2 : ℝ)^j :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have hh := mul_le_mul_of_nonneg_right hp h₀
      rw [pow_succ,pow_succ]
      nlinarith only [ih,hh]
theorem eventually_hardHBMovingAxis_staticCells_of_envelope
    (A aDiv b k : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ J : ℕ, ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∀ (Y a : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
        (W : Finset (ℕ × ℕ)) (V : Finset (ℕ × ℕ × ℕ × ℕ))
        (L₀ L₁ L₂ : Finset ℕ) (F : HardOriginalAtom → ℂ),
      let h := ((Real.log x)^J)⁻¹
      let T := hardOriginalDomain W V L₀ L₁ L₂
      let G := hardOriginalGate x Y lo hi weak strict
      let key := hardOriginalCellIndex h
      let S := hardCompleteCells T key (hardHBMovingAxisGate a)
      Y ≤ 2*x → 1/3 ≤ a → a ≤ 2/5 →
      (∀ q ∈ W, 0 < q.1*q.2 ∧ ((q.1*q.2 : ℕ) : ℝ) ≤ 4*x) →
      (∀ z ∈ T, ∀ n ∈ hardOriginalRefinedCoordinates z, 0 < n) →
      (∀ z ∈ T, G z → ‖F z‖ ≤ (C₀*(Real.log x)^k)*
        ((hardAssemblyAtomProduct z).divisors.card : ℝ)^aDiv*
        ((z.1.1*z.1.2).divisors.card : ℝ)^b*
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z))) →
      ‖(∑ z ∈ (T.filter G).filter (hardHBMovingAxisGate a), F z) -
        (∑ box ∈ S, ∑ z ∈ (T.filter G).filter (fun z => key z = box), F z)‖ ≤
        C*x/(Real.log x)^A := by
  let D := hardAssemblyFixedSavingDepth A aDiv b k
  let J := D+2
  obtain ⟨C,hC,hEst⟩ := hardAssemblyProjectedAtoms_logSaving A aDiv b k
    (C₀ := C₀) (CE := 1256) hC₀ (by norm_num)
  have hProducts := eventually_hardHBMovingAxis_products_logSaving D
  refine ⟨J,C,hC,?_⟩
  filter_upwards [hProducts,eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2^14 : ℝ)] with x hProd hx hlog
  intro Y a lo hi weak strict W V L₀ L₁ L₂ F
  let h := ((Real.log x)^J)⁻¹
  let T := hardOriginalDomain W V L₀ L₁ L₂
  let G := hardOriginalGate x Y lo hi weak strict
  let key := hardOriginalCellIndex h
  let S := hardCompleteCells T key (hardHBMovingAxisGate a)
  let U := (T.filter G).filter (fun z => hardHBMovingAxisGate a z ∧ key z ∉ S)
  let R := ((1+h)^7)^2
  let E := U.image hardAssemblyAtomProduct
  let near (α : ℝ) (n : ℕ) := ∃ v : ℕ, v ∣ n ∧
    (n : ℝ)^α ≤ R*(v : ℝ) ∧ (v : ℝ) ≤ R*(n : ℝ)^α
  dsimp only
  intro hY ha ha' hMod hCoord hCoeff
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hlog₁ : 1 ≤ Real.log x := (by norm_num : (1 : ℝ) ≤ 2^14).trans hlog
  have hlog₀ : 0 < Real.log x := zero_lt_one.trans_le hlog₁
  have hh : 0 < h := inv_pos.mpr (pow_pos hlog₀ _)
  have hh₁ : h ≤ 1 := inv_le_one_of_one_le₀ (by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog₁ J)
  have hR : 1 ≤ R := by
    dsimp only [R]
    rw [← pow_mul]
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith : 1 ≤ 1+h) (7*2)
  have hRsmall : R-1 ≤ ((Real.log x)^(D+1))⁻¹ := by
    have h₀ : R-1 ≤ ((2 : ℝ)^14-1)*h := by
      dsimp only [R]
      rw [← pow_mul]
      exact hardHBMovingAxis_mesh_power hh.le hh₁ 14
    refine h₀.trans ?_
    have h₂ : ((2 : ℝ)^14-1) ≤ Real.log x := (by norm_num : (2 : ℝ)^14-1 ≤ 2^14).trans hlog
    calc
      _ ≤ Real.log x*h := mul_le_mul_of_nonneg_right h₂ hh.le
      _ = _ := by
        dsimp only [h,J]
        rw [show D+2 = (D+1)+1 by omega,pow_succ]
        field_simp [hlog₀.ne'] <;> ring
  have hR₂ : R ≤ 2 := by
    have h₁ : ((Real.log x)^(D+1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog₁ (D+1))
    linarith only [hRsmall,h₁]
  have hU (z : HardOriginalAtom) (hz : z ∈ U) : z ∈ T ∧ G z :=
    mem_filter.mp (mem_filter.mp hz).1
  have hShell (z : HardOriginalAtom) (hz : z ∈ U) :
      hardAssemblyAtomProduct z ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊ := by
    have hG := (hU z hz).2.1
    exact mem_Ioc.mpr ⟨(Nat.floor_lt (zero_le_one.trans hx)).mpr hG.1,
      Nat.le_floor (hG.2.1.trans hY)⟩
  have hNear (z : HardOriginalAtom) (hz : z ∈ U) :
      near (1-2*a) (hardAssemblyAtomProduct z) ∨ near a (hardAssemblyAtomProduct z) := by
    obtain ⟨hT,hGate,hMixed⟩ := mem_filter.mp hz
    have hBad : ∃ z' ∈ T, key z' = key z ∧ ¬hardHBMovingAxisGate a z' := by
      by_contra h
      apply hMixed
      refine mem_filter.mpr ⟨mem_image_of_mem key (mem_filter.mp hT).1,?_⟩
      intro z' hz' he
      by_contra h'
      exact h ⟨z',hz',he,h'⟩
    obtain ⟨z',hz',he,hBad⟩ := hBad
    exact hardHBMovingAxis_boundary_divisor ha ha' hh (hCoord z (hU z hz).1)
      (hCoord z' hz') he hGate hBad
  let E₁ := E.filter (near (1-2*a))
  let E₂ := E.filter (near a)
  have hSub : E ⊆ E₁ ∪ E₂ := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    have hMem : hardAssemblyAtomProduct z ∈ E := mem_image_of_mem _ hz
    rcases hNear z hz with h₁ | h₂
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hMem,h₁⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hMem,h₂⟩))
  have hES (n : ℕ) (hn : n ∈ E) : n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊ := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    exact hShell z hz
  have hSize₁ : (E₁.card : ℝ) ≤ 628*x/(Real.log x)^D :=
    hProd R (1-2*a) E₁ hR hR₂ hRsmall (by linarith) (by linarith)
      (fun n hn => ⟨hES n (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩)
  have hSize₂ : (E₂.card : ℝ) ≤ 628*x/(Real.log x)^D :=
    hProd R a E₂ hR hR₂ hRsmall (by linarith) ha'
      (fun n hn => ⟨hES n (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩)
  have hSize : (E.card : ℝ) ≤ 1256*x/(Real.log x)^D := calc
    _ ≤ ((E₁ ∪ E₂).card : ℝ) := by exact_mod_cast card_le_card hSub
    _ ≤ (E₁.card : ℝ)+(E₂.card : ℝ) := by exact_mod_cast card_union_le E₁ E₂
    _ ≤ _ := (add_le_add hSize₁ hSize₂).trans_eq (by ring)
  have hBound :
      ‖∑ z ∈ U, F z‖ ≤ C*x/(Real.log x)^A := by
    refine hEst hx hlog₁ W U E F ?_ hSize ?_ hMod (fun z hz => mem_image_of_mem _ hz) ?_
    · intro n hn
      obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp (hES n hn)
      exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hn₁,hn₂⟩
    · intro z hz
      exact (mem_product.mp (hU z hz).1).1
    · intro z hz
      exact hCoeff z (hU z hz).1 (hU z hz).2
  change ‖(∑ z ∈ (T.filter G).filter (hardHBMovingAxisGate a), F z) -
        (∑ box ∈ S, ∑ z ∈ (T.filter G).filter (fun z => key z = box), F z)‖ ≤ _
  rw [hardHBMovingAxis_sum_static_add_boundary T key G (hardHBMovingAxisGate a) F,add_sub_cancel_left]
  convert hBound using 1
  exact congrArg norm (sum_congr (by ext z; simp only [U, S, mem_filter]) (fun _ _ => rfl))
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBStaticBoxReturn -/
section
noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
private theorem hardHBOriginalLogCellIndex_mono {h : ℝ} (hh : 0 < h)
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    originalLogCellIndex h m ≤ originalLogCellIndex h n := by
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmn))
    (Real.log_nonneg (by linarith))
theorem hardHBOriginalStaticAxis_eq_Ioc {h : ℝ} (hh : 0 < h) (lo hi j : ℕ) :
    ∃ lo' hi' : ℕ, lo ≤ lo' ∧ hi' ≤ hi ∧
      hardOriginalCellAxis h (Ioc lo hi) j = Ioc lo' hi' := by
  let S := hardOriginalCellAxis h (Ioc lo hi) j
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    let b := S.max' hS
    have ha : a ∈ S := min'_mem _ _
    have hb : b ∈ S := max'_mem _ _
    have haLo := (mem_Ioc.mp (mem_filter.mp ha).1).1
    have hbHi := (mem_Ioc.mp (mem_filter.mp hb).1).2
    have haPos : 0 < a := (Nat.zero_le _).trans_lt haLo
    refine ⟨a-1,b,by omega,hbHi,?_⟩
    ext n
    constructor
    · intro hn
      have h₁ : a ≤ n := min'_le _ _ hn
      have h₂ : n ≤ b := le_max' _ _ hn
      exact mem_Ioc.mpr ⟨by omega,h₂⟩
    · intro hn
      have hn₁ : a ≤ n := by have := (mem_Ioc.mp hn).1; omega
      have hn₂ : n ≤ b := (mem_Ioc.mp hn).2
      have h₁ := hardHBOriginalLogCellIndex_mono hh haPos hn₁
      have h₂ := hardHBOriginalLogCellIndex_mono hh (haPos.trans_le hn₁) hn₂
      rw [(mem_filter.mp ha).2] at h₁
      rw [(mem_filter.mp hb).2] at h₂
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨haLo.trans_le hn₁,hn₂.trans hbHi⟩,le_antisymm h₂ h₁⟩
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    refine ⟨lo,min lo hi,le_rfl,min_le_right _ _,?_⟩
    change S = Ioc lo (min lo hi)
    rw [he]
    ext z
    constructor
    · intro hz
      simp at hz
    · intro hz
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hz
      exact False.elim ((not_lt_of_ge (hhi.trans (min_le_left _ _))) hlo)
private def hardHBOriginalStaticShortProducts (h : ℝ) (M : Finset ℕ) (box : HardOriginalCell) :
    Finset ℕ :=
  M.filter (fun m =>
    (hardOriginalCellIndex h ((0,0),((m,1,1,1),(0,0,0)))).2.1 = box.2.1)
theorem hardHBOriginalStaticShortProducts_subset (h : ℝ) (M : Finset ℕ) (box : HardOriginalCell) :
    hardHBOriginalStaticShortProducts h M box ⊆ M :=
  filter_subset _ _
theorem hardHBOriginalStaticShortProducts_image (h : ℝ) (M : Finset ℕ) (box : HardOriginalCell) :
    hardOriginalCellShorts h (M.image (fun m => (m,1,1,1))) box =
      (hardHBOriginalStaticShortProducts h M box).image (fun m => (m,1,1,1)) := by
  ext v
  constructor
  · intro hv
    obtain ⟨hm,hCell⟩ := mem_filter.mp hv
    obtain ⟨m,hM,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨m,mem_filter.mpr ⟨hM,hCell⟩,rfl⟩
  · intro hv
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hv
    obtain ⟨hM,hCell⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_image_of_mem _ hM,hCell⟩
private theorem hardHBOriginalRawDomain_axes (lo hi : Fin 3 → ℕ)
    (W : Finset (ℕ × ℕ)) (M : Finset ℕ) {z : HardOriginalAtom}
    (hz : z ∈ hardOriginalDomain W (M.image (fun m => (m,1,1,1)))
      (Ioc (lo 0) (hi 0)) (Ioc (lo 1) (hi 1)) (Ioc (lo 2) (hi 2))) :
    ∀ i, lo i < hardAssemblyOriginalFreeFactors z i ∧ hardAssemblyOriginalFreeFactors z i ≤ hi i := by
  obtain ⟨_,hBody⟩ := mem_product.mp hz
  obtain ⟨hV,hAxes⟩ := mem_product.mp hBody
  obtain ⟨m,_,hShort⟩ := mem_image.mp hV
  obtain ⟨h₀,hTail⟩ := mem_product.mp hAxes
  obtain ⟨h₁,h₂⟩ := mem_product.mp hTail
  have hEq : hardAssemblyOriginalFreeFactors z = ![z.2.2.1,z.2.2.2.1,z.2.2.2.2] := by
    unfold hardAssemblyOriginalFreeFactors
    rw [← hShort]
    simp only [one_mul]
  rw [hEq]
  intro i
  fin_cases i
  · exact mem_Ioc.mp h₀
  · exact mem_Ioc.mp h₁
  · exact mem_Ioc.mp h₂
private theorem hardHBOriginalRawGate_iff_of_box (x Y : ℝ) (lo hi lo' hi' : Fin 3 → ℕ)
    (weak strict : Finset (Fin 3 × Fin 3)) (z : HardOriginalAtom)
    (hOld : ∀ i, lo i < hardAssemblyOriginalFreeFactors z i ∧ hardAssemblyOriginalFreeFactors z i ≤ hi i)
    (hNew : ∀ i, lo' i < hardAssemblyOriginalFreeFactors z i ∧ hardAssemblyOriginalFreeFactors z i ≤ hi' i) :
    hardOriginalGate x Y lo hi weak strict z ↔ hardOriginalGate x Y lo' hi' weak strict z := by
  constructor
  · rintro ⟨hShell,_,hWeak,hStrict⟩
    exact ⟨hShell,hNew,hWeak,hStrict⟩
  · rintro ⟨hShell,_,hWeak,hStrict⟩
    exact ⟨hShell,hOld,hWeak,hStrict⟩
theorem hardHBOriginalStaticCell_raw_support {h : ℝ} (hh : 0 < h)
    (x Y : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
    (W : Finset (ℕ × ℕ)) (M : Finset ℕ) (box : HardOriginalCell) :
    let T := hardOriginalDomain W (M.image (fun m => (m,1,1,1)))
      (Ioc (lo 0) (hi 0)) (Ioc (lo 1) (hi 1)) (Ioc (lo 2) (hi 2))
    let G := hardOriginalGate x Y lo hi weak strict
    let WB := hardOriginalCellPairs h W box
    let MB := hardHBOriginalStaticShortProducts h M box
    ∃ lo' hi' : Fin 3 → ℕ,
      (∀ j, lo j ≤ lo' j ∧ hi' j ≤ hi j) ∧
      (T.filter G).filter (fun z => hardOriginalCellIndex h z = box) =
        (hardOriginalDomain WB (MB.image (fun m => (m,1,1,1)))
          (Ioc (lo' 0) (hi' 0)) (Ioc (lo' 1) (hi' 1)) (Ioc (lo' 2) (hi' 2))).filter
            (hardOriginalGate x Y lo' hi' weak strict) := by
  let cell : Fin 3 → ℕ := ![box.2.2.1,box.2.2.2.1,box.2.2.2.2]
  choose lo' hi' hLo hHi hCell using fun j : Fin 3 =>
    hardHBOriginalStaticAxis_eq_Ioc hh (lo j) (hi j) (cell j)
  refine ⟨lo',hi',fun j => ⟨hLo j,hHi j⟩,?_⟩
  let WB := hardOriginalCellPairs h W box
  let MB := hardHBOriginalStaticShortProducts h M box
  let V := M.image (fun m => (m,1,1,1))
  let D := hardOriginalDomain WB (MB.image (fun m => (m,1,1,1)))
    (Ioc (lo' 0) (hi' 0)) (Ioc (lo' 1) (hi' 1)) (Ioc (lo' 2) (hi' 2))
  let G := hardOriginalGate x Y lo hi weak strict
  let G' := hardOriginalGate x Y lo' hi' weak strict
  have hD : ((hardOriginalDomain W V (Ioc (lo 0) (hi 0)) (Ioc (lo 1) (hi 1)) (Ioc (lo 2) (hi 2))).filter G).filter
      (fun z => hardOriginalCellIndex h z = box) = D.filter G := by
    rw [hardHBMovingAxis_staticBox_support_eq h W V _ _ _ G box,
      hardHBOriginalStaticShortProducts_image h M box]
    have hC₀ : hardOriginalCellAxis h (Ioc (lo 0) (hi 0)) box.2.2.1 =
        Ioc (lo' 0) (hi' 0) := hCell 0
    have hC₁ : hardOriginalCellAxis h (Ioc (lo 1) (hi 1)) box.2.2.2.1 =
        Ioc (lo' 1) (hi' 1) := hCell 1
    have hC₂ : hardOriginalCellAxis h (Ioc (lo 2) (hi 2)) box.2.2.2.2 =
        Ioc (lo' 2) (hi' 2) := hCell 2
    rw [hC₀,hC₁,hC₂]
  have hG : D.filter G = D.filter G' := by
    ext z
    simp only [mem_filter]
    by_cases hz : z ∈ D
    · have hNew := hardHBOriginalRawDomain_axes lo' hi' WB MB hz
      have hOld (j : Fin 3) : lo j < hardAssemblyOriginalFreeFactors z j ∧
          hardAssemblyOriginalFreeFactors z j ≤ hi j :=
        ⟨(hLo j).trans_lt (hNew j).1,(hNew j).2.trans (hHi j)⟩
      simp only [hz,true_and]
      exact hardHBOriginalRawGate_iff_of_box x Y lo hi lo' hi' weak strict z hOld hNew
    · simp [hz]
  exact hD.trans hG
theorem eventually_hardHBMovingAxis_staticBoxSum_logSaving
    (A aDiv b k : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ J : ℕ, ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∀ (Y a : ℝ) (lo hi : Fin 3 → ℕ) (weak strict : Finset (Fin 3 × Fin 3))
        (W : Finset (ℕ × ℕ)) (M : Finset ℕ) (F : HardOriginalAtom → ℂ) (Cbox : ℝ),
      let h := ((Real.log x)^J)⁻¹
      let T := hardOriginalDomain W (M.image (fun m => (m,1,1,1)))
        (Ioc (lo 0) (hi 0)) (Ioc (lo 1) (hi 1)) (Ioc (lo 2) (hi 2))
      let G := hardOriginalGate x Y lo hi weak strict
      let S := hardCompleteCells T (hardOriginalCellIndex h) (hardHBMovingAxisGate a)
      0 ≤ Cbox → Y ≤ 2*x → 1/3 ≤ a → a ≤ 2/5 →
      (∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x) →
      (∀ z ∈ T, ∀ n ∈ hardOriginalRefinedCoordinates z, 0 < n ∧ (n : ℝ) ≤ 4*x) →
      (∀ z ∈ T, G z → ‖F z‖ ≤ (C₀*(Real.log x)^k)*
        ((hardAssemblyAtomProduct z).divisors.card : ℝ)^aDiv*
        ((z.1.1*z.1.2).divisors.card : ℝ)^b*
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z))) →
      (∀ box ∈ S, ‖∑ z ∈ (T.filter G).filter (fun z => hardOriginalCellIndex h z = box), F z‖ ≤
        Cbox*x/(Real.log x)^(A+8*(J+1))) →
      ‖∑ z ∈ (T.filter G).filter (hardHBMovingAxisGate a), F z‖ ≤
        (C+(3+2*Real.log 4)^8*Cbox)*x/(Real.log x)^A := by
  obtain ⟨J,C,hC,hEdge⟩ := eventually_hardHBMovingAxis_staticCells_of_envelope A aDiv b k hC₀
  refine ⟨J,C,hC,?_⟩
  filter_upwards [hEdge,eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hEdgeX hx hlog
  intro Y a lo hi weak strict W M F Cbox
  let V := M.image (fun m => (m,1,1,1))
  let T := hardOriginalDomain W V (Ioc (lo 0) (hi 0)) (Ioc (lo 1) (hi 1)) (Ioc (lo 2) (hi 2))
  let G := hardOriginalGate x Y lo hi weak strict
  let h := ((Real.log x)^J)⁻¹
  let S := hardCompleteCells T (hardOriginalCellIndex h) (hardHBMovingAxisGate a)
  let L := Real.log x
  let D := (3+2*Real.log (4 : ℝ))^8
  dsimp only
  intro hBox₀ hY ha ha' hMod hCoord hCoeff hBoxes
  let moving := ∑ z ∈ (T.filter G).filter (hardHBMovingAxisGate a), F z
  let static := ∑ box ∈ S, ∑ z ∈ (T.filter G).filter (fun z => hardOriginalCellIndex h z = box), F z
  have hlog₀ : 0 < L := zero_lt_one.trans_le hlog
  have hconst₀ : 0 ≤ Cbox*x/L^(A+8*(J+1)) :=
    div_nonneg (mul_nonneg hBox₀ (zero_le_one.trans hx)) (pow_nonneg hlog₀.le _)
  have hTail : ‖moving-static‖ ≤ C*x/L^A :=
    hEdgeX Y a lo hi weak strict W V (Ioc (lo 0) (hi 0)) (Ioc (lo 1) (hi 1))
      (Ioc (lo 2) (hi 2)) F hY ha ha' hMod (fun z hz n hn => (hCoord z hz n hn).1) hCoeff
  have hCard : (S.card : ℝ) ≤ D*L^(8*(J+1)) :=
    hardOriginalCompleteCells_card_log_le hx hlog J T (hardHBMovingAxisGate a) hCoord
  have hBoxesSum : ‖static‖ ≤ (D*Cbox)*x/L^A := calc
    _ ≤ ∑ box ∈ S, ‖∑ z ∈ (T.filter G).filter (fun z => hardOriginalCellIndex h z = box), F z‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _box ∈ S, Cbox*x/L^(A+8*(J+1)) := sum_le_sum hBoxes
    _ = (S.card : ℝ)*(Cbox*x/L^(A+8*(J+1))) := by simp [nsmul_eq_mul]
    _ ≤ (D*L^(8*(J+1)))*(Cbox*x/L^(A+8*(J+1))) :=
      mul_le_mul_of_nonneg_right hCard hconst₀
    _ = _ := by rw [pow_add]; field_simp [hlog₀.ne']
  change ‖moving‖ ≤ (C+D*Cbox)*x/L^A
  calc
    _ = ‖(moving-static)+static‖ := by rw [sub_add_cancel]
    _ ≤ ‖moving-static‖+‖static‖ := norm_add_le _ _
    _ ≤ _ := (add_le_add hTail hBoxesSum).trans_eq (by ring)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBStaticLabelReturn -/
section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace H1Tail.TypeIII
variable {Tag Short : Type*}
private def hardHBBoxRestrict (B : HardHBOriginalLogBox Tag Short) (lo hi : Fin 3 → ℕ)
    (W : Finset (ℕ × ℕ)) (M : Finset ℕ) : HardHBOriginalLogBox Tag Short :=
  { B with
    lo := lo
    hi := hi
    tags := B.tags.filter (fun tag => B.modulusPair tag ∈ W)
    shorts := B.shorts.filter (fun tag => B.shortProduct tag ∈ M) }
theorem hardHBBoxRestrict_pairs (B : HardHBOriginalLogBox Tag Short) (x : ℝ)
    (lo hi : Fin 3 → ℕ) {W : Finset (ℕ × ℕ)} (M : Finset ℕ) (hW : W ⊆ B.modulusPairs x) :
    (hardHBBoxRestrict B lo hi W M).modulusPairs x = W := by
  ext w
  change w ∈ ((B.tags.filter (fun tag => B.modulusPair tag ∈ W)).filter
    (fun tag => B.mark tag ∈ H1Tail.tailPrimeBand x)).image B.modulusPair ↔ w ∈ W
  constructor
  · intro hw
    obtain ⟨tag,htag,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp (mem_filter.mp htag).1).2
  · intro hw
    obtain ⟨tag,htag,rfl⟩ := mem_image.mp (hW hw)
    obtain ⟨ht,hq⟩ := mem_filter.mp htag
    exact mem_image.mpr ⟨tag,mem_filter.mpr ⟨mem_filter.mpr ⟨ht,hw⟩,hq⟩,rfl⟩
theorem hardHBBoxRestrict_products (B : HardHBOriginalLogBox Tag Short)
    (lo hi : Fin 3 → ℕ) (W : Finset (ℕ × ℕ)) {M : Finset ℕ} (hM : M ⊆ B.shortProducts) :
    (hardHBBoxRestrict B lo hi W M).shortProducts = M := by
  ext m
  change m ∈ (B.shorts.filter (fun tag => B.shortProduct tag ∈ M)).image B.shortProduct ↔ m ∈ M
  constructor
  · intro hm
    obtain ⟨tag,htag,rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp htag).2
  · intro hm
    obtain ⟨tag,htag,rfl⟩ := mem_image.mp (hM hm)
    exact mem_image.mpr ⟨tag,mem_filter.mpr ⟨htag,hm⟩,rfl⟩
theorem hardHBBoxRestrict_modulusCoefficient (B : HardHBOriginalLogBox Tag Short) (x : ℝ)
    (lo hi : Fin 3 → ℕ) {W : Finset (ℕ × ℕ)} (M : Finset ℕ) {w : ℕ × ℕ} (hw : w ∈ W) :
    (hardHBBoxRestrict B lo hi W M).modulusCoefficient x w = B.modulusCoefficient x w := by
  unfold HardHBOriginalLogBox.modulusCoefficient
  apply sum_congr _ (fun _ _ => rfl)
  ext tag
  change tag ∈ (((B.tags.filter (fun t => B.modulusPair t ∈ W)).filter
    (fun t => B.mark t ∈ H1Tail.tailPrimeBand x)).filter (fun t => B.modulusPair t = w)) ↔
    tag ∈ (B.tailTags x).filter (fun t => B.modulusPair t = w)
  simp only [HardHBOriginalLogBox.tailTags,mem_filter]
  exact ⟨fun ⟨⟨⟨ht,_⟩,hq⟩,he⟩ => ⟨⟨ht,hq⟩,he⟩,
    fun ⟨⟨ht,hq⟩,he⟩ => ⟨⟨⟨ht,he.symm ▸ hw⟩,hq⟩,he⟩⟩
theorem hardHBBoxRestrict_shortCoefficient (B : HardHBOriginalLogBox Tag Short) (P : ℕ)
    (lo hi : Fin 3 → ℕ) (W : Finset (ℕ × ℕ)) {M : Finset ℕ} {m : ℕ} (hm : m ∈ M) :
    (hardHBBoxRestrict B lo hi W M).shortCoefficient P m = B.shortCoefficient P m := by
  unfold HardHBOriginalLogBox.shortCoefficient
  apply sum_congr _ (fun _ _ => rfl)
  ext tag
  change tag ∈ ((B.shorts.filter (fun t => B.shortProduct t ∈ M)).filter
    (fun t => B.shortProduct t = m)) ↔ tag ∈ B.shorts.filter (fun t => B.shortProduct t = m)
  simp only [mem_filter]
  exact ⟨fun ⟨⟨ht,_⟩,he⟩ => ⟨ht,he⟩,
    fun ⟨ht,he⟩ => ⟨⟨ht,he.symm ▸ hm⟩,he⟩⟩
private def hardHBBoxDomain (x : ℝ) (B : HardHBOriginalLogBox Tag Short) : Finset HardOriginalAtom :=
  hardOriginalDomain (B.modulusPairs x) (B.shortProducts.image (fun m => (m,1,1,1)))
    (Ioc (B.lo 0) (B.hi 0)) (Ioc (B.lo 1) (B.hi 1)) (Ioc (B.lo 2) (B.hi 2))
theorem hardHBBoxDomain_mem {x : ℝ} {B : HardHBOriginalLogBox Tag Short}
    {z : HardOriginalAtom} (hz : z ∈ hardHBBoxDomain x B) :
    z.1 ∈ B.modulusPairs x ∧ z.2.1.1 ∈ B.shortProducts ∧ z.2.1 = (z.2.1.1,1,1,1) ∧
      z.2.2.1 ∈ Ioc (B.lo 0) (B.hi 0) ∧ z.2.2.2.1 ∈ Ioc (B.lo 1) (B.hi 1) ∧
        z.2.2.2.2 ∈ Ioc (B.lo 2) (B.hi 2) := by
  obtain ⟨hW,hTail⟩ := mem_product.mp hz
  obtain ⟨hShort,hAxes⟩ := mem_product.mp hTail
  obtain ⟨h₀,hRest⟩ := mem_product.mp hAxes
  obtain ⟨h₁,h₂⟩ := mem_product.mp hRest
  obtain ⟨m,hm,he⟩ := mem_image.mp hShort
  have hfst : m = z.2.1.1 := congrArg Prod.fst he
  exact ⟨hW,hfst ▸ hm,(hfst ▸ he).symm,h₀,h₁,h₂⟩
private def hardHBBoxAtom (x : ℝ) (B : HardHBOriginalLogBox Tag Short) (longLog : Bool)
    (z : HardOriginalAtom) : ℂ :=
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let f (n : ℕ) := (roughCoprimeWeight P n : ℂ)
  let c := B.modulusCoefficient x
  let α (v : ℕ × ℕ × ℕ × ℕ) := B.shortCoefficient P v.1
  if longLog then hardHBMovingAxisLogWeight c α f f f B.logAxis z
  else hardOriginalAtomWeight c α f f f z
private theorem hardHBBoxAtom_restrict (B : HardHBOriginalLogBox Tag Short) (x : ℝ)
    (lo hi : Fin 3 → ℕ) {W : Finset (ℕ × ℕ)} {M : Finset ℕ} (longLog : Bool)
    (z : HardOriginalAtom) (hW : z.1 ∈ W) (hM : z.2.1.1 ∈ M) :
    hardHBBoxAtom x (hardHBBoxRestrict B lo hi W M) longLog z = hardHBBoxAtom x B longLog z := by
  have hC := hardHBBoxRestrict_modulusCoefficient B x lo hi M hW
  have hA := hardHBBoxRestrict_shortCoefficient B
    (roughSiftingPrimeProduct (roughSiftingThreshold x)) lo hi W hM
  cases longLog <;>
    simp only [hardHBBoxAtom,Bool.false_eq_true,if_false,if_true,hardHBMovingAxisLogWeight,
      hardOriginalAtomWeight,hC,hA] <;> rfl
private theorem hardHBBoxAtom_eq_longSum (x Y : ℝ) (B : HardHBOriginalLogBox Tag Short) :
    (∑ z ∈ (hardHBBoxDomain x B).filter (hardOriginalGate x Y B.lo B.hi B.weak B.strict),
      hardHBBoxAtom x B true z) = hardHBOriginalMarkedLogSum x Y B
      (roughSiftingPrimeProduct (roughSiftingThreshold x))
      (fun n => (roughCoprimeWeight (roughSiftingPrimeProduct (roughSiftingThreshold x)) n : ℂ)) := by
  rw [hardHBOriginalMarkedLogSum_eq_rawLogSum]
  rfl
private theorem hardHBBoxAtom_eq_shortSum (x Y : ℝ) (B : HardHBOriginalLogBox Tag Short) :
    (∑ z ∈ (hardHBBoxDomain x B).filter (hardOriginalGate x Y B.lo B.hi B.weak B.strict),
      hardHBBoxAtom x B false z) = hardHBOriginalMarkedNoLongLogSum x Y B
      (roughSiftingPrimeProduct (roughSiftingThreshold x))
      (fun n => (roughCoprimeWeight (roughSiftingPrimeProduct (roughSiftingThreshold x)) n : ℂ)) := by
  rw [hardHBOriginalMarkedNoLongLogSum_eq_rawSum]
  rfl
theorem hardHBOriginalStaticCell_restrict {h x Y a₀ κ K₀ : ℝ} (hh : 0 < h)
    (B : HardHBOriginalLogBox Tag Short) (G : OriginalHardHBLogGeometry x a₀ κ K₀ B)
    (cell : HardOriginalCell) (longLog : Bool) :
    let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
    let f (n : ℕ) := (roughCoprimeWeight P n : ℂ)
    ∃ D : HardHBOriginalLogBox Tag Short,
      OriginalHardHBLogGeometry x a₀ κ K₀ D ∧ D.modulusPairs x ⊆ B.modulusPairs x ∧
      D.shortProducts ⊆ B.shortProducts ∧
      (∀ w ∈ D.modulusPairs x, D.modulusCoefficient x w = B.modulusCoefficient x w) ∧
      (∀ m ∈ D.shortProducts, D.shortCoefficient P m = B.shortCoefficient P m) ∧
      (∑ z ∈ ((hardHBBoxDomain x B).filter (hardOriginalGate x Y B.lo B.hi B.weak B.strict)).filter
        (fun z => hardOriginalCellIndex h z = cell), hardHBBoxAtom x B longLog z) =
        if longLog then hardHBOriginalMarkedLogSum x Y D P f
        else hardHBOriginalMarkedNoLongLogSum x Y D P f := by
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let F := hardHBBoxDomain x B
  let W := hardOriginalCellPairs h (B.modulusPairs x) cell
  let M := hardHBOriginalStaticShortProducts h B.shortProducts cell
  have hW : W ⊆ B.modulusPairs x := filter_subset _ _
  have hM : M ⊆ B.shortProducts := hardHBOriginalStaticShortProducts_subset ..
  obtain ⟨lo,hi,hEnds,hSupport⟩ := hardHBOriginalStaticCell_raw_support hh
    x Y B.lo B.hi B.weak B.strict (B.modulusPairs x) B.shortProducts cell
  let D := hardHBBoxRestrict B lo hi W M
  have hw := hardHBBoxRestrict_pairs B x lo hi M hW
  have hm := hardHBBoxRestrict_products B lo hi W hM
  have hC (w : ℕ × ℕ) (hwD : w ∈ D.modulusPairs x) :
      D.modulusCoefficient x w = B.modulusCoefficient x w :=
    hardHBBoxRestrict_modulusCoefficient B x lo hi M (hw ▸ hwD)
  have hA (m : ℕ) (hmD : m ∈ D.shortProducts) :
      D.shortCoefficient P m = B.shortCoefficient P m :=
    hardHBBoxRestrict_shortCoefficient B P lo hi W (hm ▸ hmD)
  have hGeo : OriginalHardHBLogGeometry x a₀ κ K₀ D := by
    refine ⟨G.order,fun m hmD => G.short m (hM (hm ▸ hmD)),?_,?_⟩
    · intro i
      exact (Nat.cast_le.mpr (hEnds i).2).trans (G.upper i)
    · intro i
      exact (G.lower i).trans (add_le_add (Nat.cast_le.mpr (hEnds i).1) (le_refl _))
  refine ⟨D,hGeo,hw ▸ hW,hm ▸ hM,hC,hA,?_⟩
  let G' := hardOriginalGate x Y D.lo D.hi D.weak D.strict
  have hDom : (F.filter (hardOriginalGate x Y B.lo B.hi B.weak B.strict)).filter
      (fun z => hardOriginalCellIndex h z = cell) = (hardHBBoxDomain x D).filter G' := by
    refine hSupport.trans ?_
    change (hardOriginalDomain W (M.image (fun m => (m,1,1,1)))
      (Ioc (lo 0) (hi 0)) (Ioc (lo 1) (hi 1)) (Ioc (lo 2) (hi 2))).filter G' =
      (hardOriginalDomain (D.modulusPairs x) (D.shortProducts.image (fun m => (m,1,1,1)))
      (Ioc (lo 0) (hi 0)) (Ioc (lo 1) (hi 1)) (Ioc (lo 2) (hi 2))).filter G'
    rw [show D.modulusPairs x = W from hw,show D.shortProducts = M from hm]
  change (∑ z ∈ (F.filter (hardOriginalGate x Y B.lo B.hi B.weak B.strict)).filter
    (fun z => hardOriginalCellIndex h z = cell), hardHBBoxAtom x B longLog z) = _
  rw [hDom]
  calc
    _ = ∑ z ∈ (hardHBBoxDomain x D).filter G', hardHBBoxAtom x D longLog z := by
      apply sum_congr rfl
      intro z hz
      obtain ⟨hzW,hzM,_⟩ := hardHBBoxDomain_mem (mem_filter.mp hz).1
      exact (hardHBBoxAtom_restrict B x lo hi longLog z (hw ▸ hzW) (hm ▸ hzM)).symm
    _ = _ := by
      cases longLog
      · exact hardHBBoxAtom_eq_shortSum x Y D
      · exact hardHBBoxAtom_eq_longSum x Y D
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBMovingBoxEstimate -/
section
noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
variable {Tag Short : Type*}
section
theorem eventually_hardHBMovingDyadic_logSaving (hJoint : MovingData)
    {κ K₀ : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) (hK₀ : 1 ≤ K₀)
    (A aDiv b k : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∀ (Y t d a₀ a : ℝ) (hx : 1 ≤ x), x ≤ Y → Y ≤ 2*x →
      1/3 ≤ t → t ≤ 2/5 → d ≤ (2-4*t)/3-κ → a₀ ≤ t+κ/25 →
      1/3 ≤ a → a ≤ 2/5 →
      ∀ (B : HardHBOriginalLogBox Tag Short) (Q R : ℕ) (longLog : Bool),
      let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
      B.modulusPairs x ⊆ (Ioc Q (2*Q)) ×ˢ (Ico R (2*R)) →
      originalHardTypeIIILabelData x t d K₀ (B.modulusPairs x) →
      OriginalHardHBLogGeometry x a₀ κ K₀ B →
      (∀ w ∈ B.modulusPairs x, ∀ m ∈ B.shortProducts, ∀ n : ℕ, n ≠ 0 → m ∣ n →
        ‖B.modulusCoefficient x w‖*‖B.shortCoefficient P m‖ ≤
          (C₀*(Real.log x)^k)*(n.divisors.card : ℝ)^aDiv*((w.1*w.2).divisors.card : ℝ)^b) →
      ‖∑ z ∈ ((hardHBBoxDomain x B).filter (hardOriginalGate x Y B.lo B.hi B.weak B.strict)).filter
        (hardHBMovingAxisGate a), hardHBBoxAtom x B longLog z‖ ≤ C*x/(Real.log x)^A := by
  obtain ⟨J,Cedge,hCedge,hEdge⟩ := eventually_hardHBMovingAxis_staticBoxSum_logSaving A aDiv b (k+1)
    (C₀ := 2*C₀) (by positivity)
  let A' := A+8*(J+1)
  obtain ⟨CL,hCL,hLong⟩ := eventually_hardHBOriginalMarkedLog_logSaving hJoint
    (Tag := Tag) (Short := Short) hκ hκmax hK₀ A' aDiv b k hC₀
  obtain ⟨CS,hCS,hShort⟩ := eventually_originalHardTypeIII_logSaving hJoint hκ hκmax hK₀ A' aDiv b k hC₀
  have hConst : ∀ᶠ x : ℝ in atTop, K₀ ≤ x^(1/9 : ℝ) :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1/9 by norm_num)).eventually_ge_atTop K₀
  refine ⟨Cedge+(3+2*Real.log 4)^8*(CL+CS),by
    have hbase := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    positivity,?_⟩
  filter_upwards [hEdge,hLong,hShort,hConst,Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)]
    with x hEdgeX hLongX hShortX hK hlog
  intro Y t d a₀ a hx hXY hY ht ht' hd ha₀ ha ha' B Q R longLog
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let f (n : ℕ) := (roughCoprimeWeight P n : ℂ)
  let c := B.modulusCoefficient x
  let α (v : ℕ × ℕ × ℕ × ℕ) := B.shortCoefficient P v.1
  let T := hardHBBoxDomain x B
  let G := hardOriginalGate x Y B.lo B.hi B.weak B.strict
  dsimp only
  intro hBox hLabel hGeo hCoeff
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hlog₀ : 0 < Real.log x := zero_lt_one.trans_le hlog
  have hScale (e : ℝ) (he : e ≤ 8/9) : K₀*x^e ≤ x := calc
    _ ≤ x^(1/9 : ℝ)*x^e := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hx₀.le _)
    _ = x^(1/9+e) := (Real.rpow_add hx₀ _ _).symm
    _ ≤ x^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = x := Real.rpow_one x
  have hMod (w : ℕ × ℕ) (hw : w ∈ B.modulusPairs x) :
      0 < w.1*w.2 ∧ ((w.1*w.2 : ℕ) : ℝ) ≤ 4*x := by
    obtain ⟨hq,hr,_,_,_,hSize⟩ := hLabel w hw
    exact ⟨Nat.mul_pos hq.pos hr,hSize.trans ((hScale _ (by linarith)).trans (by linarith))⟩
  have hCoord (z : HardOriginalAtom) (hz : z ∈ T) (n : ℕ)
      (hn : n ∈ hardOriginalRefinedCoordinates z) : 0 < n ∧ (n : ℝ) ≤ 4*x := by
    obtain ⟨hW,hM,hUnit,h₀,h₁,h₂⟩ := hardHBBoxDomain_mem hz
    obtain ⟨hq,hr,_,_,_,_⟩ := hLabel z.1 hW
    have hq₁ : z.1.1 ≤ z.1.1*z.1.2 := by
      simpa only [mul_one] using Nat.mul_le_mul_left z.1.1 (show 1 ≤ z.1.2 from hr)
    have hqB : 0 < z.1.1 ∧ (z.1.1 : ℝ) ≤ 4*x :=
      ⟨hq.pos,(Nat.cast_le.mpr hq₁).trans (hMod _ hW).2⟩
    have hMB : 0 < z.2.1.1 ∧ (z.2.1.1 : ℝ) ≤ 4*x :=
      ⟨(hGeo.short _ hM).1,((hGeo.short _ hM).2.trans (hScale _ (by linarith))).trans (by linarith)⟩
    have hAxis (j : Fin 3) (n : ℕ) (hn : n ∈ Ioc (B.lo j) (B.hi j)) : 0 < n ∧ (n : ℝ) ≤ 4*x :=
      ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1,(Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans (hGeo.upper j)⟩
    have hOne : 0 < (1 : ℕ) ∧ ((1 : ℕ) : ℝ) ≤ 4*x := ⟨by decide,by push_cast; linarith⟩
    simp only [hardOriginalRefinedCoordinates,mem_insert,mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hqB
    · exact hMB
    · rw [show z.2.1.2.1 = 1 from congrArg (fun v : ℕ × ℕ × ℕ × ℕ => v.2.1) hUnit]
      exact hOne
    · rw [show z.2.1.2.2.1 = 1 from congrArg (fun v : ℕ × ℕ × ℕ × ℕ => v.2.2.1) hUnit]
      exact hOne
    · rw [show z.2.1.2.2.2 = 1 from congrArg (fun v : ℕ × ℕ × ℕ × ℕ => v.2.2.2) hUnit]
      exact hOne
    · exact hAxis 0 _ h₀
    · exact hAxis 1 _ h₁
    · exact hAxis 2 _ h₂
  have hf (n : ℕ) : ‖f n‖ ≤ 1 := by
    unfold f roughCoprimeWeight
    split_ifs <;> simp
  have hEnvelope (z : HardOriginalAtom) (hz : z ∈ T) (hg : G z) :
      ‖hardHBBoxAtom x B longLog z‖ ≤ ((2*C₀)*(Real.log x)^(k+1))*
        ((hardAssemblyAtomProduct z).divisors.card : ℝ)^aDiv*
        ((z.1.1*z.1.2).divisors.card : ℝ)^b*
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)) := by
    let n := hardAssemblyAtomProduct z
    let E := hardBandResidueWeight z.1 n+hardBandPrincipalWeight z.1 n
    let W₀ := (C₀*(Real.log x)^k)*(n.divisors.card : ℝ)^aDiv*((z.1.1*z.1.2).divisors.card : ℝ)^b
    obtain ⟨hw,hm,_⟩ := hardHBBoxDomain_mem hz
    have hn : 0 < n := Nat.cast_pos.mp (hx₀.trans hg.1.1)
    have hDiv : z.2.1.1 ∣ n := ⟨_,hardHBMovingAxis_atomProduct z⟩
    have hW₀ : ‖c z.1‖*‖α z.2.1‖ ≤ W₀ := hCoeff z.1 hw z.2.1.1 hm n hn.ne' hDiv
    have hWpos : 0 ≤ W₀ := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hW₀
    have hE : 0 ≤ E := by unfold E hardBandResidueWeight hardBandPrincipalWeight; split_ifs <;> positivity
    have hL : 1 ≤ 2*Real.log x := by linarith
    have hCommon : (2*Real.log x)*W₀*E = ((2*C₀)*(Real.log x)^(k+1))*
        (n.divisors.card : ℝ)^aDiv*((z.1.1*z.1.2).divisors.card : ℝ)^b*E := by
      dsimp only [W₀]
      rw [pow_succ]
      ring
    cases longLog
    · change ‖hardOriginalAtomWeight c α f f f z‖ ≤ _
      calc
        _ ≤ (‖c z.1‖*‖α z.2.1‖)*E := hardHBMovingAxis_originalAtom_norm_le c α f f f hf hf hf z
        _ ≤ W₀*E := mul_le_mul_of_nonneg_right hW₀ hE
        _ ≤ (2*Real.log x)*W₀*E := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hWpos hL) hE
        _ = _ := hCommon
    · change ‖hardHBMovingAxisLogWeight c α f f f B.logAxis z‖ ≤ _
      calc
        _ ≤ (2*Real.log x)*(‖c z.1‖*‖α z.2.1‖)*E :=
          hardHBMovingAxisLogWeight_norm_le hx hlog c α f f f hf hf hf B.logAxis z hn (hg.1.2.1.trans hY)
        _ ≤ (2*Real.log x)*W₀*E := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hW₀ (by positivity)) hE
        _ = _ := hCommon
  refine hEdgeX Y a B.lo B.hi B.weak B.strict (B.modulusPairs x) B.shortProducts
    (hardHBBoxAtom x B longLog) (CL+CS) (by positivity) hY ha ha' hMod hCoord hEnvelope ?_
  intro box _
  obtain ⟨D,hD,hDW,hDM,hDC,hDA,he⟩ := hardHBOriginalStaticCell_restrict
    (inv_pos.mpr (pow_pos hlog₀ J)) B hGeo box longLog
  change ‖∑ z ∈ (T.filter G).filter (fun z => hardOriginalCellIndex ((Real.log x)^J)⁻¹ z = box),
    hardHBBoxAtom x B longLog z‖ ≤ (CL+CS)*x/(Real.log x)^A'
  rw [he]
  have hBoxD := hDW.trans hBox
  have hLabelD (w) (hw : w ∈ D.modulusPairs x) := hLabel w (hDW hw)
  have hCoeffD (w) (hw : w ∈ D.modulusPairs x) (m) (hm : m ∈ D.shortProducts)
      (n) (hn : n ≠ 0) (hdiv : m ∣ n) :
      ‖D.modulusCoefficient x w‖*‖D.shortCoefficient P m‖ ≤
        (C₀*(Real.log x)^k)*(n.divisors.card : ℝ)^aDiv*((w.1*w.2).divisors.card : ℝ)^b := by
    rw [hDC w hw,hDA m hm]
    exact hCoeff w (hDW hw) m (hDM hm) n hn hdiv
  have hMono {C : ℝ} (hLe : C ≤ CL+CS) : C*x/(Real.log x)^A' ≤ (CL+CS)*x/(Real.log x)^A' :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hLe hx₀.le) (pow_nonneg hlog₀.le _)
  cases longLog
  · simp only [Bool.false_eq_true,if_false]
    rw [hardHBOriginalMarkedNoLongLogSum_eq_rawSum]
    by_cases hne : (D.modulusPairs x).Nonempty
    · exact (hShortX Y t d a₀ hx hXY hY ht ht' hd ha₀ Q R (D.modulusPairs x) D.shortProducts
        (D.modulusCoefficient x) (D.shortCoefficient P) D.lo D.hi D.weak D.strict
        hne hBoxD hLabelD hD.order hD.short hD.upper hD.lower hCoeffD).trans
          (hMono (le_add_of_nonneg_left hCL.le))
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simpa [hardAssemblyRoughRawSum,hardOriginalDomain] using
        (show (0 : ℝ) ≤ (CL+CS)*x/(Real.log x)^A' by positivity)
  · simp only [if_true]
    exact (hLongX Y t d a₀ hx hXY hY ht ht' hd ha₀ D Q R hBoxD hLabelD hD hCoeffD).trans
      (hMono (le_add_of_nonneg_right hCS.le))
end
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBMovingCofactor -/
section
noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
variable {Tag Short : Type*}
private theorem hardHBMovingCofactor_cap {x : ℝ} (hx : 1 ≤ x) (hlog : 1 ≤ Real.log x) :
    ((range (Nat.log 2 ⌊x⌋₊+1)).card : ℝ) ≤ (1+1/Real.log 2)*Real.log x := by
  let N := ⌊x⌋₊
  have hN : 0 < N := Nat.succ_le_iff.mp (Nat.le_floor (by simpa using hx))
  have hpow : (2 : ℝ)^(Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h := Real.log_le_log (by positivity : 0 < (2 : ℝ)^(Nat.log 2 N))
    (hpow.trans (Nat.floor_le (zero_le_one.trans hx)))
  have hidx : (Nat.log 2 N : ℝ)*Real.log 2 ≤ Real.log x := by
    simpa only [Real.log_pow] using h
  simp only [card_range,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ Real.log x/Real.log 2+Real.log x :=
      add_le_add ((le_div_iff₀ hlog2).mpr hidx) hlog
    _ = _ := by ring
private theorem hardHBMovingCofactor_sum (B : HardHBOriginalLogBox Tag Short)
    (x Y a : ℝ) (longLog : Bool) (N : ℕ)
    (hN : ∀ w ∈ B.modulusPairs x, w.2 ≤ N) :
    (∑ z ∈ ((hardHBBoxDomain x B).filter (hardOriginalGate x Y B.lo B.hi B.weak B.strict)).filter
      (hardHBMovingAxisGate a), hardHBBoxAtom x B longLog z) =
      ∑ j ∈ range (Nat.log 2 N+1),
        let D := B.cofactorBox j
        ∑ z ∈ ((hardHBBoxDomain x D).filter (hardOriginalGate x Y D.lo D.hi D.weak D.strict)).filter
          (hardHBMovingAxisGate a), hardHBBoxAtom x D longLog z := by
  let G := hardOriginalGate x Y B.lo B.hi B.weak B.strict
  let T := ((hardHBBoxDomain x B).filter G).filter (hardHBMovingAxisGate a)
  let R := range (Nat.log 2 N+1)
  let F := hardHBBoxAtom x B longLog
  let p (z : HardOriginalAtom) := hardHBCofactorDyadicIndex z.1.2
  have hMap (z : HardOriginalAtom) (hz : z ∈ T) : p z ∈ R := by
    have hw := (hardHBBoxDomain_mem (mem_filter.mp (mem_filter.mp hz).1).1).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hN z.1 hw)))
  change (∑ z ∈ T,F z) = _
  rw [← sum_fiberwise_of_maps_to hMap F]
  apply sum_congr rfl
  intro j _
  let D := B.cofactorBox j
  have hDom : T.filter (fun z => p z = j) =
      ((hardHBBoxDomain x D).filter G).filter (hardHBMovingAxisGate a) := by
    have hw : D.modulusPairs x = (B.modulusPairs x).filter (fun w => hardHBCofactorDyadicIndex w.2 = j) :=
      B.cofactorBox_modulusPairs x j
    ext z
    simp only [T,mem_filter]
    have hInner : z ∈ hardHBBoxDomain x D ↔ z ∈ hardHBBoxDomain x B ∧ p z = j := by
      unfold hardHBBoxDomain hardOriginalDomain
      rw [hw]
      simp only [mem_product,mem_filter,p]
      change (_ ∧ _) ↔ (_ ∧ _)
      tauto
    rw [hInner]
    tauto
  refine sum_congr hDom ?_
  intro z hz
  have hz' : z ∈ T.filter (fun z => p z = j) := hDom.symm ▸ hz
  have he := (mem_filter.mp hz').2
  change hardHBCofactorDyadicIndex z.1.2 = j at he
  have hC := (B.cofactorBox_modulusCoefficient x j z.1).trans (if_pos he)
  change F z = hardHBBoxAtom x D longLog z
  cases longLog <;>
    simp only [F,hardHBBoxAtom,Bool.false_eq_true,if_false,if_true,hardHBMovingAxisLogWeight,
      hardOriginalAtomWeight,show D.modulusCoefficient x z.1 = B.modulusCoefficient x z.1 from hC] <;> rfl
section
theorem eventually_hardHBMovingFirstMark_logSaving (hJoint : MovingData)
    {κ K₀ : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) (hK₀ : 1 ≤ K₀)
    (A aDiv b k : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∀ (Y t d a₀ a : ℝ) (hx : 1 ≤ x), x ≤ Y → Y ≤ 2*x →
      1/3 ≤ t → t ≤ 2/5 → d ≤ (2-4*t)/3-κ → a₀ ≤ t+κ/25 →
      1/3 ≤ a → a ≤ 2/5 →
      ∀ (B : HardHBOriginalLogBox Tag Short) (Q : ℕ) (longLog : Bool),
      let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
      (∀ w ∈ B.modulusPairs x, w.1 ∈ Ioc Q (2*Q)) →
      originalHardTypeIIILabelData x t d K₀ (B.modulusPairs x) →
      OriginalHardHBLogGeometry x a₀ κ K₀ B →
      (∀ w ∈ B.modulusPairs x, ∀ m ∈ B.shortProducts, ∀ n : ℕ, n ≠ 0 → m ∣ n →
        ‖B.modulusCoefficient x w‖*‖B.shortCoefficient P m‖ ≤
          (C₀*(Real.log x)^k)*(n.divisors.card : ℝ)^aDiv*((w.1*w.2).divisors.card : ℝ)^b) →
      ‖∑ z ∈ ((hardHBBoxDomain x B).filter (hardOriginalGate x Y B.lo B.hi B.weak B.strict)).filter
        (hardHBMovingAxisGate a), hardHBBoxAtom x B longLog z‖ ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,hMain⟩ := eventually_hardHBMovingDyadic_logSaving hJoint (Tag := Tag) (Short := Short)
    hκ hκmax hK₀ (A+1) aDiv b k hC₀
  let D := 1+1/Real.log 2
  have hD : 0 < D := by
    have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    dsimp only [D]
    positivity
  have hConst : ∀ᶠ x : ℝ in atTop, K₀ ≤ x^(1/9 : ℝ) :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1/9 by norm_num)).eventually_ge_atTop K₀
  refine ⟨D*C,mul_pos hD hC,?_⟩
  filter_upwards [hMain,hConst,Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hMainX hK hlog
  intro Y t d a₀ a hx hXY hY ht ht' hd ha₀ ha ha' B Q longLog
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  dsimp only
  intro hFirst hLabel hGeo hCoeff
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hlog₀ : 0 < Real.log x := zero_lt_one.trans_le hlog
  have hN (w : ℕ × ℕ) (hw : w ∈ B.modulusPairs x) : w.2 ≤ ⌊x⌋₊ := by
    obtain ⟨hq,_,_,_,_,hMod⟩ := hLabel w hw
    have hle : w.2 ≤ w.1*w.2 := by
      simpa only [one_mul] using (Nat.mul_le_mul_right w.2 (show 1 ≤ w.1 from hq.pos))
    apply Nat.le_floor
    calc
      (w.2 : ℝ) ≤ ((w.1*w.2 : ℕ) : ℝ) := by exact_mod_cast hle
      _ ≤ K₀*x^(t+d) := hMod
      _ ≤ x^(1/9 : ℝ)*x^(t+d) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = x^(1/9+(t+d)) := (Real.rpow_add hx₀ _ _).symm
      _ ≤ x^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith only [ht,hd,hκ])
      _ = _ := Real.rpow_one x
  have hEach (j : ℕ) :
      let B' := B.cofactorBox j
      ‖∑ z ∈ ((hardHBBoxDomain x B').filter (hardOriginalGate x Y B'.lo B'.hi B'.weak B'.strict)).filter
        (hardHBMovingAxisGate a), hardHBBoxAtom x B' longLog z‖ ≤ C*x/(Real.log x)^(A+1) := by
    let B' := B.cofactorBox j
    have hS : B'.modulusPairs x ⊆ B.modulusPairs x := by
      change (B.cofactorBox j).modulusPairs x ⊆ _
      rw [HardHBOriginalLogBox.cofactorBox_modulusPairs]
      exact filter_subset _ _
    refine hMainX Y t d a₀ a hx hXY hY ht ht' hd ha₀ ha ha' B' Q (2^j) longLog
      (B.cofactorBox_modulusPairs_subset (fun w hw => ⟨hFirst w hw,(hLabel w hw).2.1⟩))
      (fun w hw => hLabel w (hS hw)) (hGeo.cofactorBox j) ?_
    intro w hw m hm n hn hdiv
    have hj : hardHBCofactorDyadicIndex w.2 = j := by
      change w ∈ (B.cofactorBox j).modulusPairs x at hw
      rw [HardHBOriginalLogBox.cofactorBox_modulusPairs] at hw
      exact (mem_filter.mp hw).2
    rw [show B'.modulusCoefficient x w = B.modulusCoefficient x w from
      (B.cofactorBox_modulusCoefficient x j w).trans (if_pos hj)]
    exact hCoeff w (hS hw) m hm n hn hdiv
  rw [hardHBMovingCofactor_sum B x Y a longLog ⌊x⌋₊ hN]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range (Nat.log 2 ⌊x⌋₊+1), C*x/(Real.log x)^(A+1) := sum_le_sum fun j _ => hEach j
    _ = ((range (Nat.log 2 ⌊x⌋₊+1)).card : ℝ)*(C*x/(Real.log x)^(A+1)) := by simp [nsmul_eq_mul]
    _ ≤ (D*Real.log x)*(C*x/(Real.log x)^(A+1)) :=
      mul_le_mul_of_nonneg_right (hardHBMovingCofactor_cap hx hlog) (by positivity)
    _ = _ := by rw [pow_succ]; field_simp [hlog₀.ne']
end
end H1Tail.TypeIII
end
end

noncomputable section
open Finset Filter Real H1Tail.TypeIII
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators
namespace TailShortMoving

private theorem rough_product_eq (z : ℝ) :
    roughSiftingPrimeProduct z =
      ((range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<z)).prod id := by
  unfold roughSiftingPrimeProduct AnalyticNumberTheory.Mertens.primesUpTo
  apply Finset.prod_congr
  · ext p
    simp only [mem_filter]
    tauto
  · intro p _
    rfl


private def PrintedNoLongLog : Prop :=
  ∀ N b:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ Y t d a₀ a:ℝ,1≤x→x≤Y→Y≤2*x→1/3≤t→t≤2/5→d≤(2-4*t)/3-1/2000000→
  a₀≤t+1/50000000→1/3≤a→a≤2/5→
  ∀ (W:Finset (ℕ×ℕ))(M:Finset ℕ)(c:ℕ×ℕ→ℂ)(α:ℕ→ℂ)(Q:ℕ)
    (l u:Fin 3→ℕ)(E F:Finset (Fin 3×Fin 3))(i:Fin 3),
  (∀ p∈W,p.1∈Ioc Q (2*Q)∧p.1.Prime∧0<p.2∧Nat.Coprime 2 (p.1*p.2)∧
    x^t/2≤(p.1:ℝ)∧(p.1:ℝ)≤2*x^t∧((p.1*p.2:ℕ):ℝ)≤2*x^(t+d))→
  (∀ ij∈E∪F,ij.1≠ij.2)→(∀ m ∈ M,0 < m ∧ (m:ℝ)≤2*x^(1/2000000:ℝ))→
  (∀ j,(u j:ℝ)≤4*x∧x^(1-2*a₀)/2≤(l j:ℝ)+1)→
  (∀ p∈W,∀ m∈M,‖c p‖*‖α m‖≤20*(log x)^(1:ℕ)*(m.divisors.card:ℝ)^b)→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let g(n:ℕ):ℂ:=if n.Coprime P then 1 else 0;
  (∀ m,¬m.Coprime P→α m=0)→
  let T:=W×ˢ((M.image (fun m=>(m,1,1,1)))×ˢ(Ioc (l 0) (u 0)×ˢ(Ioc (l 1) (u 1)×ˢIoc (l 2) (u 2))));
  let V(p:(ℕ×ℕ)×((ℕ×ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ))):Fin 3→ℕ:=
    ![p.2.1.2.1*p.2.2.1,p.2.1.2.2.1*p.2.2.2.1,p.2.1.2.2.2*p.2.2.2.2];
  let n(p:(ℕ×ℕ)×((ℕ×ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ))):ℕ:=
    (p.2.1.1*p.2.1.2.1*p.2.1.2.2.1*p.2.1.2.2.2)*(p.2.2.1*p.2.2.2.1*p.2.2.2.2);
  let U:=T.filter (fun p=>(x<(n p:ℝ)∧(n p:ℝ)≤Y∧p.1.1^5≤(n p)^2∧n p<p.1.1^3)∧
    (∀ j,l j<V p j∧V p j≤u j)∧(∀ ij∈E,V p ij.1≤V p ij.2)∧(∀ ij∈F,V p ij.1<V p ij.2));
  ‖∑ p∈U.filter (fun p=>∀ j,(n p:ℝ)^(1-2*a)<(V p j:ℝ)∧((p.2.1.1*V p j:ℕ):ℝ)<(n p:ℝ)^a),
    let w:=p.1.1*p.1.2;
    c p.1*((g p.2.2.1*g p.2.2.2.1*g p.2.2.2.2)*
      (α p.2.1.1*((if (n p:ZMod w) = -2 then 1 else 0)-
      (if (n p).Coprime w then (w.totient:ℂ)⁻¹ else 0))))‖≤C*x/(log x)^N

private def PrintedLongLog : Prop :=
  ∀ N b:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ Y t d a₀ a:ℝ,1≤x→x≤Y→Y≤2*x→1/3≤t→t≤2/5→d≤(2-4*t)/3-1/2000000→
  a₀≤t+1/50000000→1/3≤a→a≤2/5→
  ∀ (W:Finset (ℕ×ℕ))(M:Finset ℕ)(c:ℕ×ℕ→ℂ)(α:ℕ→ℂ)(Q:ℕ)
    (l u:Fin 3→ℕ)(E F:Finset (Fin 3×Fin 3))(i:Fin 3),
  (∀ p∈W,p.1∈Ioc Q (2*Q)∧p.1.Prime∧0<p.2∧Nat.Coprime 2 (p.1*p.2)∧
    x^t/2≤(p.1:ℝ)∧(p.1:ℝ)≤2*x^t∧((p.1*p.2:ℕ):ℝ)≤2*x^(t+d))→
  (∀ ij∈E∪F,ij.1≠ij.2)→(∀ m ∈ M,0 < m ∧ (m:ℝ)≤2*x^(1/2000000:ℝ))→
  (∀ j,(u j:ℝ)≤4*x∧x^(1-2*a₀)/2≤(l j:ℝ)+1)→
  (∀ p∈W,∀ m∈M,‖c p‖*‖α m‖≤20*(log x)^(0:ℕ)*(m.divisors.card:ℝ)^b)→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let g(n:ℕ):ℂ:=if n.Coprime P then 1 else 0;
  (∀ m,¬m.Coprime P→α m=0)→
  let T:=W×ˢ((M.image (fun m=>(m,1,1,1)))×ˢ(Ioc (l 0) (u 0)×ˢ(Ioc (l 1) (u 1)×ˢIoc (l 2) (u 2))));
  let V(p:(ℕ×ℕ)×((ℕ×ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ))):Fin 3→ℕ:=
    ![p.2.1.2.1*p.2.2.1,p.2.1.2.2.1*p.2.2.2.1,p.2.1.2.2.2*p.2.2.2.2];
  let n(p:(ℕ×ℕ)×((ℕ×ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ))):ℕ:=
    (p.2.1.1*p.2.1.2.1*p.2.1.2.2.1*p.2.1.2.2.2)*(p.2.2.1*p.2.2.2.1*p.2.2.2.2);
  let U:=T.filter (fun p=>(x<(n p:ℝ)∧(n p:ℝ)≤Y∧p.1.1^5≤(n p)^2∧n p<p.1.1^3)∧
    (∀ j,l j<V p j∧V p j≤u j)∧(∀ ij∈E,V p ij.1≤V p ij.2)∧(∀ ij∈F,V p ij.1<V p ij.2));
  ‖∑ p∈U.filter (fun p=>∀ j,(n p:ℝ)^(1-2*a)<(V p j:ℝ)∧((p.2.1.1*V p j:ℕ):ℝ)<(n p:ℝ)^a),
    let w:=p.1.1*p.1.2;
    c p.1*((g p.2.2.1*g p.2.2.2.1*g p.2.2.2.2)*
      (α p.2.1.1*((if (n p:ZMod w) = -2 then 1 else 0)-
      (if (n p).Coprime w then (w.totient:ℂ)⁻¹ else 0))))*(log (V p i):ℂ)‖≤C*x/(log x)^N

private def PrintedMoving (longLog : Bool) : Prop :=
  if longLog then PrintedLongLog else PrintedNoLongLog
private theorem rough_coprime_complex (P n : ℕ) :
    (roughCoprimeWeight P n : ℂ) = if n.Coprime P then 1 else 0 := by
  unfold roughCoprimeWeight
  split_ifs <;> norm_num
open H1Tail.TypeIII
open MathlibNt.SieveTheory.LiLiuPrereqWF

private def printedBox (W : Finset (ℕ×ℕ)) (M : Finset ℕ) (c : ℕ×ℕ → ℂ) (α : ℕ → ℂ)
    (l u : Fin 3 → ℕ) (E F : Finset (Fin 3×Fin 3)) (i : Fin 3) :
    HardHBOriginalLogBox (ℕ×ℕ) ℕ where
  lo := l
  hi := u
  weak := E
  strict := F
  logAxis := i
  tags := W
  mark := Prod.fst
  extra := fun _ => 1
  sieve := Prod.snd
  sieveWeight := c
  shorts := M
  shortProduct := id
  shortWeight := α

private theorem in_tail_band {x Y : ℝ} (hx : 1 ≤ x) (hY : Y ≤ 2*x)
    {n q : ℕ} (hq : q.Prime) (hs : originalTypeIIIHardShell x Y n q) :
    q ∈ H1Tail.tailPrimeBand x := by
  obtain ⟨hxn,hnY,h5,h3⟩ := hs
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq.pos
  have hq5 : (q:ℝ)^5 ≤ (2*x)^2 := by
    have h : (q:ℝ)^5 ≤ (n:ℝ)^2 := by exact_mod_cast h5
    exact h.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (hnY.trans hY) 2)
  have hq2 : (q:ℝ)^2 ≤ (q:ℝ)^5 := pow_le_pow_right₀ hq₁ (by decide)
  have hqX : (q:ℝ) ≤ 2*x := by
    exact (sq_le_sq₀ (Nat.cast_nonneg _) (by linarith only [hx])).mp (hq2.trans hq5)
  have hq3 : x < (q:ℝ)^3 := hxn.trans (by exact_mod_cast h3)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_floor (by linarith only [hqX])⟩,hq,hq3,hq5⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
theorem moving_bound (hJoint : MovingData) (L:Bool) :
    ∀ N b:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ Y t d a₀ a:ℝ,1≤x→x≤Y→Y≤2*x→1/3≤t→t≤2/5→d≤(2-4*t)/3-1/2000000→
  a₀≤t+1/50000000→1/3≤a→a≤2/5→
  ∀ (W:Finset (ℕ×ℕ))(M:Finset ℕ)(c:ℕ×ℕ→ℂ)(α:ℕ→ℂ)(Q:ℕ)
  (l u:Fin 3→ℕ)(E F:Finset (Fin 3×Fin 3))(i:Fin 3),
  (∀ p∈W,p.1∈Ioc Q (2*Q)∧p.1.Prime∧0<p.2∧Nat.Coprime 2 (p.1*p.2)∧
  x^t/2≤(p.1:ℝ)∧(p.1:ℝ)≤2*x^t∧((p.1*p.2:ℕ):ℝ)≤2*x^(t+d))→
  (∀ ij∈E∪F,ij.1≠ij.2)→(∀ m ∈ M,0 < m ∧ (m:ℝ)≤2*x^(1/2000000:ℝ))→
  (∀ j,(u j:ℝ)≤4*x∧x^(1-2*a₀)/2≤(l j:ℝ)+1)→
  (∀ p∈W,∀ m∈M,‖c p‖*‖α m‖≤20*(log x)^(if L then (0:ℕ) else 1)*(m.divisors.card:ℝ)^b)→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let g(n:ℕ):ℂ:=if n.Coprime P then 1 else 0;
  (∀ m,¬m.Coprime P→α m=0)→
  let T:=W×ˢ((M.image (fun m=>(m,1,1,1)))×ˢ(Ioc (l 0) (u 0)×ˢ(Ioc (l 1) (u 1)×ˢIoc (l 2) (u 2))));
  let V(p:(ℕ×ℕ)×((ℕ×ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ))):Fin 3→ℕ:=
  ![p.2.1.2.1*p.2.2.1,p.2.1.2.2.1*p.2.2.2.1,p.2.1.2.2.2*p.2.2.2.2];
  let n(p:(ℕ×ℕ)×((ℕ×ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ))):ℕ:=
  (p.2.1.1*p.2.1.2.1*p.2.1.2.2.1*p.2.1.2.2.2)*(p.2.2.1*p.2.2.2.1*p.2.2.2.2);
  let U:=T.filter (fun p=>(x<(n p:ℝ)∧(n p:ℝ)≤Y∧p.1.1^5≤(n p)^2∧n p<p.1.1^3)∧
  (∀ j,l j<V p j∧V p j≤u j)∧(∀ ij∈E,V p ij.1≤V p ij.2)∧(∀ ij∈F,V p ij.1<V p ij.2));
  ‖∑ p∈U.filter (fun p=>∀ j,(n p:ℝ)^(1-2*a)<(V p j:ℝ)∧((p.2.1.1*V p j:ℕ):ℝ)<(n p:ℝ)^a),
  let w:=p.1.1*p.1.2;
  let s:=c p.1*((g p.2.2.1*g p.2.2.2.1*g p.2.2.2.2)*
  (α p.2.1.1*((if (n p:ZMod w) = -2 then 1 else 0)-
  (if (n p).Coprime w then (w.totient:ℂ)⁻¹ else 0)))); if L then s*(log (V p i):ℂ) else s‖≤C*x/(log x)^N := by
  classical
  all_goals
    intro N b
    obtain ⟨C,hC,hAt⟩ := eventually_hardHBMovingFirstMark_logSaving hJoint
      (Tag := ℕ×ℕ) (Short := ℕ) (κ := 1/2000000) (K₀ := 2)
      (by norm_num) (by norm_num) (by norm_num) N b 0 (if L then 0 else 1) (C₀ := 20) (by norm_num)
    refine ⟨C,hC,?_⟩
    filter_upwards [hAt] with x hAt
    intro Y t d a₀ a hx hXY hY ht ht' hd ha₀ ha ha' W M c α Q l u E F i hW hEF hM hRange hCap
      z P g hRough T V n U
    let B := printedBox W M c α l u E F i
    have hPairs : B.modulusPairs x = W.filter (fun q : ℕ×ℕ => q.1 ∈ H1Tail.tailPrimeBand x) := by
      change (W.filter (fun q => q.1 ∈ H1Tail.tailPrimeBand x)).image (fun q => (q.1,1*q.2)) = _
      rw [show (fun q : ℕ×ℕ => (q.1,1*q.2)) = id by
        funext q
        rcases q with ⟨n,m⟩
        simp]
      exact Finset.image_id
    have hProducts : B.shortProducts = M := by
      simp only [B,printedBox,HardHBOriginalLogBox.shortProducts,Finset.image_id]
    have hWeight (p : ℕ×ℕ) (hp : p ∈ B.modulusPairs x) : B.modulusCoefficient x p = c p := by
      rw [hPairs] at hp
      have hFilter : (B.tailTags x).filter (fun v => B.modulusPair v = p) = {p} := by
        ext v
        have hv : B.modulusPair v = v := by rcases v with ⟨n,m⟩; simp [B,printedBox,HardHBOriginalLogBox.modulusPair]
        simp only [mem_filter,mem_singleton,hv]
        exact ⟨fun h => h.2,fun h => h.symm ▸ ⟨by simpa only [B,printedBox,HardHBOriginalLogBox.tailTags] using hp,rfl⟩⟩
      rw [HardHBOriginalLogBox.modulusCoefficient,hFilter,sum_singleton]
      rfl
    have hPrime : roughSiftingPrimeProduct (roughSiftingThreshold x) = P := by
      rw [rough_product_eq]
      dsimp only [P, z, roughSiftingThreshold]
      apply Finset.prod_congr
      · ext p
        simp only [Finset.mem_filter] <;> exact Finset.mem_filter
      · intro p hp
        rfl
    have hShort (m : ℕ) (hm : m ∈ M) :
        B.shortCoefficient (roughSiftingPrimeProduct (roughSiftingThreshold x)) m = α m := by
      have hFilter : B.shorts.filter (fun s => B.shortProduct s = m) = {m} := by
        ext v
        simp only [B,printedBox,id_eq,mem_filter,mem_singleton]
        exact ⟨fun h => h.2,fun h => h.symm ▸ ⟨hm,rfl⟩⟩
      rw [HardHBOriginalLogBox.shortCoefficient,hFilter,sum_singleton,hPrime]
      change α m*(roughCoprimeWeight P m:ℂ) = α m
      rw [rough_coprime_complex]
      by_cases hm' : m.Coprime P
      · rw [if_pos hm',mul_one]
      · rw [if_neg hm',hRough m hm',mul_zero]
    have hFirst (p : ℕ×ℕ) (hp : p ∈ B.modulusPairs x) : p.1 ∈ Ioc Q (2*Q) :=
      (hW p (mem_filter.mp (hPairs ▸ hp)).1).1
    have hLabel : originalHardTypeIIILabelData x t d 2 (B.modulusPairs x) := by
      intro p hp
      exact (hW p (mem_filter.mp (hPairs ▸ hp)).1).2
    have hGeo : OriginalHardHBLogGeometry x a₀ (1/2000000) 2 B :=
      ⟨hEF,fun m hm => hM m (hProducts ▸ hm),fun j => (hRange j).1,fun j => (hRange j).2⟩
    have ha₀' : a₀ ≤ t+(1/2000000:ℝ)/25 := by
      rw [show (1/2000000:ℝ)/25 = 1/50000000 by norm_num]
      exact ha₀
    have hh := hAt Y t d a₀ a hx hXY hY ht ht' hd ha₀' ha ha'
      B Q L hFirst hLabel hGeo (by
        intro p hp m hm k hk hDiv
        rw [hWeight p hp,hShort m (hProducts ▸ hm),pow_zero,mul_one]
        have hCard : (m.divisors.card:ℝ) ≤ (k.divisors.card:ℝ) :=
          Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hk hDiv))
        exact (hCap p (mem_filter.mp (hPairs ▸ hp)).1 m (hProducts ▸ hm)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hCard b)
            (mul_nonneg (by norm_num) (pow_nonneg (log_nonneg hx) _))))
    let X := (hardHBBoxDomain x B).filter (hardOriginalGate x Y l u E F)
    have hDom (p : HardOriginalAtom) : p ∈ X ↔ p ∈ U := by
      have hKeep (hp : p.1 ∈ W) (hg : hardOriginalGate x Y l u E F p) :
          p.1.1 ∈ H1Tail.tailPrimeBand x :=
        in_tail_band hx hY (hW p.1 hp).2.1 hg.1
      simp only [X,hardHBBoxDomain,hardOriginalDomain,hPairs,hProducts,U,T,mem_filter,mem_product]
      exact ⟨fun ⟨⟨⟨hw,_⟩,ht⟩,hg⟩ => ⟨⟨hw,ht⟩,hg⟩,
        fun ⟨⟨hw,ht⟩,hg⟩ => ⟨⟨⟨hw,hKeep hw hg⟩,ht⟩,hg⟩⟩
    have hDomain : X = U := Finset.ext hDom
    change ‖∑ p ∈ X.filter (hardHBMovingAxisGate a), hardHBBoxAtom x B L p‖ ≤ _ at hh
    refine le_trans ?_ hh
    apply le_of_eq
    congr 1
    refine sum_congr ?_ ?_
    · ext p
      simp only [hDomain,mem_filter]
      rfl
    · intro p hp
      have hX := (mem_filter.mp hp).1
      obtain ⟨hpW,hpM,_⟩ := hardHBBoxDomain_mem (mem_filter.mp hX).1
      have hw := hWeight p.1 hpW
      have hm := hShort p.2.1.1 (hProducts ▸ hpM)
      rw [hPrime] at hm
      have hi : B.logAxis = i := rfl
      simp only [hardHBBoxAtom,hardHBMovingAxisLogWeight,hardOriginalAtomWeight,hw,hm,hi,
        hardAssemblyAtomProduct,hardOriginalProduct,hardAssemblyOriginalFreeFactors,
        roughShortTupleProduct,rough_coprime_complex,hPrime,g,n,V]
      <;> rfl
end TailShortMoving
end
end TypeIIIMovingJoint
open Filter Finset Real
open scoped Classical Topology BigOperators

open Filter Finset Real
open scoped Classical Topology BigOperators SchwartzMap FourierTransform

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7500000 in
theorem exactMovingFromRealizedReplacementAndCells :
  (∀ η:ℝ,0<η→∀ A a b k:ℕ,∀ B:ℝ,0≤B→∃ C>0,∀ᶠ x:ℝ in atTop,
    ∀ (ι:Type)(T:Finset ι)(n:ι→ℕ)(F G:ι→ℂ),
    let z:=x^(1/log (log x));
    let P:=((range (⌊z⌋₊+1)).filter Nat.Prime |>.filter (fun p:ℕ=>(p:ℝ)<z)).prod id;
    let E:=(P.divisors.filter (fun d=>⌊x^η⌋₊<d)).biUnion (fun d=>(Ioc 0 ⌊2*x⌋₊).filter (fun n=>d∣n));
    (∀ i∈T,n i∉E→F i=G i)→
    (∀ m∈E,(∑ i∈T.filter (fun j=>n j=m),‖F i-G i‖)≤
    (B*(log x)^k)*((m.divisors.card:ℝ)^a*((m+2).divisors.card:ℝ)^b))→
    ‖(∑ i∈T,F i)-(∑ i∈T,G i)‖≤C*x/(log x)^A) →
  (∀ κ K E e r:ℝ,0<κ→κ≤1/1000→2≤K→2≤E→0≤e→0≤r→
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
    (if n.Coprime w then (w.totient:ℂ)⁻¹ else 0))*(f 0 h*(f 1 i*f 2 j)))‖≤C*x/(log x)^A) →
    ∀ L:Bool,∀ N b:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
    ∀ Y t d a₀ a:ℝ,1≤x→x≤Y→Y≤2*x→1/3≤t→t≤2/5→d≤(2-4*t)/3-1/2000000→
    a₀≤t+1/50000000→1/3≤a→a≤2/5→
    ∀ (W:Finset (ℕ×ℕ))(M:Finset ℕ)(c:ℕ×ℕ→ℂ)(α:ℕ→ℂ)(Q:ℕ)
    (l u:Fin 3→ℕ)(E F:Finset (Fin 3×Fin 3))(i:Fin 3),
    (∀ p∈W,p.1∈Ioc Q (2*Q)∧p.1.Prime∧0<p.2∧Nat.Coprime 2 (p.1*p.2)∧
    x^t/2≤(p.1:ℝ)∧(p.1:ℝ)≤2*x^t∧((p.1*p.2:ℕ):ℝ)≤2*x^(t+d))→
    (∀ ij∈E∪F,ij.1≠ij.2)→(∀ m ∈ M,0 < m ∧ (m:ℝ)≤2*x^(1/2000000:ℝ))→
    (∀ j,(u j:ℝ)≤4*x∧x^(1-2*a₀)/2≤(l j:ℝ)+1)→
    (∀ p∈W,∀ m∈M,‖c p‖*‖α m‖≤20*(log x)^(if L then (0:ℕ) else 1)*(m.divisors.card:ℝ)^b)→
    let z:=x^(1/log (log x));
    let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
    let g(n:ℕ):ℂ:=if n.Coprime P then 1 else 0;
    (∀ m,¬m.Coprime P→α m=0)→
    let T:=W×ˢ((M.image (fun m=>(m,1,1,1)))×ˢ(Ioc (l 0) (u 0)×ˢ(Ioc (l 1) (u 1)×ˢIoc (l 2) (u 2))));
    let V(p:(ℕ×ℕ)×((ℕ×ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ))):Fin 3→ℕ:=
    ![p.2.1.2.1*p.2.2.1,p.2.1.2.2.1*p.2.2.2.1,p.2.1.2.2.2*p.2.2.2.2];
    let n(p:(ℕ×ℕ)×((ℕ×ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ))):ℕ:=
    (p.2.1.1*p.2.1.2.1*p.2.1.2.2.1*p.2.1.2.2.2)*(p.2.2.1*p.2.2.2.1*p.2.2.2.2);
    let U:=T.filter (fun p=>(x<(n p:ℝ)∧(n p:ℝ)≤Y∧p.1.1^5≤(n p)^2∧n p<p.1.1^3)∧
    (∀ j,l j<V p j∧V p j≤u j)∧(∀ ij∈E,V p ij.1≤V p ij.2)∧(∀ ij∈F,V p ij.1<V p ij.2));
    ‖∑ p∈U.filter (fun p=>∀ j,(n p:ℝ)^(1-2*a)<(V p j:ℝ)∧((p.2.1.1*V p j:ℕ):ℝ)<(n p:ℝ)^a),
    let w:=p.1.1*p.1.2;
    let s:=c p.1*((g p.2.2.1*g p.2.2.2.1*g p.2.2.2.2)*
    (α p.2.1.1*((if (n p:ZMod w) = -2 then 1 else 0)-
    (if (n p).Coprime w then (w.totient:ℂ)⁻¹ else 0)))); if L then s*(log (V p i):ℂ) else s‖≤C*x/(log x)^N := by
  intro replace cell
  let hJoint : TypeIIIMovingJoint.MovingData := ⟨replace,cell⟩
  exact TypeIIIMovingJoint.TailShortMoving.moving_bound hJoint

open Filter Finset Real
open scoped Classical BigOperators Topology ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2_H1_R1_H1_R1.H3 := by
  intro replace cell
  exact ShortMoving127.uniform_of_estimate
    (exactMovingFromRealizedReplacementAndCells replace cell)
