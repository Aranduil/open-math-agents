import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace HBLayer36
open Filter Finset Real
open ArithmeticFunction (vonMangoldt)
open scoped Classical Topology BigOperators FourierTransform ContDiff SchwartzMap Interval
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
private def previousEstimate : Prop :=
  (∃ a>(0:ℝ),∀ A>(0:ℝ),∃ C>(0:ℝ),∀ {d:ℕ} [NeZero d] (χ:DirichletCharacter ℂ d),χ≠1→∀ {y:ℕ},2≤y→(d:ℝ)≤(log y)^A→‖∑ n∈Icc 1 y,(vonMangoldt n:ℂ)*χ (n:ZMod d)‖≤C*((y:ℝ)*exp (-(a*sqrt (log y))))) →
  let AF:=ArithmeticFunction ℝ;
 ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→
 ∃ C>0,∀ᶠ x:ℝ in atTop,
 let l:=(2-4*a)/3-1/1000000
 let S:=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)
 let V(f:AF)(Q:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤Q
 ∀ w:AF,V w (x^l)→(∃ Q:Finset ℕ,2∉Q∧∀ n,w n≠0→n.primeFactors⊆Q)→
 (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^l→∃ f g,V f Q∧V g R∧w=f*g)→
 ∀ j:ℕ,∀ y∈Set.Icc x (2*x),let z:=x^(1/log (log x));
 let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
 let K(k:ℕ):=∑ q∈S.filter (fun q=>Nat.log 2 (q-1)=j),if q^5≤k^2∧k<q^3 then
 ∑ d∈(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2),
 w d*((if q*d∣k+2 then (1:ℝ) else 0)-(if k.Coprime (q*d) then ((q*d).totient:ℝ)⁻¹ else 0))
 else 0;
 let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (List.cons p.1)));
 let a':=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50);
 let G:AF:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:AF) n else 0,by simp⟩;
 let Q(k:ℕ)(L:List ℕ):=(range L.length).powerset.filter (fun I=>
 ⌈(k:ℝ)^a'⌉₊≤I.prod (fun i=>L[i]!)∧I.prod (fun i=>L[i]!)≤⌊(k:ℝ)^(1-a')⌋₊);
 let U(k:ℕ)(L:List ℕ):=∃ i∈range L.length,⌊(k:ℝ)^(1-a')⌋₊<L[i]!;
 let R(k:ℕ)(L:List ℕ):=((range L.length).filter (fun i=>L[i]!≤⌊(k:ℝ)^(1-2*a')⌋₊)).prod (fun i=>L[i]!);
 let B(k:ℕ):=∑ o:Fin 6,∑ L∈(T (2*(o.val+1)) k).filter (fun L=>(¬(Q k L).Nonempty∧¬U k L)∧¬(R k L≤⌊x^(1/2000000:ℝ)⌋₊)),
 (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((List.replicate (o.val+1) G++List.replicate o.val (ζ:AF)++[ArithmeticFunction.log]).zipWith
 (fun (g:AF) p=>g p) L).prod;
 (1/3+13/(25*2000000):ℝ)<a'→|∑ k∈(Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime P),B k*K k|≤C*x/(log x)^3
open ArithmeticFunction (vonMangoldt)
open Finset Real
/-!
The large-short Type III prefix from squarefree and nonsquarefree rectangles.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace BombieriVinogradov.PrimeCountingConversion
end BombieriVinogradov.PrimeCountingConversion
namespace BombieriVinogradov.VaughanIdentity
end BombieriVinogradov.VaughanIdentity
namespace BombieriVinogradov.WeightedBombieriVinogradov
end BombieriVinogradov.WeightedBombieriVinogradov
namespace H1AWu
end H1AWu
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1LowTail
end H1LowTail
namespace H1ShellCounts
end H1ShellCounts
namespace H1Tail.Flow
end H1Tail.Flow
namespace H1Tail.Flow.PrimeBox
end H1Tail.Flow.PrimeBox
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Tail.WuGrid.Fixed
end H1Tail.WuGrid.Fixed
namespace H1Transfer
end H1Transfer
namespace H1Transfer.TwoDivisor
end H1Transfer.TwoDivisor
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
end MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
namespace TwinH2
end TwinH2
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
namespace TwinH2.Linnik
end TwinH2.Linnik
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
private def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k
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
    rw [pow_one, pow_succ] ]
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
theorem sum_fouvryTau_div_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n) ≤ (1 + Real.log x) ^ k := by
  have heq : reciprocalSum ⌊x⌋₊ = (harmonic ⌊x⌋₊ : ℝ) := by
    have hI : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
      ext; simp only [mem_Ioc, mem_Icc]; omega
    simp [reciprocalSum, harmonic_eq_sum_Icc, hI]
  exact (sum_reciprocalTau_le k ⌊x⌋₊).trans
    (pow_le_pow_left₀ (reciprocalSum_nonneg _)
      (heq ▸ harmonic_floor_le_one_add_log x hx) _)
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
theorem sum_fouvryTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * (1 + Real.log N) ^ k := by
  refine (sum_fouvryTau_le_harmonic k N).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (reciprocalSum_nonneg _) (reciprocalSum_le_log _) _) (by positivity)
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
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDispersion -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
private def bilinearDiscrepancy (M N : Finset ℕ) (α β : ℕ → ℝ) (a : ℤ) (q : ℕ) : ℝ :=
  (∑ m ∈ M, ∑ n ∈ N,
      if Int.ModEq q ((m : ℤ) * n) a then α m * β n else 0) -
    (∑ m ∈ M, ∑ n ∈ N, if (m * n).Coprime q then α m * β n else 0) /
      (q.totient : ℝ)
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- AnalyticNumberTheory.Mertens.Basic -/
section
namespace AnalyticNumberTheory.Mertens
open Finset Real
private def primesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime
end AnalyticNumberTheory.Mertens
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFCommon -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
open LiLiuPrereqWFBoxAllocation
private def SupportedAt (f : ArithmeticFunction ℝ) (Q : ℝ) : Prop :=
  ∀ n : ℕ, f n ≠ 0 → (n : ℝ) ≤ Q
private def BoundedOne (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n : ℕ, |f n| ≤ 1
private def WellFactorable (f : ArithmeticFunction ℝ) (Q : ℝ) : Prop :=
  1 ≤ Q ∧ BoundedOne f ∧ SupportedAt f Q ∧
    ∀ Q₁ Q₂ : ℝ, 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ = Q →
      ∃ a b : ArithmeticFunction ℝ,
        BoundedOne a ∧ SupportedAt a Q₁ ∧
        BoundedOne b ∧ SupportedAt b Q₂ ∧ f = a * b
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSeparated -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
private def PrimeSupported (B : Finset ℕ) (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n, f n ≠ 0 → n.primeFactors ⊆ B
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- BombieriVinogradov.Definitions.VaughanIdentity -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanIdentity
open ArithmeticFunction
private def truncateLE {R : Type*} [Zero R] (a : ArithmeticFunction R)
    (cutoff : Nat) : ArithmeticFunction R :=
  ⟨fun n => if n <= cutoff then a n else 0, by simp⟩
@[simp]
theorem truncateLE_apply {R : Type*} [Zero R]
    (a : ArithmeticFunction R) (cutoff n : Nat) :
    truncateLE a cutoff n = if n <= cutoff then a n else 0 := rfl
private def moebiusHead (v : Nat) : ArithmeticFunction Real :=
  truncateLE (ArithmeticFunction.moebius : ArithmeticFunction Real) v
end BombieriVinogradov.VaughanIdentity
end
end
/- H1AWuPrimeAngularMass -/
section
open Finset Filter Real Set H1Transfer
open scoped Interval Topology
namespace H1AWu
noncomputable section
private def chenAngle (x u : ℝ) (p : ℕ) : ℝ := log (p : ℝ)/(u*log x)
theorem rpow_chenAngle {x u : ℝ} {p : ℕ} (hx : 1 < x) (hu : 0 < u) (hp : 0 < p) :
    x^(u*chenAngle x u p) = (p : ℝ) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  rw [rpow_def_of_pos (zero_lt_one.trans hx)]
  have he : log x*(u*chenAngle x u p) = log (p : ℝ) := by
    unfold chenAngle
    field_simp [hu.ne',(log_pos hx).ne']
  rw [he,exp_log hp']
end
end H1AWu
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
/- H1TailRevisedInterior -/
section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2
open scoped Topology
namespace H1Tail
private def tailInteriorPrimeBand (x : ℝ) : Finset ℕ :=
  (tailPrimeBand x).filter (fun q : ℕ => 2*x < (q : ℝ)^3 ∧ (q : ℝ)^5 ≤ x^2)
end H1Tail
end
end
/- H1WuUniformTail -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology Interval
namespace H1Tail.Uniform
private def level (t : ℝ) : ℝ := (2-4*t)/3-1/1000000
private def markTime (x : ℝ) (q : ℕ) : ℝ := chenAngle x 1 q
end H1Tail.Uniform
end
end
/- H1WuRootTransfer -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology
namespace H1Tail.Uniform
private def box (x a b : ℝ) : Finset ℕ :=
  (tailInteriorPrimeBand x).filter fun q => a < markTime x q ∧ markTime x q ≤ b
end H1Tail.Uniform
end
end
/- H1WuRootMarks -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer H1AWu H1Tail.WuGrid.Fixed
open scoped Topology
namespace H1Tail.Uniform
private def bottom (x a : ℝ) := max (x^a) ((2*x)^(1/3 : ℝ))
theorem box_interval {x a b : ℝ} (hx : 1 < x) (hb : b ≤ 2/5) :
    box x a b = (Ioc ⌊bottom x a⌋₊ ⌊x^b⌋₊).filter Nat.Prime := by
  have hx₀ := zero_lt_one.trans hx
  have hbot : 0 ≤ bottom x a := le_max_of_le_left (rpow_nonneg hx₀.le _)
  have ht : 0 < (2*x)^(1/3 : ℝ) := by positivity
  have he : ((2*x)^(1/3 : ℝ))^3 = 2*x := by
    rw [← rpow_natCast,← rpow_mul (by positivity : 0 ≤ 2*x)]
    norm_num
  have hxb : x^b ≤ x := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le (by linarith : b ≤ 1)
  have h5 : (x^b)^5 ≤ x^2 := by
    rw [← rpow_natCast,← rpow_mul hx₀.le,← rpow_two]
    exact rpow_le_rpow_of_exponent_le hx.le (by push_cast; linarith)
  have htq {q : ℕ} (hq : q.Prime) : x^(markTime x q) = (q : ℝ) := by
    simpa only [one_mul,markTime] using rpow_chenAngle hx zero_lt_one hq.pos
  ext q
  rw [box,mem_filter,mem_filter,mem_Ioc,Nat.floor_lt hbot,Nat.le_floor_iff (rpow_nonneg hx₀.le _)]
  constructor
  · rintro ⟨hQ,ha,hb'⟩
    obtain ⟨hh,h₃,_⟩ := mem_filter.mp hQ
    have hq := (mem_filter.mp hh).2.1
    refine ⟨⟨max_lt ?_ ?_,?_⟩,hq⟩
    · exact (rpow_lt_rpow_of_exponent_lt hx ha).trans_eq (htq hq)
    · apply lt_of_not_ge
      intro h
      have h' := pow_le_pow_left₀ (Nat.cast_nonneg q) h 3
      linarith only [h',he,h₃]
    · exact (htq hq).symm.le.trans (rpow_le_rpow_of_exponent_le hx.le hb')
  · rintro ⟨⟨hlo,hhi⟩,hq⟩
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hlo
    have h₃ : 2*x < (q : ℝ)^3 := he.symm.trans_lt (pow_lt_pow_left₀ h₂ ht.le (by decide))
    have h₅ := (pow_le_pow_left₀ (Nat.cast_nonneg q) hhi 5).trans h5
    have hN : q ≤ ⌊2*x+2⌋₊ := Nat.le_floor ((hhi.trans hxb).trans (by linarith))
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hN⟩,hq,
      by linarith only [h₃,hx₀],h₅.trans (pow_le_pow_left₀ hx₀.le (by linarith) _)⟩,h₃,h₅⟩,
      (rpow_lt_rpow_left_iff hx).mp (h₁.trans_eq (htq hq).symm),
      (rpow_le_rpow_left_iff hx).mp ((htq hq).le.trans hhi)⟩
end H1Tail.Uniform
end
end
/- H1WuPaths -/
section
noncomputable section
open Filter Finset Real H1AWu H1Transfer H1Head.Pascadi H1Tail.WuGrid.Fixed
open scoped Topology
namespace H1Tail.Flow
private structure Band where
  a : ℝ
  b : ℝ
  lo : 1/3 ≤ a
  lt : a < b
  hi : b ≤ 2/5
  narrow : b-a ≤ 1/100000000
end H1Tail.Flow
end
end
/- H1WuFoldWeights -/
section
noncomputable section
open ArithmeticFunction Finset Real H1AWu H1Transfer H1ShellCounts TwinH2
open H1Head.Pascadi MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Tail.Flow
private def OddSupport (f : ArithmeticFunction ℝ) : Prop :=
  ∃ P : Finset ℕ, 2 ∉ P ∧ PrimeSupported P f
end H1Tail.Flow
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
private def roughSiftingThreshold (x : ℝ) : ℝ :=
  x ^ (1 / Real.log (Real.log x))
private def hardBandResidueWeight (qr : ℕ × ℕ) (n : ℕ) : ℝ :=
  if (n : ZMod (qr.1*qr.2)) = -2 then 1 else 0
private def hardBandPrincipalWeight (qr : ℕ × ℕ) (n : ℕ) : ℝ :=
  if n.Coprime (qr.1*qr.2) then ((qr.1*qr.2).totient : ℝ)⁻¹ else 0
private def roughShortTupleProduct (v : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  v.1 * v.2.1 * v.2.2.1 * v.2.2.2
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
private def originalLogCellIndex (h : ℝ) (n : ℕ) : ℕ :=
  ⌊Real.log (n : ℝ) / Real.log (1+h)⌋₊
private def hardOriginalProduct (v : ℕ × ℕ × ℕ × ℕ) (k : ℕ × ℕ × ℕ) : ℕ :=
  roughShortTupleProduct v * (k.1*k.2.1*k.2.2)
private def hardOriginalCellAxis (h : ℝ) (L : Finset ℕ) (j : ℕ) : Finset ℕ :=
  L.filter fun n => originalLogCellIndex h n = j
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
private abbrev HardHBOrderSixShort (order : Fin 4) :=
  (Fin (order.val+3) → ℕ) × (Fin order.val → ℕ)
private def hardHBOrderSixShortProduct {order : Fin 4} (a : HardHBOrderSixShort order) : ℕ :=
  (∏ k : Fin (order.val+3), a.1 k) * (∏ k : Fin order.val, a.2 k)
private def hardHBOrderSixCoefficient (j : ℕ) : ℂ :=
  (-1 : ℂ)^(j-1) * (Nat.choose 6 j : ℂ)
private def hardHBOrderSixShortWeight (y : ℕ) {order : Fin 4} (a : HardHBOrderSixShort order) : ℂ :=
  hardHBOrderSixCoefficient (order.val+3) *
    ∏ k : Fin (order.val+3), if a.1 k ≤ y then (ArithmeticFunction.moebius (a.1 k) : ℂ) else 0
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
private abbrev HardHBOriginalMarkedSieveTag (k : ℕ) :=
  ℕ × List ℕ × (Fin k → ℕ) × ℕ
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
private def hardHBPrimeKernel (W : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ)
    (G : ℕ → ℕ → Prop) (n : ℕ) : ℂ :=
  ∑ qr ∈ W, if G n qr.1 then c qr*(hardHBPrimeDiscrepancy (qr.1*qr.2) n : ℂ) else 0
theorem hardHBPrime_mem_shell_floor_iff {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y) {n : ℕ} :
    n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊ ↔ x < (n : ℝ) ∧ (n : ℝ) ≤ Y := by
  rw [mem_Ioc,Nat.floor_lt hx,Nat.le_floor_iff hY]
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBSiftedReturn -/
section
noncomputable section
open Finset Filter
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators
namespace H1Tail.TypeIII
variable {Tag Short : Type*}
private def hardHBSiftedMarkGate (n q : ℕ) : Prop :=
  q^5 ≤ n^2 ∧ n < q^3
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBPrefixSplit -/
section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped Classical BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace H1Tail.TypeIII
private def hardHBOrderedFactors : ℕ → ℕ → Finset (List ℕ)
  | 0, n => if n = 1 then {[]} else ∅
  | j+1, n => n.divisorsAntidiagonal.biUnion
      (fun ab => (hardHBOrderedFactors j ab.2).image (List.cons ab.1))
theorem mem_hardHBOrderedFactors_iff {j n : ℕ} {a : List ℕ} :
    a ∈ hardHBOrderedFactors j n ↔ n ≠ 0 ∧ a.length = j ∧ a.prod = n := by
  induction j generalizing n a with
  | zero =>
      cases a with
      | nil =>
          by_cases hn : n = 1
          · simp [hardHBOrderedFactors,hn]
          · have h₁ : (1 : ℕ) ≠ n := Ne.symm hn
            simp [hardHBOrderedFactors,hn,h₁]
      | cons a A =>
          by_cases hn : n = 1 <;> simp [hardHBOrderedFactors,hn]
  | succ j ih =>
      cases a with
      | nil => simp [hardHBOrderedFactors,mem_biUnion,mem_image]
      | cons a A =>
          constructor
          · intro ha
            rw [hardHBOrderedFactors] at ha
            obtain ⟨ab,hab,hmem⟩ := mem_biUnion.mp ha
            obtain ⟨l,hl,he⟩ := mem_image.mp hmem
            obtain ⟨ha',hl'⟩ := List.cons.inj he
            obtain ⟨hprod,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hab
            obtain ⟨_,hlen,hp⟩ := ih.mp hl
            refine ⟨hn,by simpa only [List.length_cons,← hl'] using congrArg Nat.succ hlen,?_⟩
            simpa only [List.prod_cons,← ha',← hl',hp] using hprod
          · rintro ⟨hn,hlen,hprod⟩
            have haA : a*A.prod = n := hprod
            have hA : A.prod ≠ 0 := by
              intro hz
              apply hn
              simpa [hz] using haA.symm
            have hlen' : A.length = j := by simpa only [List.length_cons,Nat.succ.injEq] using hlen
            have hTail : A ∈ hardHBOrderedFactors j A.prod := ih.mpr ⟨hA,hlen',rfl⟩
            rw [hardHBOrderedFactors]
            exact mem_biUnion.mpr
              ⟨(a,A.prod),Nat.mem_divisorsAntidiagonal.mpr ⟨haA,hn⟩,
                mem_image.mpr ⟨A,hTail,rfl⟩⟩
private def hardHBOrderedValue (fs : List (ArithmeticFunction ℝ)) (a : List ℕ) : ℝ :=
  (List.zipWith (fun f n => f n) fs a).prod
private theorem hardHBOrderedFactors_pairwiseDisjoint (j n : ℕ) :
    (↑n.divisorsAntidiagonal : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun ab => (hardHBOrderedFactors j ab.2).image (List.cons ab.1)) := by
  intro ab hab cd hcd hne
  apply disjoint_left.mpr
  intro l hl hl'
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hl
  obtain ⟨u,hu,he⟩ := mem_image.mp hl'
  obtain ⟨he₁,he₂⟩ := List.cons.inj he
  have hp₁ := (mem_hardHBOrderedFactors_iff.mp hv).2.2
  have hp₂ := (mem_hardHBOrderedFactors_iff.mp hu).2.2
  have hp₂' : v.prod = cd.2 := by simpa only [he₂] using hp₂
  exact hne (Prod.ext he₁.symm (hp₁.symm.trans hp₂'))
theorem hardHBOrderedConvolution_apply (fs : List (ArithmeticFunction ℝ)) (n : ℕ) :
    fs.prod n =
      ∑ a ∈ hardHBOrderedFactors fs.length n, hardHBOrderedValue fs a := by
  induction fs generalizing n with
  | nil =>
      by_cases hn : n = 1 <;> simp [List.prod_nil,hardHBOrderedFactors,hardHBOrderedValue,hn]
  | cons f fs ih =>
      rw [List.prod_cons,mul_apply,List.length_cons,hardHBOrderedFactors,
        sum_biUnion (hardHBOrderedFactors_pairwiseDisjoint fs.length n)]
      apply sum_congr rfl
      intro ab hab
      rw [ih ab.2,mul_sum,sum_image]
      · apply sum_congr rfl
        intro a ha
        rfl
      · intro a ha b hb he
        exact (List.cons.inj he).2
private def hardHBOrderedFunctions (y : ℕ) (j : Fin 6) : List (ArithmeticFunction ℝ) :=
  List.replicate (j.val+1) (moebiusHead y) ++
    List.replicate j.val (ζ : ArithmeticFunction ℝ) ++ [ArithmeticFunction.log]
private def hardHBOrderedSign (j : Fin 6) : ℝ :=
  (![6,-15,20,-15,6,-1] : Fin 6 → ℝ) j
private def hardHBOrderedCoeff (y : ℕ) (j : Fin 6) (a : List ℕ) : ℝ :=
  hardHBOrderedSign j * hardHBOrderedValue (hardHBOrderedFunctions y j) a
private def hardHBOrderedOrderSupport (n : ℕ) (j : Fin 6) : Finset (List ℕ) :=
  hardHBOrderedFactors (2*(j.val+1)) n
theorem hardHBOrderedFunctions_length (y : ℕ) (j : Fin 6) :
    (hardHBOrderedFunctions y j).length = 2*(j.val+1) := by
  simp only [hardHBOrderedFunctions,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]
  omega
private structure HardHBTriageCuts where
  long : ℕ
  short : ℕ
  balanceLower : ℕ
  balanceUpper : ℕ
private def hardHBTriageCuts (x a κ : ℝ) (n : ℕ) : HardHBTriageCuts :=
  ⟨⌊(n : ℝ)^(1-2*a)⌋₊,⌊x^κ⌋₊,⌈(n : ℝ)^a⌉₊,⌊(n : ℝ)^(1-a)⌋₊⟩
private def hardHBFactorAt (l : List ℕ) (i : ℕ) : ℕ := l[i]!
private def hardHBIndexedProduct (l : List ℕ) (I : Finset ℕ) : ℕ :=
  ∏ i ∈ I, hardHBFactorAt l i
theorem hardHBTriage_long_iff (x a κ : ℝ) (n v : ℕ) :
    (hardHBTriageCuts x a κ n).long < v ↔ (n : ℝ)^(1-2*a) < (v : ℝ) :=
  Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg n) _)
theorem hardHBTriage_balanced_iff (x a κ : ℝ) (n v : ℕ) :
    ((hardHBTriageCuts x a κ n).balanceLower ≤ v ∧
      v ≤ (hardHBTriageCuts x a κ n).balanceUpper) ↔
    (n : ℝ)^a ≤ (v : ℝ) ∧ (v : ℝ) ≤ (n : ℝ)^(1-a) := by
  change (⌈(n : ℝ)^a⌉₊ ≤ v ∧ v ≤ ⌊(n : ℝ)^(1-a)⌋₊) ↔ _
  rw [Nat.ceil_le,Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
private def hardHBTypeIIBalancedSubsets (D : HardHBTriageCuts) (l : List ℕ) :
    Finset (Finset ℕ) :=
  (range l.length).powerset.filter (fun I =>
    D.balanceLower ≤ hardHBIndexedProduct l I ∧ hardHBIndexedProduct l I ≤ D.balanceUpper)
private def hardHBTypeIDominant (D : HardHBTriageCuts) (l : List ℕ) : Prop :=
  ∃ i ∈ range l.length, D.balanceUpper < hardHBFactorAt l i
private def hardHBLongIndices (D : HardHBTriageCuts) (l : List ℕ) : Finset ℕ :=
  (range l.length).filter (fun i => D.long < hardHBFactorAt l i)
private def hardHBShortProduct (D : HardHBTriageCuts) (l : List ℕ) : ℕ :=
  hardHBIndexedProduct l (range l.length \ hardHBLongIndices D l)
private def hardHBThreeLongFree (D : HardHBTriageCuts) (j : Fin 6) (l : List ℕ) : Prop :=
  (hardHBLongIndices D l).card = 3 ∧
    ∀ i ∈ hardHBLongIndices D l, j.val+1 ≤ i
private def hardHBThreeLongTypeIII (D : HardHBTriageCuts) (j : Fin 6) (l : List ℕ) : Prop :=
  ¬(hardHBTypeIIBalancedSubsets D l).Nonempty ∧ ¬hardHBTypeIDominant D l ∧
    hardHBThreeLongFree D j l ∧ hardHBShortProduct D l ∈ Icc 1 D.short
private def hardHBThreeLongAboveShortCut (D : HardHBTriageCuts) (j : Fin 6) (l : List ℕ) : Prop :=
  ¬(hardHBTypeIIBalancedSubsets D l).Nonempty ∧ ¬hardHBTypeIDominant D l ∧
    hardHBThreeLongFree D j l ∧ D.short < hardHBShortProduct D l
theorem hardHBThreeLongAboveShortCut_bound {x a κ : ℝ} (hx : 0 ≤ x) {n : ℕ}
    {j : Fin 6} {l : List ℕ}
    (h : hardHBThreeLongAboveShortCut (hardHBTriageCuts x a κ n) j l) :
    x^κ < (hardHBShortProduct (hardHBTriageCuts x a κ n) l : ℝ) :=
  (Nat.floor_lt (Real.rpow_nonneg hx _)).mp h.2.2.2
private def hardHBSiftedPrefixPiece {Tag Short : Type*} (x Y : ℝ)
    (B : HardHBOriginalLogBox Tag Short) (select : ℕ → Fin 6 → List ℕ → Prop) : ℂ :=
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  ∑ n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊, ∑ j : Fin 6,
    ∑ l ∈ (hardHBOrderedOrderSupport n j).filter (select n j),
      ((hardHBOrderedCoeff y j l*roughCoprimeWeight P n : ℝ) : ℂ) *
        hardHBPrimeKernel (B.modulusPairs x) (B.modulusCoefficient x) hardHBSiftedMarkGate n
private def hardHBSiftedPrefixTypeIIISum {Tag Short : Type*} (x Y a κ : ℝ)
    (B : HardHBOriginalLogBox Tag Short) : ℂ :=
  hardHBSiftedPrefixPiece x Y B (fun n j l => hardHBThreeLongTypeIII (hardHBTriageCuts x a κ n) j l)
theorem hardHBIndexedProduct_range (l : List ℕ) :
    hardHBIndexedProduct l (range l.length) = l.prod := by
  induction l with
  | nil => simp [hardHBIndexedProduct]
  | cons a l ih =>
      simp only [hardHBIndexedProduct,hardHBFactorAt] at ih ⊢
      rw [List.length_cons,prod_range_succ']
      simp only [List.getElem!_cons_succ,List.getElem!_cons_zero,List.prod_cons,ih,mul_comm]
theorem hardHBShortMul_longProduct (D : HardHBTriageCuts) {n : ℕ} {j : Fin 6}
    {l : List ℕ} (hl : l ∈ hardHBOrderedOrderSupport n j) :
    hardHBShortProduct D l*hardHBIndexedProduct l (hardHBLongIndices D l) = n := by
  have hp : l.prod = n := (mem_hardHBOrderedFactors_iff.mp hl).2.2
  have hShort :
      range l.length \ hardHBLongIndices D l =
        (range l.length).filter (fun i => ¬D.long < hardHBFactorAt l i) := by
    ext i
    simp only [Finset.mem_sdiff,hardHBLongIndices,mem_filter]
    tauto
  unfold hardHBShortProduct
  rw [hShort,hardHBLongIndices,mul_comm]
  unfold hardHBIndexedProduct
  rw [prod_filter_mul_prod_filter_not]
  change hardHBIndexedProduct l (range l.length) = n
  exact (hardHBIndexedProduct_range l).trans hp
theorem hardHBOrderedFactor_pos {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) {i : ℕ} (hi : i ∈ range l.length) :
    0 < hardHBFactorAt l i := by
  obtain ⟨hn,_,hp⟩ := mem_hardHBOrderedFactors_iff.mp hl
  have hd := dvd_prod_of_mem (hardHBFactorAt l) hi
  change hardHBFactorAt l i ∣ hardHBIndexedProduct l (range l.length) at hd
  rw [hardHBIndexedProduct_range,hp] at hd
  exact Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
private theorem hardHB_smallGreedy {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (u : ι → ℝ) {a b : ℝ} (hb : b < a) :
    (∀ i ∈ S, u i ≤ 1-2*a) → a ≤ b+∑ i ∈ S, u i →
      ∃ U ⊆ S, a ≤ b+∑ i ∈ U, u i ∧ b+∑ i ∈ U, u i ≤ 1-a := by
  induction S using Finset.induction_on with
  | empty =>
      intro _ h
      simp only [sum_empty,add_zero] at h
      exact (not_le_of_gt hb h).elim
  | insert i S hi ih =>
      intro hSmall hTotal
      by_cases hS : a ≤ b+∑ i ∈ S, u i
      · obtain ⟨U,hU,hlo,hhi⟩ := ih
          (fun j hj => hSmall j (mem_insert_of_mem hj)) hS
        exact ⟨U,hU.trans (subset_insert _ _),hlo,hhi⟩
      · refine ⟨insert i S,Subset.rfl,hTotal,?_⟩
        rw [sum_insert hi]
        have hiSmall := hSmall i (mem_insert_self _ _)
        linarith only [hiSmall,lt_of_not_ge hS]
private theorem hardHB_pair_subset {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) : ({i,j} : Finset ι) ⊆ S :=
  insert_subset hi (singleton_subset_iff.mpr hj)
private theorem hardHB_sum_pair {ι : Type*} [DecidableEq ι] (u : ι → ℝ)
    {i j : ι} (hij : i ≠ j) : (∑ t ∈ ({i,j} : Finset ι), u t) = u i+u j := by
  simp [hij]
theorem hardHB_threeLong_of_noBalanced_noDominant {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (u : ι → ℝ) {a : ℝ} (ha : 1/3 ≤ a) (ha' : a ≤ 2/5)
    (hNonneg : ∀ i ∈ S, 0 ≤ u i) (hTotal : (∑ i ∈ S, u i) = 1)
    (hNo : ∀ T ⊆ S, ¬(a ≤ (∑ i ∈ T, u i) ∧ (∑ i ∈ T, u i) ≤ 1-a))
    (hDom : ∀ i ∈ S, u i ≤ 1-a) :
    (S.filter (fun i => 1-2*a < u i)).card = 3 := by
  let L := S.filter (fun i => 1-2*a < u i)
  let K := S.filter (fun i => ¬(1-2*a < u i))
  have hLS : L ⊆ S := filter_subset _ _
  have hKS : K ⊆ S := filter_subset _ _
  have ha₀ : 0 < a := by linarith
  have hEach (i : ι) (hi : i ∈ S) : u i < a := by
    by_contra! hh
    exact hNo {i} (singleton_subset_iff.mpr hi) (by simpa using And.intro hh (hDom i hi))
  have hKsmall (i : ι) (hi : i ∈ K) : u i ≤ 1-2*a :=
    le_of_not_gt (mem_filter.mp hi).2
  have hSmall : (∑ i ∈ K, u i) < a := by
    by_contra! hh
    obtain ⟨U,hU,hlo,hhi⟩ := hardHB_smallGreedy K u ha₀ hKsmall (by simpa only [zero_add] using hh)
    exact hNo U (hU.trans hKS) (by simpa only [zero_add] using And.intro hlo hhi)
  have hSplit : (∑ i ∈ L, u i)+(∑ i ∈ K, u i) = 1 :=
    (sum_filter_add_sum_filter_not (s := S) (fun i => 1-2*a < u i) u).trans hTotal
  have hLtwo : 1 < L.card := by
    by_contra! h
    have hc : (L.card : ℝ) ≤ 1 := by exact_mod_cast h
    have hLa : (∑ i ∈ L, u i) ≤ a := calc
      _ ≤ ∑ _i ∈ L, a := sum_le_sum (fun i hi => (hEach i (hLS hi)).le)
      _ = (L.card : ℝ)*a := by simp [nsmul_eq_mul]
      _ ≤ a := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc ha₀.le
    linarith only [hLa,hSplit,hSmall,ha']
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hLtwo
  have hAtLeast : 3 ≤ L.card := by
    by_contra! hlt
    have hPair : ({i,j} : Finset ι) = L :=
      eq_of_subset_of_card_le (hardHB_pair_subset hi hj)
        (by simp [hij]; omega)
    have hSumL : (∑ k ∈ L, u k) = u i+u j := by
      rw [← hPair,hardHB_sum_pair u hij]
    have hTotalK : a ≤ u i+∑ k ∈ K, u k := by
      rw [hSumL] at hSplit
      linarith only [hSplit,hEach j (hLS hj),ha']
    obtain ⟨U,hU,hlo,hhi⟩ := hardHB_smallGreedy K u (hEach i (hLS hi)) hKsmall hTotalK
    have hiU : i ∉ U := fun h => (mem_filter.mp (hU h)).2 (mem_filter.mp hi).2
    exact hNo (insert i U) (insert_subset (hLS hi) (hU.trans hKS))
      (by simpa only [sum_insert hiU] using And.intro hlo hhi)
  have hTwo (u₀ v₀ : ι) (hu₀ : u₀ ∈ L) (hv₀ : v₀ ∈ L) (hne : u₀ ≠ v₀) :
      1-a < u u₀+u v₀ := by
    have hval₁ := (mem_filter.mp hu₀).2
    have hval₂ := (mem_filter.mp hv₀).2
    by_contra! hh
    apply hNo {u₀,v₀} (hardHB_pair_subset (hLS hu₀) (hLS hv₀))
    rw [hardHB_sum_pair u hne]
    exact ⟨by linarith only [ha',hval₁,hval₂],hh⟩
  have hAtMost : L.card ≤ 3 := by
    by_contra! hgt
    let V := (L.erase i).erase j
    have hj' : j ∈ L.erase i := mem_erase.mpr ⟨Ne.symm hij,hj⟩
    have hVcard : V.card = L.card-1-1 := by
      dsimp only [V]
      rw [card_erase_of_mem hj',card_erase_of_mem hi]
    have hVtwo : 1 < V.card := by omega
    obtain ⟨k,hk,l,hl,hkl⟩ := one_lt_card.mp hVtwo
    have hVL : V ⊆ L := (erase_subset _ _).trans (erase_subset _ _)
    have hVsum : u k+u l ≤ ∑ z ∈ V, u z := by
      rw [← hardHB_sum_pair u hkl]
      exact sum_le_sum_of_subset_of_nonneg (hardHB_pair_subset hk hl)
        (fun z hz _ => hNonneg z (hLS (hVL hz)))
    have hLsum : (∑ z ∈ V, u z)+u j+u i = ∑ z ∈ L, u z := calc
      _ = (∑ z ∈ L.erase i, u z)+u i := by
        dsimp only [V]
        rw [sum_erase_add _ _ hj']
      _ = _ := sum_erase_add _ _ hi
    have hLle : (∑ z ∈ L, u z) ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg hLS (fun z hz _ => hNonneg z hz)).trans_eq hTotal
    linarith only [hLsum,hLle,hVsum,hTwo i j hi hj hij,hTwo k l (hVL hk) (hVL hl) hkl,ha']
  exact le_antisymm hAtMost hAtLeast
theorem hardHBThreeLongFree_of_noBalanced_noDominant
    {x a κ : ℝ} {n : ℕ} {j : Fin 6} {l : List ℕ} (hn : 1 < n)
    (hl : l ∈ hardHBOrderedOrderSupport n j) (ha : 1/3 ≤ a) (ha' : a ≤ 2/5)
    (hNo : ¬(hardHBTypeIIBalancedSubsets (hardHBTriageCuts x a κ n) l).Nonempty)
    (hDom : ¬hardHBTypeIDominant (hardHBTriageCuts x a κ n) l)
    (hMu : ∀ i ∈ range l.length, i < j.val+1 →
      hardHBFactorAt l i ≤ (hardHBTriageCuts x a κ n).long) :
    hardHBThreeLongFree (hardHBTriageCuts x a κ n) j l := by
  let S := range l.length
  let D := hardHBTriageCuts x a κ n
  let L := Real.log (n : ℝ)
  let u (i : ℕ) := Real.log (hardHBFactorAt l i : ℝ)/L
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans hn)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hn)
  have hFactor (i : ℕ) (hi : i ∈ S) : 0 < (hardHBFactorAt l i : ℝ) := by
    exact_mod_cast hardHBOrderedFactor_pos hl hi
  have hNonneg (i : ℕ) (hi : i ∈ S) : 0 ≤ u i :=
    div_nonneg (Real.log_natCast_nonneg _) hL.le
  have hProd (U : Finset ℕ) (hU : U ⊆ S) : 0 < hardHBIndexedProduct l U :=
    prod_pos (fun i hi => hardHBOrderedFactor_pos hl (hU hi))
  have hLogSum (U : Finset ℕ) (hU : U ⊆ S) :
      (∑ i ∈ U, u i) = Real.log (hardHBIndexedProduct l U : ℝ)/L := by
    have hh : Real.log (hardHBIndexedProduct l U : ℝ) =
        ∑ i ∈ U, Real.log (hardHBFactorAt l i : ℝ) := by
      simp only [hardHBIndexedProduct,Nat.cast_prod]
      exact Real.log_prod (fun i hi => (hFactor i (hU hi)).ne')
    rw [hh,sum_div]
  have hAll : (∑ i ∈ S,u i) = 1 := by
    have hp : hardHBIndexedProduct l S = n :=
      (hardHBIndexedProduct_range l).trans (mem_hardHBOrderedFactors_iff.mp hl).2.2
    rw [hLogSum S Subset.rfl,hp]
    exact div_self hL.ne'
  have hNoReal (U : Finset ℕ) (hU : U ⊆ S) :
      ¬(a ≤ (∑ i ∈ U,u i) ∧ (∑ i ∈ U,u i) ≤ 1-a) := by
    rintro ⟨haU,hUa⟩
    rw [hLogSum U hU] at haU hUa
    have hp : 0 < (hardHBIndexedProduct l U : ℝ) := by exact_mod_cast hProd U hU
    have hLo := (Real.log_le_log_iff (Real.rpow_pos_of_pos hn₀ a) hp).mp (by
      rw [Real.log_rpow hn₀]
      exact (le_div_iff₀ hL).mp haU)
    have hHi := (Real.log_le_log_iff hp (Real.rpow_pos_of_pos hn₀ (1-a))).mp (by
      rw [Real.log_rpow hn₀]
      exact (div_le_iff₀ hL).mp hUa)
    exact hNo ⟨U,mem_filter.mpr ⟨mem_powerset.mpr hU,
      (hardHBTriage_balanced_iff x a κ n (hardHBIndexedProduct l U)).mpr ⟨hLo,hHi⟩⟩⟩
  have hDomReal (i : ℕ) (hi : i ∈ S) : u i ≤ 1-a := by
    have hni : hardHBFactorAt l i ≤ D.balanceUpper :=
      le_of_not_gt (fun hs => hDom ⟨i,hi,hs⟩)
    have hiR : (hardHBFactorAt l i : ℝ) ≤ (n : ℝ)^(1-a) :=
      (Nat.cast_le.mpr hni).trans (Nat.floor_le (Real.rpow_nonneg hn₀.le _))
    apply (div_le_iff₀ hL).mpr
    rw [← Real.log_rpow hn₀]
    exact Real.log_le_log (hFactor i hi) hiR
  have hAxes : S.filter (fun i => 1-2*a < u i) = hardHBLongIndices D l := by
    ext i
    simp only [hardHBLongIndices,mem_filter]
    constructor
    · rintro ⟨hi,hh⟩
      refine ⟨hi,?_⟩
      apply (hardHBTriage_long_iff x a κ n (hardHBFactorAt l i)).mpr
      apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hn₀ _) (hFactor i hi)).mp
      rw [Real.log_rpow hn₀]
      exact (lt_div_iff₀ hL).mp hh
    · rintro ⟨hi,hh⟩
      refine ⟨hi,?_⟩
      have he := (hardHBTriage_long_iff x a κ n (hardHBFactorAt l i)).mp hh
      apply (lt_div_iff₀ hL).mpr
      rw [← Real.log_rpow hn₀]
      exact Real.log_lt_log (Real.rpow_pos_of_pos hn₀ _) he
  refine ⟨?_,?_⟩
  · rw [← hAxes]
    exact hardHB_threeLong_of_noBalanced_noDominant S u ha ha' hNonneg hAll hNoReal hDomReal
  · intro i hi
    obtain ⟨his,hLong⟩ := mem_filter.mp hi
    exact le_of_not_gt (fun h => (not_le_of_gt hLong) (hMu i his h))
private theorem hardHBOrderedValue_replicate_zero (f : ArithmeticFunction ℝ)
    (F : List (ArithmeticFunction ℝ)) (i k : ℕ) (l : List ℕ)
    (hik : i < k) (hil : i < l.length) (hz : f (hardHBFactorAt l i) = 0) :
    hardHBOrderedValue (List.replicate k f ++ F) l = 0 := by
  induction i generalizing k l with
  | zero =>
      cases k with
      | zero => omega
      | succ k =>
          cases l with
          | nil => simp at hil
          | cons a l =>
              change f a * hardHBOrderedValue (List.replicate k f ++ F) l = 0
              have h : f a = 0 := by simpa [hardHBFactorAt] using hz
              rw [h,zero_mul]
  | succ i ih =>
      cases k with
      | zero => omega
      | succ k =>
          cases l with
          | nil => simp at hil
          | cons a l =>
              change f a * hardHBOrderedValue (List.replicate k f ++ F) l = 0
              rw [ih k l (by omega) (by simp only [List.length_cons] at hil; omega)
                (by simpa [hardHBFactorAt] using hz),mul_zero]
theorem hardHBOrderedCoeff_moebius_support {y : ℕ} {j : Fin 6} {l : List ℕ}
    (h : hardHBOrderedCoeff y j l ≠ 0) {i : ℕ} (hi : i < j.val+1)
    (hil : i < l.length) : hardHBFactorAt l i ≤ y := by
  by_contra! hn
  have h₀ : moebiusHead y (hardHBFactorAt l i) = 0 := by
    rw [moebiusHead,truncateLE_apply,if_neg (not_le_of_gt hn)]
  have hV : hardHBOrderedValue (hardHBOrderedFunctions y j) l = 0 := by
    unfold hardHBOrderedFunctions
    rw [List.append_assoc]
    exact hardHBOrderedValue_replicate_zero _ _ i _ _ hi hil h₀
  exact h (by simp [hardHBOrderedCoeff,hV])
private theorem hardHB_sixthRoot_le_longFloor {x a : ℝ} (hx : 32 ≤ x) (ha : a ≤ 2/5)
    {n : ℕ} (hxn : x < (n : ℝ)) :
    ⌊(2*x)^(1/6 : ℝ)⌋₊ ≤ ⌊(n : ℝ)^(1-2*a)⌋₊ := by
  have hx₀ : 0 < x := by linarith
  have hn₀ : 0 < (n : ℝ) := hx₀.trans hxn
  have hA : 0 ≤ 1-2*a := by linarith
  have hLog2 : 5*Real.log 2 ≤ Real.log x := by
    have hx' : (2 : ℝ)^5 ≤ x := calc
      _ = 32 := by norm_num
      _ ≤ _ := hx
    have h := Real.log_le_log (by norm_num : 0 < (2 : ℝ)^5) hx'
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  apply Nat.floor_mono
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hn₀ _)).mp
  have hTwoX : 0 < 2*x := by positivity
  rw [Real.log_rpow hTwoX,Real.log_mul (by norm_num) hx₀.ne',Real.log_rpow hn₀]
  calc
    _ ≤ (1/5 : ℝ)*Real.log x := by linarith only [hLog2]
    _ ≤ (1-2*a)*Real.log x := mul_le_mul_of_nonneg_right (by linarith)
      (Real.log_nonneg (by linarith))
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log hx₀ hxn.le) hA
theorem hardHBOrdered_nonzero_trichotomy {x a κ : ℝ} (hx : 32 ≤ x)
    (ha : 1/3 ≤ a) (ha' : a ≤ 2/5) {n : ℕ}
    (hxn : x < (n : ℝ)) {j : Fin 6} {l : List ℕ} (hl : l ∈ hardHBOrderedOrderSupport n j)
    (hCoeff : hardHBOrderedCoeff ⌊(2*x)^(1/6 : ℝ)⌋₊ j l ≠ 0) :
    let D := hardHBTriageCuts x a κ n
    (hardHBTypeIIBalancedSubsets D l).Nonempty ∨ hardHBTypeIDominant D l ∨
      hardHBThreeLongTypeIII D j l ∨ hardHBThreeLongAboveShortCut D j l := by
  let D := hardHBTriageCuts x a κ n
  change (hardHBTypeIIBalancedSubsets D l).Nonempty ∨ hardHBTypeIDominant D l ∨
    hardHBThreeLongTypeIII D j l ∨ hardHBThreeLongAboveShortCut D j l
  by_cases hII : (hardHBTypeIIBalancedSubsets D l).Nonempty
  · exact Or.inl hII
  by_cases hI : hardHBTypeIDominant D l
  · exact Or.inr (Or.inl hI)
  have hn : 1 < n := by exact_mod_cast (show (1 : ℝ) < (n : ℝ) by linarith)
  have hMu (i : ℕ) (his : i ∈ range l.length) (hi : i < j.val+1) :
      hardHBFactorAt l i ≤ D.long :=
    (hardHBOrderedCoeff_moebius_support hCoeff hi (mem_range.mp his)).trans
      (hardHB_sixthRoot_le_longFloor hx ha' hxn)
  have hThree := hardHBThreeLongFree_of_noBalanced_noDominant hn hl ha ha' hII hI hMu
  have hPos : 0 < hardHBShortProduct D l :=
    Nat.pos_of_dvd_of_pos ⟨_,(hardHBShortMul_longProduct D hl).symm⟩
      (zero_lt_one.trans hn)
  by_cases hCut : hardHBShortProduct D l ≤ D.short
  · exact Or.inr (Or.inr (Or.inl ⟨hII,hI,hThree,mem_Icc.mpr ⟨hPos,hCut⟩⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hII,hI,hThree,lt_of_not_ge hCut⟩))
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBTypeICoefficient -/
section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped ArithmeticFunction.zeta BigOperators
namespace H1Tail.TypeIII
theorem hardHBArithmeticProduct_norm_le
    (fs : List (ArithmeticFunction ℝ)) {m : ℕ} (hm : 0 < m)
    {L : ℝ} (hL : 0 ≤ L) (hfs : ∀ f ∈ fs, ∀ d : ℕ, d ∣ m → ‖f d‖ ≤ L) :
    ‖fs.prod m‖ ≤ (L * (m.divisors.card : ℝ))^fs.length := by
  induction fs generalizing m with
  | nil =>
      simp only [List.prod_nil, List.length_nil, pow_zero, ArithmeticFunction.one_apply]
      split_ifs <;> norm_num
  | cons f fs ih =>
      have hcard : m.divisorsAntidiagonal.card = m.divisors.card := by
        rw [← Nat.map_div_right_divisors, card_map]
      rw [List.prod_cons, ArithmeticFunction.mul_apply]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _v ∈ m.divisorsAntidiagonal, L * (L * (m.divisors.card : ℝ))^fs.length := by
          apply sum_le_sum
          intro v hv
          have hleft := (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hv)).1
          have hright := (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hv)).1
          have hr : 0 < v.2 := Nat.pos_of_dvd_of_pos hright hm
          have hsub : v.2.divisors ⊆ m.divisors := Nat.divisors_subset_of_dvd hm.ne' hright
          have hpow : (L * (v.2.divisors.card : ℝ))^fs.length ≤
              (L * (m.divisors.card : ℝ))^fs.length :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) hL) _
          have hbound := ih hr (fun g hg d hd => hfs g (List.mem_cons_of_mem _ hg) d (hd.trans hright))
          rw [norm_mul]
          exact mul_le_mul (hfs f List.mem_cons_self _ hleft) (hbound.trans hpow)
            (norm_nonneg _) hL
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, hcard, List.length_cons, pow_succ]
          ring
theorem hardHBOrderedFunction_norm_le (y : ℕ) (j : Fin 6)
    {f : ArithmeticFunction ℝ} (hf : f ∈ hardHBOrderedFunctions y j)
    {X : ℝ} (hX : 1 ≤ X) {d : ℕ} (hd : 0 < d) (hdX : (d : ℝ) ≤ X) :
    ‖f d‖ ≤ 1 + Real.log X := by
  have hL : 1 ≤ 1 + Real.log X := by linarith [Real.log_nonneg hX]
  simp only [hardHBOrderedFunctions, List.mem_append, List.mem_replicate,
    List.mem_singleton, or_assoc] at hf
  rcases hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl
  · apply le_trans _ hL
    rw [moebiusHead, truncateLE_apply]
    split_ifs
    · rw [ArithmeticFunction.intCoe_apply, Real.norm_eq_abs]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    · simp
  · simpa only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hd.ne',
      Nat.cast_one, norm_one] using hL
  · rw [ArithmeticFunction.log_apply, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    linarith [Real.log_le_log (Nat.cast_pos.mpr hd) hdX]
end H1Tail.TypeIII
end
end
/- H1BTypeIIOrderedBox -/
section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity H1LowTail
open scoped BigOperators Classical ArithmeticFunction.zeta
namespace H1Tail.TypeIII
private def hardHBBoxFactor (P : ℕ) (F : ArithmeticFunction ℝ) (B : Finset ℕ) :
    ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ B ∧ n.Coprime P then F n else 0, by
    split_ifs <;> simp⟩
private def hardHBBoxFunctions (P : ℕ) (fs : List (ArithmeticFunction ℝ)) (boxes : List (Finset ℕ)) :
    List (ArithmeticFunction ℝ) := fs.zipWith (hardHBBoxFactor P) boxes
private def hardHBBoxAxis (fs : List (ArithmeticFunction ℝ)) (labels : List Bool) (b : Bool) :
    ArithmeticFunction ℝ := (((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst).prod
private theorem hardHBBoxAxis_mul (fs : List (ArithmeticFunction ℝ)) (labels : List Bool)
    (hlen : labels.length = fs.length) :
    hardHBBoxAxis fs labels true * hardHBBoxAxis fs labels false = fs.prod := by
  induction fs generalizing labels with
  | nil =>
      cases labels with
      | nil => simp [hardHBBoxAxis]
      | cons _ _ => simp at hlen
  | cons F fs ih =>
      cases labels with
      | nil => simp at hlen
      | cons label labels =>
          have h := ih labels (by simpa only [List.length_cons,Nat.succ.injEq] using hlen)
          cases label <;> simp [hardHBBoxAxis] at h ⊢
          · rw [← h]; ac_rfl
          · rw [← h]; ac_rfl
private theorem hardHBBoxFunctions_value (P : ℕ) (fs : List (ArithmeticFunction ℝ))
    (boxes : List (Finset ℕ)) (l : List ℕ) (hbox : boxes.length = fs.length)
    (hl : l.length = fs.length) :
    hardHBOrderedValue (hardHBBoxFunctions P fs boxes) l =
      if List.Forall₂ (fun S n => n ∈ S) boxes l then
        hardHBOrderedValue fs l * roughCoprimeWeight P l.prod else 0 := by
  induction fs generalizing boxes l with
  | nil =>
      cases boxes with
      | cons _ _ => simp at hbox
      | nil =>
          cases l with
          | cons _ _ => simp at hl
          | nil => simp [hardHBBoxFunctions,hardHBOrderedValue,roughCoprimeWeight]
  | cons F fs ih =>
      cases boxes with
      | nil => simp at hbox
      | cons S boxes =>
          cases l with
          | nil => simp at hl
          | cons n l =>
              have h := ih boxes l (by simpa only [List.length_cons,Nat.succ.injEq] using hbox)
                (by simpa only [List.length_cons,Nat.succ.injEq] using hl)
              change (if n ∈ S ∧ n.Coprime P then F n else 0)*
                hardHBOrderedValue (hardHBBoxFunctions P fs boxes) l = _
              rw [h]
              by_cases hs : n ∈ S <;> by_cases hb : List.Forall₂ (fun S n => n ∈ S) boxes l <;>
                by_cases hc : n.Coprime P <;> by_cases hd : l.prod.Coprime P <;>
                simp [hs,hb,hc,hd,hardHBOrderedValue,roughCoprimeWeight,Nat.coprime_mul_iff_left] <;>
                rw [if_pos hd,if_pos hc,if_pos (And.intro hc hd)]
theorem hardHBOrderedBox_eq_twoAxis {P y n : ℕ} (j : Fin 6)
    (boxes : List (Finset ℕ)) (labels : List Bool)
    (hboxes : boxes.length = 2*(j.val+1)) (hlabels : labels.length = 2*(j.val+1)) :
    let F := hardHBBoxFunctions P (hardHBOrderedFunctions y j) boxes
    (∑ l ∈ (hardHBOrderedOrderSupport n j).filter (List.Forall₂ (fun S u => u ∈ S) boxes),
      hardHBOrderedCoeff y j l * roughCoprimeWeight P n) =
      hardHBOrderedSign j * ∑ u ∈ n.divisorsAntidiagonal,
        hardHBBoxAxis F labels true u.1 * hardHBBoxAxis F labels false u.2 := by
  let fs := hardHBOrderedFunctions y j
  let F := hardHBBoxFunctions P fs boxes
  have hfs : fs.length = 2*(j.val+1) := hardHBOrderedFunctions_length y j
  have hF : F.length = 2*(j.val+1) := by
    simp [F,hardHBBoxFunctions,hfs,hboxes]
  change _ = hardHBOrderedSign j * ∑ u ∈ n.divisorsAntidiagonal,
    hardHBBoxAxis F labels true u.1 * hardHBBoxAxis F labels false u.2
  rw [← ArithmeticFunction.mul_apply,hardHBBoxAxis_mul F labels (hlabels.trans hF.symm),
    hardHBOrderedConvolution_apply,hF,mul_sum,sum_filter]
  apply sum_congr rfl
  intro l hl
  obtain ⟨_,hlen,hprod⟩ := mem_hardHBOrderedFactors_iff.mp hl
  rw [hardHBBoxFunctions_value P fs boxes l (hboxes.trans hfs.symm) (hlen.trans hfs.symm),hprod]
  by_cases h : List.Forall₂ (fun S u => u ∈ S) boxes l
  · simp only [if_pos h,hardHBOrderedCoeff,fs,mul_assoc]
  · simp only [if_neg h,mul_zero]
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelZeroSquare -/
section
noncomputable section
open Filter Finset TwinH2.Linnik H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Classical Topology
namespace H1LowTail
private def fullLevelShortSupport (x v : ℝ) : Finset ℕ :=
  (Icc (1 : ℕ) ⌊2*x^v⌋₊).filter (fun n : ℕ =>
    x^v < (n : ℝ) ∧ (n : ℝ) ≤ 2*x^v ∧ n.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x)))
end H1LowTail
end
end
/- H1BTypeIIIHardHBWuGridBridge -/
section
noncomputable section
open Finset Filter H1ShellCounts TwinH2 TwinH2.Iwaniec H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
private def hardHBWuInteriorMark (x : ℝ) (q : ℕ) : Prop :=
  (q : ℝ)^5 ≤ x^2 ∧ 2*x < (q : ℝ)^3
end H1Tail.TypeIII
end
end
/- H1BTypeIIIWuDyadicLabels -/
section
noncomputable section
open Filter
namespace H1Tail.TypeIII
private def wuMarkExponent (x : ℝ) (q : ℕ) : ℝ := Real.log (q : ℝ) / Real.log x
private def wuTailBoxExponent (x : ℝ) (Q : ℕ) : ℝ :=
  min (2/5) (max (1/3) (wuMarkExponent x Q))
theorem wuTailBoxExponent_mem (x : ℝ) (Q : ℕ) :
    1/3 ≤ wuTailBoxExponent x Q ∧ wuTailBoxExponent x Q ≤ 2/5 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBWuDyadicReturn -/
section
noncomputable section
open Finset Filter H1ShellCounts TwinH2 TwinH2.Iwaniec H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
private def hardHBWuFirstDyadicIndex (q : ℕ) : ℕ := Nat.log 2 (q-1)
theorem hardHBWuFirstDyadicIndex_mem {q : ℕ} (hq : 2 ≤ q) :
    q ∈ Ioc (2^hardHBWuFirstDyadicIndex q) (2*2^hardHBWuFirstDyadicIndex q) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp (hardHBCofactorDyadicIndex_mem
    (s := q-1) (by omega : 0 < q-1))
  change 2^hardHBWuFirstDyadicIndex q ≤ q-1 at hl
  change q-1 < 2*2^hardHBWuFirstDyadicIndex q at hu
  exact mem_Ioc.mpr ⟨by omega,by omega⟩
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBLongSelector -/
section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace H1Tail.TypeIII
theorem hardHB_threeLong_noBalanced_iff_shortPlusEach
    {ι : Type*} [DecidableEq ι] (S L : Finset ι) (u : ι → ℝ)
    {a : ℝ} (ha : a ≤ 2/5) (hLS : L ⊆ S) (hThree : L.card = 3)
    (hNonneg : ∀ i ∈ S, 0 ≤ u i) (hTotal : (∑ i ∈ S, u i) = 1)
    (hLong : ∀ i ∈ L, 1-2*a < u i) :
    (∀ T ⊆ S, ¬(a ≤ ∑ i ∈ T, u i) ∨ ¬((∑ i ∈ T, u i) ≤ 1-a)) ↔
      ∀ i ∈ L, u i+(∑ j ∈ S \ L, u j) < a := by
  let K := S \ L
  have hK (i : ι) (hi : i ∈ L) : i ∉ K := fun h => (mem_sdiff.mp h).2 hi
  have hInsert (i : ι) (hi : i ∈ L) : insert i K ⊆ S :=
    insert_subset (hLS hi) sdiff_subset
  have hSome : L.Nonempty := card_pos.mp (by simp [hThree])
  constructor
  · intro hNo i hi
    let R := L.erase i
    have hRcard : R.card = 2 := by simp [R,card_erase_of_mem hi,hThree]
    have hRtwo : 1 < R.card := by omega
    obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp hRtwo
    have hPair : ({j,k} : Finset ι) = R :=
      eq_of_subset_of_card_le (insert_subset hj (singleton_subset_iff.mpr hk))
        (by simp [hjk,hRcard])
    have hSumR : 2*(1-2*a) < ∑ z ∈ R, u z := by
      rw [← hPair,sum_insert (by simpa using hjk),sum_singleton]
      linarith only [hLong j (mem_erase.mp hj).2,hLong k (mem_erase.mp hk).2]
    have hR : S \ insert i K = R := by
      ext z
      have hz := (fun h : z ∈ L => hLS h)
      simp only [R,K,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
      tauto
    have hSplit := (sum_sdiff (f := u) (hInsert i hi)).trans hTotal
    rw [hR,sum_insert (hK i hi)] at hSplit
    have hUpper : (∑ j ∈ insert i K, u j) ≤ 1-a := by
      rw [sum_insert (hK i hi)]
      linarith only [hSumR,hSplit,ha]
    rcases hNo (insert i K) (hInsert i hi) with hlo | hhi
    · simpa only [sum_insert (hK i hi)] using lt_of_not_ge hlo
    · exact (hhi hUpper).elim
  · intro hAxes T hTS
    have hSmall (U : Finset ι) (hUS : U ⊆ S) (hc : (U ∩ L).card ≤ 1) :
        (∑ i ∈ U, u i) < a := by
      obtain ⟨i,hi,hUi⟩ : ∃ i ∈ L, U ⊆ insert i K := by
        by_cases hI : (U ∩ L).Nonempty
        · have hc₁ : (U ∩ L).card = 1 := le_antisymm hc (Nat.succ_le_iff.mpr (card_pos.mpr hI))
          obtain ⟨i,he⟩ := card_eq_one.mp hc₁
          have hiI : i ∈ U ∩ L := by rw [he]; exact mem_singleton_self i
          refine ⟨i,(mem_inter.mp hiI).2,?_⟩
          intro j hj
          by_cases hjL : j ∈ L
          · have hjI : j ∈ U ∩ L := mem_inter.mpr ⟨hj,hjL⟩
            rw [he,mem_singleton] at hjI
            exact mem_insert.mpr (Or.inl hjI)
          · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hUS hj,hjL⟩)
        · obtain ⟨i,hi⟩ := hSome
          refine ⟨i,hi,?_⟩
          intro j hj
          exact mem_insert_of_mem (mem_sdiff.mpr ⟨hUS hj,fun hjL => hI ⟨j,mem_inter.mpr ⟨hj,hjL⟩⟩⟩)
      have hLe := sum_le_sum_of_subset_of_nonneg hUi (fun j hj _ => hNonneg j (hInsert i hi hj))
      rw [sum_insert (hK i hi)] at hLe
      exact hLe.trans_lt (hAxes i hi)
    by_cases hT : (T ∩ L).card ≤ 1
    · exact Or.inl (not_le_of_gt (hSmall T hTS hT))
    · have hId : (S \ T) ∩ L = L \ (T ∩ L) := by
        ext j
        have hj : j ∈ L → j ∈ S := fun h => hLS h
        simp only [Finset.mem_inter,Finset.mem_sdiff]
        tauto
      have hC : ((S \ T) ∩ L).card ≤ 1 := by
        rw [hId,card_sdiff_of_subset inter_subset_right,hThree]
        omega
      have hSum := (sum_sdiff (f := u) hTS).trans hTotal
      have hComp := hSmall (S \ T) sdiff_subset hC
      exact Or.inr (not_le_of_gt (by linarith only [hSum,hComp]))
theorem hardHB_noBalanced_iff_each_long_short_lt
    {x a κ : ℝ} {n : ℕ} {j : Fin 6} {l : List ℕ} (hn : 1 < n)
    (hl : l ∈ hardHBOrderedOrderSupport n j) (ha : a ≤ 2/5)
    (hThree : hardHBThreeLongFree (hardHBTriageCuts x a κ n) j l) :
    let D := hardHBTriageCuts x a κ n
    ¬(hardHBTypeIIBalancedSubsets D l).Nonempty ↔
      ∀ i ∈ hardHBLongIndices D l,
        ((hardHBShortProduct D l*hardHBFactorAt l i : ℕ) : ℝ) < (n : ℝ)^a := by
  let D := hardHBTriageCuts x a κ n
  let S := range l.length
  let L := hardHBLongIndices D l
  let b := Real.log (n : ℝ)
  let u (i : ℕ) := Real.log (hardHBFactorAt l i : ℝ)/b
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast zero_lt_one.trans hn
  have hb : 0 < b := Real.log_pos (by exact_mod_cast hn)
  have hLS : L ⊆ S := filter_subset _ _
  have hPos (T : Finset ℕ) (hT : T ⊆ S) : 0 < hardHBIndexedProduct l T :=
    prod_pos (fun i hi => hardHBOrderedFactor_pos hl (hT hi))
  have hLog (T : Finset ℕ) (hT : T ⊆ S) :
      ∑ i ∈ T, u i = Real.log (hardHBIndexedProduct l T : ℝ)/b := by
    have he : Real.log (hardHBIndexedProduct l T : ℝ) = ∑ i ∈ T, Real.log (hardHBFactorAt l i : ℝ) := by
      simp only [hardHBIndexedProduct,Nat.cast_prod]
      exact Real.log_prod (fun i hi => by exact_mod_cast (hardHBOrderedFactor_pos hl (hT hi)).ne')
    rw [he,sum_div]
  have hTotal : ∑ i ∈ S, u i = 1 := by
    rw [hLog S Subset.rfl]
    have he : hardHBIndexedProduct l S = n :=
      (hardHBIndexedProduct_range l).trans (mem_hardHBOrderedFactors_iff.mp hl).2.2
    rw [he]
    exact div_self hb.ne'
  have hLong (i : ℕ) (hi : i ∈ L) : 1-2*a < u i := by
    have hn' := (hardHBTriage_long_iff x a κ n _).mp (mem_filter.mp hi).2
    apply (lt_div_iff₀ hb).mpr
    change (1-2*a)*Real.log (n : ℝ) < Real.log (hardHBFactorAt l i : ℝ)
    rw [← Real.log_rpow hn₀]
    exact Real.log_lt_log (Real.rpow_pos_of_pos hn₀ _) hn'
  have hBall (T : Finset ℕ) (hT : T ⊆ S) :
      (a ≤ (∑ i ∈ T,u i) ∧ (∑ i ∈ T,u i) ≤ 1-a) ↔
        T ∈ hardHBTypeIIBalancedSubsets D l := by
    let p := hardHBIndexedProduct l T
    have hp : (0 : ℝ) < p := by exact_mod_cast hPos T hT
    have hLo : a ≤ Real.log (p : ℝ)/b ↔ (n : ℝ)^a ≤ (p : ℝ) := by
      rw [le_div_iff₀ hb]
      change a*Real.log (n : ℝ) ≤ Real.log (p : ℝ) ↔ _
      rw [← Real.log_rpow hn₀,Real.log_le_log_iff (Real.rpow_pos_of_pos hn₀ _) hp]
    have hHi : Real.log (p : ℝ)/b ≤ 1-a ↔ (p : ℝ) ≤ (n : ℝ)^(1-a) := by
      rw [div_le_iff₀ hb]
      change Real.log (p : ℝ) ≤ (1-a)*Real.log (n : ℝ) ↔ _
      rw [← Real.log_rpow hn₀,Real.log_le_log_iff hp (Real.rpow_pos_of_pos hn₀ _)]
    rw [hLog T hT,hLo,hHi]
    exact ((hardHBTriage_balanced_iff x a κ n p).symm).trans
      (by simp only [hardHBTypeIIBalancedSubsets,mem_filter,mem_powerset,S] at hT ⊢; tauto)
  have hAx (i : ℕ) (hi : i ∈ L) :
      u i + (∑ k ∈ S \ L,u k) < a ↔
        ((hardHBShortProduct D l*hardHBFactorAt l i : ℕ) : ℝ) < (n : ℝ)^a := by
    let T := insert i (S \ L)
    have hI : i ∉ S \ L := fun hh => (mem_sdiff.mp hh).2 hi
    have hT : T ⊆ S := insert_subset (hLS hi) sdiff_subset
    have hProd : hardHBIndexedProduct l T = hardHBShortProduct D l*hardHBFactorAt l i := by
      change (∏ k ∈ insert i (S \ L), hardHBFactorAt l k) =
        (∏ k ∈ S \ L, hardHBFactorAt l k)*hardHBFactorAt l i
      rw [prod_insert hI,mul_comm]
    have hPos' : 0 < ((hardHBShortProduct D l*hardHBFactorAt l i : ℕ) : ℝ) := by
      exact_mod_cast (hProd ▸ hPos T hT)
    rw [← sum_insert hI,hLog T hT,hProd,div_lt_iff₀ hb]
    change Real.log ((hardHBShortProduct D l*hardHBFactorAt l i : ℕ) : ℝ) <
      a*Real.log (n : ℝ) ↔ _
    rw [← Real.log_rpow hn₀,Real.log_lt_log_iff hPos' (Real.rpow_pos_of_pos hn₀ _)]
  have hRaw := hardHB_threeLong_noBalanced_iff_shortPlusEach S L u ha hLS hThree.1
    (fun i _ => div_nonneg (Real.log_natCast_nonneg _) hb.le) hTotal hLong
  change ¬(hardHBTypeIIBalancedSubsets D l).Nonempty ↔ ∀ i ∈ L, _
  constructor
  · intro hNo i hi
    apply (hAx i hi).mp
    apply hRaw.mp _ i hi
    intro T hT
    exact not_and_or.mp (fun h => hNo ⟨T,(hBall T hT).mp h⟩)
  · intro hAxes hNonempty
    obtain ⟨T,hT⟩ := hNonempty
    have hSub : T ⊆ S := mem_powerset.mp (mem_filter.mp hT).1
    have hNot := hRaw.mpr (fun i hi => (hAx i hi).mpr (hAxes i hi)) T hSub
    exact (not_and_or.mpr hNot) ((hBall T hSub).mpr hT)
theorem hardHBThreeLongTypeIII_iff_axis_endpoints
    {x a κ : ℝ} {n : ℕ} {j : Fin 6} {l : List ℕ} (hn : 1 < n)
    (hl : l ∈ hardHBOrderedOrderSupport n j) (ha : 1/3 ≤ a) (ha' : a ≤ 2/5) :
    let D := hardHBTriageCuts x a κ n
    hardHBThreeLongTypeIII D j l ↔
      hardHBThreeLongFree D j l ∧ hardHBShortProduct D l ∈ Icc 1 D.short ∧
      ∀ i ∈ hardHBLongIndices D l,
        ((hardHBShortProduct D l*hardHBFactorAt l i : ℕ) : ℝ) < (n : ℝ)^a := by
  let D := hardHBTriageCuts x a κ n
  let m := hardHBShortProduct D l
  change hardHBThreeLongTypeIII D j l ↔ hardHBThreeLongFree D j l ∧ m ∈ Icc 1 D.short ∧ _
  constructor
  · rintro ⟨hNo,_,hThree,hCut⟩
    exact ⟨hThree,hCut,(hardHB_noBalanced_iff_each_long_short_lt hn hl ha' hThree).mp hNo⟩
  · rintro ⟨hThree,hCut,hAx⟩
    refine ⟨(hardHB_noBalanced_iff_each_long_short_lt hn hl ha' hThree).mpr hAx,?_,hThree,hCut⟩
    rintro ⟨i,hi,hLarge⟩
    have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn.le
    have hLe : (hardHBFactorAt l i : ℝ) ≤ (n : ℝ)^(1-a) := by
      by_cases hLong : i ∈ hardHBLongIndices D l
      · have hM : (hardHBFactorAt l i : ℝ) ≤ ((m*hardHBFactorAt l i : ℕ) : ℝ) := by
          exact_mod_cast (show hardHBFactorAt l i ≤ m*hardHBFactorAt l i from
            (one_mul _).symm.trans_le (Nat.mul_le_mul_right _ (mem_Icc.mp hCut).1))
        exact (hM.trans (hAx i hLong).le).trans
          (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith))
      · have hs : hardHBFactorAt l i ≤ D.long :=
          le_of_not_gt (fun he => hLong (mem_filter.mpr ⟨hi,he⟩))
        have hLower : (hardHBFactorAt l i : ℝ) ≤ (n : ℝ)^(1-2*a) :=
          (Nat.cast_le.mpr hs).trans (Nat.floor_le (Real.rpow_nonneg hn₀ _))
        exact hLower.trans (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith))
    exact (not_lt_of_ge (Nat.le_floor hLe)) hLarge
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
/- H1BTypeIIIHardHBOrderedPrefixReturn -/
section
noncomputable section
open Finset Filter
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
private def hardHBOrderShortCoordinates (x κ : ℝ) (o : Fin 4) : Finset (HardHBOrderSixShort o) :=
  (Fintype.piFinset (fun _ : Fin (o.val+3) => Icc 1 ⌊x^κ⌋₊)) ×ˢ
    (Fintype.piFinset (fun _ : Fin o.val => Icc 1 ⌊x^κ⌋₊))
end H1Tail.TypeIII
end
end
/- H1WuPrimeBox -/
section
noncomputable section
open Finset Filter Real H1AWu H1Transfer H1ShellCounts TwinH2
open MathlibNt.SieveTheory.LiLiuPrereqWF H1Tail.TypeIII
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
private def κ : ℝ := 1/2000000
theorem κ_pos : 0 < κ := by norm_num [κ]
theorem κ_max : κ ≤ 1/1000 := by norm_num [κ]
private def cutoff (x : ℝ) (j : ℕ) := min (2/5) (wuTailBoxExponent x (2^j)+κ/50)
private def marks (A : Band) (x : ℝ) (j : ℕ) :=
  (Uniform.box x A.a A.b).filter (fun q => hardHBWuFirstDyadicIndex q = j)
private def residual (A : Band) (x : ℝ) :=
  (Icc 1 ⌊x^(Uniform.level A.a)⌋₊).filter (fun d => d.Coprime 2)
private def pairs (A : Band) (x : ℝ) (j : ℕ) := marks A x j ×ˢ residual A x
private def code : (ℕ × ℕ) ↪ HardHBOriginalMarkedSieveTag 0 where
  toFun p := (p.1,[],fun _ => 1,p.2)
  inj' := by
    intro a b h
    exact congrArg (fun p : HardHBOriginalMarkedSieveTag 0 => (p.1,p.2.2.2)) h
private def block (A : Band) (x : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) (o : Fin 4) :
    HardHBOriginalLogBox (HardHBOriginalMarkedSieveTag 0) (HardHBOrderSixShort o) where
  lo := fun _ => ⌊x^(1-2*cutoff x j)⌋₊
  hi := fun _ => ⌊2*x⌋₊
  weak := ∅
  strict := ∅
  logAxis := 2
  tags := (pairs A x j).map code
  mark := Prod.fst
  extra := fun _ => 1
  sieve := fun p => p.2.2.2
  sieveWeight := fun p => (f p.2.2.2 : ℂ)
  shorts := (hardHBOrderShortCoordinates x κ o).filter
    (fun s => hardHBOrderSixShortProduct s ∈ Icc 1 ⌊x^κ⌋₊)
  shortProduct := hardHBOrderSixShortProduct
  shortWeight := hardHBOrderSixShortWeight ⌊(2*x)^(1/6 : ℝ)⌋₊
variable {A : Band} {x : ℝ} {j : ℕ} {f : ArithmeticFunction ℝ} {o : Fin 4}
theorem mark_data {q : ℕ} (h : q ∈ marks A x j) :
    q ∈ tailPrimeBand x ∧ hardHBWuInteriorMark x q ∧
    q ∈ Ioc (2^j) (2*2^j) ∧ A.a < wuMarkExponent x q ∧ wuMarkExponent x q ≤ A.b := by
  obtain ⟨hq,he⟩ := mem_filter.mp h
  obtain ⟨hin,hl,hr⟩ := mem_filter.mp hq
  obtain ⟨ht,h₃,h₅⟩ := mem_filter.mp hin
  have hp := (mem_filter.mp ht).2.1
  refine ⟨ht,⟨h₅,h₃⟩,he ▸ hardHBWuFirstDyadicIndex_mem hp.two_le,?_,?_⟩
  · simpa [Uniform.markTime,chenAngle,wuMarkExponent] using hl
  · simpa [Uniform.markTime,chenAngle,wuMarkExponent] using hr
theorem tag_set (A : Band) (x : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) (o : Fin 4) :
    (block A x j f o).tailTags x = (pairs A x j).map code := by
  refine filter_eq_self.mpr ?_
  intro p hp
  obtain ⟨r,hr,rfl⟩ := mem_map.mp hp
  exact (mark_data (mem_product.mp hr).1).1
theorem decode (A : Band) (x : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) (o : Fin 4) (p : ℕ × ℕ) :
    (block A x j f o).modulusPair (code p) = p := by
  change (p.1,1*p.2) = p
  simp
theorem pair_set (A : Band) (x : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) (o : Fin 4) :
    (block A x j f o).modulusPairs x = pairs A x j := by
  rw [HardHBOriginalLogBox.modulusPairs,tag_set]
  ext p
  constructor
  · intro hp
    obtain ⟨_,h,rfl⟩ := mem_image.mp hp
    obtain ⟨r,hr,rfl⟩ := mem_map.mp h
    rwa [decode]
  exact fun hp => mem_image.mpr ⟨code p,mem_map.mpr ⟨p,hp,rfl⟩,decode _ _ _ _ _ _⟩
theorem coefficient {p : ℕ × ℕ} (hp : p ∈ (block A x j f o).modulusPairs x) :
    (block A x j f o).modulusCoefficient x p = (f p.2 : ℂ) := by
  rw [pair_set] at hp
  rw [HardHBOriginalLogBox.modulusCoefficient,tag_set]
  have he : ((pairs A x j).map code).filter
      (fun t => (block A x j f o).modulusPair t = p) = {code p} := by
    ext t
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨ht,he⟩
      obtain ⟨r,hr,rfl⟩ := mem_map.mp ht
      rw [decode] at he
      rw [he]
    · rintro rfl
      exact ⟨mem_map.mpr ⟨p,hp,rfl⟩,decode _ _ _ _ _ _⟩
  rw [he,sum_singleton]
  rfl
theorem coefficient_le_one (hf : BoundedOne f) {p : ℕ × ℕ}
    (hp : p ∈ (block A x j f o).modulusPairs x) :
    ‖(block A x j f o).modulusCoefficient x p‖ ≤ 1 := by
  rw [coefficient hp,Complex.norm_real,Real.norm_eq_abs]
  exact hf _
end H1Tail.Flow.PrimeBox
end
end
/- H1WuSmallTriple -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
theorem cut_bounds (x : ℝ) (j : ℕ) :
    1/3 ≤ cutoff x j ∧ cutoff x j ≤ 2/5 ∧ cutoff x j ≤ wuTailBoxExponent x (2^j)+κ/25 := by
  obtain ⟨hl,hu⟩ := wuTailBoxExponent_mem x (2^j)
  exact ⟨le_min (by norm_num) (by linarith only [hl,κ_pos]),min_le_left _ _,
    (min_le_right _ _).trans (by linarith only [κ_pos])⟩
end H1Tail.Flow.PrimeBox
end
end
/- H1BTypeIIIHardHBAboveShortGeometry -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace H1Tail.TypeIII
theorem hardHBShortProduct_lt_rpow_of_threeLong
    {x a κ : ℝ} {n : ℕ} {o : Fin 6} {l : List ℕ}
    (hn : 1 < n) (ha : a ≤ 2/5) (hl : l ∈ hardHBOrderedOrderSupport n o)
    (hNo : ¬(hardHBTypeIIBalancedSubsets (hardHBTriageCuts x a κ n) l).Nonempty)
    (hThree : hardHBThreeLongFree (hardHBTriageCuts x a κ n) o l) :
    (hardHBShortProduct (hardHBTriageCuts x a κ n) l : ℝ) < (n : ℝ)^((3*a-1)/2) := by
  let D := hardHBTriageCuts x a κ n
  let L := hardHBLongIndices D l
  let T := hardHBShortProduct D l
  let f := hardHBFactorAt l
  have hnR : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hnR
  have hL : L.card = 3 := hThree.1
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (by omega : 1 < L.card)
  have hj' : j ∈ L.erase i := mem_erase.mpr ⟨Ne.symm hij,hj⟩
  have hR : 0 < ((L.erase i).erase j).card := by
    rw [card_erase_of_mem hj',card_erase_of_mem hi,hL]
    decide
  obtain ⟨k,hk⟩ := card_pos.mp hR
  have hk' := (mem_erase.mp hk).2
  have hkL := (mem_erase.mp hk').2
  have hjk : j ≠ k := Ne.symm (mem_erase.mp hk).1
  have hik : i ≠ k := Ne.symm (mem_erase.mp hk').1
  have hFin : ({i,j,k} : Finset ℕ) = L :=
    eq_of_subset_of_card_le (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hkL)))
      (by rw [hL]; simp [hij,hik,hjk])
  have hf (i : ℕ) (hi : i ∈ L) : (n : ℝ)^(1-2*a) < (f i : ℝ) :=
    (hardHBTriage_long_iff x a κ n (f i)).mp (mem_filter.mp hi).2
  have hfpos (i : ℕ) (hi : i ∈ L) : 0 < (f i : ℝ) :=
    (Real.rpow_pos_of_pos hn₀ _).trans (hf i hi)
  have hPair (u v : ℕ) (hu : u ∈ L) (hv : v ∈ L) (hne : u ≠ v) :
      (1-a)*Real.log (n : ℝ) < Real.log (f u : ℝ)+Real.log (f v : ℝ) := by
    have hp : hardHBIndexedProduct l {u,v} = f u*f v := by simp [hardHBIndexedProduct,f,hne]
    have hsub : ({u,v} : Finset ℕ) ⊆ range l.length :=
      insert_subset (mem_filter.mp hu).1 (singleton_subset_iff.mpr (mem_filter.mp hv).1)
    have hlo : (n : ℝ)^a < (f u : ℝ)*(f v : ℝ) := calc
      _ ≤ (n : ℝ)^((1-2*a)+(1-2*a)) :=
        Real.rpow_le_rpow_of_exponent_le hnR.le (by linarith only [ha])
      _ = _ := Real.rpow_add hn₀ _ _
      _ < _ := mul_lt_mul'' (hf u hu) (hf v hv) (Real.rpow_nonneg hn₀.le _)
        (Real.rpow_nonneg hn₀.le _)
    have hup : (n : ℝ)^(1-a) < (f u : ℝ)*(f v : ℝ) := by
      by_contra! he
      apply hNo
      refine ⟨{u,v},mem_filter.mpr ⟨mem_powerset.mpr hsub,?_⟩⟩
      apply (hardHBTriage_balanced_iff x a κ n (hardHBIndexedProduct l {u,v})).mpr
      simpa only [hp,Nat.cast_mul] using And.intro hlo.le he
    have he := Real.log_lt_log (Real.rpow_pos_of_pos hn₀ _) hup
    rwa [Real.log_rpow hn₀, Real.log_mul (hfpos u hu).ne' (hfpos v hv).ne'] at he
  have hprod : T*(f i*f j*f k) = n := by
    have h := hardHBShortMul_longProduct D hl
    rw [show hardHBLongIndices D l = {i,j,k} from hFin.symm,hardHBIndexedProduct,
      prod_insert (by simp [hij,hik]),prod_insert (by simp [hjk]),prod_singleton] at h
    simpa only [f,T,mul_assoc] using h
  have hT : T ≠ 0 := by intro hz; rw [hz,zero_mul] at hprod; omega
  have hprodR : (T : ℝ)*((f i : ℝ)*(f j : ℝ)*(f k : ℝ)) = (n : ℝ) := by exact_mod_cast hprod
  have hlog := congrArg Real.log hprodR
  have hLongPos := mul_pos (mul_pos (hfpos i hi) (hfpos j hj)) (hfpos k hkL)
  rw [Real.log_mul (Nat.cast_ne_zero.mpr hT) hLongPos.ne',
    Real.log_mul (mul_pos (hfpos i hi) (hfpos j hj)).ne' (hfpos k hkL).ne',
    Real.log_mul (hfpos i hi).ne' (hfpos j hj).ne'] at hlog
  apply (Real.log_lt_log_iff (by exact_mod_cast Nat.pos_of_ne_zero hT)
    (Real.rpow_pos_of_pos hn₀ _)).mp
  rw [Real.log_rpow hn₀]
  linarith only [hlog,hPair i j hi hj hij,hPair i k hi hkL hik,hPair j k hj hkL hjk]
end H1Tail.TypeIII
end
end
/- H1WuPrefixPieces -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
private def smallTriple (A : Band) (x Y : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) :=
  hardHBSiftedPrefixTypeIIISum x Y (cutoff x j) κ (block A x j f 0)
private def largeTriple (A : Band) (x Y : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) :=
  hardHBSiftedPrefixPiece x Y (block A x j f 0) (fun n o l =>
    hardHBThreeLongAboveShortCut (hardHBTriageCuts x (cutoff x j) κ n) o l)
end H1Tail.Flow.PrimeBox
end
end
/- H1WuPrimeReturn -/
section
noncomputable section
open Finset Filter Real H1AWu H1Transfer H1ShellCounts TwinH2 H1Tail.TypeIII
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
theorem modulus_range {x : ℝ} (hx : 1 ≤ x) (A : Band) (j : ℕ) (f : ArithmeticFunction ℝ)
    (p : ℕ × ℕ) (hp : p ∈ (block A x j f 0).modulusPairs x) :
    0 < p.1*p.2 ∧ p.1*p.2 ≤ ⌊x⌋₊ := by
  rw [pair_set] at hp
  obtain ⟨hq,hr⟩ := mem_product.mp hp
  have hq₀ := (mem_filter.mp (mark_data hq).1).2.1.pos
  have hd := mem_Icc.mp (mem_filter.mp hr).1
  refine ⟨Nat.mul_pos hq₀ hd.1,Nat.le_floor ?_⟩
  obtain ⟨_,_,_,_,ht⟩ := mark_data hq
  have hx₀ := zero_lt_one.trans_le hx
  have hu : (p.2 : ℝ) ≤ x^(Uniform.level A.a) :=
    (Nat.le_floor_iff (rpow_nonneg hx₀.le _)).mp hd.2
  have hq' := (mem_filter.mp (mark_data hq).1).2.2.1
  have hx' : 1 < x := by
    rcases hx.eq_or_lt with he | he
    · subst x
      have h₅ := (mark_data hq).2.1.1
      have hpr := (mem_filter.mp (mark_data hq).1).2.1.two_le
      have hl : (2 : ℝ) ≤ p.1 := by exact_mod_cast hpr
      linarith only [h₅,pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hl 5]
    exact he
  have hq'' : (p.1 : ℝ) ≤ x^A.b := by
    have h := (mem_filter.mp hq).1
    rw [Uniform.box_interval hx' A.hi,mem_filter,mem_Ioc] at h
    exact (Nat.le_floor_iff (rpow_nonneg hx₀.le _)).mp h.1.2
  rw [Nat.cast_mul]
  refine (mul_le_mul hq'' hu (Nat.cast_nonneg _) (rpow_nonneg hx₀.le _)).trans ?_
  rw [← rpow_add hx₀]
  simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx
    (show A.b+Uniform.level A.a ≤ 1 by unfold Uniform.level; linarith only [A.hi,A.lo])
end H1Tail.Flow.PrimeBox
end
end
/- H1BTypeIIFullLevelWuRectangleReturn -/
section
noncomputable section
open Finset H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Classical
namespace H1Tail.TypeIII
private theorem sum_hardHBPrimeDiscrepancy_eq_bilinear (T U : Finset ℕ) (α β : ℕ → ℝ) (d : ℕ) :
    (∑ m ∈ T, ∑ n ∈ U, α m*β n*hardHBPrimeDiscrepancy d (m*n)) =
      bilinearDiscrepancy T U α β (-2) d := by
  have hAtom (m n : ℕ) : α m*β n*hardHBPrimeDiscrepancy d (m*n) =
      (if Int.ModEq d ((m : ℤ)*n) (-2) then α m*β n else 0) -
        (if (m*n).Coprime d then α m*β n else 0)/(d.totient : ℝ) := by
    have hCong : Int.ModEq d ((m : ℤ)*n) (-2) ↔ d ∣ m*n+2 := by
      constructor
      · intro h
        have h' : (d : ℤ) ∣ ((m*n+2 : ℕ) : ℤ) := by
          simpa only [neg_sub,sub_neg_eq_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
            dvd_neg.mpr (Int.modEq_iff_dvd.mp h)
        exact_mod_cast h'
      · intro h
        have h' : (d : ℤ) ∣ ((m*n+2 : ℕ) : ℤ) := by exact_mod_cast h
        apply Int.modEq_iff_dvd.mpr
        apply dvd_neg.mp
        simpa only [neg_sub,sub_neg_eq_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h'
    rw [hardHBPrimeDiscrepancy]
    simp only [div_eq_mul_inv]
    by_cases h : Int.ModEq d ((m : ℤ)*n) (-2)
    · rw [if_pos h,if_pos (hCong.mp h)]
      split_ifs <;> ring
    · rw [if_neg h,if_neg (fun h' => h (hCong.mpr h'))]
      split_ifs <;> ring
  unfold bilinearDiscrepancy
  simp_rw [hAtom,sum_sub_distrib,← sum_div]
theorem hardHBOrderedRectangle_discrepancy_eq_bilinear {P y : ℕ} (j : Fin 6)
    (boxes : List (Finset ℕ)) (labels : List Bool)
    (hBoxes : boxes.length = 2*(j.val+1)) (hLabels : labels.length = 2*(j.val+1))
    (S T U : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (d : ℕ) :
    let fs := hardHBBoxFunctions P (hardHBOrderedFunctions y j) boxes
    let α := hardHBBoxAxis fs labels true
    let β := hardHBBoxAxis fs labels false
    (∀ m n, α m*β n ≠ 0 → (m*n ∈ S ↔ m ∈ T ∧ n ∈ U)) →
    (∑ s ∈ S, (∑ l ∈ (hardHBOrderedOrderSupport s j).filter
      (List.Forall₂ (fun B n => n ∈ B) boxes), hardHBOrderedCoeff y j l*roughCoprimeWeight P s) *
      hardHBPrimeDiscrepancy d s) =
      hardHBOrderedSign j*bilinearDiscrepancy T U α β (-2) d := by
  intro fs α β hSupp
  let K (p : ℕ × ℕ) := α p.1*β p.2*hardHBPrimeDiscrepancy d (p.1*p.2)
  let R := T ×ˢ U
  let V := R.filter (fun p => p.1*p.2 ∈ S)
  have hMap (p : ℕ × ℕ) (hp : p ∈ V) : p.1*p.2 ∈ S := (mem_filter.mp hp).2
  have hFiber (s : ℕ) (hs : s ∈ S) : V.filter (fun p => p.1*p.2 = s) ⊆ s.divisorsAntidiagonal := by
    intro p hp
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hp).2,(hS s hs).ne'⟩
  have hTerm (s : ℕ) (hs : s ∈ S) :
      (∑ p ∈ s.divisorsAntidiagonal, α p.1*β p.2)*hardHBPrimeDiscrepancy d s =
        ∑ p ∈ V.filter (fun p => p.1*p.2 = s), K p := by
    rw [sum_mul]
    have hCong (p : ℕ × ℕ) (hp : p ∈ s.divisorsAntidiagonal) :
        α p.1*β p.2*hardHBPrimeDiscrepancy d s = K p := by
      dsimp only [K]
      rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
    calc
      _ = ∑ p ∈ s.divisorsAntidiagonal, K p := sum_congr rfl hCong
      _ = _ := by
        symm
        apply sum_subset (hFiber s hs)
        intro p hp hpOut
        have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hZero : α p.1*β p.2 = 0 := by
          by_contra hn
          have hPair := (hSupp p.1 p.2 hn).mp (he.symm ▸ hs)
          exact hpOut (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr hPair,he.symm ▸ hs⟩,he⟩)
        simp only [K,hZero,zero_mul]
  have hAll : (∑ p ∈ V, K p) = ∑ p ∈ R, K p := by
    apply sum_subset (filter_subset _ _)
    intro p hp hpOut
    have hZero : α p.1*β p.2 = 0 := by
      by_contra hn
      exact hpOut (mem_filter.mpr ⟨hp,(hSupp p.1 p.2 hn).mpr (mem_product.mp hp)⟩)
    simp only [K,hZero,zero_mul]
  calc
    _ = ∑ s ∈ S, hardHBOrderedSign j*(∑ p ∈ s.divisorsAntidiagonal, α p.1*β p.2)*
        hardHBPrimeDiscrepancy d s := by
      apply sum_congr rfl
      intro s hs
      rw [hardHBOrderedBox_eq_twoAxis j boxes labels hBoxes hLabels]
    _ = hardHBOrderedSign j*(∑ s ∈ S, ∑ p ∈ V.filter (fun p => p.1*p.2 = s), K p) := by
      rw [mul_sum]
      exact sum_congr rfl fun s hs => by rw [mul_assoc,hTerm s hs]
    _ = hardHBOrderedSign j*(∑ p ∈ V, K p) :=
      congrArg (hardHBOrderedSign j*·) (sum_fiberwise_of_maps_to hMap K)
    _ = _ := by
      rw [hAll]
      simp only [R,sum_product,K,sum_hardHBPrimeDiscrepancy_eq_bilinear]
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelWuMovingSelector -/
section
noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace H1Tail.TypeIII
theorem hardHBIndexedProduct_mul_complement {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) {I : Finset ℕ} (hI : I ⊆ range l.length) :
    hardHBIndexedProduct l I*hardHBIndexedProduct l (range l.length \ I) = n := by
  rw [mul_comm]
  exact (prod_sdiff (f := hardHBFactorAt l) hI).trans
    ((hardHBIndexedProduct_range l).trans (mem_hardHBOrderedFactors_iff.mp hl).2.2)
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelWuShortOrderedGeometry -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace H1Tail.TypeIII
private def hardHBFixedShortProduct (l : List ℕ) (L : Finset ℕ) : ℕ :=
  hardHBIndexedProduct l (range l.length \ L)
theorem hardHBThreeLongAboveShortCut_fixed_slots_iff {x a κ : ℝ} (hx : 0 ≤ x)
    {n : ℕ} {j : Fin 6} {l : List ℕ} (hn : 1 < n) (hl : l ∈ hardHBOrderedOrderSupport n j)
    (ha : 1/3 ≤ a) (ha' : a ≤ 2/5) {L : Finset ℕ}
    (hL : L ⊆ range l.length) (hCard : L.card = 3) (hFree : ∀ i ∈ L, j.val+1 ≤ i) :
    (hardHBThreeLongAboveShortCut (hardHBTriageCuts x a κ n) j l ∧
      hardHBLongIndices (hardHBTriageCuts x a κ n) l = L) ↔
    x^κ < (hardHBFixedShortProduct l L : ℝ) ∧
      ∀ i ∈ L, (n : ℝ)^(1-2*a) < (hardHBFactorAt l i : ℝ) ∧
        ((hardHBFixedShortProduct l L*hardHBFactorAt l i : ℕ) : ℝ) < (n : ℝ)^a := by
  let D := hardHBTriageCuts x a κ n
  let E := hardHBTriageCuts (n : ℝ) a 1 n
  let m := hardHBFixedShortProduct l L
  have hn₀ : 0 < n := Nat.zero_lt_one.trans hn
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn
  have hLongSame : hardHBLongIndices E l = hardHBLongIndices D l := rfl
  have hShortSame : hardHBShortProduct E l = hardHBShortProduct D l := rfl
  have hmDiv : m ∣ n := by
    refine ⟨hardHBIndexedProduct l L,?_⟩
    rw [mul_comm]
    exact (hardHBIndexedProduct_mul_complement hl hL).symm
  have hmPos : 0 < m := Nat.pos_of_dvd_of_pos hmDiv hn₀
  have hmMem : m ∈ Icc 1 E.short := by
    have hCut : E.short = n := by simp [E,hardHBTriageCuts]
    exact mem_Icc.mpr ⟨hmPos,hCut ▸ Nat.le_of_dvd hn₀ hmDiv⟩
  have hShortOfLong (h : hardHBLongIndices D l = L) : hardHBShortProduct D l = m := by
    rw [hardHBShortProduct,h]
    rfl
  have hLongMem (i : ℕ) (hi : i ∈ range l.length) :
      i ∈ hardHBLongIndices D l ↔ (n : ℝ)^(1-2*a) < (hardHBFactorAt l i : ℝ) := by
    exact (mem_filter.trans (and_iff_right hi)).trans (hardHBTriage_long_iff x a κ n _)
  have hAxis := hardHBThreeLongTypeIII_iff_axis_endpoints (x := (n : ℝ)) (κ := (1 : ℝ)) hn hl ha ha'
  constructor
  · rintro ⟨hAbove,hEq⟩
    have hShort := hShortOfLong hEq
    have hIII : hardHBThreeLongTypeIII E j l :=
      ⟨hAbove.1,hAbove.2.1,hAbove.2.2.1,by rwa [hShortSame,hShort]⟩
    have hCut := hardHBThreeLongAboveShortCut_bound hx hAbove
    change x^κ < (hardHBShortProduct D l : ℝ) at hCut
    rw [hShort] at hCut
    refine ⟨hCut,?_⟩
    intro i hi
    have hiD : i ∈ hardHBLongIndices D l := hEq.symm ▸ hi
    have hUpper := (hAxis.mp hIII).2.2 i (hLongSame.symm ▸ hiD)
    rw [hShortSame,hShort] at hUpper
    exact ⟨(hLongMem i (hL hi)).mp hiD,hUpper⟩
  · rintro ⟨hCut,hEnds⟩
    have hLlong : L ⊆ hardHBLongIndices D l :=
      fun i hi => (hLongMem i (hL hi)).mpr (hEnds i hi).1
    obtain ⟨i,hi⟩ := card_pos.mp (by rw [hCard]; decide : 0 < L.card)
    have hmSmall : (m : ℝ) < (n : ℝ)^(1-2*a) := by
      by_contra! h
      have hpow : (n : ℝ)^a ≤ (n : ℝ)^(1-2*a)*(n : ℝ)^(1-2*a) := by
        rw [← rpow_add (zero_lt_one.trans hn₁)]
        exact rpow_le_rpow_of_exponent_le hn₁.le (by linarith only [ha'])
      have hpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hmPos
      have hlt := mul_lt_mul_of_pos_left (hEnds i hi).1 hpos
      have := mul_le_mul_of_nonneg_right h (rpow_nonneg (Nat.cast_nonneg n) (1-2*a))
      have hEnd := (hEnds i hi).2
      change ((m*hardHBFactorAt l i : ℕ) : ℝ) < (n : ℝ)^a at hEnd
      rw [Nat.cast_mul] at hEnd
      exact (not_lt_of_ge (hpow.trans (this.trans hlt.le))) hEnd
    have hlLong : hardHBLongIndices D l ⊆ L := by
      intro i hi
      by_contra hNot
      have hiRange : i ∈ range l.length := (mem_filter.mp hi).1
      have hdiv : hardHBFactorAt l i ∣ m :=
        dvd_prod_of_mem _ (mem_sdiff.mpr ⟨hiRange,hNot⟩)
      exact ((hLongMem i hiRange).mp hi).not_ge
        ((Nat.cast_le.mpr (Nat.le_of_dvd hmPos hdiv)).trans hmSmall.le)
    have hEq := Subset.antisymm hlLong hLlong
    have hShort := hShortOfLong hEq
    have hThree : hardHBThreeLongFree D j l := by
      unfold hardHBThreeLongFree
      rw [hEq]
      exact ⟨hCard,hFree⟩
    have hIII : hardHBThreeLongTypeIII E j l := hAxis.mpr
      ⟨hThree,by rwa [hShortSame,hShort],fun i hi => by
        rw [hShortSame,hShort]
        exact (hEnds i ((hLongSame.trans hEq) ▸ hi)).2⟩
    refine ⟨⟨hIII.1,hIII.2.1,hThree,?_⟩,hEq⟩
    change D.short < hardHBShortProduct D l
    rw [hShort]
    exact (Nat.floor_lt (rpow_nonneg hx _)).mpr hCut
private theorem hardHBIndexedProduct_relative_le {R : ℝ} (hR : 1 ≤ R)
    {l l' : List ℕ} {I : Finset ℕ} (hI : I.card ≤ 12)
    (hComp : ∀ i ∈ I, (hardHBFactorAt l i : ℝ) ≤ R*(hardHBFactorAt l' i : ℝ)) :
    (hardHBIndexedProduct l I : ℝ) ≤ R^12*(hardHBIndexedProduct l' I : ℝ) := by
  simp only [hardHBIndexedProduct,Nat.cast_prod]
  calc
    _ ≤ ∏ i ∈ I, R*(hardHBFactorAt l' i : ℝ) :=
      prod_le_prod (fun _ _ => Nat.cast_nonneg _) hComp
    _ = R^I.card*(∏ i ∈ I, (hardHBFactorAt l' i : ℝ)) := by rw [prod_mul_distrib,prod_const]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR hI) (by positivity)
theorem hardHBThreeLongAboveShortCut_changed_mem_ratioBand {x a κ R : ℝ} (hx : 0 ≤ x)
    (ha : 1/3 ≤ a) (ha' : a ≤ 2/5) (hR : 1 ≤ R)
    {n n' : ℕ} {j : Fin 6} {l l' : List ℕ}
    (hn : 1 < n) (hn' : 1 < n')
    (hl : l ∈ hardHBOrderedOrderSupport n j) (hl' : l' ∈ hardHBOrderedOrderSupport n' j)
    {L : Finset ℕ} (hL : L ⊆ range l.length) (hCard : L.card = 3) (hFree : ∀ i ∈ L, j.val+1 ≤ i)
    (hComp : ∀ i ∈ range l.length, (hardHBFactorAt l i : ℝ) ≤ R*(hardHBFactorAt l' i : ℝ) ∧
      (hardHBFactorAt l' i : ℝ) ≤ R*(hardHBFactorAt l i : ℝ))
    (hChange : ¬((hardHBThreeLongAboveShortCut (hardHBTriageCuts x a κ n) j l ∧
      hardHBLongIndices (hardHBTriageCuts x a κ n) l = L) ↔
      (hardHBThreeLongAboveShortCut (hardHBTriageCuts x a κ n') j l' ∧
        hardHBLongIndices (hardHBTriageCuts x a κ n') l' = L))) :
    (∃ α ∈ ({1-2*a,a} : Finset ℝ), ∃ v : ℕ, v ∣ n ∧
      (n : ℝ)^α ≤ R^24*(v : ℝ) ∧ (v : ℝ) ≤ R^24*(n : ℝ)^α) ∨
    (∃ v : ℕ, v ∣ n ∧ x^κ ≤ R^24*(v : ℝ) ∧ (v : ℝ) ≤ R^24*x^κ) := by
  have hLen := (mem_hardHBOrderedFactors_iff.mp hl).2.1
  have hLen' := (mem_hardHBOrderedFactors_iff.mp hl').2.1
  have hEq : l'.length = l.length := hLen'.trans hLen.symm
  let N := range l.length
  let I := N \ L
  have hN : N.card ≤ 12 := by
    have hj := j.isLt
    simpa only [N,card_range] using (show l.length ≤ 12 by omega)
  have hCmp (S : Finset ℕ) (hS : S ⊆ N) :
      (hardHBIndexedProduct l S : ℝ) ≤ R^12*(hardHBIndexedProduct l' S : ℝ) ∧
        (hardHBIndexedProduct l' S : ℝ) ≤ R^12*(hardHBIndexedProduct l S : ℝ) :=
    ⟨hardHBIndexedProduct_relative_le hR ((card_le_card hS).trans hN)
      (fun i hi => (hComp i (hS hi)).1),
      hardHBIndexedProduct_relative_le hR ((card_le_card hS).trans hN)
        (fun i hi => (hComp i (hS hi)).2)⟩
  have hDiv (S : Finset ℕ) (hS : S ⊆ N) : hardHBIndexedProduct l S ∣ n :=
    ⟨_,(hardHBIndexedProduct_mul_complement hl hS).symm⟩
  have hProd : (n : ℝ) ≤ R^12*(n' : ℝ) ∧ (n' : ℝ) ≤ R^12*(n : ℝ) := by
    have h₁ : hardHBIndexedProduct l N = n :=
      (hardHBIndexedProduct_range l).trans (mem_hardHBOrderedFactors_iff.mp hl).2.2
    have h₂ : hardHBIndexedProduct l' N = n' := by
      rw [show N = range l'.length by simp only [N,hEq],hardHBIndexedProduct_range,
        (mem_hardHBOrderedFactors_iff.mp hl').2.2]
    simpa only [h₁,h₂] using hCmp N Subset.rfl
  have hCmp' (i : ℕ) (hi : i ∈ L) :
      ((hardHBFixedShortProduct l L*hardHBFactorAt l i : ℕ) : ℝ) ≤
        R^12*((hardHBFixedShortProduct l' L*hardHBFactorAt l' i : ℕ) : ℝ) ∧
      ((hardHBFixedShortProduct l' L*hardHBFactorAt l' i : ℕ) : ℝ) ≤
        R^12*((hardHBFixedShortProduct l L*hardHBFactorAt l i : ℕ) : ℝ) := by
    have hiI : i ∉ I := fun h => (mem_sdiff.mp h).2 hi
    have hSub : insert i I ⊆ N := insert_subset (hL hi) sdiff_subset
    have h₁ : hardHBIndexedProduct l (insert i I) = hardHBFixedShortProduct l L*hardHBFactorAt l i := by
      simp only [hardHBIndexedProduct,prod_insert hiI,hardHBFixedShortProduct,I,N,mul_comm]
    have h₂ : hardHBIndexedProduct l' (insert i I) = hardHBFixedShortProduct l' L*hardHBFactorAt l' i := by
      simp only [hardHBIndexedProduct,prod_insert hiI,hardHBFixedShortProduct,I,N,hEq,mul_comm]
    simpa only [h₁,h₂] using hCmp (insert i I) hSub
  have hBand {α c c' v v' : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
      (hc : 0 ≤ c) (hc' : 0 ≤ c') (hv : 0 ≤ v)
      (hc₁ : c ≤ R^12*c') (hc₂ : c' ≤ R^12*c)
      (hv₁ : v ≤ R^12*v') (hv₂ : v' ≤ R^12*v)
      (hFlip : ¬(c^α < v ↔ c'^α < v') ∨ ¬(v < c^α ↔ v' < c'^α)) :
      c^α ≤ R^24*v ∧ v ≤ R^24*c^α := by
    have h := hardHBMovingAxis_changed_mem_ratioBand (one_le_pow₀ hR)
      hc hc' hv hα hα' hc₁ hc₂ hv₁ hv₂ hFlip
    rw [← pow_mul] at h
    exact h
  have hL' : L ⊆ range l'.length := by rwa [hEq]
  rw [hardHBThreeLongAboveShortCut_fixed_slots_iff hx hn hl ha ha' hL hCard hFree,
    hardHBThreeLongAboveShortCut_fixed_slots_iff hx hn' hl' ha ha' hL' hCard hFree] at hChange
  by_cases hCut : (x^κ < (hardHBFixedShortProduct l L : ℝ) ↔
      x^κ < (hardHBFixedShortProduct l' L : ℝ))
  · left
    have hAxis : ∃ i ∈ L, ¬(
        ((n : ℝ)^(1-2*a) < (hardHBFactorAt l i : ℝ) ↔ (n' : ℝ)^(1-2*a) < (hardHBFactorAt l' i : ℝ)) ∧
        (((hardHBFixedShortProduct l L*hardHBFactorAt l i : ℕ) : ℝ) < (n : ℝ)^a ↔
          ((hardHBFixedShortProduct l' L*hardHBFactorAt l' i : ℕ) : ℝ) < (n' : ℝ)^a)) := by
      by_contra! hSame
      apply hChange
      exact and_congr hCut (forall_congr' fun i =>
        imp_congr_right fun hi => and_congr (hSame i hi).1 (hSame i hi).2)
    obtain ⟨i,hi,hFlip⟩ := hAxis
    rw [not_and_or] at hFlip
    rcases hFlip with hu | hu
    · have hOne : ({i} : Finset ℕ) ⊆ N := singleton_subset_iff.mpr (hL hi)
      have hV := hCmp {i} hOne
      simp only [hardHBIndexedProduct,prod_singleton] at hV
      refine ⟨1-2*a,mem_insert_self ..,hardHBFactorAt l i,?_,
        hBand (by linarith) (by linarith) (Nat.cast_nonneg n) (Nat.cast_nonneg n')
          (Nat.cast_nonneg _) hProd.1 hProd.2 hV.1 hV.2 (Or.inl hu)⟩
      simpa only [hardHBIndexedProduct,prod_singleton] using hDiv {i} hOne
    · have hiI : i ∉ I := fun h => (mem_sdiff.mp h).2 hi
      have hV := hCmp' i hi
      refine ⟨a,mem_insert_of_mem (mem_singleton_self _),hardHBFixedShortProduct l L*hardHBFactorAt l i,?_,
        hBand (by linarith) (by linarith) (Nat.cast_nonneg n) (Nat.cast_nonneg n')
          (Nat.cast_nonneg _) hProd.1 hProd.2 hV.1 hV.2 (Or.inr hu)⟩
      simpa only [hardHBIndexedProduct,prod_insert hiI,hardHBFixedShortProduct,
        mul_comm (hardHBFactorAt l i)] using hDiv (insert i I) (insert_subset (hL hi) sdiff_subset)
  · right
    have hr : 0 ≤ x^κ := rpow_nonneg hx _
    have hRI : x^κ ≤ R^12*x^κ := le_mul_of_one_le_left hr (one_le_pow₀ hR)
    have hV := hCmp I sdiff_subset
    have hv' : (hardHBFixedShortProduct l' L : ℝ) = hardHBIndexedProduct l' I := by
      simp only [hardHBFixedShortProduct,I,N,hEq]
    rw [← hv'] at hV
    simpa only [rpow_one] using
      (show ∃ v : ℕ, v ∣ n ∧ (x^κ)^(1 : ℝ) ≤ R^24*(v : ℝ) ∧
        (v : ℝ) ≤ R^24*(x^κ)^(1 : ℝ) from
      ⟨hardHBFixedShortProduct l L,hDiv I sdiff_subset,
        hBand zero_le_one le_rfl hr hr (Nat.cast_nonneg _) hRI hRI hV.1 hV.2
          (Or.inl (by simpa only [rpow_one] using hCut))⟩)
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelWuMixedWeight -/
section
noncomputable section
open Finset Filter ArithmeticFunction
open scoped BigOperators Classical Topology
namespace H1Tail.TypeIII
private def absoluteArithmeticWeight (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => |f n|, by simp⟩
private theorem hardHBOrderedValue_map_abs (fs : List (ArithmeticFunction ℝ)) (l : List ℕ) :
    hardHBOrderedValue (fs.map absoluteArithmeticWeight) l = |hardHBOrderedValue fs l| := by
  induction fs generalizing l with
  | nil => simp [hardHBOrderedValue]
  | cons f fs ih =>
    cases l with
    | nil => simp [hardHBOrderedValue]
    | cons n l =>
      change |f n| * hardHBOrderedValue (fs.map absoluteArithmeticWeight) l = |f n*hardHBOrderedValue fs l|
      rw [ih,abs_mul]
private theorem hardHBSelectedOrderCoeff_norm_le {x : ℝ} (hx : 1 ≤ x) (hlog : 1 ≤ Real.log x)
    {n : ℕ} (hn : 0 < n) (hnx : (n : ℝ) ≤ 2*x) (P y : ℕ) (j : Fin 6) (select : List ℕ → Prop) :
    ‖∑ l ∈ (hardHBOrderedOrderSupport n j).filter select,
      ((hardHBOrderedCoeff y j l*roughCoprimeWeight P n : ℝ) : ℂ)‖ ≤
      (20*(3 : ℝ)^12)*(Real.log x)^12*(n.divisors.card : ℝ)^12 := by
  let fs := hardHBOrderedFunctions y j
  let gs := fs.map absoluteArithmeticWeight
  let L := 1+Real.log (2*x)
  let T := (hardHBOrderedOrderSupport n j).filter select
  have hX : 1 ≤ 2*x := by linarith only [hx]
  have hL : 1 ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg hX]
  have hDiv : 1 ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩ : 0 < n.divisors.card)
  have hLen : gs.length = 2*(j.val+1) := by simp only [gs,fs,List.length_map,hardHBOrderedFunctions_length]
  have hLen' : gs.length ≤ 12 := by have hj := j.isLt; omega
  have hSign : |hardHBOrderedSign j| ≤ 20 := by fin_cases j <;> norm_num [hardHBOrderedSign]
  have hRough : |roughCoprimeWeight P n| ≤ 1 := by unfold roughCoprimeWeight; split_ifs <;> norm_num
  have hProd : ‖gs.prod n‖ ≤ (L*(n.divisors.card : ℝ))^12 := by
    refine (hardHBArithmeticProduct_norm_le gs hn (zero_le_one.trans hL) ?_).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hL hDiv) hLen')
    intro g hg d hd
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    have hd₀ := Nat.pos_of_dvd_of_pos hd hn
    have hdX := (Nat.cast_le.mpr (Nat.le_of_dvd hn hd)).trans hnx
    simpa only [absoluteArithmeticWeight,coe_mk,Real.norm_eq_abs,abs_abs] using
      hardHBOrderedFunction_norm_le y j hf hX hd₀ hdX
  have hConv : gs.prod n = ∑ l ∈ hardHBOrderedOrderSupport n j, |hardHBOrderedValue fs l| := by
    rw [hardHBOrderedConvolution_apply,hLen]
    exact sum_congr rfl fun l _ => hardHBOrderedValue_map_abs fs l
  have hSubset : (∑ l ∈ T, |hardHBOrderedValue fs l|) ≤ (L*(n.divisors.card : ℝ))^12 := by
    calc
      _ ≤ ∑ l ∈ hardHBOrderedOrderSupport n j, |hardHBOrderedValue fs l| :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ _ := by rw [← hConv]; exact (Real.le_norm_self _).trans hProd
  have hLmax : L ≤ 3*Real.log x := by
    dsimp only [L]
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hx).ne']
    have hTwo := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    linarith only [hlog,hTwo]
  calc
    _ ≤ ∑ l ∈ T, ‖((hardHBOrderedCoeff y j l*roughCoprimeWeight P n : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ = (|hardHBOrderedSign j| * |roughCoprimeWeight P n|)*(∑ l ∈ T, |hardHBOrderedValue fs l|) := by
      simp only [Complex.norm_real,Real.norm_eq_abs,hardHBOrderedCoeff,abs_mul,mul_sum,fs]
      exact sum_congr rfl fun l _ => by ring
    _ ≤ 20*(L*(n.divisors.card : ℝ))^12 :=
      mul_le_mul ((mul_le_mul hSign hRough (abs_nonneg _) (by norm_num)).trans_eq (mul_one _))
        hSubset (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    _ ≤ 20*((3*Real.log x)*(n.divisors.card : ℝ))^12 := by
      gcongr
    _ = _ := by ring
private def hardHBPrefixProductEmbedding : ((ℕ × ℕ) × ℕ) ↪ HardOriginalAtom where
  toFun w := (w.1,((w.2,1,1,1),(1,1,1)))
  inj' := by
    intro w w' h
    exact Prod.ext (congrArg (fun z : HardOriginalAtom => z.1) h) (congrArg (fun z : HardOriginalAtom => z.2.1.1) h)
@[simp]
private theorem hardHBPrefixProductEmbedding_product (w : (ℕ × ℕ) × ℕ) :
    hardAssemblyAtomProduct (hardHBPrefixProductEmbedding w) = w.2 := by
  change w.2*1*1*1*(1*1*1) = w.2
  simp
private theorem hardHBPrimeDiscrepancy_norm_le (qr : ℕ × ℕ) (n : ℕ) :
    ‖(hardHBPrimeDiscrepancy (qr.1*qr.2) n : ℂ)‖ ≤ hardBandResidueWeight qr n+hardBandPrincipalWeight qr n := by
  rw [Complex.norm_real,Real.norm_eq_abs,hardHBPrimeDiscrepancy_eq_negTwo]
  change |hardBandResidueWeight qr n-hardBandPrincipalWeight qr n| ≤ _
  refine (abs_sub _ _).trans_eq ?_
  rw [abs_of_nonneg (show 0 ≤ hardBandResidueWeight qr n by unfold hardBandResidueWeight; split_ifs <;> positivity),
    abs_of_nonneg (show 0 ≤ hardBandPrincipalWeight qr n by unfold hardBandPrincipalWeight; split_ifs <;> positivity)]
theorem hardHBSiftedPrefixPiece_smallProducts {Tag Short : Type*}
    (A b : ℕ) {C₀ CE : ℝ} (hC₀ : 0 ≤ C₀) (hCE : 0 ≤ CE) :
    ∃ C > 0, ∀ {x Y : ℝ}, 1 ≤ x → 1 ≤ Real.log x → Y ≤ 2*x →
      ∀ (B : HardHBOriginalLogBox Tag Short) (select : ℕ → Fin 6 → List ℕ → Prop) (E : Finset ℕ),
      let S := Ioc ⌊x⌋₊ ⌊Y⌋₊
      E ⊆ S → (E.card : ℝ) ≤ CE*x/(Real.log x)^(hardAssemblyFixedSavingDepth A 12 b 12) →
      (∀ n ∈ S, ∀ j l, l ∈ hardHBOrderedOrderSupport n j → select n j l → n ∈ E) →
      (∀ qr ∈ B.modulusPairs x, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x ∧
        ‖B.modulusCoefficient x qr‖ ≤ C₀*((qr.1*qr.2).divisors.card : ℝ)^b) →
      ‖hardHBSiftedPrefixPiece x Y B select‖ ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,hProject⟩ := hardAssemblyProjectedAtoms_logSaving A 12 b 12
    (C₀ := (120*(3 : ℝ)^12)*C₀) (CE := CE) (by positivity) hCE
  refine ⟨C,hC,?_⟩
  intro x Y hx hlog hY B select E S hE hSize hSelected hMod
  let W := B.modulusPairs x
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let F (n : ℕ) := ∑ j : Fin 6, ∑ l ∈ (hardHBOrderedOrderSupport n j).filter (select n j),
    ((hardHBOrderedCoeff y j l*roughCoprimeWeight P n : ℝ) : ℂ)
  let G (qr : ℕ × ℕ) (n : ℕ) := if hardHBSiftedMarkGate n qr.1 then
    B.modulusCoefficient x qr*(hardHBPrimeDiscrepancy (qr.1*qr.2) n : ℂ) else 0
  let V := (W ×ˢ E).map hardHBPrefixProductEmbedding
  let f (z : HardOriginalAtom) := F (hardAssemblyAtomProduct z)*G z.1 (hardAssemblyAtomProduct z)
  have hE' (n : ℕ) (hn : n ∈ E) : n ∈ Ioc 0 ⌊2*x⌋₊ := by
    have hn' := mem_Ioc.mp (hE hn)
    exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hn'.1,hn'.2.trans (Nat.floor_mono hY)⟩
  have hMem (z : HardOriginalAtom) (hz : z ∈ V) : z.1 ∈ W ∧ hardAssemblyAtomProduct z ∈ E := by
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
    rw [hardHBPrefixProductEmbedding_product]
    exact mem_product.mp hw
  have hF (n : ℕ) (hn : n ∈ E) :
      ‖F n‖ ≤ (120*(3 : ℝ)^12)*(Real.log x)^12*(n.divisors.card : ℝ)^12 := by
    have hn₀ := (mem_Ioc.mp (hE' n hn)).1
    have hn₂ := (Nat.cast_le.mpr (mem_Ioc.mp (hE' n hn)).2).trans (Nat.floor_le (by linarith only [hx]))
    calc
      _ ≤ ∑ j : Fin 6, ‖∑ l ∈ (hardHBOrderedOrderSupport n j).filter (select n j),
          ((hardHBOrderedCoeff y j l*roughCoprimeWeight P n : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 6, (20*(3 : ℝ)^12)*(Real.log x)^12*(n.divisors.card : ℝ)^12 :=
        sum_le_sum fun j _ => hardHBSelectedOrderCoeff_norm_le hx hlog hn₀ hn₂ P y j (select n j)
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring
  have hf (z : HardOriginalAtom) (hz : z ∈ V) :
      ‖f z‖ ≤ ((120*(3 : ℝ)^12)*C₀*(Real.log x)^12)*((hardAssemblyAtomProduct z).divisors.card : ℝ)^12 *
        ((z.1.1*z.1.2).divisors.card : ℝ)^b *
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z)+
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)) := by
    let n := hardAssemblyAtomProduct z
    let u := z.1.1*z.1.2
    have hG : ‖G z.1 n‖ ≤ (C₀*(u.divisors.card : ℝ)^b)*
        (hardBandResidueWeight z.1 n+hardBandPrincipalWeight z.1 n) := by
      have hPos := (norm_nonneg _).trans (hardHBPrimeDiscrepancy_norm_le z.1 n)
      dsimp only [G]
      split_ifs
      · rw [norm_mul]
        exact mul_le_mul (hMod _ (hMem z hz).1).2.2 (hardHBPrimeDiscrepancy_norm_le z.1 n)
          (norm_nonneg _) (by positivity)
      · rw [norm_zero]
        exact mul_nonneg (by positivity) hPos
    rw [show f z = F n*G z.1 n from rfl,norm_mul]
    exact (mul_le_mul (hF n (hMem z hz).2) hG (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hSum : hardHBSiftedPrefixPiece x Y B select = ∑ z ∈ V, f z := by
    unfold hardHBSiftedPrefixPiece
    simp only [← sum_mul]
    change (∑ n ∈ S, F n*hardHBPrimeKernel W (B.modulusCoefficient x) hardHBSiftedMarkGate n) = _
    calc
      _ = ∑ n ∈ E, F n*hardHBPrimeKernel W (B.modulusCoefficient x) hardHBSiftedMarkGate n := by
        symm
        apply sum_subset hE
        intro n hn hn'
        have hZero : F n = 0 := by
          apply sum_eq_zero
          intro j _
          apply sum_eq_zero
          intro l hl
          exact (hn' (hSelected n hn j l (mem_filter.mp hl).1 (mem_filter.mp hl).2)).elim
        rw [hZero,zero_mul]
      _ = ∑ n ∈ E, ∑ qr ∈ W, F n*G qr n := by
        simp only [hardHBPrimeKernel,G,mul_sum]
      _ = ∑ qr ∈ W, ∑ n ∈ E, F n*G qr n := sum_comm
      _ = _ := by
        simp only [V,sum_map,sum_product,f,hardHBPrefixProductEmbedding_product] <;> rfl
  rw [hSum]
  exact hProject hx hlog W V E f hE' hSize (fun z hz => (hMem z hz).1)
    (fun qr hqr => ⟨(hMod qr hqr).1,(hMod qr hqr).2.1⟩) (fun z hz => (hMem z hz).2) hf
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelWuShortOrderedBoundary -/
section
noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace H1Tail.TypeIII
private theorem card_integer_band (E : Finset ℕ) {lo hi : ℝ}
    (hlo : 0 ≤ lo) (hBase : lo ≤ hi) (hE : ∀ n ∈ E, lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi) :
    (E.card : ℝ) ≤ hi-lo+1 := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | hNonempty
  · simp only [card_empty,Nat.cast_zero]
    linarith
  let u := ⌈lo⌉₊
  let v := ⌊hi⌋₊
  have hle (n : ℕ) (hn : n ∈ E) : u ≤ n ∧ n ≤ v :=
    ⟨Nat.ceil_le.mpr (hE n hn).1,Nat.le_floor (hE n hn).2⟩
  obtain ⟨n,hn⟩ := hNonempty
  have huv : u ≤ v := (hle n hn).1.trans (hle n hn).2
  have hSub : E ⊆ Icc u v := fun n hn => mem_Icc.mpr (hle n hn)
  have hu : lo ≤ (u : ℝ) := Nat.le_ceil _
  have hv : (v : ℝ) ≤ hi := Nat.floor_le (hlo.trans hBase)
  calc
    _ ≤ ((Icc u v).card : ℝ) := by exact_mod_cast card_le_card hSub
    _ = (v : ℝ)+1-u := by rw [Nat.card_Icc,Nat.cast_sub (by omega : u ≤ v+1)]; push_cast; rfl
    _ ≤ _ := by linarith
private theorem card_near_nonneg (E : Finset ℕ) {c H : ℝ}
    (hc : 0 ≤ c) (hH : 0 ≤ H) (hE : ∀ n ∈ E, |(n : ℝ)-c| ≤ H) :
    (E.card : ℝ) ≤ 2*H+1 := by
  have h := card_integer_band E (lo := max 0 (c-H)) (hi := c+H) (le_max_left ..)
    (max_le (add_nonneg hc hH) (by linarith)) (fun n hn => by
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hE n hn)
      exact ⟨max_le (Nat.cast_nonneg n) (by linarith),by linarith⟩)
  linarith only [h,le_max_right (0 : ℝ) (c-H)]
theorem hardHBFixedShort_products_card_le {x c R : ℝ} (hx : 0 ≤ x) (hc : 0 < c)
    (hR : 1 ≤ R) (hR₂ : R ≤ 2) (E : Finset ℕ)
    (hE : ∀ n ∈ E, 0 < n ∧ (n : ℝ) ≤ 2*x ∧
      ∃ v : ℕ, v ∣ n ∧ c ≤ R*(v : ℝ) ∧ (v : ℝ) ≤ R*c) :
    (E.card : ℝ) ≤ 8*x*((R-1)+c⁻¹) := by
  let V := (Icc 1 ⌊R*c⌋₊).filter (fun v : ℕ => c ≤ R*(v : ℝ))
  let F (v : ℕ) := (Ioc 0 ⌊2*x⌋₊).filter (fun n : ℕ => v ∣ n)
  have hR₀ := zero_lt_one.trans_le hR
  have hLo : 0 ≤ c/R := (div_pos hc hR₀).le
  have hUp : c/R ≤ R*c := by
    calc
      _ ≤ c := div_le_self hc.le hR
      _ ≤ _ := le_mul_of_one_le_left hc.le hR
  have hV (v : ℕ) (hv : v ∈ V) : 0 < v ∧ c/R ≤ (v : ℝ) ∧ (v : ℝ) ≤ R*c := by
    obtain ⟨hI,hc'⟩ := mem_filter.mp hv
    exact ⟨(mem_Icc.mp hI).1,(div_le_iff₀ hR₀).mpr (by simpa only [mul_comm] using hc'),
      (Nat.cast_le.mpr (mem_Icc.mp hI).2).trans (Nat.floor_le (mul_nonneg hR₀.le hc.le))⟩
  have hCardV := card_integer_band V hLo hUp (fun v hv => (hV v hv).2)
  have hcInv : R*c-c/R ≤ 2*(R-1)*c := by
    have hr : (2-R)*R ≤ 1 := by nlinarith [sq_nonneg (R-1)]
    have h := mul_le_mul_of_nonneg_right hr hc.le
    have h' : (2-R)*c ≤ c/R := (le_div_iff₀ hR₀).mpr (by linarith)
    linarith
  have hCardF (v : ℕ) (hv : v ∈ V) : ((F v).card : ℝ) ≤ 2*x*R/c := by
    let Q := (F v).image (fun n => n/v)
    have hv₀ : 0 < (v : ℝ) := Nat.cast_pos.mpr (hV v hv).1
    have hQ : Q.card = (F v).card := card_image_iff.mpr (by
      intro a ha b hb hEq
      have hMul := congrArg (fun n : ℕ => n*v) hEq
      simpa only [Nat.div_mul_cancel (mem_filter.mp ha).2,
        Nat.div_mul_cancel (mem_filter.mp hb).2] using hMul)
    have hQin : Q ⊆ Ioc 0 ⌊2*x/(v : ℝ)⌋₊ := by
      intro u hu
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hu
      obtain ⟨hB,hd⟩ := mem_filter.mp hn
      have hD := Nat.div_mul_cancel hd
      have hN := (mem_Ioc.mp hB).1
      have hDpos : 0 < n/v := Nat.pos_of_ne_zero (fun he => by
        rw [he,zero_mul] at hD
        exact hN.ne' hD.symm)
      refine mem_Ioc.mpr ⟨hDpos,Nat.le_floor ((le_div_iff₀ hv₀).mpr ?_)⟩
      rw [← Nat.cast_mul,hD]
      exact (Nat.cast_le.mpr (mem_Ioc.mp hB).2).trans (Nat.floor_le (by positivity))
    have hQle := card_le_card hQin
    rw [Nat.card_Ioc,Nat.sub_zero,hQ] at hQle
    calc
      _ ≤ 2*x/(v : ℝ) := (Nat.cast_le.mpr hQle).trans (Nat.floor_le (by positivity))
      _ ≤ 2*x/(c/R) := div_le_div_of_nonneg_left (by positivity) (div_pos hc hR₀) (hV v hv).2.1
      _ = _ := by rw [div_div_eq_mul_div]
  have hCover : E ⊆ V.biUnion F := by
    intro n hn
    obtain ⟨hn₀,hn₂,v,hd,h₁,h₂⟩ := hE n hn
    exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos hd hn₀,Nat.le_floor h₂⟩,h₁⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn₀,Nat.le_floor hn₂⟩,hd⟩⟩
  have hB : 0 ≤ 2*x*R/c := by positivity
  calc
    _ ≤ ((V.biUnion F).card : ℝ) := by exact_mod_cast card_le_card hCover
    _ ≤ ∑ v ∈ V, ((F v).card : ℝ) := by exact_mod_cast (card_biUnion_le (s := V) (t := F))
    _ ≤ ∑ _v ∈ V, 2*x*R/c := sum_le_sum hCardF
    _ = (V.card : ℝ)*(2*x*R/c) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ (2*(R-1)*c+1)*(2*x*R/c) := mul_le_mul_of_nonneg_right (by linarith only [hCardV,hcInv]) hB
    _ ≤ (2*(R-1)*c+1)*(2*x*2/c) := by gcongr
    _ ≤ _ := by
      have hX : 0 ≤ x/c := div_nonneg hx hc.le
      apply (le_div_iff₀ hc).mp at hX
      rw [inv_eq_one_div]
      field_simp [hc.ne']
      nlinarith
namespace ThreeLong
private def nearDivisor (R c : ℝ) (n : ℕ) : Prop :=
  ∃ v : ℕ, v ∣ n ∧ c ≤ R*(v : ℝ) ∧ (v : ℝ) ≤ R*c
theorem eventually_boundaryProducts_card {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (A : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ (Y a R : ℝ) (E : Finset ℕ),
      x ≤ Y → Y ≤ 2*x → 1/3 ≤ a → a ≤ 2/5 → 1 ≤ R → R ≤ 2 →
      R-1 ≤ ((Real.log x)^(A+1))⁻¹ →
      (∀ n ∈ E, n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊ ∧
        (nearDivisor R ((n : ℝ)^(1-2*a)) n ∨ nearDivisor R ((n : ℝ)^a) n ∨
         nearDivisor R (x^κ) n ∨ |(n : ℝ)-x| ≤ 2*x*(R-1) ∨ |(n : ℝ)-Y| ≤ 2*x*(R-1))) →
      (E.card : ℝ) ≤ 1290*x/(Real.log x)^A := by
  have hPower : ∀ᶠ x : ℝ in atTop, (log x)^A ≤ x^κ := by
    have h := (isLittleO_log_rpow_rpow_atTop (A : ℝ) hκ).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [h,eventually_ge_atTop (1 : ℝ)] with x h hx
    simpa only [rpow_natCast,Real.norm_eq_abs,one_mul,
      abs_of_nonneg (pow_nonneg (log_nonneg hx) A),abs_of_nonneg (rpow_nonneg (by linarith : 0 ≤ x) κ)] using h
  filter_upwards [eventually_hardHBMovingAxis_products_logSaving A,hPower,
    eventually_ge_atTop (1 : ℝ),tendsto_log_atTop.eventually_ge_atTop 1] with x hMove hPow hx hLog
  intro Y a R E hxY hY ha ha' hR hR₂ hMesh hE
  let H := 2*x*(R-1)
  let E₁ := E.filter (fun n : ℕ => nearDivisor R ((n : ℝ)^(1-2*a)) n)
  let E₂ := E.filter (fun n : ℕ => nearDivisor R ((n : ℝ)^a) n)
  let E₃ := E.filter (nearDivisor R (x^κ))
  let E₄ := E.filter (fun n : ℕ => |(n : ℝ)-x| ≤ H)
  let E₅ := E.filter (fun n : ℕ => |(n : ℝ)-Y| ≤ H)
  have hL := zero_lt_one.trans_le hLog
  have hF (n : ℕ) (hn : n ∈ E) : n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊ :=
    mem_Ioc.mpr ⟨(mem_Ioc.mp (hE n hn).1).1,(mem_Ioc.mp (hE n hn).1).2.trans (Nat.floor_mono hY)⟩
  have h₁ := hMove R (1-2*a) E₁ hR hR₂ hMesh (by linarith) (by linarith)
    (fun n hn => ⟨hF n (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩)
  have h₂ := hMove R a E₂ hR hR₂ hMesh (by linarith) ha'
    (fun n hn => ⟨hF n (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩)
  have h₃ := hardHBFixedShort_products_card_le (zero_le_one.trans hx)
    (rpow_pos_of_pos (zero_lt_one.trans_le hx) κ) hR hR₂ E₃ (fun n hn => by
      have h := mem_Ioc.mp (hF n (mem_filter.mp hn).1)
      exact ⟨(Nat.zero_le _).trans_lt h.1,(Nat.cast_le.mpr h.2).trans (Nat.floor_le (by positivity)),(mem_filter.mp hn).2⟩)
  have hH : 0 ≤ H := mul_nonneg (by linarith) (sub_nonneg.mpr hR)
  have h₄ := card_near_nonneg E₄ (zero_le_one.trans hx) hH (fun n hn => (mem_filter.mp hn).2)
  have h₅ := card_near_nonneg E₅ (zero_le_one.trans (hx.trans hxY)) hH (fun n hn => (mem_filter.mp hn).2)
  have hInv := inv_anti₀ (pow_pos hL A) hPow
  have hStep : ((log x)^(A+1))⁻¹ ≤ ((log x)^A)⁻¹ := by
    refine inv_anti₀ (pow_pos hL A) ?_
    rw [pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg hL.le _) hLog
  have hSize : 1 ≤ x/(log x)^A := (le_div_iff₀ (pow_pos hL _)).mpr
    (by simpa only [one_mul,rpow_one] using hPow.trans (rpow_le_rpow_of_exponent_le hx hκ₁))
  have h₃' : (E₃.card : ℝ) ≤ 16*x/(log x)^A := by
    apply h₃.trans
    rw [div_eq_mul_inv]
    calc
      _ ≤ 8*x*(((log x)^A)⁻¹+((log x)^A)⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add (hMesh.trans hStep) hInv) (by positivity)
      _ = _ := by ring
  have hH' : H ≤ 2*(x/(log x)^A) := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (hMesh.trans hStep) (by positivity : 0 ≤ 2*x)).trans_eq (by ring)
  have hCover : E ⊆ E₁ ∪ (E₂ ∪ (E₃ ∪ (E₄ ∪ E₅))) := by
    intro n hn
    simpa only [mem_union,mem_filter,hn,true_and,E₁,E₂,E₃,E₄,E₅,H] using (hE n hn).2
  have hSum : (E.card : ℝ) ≤ (E₁.card : ℝ)+(E₂.card : ℝ)+(E₃.card : ℝ)+(E₄.card : ℝ)+(E₅.card : ℝ) := by
    have h := card_le_card hCover
    have h₀ := card_union_le E₁ (E₂ ∪ (E₃ ∪ (E₄ ∪ E₅)))
    have h₁ := card_union_le E₂ (E₃ ∪ (E₄ ∪ E₅))
    have h₂ := card_union_le E₃ (E₄ ∪ E₅)
    have h₃ := card_union_le E₄ E₅
    exact_mod_cast (show E.card ≤ E₁.card+E₂.card+E₃.card+E₄.card+E₅.card by omega)
  have hScale : 0 ≤ x/(log x)^A := zero_le_one.trans hSize
  rw [mul_div_assoc] at h₁ h₂ h₃' ⊢
  linarith only [h₁,h₂,h₃',h₄,h₅,hH',hSize,hScale,hSum]
end ThreeLong
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelWuShortOrderedMesh -/
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical Topology
namespace H1Tail.TypeIII.ThreeLong
private abbrev Slots (j : Fin 6) := Fin (2*(j.val+1))
private def axis (x h : ℝ) (k : ℕ) : Finset ℕ :=
  hardOriginalCellAxis h (Ioc 0 ⌊2*x⌋₊) k
private def rectangles (x h : ℝ) (j : Fin 6) : Finset (Slots j → ℕ) :=
  Fintype.piFinset (fun _ => range (originalLogCellIndex h ⌊2*x⌋₊+1))
private def boxes (x h : ℝ) {j : Fin 6} (k : Slots j → ℕ) : List (Finset ℕ) :=
  List.ofFn (fun i => axis x h (k i))
private def domain (x h : ℝ) {j : Fin 6} (k : Slots j → ℕ) : Finset (Slots j → ℕ) :=
  Fintype.piFinset (fun i => axis x h (k i))
private def coordinates {j : Fin 6} (l : List ℕ) (i : Slots j) : ℕ :=
  hardHBFactorAt l i.val
private def key (h : ℝ) {j : Fin 6} (l : List ℕ) (i : Slots j) : ℕ :=
  originalLogCellIndex h (coordinates l i)
private def selection (x a κ : ℝ) (n : ℕ) (j : Fin 6) (l : List ℕ) : Prop :=
  hardHBThreeLongAboveShortCut (hardHBTriageCuts x a κ n) j l
private def complete (x Y a κ h : ℝ) {j : Fin 6} (k : Slots j → ℕ) : Prop :=
  ∃ L : Finset ℕ, ∀ u ∈ domain x h k,
    let l := List.ofFn u
    l.prod ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊ ∧ selection x a κ l.prod j l ∧
      hardHBLongIndices (hardHBTriageCuts x a κ l.prod) l = L
theorem axis_as_Ioc {x h : ℝ} (hh : 0 < h) (k : ℕ) : ∃ lo hi, axis x h k = Ioc lo hi := by
  rcases (axis x h k).eq_empty_or_nonempty with he | hn
  · exact ⟨0,0,by simp [he]⟩
  obtain ⟨lo,hi,hEq⟩ := hardOriginalCellAxis_interval hh 0 ⌊2*x⌋₊ k hn
  change axis x h k = Icc lo hi at hEq
  have hlohi : lo ≤ hi := by
    obtain ⟨n,hn⟩ := hn
    rw [hEq] at hn
    exact (mem_Icc.mp hn).1.trans (mem_Icc.mp hn).2
  have hlo : 0 < lo := by
    have hm := mem_Icc.mpr (show lo ≤ lo ∧ lo ≤ hi from ⟨le_rfl,hlohi⟩)
    rw [← hEq] at hm
    exact (mem_Ioc.mp (mem_filter.mp hm).1).1
  refine ⟨lo-1,hi,?_⟩
  ext n
  rw [hEq,mem_Icc,mem_Ioc]
  omega
theorem boxes_are_Ioc {x h : ℝ} (hh : 0 < h) {j : Fin 6} (k : Slots j → ℕ) :
    ∀ B ∈ boxes x h k, ∃ lo hi, B = Ioc lo hi := by
  intro B hB
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hB
  exact axis_as_Ioc hh (k i)
theorem ofFn_coordinates {j : Fin 6} {l : List ℕ} (hl : l.length = 2*(j.val+1)) :
    List.ofFn (coordinates (j := j) l) = l := by
  apply List.ext_getElem
  · rw [List.length_ofFn,hl]
  · intro i h1 h2
    simp only [List.getElem_ofFn,coordinates,hardHBFactorAt,getElem!_pos l i h2]
theorem coordinates_ofFn {j : Fin 6} (u : Slots j → ℕ) (i : Slots j) :
    coordinates (List.ofFn u) i = u i := by
  have hi : i.val < (List.ofFn u).length := by simpa only [List.length_ofFn] using i.isLt
  simp only [coordinates,hardHBFactorAt,getElem!_pos (List.ofFn u) i.val hi,List.getElem_ofFn]
private theorem coordinates_in_interval {x : ℝ} {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) (hn : n ≤ ⌊2*x⌋₊) (i : Slots j) :
    coordinates l i ∈ Ioc 0 ⌊2*x⌋₊ := by
  obtain ⟨hn₀,hLen,hProd⟩ := mem_hardHBOrderedFactors_iff.mp hl
  have hi : i.val ∈ range l.length := by rw [mem_range,hLen]; exact i.isLt
  have hd := dvd_prod_of_mem (hardHBFactorAt l) hi
  change hardHBFactorAt l i.val ∣ hardHBIndexedProduct l (range l.length) at hd
  rw [hardHBIndexedProduct_range,hProd] at hd
  exact mem_Ioc.mpr ⟨hardHBOrderedFactor_pos hl hi,
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn₀) hd).trans hn⟩
theorem mem_boxes_iff_key {x h : ℝ} {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) (hn : n ≤ ⌊2*x⌋₊) (k : Slots j → ℕ) :
    List.Forall₂ (fun B t => t ∈ B) (boxes x h k) l ↔ key h l = k := by
  have hLen := (mem_hardHBOrderedFactors_iff.mp hl).2.1
  rw [← ofFn_coordinates hLen]
  simp only [boxes,List.forall₂_iff_get,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,
    hardOriginalCellAxis,axis,mem_filter,key,coordinates_ofFn,funext_iff]
  constructor
  · intro h i
    exact (h.2 i.val i.isLt i.isLt).2
  · intro h
    refine ⟨True.intro,fun i hi _ => ?_⟩
    exact ⟨coordinates_in_interval hl hn ⟨i,hi⟩,h ⟨i,hi⟩⟩
theorem key_mem {x h : ℝ} (hh : 0 < h) {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) (hn : n ≤ ⌊2*x⌋₊) :
    key h (j := j) l ∈ rectangles x h j := by
  apply Fintype.mem_piFinset.mpr
  intro i
  obtain ⟨h₀,h₁⟩ := mem_Ioc.mp (coordinates_in_interval hl hn i)
  exact mem_range.mpr (Nat.lt_succ_of_le (originalLogCellIndex_mono hh h₀ h₁))
theorem coordinates_mem_domain {x h : ℝ} {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) (hn : n ≤ ⌊2*x⌋₊) :
    coordinates (j := j) l ∈ domain x h (key h l) :=
  Fintype.mem_piFinset.mpr (fun i => mem_filter.mpr ⟨coordinates_in_interval hl hn i,rfl⟩)
theorem rectangles_card_le {x : ℝ} (hx : 1 ≤ x) (hLog : 1 ≤ log x) (J : ℕ) (j : Fin 6) :
    ((rectangles x ((log x)^J)⁻¹ j).card : ℝ) ≤ 5^12*(log x)^(12*(J+1)) := by
  let h := ((log x)^J)⁻¹
  let G := originalLogCellIndex h ⌊2*x⌋₊+1
  have hL : 0 < log x := zero_lt_one.trans_le hLog
  have hh : 0 < h := inv_pos.mpr (pow_pos hL _)
  have hh₁ : h ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hLog)
  have hpos : 0 < 1+h := by linarith
  have hlogh : h/2 ≤ log (1+h) := by
    have he : h/(1+h) = 1-(1+h)⁻¹ := by field_simp [hpos.ne']; ring
    calc
      _ ≤ h/(1+h) := div_le_div_of_nonneg_left hh.le hpos (by linarith)
      _ = _ := he
      _ ≤ _ := one_sub_inv_le_log_of_pos hpos
  have hFpos : 0 < ⌊2*x⌋₊ := Nat.succ_le_iff.mp (Nat.le_floor (by norm_num; linarith))
  have hF : log (⌊2*x⌋₊ : ℕ) ≤ log (2*x) :=
    log_le_log (Nat.cast_pos.mpr hFpos) (Nat.floor_le (by positivity))
  have hLogTwo : log (2*x) ≤ 2*log x := by
    rw [log_mul (by norm_num) (zero_lt_one.trans_le hx).ne']
    have := log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    linarith
  have hG : (G : ℝ) ≤ 5*(log x)^(J+1) := by
    have hFloor := Nat.floor_le (div_nonneg (log_natCast_nonneg ⌊2*x⌋₊) (log_nonneg (by linarith : 1 ≤ 1+h)))
    have hUpper : log (⌊2*x⌋₊ : ℕ)/log (1+h) ≤ (2*log x)/(h/2) := by
      apply (div_le_div_of_nonneg_right (hF.trans hLogTwo) (log_nonneg (by linarith : 1 ≤ 1+h))).trans
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlogh
    have he : (2*log x)/(h/2) = 4*(log x)^(J+1) := by
      dsimp only [h]
      rw [div_div_eq_mul_div,pow_succ]
      field_simp [hL.ne']; ring
    dsimp only [G,originalLogCellIndex]
    push_cast
    linarith only [hFloor,hUpper,he,one_le_pow₀ hLog (n := J+1)]
  have hG₁ : (1 : ℝ) ≤ G := by simp [G]
  have hCard : (rectangles x h j).card = G^(2*(j.val+1)) := by
    simp [rectangles,G,Fintype.card_piFinset]
  rw [hCard,Nat.cast_pow]
  calc
    _ ≤ (G : ℝ)^12 := pow_le_pow_right₀ hG₁ (by have h := j.isLt; omega)
    _ ≤ (5*(log x)^(J+1))^12 := pow_le_pow_left₀ (Nat.cast_nonneg _) hG 12
    _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm (J+1) 12]
end H1Tail.TypeIII.ThreeLong
end
end
/- H1BTypeIIFullLevelWuShortOrderedPartition -/
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical Topology
namespace H1Tail.TypeIII.ThreeLong
private def boundarySelect (x Y a κ h : ℝ) (n : ℕ) (j : Fin 6) (l : List ℕ) : Prop :=
  selection x a κ n j l ∧ ¬complete x Y a κ h (key h (j := j) l)
theorem selected_or_boundary {x Y a κ h : ℝ} {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hY : Y ≤ 2*x) (hn : n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊) (hl : l ∈ hardHBOrderedOrderSupport n j) :
    selection x a κ n j l ↔ complete x Y a κ h (key h (j := j) l) ∨ boundarySelect x Y a κ h n j l := by
  constructor
  · intro hSelected
    by_cases he : complete x Y a κ h (key h (j := j) l)
    · exact Or.inl he
    · exact Or.inr ⟨hSelected,he⟩
  · rintro (⟨L,hL⟩ | h)
    · have hn₂ := (mem_Ioc.mp hn).2.trans (Nat.floor_mono hY)
      have hLen := (mem_hardHBOrderedFactors_iff.mp hl).2.1
      have hProd := (mem_hardHBOrderedFactors_iff.mp hl).2.2
      have h := (hL _ (coordinates_mem_domain (x := x) hl hn₂)).2.1
      simpa only [ofFn_coordinates hLen,hProd] using h
    · exact h.1
private theorem relative_products {j : Fin 6} {R : ℝ} (hR : 1 ≤ R)
    {u v : Slots j → ℕ} (hRel : ∀ i, (u i : ℝ) ≤ R*(v i : ℝ)) :
    ((List.ofFn u).prod : ℝ) ≤ R^12*((List.ofFn v).prod : ℝ) := by
  rw [List.prod_ofFn,List.prod_ofFn,Nat.cast_prod,Nat.cast_prod]
  calc
    _ ≤ ∏ i, R*(v i : ℝ) := prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => hRel i)
    _ = R^(2*(j.val+1))*(∏ i, (v i : ℝ)) := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by have h := j.isLt; omega)) (by positivity)
theorem boundary_witness {x Y a κ h : ℝ} (hx : 2 ≤ x) (hxy : x ≤ Y) (hY : Y ≤ 2*x)
    (ha : 1/3 ≤ a) (ha' : a ≤ 2/5) (hh : 0 < h) (hFine : (1+h)^24 ≤ 2)
    {n : ℕ} {j : Fin 6} {l : List ℕ} (hn : n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊)
    (hl : l ∈ hardHBOrderedOrderSupport n j) (hBad : boundarySelect x Y a κ h n j l) :
    let R := (1+h)^24
    nearDivisor R ((n : ℝ)^(1-2*a)) n ∨ nearDivisor R ((n : ℝ)^a) n ∨
      nearDivisor R (x^κ) n ∨ |(n : ℝ)-x| ≤ 2*x*(R-1) ∨ |(n : ℝ)-Y| ≤ 2*x*(R-1) := by
  let D := hardHBTriageCuts x a κ n
  let L := hardHBLongIndices D l
  let u := coordinates (j := j) l
  let R := 1+h
  have hR : 1 ≤ R := by dsimp only [R]; linarith
  have hx₀ : 0 ≤ x := by linarith
  have hY₀ : 0 ≤ Y := hx₀.trans hxy
  have hn₂ : n ≤ ⌊2*x⌋₊ := (mem_Ioc.mp hn).2.trans (Nat.floor_mono hY)
  have hLen := (mem_hardHBOrderedFactors_iff.mp hl).2.1
  have hProd := (mem_hardHBOrderedFactors_iff.mp hl).2.2
  have hShell := (hardHBPrime_mem_shell_floor_iff hx₀ hY₀).mp hn
  have hN : 1 < n := by exact_mod_cast (show (1 : ℝ) < n by linarith only [hx,hShell.1])
  have hU := coordinates_mem_domain (x := x) (h := h) hl hn₂
  classical
  have hCross : ∃ v ∈ domain x h (key h (j := j) l), ¬(let l' := List.ofFn v
      l'.prod ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊ ∧ selection x a κ l'.prod j l' ∧
        hardHBLongIndices (hardHBTriageCuts x a κ l'.prod) l' = L) := by
    by_contra! h
    exact hBad.2 ⟨L,h⟩
  obtain ⟨v,hV,hFail⟩ := hCross
  let l' := List.ofFn v
  let n' := l'.prod
  have hRel (i : Slots j) : (u i : ℝ) ≤ R*(v i : ℝ) ∧ (v i : ℝ) ≤ R*(u i : ℝ) := by
    obtain ⟨hu,he⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hU i)
    obtain ⟨hv,he'⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hV i)
    exact originalLogCellIndex_same_relative hh (mem_Ioc.mp hu).1 (mem_Ioc.mp hv).1 (he.trans he'.symm)
  have hN₁ : (n : ℝ) ≤ R^12*(n' : ℝ) := by
    simpa only [u,ofFn_coordinates hLen,hProd,n',l'] using relative_products (j := j) hR (fun i => (hRel i).1)
  have hN₂ : (n' : ℝ) ≤ R^12*(n : ℝ) := by
    simpa only [u,ofFn_coordinates hLen,hProd,n',l'] using relative_products (j := j) hR (fun i => (hRel i).2)
  have hR₂ : R^12 ≤ R^24 := pow_le_pow_right₀ hR (by decide)
  have hn'₀ : 1 < n' := by
    have hLt : (2 : ℝ) < R^12*(n' : ℝ) := (hx.trans_lt hShell.1).trans_le hN₁
    have hLe := mul_le_mul_of_nonneg_right (hR₂.trans hFine) (Nat.cast_nonneg n')
    exact_mod_cast (show (1 : ℝ) < n' by linarith)
  have hl' : l' ∈ hardHBOrderedOrderSupport n' j :=
    mem_hardHBOrderedFactors_iff.mpr ⟨by omega,by simp only [l',List.length_ofFn],rfl⟩
  by_cases hn' : n' ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊
  · have hComp : ∀ i ∈ range l.length, (hardHBFactorAt l i : ℝ) ≤ R*(hardHBFactorAt l' i : ℝ) ∧
        (hardHBFactorAt l' i : ℝ) ≤ R*(hardHBFactorAt l i : ℝ) := by
      intro i hi
      let k : Slots j := ⟨i,by rwa [← hLen,← mem_range]⟩
      have he : hardHBFactorAt l' i = v k := coordinates_ofFn v k
      rw [he]
      exact hRel k
    have hL : L ⊆ range l.length := filter_subset _ _
    have hChange : ¬((selection x a κ n j l ∧ hardHBLongIndices D l = L) ↔
        (selection x a κ n' j l' ∧ hardHBLongIndices (hardHBTriageCuts x a κ n') l' = L)) :=
      fun he => hFail ⟨hn',he.mp ⟨hBad.1,rfl⟩⟩
    have h := hardHBThreeLongAboveShortCut_changed_mem_ratioBand hx₀ ha ha' hR hN hn'₀ hl hl' hL
      hBad.1.2.2.1.1 hBad.1.2.2.1.2 hComp hChange
    rcases h with ⟨α,hα,hv⟩ | hv
    · simp only [mem_insert,mem_singleton] at hα
      rcases hα with rfl | rfl
      · exact Or.inl hv
      · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr (Or.inl hv))
  · simp only [not_and_or,hardHBPrime_mem_shell_floor_iff hx₀ hY₀,not_lt,not_le] at hn'
    have hR' : 0 ≤ R^24-1 := sub_nonneg.mpr (one_le_pow₀ hR)
    have hnX := hShell.2.trans hY
    right; right; right
    rcases hn' with hNear | hNear
    · left
      rw [abs_of_nonneg (sub_nonneg.mpr hShell.1.le)]
      have h := hN₁.trans ((mul_le_mul_of_nonneg_right hR₂ (Nat.cast_nonneg n')).trans
        (mul_le_mul_of_nonneg_left hNear (pow_nonneg (zero_le_one.trans hR) _)))
      have hUpper := mul_le_mul_of_nonneg_right (show x ≤ 2*x by linarith) hR'
      nlinarith only [h,hUpper]
    · right
      rw [abs_of_nonpos (sub_nonpos.mpr hShell.2)]
      have h := hNear.le.trans (hN₂.trans (mul_le_mul_of_nonneg_right hR₂ (Nat.cast_nonneg n)))
      have hUpper := mul_le_mul_of_nonneg_right hnX hR'
      nlinarith only [h,hUpper]
private def completeRectangles (x Y a κ h : ℝ) (j : Fin 6) : Finset (Slots j → ℕ) :=
  (rectangles x h j).filter (complete x Y a κ h)
theorem prefix_eq_rectangles_add_boundary {Tag Short : Type*}
    {x Y a κ h : ℝ} (hY : Y ≤ 2*x) (hh : 0 < h) (B : HardHBOriginalLogBox Tag Short) :
    hardHBSiftedPrefixPiece x Y B (selection x a κ) =
      (∑ j : Fin 6, ∑ k ∈ completeRectangles x Y a κ h j,
        hardHBSiftedPrefixPiece x Y B (fun _ j' l =>
          j' = j ∧ List.Forall₂ (fun B' n => n ∈ B') (boxes x h k) l)) +
      hardHBSiftedPrefixPiece x Y B (boundarySelect x Y a κ h) := by
  let C := (univ : Finset (Fin 6)).sigma (completeRectangles x Y a κ h)
  let S := Ioc ⌊x⌋₊ ⌊Y⌋₊
  let F : ℕ → Fin 6 → List ℕ → ℂ := fun n j l =>
    ((hardHBOrderedCoeff ⌊(2*x)^(1/6 : ℝ)⌋₊ j l*
        roughCoprimeWeight (roughSiftingPrimeProduct (roughSiftingThreshold x)) n : ℝ) : ℂ) *
      hardHBPrimeKernel (B.modulusPairs x) (B.modulusCoefficient x) hardHBSiftedMarkGate n
  let cell (p : Σ j : Fin 6, Slots j → ℕ) (_n : ℕ) (j : Fin 6) (l : List ℕ) :=
    j = p.1 ∧ List.Forall₂ (fun B' n => n ∈ B') (boxes x h p.2) l
  have hPoint (n : ℕ) (hn : n ∈ S) (j : Fin 6) (l : List ℕ)
      (hl : l ∈ hardHBOrderedOrderSupport n j) :
      (∑ p ∈ C, if cell p n j l then F n j l else 0) =
        if complete x Y a κ h (key h (j := j) l) then F n j l else 0 := by
    have hn₂ := (mem_Ioc.mp hn).2.trans (Nat.floor_mono hY)
    let q : Σ j : Fin 6, Slots j → ℕ := ⟨j,key h l⟩
    have hEq (p : Σ j : Fin 6, Slots j → ℕ) : cell p n j l ↔ p = q := by
      rcases p with ⟨i,k⟩
      by_cases hj : j = i
      · subst i
        simp only [cell,true_and,mem_boxes_iff_key hl hn₂,q,Sigma.mk.injEq,heq_iff_eq]
        exact eq_comm
      · constructor
        · exact fun hp => (hj hp.1).elim
        · exact fun he => (hj (congrArg Sigma.fst he).symm).elim
    simp only [hEq]
    rw [sum_ite_eq']
    have hM : q ∈ C ↔ complete x Y a κ h (key h (j := j) l) := by
      simp only [q,C,mem_sigma,mem_univ,true_and,completeRectangles,mem_filter,
        key_mem hh hl hn₂]
    simp only [hM]
  have hCells :
      (∑ j : Fin 6, ∑ k ∈ completeRectangles x Y a κ h j,
        hardHBSiftedPrefixPiece x Y B (cell ⟨j,k⟩)) =
        hardHBSiftedPrefixPiece x Y B (fun _ j l => complete x Y a κ h (key h (j := j) l)) := by
    rw [sum_sigma']
    have hEta (p : Σ j : Fin 6, Slots j → ℕ) : Sigma.mk p.1 p.2 = p := by cases p; rfl
    simp only [hardHBSiftedPrefixPiece,sum_filter,hEta]
    change (∑ p ∈ C, ∑ n ∈ S, ∑ j : Fin 6, ∑ l ∈ hardHBOrderedOrderSupport n j,
      if cell p n j l then F n j l else 0) = _
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l hl => hPoint n hn j l hl
  change _ = (∑ j : Fin 6, ∑ k ∈ completeRectangles x Y a κ h j,
      hardHBSiftedPrefixPiece x Y B (cell ⟨j,k⟩)) + _
  rw [hCells]
  simp only [hardHBSiftedPrefixPiece,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun n hn => sum_congr rfl fun j _ => sum_congr rfl fun l hl => ?_
  rw [selected_or_boundary (h := h) hY hn hl]
  by_cases he : complete x Y a κ h (key h (j := j) l)
  · simp [he,boundarySelect]
  · simp [he]
end H1Tail.TypeIII.ThreeLong
end
end
/- H1BTypeIIFullLevelWuShortAxisSupport -/
section
noncomputable section
open Finset ArithmeticFunction
open scoped BigOperators Classical
namespace H1Tail.TypeIII.ThreeLong
private def chooseSlots {α : Type*} (v : List α) (labels : List Bool) (side : Bool) : List α :=
  ((v.zip labels).filter (fun p => p.2 == side)).map Prod.fst
@[simp]
theorem chooseSlots_nil {α : Type*} (labels : List Bool) (side : Bool) :
    chooseSlots ([] : List α) labels side = [] := by simp [chooseSlots]
@[simp]
theorem chooseSlots_cons {α : Type*} (a : α) (v : List α)
    (b : Bool) (labels : List Bool) (side : Bool) :
    chooseSlots (a::v) (b::labels) side =
      if b = side then a::chooseSlots v labels side else chooseSlots v labels side := by
  by_cases h : b = side <;> simp [chooseSlots,h]
theorem chooseSlots_forall₂ {α β : Type*} {p : α → β → Prop} {u : List α} {v : List β}
    (h : List.Forall₂ p u v) (labels : List Bool) (side : Bool) :
    List.Forall₂ p (chooseSlots u labels side) (chooseSlots v labels side) := by
  induction h generalizing labels with
  | nil => simp
  | @cons a b u v ha hTail ih =>
    cases labels with
    | nil => simp [chooseSlots]
    | cons label labels =>
      by_cases he : label = side
      · simpa only [chooseSlots_cons,if_pos he] using List.Forall₂.cons ha (ih labels)
      · simpa only [chooseSlots_cons,if_neg he] using ih labels
private theorem boxFunctions_align (P : ℕ) (fs : List (ArithmeticFunction ℝ)) (B : List (Finset ℕ))
    (hLen : fs.length = B.length) :
    List.Forall₂ (fun f C => ∀ n, f n ≠ 0 → n ∈ C ∧ n.Coprime P) (hardHBBoxFunctions P fs B) B := by
  induction fs generalizing B with
  | nil =>
    have h : B = [] := List.length_eq_zero_iff.mp hLen.symm
    simp [h,hardHBBoxFunctions]
  | cons f fs ih =>
    cases B with
    | nil => simp at hLen
    | cons C B =>
      have h := ih B (Nat.succ.inj hLen)
      refine List.Forall₂.cons (fun n hn => ?_) h
      change (if n ∈ C ∧ n.Coprime P then f n else 0) ≠ 0 at hn
      by_contra hN
      exact hn (if_neg hN)
private theorem nonzero_value_coordinates (P : ℕ)
    {fs : List (ArithmeticFunction ℝ)} {B : List (Finset ℕ)}
    (hAlign : List.Forall₂ (fun f C => ∀ n, f n ≠ 0 → n ∈ C ∧ n.Coprime P) fs B)
    {l : List ℕ} (hLen : l.length = fs.length) (hValue : hardHBOrderedValue fs l ≠ 0) :
    List.Forall₂ (fun C n => n ∈ C) B l ∧ l.prod.Coprime P := by
  induction hAlign generalizing l with
  | nil =>
    have hl : l = [] := List.length_eq_zero_iff.mp hLen
    simp [hl]
  | @cons f C fs B hHead hTail ih =>
    cases l with
    | nil => simp at hLen
    | cons n l =>
      change f n*hardHBOrderedValue fs l ≠ 0 at hValue
      obtain ⟨hn,hRest⟩ := mul_ne_zero_iff.mp hValue
      obtain ⟨hB,hC⟩ := ih (Nat.succ.inj hLen) hRest
      obtain ⟨hnB,hnC⟩ := hHead n hn
      exact ⟨List.Forall₂.cons hnB hB,by simpa only [List.prod_cons,Nat.coprime_mul_iff_left] using ⟨hnC,hC⟩⟩
theorem hardHBBoxAxis_nonzero_support (P : ℕ) (fs : List (ArithmeticFunction ℝ))
    (B : List (Finset ℕ)) (labels : List Bool) (side : Bool) (hLen : fs.length = B.length)
    {n : ℕ} (hn : hardHBBoxAxis (hardHBBoxFunctions P fs B) labels side n ≠ 0) :
    n.Coprime P ∧ ∃ l : List ℕ, List.Forall₂ (fun C t => t ∈ C) (chooseSlots B labels side) l ∧ l.prod = n := by
  let gs := chooseSlots (hardHBBoxFunctions P fs B) labels side
  change gs.prod n ≠ 0 at hn
  rw [hardHBOrderedConvolution_apply] at hn
  have hExists : ∃ l ∈ hardHBOrderedFactors gs.length n, hardHBOrderedValue gs l ≠ 0 := by
    by_contra! h
    exact hn (sum_eq_zero h)
  obtain ⟨l,hl,hValue⟩ := hExists
  obtain ⟨_,hLength,hProd⟩ := mem_hardHBOrderedFactors_iff.mp hl
  obtain ⟨hB,hC⟩ := nonzero_value_coordinates P
    (chooseSlots_forall₂ (boxFunctions_align P fs B hLen) labels side) hLength hValue
  exact ⟨hProd ▸ hC,l,hB,hProd⟩
theorem chooseSlots_merge {α : Type*} {B : List (Finset α)} {labels : List Bool}
    (hLen : B.length = labels.length) {u v : List α}
    (hu : List.Forall₂ (fun C t => t ∈ C) (chooseSlots B labels true) u)
    (hv : List.Forall₂ (fun C t => t ∈ C) (chooseSlots B labels false) v) :
    ∃ w : List α, List.Forall₂ (fun C t => t ∈ C) B w ∧
      chooseSlots w labels true = u ∧ chooseSlots w labels false = v := by
  induction B generalizing labels u v with
  | nil =>
    cases hu
    cases hv
    exact ⟨[],List.Forall₂.nil,chooseSlots_nil ..,chooseSlots_nil ..⟩
  | cons C B ih =>
    cases labels with
    | nil => simp at hLen
    | cons b labels =>
      have hLen' : B.length = labels.length := Nat.succ.inj hLen
      cases b
      · simp only [chooseSlots_cons,Bool.false_eq_true,if_false,if_pos rfl] at hu hv
        cases hv with
        | cons hn hv =>
          obtain ⟨w,hw,hT,hF⟩ := ih hLen' hu hv
          refine ⟨_::w,List.Forall₂.cons hn hw,?_⟩
          simp [hT,hF]
      · simp only [chooseSlots_cons,Bool.true_eq_false,if_false,if_pos rfl] at hu hv
        cases hu with
        | cons hn hu =>
          obtain ⟨w,hw,hT,hF⟩ := ih hLen' hu hv
          refine ⟨_::w,List.Forall₂.cons hn hw,?_⟩
          simp [hT,hF]
theorem exists_domain_of_forall₂ {x h : ℝ} {j : Fin 6} {k : Slots j → ℕ} {l : List ℕ}
    (hl : List.Forall₂ (fun B t => t ∈ B) (boxes x h k) l) :
    ∃ u ∈ domain x h k, List.ofFn u = l := by
  have hLen : l.length = 2*(j.val+1) := by simpa only [boxes,List.length_ofFn] using hl.length_eq.symm
  refine ⟨coordinates (j := j) l,Fintype.mem_piFinset.mpr ?_,ofFn_coordinates hLen⟩
  intro i
  have hB : i.val < (boxes x h k).length := by simpa only [boxes,List.length_ofFn] using i.isLt
  have hi : i.val < l.length := hLen.symm ▸ i.isLt
  simpa only [boxes,List.get_eq_getElem,List.getElem_ofFn,coordinates,hardHBFactorAt,
     getElem!_pos l i.val hi] using hl.get hB hi
theorem domain_forall₂ {x h : ℝ} {j : Fin 6} {k u : Slots j → ℕ} (hu : u ∈ domain x h k) :
    List.Forall₂ (fun B t => t ∈ B) (boxes x h k) (List.ofFn u) := by
  rw [List.forall₂_iff_get]
  simp only [boxes,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  exact ⟨True.intro,fun i hi _ => Fintype.mem_piFinset.mp hu ⟨i,hi⟩⟩
theorem chooseSlots_prod {d : ℕ} (u : Fin d → ℕ) (labels : Fin d → Bool) (side : Bool) :
    (chooseSlots (List.ofFn u) (List.ofFn labels) side).prod =
      ∏ i, if labels i = side then u i else 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ,List.ofFn_succ,chooseSlots_cons,Fin.prod_univ_succ]
    by_cases h : labels 0 = side <;> simp [h,ih]
theorem chooseSlots_prod_both {d : ℕ} (u : Fin d → ℕ) (labels : Fin d → Bool) :
    (chooseSlots (List.ofFn u) (List.ofFn labels) true).prod*
        (chooseSlots (List.ofFn u) (List.ofFn labels) false).prod = (List.ofFn u).prod := by
  rw [chooseSlots_prod,chooseSlots_prod,List.prod_ofFn,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases labels i <;> simp
theorem chooseSlots_prod_short {j : Fin 6} (u : Slots j → ℕ) (L : Finset ℕ) :
    (chooseSlots (List.ofFn u) (List.ofFn fun i : Slots j => decide (i.val ∈ L)) false).prod =
      hardHBFixedShortProduct (List.ofFn u) L := by
  let e : Slots j ↪ ℕ := Fin.valEmbedding
  let T := (univ : Finset (Slots j)).filter (fun i => i.val ∉ L)
  have hT : T.map e = range (2*(j.val+1)) \ L := by
    ext i
    simp only [T, Finset.mem_map, mem_filter, mem_univ, true_and, Finset.mem_sdiff, mem_range, e,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i.isLt,hi⟩
    · intro hi
      exact ⟨⟨i,hi.1⟩,hi.2,rfl⟩
  rw [chooseSlots_prod,hardHBFixedShortProduct,List.length_ofFn,hardHBIndexedProduct,← hT,prod_map]
  have hAt (i : Slots j) : hardHBFactorAt (List.ofFn u) (e i) = u i := coordinates_ofFn u i
  simp only [hAt,T,prod_filter,decide_eq_false_iff_not]
end H1Tail.TypeIII.ThreeLong
end
end
/- H1BTypeIIFullLevelWuShortCompleteCellData -/
section
noncomputable section
open Finset Real H1LowTail
open scoped BigOperators Classical
namespace H1Tail.TypeIII.ThreeLong
private theorem product_rectangle_scales {x : ℝ} (hx : 1 < x)
    (T U : Finset ℕ) (hT : T.Nonempty) (hU : U.Nonempty)
    (hProduct : ∀ m ∈ T, ∀ n ∈ U, x < (m : ℝ)*(n : ℝ) ∧ (m : ℝ)*(n : ℝ) ≤ 2*x) :
    ∃ ν : ℝ, (∀ m ∈ T, x^(1-ν) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*x^(1-ν)) ∧
      (∀ n ∈ U, x^ν < (n : ℝ) ∧ (n : ℝ) ≤ 2*x^ν) := by
  let m₀ := T.min' hT
  let n₀ := U.min' hU
  have hm₀ := min'_mem T hT
  have hn₀ := min'_mem U hU
  have hx₀ := zero_lt_one.trans hx
  have hMin := (hProduct m₀ hm₀ n₀ hn₀).1
  have hmPos : 0 < (m₀ : ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg m₀),zero_mul] at hMin
    exact hx₀.not_gt hMin
  let N := x/(m₀ : ℝ)
  let ν := log N/log x
  have hN : 0 < N := div_pos hx₀ hmPos
  have hNm : N*(m₀ : ℝ) = x := div_mul_cancel₀ x hmPos.ne'
  have hNv : x^ν = N := by
    dsimp only [ν]
    rw [rpow_def_of_pos hx₀,
      show log x*(log N/log x) = log N by field_simp [(log_pos hx).ne'],exp_log hN]
  have hMv : x^(1-ν) = (m₀ : ℝ) := by
    apply mul_left_cancel₀ hN.ne'
    calc
      _ = x^ν*x^(1-ν) := by rw [hNv]
      _ = x := by rw [← rpow_add hx₀,show ν+(1-ν) = (1 : ℝ) by ring,rpow_one]
      _ = _ := hNm.symm
  have hNmin : N < (n₀ : ℝ) :=
    (div_lt_iff₀ hmPos).mpr (by linarith only [hMin,mul_comm (n₀ : ℝ) (m₀ : ℝ)])
  refine ⟨ν,?_,?_⟩
  · intro m hm
    rw [hMv]
    refine ⟨Nat.cast_le.mpr (min'_le _ _ hm),?_⟩
    apply (mul_le_mul_iff_of_pos_right hN).mp
    calc
      _ ≤ (m : ℝ)*(n₀ : ℝ) := mul_le_mul_of_nonneg_left hNmin.le (Nat.cast_nonneg m)
      _ ≤ 2*x := (hProduct m hm n₀ hn₀).2
      _ = _ := by rw [show (2*(m₀ : ℝ))*N = 2*(N*(m₀ : ℝ)) by ring,hNm]
  · intro n hn
    rw [hNv]
    refine ⟨hNmin.trans_le (Nat.cast_le.mpr (min'_le _ _ hn)),?_⟩
    apply (mul_le_mul_iff_of_pos_left hmPos).mp
    calc
      _ ≤ 2*x := (hProduct m₀ hm₀ n hn).2
      _ = _ := by rw [show (m₀ : ℝ)*(2*N) = 2*(N*(m₀ : ℝ)) by ring,hNm]
private def axisProducts {j : Fin 6} (D : Finset (Slots j → ℕ)) (labels : Slots j → Bool) (side : Bool) : Finset ℕ :=
  D.image (fun u => (chooseSlots (List.ofFn u) (List.ofFn labels) side).prod)
private theorem axisProducts_mem_of_nonzero {x h : ℝ} {j : Fin 6} {k : Slots j → ℕ}
    (hDom : (domain x h k).Nonempty) (y P : ℕ) (labels : Slots j → Bool) (side : Bool)
    {n : ℕ} (hn : hardHBBoxAxis (hardHBBoxFunctions P (hardHBOrderedFunctions y j) (boxes x h k))
      (List.ofFn labels) side n ≠ 0) : n ∈ axisProducts (domain x h k) labels side ∧ n.Coprime P := by
  obtain ⟨u₀,hu₀⟩ := hDom
  have hBoxLen : (boxes x h k).length = (List.ofFn labels).length := by simp only [boxes,List.length_ofFn]
  have hB := chooseSlots_forall₂ (domain_forall₂ hu₀) (List.ofFn labels) (!side)
  obtain ⟨hC,l,hl,hProd⟩ := hardHBBoxAxis_nonzero_support P (hardHBOrderedFunctions y j)
    (boxes x h k) (List.ofFn labels) side (by simp only [boxes,hardHBOrderedFunctions_length,List.length_ofFn]) hn
  refine ⟨?_,hC⟩
  suffices ∃ w : List ℕ, List.Forall₂ (fun B t => t ∈ B) (boxes x h k) w ∧
      chooseSlots w (List.ofFn labels) side = l by
    obtain ⟨w,hw,hW⟩ := this
    obtain ⟨u,hu,rfl⟩ := exists_domain_of_forall₂ hw
    exact mem_image.mpr ⟨u,hu,by rw [hW,hProd]⟩
  cases side
  · obtain ⟨w,hw,_,hF⟩ := chooseSlots_merge hBoxLen hB hl
    exact ⟨w,hw,hF⟩
  · obtain ⟨w,hw,hT,_⟩ := chooseSlots_merge hBoxLen hl hB
    exact ⟨w,hw,hT⟩
theorem complete_cell_data {x Y a κ h : ℝ} (hx : 1 < x) (hxy : x ≤ Y) (hY : Y ≤ 2*x)
    {j : Fin 6} {k : Slots j → ℕ} (hComplete : complete x Y a κ h k)
    (hDom : (domain x h k).Nonempty) (y : ℕ) :
    let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
    let S := Ioc ⌊x⌋₊ ⌊Y⌋₊
    ∃ (ν : ℝ) (labels : List Bool) (T : Finset ℕ),
      labels.length = 2*(j.val+1) ∧
      (∀ m ∈ T, x^(1-ν) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*x^(1-ν) ∧ m.Coprime P) ∧
      (let fs := hardHBBoxFunctions P (hardHBOrderedFunctions y j) (boxes x h k)
       let α := hardHBBoxAxis fs labels true
       let β := hardHBBoxAxis fs labels false
       ∀ m n, α m*β n ≠ 0 → (m*n ∈ S ↔ m ∈ T ∧ n ∈ fullLevelShortSupport x ν)) ∧
      (∃ n ∈ S, ∃ l ∈ hardHBOrderedOrderSupport n j, List.Forall₂ (fun B t => t ∈ B) (boxes x h k) l ∧
        hardHBThreeLongAboveShortCut (hardHBTriageCuts x a κ n) j l ∧
        let m := hardHBShortProduct (hardHBTriageCuts x a κ n) l
        x^ν ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*x^ν) := by
  intro P S
  obtain ⟨L,hL⟩ := hComplete
  obtain ⟨u₀,hu₀⟩ := hDom
  let tag : Slots j → Bool := fun i => decide (i.val ∈ L)
  let labels := List.ofFn tag
  let D := domain x h k
  let T₀ := axisProducts D tag true
  let U₀ := axisProducts D tag false
  have hx₀ : 0 ≤ x := (zero_lt_one.trans hx).le
  have hY₀ : 0 ≤ Y := hx₀.trans hxy
  have hCut (m : ℕ) (hm : m ∈ T₀) (n : ℕ) (hn : n ∈ U₀) : m*n ∈ S := by
    obtain ⟨u,hu,hm'⟩ := mem_image.mp hm
    obtain ⟨v,hv,hn'⟩ := mem_image.mp hn
    obtain ⟨w,hw,hT,hU⟩ := chooseSlots_merge (labels := labels) (by simp [boxes,labels])
      (chooseSlots_forall₂ (domain_forall₂ hu) labels true)
      (chooseSlots_forall₂ (domain_forall₂ hv) labels false)
    obtain ⟨s,hs,rfl⟩ := exists_domain_of_forall₂ hw
    have hP := chooseSlots_prod_both s tag
    change (chooseSlots (List.ofFn s) labels true).prod*(chooseSlots (List.ofFn s) labels false).prod = _ at hP
    rw [hT,hU] at hP
    change (chooseSlots (List.ofFn u) labels true).prod = m at hm'
    change (chooseSlots (List.ofFn v) labels false).prod = n at hn'
    rw [hm',hn'] at hP
    rw [hP]
    exact (hL s hs).1
  have hProduct (m : ℕ) (hm : m ∈ T₀) (n : ℕ) (hn : n ∈ U₀) :
      x < (m : ℝ)*(n : ℝ) ∧ (m : ℝ)*(n : ℝ) ≤ 2*x := by
    obtain ⟨h₁,h₂⟩ := (hardHBPrime_mem_shell_floor_iff hx₀ hY₀).mp (hCut m hm n hn)
    rw [Nat.cast_mul] at h₁ h₂
    exact ⟨h₁,h₂.trans hY⟩
  obtain ⟨ν,hT,hU⟩ := product_rectangle_scales hx T₀ U₀
    ⟨_,mem_image_of_mem _ hu₀⟩ ⟨_,mem_image_of_mem _ hu₀⟩ hProduct
  refine ⟨ν,labels,T₀.filter (fun m => m.Coprime P),List.length_ofFn,?_,?_,?_⟩
  · intro m hm
    obtain ⟨hM,hC⟩ := mem_filter.mp hm
    exact ⟨(hT m hM).1,(hT m hM).2,hC⟩
  · dsimp only
    intro m n hmn
    obtain ⟨hM,hN⟩ := mul_ne_zero_iff.mp hmn
    obtain ⟨hm,hmc⟩ := axisProducts_mem_of_nonzero ⟨u₀,hu₀⟩ y P tag true hM
    obtain ⟨hn,hnc⟩ := axisProducts_mem_of_nonzero ⟨u₀,hu₀⟩ y P tag false hN
    have hnScale := hU n hn
    have hnPos : 0 < n := Nat.cast_pos.mp ((rpow_pos_of_pos (zero_lt_one.trans hx) ν).trans hnScale.1)
    have hN' : n ∈ fullLevelShortSupport x ν := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hnPos,Nat.le_floor hnScale.2⟩,hnScale.1,hnScale.2,hnc⟩
    exact iff_of_true (hCut m hm n hn) ⟨mem_filter.mpr ⟨hm,hmc⟩,hN'⟩
  · let l := List.ofFn u₀
    let n := l.prod
    obtain ⟨hn,hAbove,hLong⟩ := hL u₀ hu₀
    have hn₀ := (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1
    have hl : l ∈ hardHBOrderedOrderSupport n j :=
      mem_hardHBOrderedFactors_iff.mpr ⟨hn₀.ne',List.length_ofFn,rfl⟩
    refine ⟨n,hn,l,hl,domain_forall₂ hu₀,hAbove,?_⟩
    have hShort : hardHBShortProduct (hardHBTriageCuts x a κ n) l =
        (chooseSlots l labels false).prod := by
      rw [hardHBShortProduct,hLong]
      exact (chooseSlots_prod_short u₀ L).symm
    rw [hShort]
    have hS := hU _ (mem_image_of_mem (fun u => (chooseSlots (List.ofFn u) labels false).prod) hu₀)
    exact ⟨hS.1.le,hS.2⟩
end H1Tail.TypeIII.ThreeLong
end
end
/- H1BTypeIIFullLevelWuShortOriginalPrefix -/
section
noncomputable section
open Finset Filter Real H1LowTail H1Transfer ArithmeticFunction
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped BigOperators Classical Topology
namespace H1Tail.TypeIII.ThreeLong
private theorem mesh_width {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (m : ℕ) :
    (1+h)^m-1 ≤ ((2 : ℝ)^m-1)*h := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hp : (1+h)^m ≤ (2 : ℝ)^m := pow_le_pow_left₀ (by linarith) (by linarith) _
    have hh := mul_le_mul_of_nonneg_right hp h₀
    rw [pow_succ,pow_succ]
    nlinarith only [ih,hh]
private theorem prefix_piece_empty_rectangle {Tag Short : Type*} {x Y h : ℝ}
    {j : Fin 6} {k : Slots j → ℕ} (hDom : ¬(domain x h k).Nonempty)
    (B : HardHBOriginalLogBox Tag Short) :
    hardHBSiftedPrefixPiece x Y B (fun _ j' l =>
      j' = j ∧ List.Forall₂ (fun C n => n ∈ C) (boxes x h k) l) = 0 := by
  unfold hardHBSiftedPrefixPiece
  apply sum_eq_zero
  intro n _
  apply sum_eq_zero
  intro j' _
  apply sum_eq_zero
  intro l hl
  obtain ⟨_,_,hBox⟩ := @mem_filter _ (fun l => j' = j ∧ List.Forall₂ (fun C n => n ∈ C) (boxes x h k) l) (fun _ => Classical.propDecidable _) _ |>.mp hl
  obtain ⟨u,hu,_⟩ := exists_domain_of_forall₂ hBox
  exact (hDom ⟨u,hu⟩).elim
private theorem sum_complete_rectangles_le {Tag Short : Type*} {x Y a κ h : ℝ}
    (hx : 1 ≤ x) (hL : 1 ≤ log x) (J A : ℕ) (hH : h = ((log x)^J)⁻¹)
    (B : HardHBOriginalLogBox Tag Short) {K : ℝ} (hK : 0 ≤ K)
    (hAt : ∀ (j : Fin 6) (k : Slots j → ℕ), complete x Y a κ h k →
      ‖hardHBSiftedPrefixPiece x Y B (fun _ j' l =>
        j' = j ∧ List.Forall₂ (fun C n => n ∈ C) (boxes x h k) l)‖ ≤
        K*x/(log x)^(A+12*(J+1))) :
    ‖∑ j : Fin 6, ∑ k ∈ completeRectangles x Y a κ h j,
      hardHBSiftedPrefixPiece x Y B (fun _ j' l =>
        j' = j ∧ List.Forall₂ (fun C n => n ∈ C) (boxes x h k) l)‖ ≤
      (6*5^12*K)*x/(log x)^A := by
  let D := K*x/(log x)^(A+12*(J+1))
  have hD : 0 ≤ D := div_nonneg (mul_nonneg hK (zero_le_one.trans hx))
    (pow_nonneg (zero_le_one.trans hL) _)
  have hCard (j : Fin 6) : ((completeRectangles x Y a κ h j).card : ℝ) ≤
      5^12*(log x)^(12*(J+1)) := by
    refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ?_
    rw [hH]
    exact rectangles_card_le hx hL J j
  calc
    _ ≤ ∑ j : Fin 6, ∑ k ∈ completeRectangles x Y a κ h j,
        ‖hardHBSiftedPrefixPiece x Y B (fun _ j' l =>
          j' = j ∧ List.Forall₂ (fun C n => n ∈ C) (boxes x h k) l)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ j : Fin 6, ∑ _k ∈ completeRectangles x Y a κ h j, D :=
      sum_le_sum fun j _ => sum_le_sum fun k hk => hAt j k (mem_filter.mp hk).2
    _ ≤ ∑ _j : Fin 6, (5^12*(log x)^(12*(J+1)))*D := by
      simp only [sum_const (s := completeRectangles x Y a κ h _),nsmul_eq_mul]
      exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hCard j) hD)
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,D,pow_add]
      field_simp [(zero_lt_one.trans_le hL).ne']
theorem eventually_threeLong_prefix_of_complete_bounds {Tag Short : Type*} {κ C₀ : ℝ}
    (hκ : 0 < κ) (hκmax : κ ≤ 1) (hC₀ : 0 ≤ C₀) (A b : ℕ) :
    ∃ CB > 0, ∀ᶠ x : ℝ in atTop, ∀ (Y a : ℝ)
      (B : HardHBOriginalLogBox Tag Short) (K : ℝ),
      x ≤ Y → Y ≤ 2*x → 1/3 ≤ a → a ≤ 2/5 → 0 ≤ K →
      (∀ qr ∈ B.modulusPairs x, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x ∧
        ‖B.modulusCoefficient x qr‖ ≤ C₀*((qr.1*qr.2).divisors.card : ℝ)^b) →
      let J := hardAssemblyFixedSavingDepth A 12 b 12+2
      let h := ((log x)^J)⁻¹
      (∀ (j : Fin 6) (k : Slots j → ℕ), complete x Y a κ h k → (domain x h k).Nonempty →
        ‖hardHBSiftedPrefixPiece x Y B (fun _ j' l =>
          j' = j ∧ List.Forall₂ (fun C n => n ∈ C) (boxes x h k) l)‖ ≤
          K*x/(log x)^(A+12*(J+1))) →
      ‖hardHBSiftedPrefixPiece x Y B (selection x a κ)‖ ≤
        (6*5^12*K+CB)*x/(log x)^A := by
  let D := hardAssemblyFixedSavingDepth A 12 b 12
  let J := D+2
  obtain ⟨CB,hCB,hBoundary⟩ := hardHBSiftedPrefixPiece_smallProducts
    (Tag := Tag) (Short := Short) A b (C₀ := C₀) (CE := 1290) hC₀ (by norm_num)
  refine ⟨CB,hCB,?_⟩
  filter_upwards [eventually_boundaryProducts_card hκ hκmax D,
    eventually_ge_atTop (2 : ℝ),tendsto_log_atTop.eventually_ge_atTop ((2 : ℝ)^24)] with x hCount hx hLog
  intro Y a B K hxy hY ha ha' hK hMod _ h hLocal
  let R := (1+h)^24
  let S := Ioc ⌊x⌋₊ ⌊Y⌋₊
  have hx₁ : 1 < x := (by norm_num : (1 : ℝ) < 2).trans_le hx
  have hL : 1 ≤ log x := (by norm_num : (1 : ℝ) ≤ 2^24).trans hLog
  have hL₀ := zero_lt_one.trans_le hL
  have hh : 0 < h := inv_pos.mpr (pow_pos hL₀ _)
  have hh₁ : h ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hR : 1 ≤ R := one_le_pow₀ (by linarith : 1 ≤ 1+h)
  have hMesh : R-1 ≤ ((log x)^(D+1))⁻¹ := by
    calc
      _ ≤ (2^24-1)*h := mesh_width hh.le hh₁ 24
      _ ≤ log x*h := mul_le_mul_of_nonneg_right (by linarith only [hLog]) hh.le
      _ = _ := by
        change log x*((log x)^(D+2))⁻¹ = _
        rw [show D+2 = (D+1)+1 by omega,pow_succ]
        field_simp [hL₀.ne']
  have hR₂ : R ≤ 2 := by
    have hI : ((log x)^(D+1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
    linarith only [hMesh,hI]
  let E := S.filter (fun n => ∃ (j : Fin 6) (l : List ℕ),
    l ∈ hardHBOrderedOrderSupport n j ∧ boundarySelect x Y a κ h n j l)
  have hE := hCount Y a R E hxy hY ha ha' hR hR₂ hMesh (fun n hn => by
    obtain ⟨hn,j,l,hl,hBad⟩ := mem_filter.mp hn
    exact ⟨hn,boundary_witness hx hxy hY ha ha' hh hR₂ hn hl hBad⟩)
  have hBoundaryBound := hBoundary hx₁.le hL hY B (boundarySelect x Y a κ h) E (filter_subset _ _) hE
    (fun n hn j l hl hBad => mem_filter.mpr ⟨hn,j,l,hl,hBad⟩) hMod
  have hComplete (j : Fin 6) (k : Slots j → ℕ) (hk : complete x Y a κ h k) :
      ‖hardHBSiftedPrefixPiece x Y B (fun _ j' l =>
        j' = j ∧ List.Forall₂ (fun C n => n ∈ C) (boxes x h k) l)‖ ≤
        K*x/(log x)^(A+12*(J+1)) := by
    by_cases hDom : (domain x h k).Nonempty
    · exact hLocal j k hk hDom
    · rw [prefix_piece_empty_rectangle hDom,norm_zero]
      positivity
  have hBox := sum_complete_rectangles_le hx₁.le hL J A rfl B hK hComplete
  rw [prefix_eq_rectangles_add_boundary hY hh]
  exact (norm_add_le _ _).trans ((add_le_add hBox hBoundaryBound).trans_eq (by ring))
end H1Tail.TypeIII.ThreeLong
end
end
/- H1WuRectangle -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
private def cell (A : Band) (x Y : ℝ) (i : ℕ) (f : ArithmeticFunction ℝ)
    (j : Fin 6) (b : List (Finset ℕ)) :=
  hardHBSiftedPrefixPiece x Y (block A x i f 0)
    (fun _ j' l => j' = j ∧ List.Forall₂ (fun B n => n ∈ B) b l)
private def array (x : ℝ) (j : Fin 6) (b : List (Finset ℕ)) :=
  hardHBBoxFunctions (roughSiftingPrimeProduct (roughSiftingThreshold x))
    (hardHBOrderedFunctions ⌊(2*x)^(1/6 : ℝ)⌋₊ j) b
private def matrix (Q R T U : Finset ℕ) (α β : ℕ → ℝ) (f : ArithmeticFunction ℝ) :=
  ∑ q ∈ Q, ∑ r ∈ R, f r * bilinearDiscrepancy T U α β (-2) (q*r)
theorem gate_open {A : Band} {x Y : ℝ} {i n q : ℕ} (hx : 0 ≤ x)
    (hY : Y ∈ Set.Icc x (2*x)) (hn : n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊) (hq : q ∈ marks A x i) :
    hardHBSiftedMarkGate n q := by
  have hi := (mark_data hq).2.1
  have hs := (hardHBPrime_mem_shell_floor_iff hx (hx.trans hY.1)).mp hn
  have h5 := hi.1.trans (pow_le_pow_left₀ hx hs.1.le 2)
  have h3 := (hs.2.trans hY.2).trans_lt hi.2
  exact ⟨by exact_mod_cast h5,by exact_mod_cast h3⟩
theorem kernel {A : Band} {x Y : ℝ} {i n : ℕ} (hx : 0 ≤ x)
    (hY : Y ∈ Set.Icc x (2*x)) (hn : n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊) (f : ArithmeticFunction ℝ) :
    let B := block A x i f 0
    hardHBPrimeKernel (B.modulusPairs x) (B.modulusCoefficient x) hardHBSiftedMarkGate n =
      ((∑ p ∈ pairs A x i, f p.2 * hardHBPrimeDiscrepancy (p.1*p.2) n : ℝ) : ℂ) := by
  intro B
  rw [hardHBPrimeKernel,Complex.ofReal_sum]
  refine sum_congr (pair_set A x i f 0) ?_
  intro p hp
  have h : p ∈ (block A x i f 0).modulusPairs x := by rw [pair_set]; exact hp
  dsimp only [B]
  rw [if_pos (gate_open hx hY hn (mem_product.mp hp).1),coefficient h,Complex.ofReal_mul]
theorem cell_eq {x Y : ℝ} (hx : 0 ≤ x) (hY : Y ∈ Set.Icc x (2*x))
    (A : Band) (i : ℕ) (f : ArithmeticFunction ℝ) (j : Fin 6)
    (b : List (Finset ℕ)) (labels : List Bool)
    (hb : b.length = 2*(j.val+1)) (hl : labels.length = 2*(j.val+1)) (T U : Finset ℕ) :
    let α := hardHBBoxAxis (array x j b) labels true
    let β := hardHBBoxAxis (array x j b) labels false
    let S := Ioc ⌊x⌋₊ ⌊Y⌋₊
    (∀ m n, α m*β n ≠ 0 → (m*n ∈ S ↔ m ∈ T ∧ n ∈ U)) →
    cell A x Y i f j b =
      ((hardHBOrderedSign j * matrix (marks A x i) (residual A x) T U α β f : ℝ) : ℂ) := by
  intro α β S hs
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  let F := fun l => List.Forall₂ (fun B n => n ∈ B) b l
  let w (n : ℕ) := ∑ l ∈ (hardHBOrderedOrderSupport n j).filter F,
    hardHBOrderedCoeff y j l * roughCoprimeWeight P n
  have hK (d : ℕ) : ∑ n ∈ S, w n * hardHBPrimeDiscrepancy d n =
      hardHBOrderedSign j * bilinearDiscrepancy T U α β (-2) d :=
    hardHBOrderedRectangle_discrepancy_eq_bilinear j b labels hb hl S T U
      (fun n hn => (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1) d hs
  trans ((∑ n ∈ S, w n * ∑ p ∈ pairs A x i, f p.2 * hardHBPrimeDiscrepancy (p.1*p.2) n : ℝ) : ℂ)
  · rw [cell,hardHBSiftedPrefixPiece,Complex.ofReal_sum]
    refine sum_congr rfl ?_
    intro n hn
    rw [sum_eq_single j]
    · simp only [true_and,kernel hx hY hn,Complex.ofReal_mul,Complex.ofReal_sum,w,sum_mul,y,P,F]
    · intro j' _ hj'
      simp [hj']
    · simp
  apply congrArg Complex.ofReal
  simp only [matrix,mul_sum]
  rw [sum_comm]
  rw [pairs,sum_product]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro r hr
  rw [← mul_assoc,mul_comm (hardHBOrderedSign j) (f r),mul_assoc,← hK,mul_sum]
  exact sum_congr rfl fun n _ => by ring
end H1Tail.Flow.PrimeBox
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorScales -/
section
noncomputable section
open Filter Finset Real
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped BigOperators Classical Topology
namespace H1Tail.TypeIII.ThreeLong
theorem eventually_aboveCut_liSmallFactor_shortExponent {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ x : ℝ in atTop, ∀ (t a ν : ℝ), 1/3 ≤ a → a ≤ 2/5 → a ≤ t+κ/50 →
      ∀ (n : ℕ) (j : Fin 6) (l : List ℕ), x < (n : ℝ) → (n : ℝ) ≤ 2*x →
      l ∈ hardHBOrderedOrderSupport n j →
      hardHBThreeLongAboveShortCut (hardHBTriageCuts x a κ n) j l →
      let m := hardHBShortProduct (hardHBTriageCuts x a κ n) l
      x^ν ≤ (m : ℝ) → (m : ℝ) ≤ 2*x^ν →
      19*κ/20 ≤ ν ∧ ν ≤ (3*t-1)/2+κ/10 := by
  filter_upwards [(tendsto_rpow_atTop (show 0 < κ/20 by positivity)).eventually_ge_atTop (2 : ℝ),
    eventually_gt_atTop (1 : ℝ)] with x hTwo hx
  intro t a ν ha ha' hAT n j l hxn hnx hl hAbove m hm₁ hm₂
  have hx₀ := zero_lt_one.trans hx
  have hRound (u : ℝ) : 2*x^u ≤ x^(u+κ/20) := by
    rw [rpow_add hx₀,mul_comm (x^u)]
    exact mul_le_mul_of_nonneg_right hTwo (rpow_nonneg hx₀.le u)
  have hLower := (rpow_lt_rpow_left_iff hx).mp
    ((hardHBThreeLongAboveShortCut_bound hx₀.le hAbove).trans_le (hm₂.trans (hRound ν)))
  let b := (3*a-1)/2
  have hb₀ : 0 ≤ b := by dsimp only [b]; linarith only [ha]
  have hb₁ : b ≤ 1 := by dsimp only [b]; linarith only [ha']
  have hn : 1 < n := by exact_mod_cast hx.trans hxn
  have hUpper : ν ≤ b+κ/20 := (rpow_le_rpow_left_iff hx).mp (calc
    _ ≤ (m : ℝ) := hm₁
    _ ≤ (n : ℝ)^b := (hardHBShortProduct_lt_rpow_of_threeLong hn ha' hl hAbove.1 hAbove.2.2.1).le
    _ ≤ (2*x)^b := rpow_le_rpow (Nat.cast_nonneg _) hnx hb₀
    _ = (2 : ℝ)^b*x^b := mul_rpow (by norm_num) hx₀.le
    _ ≤ 2*x^b := mul_le_mul_of_nonneg_right
      (by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hb₁)
      (rpow_nonneg hx₀.le b)
    _ ≤ _ := hRound b)
  dsimp only [b] at hUpper
  exact ⟨by linarith only [hLower],by linarith only [hUpper,hAT,hκ]⟩
end H1Tail.TypeIII.ThreeLong
end
end
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII.ThreeLong
set_option maxHeartbeats 2000000 in
 theorem fixed_prefix_eq_rectangles_add_boundary {Tag Short : Type*}
    {x Y a κ h : ℝ} (hY : Y≤2*x) (hh : 0<h) (B : HardHBOriginalLogBox Tag Short)
    (o : Fin 6) :
    hardHBSiftedPrefixPiece x Y B (fun n j l=>j=o∧selection x a κ n j l) =
      (∑ k∈completeRectangles x Y a κ h o,hardHBSiftedPrefixPiece x Y B
        (fun _ j l=>j=o∧List.Forall₂ (fun C n=>n∈C) (boxes x h k) l)) +
      hardHBSiftedPrefixPiece x Y B (fun n j l=>j=o∧boundarySelect x Y a κ h n j l) := by
  classical
  let C := completeRectangles x Y a κ h o
  let S := Ioc ⌊x⌋₊ ⌊Y⌋₊
  let F : ℕ → Fin 6 → List ℕ → ℂ := fun n j l =>
    ((hardHBOrderedCoeff ⌊(2*x)^(1/6:ℝ)⌋₊ j l*
      roughCoprimeWeight (roughSiftingPrimeProduct (roughSiftingThreshold x)) n : ℝ) : ℂ) *
      hardHBPrimeKernel (B.modulusPairs x) (B.modulusCoefficient x) hardHBSiftedMarkGate n
  let cell (k : Slots o→ℕ) (_n:ℕ) (j:Fin 6) (l:List ℕ) :=
    j=o∧List.Forall₂ (fun T t=>t∈T) (boxes x h k) l
  have hPoint (n:ℕ) (hn:n∈S) (j:Fin 6) (l:List ℕ) (hl:l∈hardHBOrderedOrderSupport n j) :
      (∑ k∈C,if cell k n j l then F n j l else 0) =
      if j=o∧complete x Y a κ h (key h (j:=j) l) then F n j l else 0 := by
    by_cases hj:j=o
    · subst j
      have hn₂ := (mem_Ioc.mp hn).2.trans (Nat.floor_mono hY)
      have hEq (k:Slots o→ℕ) : cell k n o l ↔ k = key h (j:=o) l := by
        simp only [cell,eq_self_iff_true,true_and,mem_boxes_iff_key hl hn₂]
        exact eq_comm
      simp only [hEq,eq_self_iff_true,true_and]
      rw [sum_ite_eq']
      have hM : key h (j:=o) l∈C ↔ complete x Y a κ h (key h (j:=o) l) := by
        simp only [C,completeRectangles,mem_filter,key_mem hh hl hn₂,true_and]
      simp only [hM]
    · simp [cell,hj]
  have hCells :
      (∑ k∈C,hardHBSiftedPrefixPiece x Y B (cell k)) =
      hardHBSiftedPrefixPiece x Y B
        (fun _ j l=>j=o∧complete x Y a κ h (key h (j:=j) l)) := by
    simp only [hardHBSiftedPrefixPiece,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun n hn=>?_
    rw [sum_comm]
    refine sum_congr rfl fun j _=>?_
    rw [sum_comm]
    refine sum_congr rfl fun l hl => ?_
    calc
      _ = ∑ k ∈ C, if cell k n j l then F n j l else 0 := by
        apply sum_congr rfl
        intro k hk
        split_ifs <;> rfl
      _ = _ := (hPoint n hn j l hl).trans (by split_ifs <;> rfl)
  change _=(∑ k∈C,hardHBSiftedPrefixPiece x Y B (cell k))+_
  rw [hCells]
  simp only [hardHBSiftedPrefixPiece,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun n hn=>sum_congr rfl fun j _=>sum_congr rfl fun l hl=>?_
  by_cases hj:j=o
  · rw [selected_or_boundary (h:=h) hY hn hl]
    by_cases he:complete x Y a κ h (key h (j:=j) l)
    · simp [hj,he,boundarySelect]
    · simp [hj,he]
  · simp [hj]

private theorem sum_fixed_complete_rectangles_le {Tag Short : Type*} {x Y a κ h : ℝ}
    (hx : 1≤x) (hL : 1≤log x) (J A : ℕ) (hH : h=((log x)^J)⁻¹)
    (B : HardHBOriginalLogBox Tag Short) {K:ℝ} (hK:0≤K) (o:Fin 6)
    (hAt : ∀ k:Slots o→ℕ,complete x Y a κ h k→
      ‖hardHBSiftedPrefixPiece x Y B (fun _ j l=>j=o∧List.Forall₂ (fun C n=>n∈C) (boxes x h k) l)‖≤
        K*x/(log x)^(A+12*(J+1))) :
    ‖∑ k∈completeRectangles x Y a κ h o,
      hardHBSiftedPrefixPiece x Y B (fun _ j l=>j=o∧List.Forall₂ (fun C n=>n∈C) (boxes x h k) l)‖≤
        (5^12*K)*x/(log x)^A := by
  let D := K*x/(log x)^(A+12*(J+1))
  have hD : 0≤D := div_nonneg (mul_nonneg hK (zero_le_one.trans hx))
    (pow_nonneg (zero_le_one.trans hL) _)
  have hCard : ((completeRectangles x Y a κ h o).card:ℝ)≤5^12*(log x)^(12*(J+1)) := by
    refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ?_
    rw [hH]
    exact rectangles_card_le hx hL J o
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _k∈completeRectangles x Y a κ h o,D :=
      sum_le_sum fun k hk=>hAt k (mem_filter.mp hk).2
    _ ≤ (5^12*(log x)^(12*(J+1)))*D := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hCard hD
    _ = _ := by
      simp only [D,pow_add]
      field_simp [(zero_lt_one.trans_le hL).ne']

theorem eventually_threeLong_fixed_prefix_of_complete_bounds {Tag Short : Type*} {κ C₀ : ℝ}
    (hκ : 0 < κ) (hκmax : κ ≤ 1) (hC₀ : 0 ≤ C₀) (A b : ℕ) :
    ∃ CB > 0, ∀ᶠ x : ℝ in atTop, ∀ (Y a : ℝ)
      (B : HardHBOriginalLogBox Tag Short) (K : ℝ),
      x ≤ Y → Y ≤ 2*x → 1/3 ≤ a → a ≤ 2/5 → 0 ≤ K →
      (∀ qr ∈ B.modulusPairs x, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x ∧
        ‖B.modulusCoefficient x qr‖ ≤ C₀*((qr.1*qr.2).divisors.card : ℝ)^b) →
      ∀ o : Fin 6,
      let J := hardAssemblyFixedSavingDepth A 12 b 12+2
      let h := ((log x)^J)⁻¹
      (∀ (k : Slots o → ℕ), complete x Y a κ h k → (domain x h k).Nonempty →
        ‖hardHBSiftedPrefixPiece x Y B (fun _ j' l =>
          j' = o ∧ List.Forall₂ (fun C n => n ∈ C) (boxes x h k) l)‖ ≤
          K*x/(log x)^(A+12*(J+1))) →
      ‖hardHBSiftedPrefixPiece x Y B (fun n j l=>j=o∧selection x a κ n j l)‖ ≤
        (5^12*K+CB)*x/(log x)^A := by
  let D := hardAssemblyFixedSavingDepth A 12 b 12
  let J := D+2
  obtain ⟨CB,hCB,hBoundary⟩ := hardHBSiftedPrefixPiece_smallProducts
    (Tag := Tag) (Short := Short) A b (C₀ := C₀) (CE := 1290) hC₀ (by norm_num)
  refine ⟨CB,hCB,?_⟩
  filter_upwards [eventually_boundaryProducts_card hκ hκmax D,
    eventually_ge_atTop (2 : ℝ),tendsto_log_atTop.eventually_ge_atTop ((2 : ℝ)^24)] with x hCount hx hLog
  intro Y a B K hxy hY ha ha' hK hMod o _ h hLocal
  let R := (1+h)^24
  let S := Ioc ⌊x⌋₊ ⌊Y⌋₊
  have hx₁ : 1 < x := (by norm_num : (1 : ℝ) < 2).trans_le hx
  have hL : 1 ≤ log x := (by norm_num : (1 : ℝ) ≤ 2^24).trans hLog
  have hL₀ := zero_lt_one.trans_le hL
  have hh : 0 < h := inv_pos.mpr (pow_pos hL₀ _)
  have hh₁ : h ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hR : 1 ≤ R := one_le_pow₀ (by linarith : 1 ≤ 1+h)
  have hMesh : R-1 ≤ ((log x)^(D+1))⁻¹ := by
    calc
      _ ≤ (2^24-1)*h := mesh_width hh.le hh₁ 24
      _ ≤ log x*h := mul_le_mul_of_nonneg_right (by linarith only [hLog]) hh.le
      _ = _ := by
        change log x*((log x)^(D+2))⁻¹ = _
        rw [show D+2 = (D+1)+1 by omega,pow_succ]
        field_simp [hL₀.ne']
  have hR₂ : R ≤ 2 := by
    have hI : ((log x)^(D+1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
    linarith only [hMesh,hI]
  let E := S.filter (fun n => ∃ (j : Fin 6) (l : List ℕ),
    l ∈ hardHBOrderedOrderSupport n j ∧ boundarySelect x Y a κ h n j l)
  have hE := hCount Y a R E hxy hY ha ha' hR hR₂ hMesh (fun n hn => by
    obtain ⟨hn,j,l,hl,hBad⟩ := mem_filter.mp hn
    exact ⟨hn,boundary_witness hx hxy hY ha ha' hh hR₂ hn hl hBad⟩)
  have hBoundaryBound := hBoundary hx₁.le hL hY B (fun n j l=>j=o∧boundarySelect x Y a κ h n j l) E (filter_subset _ _) hE
    (fun n hn j l hl hBad => mem_filter.mpr ⟨hn,j,l,hl,hBad.2⟩) hMod
  have hComplete (k : Slots o → ℕ) (hk : complete x Y a κ h k) :
      ‖hardHBSiftedPrefixPiece x Y B (fun _ j' l =>
        j' = o ∧ List.Forall₂ (fun C n => n ∈ C) (boxes x h k) l)‖ ≤
        K*x/(log x)^(A+12*(J+1)) := by
    by_cases hDom : (domain x h k).Nonempty
    · exact hLocal k hk hDom
    · rw [prefix_piece_empty_rectangle hDom,norm_zero]
      positivity
  have hBox := sum_fixed_complete_rectangles_le hx₁.le hL J A rfl B hK o hComplete
  rw [fixed_prefix_eq_rectangles_add_boundary hY hh B o]
  exact (norm_add_le _ _).trans ((add_le_add hBox hBoundaryBound).trans_eq (by ring))
end H1Tail.TypeIII.ThreeLong
end
end

/- H1WuLongReturn -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
private def loss (N : ℕ) := N+12*(hardAssemblyFixedSavingDepth N 12 0 12+2+1)
end H1Tail.Flow.PrimeBox
end
end

noncomputable section
open Filter Finset Real H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox H1Tail.TypeIII
open H1ShellCounts H1Transfer TwinH2 H1AWu
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators

namespace TailLambdaReturn

open H1LowTail
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace TypeIIIAssembly

private theorem box_data (x a b : ℝ) :
    Uniform.box x a b =
    (Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b) := by
  ext q
  simp only [Uniform.box,tailInteriorPrimeBand,tailPrimeBand,Uniform.markTime,chenAngle,
    one_mul,Finset.mem_filter,and_assoc]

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



private def PrintedFullMatrix : Prop :=
  ∀ N:ℕ,∀ a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
  ∃ C>0,∀ᶠ x:ℝ in atTop,∀ i:ℕ,∀ ν:ℝ,19*(1/2000000)/20≤ν→
  ν≤(3*min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))-1)/2+1/20000000→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let S:=((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)).filter (fun q=>Nat.log 2 (q-1)=i);
  let d:ℝ:=(2-4*a)/3-1/1000000;
  let D:=(Icc 1 ⌊x^d⌋₊).filter (fun r=>r.Coprime 2);
  let V(f:ArithmeticFunction ℝ)(R:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤R;
  ∀ w:ArithmeticFunction ℝ,V w (x^d)→(∃ E:Finset ℕ,2∉E∧∀ n,w n≠0→n.primeFactors⊆E)→
  (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^d→∃ f g,V f Q∧V g R∧w=f*g)→
  ∀ o:Fin 6,∀ B:List (Finset ℕ),∀ L:List Bool,L.length=2*(o.val+1)→
  (∀ J∈B,∃ u v:ℕ,J=Ioc u v)→∀ T:Finset ℕ,
  (∀ m∈T,x^(1-ν)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-ν)∧m.Coprime P)→
  let U:=((Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime P));
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let F:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let Z:List (ArithmeticFunction ℝ):=F.zipWith (fun f J=>⟨fun n=>if n∈J∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) B;
  let A(c:Bool):ArithmeticFunction ℝ:=List.prod (α:=ArithmeticFunction ℝ) (((Z.zip L).filter (fun p=>p.2==c)).map Prod.fst);
  |∑ q∈S,∑ r∈D,w r*((∑ m∈T,∑ n∈U,if Int.ModEq (↑(q*r):ℤ) ((m:ℤ)*n) (-2) then A true m*A false n else 0)-
  (∑ m∈T,∑ n∈U,if (m*n).Coprime (q*r) then A true m*A false n else 0)/((q*r).totient:ℝ))|≤C*x/(log x)^N

set_option maxHeartbeats 3000000 in
theorem full_matrix_of_printed (whole : PrintedFullMatrix) (A : Band) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in atTop, ∀ (i : ℕ) (f : ArithmeticFunction ℝ),
      WellFactorable f (x^(Uniform.level A.a)) → OddSupport f →
      ∀ (ν : ℝ), 19*κ/20 ≤ ν → ν ≤ (3*wuTailBoxExponent x (2^i)-1)/2+κ/10 →
      ∀ (j : Fin 6) (b : List (Finset ℕ)) (labels : List Bool) (T : Finset ℕ),
      (∀ B ∈ b, ∃ lo hi : ℕ, B = Ioc lo hi) → labels.length = 2*(j.val+1) →
      (∀ m ∈ T, x^(1-ν) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*x^(1-ν) ∧
        m.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x))) →
      let α := hardHBBoxAxis (array x j b) labels true
      let β := hardHBBoxAxis (array x j b) labels false
      |matrix (marks A x i) (H1Tail.Flow.PrimeBox.residual A x) T (fullLevelShortSupport x ν) α β f| ≤
        C*x/(log x)^N := by
  obtain ⟨C,hC,hWhole⟩ := whole N A.a A.b A.lo A.lt A.hi A.narrow
  refine ⟨C,hC,?_⟩
  filter_upwards [hWhole] with x hWhole
  dsimp only at hWhole
  intro i f hf ho ν hlu hhu j b labels T hb hl ht α β
  have hhu' : ν ≤ (3*wuTailBoxExponent x (2^i)-1)/2+1/20000000 := by
    convert hhu using 1 <;> norm_num [κ] <;> ring
  have hf' (Q R : ℝ) (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hQR : Q*R = x^(Uniform.level A.a)) :
      ∃ g k : ArithmeticFunction ℝ,
        (BoundedOne g ∧ SupportedAt g Q) ∧ (BoundedOne k ∧ SupportedAt k R) ∧ f = g*k := by
    obtain ⟨g,k,hg₁,hg₂,hk₁,hk₂,hgk⟩ := hf.2.2.2 Q R hQ hR hQR
    exact ⟨g,k,⟨hg₁,hg₂⟩,⟨hk₁,hk₂⟩,hgk⟩
  let P := ((range (⌊x^(1/log (log x))⌋₊+1)).filter
      (fun p : ℕ => p.Prime ∧ (p:ℝ) < x^(1/log (log x)))).prod id
  have ht' : ∀ m∈T, x^(1-ν) ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*x^(1-ν) ∧ m.Coprime P := by
    simpa only [P,rough_product_eq,roughSiftingThreshold] using ht
  let G : ArithmeticFunction ℝ :=
    ⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0, by simp⟩
  let F := List.replicate (j.val+1) G ++ List.replicate j.val (ζ:ArithmeticFunction ℝ) ++ [ArithmeticFunction.log]
  let Z : List (ArithmeticFunction ℝ) := F.zipWith (fun f J =>
    ⟨fun n=>if n∈J∧n.Coprime P then f n else 0, by split_ifs <;> simp⟩) b
  have hArray : array x j b = Z := by
    unfold array
    rw [rough_product_eq] <;> rfl
  have h := hWhole i ν hlu hhu' f ⟨hf.2.1,hf.2.2.1⟩ ho hf' j b labels hl hb T ht'
  simpa only [matrix,bilinearDiscrepancy,marks,box_data,hardHBWuFirstDyadicIndex,
    H1Tail.Flow.PrimeBox.residual,Uniform.level,fullLevelShortSupport,rough_product_eq,
    roughSiftingThreshold,α,β,hArray,hardHBBoxAxis,Z,F,G,P] using h

end TypeIIIAssembly
end TailLambdaReturn

noncomputable section
open Filter Finset Real H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox H1Tail.TypeIII
open H1ShellCounts H1Transfer TwinH2 H1AWu
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators

namespace TailLambdaReturn

open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius

private theorem box_data (x a b : ℝ) :
    Uniform.box x a b =
    (Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b) := by
  ext q
  simp only [Uniform.box,tailInteriorPrimeBand,tailPrimeBand,Uniform.markTime,chenAngle,
    one_mul,Finset.mem_filter,and_assoc]

private def kernel (A : Band) (x : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) (k : ℕ) : ℝ :=
  ∑ q ∈ marks A x j, if hardHBSiftedMarkGate k q then
    ∑ d ∈ residual A x, f d*hardHBPrimeDiscrepancy (q*d) k else 0

private theorem kernel_eq (A : Band) (x : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) (k : ℕ) :
    hardHBPrimeKernel ((block A x j f 0).modulusPairs x) ((block A x j f 0).modulusCoefficient x)
      hardHBSiftedMarkGate k = (kernel A x j f k : ℂ) := by
  rw [hardHBPrimeKernel,pair_set,pairs,Finset.sum_product,kernel,Complex.ofReal_sum]
  refine sum_congr rfl fun q hq => ?_
  by_cases h : hardHBSiftedMarkGate k q
  · rw [if_pos h,Complex.ofReal_sum]
    refine sum_congr rfl fun d hd => ?_
    have hm : (q,d) ∈ (block A x j f 0).modulusPairs x := by
      rw [pair_set,pairs]
      exact mem_product.mpr ⟨hq,hd⟩
    rw [if_pos h,coefficient hm,Complex.ofReal_mul]
  · rw [if_neg h,Complex.ofReal_zero]
    exact sum_eq_zero fun _ _ => if_neg h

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

private def factorTuples : ℕ → ℕ → Finset (List ℕ) :=
  Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (List.cons p.1)))

private theorem tuples_eq (m n : ℕ) : hardHBOrderedFactors m n = factorTuples m n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [hardHBOrderedFactors]
    change _ = n.divisorsAntidiagonal.biUnion (fun p => (factorTuples m p.2).image (List.cons p.1))
    simp only [ih]

private theorem compare (A : Band) (x y : ℝ) (j : ℕ) (w : ArithmeticFunction ℝ) (W : ℕ → ℝ) :
    (∑ k ∈ (Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k =>
      k.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x))), W k*kernel A x j w k) =
    (let a := A.a; let b := A.b; let l := (2-4*a)/3-1/1000000;
     let S := (Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b);
     let z:=x^(1/log (log x));
     let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
     let K(k:ℕ):=∑ q∈S.filter (fun q=>Nat.log 2 (q-1)=j),if q^5≤k^2∧k<q^3 then
     ∑ d∈(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2),
     w d*((if q*d∣k+2 then (1:ℝ) else 0)-(if k.Coprime (q*d) then ((q*d).totient:ℝ)⁻¹ else 0))
     else 0;
     
     ∑ k∈(Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime P),W k*K k) := by
  simp only [kernel,marks,box_data,H1Tail.Flow.PrimeBox.residual,Uniform.level,
    rough_product_eq,roughSiftingThreshold,hardHBWuFirstDyadicIndex,
    hardHBSiftedMarkGate,hardHBPrimeDiscrepancy,Finset.filter_filter]
  refine sum_congr rfl fun k _ => ?_
  apply congrArg (fun weight : ℝ => W k * weight)
  refine sum_congr rfl fun q _ => ?_
  refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  refine sum_congr rfl fun d _ => ?_
  apply congrArg (fun value : ℝ => w d * value)
  exact congrArg₂ (fun left right : ℝ => left - right)
    (ite_cond_congr rfl) (ite_cond_congr rfl)
private def weight (x : ℝ) (k : ℕ) (select : Fin 6 → List ℕ → Prop) : ℝ :=
  let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (List.cons p.1)));
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  ∑ o:Fin 6,∑ L∈(T (2*(o.val+1)) k).filter (select o),
    (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]).zipWith
      (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod

private theorem weight_eq (x : ℝ) (k : ℕ) (select : Fin 6 → List ℕ → Prop) :
    (∑ o : Fin 6, ∑ l ∈ (hardHBOrderedOrderSupport k o).filter (select o),
      hardHBOrderedCoeff ⌊(2*x)^(1/6:ℝ)⌋₊ o l) = weight x k select := by
  unfold weight
  refine sum_congr rfl fun o _ => sum_congr ?_ fun _ _ => rfl
  simp only [hardHBOrderedOrderSupport,tuples_eq,factorTuples]

private theorem piece_eq (A : Band) (x y : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ)
    (select : ℕ → Fin 6 → List ℕ → Prop) :
    hardHBSiftedPrefixPiece x y (block A x j f 0) select =
      Complex.ofReal (∑ k ∈ (Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k =>
        k.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x))),
        weight x k (select k)*kernel A x j f k) := by
  rw [hardHBSiftedPrefixPiece,Complex.ofReal_sum,Finset.sum_filter]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : k.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x))
  · simp only [roughCoprimeWeight,if_pos h,mul_one,kernel_eq,← Finset.sum_mul,
      ← Complex.ofReal_sum,Complex.ofReal_mul]
    apply congrArg (fun value : ℝ => (value : ℂ) * (kernel A x j f k : ℂ))
    refine Eq.trans ?_ (weight_eq x k (select k))
    refine sum_congr rfl fun o _ => sum_congr ?_ (fun _ _ => rfl)
    ext l
    simp only [mem_filter] <;> rfl
  · simp only [roughCoprimeWeight,if_neg h,mul_zero,Complex.ofReal_zero,zero_mul,Finset.sum_const_zero]

private theorem noBalancedSubproduct (k : ℕ) (a : ℝ) (l : List ℕ) :
    ¬((range l.length).powerset.filter (fun I =>
      ⌈(k:ℝ)^a⌉₊ ≤ (∏ i∈I, l[i]!) ∧ (∏ i∈I, l[i]!) ≤ ⌊(k:ℝ)^(1-a)⌋₊)).Nonempty ↔
    ¬∃ I ⊆ range l.length, ⌈(k:ℝ)^a⌉₊ ≤ (∏ i∈I, l[i]!) ∧ (∏ i∈I, l[i]!) ≤ ⌊(k:ℝ)^(1-a)⌋₊ := by
  apply not_congr
  constructor
  · rintro ⟨I, hI⟩
    obtain ⟨hSub, hProduct⟩ := Finset.mem_filter.mp hI
    exact ⟨I, Finset.mem_powerset.mp hSub, hProduct⟩
  · rintro ⟨I, hSub, hProduct⟩
    exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSub, hProduct⟩⟩

private def balanced (x : ℝ) (j k : ℕ) (l : List ℕ) : Prop :=
  (hardHBTypeIIBalancedSubsets (hardHBTriageCuts x (cutoff x j) κ k) l).Nonempty

private def dominant (x : ℝ) (j k : ℕ) (l : List ℕ) : Prop :=
  hardHBTypeIDominant (hardHBTriageCuts x (cutoff x j) κ k) l

private def short (x : ℝ) (j k : ℕ) (l : List ℕ) : Prop :=
  hardHBShortProduct (hardHBTriageCuts x (cutoff x j) κ k) l ≤ ⌊x^κ⌋₊

private theorem short_factors (x a κ : ℝ) (k : ℕ) (l : List ℕ) :
    hardHBShortProduct (hardHBTriageCuts x a κ k) l =
      ((range l.length).filter (fun i=>l[i]!≤⌊(k:ℝ)^(1-2*a)⌋₊)).prod (fun i=>l[i]!) := by
  unfold hardHBShortProduct hardHBIndexedProduct hardHBLongIndices
  refine prod_congr ?_ fun _ _ => rfl
  calc
    _ = (range l.length).filter (fun i =>
        ¬((hardHBTriageCuts x a κ k).long < hardHBFactorAt l i)) :=
      (Finset.filter_not (fun i => (hardHBTriageCuts x a κ k).long < hardHBFactorAt l i)
        (range l.length)).symm
    _ = _ := by
      apply Finset.filter_congr
      intro i _
      exact not_lt

private theorem replace_filter (A : Band) {x y : ℝ} (j : ℕ) (f : ArithmeticFunction ℝ)
    (p q : ℕ → Fin 6 → List ℕ → Prop)
    (h : ∀ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, ∀ o : Fin 6, ∀ l ∈ hardHBOrderedOrderSupport k o,
      hardHBOrderedCoeff ⌊(2*x)^(1/6:ℝ)⌋₊ o l ≠ 0 → (p k o l ↔ q k o l)) :
    hardHBSiftedPrefixPiece x y (block A x j f 0) p =
      hardHBSiftedPrefixPiece x y (block A x j f 0) q := by
  simp only [hardHBSiftedPrefixPiece,Finset.sum_filter]
  refine sum_congr rfl fun k hk => sum_congr rfl fun o _ => sum_congr rfl fun l hl => ?_
  by_cases hz : hardHBOrderedCoeff ⌊(2*x)^(1/6:ℝ)⌋₊ o l = 0
  · simp only [hz,zero_mul,Complex.ofReal_zero,ite_self]
  · exact ite_cond_congr (propext (h k hk o l hl hz))
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem pieceTriple_eq (A : Band) {x y : ℝ} (h32 : 32 ≤ x)
    (hxy : x ≤ y) (j : ℕ) (f : ArithmeticFunction ℝ) :
    (smallTriple A x y j f = hardHBSiftedPrefixPiece x y (block A x j f 0)
      (fun k _ l => ¬balanced x j k l ∧ ¬dominant x j k l ∧ short x j k l)) ∧
    (largeTriple A x y j f = hardHBSiftedPrefixPiece x y (block A x j f 0)
      (fun k _ l => ¬balanced x j k l ∧ ¬dominant x j k l ∧ ¬short x j k l)) := by
  obtain ⟨ha,ha',_⟩ := cut_bounds x j
  have hex (k : ℕ) (hk : k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊) (o : Fin 6) (l : List ℕ)
      (hl : l ∈ hardHBOrderedOrderSupport k o)
      (hc : hardHBOrderedCoeff ⌊(2*x)^(1/6:ℝ)⌋₊ o l ≠ 0) :
      balanced x j k l ∨ dominant x j k l ∨
        hardHBThreeLongTypeIII (hardHBTriageCuts x (cutoff x j) κ k) o l ∨
        hardHBThreeLongAboveShortCut (hardHBTriageCuts x (cutoff x j) κ k) o l := by
    have hx : 0 ≤ x := by linarith
    have hk' := (hardHBPrime_mem_shell_floor_iff hx (hx.trans hxy)).mp hk
    exact hardHBOrdered_nonzero_trichotomy h32 ha ha' hk'.1 hl hc
  constructor
  · unfold smallTriple hardHBSiftedPrefixTypeIIISum
    apply replace_filter
    intro k hk o l hl hc
    constructor
    · intro h
      exact ⟨h.1,h.2.1,(mem_Icc.mp h.2.2.2).2⟩
    · rintro ⟨hB,hI,hS⟩
      rcases hex k hk o l hl hc with hb | hi | hs | hL
      · exact (hB hb).elim
      · exact (hI hi).elim
      · exact hs
      · exact (not_lt_of_ge hS hL.2.2.2).elim
  · unfold largeTriple
    apply replace_filter
    intro k hk o l hl hc
    constructor
    · intro h
      exact ⟨h.1,h.2.1,not_le_of_gt h.2.2.2⟩
    · rintro ⟨hB,hI,hS⟩
      rcases hex k hk o l hl hc with hb | hi | hs | hL
      · exact (hB hb).elim
      · exact (hI hi).elim
      · exact (hS (mem_Icc.mp hs.2.2.2).2).elim
      · exact hL
open TypeIIIAssembly H1LowTail
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem printed_weight (x : ℝ) (j k : ℕ) :
    weight x k (fun _ l => ¬balanced x j k l ∧ ¬dominant x j k l ∧ ¬short x j k l) =
      (let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (List.cons p.1)));
 let a':=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50);
 let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
let Q(k:ℕ)(L:List ℕ):=(range L.length).powerset.filter (fun I=>
   ⌈(k:ℝ)^a'⌉₊≤I.prod (fun i=>L[i]!)∧I.prod (fun i=>L[i]!)≤⌊(k:ℝ)^(1-a')⌋₊);
 let U(k:ℕ)(L:List ℕ):=∃ i∈range L.length,⌊(k:ℝ)^(1-a')⌋₊<L[i]!;
 let R(k:ℕ)(L:List ℕ):=((range L.length).filter (fun i=>L[i]!≤⌊(k:ℝ)^(1-2*a')⌋₊)).prod (fun i=>L[i]!);
 ∑ o:Fin 6,∑ L∈(T (2*(o.val+1)) k).filter (fun L=>(¬(Q k L).Nonempty∧¬U k L)∧¬(R k L≤⌊x^(1/2000000:ℝ)⌋₊)),
  (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]).zipWith
     (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod) := by
  unfold weight
  dsimp only
  refine sum_congr rfl fun o _ => sum_congr ?_ fun _ _ => rfl
  ext l
  simp only [Finset.mem_filter,short,short_factors]
  simp only [balanced,dominant,and_assoc,hardHBTypeIIBalancedSubsets,hardHBTypeIDominant,
    hardHBTriageCuts,hardHBIndexedProduct,hardHBFactorAt,cutoff,wuTailBoxExponent,wuMarkExponent,κ] <;> rfl

private def PrintedAboveCut : Prop :=
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→
  ∃ C>0,∀ᶠ x:ℝ in atTop,
  let l:=(2-4*a)/3-1/1000000
  let S:=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)
  let V(f:ArithmeticFunction ℝ)(Q:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤Q
  ∀ w:ArithmeticFunction ℝ,V w (x^l)→(∃ Q:Finset ℕ,2∉Q∧∀ n,w n≠0→n.primeFactors⊆Q)→
  (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^l→∃ f g,V f Q∧V g R∧w=f*g)→
  ∀ j:ℕ,∀ y∈Set.Icc x (2*x),let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let K(k:ℕ):=∑ q∈S.filter (fun q=>Nat.log 2 (q-1)=j),if q^5≤k^2∧k<q^3 then
  ∑ d∈(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2),
  w d*((if q*d∣k+2 then (1:ℝ) else 0)-(if k.Coprime (q*d) then ((q*d).totient:ℝ)⁻¹ else 0))
  else 0;
  let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (List.cons p.1)));
  let a':=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50);
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let Q(k:ℕ)(L:List ℕ):=(range L.length).powerset.filter (fun I=>
  ⌈(k:ℝ)^a'⌉₊≤I.prod (fun i=>L[i]!)∧I.prod (fun i=>L[i]!)≤⌊(k:ℝ)^(1-a')⌋₊);
  let U(k:ℕ)(L:List ℕ):=∃ i∈range L.length,⌊(k:ℝ)^(1-a')⌋₊<L[i]!;
  let R(k:ℕ)(L:List ℕ):=((range L.length).filter (fun i=>L[i]!≤⌊(k:ℝ)^(1-2*a')⌋₊)).prod (fun i=>L[i]!);
  let B(k:ℕ):=∑ o:Fin 6,∑ L∈(T (2*(o.val+1)) k).filter (fun L=>(¬(Q k L).Nonempty∧¬U k L)∧¬(R k L≤⌊x^(1/2000000:ℝ)⌋₊)),
  (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]).zipWith
  (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod;
  |∑ k∈(Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime P),B k*K k|≤C*x/(log x)^3

set_option maxHeartbeats 1200000 in
private theorem large_saving_of_rectangles_fixed (A : Band) (N : ℕ) (whole : PrintedFullMatrix) :
    ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in atTop, ∀ (i : ℕ) (f : ArithmeticFunction ℝ),
      WellFactorable f (x^(Uniform.level A.a)) → OddSupport f →
      ∀ Y ∈ Set.Icc x (2*x), ∀ o : Fin 6,
          ‖hardHBSiftedPrefixPiece x Y (block A x i f 0)
            (fun n j l=>j=o∧ThreeLong.selection x (cutoff x i) κ n j l)‖ ≤ C*x/(log x)^N := by
  obtain ⟨C,hC,hAt⟩ := full_matrix_of_printed whole A (loss N)
  obtain ⟨B,hB,hPrefix⟩ := ThreeLong.eventually_threeLong_fixed_prefix_of_complete_bounds
    (Tag := HardHBOriginalMarkedSieveTag 0) (Short := HardHBOrderSixShort 0)
    κ_pos (κ_max.trans (by norm_num)) (C₀ := 1) zero_le_one N 0
  refine ⟨5^12*(20*C)+B,by positivity,?_⟩
  filter_upwards [hAt,hPrefix,ThreeLong.eventually_aboveCut_liSmallFactor_shortExponent κ_pos,
    eventually_ge_atTop (32:ℝ)] with x hAt hPrefix hShort hx
  intro i f hf ho Y hY j
  have hx₁ : 1 < x := by linarith
  have hx₀ := zero_lt_one.trans hx₁
  have hl := log_pos hx₁
  obtain ⟨ha,ha',_⟩ := cut_bounds x i
  refine hPrefix Y (cutoff x i) (block A x i f 0) (20*C) hY.1 hY.2 ha ha' (by positivity) ?_ j ?_
  · intro p hp
    obtain ⟨hp₀,hp'⟩ := modulus_range hx₁.le A i f p hp
    rw [pow_zero,one_mul]
    exact ⟨hp₀,((Nat.cast_le.mpr hp').trans (Nat.floor_le hx₀.le)).trans (by linarith),
      coefficient_le_one hf.2.1 hp⟩
  intro k hComplete hDom
  let step := ((log x)^(hardAssemblyFixedSavingDepth N 12 0 12+2))⁻¹
  let b := ThreeLong.boxes x step k
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  obtain ⟨ν,labels,T,hLen,hT,hs,hW⟩ := ThreeLong.complete_cell_data hx₁ hY.1 hY.2 hComplete hDom y
  obtain ⟨n,hn,l,hl',_,hLong,hm,hm'⟩ := hW
  obtain ⟨hn₁,hn₂⟩ := (hardHBPrime_mem_shell_floor_iff hx₀.le (hx₀.le.trans hY.1)).mp hn
  obtain ⟨hν,hν'⟩ := hShort (wuTailBoxExponent x (2^i)) (cutoff x i) ν ha ha' (min_le_right ..)
    n j l hn₁ (hn₂.trans hY.2) hl' hLong hm hm'
  have hMat := hAt i f hf ho ν hν hν' j b labels T
    (ThreeLong.boxes_are_Ioc (by unfold step; positivity) k) hLen hT
  have hEq := cell_eq hx₀.le hY A i f j b labels (by simp only [b,ThreeLong.boxes,List.length_ofFn]) hLen T
    (fullLevelShortSupport x ν) hs
  change ‖cell A x Y i f j b‖ ≤ 20*C*x/(log x)^(loss N)
  rw [hEq,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  have hsign : |hardHBOrderedSign j| ≤ 20 := by fin_cases j <;> norm_num [hardHBOrderedSign]
  exact (mul_le_mul hsign hMat (abs_nonneg _) (by norm_num)).trans_eq (by ring)

open Real renaming eulerMascheroniConstant → γ
open _root_.Nat renaming Prime → P
open _root_.Nat renaming totient → φ
open Real renaming log → ℓ
open ArithmeticFunction (vonMangoldt)
open scoped Classical BigOperators Topology FourierTransform ArithmeticFunction.zeta ArithmeticFunction.Moebius

theorem support_odd_of_avoid_two (w:ArithmeticFunction ℝ) (T:Finset ℕ)
    (hT:2∉T) (hw:∀ n,w n≠0→n.primeFactors⊆T) :
    ∀ n,w n≠0→n.Coprime 2 := by
  intro n hn
  have h0 : n≠0 := fun he=>hn (by simp [he])
  apply Nat.Coprime.symm
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro hd
  exact hT (hw n hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,h0⟩))

/- Includes original analytic-family premises explicitly; place in the matching TailLambdaReturn context. -/
theorem prime_gate_same_sign {x y : ℝ} {k q : ℕ} (hx : 0 ≤ x) (hy : x ≤ y)
    (h2y : y ≤ 2*x) (hk : k ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊)
    (hqpow : (q:ℝ)^5 ≤ x^2) (hqcube : 2*x < (q:ℝ)^3) :
    q^5 ≤ k^2 ∧ k < q^3 := by
  have hxk : x < (k:ℝ) := (Nat.floor_lt hx).mp (Finset.mem_Ioc.mp hk).1
  have hky : (k:ℝ) ≤ y := (Nat.le_floor_iff (hx.trans hy)).mp (Finset.mem_Ioc.mp hk).2
  refine ⟨?_,?_⟩
  · exact_mod_cast hqpow.trans (pow_le_pow_left₀ hx hxk.le 2)
  · exact_mod_cast (hky.trans h2y).trans_lt hqcube

theorem signed_slot_log_A3
    {x y l : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hy2 : y ≤ 2*x)
    (Q : Finset ℕ)
    (hQ : ∀ q∈Q,(q:ℝ)^5≤x^2 ∧ 2*x<(q:ℝ)^3)
    (w : ArithmeticFunction ℝ)
    (hI : ∀ n,w n≠0 → n.Coprime 2)
    (o : Fin 6) (Z : ℕ) (C : ℝ) (S : ℕ → List ℕ → Prop)
    [∀ k, DecidablePred (S k)] :
    let G : ArithmeticFunction ℝ :=
      ⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
    let A := List.replicate (o.val+1) G ++
      List.replicate o.val (ζ:ArithmeticFunction ℝ) ++ [ArithmeticFunction.log]
    let T := Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ))
      (fun n=>if n=1 then {[]} else ∅)
      (fun _ f n=>n.divisorsAntidiagonal.biUnion (fun p=>(f p.2).image (List.cons p.1)))
    let c (L : List ℕ) := (A.zipWith (fun (f : ArithmeticFunction ℝ) n=>f n) L).prod
    let u (k : ℕ) : ℝ := ∑ L∈(T (2*(o.val+1)) k).filter (S k),c L
    let s := (![6,-15,20,-15,6,-1] : Fin 6 → ℝ) o
    let v (k : ℕ) : ℝ := ∑ L∈(T (2*(o.val+1)) k).filter (S k),s*c L
    let F (q d k : ℕ) : ℝ := (if q*d∣k+2 then 1 else 0)-
      (if k.Coprime (q*d) then 1/((q*d).totient:ℝ) else 0)
    let K' (k : ℕ) := ∑ q∈Q,if q^5≤k^2 ∧ k<q^3 then
      ∑ d∈(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2),w d*F q d k else 0
    let K (k : ℕ) := ∑ q∈Q,∑ d∈Icc 1 ⌊x^l⌋₊,w d*F q d k
    |∑ k∈(Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime Z),v k*K' k|≤C*x/(log x)^3 →
    |∑ k∈Ioc ⌊x⌋₊ ⌊y⌋₊,if k.Coprime Z then u k*K k else 0|≤C*x/(log x)^3 := by
  intro G A T c u s v F K' K hb
  let P := Ioc ⌊x⌋₊ ⌊y⌋₊
  let R := Icc 1 ⌊x^l⌋₊
  have hK (k : ℕ) (hk : k ∈ P) : K' k=K k := by
    unfold K' K
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [if_pos (prime_gate_same_sign hx hy hy2 hk (hQ q hq).1 (hQ q hq).2),Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    by_cases h : d.Coprime 2
    · have ho : Odd d := Nat.coprime_two_right.mp h
      have he : ¬ Even d := Nat.not_even_iff_odd.mpr ho
      simp [h, ho, he]
    · have hw : w d=0 := by by_contra hd; exact h (hI d hd)
      rw [if_neg h,hw,zero_mul]
  have hv (k : ℕ) : v k=s*u k := by
    unfold v u
    rw [Finset.mul_sum]
  have he :
      (∑ k∈P.filter (fun k=>k.Coprime Z),v k*K' k) =
      s*(∑ k∈P,if k.Coprime Z then u k*K k else 0) := by
    rw [Finset.sum_filter,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hv,hK k hk]
    split_ifs <;> ring
  change |∑ k∈P.filter (fun k=>k.Coprime Z),v k*K' k|≤_ at hb
  rw [he,abs_mul] at hb
  have hs : 1≤|s| := by fin_cases o <;> norm_num [s]
  exact (le_mul_of_one_le_left (abs_nonneg _) hs).trans hb

theorem nat_endpoint_cases {x : ℝ} (hx : 0 ≤ x) (y : ℕ)
    (hy : y ∈ Finset.Icc ⌊x⌋₊ ⌊2*x⌋₊) :
    Finset.Ioc ⌊x⌋₊ y=∅ ∨ (y:ℝ)∈Set.Icc x (2*x) := by
  by_cases h : ⌊x⌋₊ < y
  · exact Or.inr ⟨((Nat.floor_lt hx).mp h).le,
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hy).2).trans (Nat.floor_le (by positivity))⟩
  · exact Or.inl (by
      ext n
      simp only [Finset.mem_Ioc,Finset.notMem_empty,iff_false]
      exact fun hn => h (hn.1.trans_le hn.2))

theorem balanced_subset_iff (L : List ℕ) (p : Finset ℕ → Prop) [DecidablePred p] :
    ((Finset.range L.length).powerset.filter p).Nonempty ↔
      ∃ I⊆Finset.range L.length,p I := by
  constructor
  · rintro ⟨I,hI⟩
    obtain ⟨hI,hp⟩ := Finset.mem_filter.mp hI
    exact ⟨I,Finset.mem_powerset.mp hI,hp⟩
  · rintro ⟨I,hI,hp⟩
    exact ⟨I,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hI,hp⟩⟩

private theorem above_fixed_selector (A : Band) {x Y : ℝ} (hx : 32≤x)
    (hXY : x≤Y) (j : ℕ) (f : ArithmeticFunction ℝ) (o : Fin 6) :
    hardHBSiftedPrefixPiece x Y (block A x j f 0)
      (fun n k v=>k=o∧ThreeLong.selection x (cutoff x j) κ n k v) =
    hardHBSiftedPrefixPiece x Y (block A x j f 0)
      (fun n k v=>k=o∧¬balanced x j n v∧¬dominant x j n v∧¬short x j n v) := by
  classical
  obtain ⟨ha,ha',_⟩ := cut_bounds x j
  apply replace_filter
  intro n hn k l hl hc
  have hx₀ : 0≤x := by linarith only [hx]
  have hn' := (hardHBPrime_mem_shell_floor_iff hx₀ (hx₀.trans hXY)).mp hn
  constructor
  · rintro ⟨hk,h⟩
    exact ⟨hk,h.1,h.2.1,not_le_of_gt h.2.2.2⟩
  · rintro ⟨hk,hB,hI,hS⟩
    refine ⟨hk,?_⟩
    rcases hardHBOrdered_nonzero_trichotomy hx ha ha' hn'.1 hl hc with hb|hi|hs|hL
    · exact (hB hb).elim
    · exact (hI hi).elim
    · exact (hS (mem_Icc.mp hs.2.2.2).2).elim
    · exact hL

private theorem above_fixed_sector_value (A : Band) {x Y : ℝ} (j : ℕ)
    (f : ArithmeticFunction ℝ) (o : Fin 6) :
    let a := cutoff x j
    let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
    let G : ArithmeticFunction ℝ := BombieriVinogradov.VaughanIdentity.moebiusHead ⌊(2*x)^(1/6:ℝ)⌋₊
    let F := List.replicate (o.val+1) G ++ List.replicate o.val (ζ:ArithmeticFunction ℝ) ++ [ArithmeticFunction.log]
    let S (k:ℕ) (v:List ℕ) :=
      (¬((range v.length).powerset.filter (fun I =>
        ⌈(k:ℝ)^a⌉₊≤I.prod (fun z=>v[z]!)∧I.prod (fun z=>v[z]!)≤⌊(k:ℝ)^(1-a)⌋₊)).Nonempty ∧
        (¬∃ z∈range v.length,⌊(k:ℝ)^(1-a)⌋₊<v[z]!)) ∧
        ¬((range v.length).filter (fun z=>v[z]!≤⌊(k:ℝ)^(1-2*a)⌋₊)).prod
          (fun z=>v[z]!)≤⌊x^(1/2000000:ℝ)⌋₊
    hardHBSiftedPrefixPiece x Y (block A x j f 0)
      (fun n k v=>k=o∧¬balanced x j n v∧¬dominant x j n v∧¬short x j n v) =
    ((∑ k∈(Ioc ⌊x⌋₊ ⌊Y⌋₊).filter (fun n=>n.Coprime P),
        (∑ L∈(factorTuples (2*(o.val+1)) k).filter (S k),
          hardHBOrderedSign o * (F.zipWith (fun (g:ArithmeticFunction ℝ) n=>g n) L).prod) *
          kernel A x j f k : ℝ) : ℂ) := by
  classical
  dsimp only
  rw [hardHBSiftedPrefixPiece,Complex.ofReal_sum,Finset.sum_filter]
  refine sum_congr rfl fun k hk=>?_
  by_cases h:k.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x))
  · have hOnly :
      (∑ k' : Fin 6,∑ l∈(hardHBOrderedOrderSupport k k').filter (fun l=>
        k'=o∧¬balanced x j k l∧¬dominant x j k l∧¬short x j k l),
        ((hardHBOrderedCoeff ⌊(2*x)^(1/6:ℝ)⌋₊ k' l : ℝ):ℂ)*(kernel A x j f k:ℂ)) =
      ∑ l∈(hardHBOrderedOrderSupport k o).filter (fun l=>
        ¬balanced x j k l∧¬dominant x j k l∧¬short x j k l),
        ((hardHBOrderedCoeff ⌊(2*x)^(1/6:ℝ)⌋₊ o l : ℝ):ℂ)*(kernel A x j f k:ℂ) := by
      rw [Finset.sum_eq_single o]
      · simp
      · intro k' _ hk'
        simp [hk']
      · simp
    simp only [roughCoprimeWeight,if_pos h,mul_one,kernel_eq]
    refine (Eq.trans ?_ (Eq.trans hOnly ?_))
    · apply sum_congr rfl
      intro k' hk'
      apply sum_congr
      · ext l
        simp only [mem_filter]
      · intro l hl
        rfl
    simp only [←Finset.sum_mul,←Complex.ofReal_sum,Complex.ofReal_mul]
    apply congrArg (fun v:ℝ=>(v:ℂ)*(kernel A x j f k:ℂ))
    refine sum_congr ?_ (fun _ _=>rfl)
    ext l
    simp only [short, short_factors, κ]
    simp only [mem_filter,hardHBOrderedOrderSupport,tuples_eq,
      balanced,dominant,and_assoc,hardHBTypeIIBalancedSubsets,hardHBTypeIDominant,
      hardHBTriageCuts,hardHBIndexedProduct,hardHBFactorAt]
    refine and_congr Iff.rfl (and_congr (not_congr ?_) Iff.rfl)
    constructor <;> rintro ⟨indices, hIndices⟩ <;>
      exact ⟨indices, Finset.mem_filter.mpr (Finset.mem_filter.mp hIndices)⟩
  · simp only [roughCoprimeWeight,if_neg h,mul_zero,Complex.ofReal_zero,zero_mul,Finset.sum_const_zero]

private theorem strict_hb_kernel_sum_reorder (Q D T U : Finset ℕ) (f : ℕ→ℝ) (α β : ℕ→ℝ)
     (H : ℕ→ℕ→ℝ) :
    (∑ m∈T,∑ n∈U,α m*β n*(∑ q∈Q,∑ d∈D,f d*H (q*d) (m*n))) =
    (∑ q∈Q,∑ d∈D,f d*(∑ m∈T,∑ n∈U,α m*β n*H (q*d) (m*n))) := by
  let K (m n q d : ℕ) := α m*β n*(f d*H (q*d) (m*n))
  calc
    _ = ∑ m∈T,∑ n∈U,∑ q∈Q,∑ d∈D,K m n q d := by simp only [Finset.mul_sum,K]
    _ = ∑ m∈T,∑ q∈Q,∑ n∈U,∑ d∈D,K m n q d :=
      sum_congr rfl fun m _=>sum_comm
    _ = ∑ q∈Q,∑ m∈T,∑ n∈U,∑ d∈D,K m n q d := sum_comm
    _ = ∑ q∈Q,∑ m∈T,∑ d∈D,∑ n∈U,K m n q d :=
      sum_congr rfl fun q _=>sum_congr rfl fun m _=>sum_comm
    _ = ∑ q∈Q,∑ d∈D,∑ m∈T,∑ n∈U,K m n q d := sum_congr rfl fun q _=>sum_comm
    _ = _ := by
      simp only [Finset.mul_sum,K]
      exact sum_congr rfl fun q _=>sum_congr rfl fun d _=>sum_congr rfl fun m _=>sum_congr rfl fun n _=>by ring


private theorem type3_compact_marked_eq (A : Band) (x : ℝ) (hx : 0≤x) (i : ℕ) :
    marks A x i =
      ((Icc 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>let u:ℝ:=q;q.Prime∧2*x<u^3∧u^5≤x^2∧
        A.a<log u/log x∧log u/log x≤A.b).filter (fun q=>Nat.log 2 (q-1)=i) := by
  ext q
  simp only [marks,box_data,hardHBWuFirstDyadicIndex,Finset.mem_filter]
  have h₁ : 2*x<(q:ℝ)^3 → x<(q:ℝ)^3 := by intro h; linarith only [hx,h]
  have h₂ : (q:ℝ)^5≤x^2 → (q:ℝ)^5≤(2*x)^2 := by intro h; nlinarith only [h,sq_nonneg x]
  constructor
  · rintro ⟨⟨hI,hP,_,_,h₃,h₅,ha,hb⟩,hi⟩
    exact ⟨⟨hI,hP,h₃,h₅,ha,hb⟩,hi⟩
  · rintro ⟨⟨hI,hP,h₃,h₅,ha,hb⟩,hi⟩
    exact ⟨⟨hI,hP,h₁ h₃,h₂ h₅,h₃,h₅,ha,hb⟩,hi⟩

private theorem type3_plain_matrix (Q D T U : Finset ℕ) (α β : ℕ→ℝ) (w : ArithmeticFunction ℝ) :
    let B (n : ℕ) : ℝ := ∑ q∈Q,∑ d∈D,w d*hardHBPrimeDiscrepancy (q*d) n
    (∑ m∈T,∑ n∈U,α m*β n*B (m*n))=matrix Q D T U α β w := by
  intro B
  unfold B matrix
  rw [strict_hb_kernel_sum_reorder]
  exact sum_congr rfl fun q _=>sum_congr rfl fun d _=>congrArg (fun x:ℝ=>w d*x)
    (sum_hardHBPrimeDiscrepancy_eq_bilinear T U α β (q*d))

set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
theorem genuine_high_rectangle_mesh :
∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,∀ a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
∀ i:ℕ,∀ y∈Icc ⌊x⌋₊ ⌊2*x⌋₊,∀ o:Fin 6,∀ K≥(0:ℝ),
let AF:=ArithmeticFunction ℝ
let l:ℝ:=(2-4*a)/3-1/1000000
let V(f:AF)(L:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤L
∀ w:AF,V w (x^l)→
let Q:=((Icc 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>let u:ℝ:=q;q.Prime∧2*x<u^3∧u^5≤x^2∧a<log u/log x∧log u/log x≤b).filter (fun q=>Nat.log 2 (q-1)=i)
let D:=(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2)
let z:=x^(1/log (log x))
let P:=((range (⌊z⌋₊+1)).filter fun p:ℕ=>p.Prime∧(p:ℝ)<z).prod id
let G:AF:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:AF) n else 0,by simp⟩
let F:=List.replicate (o.val+1) G++List.replicate o.val (ζ:AF)++[ArithmeticFunction.log]
let A:=min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))
let t:=min (2/5) (A+1/2000000/50)
let J:=Ioc ⌊x⌋₊ y
let H(d n:ℕ):ℝ:=(if d∣n+2 then 1 else 0)-(if n.Coprime d then (d.totient:ℝ)⁻¹ else 0)
let B(n:ℕ):ℝ:=∑ q∈Q,∑ d∈D,w d*H (q*d) n
let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅)
 (fun _ f n=>n.divisorsAntidiagonal.biUnion (fun d=>(f d.2).image (List.cons d.1)))
let U(n:ℕ)(L:List ℕ):=let I:=range L.length;let p:=fun j=>L[j]!;let f:=⌊(n:ℝ)^(1-t)⌋₊;
 ¬(∃ S⊆I,⌈(n:ℝ)^t⌉₊≤S.prod p∧S.prod p≤f)∧¬(∃ j∈I,f<p j)∧
 ⌊x^(1/2000000:ℝ)⌋₊<(I.filter (fun j=>p j≤⌊(n:ℝ)^(1-2*t)⌋₊)).prod p
(∀ ν:ℝ,19/40000000≤ν→ν≤(3*A-1)/2+1/20000000→
 ∀ (X:List (Finset ℕ))(L:List Bool)(E:Finset ℕ),L.length=F.length→
 (∀ I∈X,∃ a b:ℕ,I=Ioc a b)→(∀ m∈E,(m:ℝ)∈Set.Icc (x^(1-ν)) (2*x^(1-ν))∧m.Coprime P)→
 let Q:=(Icc 1 ⌊2*x^ν⌋₊).filter fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime P
 let M:=F.zipWith (fun (f : AF) I => ⟨fun n => if n ∈ I ∧ n.Coprime P then f n else 0,
    by split_ifs <;> first | rfl | exact f.map_zero⟩) X
 let α(b:Bool):AF:=((M.zip L).filter (fun z=>z.2==b)).map Prod.fst|>.prod
 |∑ m∈E,∑ n∈Q,α true m*α false n*B (m*n)|≤K*x/(log x)^(3+12*(6+(12+8)*2+2^76-1+3)))→
 |∑ n∈J.filter (fun n=>n.Coprime P),(∑ L∈(T F.length n).filter (U n),(F.zipWith (fun (a:AF) b=>a b) L).prod)*B n|
 ≤(5^12*(20*K)+C)*x/(log x)^3
 := by
  obtain ⟨C,hC,he⟩ := ThreeLong.eventually_threeLong_fixed_prefix_of_complete_bounds
    (Tag := HardHBOriginalMarkedSieveTag 0) (Short := HardHBOrderSixShort 0)
    κ_pos (κ_max.trans (by norm_num)) (C₀:=1) zero_le_one 3 0
  refine ⟨C,hC,?_⟩
  filter_upwards [he,ThreeLong.eventually_aboveCut_liSmallFactor_shortExponent κ_pos,
    eventually_ge_atTop (32:ℝ)] with x hPrefix hShort hx
  intro a b ha hab hb hn i y hy o K hK AF l V w hw Q D z P G F A t J H B T U hCell
  have hHead : BombieriVinogradov.VaughanIdentity.moebiusHead ⌊(2*x)^(1/6:ℝ)⌋₊ = G := rfl
  have hFunctions : hardHBOrderedFunctions ⌊(2*x)^(1/6:ℝ)⌋₊ o = F := rfl
  have hProduct : roughSiftingPrimeProduct (roughSiftingThreshold x) = P := by
    rw [rough_product_eq]
    dsimp only [P, z, roughSiftingThreshold]
    apply Finset.prod_congr
    · ext p
      simp only [Finset.mem_filter] <;> exact Finset.mem_filter
    · intro p _
      rfl
  have hFactor : hardHBBoxFactor P =
      (fun (f : AF) I => ⟨fun n => if n ∈ I ∧ n.Coprime P then f n else 0,
        by split_ifs <;> first | rfl | exact f.map_zero⟩) := by
    funext f I
    ext n
    simp only [hardHBBoxFactor, ArithmeticFunction.coe_mk]
  have hx₁ : 1<x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans hx₁
  rcases nat_endpoint_cases hx₀.le y hy with he | hyR
  · simp only [J,he,filter_empty,sum_empty,abs_zero]
    exact div_nonneg
      (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hK)) hC.le) hx₀.le)
      (pow_nonneg (Real.log_pos hx₁).le 3)
  let W : Band := ⟨a,b,ha,hab,hb,hn⟩
  have hQ : marks W x i=Q := type3_compact_marked_eq W x hx₀.le i
  have hD : residual W x=D := rfl
  obtain ⟨ht,ht',_⟩ := cut_bounds x i
  have hBound := hPrefix (y:ℝ) (cutoff x i) (block W x i w 0) (20*K)
    hyR.1 hyR.2 ht ht' (by positivity)
    (fun p hp => by
      obtain ⟨hp₀,hp'⟩ := modulus_range hx₁.le W i w p hp
      rw [pow_zero,one_mul]
      exact ⟨hp₀,((Nat.cast_le.mpr hp').trans (Nat.floor_le hx₀.le)).trans (by linarith only [hx]),
        coefficient_le_one hw.1 hp⟩) o
  have applied := hBound (by
    intro k hComplete hDom
    let step := ((log x)^(hardAssemblyFixedSavingDepth 3 12 0 12+2))⁻¹
    let b := ThreeLong.boxes x step k
    let y₀ := ⌊(2*x)^(1/6:ℝ)⌋₊
    obtain ⟨ν,labels,T₀,hLen,hT,hs,hW⟩ := ThreeLong.complete_cell_data hx₁ hyR.1 hyR.2 hComplete hDom y₀
    obtain ⟨n,hn,l,hl',_,hLong,hm,hm'⟩ := hW
    obtain ⟨hn₁,hn₂⟩ := (hardHBPrime_mem_shell_floor_iff hx₀.le (hx₀.le.trans hyR.1)).mp hn
    obtain ⟨hν,hν'⟩ := hShort (wuTailBoxExponent x (2^i)) (cutoff x i) ν ht ht' (min_le_right ..)
      n o l hn₁ (hn₂.trans hyR.2) hl' hLong hm hm'
    have hh := hCell ν (by convert hν using 1 <;> norm_num [κ])
      (by simpa only [A,wuTailBoxExponent,wuMarkExponent,κ,show (1:ℝ)/2000000/10=1/20000000 by norm_num] using hν')
      b labels T₀ (by
        simp only [F, List.length_replicate, List.length_append, List.length_singleton]
        omega)
      (ThreeLong.boxes_are_Ioc (by
        exact inv_pos.mpr (pow_pos (Real.log_pos hx₁) _)) k)
      (by
        intro m hm
        obtain ⟨hlo, hhi, hcop⟩ := hT m hm
        exact ⟨⟨hlo, hhi⟩, by simpa only [hProduct] using hcop⟩)
    let fs := H1Tail.Flow.PrimeBox.array x o b
    let α := hardHBBoxAxis fs labels true
    let β := hardHBBoxAxis fs labels false
    let N := fullLevelShortSupport x ν
    have hEq := cell_eq hx₀.le hyR W i w o b labels (by simp only [b,ThreeLong.boxes,List.length_ofFn]) hLen T₀ N hs
    have hBox : |matrix (marks W x i) (residual W x) T₀ N α β w|≤K*x/(log x)^(loss 3) := by
      rw [hQ,hD,← type3_plain_matrix]
      have hLoss : loss 3=3+12*(6+(12+8)*2+2^76-1+3) := by norm_num [loss,hardAssemblyFixedSavingDepth]
      simpa only [hLoss,hardHBPrimeDiscrepancy,α,β,fs,H1Tail.Flow.PrimeBox.array,B,H,N,
        hardHBBoxAxis,hardHBBoxFunctions,hFunctions,hProduct,hFactor,fullLevelShortSupport] using hh
    change ‖cell W x (y:ℝ) i w o b‖≤20*K*x/(log x)^(loss 3)
    rw [hEq,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    have hs : |hardHBOrderedSign o|≤20 := by fin_cases o <;> norm_num [hardHBOrderedSign]
    exact (mul_le_mul hs hBox (abs_nonneg _) (by norm_num)).trans_eq (by ring))
  rw [above_fixed_selector W hx hyR.1 i w o] at applied
  have hv := above_fixed_sector_value W (x:=x) (Y:=(y:ℝ)) i w o
  dsimp only at hv
  rw [hv,Complex.norm_real,Real.norm_eq_abs] at applied
  have hk (n : ℕ) (hn : n∈J) : kernel W x i w n=B n := by
    unfold kernel B
    rw [← hQ]
    refine sum_congr rfl fun q hq' => ?_
    have hn' : n∈Ioc ⌊x⌋₊ ⌊(y:ℝ)⌋₊ := by simpa only [J,Nat.floor_natCast] using hn
    rw [if_pos (H1Tail.Flow.PrimeBox.gate_open hx₀.le hyR hn' hq'),hD]
    rfl
  have hLength : F.length = 2 * (o.val + 1) := by
    simp only [F, List.length_append, List.length_replicate, List.length_singleton]
    omega
  have hTuples (n : ℕ) : T F.length n = factorTuples (2 * (o.val + 1)) n := by
    rw [hLength]
    rfl
  let liftedSelection (n : ℕ) (L : List ℕ) : Prop :=
    (¬((range L.length).powerset.filter (fun I =>
      ⌈(n : ℝ) ^ cutoff x i⌉₊ ≤ I.prod (fun z => L[z]!) ∧
      I.prod (fun z => L[z]!) ≤ ⌊(n : ℝ) ^ (1 - cutoff x i)⌋₊)).Nonempty ∧
      ¬(∃ z ∈ range L.length, ⌊(n : ℝ) ^ (1 - cutoff x i)⌋₊ < L[z]!)) ∧
      ¬((range L.length).filter (fun z => L[z]! ≤ ⌊(n : ℝ) ^ (1 - 2 * cutoff x i)⌋₊)).prod
        (fun z => L[z]!) ≤ ⌊x ^ (1 / 2000000 : ℝ)⌋₊
  have hSelect (n : ℕ) : (T F.length n).filter (U n) =
      (factorTuples (2 * (o.val + 1)) n).filter (liftedSelection n) := by
    rw [hTuples]
    have htEq : cutoff x i = t := rfl
    ext L
    simp only [Finset.mem_filter, liftedSelection, U, htEq, not_le, and_assoc]
    exact and_congr Iff.rfl (and_congr (noBalancedSubproduct n t L).symm Iff.rfl)
  let Z (n : ℕ) : ℝ := ∑ L∈(T F.length n).filter (U n),(F.zipWith (fun (a:AF) b=>a b) L).prod
  have hZ (n : ℕ) :
      (∑ L∈(T F.length n).filter (U n),
        hardHBOrderedSign o*(F.zipWith (fun (a:AF) b=>a b) L).prod)=hardHBOrderedSign o*Z n := by
    unfold Z
    rw [Finset.mul_sum]
  have hRw :
      (∑ n∈J.filter (fun n=>n.Coprime P),(∑ L∈(T F.length n).filter (U n),
        hardHBOrderedSign o*(F.zipWith (fun (a:AF) b=>a b) L).prod)*kernel W x i w n) =
      hardHBOrderedSign o*(∑ n∈J.filter (fun n=>n.Coprime P),Z n*B n) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun n hn=>?_ 
    rw [hZ,hk n (mem_filter.mp hn).1,mul_assoc]
  have hb' : |hardHBOrderedSign o*(∑ n∈J.filter (fun n=>n.Coprime P),Z n*B n)|≤
      (5^12*(20*K)+C)*x/(log x)^3 := by
    rw [← hRw]
    simp_rw [hSelect]
    simpa only [hProduct, J, Nat.floor_natCast, F, hHead, liftedSelection] using applied
  rw [abs_mul] at hb'
  have hs : 1≤|hardHBOrderedSign o| := by fin_cases o <;> norm_num [hardHBOrderedSign]
  exact (le_mul_of_one_le_left (abs_nonneg _) hs).trans hb'

end TailLambdaReturn
end
end
end HBLayer36

set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
open Filter Real in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.H2
  obtain ⟨C, hC, hBound⟩ := HBLayer36.TailLambdaReturn.genuine_high_rectangle_mesh
  have hCeil : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  refine ⟨⌈C⌉₊, Nat.cast_pos.mp (hC.trans_le hCeil), ?_⟩
  filter_upwards [hBound, eventually_gt_atTop (1 : ℝ)] with x hBound hx
  intro a b ha hab hb hn i y hy o K hK AF l V w hw Q D z P G F A t J H B T U hCell
  refine (hBound a b ha hab hb hn i y hy o K hK w hw hCell).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add (le_refl _) hCeil) (zero_le_one.trans hx.le))
    (pow_nonneg (Real.log_nonneg hx.le) 3)
