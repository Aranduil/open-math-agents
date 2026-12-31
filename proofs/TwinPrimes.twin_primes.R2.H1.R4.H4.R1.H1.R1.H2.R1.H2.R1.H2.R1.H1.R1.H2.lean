import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
/-!
December 2026 adaptation: pass the BV and canonical factorization proofs explicitly.
Signed dyadic switch with square-prefix control.
Adapted in part from Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean
at 9d4c3a4 (Apache-2.0), including material copyright 2026 by Nous Research.
-/
section
open Real renaming eulerMascheroniConstant → γ
open _root_.Nat renaming Prime → P
open _root_.Nat renaming Coprime → O
open _root_.Nat renaming primeFactors → pf
open ArithmeticFunction renaming vonMangoldt → ψ
open _root_.Nat renaming divisors → dv
open Filter Finset Real
open scoped Classical BigOperators Topology Interval
structure FixedFee.Facts : Prop where
  bv:(∀ t<(1/2:ℝ),∀ A≥(1:ℝ),∃ C>(0:ℝ),∀ {x:ℝ},3≤x→(∑ q∈Icc 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,⨆ y:Fin (⌊x⌋₊+1),|(∑ n∈Icc 1 y.val,if (a:ZMod q)=n then ψ n else 0)-(∑ n∈Icc 1 y.val,ψ n)/(q.totient)|)≤C*(x/(log x)^A))
end
namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
namespace BombieriVinogradov.LogCutoff
end BombieriVinogradov.LogCutoff
namespace BombieriVinogradov.PrimeCountingConversion
end BombieriVinogradov.PrimeCountingConversion
namespace BombieriVinogradov.VaughanMeanValue
end BombieriVinogradov.VaughanMeanValue
namespace H1AWu
end H1AWu
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1LowTail
end H1LowTail
namespace H1ShellCounts
end H1ShellCounts
namespace H1Tail
end H1Tail
namespace H1Tail.Flow
end H1Tail.Flow
namespace H1Tail.Flow.PrimeBox
end H1Tail.Flow.PrimeBox
namespace H1Tail.Sparse
end H1Tail.Sparse
namespace H1Tail.Sparse.Cost
end H1Tail.Sparse.Cost
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Tail.WuGrid
end H1Tail.WuGrid
namespace H1Tail.WuGrid.Fixed
end H1Tail.WuGrid.Fixed
namespace H1Transfer
end H1Transfer
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
namespace MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
end MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
namespace MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
end MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
namespace TwinH2
end TwinH2
namespace TwinH2.CharacterBilinear
end TwinH2.CharacterBilinear
namespace TwinH2.CommonModulusLS
end TwinH2.CommonModulusLS
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
namespace TwinH2.Linnik
end TwinH2.Linnik
namespace TwinH2.PrimeConditions
end TwinH2.PrimeConditions
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
def fouvryTau (k:ℕ):ArithmeticFunction ℕ:=ArithmeticFunction.zeta ^ k
theorem fouvryTau_multiplicative (k:ℕ):(fouvryTau k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow
@[simp]
theorem fouvryTau_one (k:ℕ):fouvryTau k 1 = 1 :=
  (fouvryTau_multiplicative k).map_one
theorem fouvryTau_order_one {n:ℕ} (hn:n ≠ 0):fouvryTau 1 n = 1:=by
  simp [fouvryTau,ArithmeticFunction.zeta_apply,hn]
theorem fouvryTau_succ (k n:ℕ) :
    fouvryTau (k + 1) n = ∑ d ∈ n.divisors,fouvryTau k d:=by
  exact ArithmeticFunction.coe_mul_zeta_apply (f:=fouvryTau k)
theorem fouvryTau_two (n:ℕ):fouvryTau 2 n = n.divisors.card:=by
  rw [show 2 = 1 + 1 from rfl,fouvryTau_succ]
  trans ∑ _d ∈ n.divisors,1
  · exact sum_congr rfl (fun d hd => fouvryTau_order_one (Nat.pos_of_mem_divisors hd).ne')
  · simp
theorem fouvryTau_prime_pow {p:ℕ} (hp:p.Prime) (k a:ℕ) :
    fouvryTau k (p ^ a) = k.multichoose a:=by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ a =>
      simp [fouvryTau,hp.ne_one]
  | succ k ih =>
    rw [fouvryTau_succ,Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose,Nat.multichoose_eq]
    rw [show k + 1 + a - 1 = a + k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
private theorem multichoose_step (k a:ℕ) :
    k.multichoose (a + 1) * (a + 1) = k.multichoose a * (k + a):=by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    simp only [Nat.multichoose_eq]
    rw [show k + 1 + (a + 1) - 1 = k + a + 1 by omega,
      show k + 1 + a - 1 = k + a by omega,
      show k + 1 + a = k + a + 1 by omega]
    exact (Nat.add_one_mul_choose_eq (k + a) a).symm.trans (Nat.mul_comm _ _)
private theorem multichoose_mul_le (k l a:ℕ) :
    k.multichoose a * l.multichoose a ≤ (k * l).multichoose a:=by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    cases l with
    | zero => cases a <;> simp
    | succ l =>
    induction a with
    | zero => simp
    | succ a ih =>
      have hstep:=multichoose_step (k + 1) a
      have hstep':=multichoose_step (l + 1) a
      have hstep'':=multichoose_step ((k + 1) * (l + 1)) a
      have hratio:(k + 1 + a) * (l + 1 + a) ≤
          ((k + 1) * (l + 1) + a) * (a + 1):=by
        nlinarith [Nat.zero_le (a * k * l)]
      apply le_of_mul_le_mul_right (a:=(a + 1) ^ 2) _ (by positivity)
      calc
        (k + 1).multichoose (a + 1) * (l + 1).multichoose (a + 1) * (a + 1) ^ 2 =
            ((k + 1).multichoose a * (l + 1).multichoose a) *
              ((k + 1 + a) * (l + 1 + a)):=by
              calc
                _ = ((k + 1).multichoose (a + 1) * (a + 1)) *
                    ((l + 1).multichoose (a + 1) * (a + 1)):=by ring
                _ = _ := by rw [hstep,hstep']; ring
        _ ≤ ((k + 1) * (l + 1)).multichoose a *
            (((k + 1) * (l + 1) + a) * (a + 1)):=Nat.mul_le_mul ih hratio
        _ = ((k + 1) * (l + 1)).multichoose (a + 1) * (a + 1) ^ 2:=by
              rw [← mul_assoc, ← hstep'']
              ring
        _ ≤ _ := le_rfl
theorem fouvryTau_mul_le (k l n:ℕ) :
    fouvryTau k n * fouvryTau l n ≤ fouvryTau (k * l) n:=by
  obtain rfl | hn:=eq_or_ne n 0
  · simp
  rw [(fouvryTau_multiplicative k).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative l).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative (k * l)).multiplicative_factorization _ hn]
  simp only [Finsupp.prod,Nat.support_factorization]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  simp only [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  exact multichoose_mul_le _ _ _
theorem le_totient_mul_fouvryTau_two (n:ℕ) :
    n ≤ n.totient * fouvryTau 2 n:=by
  obtain rfl | hn:=eq_or_ne n 0
  · simp
  calc
    n = ∑ d ∈ n.divisors,d.totient:=(Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors,n.totient:=by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = n.totient * fouvryTau 2 n:=by simp [fouvryTau_two,Nat.mul_comm]
theorem fouvryTau_div_totient_le (k n:ℕ) :
    (fouvryTau k n:ℝ) / n.totient ≤ (fouvryTau (2 * k) n:ℝ) / n:=by
  obtain rfl | hn:=eq_or_ne n 0
  · simp
  have hnpos:(0:ℝ) < n:=by exact_mod_cast Nat.pos_of_ne_zero hn
  have hφpos:(0:ℝ) < n.totient:=by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbound:(n:ℝ) ≤ (n.totient:ℝ) * fouvryTau 2 n:=by
    exact_mod_cast le_totient_mul_fouvryTau_two n
  have hprod:(fouvryTau 2 n:ℝ) * fouvryTau k n ≤ fouvryTau (2 * k) n:=by
    exact_mod_cast fouvryTau_mul_le 2 k n
  apply (div_le_div_iff₀ hφpos hnpos).mpr
  calc
    (fouvryTau k n:ℝ) * n ≤
        (fouvryTau k n:ℝ) * (n.totient * (fouvryTau 2 n:ℝ)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((fouvryTau 2 n:ℝ) * fouvryTau k n) * n.totient:=by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod hφpos.le
private noncomputable def reciprocalSum (N:ℕ):ℝ :=
  ∑ d ∈ Ioc 0 N,(d:ℝ)⁻¹
private theorem reciprocalSum_nonneg (N:ℕ):0 ≤ reciprocalSum N :=
  Finset.sum_nonneg (fun _ _ => by positivity)
private noncomputable def reciprocalTau (k:ℕ):ArithmeticFunction ℝ where
  toFun n:=(fouvryTau k n:ℝ) / n
  map_zero':=by simp
private theorem reciprocalTau_succ (k:ℕ) :
    reciprocalTau (k + 1) = reciprocalTau k * reciprocalTau 1:=by
  ext n
  change (fouvryTau (k + 1) n:ℝ) / n = _
  rw [show fouvryTau (k + 1) = fouvryTau k * fouvryTau 1 by
    change ArithmeticFunction.zeta ^ (k + 1) =
      ArithmeticFunction.zeta ^ k * ArithmeticFunction.zeta ^ 1
    rw [pow_one,pow_succ]]
  rw [ArithmeticFunction.mul_apply,Nat.cast_sum,sum_div,ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro d hd
  have heq:(n:ℝ) = (d.1:ℝ) * d.2:=by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hd).1.symm
  change ((fouvryTau k d.1 * fouvryTau 1 d.2:ℕ):ℝ) / n =
    ((fouvryTau k d.1:ℝ) / d.1) * ((fouvryTau 1 d.2:ℝ) / d.2)
  rw [heq,Nat.cast_mul,div_mul_div_comm]
private theorem sum_reciprocalTau_le (k N:ℕ) :
    (∑ n ∈ Ioc 0 N,reciprocalTau k n) ≤ reciprocalSum N ^ k:=by
  induction k with
  | zero =>
    simp only [reciprocalTau,fouvryTau,pow_zero,ArithmeticFunction.one_apply]
    simp [ite_div]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [reciprocalTau_succ,ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N ×ˢ Ioc 0 N,reciprocalTau k d.1 * reciprocalTau 1 d.2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun d _ _ => by
            change 0 ≤ ((fouvryTau k d.1:ℝ) / d.1) *
              ((fouvryTau 1 d.2:ℝ) / d.2)
            positivity)
      _ = (∑ d ∈ Ioc 0 N,reciprocalTau k d) * reciprocalSum N:=by
        rw [sum_product,reciprocalSum,sum_mul_sum]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro e he
        change _ * ((fouvryTau 1 e:ℝ) / e) = _ * (e:ℝ)⁻¹
        rw [fouvryTau_order_one (mem_Ioc.mp he).1.ne',Nat.cast_one,one_div]
      _ ≤ reciprocalSum N ^ (k + 1):=by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (reciprocalSum_nonneg _)
theorem sum_fouvryTau_div_le_real (k:ℕ) {x:ℝ} (hx:1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n:ℝ) / n) ≤ (1 + Real.log x) ^ k:=by
  have heq:reciprocalSum ⌊x⌋₊ = (harmonic ⌊x⌋₊ : ℝ):=by
    have hI:Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
      ext; simp only [mem_Ioc,mem_Icc]; omega
    simp [reciprocalSum,harmonic_eq_sum_Icc,hI]
  exact (sum_reciprocalTau_le k ⌊x⌋₊).trans
    (pow_le_pow_left₀ (reciprocalSum_nonneg _)
      (heq ▸ harmonic_floor_le_one_add_log x hx) _)
theorem sum_fouvryTau_div_totient_le_real (k:ℕ) {x:ℝ} (hx:1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n:ℝ) / n.totient) ≤
      (1 + Real.log x) ^ (2 * k):=by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (2 * k) n:ℝ) / n :=
      sum_le_sum (fun n _ => fouvryTau_div_totient_le k n)
    _ ≤ _ := sum_fouvryTau_div_le_real _ hx
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
theorem star_stdAddChar_apply {q:Nat} [NeZero q] (x:ZMod q) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x):=by
  have hq:0 < ringChar (ZMod q):=by
    rw [ZMod.ringChar_zmod_n]
    exact Nat.pos_of_ne_zero (NeZero.ne q)
  simpa only [RCLike.star_def,AddChar.inv_apply] using
    (AddChar.starComp_apply hq (φ:=ZMod.stdAddChar) x)
theorem stdAddCharOrthogonality {q:Nat} [NeZero q] (x y:ZMod q) :
    (∑ a:ZMod q,
        star (ZMod.stdAddChar (x * a)) * ZMod.stdAddChar (y * a)) =
      if x = y then (q:Complex) else 0:=by
  have rearrange (a:ZMod q) : -(x * a) + y * a = a * (y - x):=by
    ring
  simp_rw [star_stdAddChar_apply, ← AddChar.map_add_eq_mul,rearrange]
  simpa [sub_eq_zero,eq_comm] using
    (AddChar.sum_mulShift (R:=ZMod q) (R':=Complex) (y - x)
      (ZMod.isPrimitive_stdAddChar q))
def additiveTransform {q:Nat} [NeZero q] (f:ZMod q -> Complex)
    (a:ZMod q):Complex :=
  ∑ x,f x * ZMod.stdAddChar (x * a)
theorem additiveParseval {q:Nat} [NeZero q] (f:ZMod q -> Complex) :
    (∑ a:ZMod q,star (additiveTransform f a) * additiveTransform f a) =
      (q:Complex) * ∑ x,star (f x) * f x:=by
  classical
  unfold additiveTransform
  simp_rw [star_sum,star_mul,Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,x]
    rw [Finset.sum_comm]
  have rearrange (a x y:ZMod q) :
      star (ZMod.stdAddChar (x * a)) * star (f x) *
          (f y * ZMod.stdAddChar (y * a)) =
        (star (f x) * f y) *
          (star (ZMod.stdAddChar (x * a)) * ZMod.stdAddChar (y * a)):=by
    ring
  simp_rw [rearrange]
  simp_rw [← Finset.mul_sum]
  simp_rw [stdAddCharOrthogonality]
  simp [mul_ite]
  rw [← Finset.sum_mul]
  ring
end BombieriVinogradov.LargeSieve
end
end
section
noncomputable section
open MeasureTheory Filter Real Set
open scoped Interval Topology
namespace H1Tail.Flow
def meshWidth:ℝ:=1/(2:ℝ)^200
theorem meshWidth_pos:0 < meshWidth:=by unfold meshWidth; positivity
end H1Tail.Flow
end
end
section
open Filter Finset Real
open scoped Topology
namespace H1ShellCounts
noncomputable section
def countScale (x:ℝ):ℝ:=x / (log x)^2
end
end H1ShellCounts
end
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
noncomputable def oddSievePrimes (z:ℝ):Finset ℕ :=
  (Finset.range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ (p:ℝ) < z)
theorem mem_oddSievePrimes {z:ℝ} {p:ℕ} :
    p ∈ oddSievePrimes z ↔ p.Prime ∧ 2 < p ∧ (p:ℝ) < z:=by
  constructor
  · exact fun hp => (Finset.mem_filter.mp hp).2
  · intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp.2.2.le)),hp⟩
noncomputable def oddSieveProduct (z:ℝ):ℕ := ∏ p ∈ oddSievePrimes z,p
theorem odd_sieve_product_properties (z:ℝ) :
    Squarefree (oddSieveProduct z) ∧ (oddSieveProduct z).Coprime 2 ∧
      (oddSieveProduct z).primeFactors = oddSievePrimes z:=by
  have hprime (p:ℕ) (hp:p ∈ oddSievePrimes z):=(mem_oddSievePrimes.mp hp).1
  constructor
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq => ?_)
      (fun p hp => (hprime p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hprime _ hp) (hprime _ hq)).mpr hpq)
  · constructor
    · apply Nat.coprime_prod_left_iff.mpr
      intro p hp
      have hmeta:=mem_oddSievePrimes.mp hp
      exact (Nat.coprime_primes hmeta.1 Nat.prime_two).mpr (ne_of_gt hmeta.2.1)
    · exact Nat.primeFactors_prod hprime
end TwinH2
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
variable {α : Type*}
inductive BoxPartition:List α → List α → List α → Prop
  | nil:BoxPartition [] [] []
  | left {left right input:List α} (a:α) :
      BoxPartition left right input →
      BoxPartition (left ++ [a]) right (input ++ [a])
  | right {left right input:List α} (a:α) :
      BoxPartition left right input →
      BoxPartition left (right ++ [a]) (input ++ [a])
theorem BoxPartition.sublists {left right input:List α}
    (h:BoxPartition left right input):left.Sublist input ∧ right.Sublist input:=by
  induction h with
  | nil => exact ⟨List.Sublist.refl [],List.Sublist.refl []⟩
  | @left left right input a h ih =>
      exact ⟨ih.1.append_right [a],
        ih.2.trans (List.sublist_append_left input [a])⟩
  | @right left right input a h ih =>
      exact ⟨ih.1.trans (List.sublist_append_left input [a]),
        ih.2.append_right [a]⟩
theorem BoxPartition.perm {left right input:List α}
    (h:BoxPartition left right input):(left ++ right).Perm input:=by
  induction h with
  | nil => exact List.Perm.refl []
  | @left left right input a h ih =>
      have hswap:=(List.perm_append_comm (l₁:=[a]) (l₂:=right)).append_left left
      have htail:=ih.append_right [a]
      have hswap':((left ++ [a]) ++ right).Perm ((left ++ right) ++ [a]):=by
        simpa only [List.append_assoc] using hswap
      exact hswap'.trans htail
  | @right left right input a h ih =>
      simpa only [List.append_assoc] using ih.append_right [a]
theorem BoxPartition.prod_eq {left right input:List α}
    (h:BoxPartition left right input) (weight:α → ℝ) :
    (left.map weight).prod * (right.map weight).prod = (input.map weight).prod:=by
  induction h with
  | nil => simp
  | left a h ih =>
      simpa only [List.map_append,List.map_singleton,List.prod_append,
        List.prod_singleton,mul_assoc,mul_comm,mul_left_comm] using
        congrArg (fun p:ℝ => p * weight a) ih
  | right a h ih =>
      simpa only [List.map_append,List.map_singleton,List.prod_append,
        List.prod_singleton,mul_assoc] using
        congrArg (fun p:ℝ => p * weight a) ih
theorem append_fits_one_box {A B x M N:ℝ} (hM:0 ≤ M) (hN:0 ≤ N)
    (hbudget:(A * B) * x ^ 2 ≤ M * N):A * x ≤ M ∨ B * x ≤ N:=by
  by_contra h
  push Not at h
  have hstrict:M * N < (A * x) * (B * x):=calc
    M * N ≤ M * (B * x):=mul_le_mul_of_nonneg_left h.2.le hM
    _ < (A * x) * (B * x) :=
      mul_lt_mul_of_pos_right h.1 (lt_of_le_of_lt hN h.2)
  have heq:(A * x) * (B * x) = (A * B) * x ^ 2:=by ring
  rw [heq] at hstrict
  exact (not_lt_of_ge hbudget) hstrict
def PrefixSquareBound (weight:α → ℝ) (D:ℝ) (input:List α):Prop :=
  ∀ (i:ℕ) (hi:i < input.length),
    ((input.take i).map weight).prod * weight input[i] ^ 2 ≤ D
theorem prefixSquareBound_append_singleton_iff (weight:α → ℝ) (D:ℝ)
    (input:List α) (a:α) :
    PrefixSquareBound weight D (input ++ [a]) ↔
      PrefixSquareBound weight D input ∧
        (input.map weight).prod * weight a ^ 2 ≤ D:=by
  constructor
  · intro h
    constructor
    · intro i hi
      have h':=h i (by simpa using Nat.lt_succ_of_lt hi)
      simpa only [List.take_append_of_le_length hi.le,List.getElem_append_left hi] using h'
    · have h':=h input.length (by simp)
      simpa [List.getElem_append_right] using h'
  · rintro ⟨hprefix,hlast⟩ i hi
    by_cases hlt:i < input.length
    · simpa only [List.take_append_of_le_length hlt.le,List.getElem_append_left hlt] using
        hprefix i hlt
    · have heq:i = input.length:=by
        simp only [List.length_append,List.length_singleton] at hi
        omega
      subst i
      simpa [List.getElem_append_right] using hlast
theorem exists_boxPartition_of_prefixSquareBound (weight:α → ℝ) {M N:ℝ}
    (hM:1 ≤ M) (hN:1 ≤ N) (input:List α)
    (hprefix:PrefixSquareBound weight (M * N) input) :
    ∃ left right:List α,BoxPartition left right input ∧
      (left.map weight).prod ≤ M ∧ (right.map weight).prod ≤ N:=by
  induction input using List.reverseRecOn with
  | nil => exact ⟨[],[],BoxPartition.nil,by simpa using hM,by simpa using hN⟩
  | append_singleton input a ih =>
      obtain ⟨hprefix,hlast⟩ :=
        (prefixSquareBound_append_singleton_iff weight (M * N) input a).mp hprefix
      obtain ⟨left,right,hpart,hleft,hright⟩:=ih hprefix
      rw [← hpart.prod_eq weight] at hlast
      rcases append_fits_one_box (by linarith:0 ≤ M) (by linarith:0 ≤ N) hlast with
        hfits | hfits
      · exact ⟨left ++ [a],right,hpart.left a,
          by simpa using hfits,hright⟩
      · exact ⟨left,right ++ [a],hpart.right a,
          hleft,by simpa using hfits⟩
end MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
def primeBox (B:Finset ℕ):ArithmeticFunction ℕ :=
  ⟨fun n => if n ∈ B ∧ n.Prime then 1 else 0,by simp [Nat.not_prime_zero]⟩
@[simp]
theorem primeBox_apply (B : Finset ℕ) (n : ℕ) :
    primeBox B n = if n ∈ B ∧ n.Prime then 1 else 0 := rfl
theorem primeBox_mul_apply (B:Finset ℕ) (g:ArithmeticFunction ℕ) (n:ℕ) :
    (primeBox B * g) n =
      ∑ p ∈ n.primeFactors,if p ∈ B then g (n / p) else 0:=by
  rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun p q => primeBox B p * g q)]
  calc
    ∑ p ∈ n.divisors,primeBox B p * g (n / p) =
        ∑ p ∈ n.primeFactors,primeBox B p * g (n / p):=by
      symm
      apply Finset.sum_subset
      · intro p hp
        obtain ⟨_, hd,hn⟩:=Nat.mem_primeFactors.mp hp
        exact Nat.mem_divisors.mpr ⟨hd,hn⟩
      · intro p hp hnot
        have hnp : ¬ p.Prime:=by
          intro hprime
          exact hnot (Nat.mem_primeFactors.mpr
            ⟨hprime,(Nat.mem_divisors.mp hp).1,(Nat.mem_divisors.mp hp).2⟩)
        simp [hnp]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [Nat.prime_of_mem_primeFactors hp,ite_mul]
theorem cardFactors_div_prime_add_one {n p:ℕ} (hp:p ∈ n.primeFactors) :
    cardFactors n = 1 + cardFactors (n / p):=by
  have hprime:=Nat.prime_of_mem_primeFactors hp
  have hquot:n / p ≠ 0 :=
    (Nat.div_pos (Nat.le_of_mem_primeFactors hp) hprime.pos).ne'
  calc
    cardFactors n = cardFactors (p * (n / p)) :=
      congrArg cardFactors (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)).symm
    _ = _ := by rw [cardFactors_mul hprime.ne_zero hquot,cardFactors_apply_prime hprime]
theorem primeBox_pow_eq_zero_of_cardFactors_ne (B:Finset ℕ) (k n:ℕ)
    (h:cardFactors n ≠ k):(primeBox B ^ k) n = 0:=by
  induction k generalizing n with
  | zero =>
      have hn:n ≠ 1:=by
        rintro rfl
        exact h cardFactors_one
      simp [hn]
  | succ k ih =>
      rw [pow_succ',primeBox_mul_apply]
      apply Finset.sum_eq_zero
      intro p hp
      have hne:cardFactors (n / p) ≠ k:=by
        intro heq
        apply h
        rw [cardFactors_div_prime_add_one hp,heq]
        omega
      simp [ih (n / p) hne]
theorem primeBox_pow_le_factorial (B:Finset ℕ) (k n:ℕ) :
    (primeBox B ^ k) n ≤ k.factorial:=by
  induction k generalizing n with
  | zero =>
      by_cases hn:n = 1 <;> simp [hn]
  | succ k ih =>
      by_cases h:cardFactors n = k + 1
      · rw [pow_succ',primeBox_mul_apply]
        calc
          ∑ p ∈ n.primeFactors,(if p ∈ B then (primeBox B ^ k) (n / p) else 0) ≤
              ∑ _p ∈ n.primeFactors,k.factorial:=by
            apply Finset.sum_le_sum
            intro p _
            split_ifs
            · exact ih (n / p)
            · exact Nat.zero_le _
          _ = n.primeFactors.card * k.factorial:=by simp
          _ ≤ (k + 1) * k.factorial:=by
            apply Nat.mul_le_mul_right
            calc
              n.primeFactors.card ≤ cardFactors n:=List.toFinset_card_le _
              _ = k + 1:=h
          _ = (k + 1).factorial:=(Nat.factorial_succ k).symm
      · rw [primeBox_pow_eq_zero_of_cardFactors_ne B (k + 1) n h]
        exact Nat.zero_le _
noncomputable def dividedPower (f:ArithmeticFunction ℝ) (k:ℕ) :
    ArithmeticFunction ℝ :=
  (k.factorial:ℝ)⁻¹ • f ^ k
@[simp]
theorem dividedPower_apply (f:ArithmeticFunction ℝ) (k n:ℕ) :
    dividedPower f k n = (f ^ k) n / k.factorial:=by
  simp [dividedPower,div_eq_mul_inv,mul_comm]
theorem smul_convolution (r s:ℝ) (f g:ArithmeticFunction ℝ) :
    (r • f) * (s • g) = (r * s) • (f * g):=by
  ext n
  simp only [mul_apply,smul_map,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring
theorem dividedPower_split (f:ArithmeticFunction ℝ) (a b:ℕ) :
    dividedPower f (a + b) =
      (((a.factorial:ℝ) * b.factorial / (a + b).factorial) • dividedPower f a) *
        dividedPower f b:=by
  unfold dividedPower
  rw [smul_smul,smul_convolution, ← pow_add]
  congr 1
  have ha:(a.factorial:ℝ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero a
  have hb:(b.factorial:ℝ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero b
  field_simp
theorem factorial_ratio_pos (a b:ℕ) :
    0 < (a.factorial:ℝ) * b.factorial / (a + b).factorial:=by
  positivity
theorem factorial_ratio_le_one (a b:ℕ) :
    (a.factorial:ℝ) * b.factorial / (a + b).factorial ≤ 1:=by
  have h:a.factorial * b.factorial ≤ (a + b).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a b)
  apply (div_le_one (by positivity:(0:ℝ) < (a + b).factorial)).mpr
  exact_mod_cast h
theorem real_natCast_pow (f:ArithmeticFunction ℕ) (k:ℕ) :
    (f:ArithmeticFunction ℝ) ^ k = (f ^ k:ArithmeticFunction ℕ):=by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ,ih,natCoe_mul]
noncomputable def boxWeight (B:Finset ℕ) (k:ℕ):ArithmeticFunction ℝ :=
  dividedPower (primeBox B:ArithmeticFunction ℝ) k
theorem boxWeight_apply (B:Finset ℕ) (k n:ℕ) :
    boxWeight B k n = ((primeBox B ^ k) n:ℝ) / k.factorial:=by
  simp [boxWeight,dividedPower_apply,real_natCast_pow]
theorem boxWeight_nonneg (B:Finset ℕ) (k n:ℕ):0 ≤ boxWeight B k n:=by
  rw [boxWeight_apply]
  positivity
theorem boxWeight_le_one (B:Finset ℕ) (k n:ℕ):boxWeight B k n ≤ 1:=by
  rw [boxWeight_apply]
  apply (div_le_one (by positivity:(0:ℝ) < k.factorial)).mpr
  exact_mod_cast primeBox_pow_le_factorial B k n
theorem boxWeight_abs_le_one (B:Finset ℕ) (k n:ℕ) : |boxWeight B k n| ≤ 1:=by
  rw [abs_of_nonneg (boxWeight_nonneg B k n)]
  exact boxWeight_le_one B k n
theorem boxWeight_bounded_split (B:Finset ℕ) (a b:ℕ) :
    let left:=((a.factorial:ℝ) * b.factorial / (a + b).factorial) • boxWeight B a
    let right:=boxWeight B b
    boxWeight B (a + b) = left * right ∧
      (∀ n, |left n| ≤ 1) ∧ (∀ n, |right n| ≤ 1):=by
  dsimp
  refine ⟨dividedPower_split _ a b, ?_, boxWeight_abs_le_one B b⟩
  intro n
  rw [smul_map,smul_eq_mul,abs_mul,abs_of_pos (factorial_ratio_pos a b)]
  exact mul_le_one₀ (factorial_ratio_le_one a b)
    (abs_nonneg _) (boxWeight_abs_le_one B a n)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
open LiLiuPrereqWFBoxAllocation
def SupportedAt (f:ArithmeticFunction ℝ) (Q:ℝ):Prop :=
  ∀ n:ℕ,f n ≠ 0 → (n:ℝ) ≤ Q
def BoundedOne (f:ArithmeticFunction ℝ):Prop :=
  ∀ n:ℕ, |f n| ≤ 1
def WellFactorable (f:ArithmeticFunction ℝ) (Q:ℝ):Prop :=
  1 ≤ Q ∧ BoundedOne f ∧ SupportedAt f Q ∧
    ∀ Q₁ Q₂:ℝ,1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ = Q →
      ∃ a b:ArithmeticFunction ℝ,
        BoundedOne a ∧ SupportedAt a Q₁ ∧
        BoundedOne b ∧ SupportedAt b Q₂ ∧ f = a * b
theorem supportedAt_mono {f:ArithmeticFunction ℝ} {Q R:ℝ}
    (hf:SupportedAt f Q) (hQR:Q ≤ R):SupportedAt f R :=
  fun n hn => (hf n hn).trans hQR
theorem supportedAt_smul (r:ℝ) {f:ArithmeticFunction ℝ} {Q:ℝ}
    (hf:SupportedAt f Q):SupportedAt (r • f) Q:=by
  intro n hn
  apply hf n
  intro hz
  exact hn (by simp [hz])
theorem supportedAt_mul {f g:ArithmeticFunction ℝ} {Q R:ℝ}
    (hf:SupportedAt f Q) (hg:SupportedAt g R) (hQ:0 ≤ Q) :
    SupportedAt (f * g) (Q * R):=by
  intro n hn
  by_contra h
  apply hn
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro d hd
  by_cases hfz:f d.1 = 0
  · simp [hfz]
  by_cases hgz:g d.2 = 0
  · simp [hgz]
  have heq:d.1 * d.2 = n:=(Nat.mem_divisorsAntidiagonal.mp hd).1
  have hle:(n:ℝ) ≤ Q * R:=by
    rw [← heq,Nat.cast_mul]
    exact mul_le_mul (hf d.1 hfz) (hg d.2 hgz) (Nat.cast_nonneg _) hQ
  exact (h hle).elim
theorem supportedAt_one:SupportedAt (1:ArithmeticFunction ℝ) 1:=by
  intro n hn
  by_cases h:n = 1
  · simp [h]
  · simp [h] at hn
theorem supportedAt_pow {f:ArithmeticFunction ℝ} {U:ℝ}
    (hf:SupportedAt f U) (hU:0 ≤ U) (k:ℕ) :
    SupportedAt (f ^ k) (U ^ k):=by
  induction k with
  | zero => simpa using supportedAt_one
  | succ k ih =>
      simpa only [pow_succ] using supportedAt_mul ih hf (pow_nonneg hU k)
theorem primeBox_supportedAt (B:Finset ℕ) {U:ℝ}
    (hB : ∀ p ∈ B,p.Prime → (p:ℝ) ≤ U) :
    SupportedAt (primeBox B:ArithmeticFunction ℝ) U:=by
  intro n hn
  by_cases h:n ∈ B ∧ n.Prime
  · exact hB n h.1 h.2
  · simp [primeBox_apply,h] at hn
theorem boxWeight_supportedAt (B:Finset ℕ) {U:ℝ} (hU:0 ≤ U)
    (hB : ∀ p ∈ B,p.Prime → (p:ℝ) ≤ U) (k:ℕ) :
    SupportedAt (boxWeight B k) (U ^ k) :=
  supportedAt_smul _ (supportedAt_pow (primeBox_supportedAt B hB) hU k)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
def PrimeSupported (B:Finset ℕ) (f:ArithmeticFunction ℝ):Prop :=
  ∀ n,f n ≠ 0 → n.primeFactors ⊆ B
theorem primeSupported_smul {B:Finset ℕ} {f:ArithmeticFunction ℝ}
    (hf:PrimeSupported B f) (r:ℝ):PrimeSupported B (r • f):=by
  intro n hn
  apply hf n
  intro hz
  exact hn (by simp [hz])
theorem primeSupported_one (B:Finset ℕ) :
    PrimeSupported B (1:ArithmeticFunction ℝ):=by
  intro n hn
  by_cases h:n = 1
  · simp [h]
  · simp [h] at hn
private theorem argument_ne_zero {f:ArithmeticFunction ℝ} {n:ℕ} (hn:f n ≠ 0) :
    n ≠ 0:=by
  rintro rfl
  exact hn (by simp)
theorem primeSupported_mul {B C:Finset ℕ} {f g:ArithmeticFunction ℝ}
    (hf:PrimeSupported B f) (hg:PrimeSupported C g) :
    PrimeSupported (B ∪ C) (f * g):=by
  intro n hn
  rw [mul_apply] at hn
  obtain ⟨d,hd,hfg⟩:=Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hfd,hgd⟩:=mul_ne_zero_iff.mp hfg
  have heq:=(Nat.mem_divisorsAntidiagonal.mp hd).1
  rw [← heq,Nat.primeFactors_mul (argument_ne_zero hfd) (argument_ne_zero hgd)]
  exact Finset.union_subset_union (hf _ hfd) (hg _ hgd)
theorem coprime_of_separated_primes {B C:Finset ℕ} (hBC:Disjoint B C)
    {m n:ℕ} (hm:m ≠ 0) (hn:n ≠ 0)
    (hmB:m.primeFactors ⊆ B) (hnC:n.primeFactors ⊆ C):m.Coprime n:=by
  apply (Nat.disjoint_primeFactors hm hn).mp
  exact hBC.mono hmB hnC
theorem separated_factorization_unique {B C:Finset ℕ} (hBC:Disjoint B C)
    {f g:ArithmeticFunction ℝ} (hf:PrimeSupported B f) (hg:PrimeSupported C g)
    {d e:ℕ × ℕ} (hd:f d.1 * g d.2 ≠ 0) (he:f e.1 * g e.2 ≠ 0)
    (hprod:d.1 * d.2 = e.1 * e.2):d = e:=by
  obtain ⟨hfd,hgd⟩:=mul_ne_zero_iff.mp hd
  obtain ⟨hfe,hge⟩:=mul_ne_zero_iff.mp he
  have hde:=coprime_of_separated_primes hBC
    (argument_ne_zero hfd) (argument_ne_zero hge) (hf _ hfd) (hg _ hge)
  have hed:=coprime_of_separated_primes hBC
    (argument_ne_zero hfe) (argument_ne_zero hgd) (hf _ hfe) (hg _ hgd)
  have hfirst:d.1 = e.1:=by
    apply Nat.dvd_antisymm
    · apply hde.dvd_of_dvd_mul_right
      rw [← hprod]
      exact dvd_mul_right _ _
    · apply hed.dvd_of_dvd_mul_right
      rw [hprod]
      exact dvd_mul_right _ _
  apply Prod.ext hfirst
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (argument_ne_zero hfd))
  simpa only [hfirst] using hprod
theorem boundedOne_mul_of_disjoint {B C:Finset ℕ} (hBC:Disjoint B C)
    {f g:ArithmeticFunction ℝ} (hf:PrimeSupported B f) (hg:PrimeSupported C g)
    (hfb:BoundedOne f) (hgb:BoundedOne g):BoundedOne (f * g):=by
  intro n
  by_cases hz:(f * g) n = 0
  · simp [hz]
  have hsum:(∑ d ∈ n.divisorsAntidiagonal,f d.1 * g d.2) ≠ 0:=hz
  obtain ⟨d,hd,hfd⟩:=Finset.exists_ne_zero_of_sum_ne_zero hsum
  rw [mul_apply,Finset.sum_eq_single_of_mem d hd,abs_mul]
  · exact mul_le_one₀ (hfb _) (abs_nonneg _) (hgb _)
  · intro e he hed
    by_contra hfe
    apply hed
    apply separated_factorization_unique hBC hf hg hfe hfd
    exact (Nat.mem_divisorsAntidiagonal.mp he).1.trans
      (Nat.mem_divisorsAntidiagonal.mp hd).1.symm
theorem primeBox_primeSupported (B:Finset ℕ) :
    PrimeSupported B (primeBox B:ArithmeticFunction ℝ):=by
  intro n hn
  by_cases h:n ∈ B ∧ n.Prime
  · rw [h.2.primeFactors]
    exact Finset.singleton_subset_iff.mpr h.1
  · simp [primeBox_apply,h] at hn
theorem primeSupported_pow {B:Finset ℕ} {f:ArithmeticFunction ℝ}
    (hf:PrimeSupported B f) (k:ℕ):PrimeSupported B (f ^ k):=by
  induction k with
  | zero => simpa using primeSupported_one B
  | succ k ih =>
      simpa only [pow_succ,Finset.union_self] using primeSupported_mul ih hf
theorem boxWeight_primeSupported (B:Finset ℕ) (k:ℕ) :
    PrimeSupported B (boxWeight B k) :=
  primeSupported_smul (primeSupported_pow (primeBox_primeSupported B) k) _
theorem primeSupported_prod {ι:Type*} [DecidableEq ι] (s:Finset ι)
    (B:ι → Finset ℕ) (f:ι → ArithmeticFunction ℝ)
    (hf : ∀ i ∈ s,PrimeSupported (B i) (f i)) :
    PrimeSupported (s.biUnion B) (∏ i ∈ s,f i):=by
  induction s using Finset.induction_on with
  | empty => simpa using primeSupported_one ∅
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.biUnion_insert]
      apply primeSupported_mul (hf i (Finset.mem_insert_self i s))
      exact ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
theorem boundedOne_prod_of_pairwise_disjoint {ι:Type*} [DecidableEq ι]
    (s:Finset ι) (B:ι → Finset ℕ) (f:ι → ArithmeticFunction ℝ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j))
    (hf : ∀ i ∈ s,PrimeSupported (B i) (f i))
    (hb : ∀ i ∈ s,BoundedOne (f i)):BoundedOne (∏ i ∈ s,f i):=by
  induction s using Finset.induction_on with
  | empty =>
      intro n
      by_cases hn:n = 1 <;> simp [hn]
  | @insert i s hi ih =>
      have hpair : ∀ ⦃j⦄, j ∈ s → ∀ ⦃l⦄, l ∈ s → j ≠ l → Disjoint (B j) (B l) :=
        fun _ hj _ hl hjl =>
          hdisj (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hl) hjl
      have his:Disjoint (B i) (s.biUnion B):=by
        simp only [Finset.disjoint_biUnion_right]
        intro j hj
        exact hdisj (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
          (by intro heq; exact hi (heq ▸ hj))
      rw [Finset.prod_insert hi]
      apply boundedOne_mul_of_disjoint his
        (hf i (Finset.mem_insert_self i s))
        (primeSupported_prod s B f (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
        (hb i (Finset.mem_insert_self i s))
      exact ih hpair (fun j hj => hf j (Finset.mem_insert_of_mem hj))
        (fun j hj => hb j (Finset.mem_insert_of_mem hj))
noncomputable def boxProduct {ι:Type*} (s:Finset ι)
    (B:ι → Finset ℕ) (k:ι → ℕ):ArithmeticFunction ℝ :=
  ∏ i ∈ s,boxWeight (B i) (k i)
noncomputable def boxLeftProduct {ι:Type*} (s:Finset ι)
    (B:ι → Finset ℕ) (a b:ι → ℕ):ArithmeticFunction ℝ :=
  ∏ i ∈ s,(((a i).factorial:ℝ) * (b i).factorial / (a i + b i).factorial) •
    boxWeight (B i) (a i)
theorem boxProduct_primeSupported {ι:Type*} [DecidableEq ι] (s:Finset ι)
    (B:ι → Finset ℕ) (k:ι → ℕ) :
    PrimeSupported (s.biUnion B) (boxProduct s B k) :=
  primeSupported_prod s B _ (fun i _ => boxWeight_primeSupported (B i) (k i))
theorem boxProduct_boundedOne {ι:Type*} [DecidableEq ι] (s:Finset ι)
    (B:ι → Finset ℕ) (k:ι → ℕ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j)) :
    BoundedOne (boxProduct s B k) :=
  boundedOne_prod_of_pairwise_disjoint s B _ hdisj
    (fun i _ => boxWeight_primeSupported (B i) (k i))
    (fun i _ => boxWeight_abs_le_one (B i) (k i))
theorem boxLeftProduct_primeSupported {ι:Type*} [DecidableEq ι] (s:Finset ι)
    (B:ι → Finset ℕ) (a b:ι → ℕ) :
    PrimeSupported (s.biUnion B) (boxLeftProduct s B a b) :=
  primeSupported_prod s B _
    (fun i _ => primeSupported_smul (boxWeight_primeSupported (B i) (a i)) _)
theorem boxLeftProduct_boundedOne {ι:Type*} [DecidableEq ι] (s:Finset ι)
    (B:ι → Finset ℕ) (a b:ι → ℕ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j)) :
    BoundedOne (boxLeftProduct s B a b) :=
  boundedOne_prod_of_pairwise_disjoint s B _ hdisj
    (fun i _ => primeSupported_smul (boxWeight_primeSupported (B i) (a i)) _)
    (fun i _ => (boxWeight_bounded_split (B i) (a i) (b i)).2.1)
theorem boxProduct_split {ι:Type*} (s:Finset ι) (B:ι → Finset ℕ)
    (k a b:ι → ℕ) (hab : ∀ i ∈ s,a i + b i = k i) :
    boxProduct s B k = boxLeftProduct s B a b * boxProduct s B b:=by
  unfold boxProduct boxLeftProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← hab i hi]
  exact (boxWeight_bounded_split (B i) (a i) (b i)).1
theorem smallWeight_boxProduct_bounded_split {ι:Type*} [DecidableEq ι]
    (s:Finset ι) (B:ι → Finset ℕ) (k a b:ι → ℕ)
    (hab : ∀ i ∈ s,a i + b i = k i)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j))
    (B₀:Finset ℕ) (ψ:ArithmeticFunction ℝ)
    (hsep:Disjoint B₀ (s.biUnion B)) (hψ:PrimeSupported B₀ ψ)
    (hψb:BoundedOne ψ) :
    ψ * boxProduct s B k = (ψ * boxLeftProduct s B a b) * boxProduct s B b ∧
      BoundedOne (ψ * boxLeftProduct s B a b) ∧ BoundedOne (boxProduct s B b):=by
  refine ⟨?_, ?_, boxProduct_boundedOne s B b hdisj⟩
  · rw [boxProduct_split s B k a b hab,mul_assoc]
  · exact boundedOne_mul_of_disjoint hsep hψ
      (boxLeftProduct_primeSupported s B a b) hψb
      (boxLeftProduct_boundedOne s B a b hdisj)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
open LiLiuPrereqWFBoxAllocation
variable {ι : Type*}
def CubicPrefixBound (upper:Bool) (b:ι → ℝ) (D:ℝ) (input:List ι):Prop :=
  ∀ (i:ℕ) (hi:i < input.length),
    i % 2 = (if upper then 0 else 1) →
      ((input.take i).map b).prod * b input[i] ^ 3 < D
def Admissible (upper:Bool) (b:ι → ℝ) (D:ℝ) (input:List ι):Prop :=
  (∀ a ∈ input,1 ≤ b a) ∧
  (∀ (i j:ℕ) (hi:i < input.length) (hj:j < input.length),i ≤ j → b input[j] ≤ b input[i]) ∧
  (∀ (h:0 < input.length),b input[0] < Real.sqrt D) ∧
  (CubicPrefixBound upper b D input)
section
variable {up : Bool} {buf : ι → ℝ} {d₀ : ℝ} {inp : List ι}
theorem Admissible.one_le (h:Admissible up buf d₀ inp) :
    ∀ a ∈ inp,1 ≤ buf a:=h.1
theorem Admissible.decreasing (h:Admissible up buf d₀ inp) :
    ∀ (i j:ℕ) (hi:i < inp.length) (hj:j < inp.length),i ≤ j → buf inp[j] ≤ buf inp[i]:=h.2.1
theorem Admissible.head_lt_sqrt (h:Admissible up buf d₀ inp) :
    ∀ (h:0 < inp.length),buf inp[0] < Real.sqrt d₀:=h.2.2.1
theorem Admissible.cubic (h:Admissible up buf d₀ inp) :
    CubicPrefixBound up buf d₀ inp:=h.2.2.2
end
variable {upper : Bool} {b : ι → ℝ} {D : ℝ} {input : List ι}
theorem head_lt_sqrt_iff_sq_lt (hone : ∀ a ∈ input,1 ≤ b a)
    (h:0 < input.length) :
    b input[0] < Real.sqrt D ↔ b input[0] ^ 2 < D :=
  Real.lt_sqrt (le_trans (by norm_num) (hone _ (List.getElem_mem h)))
theorem Admissible.head_sq_lt (h:Admissible upper b D input)
    (hinput:0 < input.length):b input[0] ^ 2 < D :=
  (head_lt_sqrt_iff_sq_lt h.one_le hinput).mp (h.head_lt_sqrt hinput)
theorem Admissible.prefix_prod_nonneg (h:Admissible upper b D input) (i:ℕ) :
    0 ≤ ((input.take i).map b).prod:=by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
  exact le_trans (by norm_num) (h.one_le a (List.mem_of_mem_take ha))
theorem Admissible.prefix_square_lt (h:Admissible upper b D input)
    (i:ℕ) (hi:i < input.length) :
    ((input.take i).map b).prod * b input[i] ^ 2 < D:=by
  by_cases hpar:i % 2 = (if upper then 0 else 1)
  · have hone:=h.one_le _ (List.getElem_mem hi)
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hone (by omega))
        (h.prefix_prod_nonneg i))
      (h.cubic i hi hpar)
  · cases i with
    | zero => simpa using h.head_sq_lt hi
    | succ j =>
        have hj:j < input.length:=by omega
        have hprev:j % 2 = (if upper then 0 else 1):=by
          cases upper <;> simp_all <;> omega
        have hcur0:0 ≤ b input[j + 1] :=
          le_trans (by norm_num) (h.one_le _ (List.getElem_mem hi))
        have hprev0:0 ≤ b input[j] :=
          le_trans (by norm_num) (h.one_le _ (List.getElem_mem hj))
        have hsq:b input[j + 1] ^ 2 ≤ b input[j] ^ 2 :=
          (sq_le_sq₀ hcur0 hprev0).mpr (h.decreasing j (j + 1) hj hi (by omega))
        calc
          ((input.take (j + 1)).map b).prod * b input[j + 1] ^ 2 =
              (((input.take j).map b).prod * b input[j]) * b input[j + 1] ^ 2:=by
            rw [List.take_succ_eq_append_getElem hj]
            simp only [List.map_append,List.map_singleton,List.prod_append,
              List.prod_singleton]
          _ ≤ (((input.take j).map b).prod * b input[j]) * b input[j] ^ 2 :=
            mul_le_mul_of_nonneg_left hsq
              (mul_nonneg (h.prefix_prod_nonneg j) hprev0)
          _ = ((input.take j).map b).prod * b input[j] ^ 3:=by ring
          _ < D:=h.cubic j hj hprev
theorem Admissible.prefixSquareBound (h:Admissible upper b D input) :
    PrefixSquareBound b D input :=
  fun i hi => (h.prefix_square_lt i hi).le
end MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset LiLiuPrereqWFBoxAllocation
theorem supportedAt_prod {ι:Type*} [DecidableEq ι] (s:Finset ι)
    (f:ι → ArithmeticFunction ℝ) (U:ι → ℝ)
    (hf : ∀ i ∈ s,SupportedAt (f i) (U i)) (hU : ∀ i ∈ s,0 ≤ U i) :
    SupportedAt (∏ i ∈ s,f i) (∏ i ∈ s,U i):=by
  induction s using Finset.induction_on with
  | empty => simpa using supportedAt_one
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact supportedAt_mul (hf i (Finset.mem_insert_self i s))
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hU j (Finset.mem_insert_of_mem hj)))
        (hU i (Finset.mem_insert_self i s))
theorem boxProduct_supportedAt {ι:Type*} [DecidableEq ι] (s:Finset ι)
    (B:ι → Finset ℕ) (k:ι → ℕ) (U:ι → ℝ)
    (hU : ∀ i ∈ s,0 ≤ U i)
    (hB : ∀ i ∈ s, ∀ p ∈ B i,p.Prime → (p:ℝ) ≤ U i) :
    SupportedAt (boxProduct s B k) (∏ i ∈ s,U i ^ k i) :=
  supportedAt_prod s _ _ (fun i hi => boxWeight_supportedAt (B i) (hU i hi) (hB i hi) _)
    (fun i hi => pow_nonneg (hU i hi) _)
theorem boxLeftProduct_supportedAt {ι:Type*} [DecidableEq ι] (s:Finset ι)
    (B:ι → Finset ℕ) (a b:ι → ℕ) (U:ι → ℝ)
    (hU : ∀ i ∈ s,0 ≤ U i)
    (hB : ∀ i ∈ s, ∀ p ∈ B i,p.Prime → (p:ℝ) ≤ U i) :
    SupportedAt (boxLeftProduct s B a b) (∏ i ∈ s,U i ^ a i) :=
  supportedAt_prod s _ _
    (fun i hi => supportedAt_smul _
      (boxWeight_supportedAt (B i) (hU i hi) (hB i hi) _))
    (fun i hi => pow_nonneg (hU i hi) _)
theorem prod_pow_list_count_of_subset {ι:Type*} [DecidableEq ι]
    (s:Finset ι) (l:List ι) (U:ι → ℝ) (hl:l.toFinset ⊆ s) :
    (∏ i ∈ s,U i ^ l.count i) = (l.map U).prod:=by
  rw [Finset.prod_list_map_count]
  symm
  apply Finset.prod_subset hl
  intro i _ hi
  have hni:i ∉ l:=fun h => hi (List.mem_toFinset.mpr h)
  simp [List.count_eq_zero.mpr hni]
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset LiLiuPrereqWFBoxAllocation
open LiLiuPrereqWFAdmissibility
theorem prefixSquareBound_rpow {ι:Type*} (input:List ι) (b:ι → ℝ)
    {D t:ℝ} (hb : ∀ i ∈ input,0 ≤ b i) (ht:0 ≤ t)
    (hprefix:PrefixSquareBound b D input) :
    PrefixSquareBound (fun i => b i ^ t) (D ^ t) input:=by
  intro i hi
  have hbi:=hb _ (List.getElem_mem hi)
  have hp:0 ≤ ((input.take i).map b).prod:=by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact hb j (List.mem_of_mem_take hj)
  have hpow:(b input[i] ^ t) ^ 2 = (b input[i] ^ 2) ^ t:=by
    rw [← Real.rpow_natCast (b input[i] ^ t) 2, ← Real.rpow_mul hbi,
      mul_comm t,Real.rpow_natCast_mul hbi]
  change ((input.take i).map (fun j => b j ^ t)).prod *
    (b input[i] ^ t) ^ 2 ≤ D ^ t
  rw [Real.list_prod_map_rpow' _ b (fun j hj => hb j (List.mem_of_mem_take hj)),hpow,
    ← Real.mul_rpow hp (sq_nonneg _)]
  exact Real.rpow_le_rpow (mul_nonneg hp (sq_nonneg _)) (hprefix i hi) ht
theorem admissible_dilated_prefix {ι:Type*} {upper:Bool} {input:List ι}
    {b:ι → ℝ} {D θ:ℝ} (h:Admissible upper b D input) (hθ:0 ≤ θ) :
    PrefixSquareBound (fun i => b i ^ (1 + θ)) (D ^ (1 + θ)) input :=
  prefixSquareBound_rpow input b (fun i hi => (h.one_le i hi).trans' zero_le_one)
    (by linarith) h.prefixSquareBound
theorem small_level_le_large_factor {S T A B:ℝ}
    (hS:1 ≤ S) (hST:S ≤ T) (hA:1 ≤ A) (hBA:B ≤ A)
    (hsplit:A * B = S * T):S ≤ A:=by
  by_contra h
  have hAS:A < S:=lt_of_not_ge h
  have hAA:A * B ≤ A * A :=
    mul_le_mul_of_nonneg_left hBA (le_trans zero_le_one hA)
  have hSS:S * S ≤ S * T :=
    mul_le_mul_of_nonneg_left hST (le_trans zero_le_one hS)
  nlinarith
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset LiLiuPrereqWFAdmissibility
noncomputable def geometricLower (D ε θ:ℝ) (j:ℕ):ℝ :=
  D ^ (ε ^ 2 * (1 + θ) ^ j)
theorem geometricLower_one_le {D ε θ:ℝ} (hD:1 ≤ D) (hθ:0 ≤ θ) (j:ℕ) :
    1 ≤ geometricLower D ε θ j :=
  Real.one_le_rpow hD (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) _))
theorem geometricLower_monotone {D ε θ:ℝ} (hD:1 ≤ D) (hθ:0 ≤ θ) :
    Monotone (geometricLower D ε θ):=by
  intro i j hij
  exact Real.rpow_le_rpow_of_exponent_le hD
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hij) (sq_nonneg ε))
theorem geometricLower_succ {D ε θ:ℝ} (hD:0 ≤ D) (j:ℕ) :
    geometricLower D ε θ (j + 1) = geometricLower D ε θ j ^ (1 + θ):=by
  unfold geometricLower
  rw [← Real.rpow_mul hD,pow_succ (1 + θ) j,mul_assoc]
noncomputable def geometricPrimeBox (P:Finset ℕ) (D ε θ:ℝ) (j:ℕ):Finset ℕ :=
  P.filter (fun p => p.Prime ∧ geometricLower D ε θ j ≤ (p:ℝ) ∧
    (p:ℝ) < geometricLower D ε θ (j + 1))
@[simp]
theorem mem_geometricPrimeBox (P:Finset ℕ) (D ε θ:ℝ) (j p:ℕ) :
    p ∈ geometricPrimeBox P D ε θ j ↔ p ∈ P ∧ p.Prime ∧
      geometricLower D ε θ j ≤ (p:ℝ) ∧
      (p:ℝ) < geometricLower D ε θ (j + 1):=by
  classical
  simp only [geometricPrimeBox,Finset.mem_filter]
theorem geometricPrimeBox_upper (P:Finset ℕ) {D ε θ:ℝ} (hD:0 ≤ D)
    (j p:ℕ) (hp:p ∈ geometricPrimeBox P D ε θ j) :
    (p:ℝ) < geometricLower D ε θ j ^ (1 + θ):=by
  rw [← geometricLower_succ hD]
  exact (mem_geometricPrimeBox _ _ _ _ _ _).mp hp |>.2.2.2
theorem geometricPrimeBox_disjoint (P:Finset ℕ) {D ε θ:ℝ}
    (hD:1 ≤ D) (hθ:0 ≤ θ) {i j:ℕ} (hij:i ≠ j) :
    Disjoint (geometricPrimeBox P D ε θ i) (geometricPrimeBox P D ε θ j):=by
  apply Finset.disjoint_left.mpr
  intro p hpi hpj
  obtain ⟨_, _, hil,hiu⟩:=(mem_geometricPrimeBox _ _ _ _ _ _).mp hpi
  obtain ⟨_, _, hjl,hju⟩:=(mem_geometricPrimeBox _ _ _ _ _ _).mp hpj
  rcases lt_or_gt_of_ne hij with h | h
  · have hm:=geometricLower_monotone (ε:=ε) hD hθ (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hm.trans hjl)) hiu
  · have hm:=geometricLower_monotone (ε:=ε) hD hθ (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hm.trans hil)) hju
noncomputable def geometricSmallPrimes (P:Finset ℕ) (D ε:ℝ):Finset ℕ :=
  P.filter (fun p => p.Prime ∧ (p:ℝ) < D ^ (ε ^ 2))
theorem geometricSmallPrimes_disjoint (P:Finset ℕ) {D ε θ:ℝ}
    (hD:1 ≤ D) (hθ:0 ≤ θ) (s:Finset ℕ) :
    Disjoint (geometricSmallPrimes P D ε) (s.biUnion (geometricPrimeBox P D ε θ)):=by
  classical
  simp only [Finset.disjoint_biUnion_right]
  intro j _
  apply Finset.disjoint_left.mpr
  intro p hp hpb
  have hsmall:(p:ℝ) < D ^ (ε ^ 2):=(Finset.mem_filter.mp hp).2.2
  have hlarge:=((mem_geometricPrimeBox _ _ _ _ _ _).mp hpb).2.2.1
  have hzero:=geometricLower_monotone (ε:=ε) hD hθ (Nat.zero_le j)
  have hbase:D ^ (ε ^ 2) ≤ geometricLower D ε θ j:=by
    simpa only [geometricLower,pow_zero,mul_one] using hzero
  exact (not_lt_of_ge (hbase.trans hlarge)) hsmall
noncomputable def geometricBoxTerm (P:Finset ℕ) (D ε θ:ℝ)
    (input:List ℕ) (ψ:ArithmeticFunction ℝ):ArithmeticFunction ℝ :=
  ψ * boxProduct input.toFinset (geometricPrimeBox P D ε θ) input.count
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset LiLiuPrereqWFAdmissibility
open scoped Classical
def LowerAdmissibleSet (L:ℝ) (s:Finset ℕ):Prop :=
  ∀ p ∈ s,Even ((s.filter (fun q => p ≤ q)).card) →
    (((s.filter (fun q => p ≤ q)).prod id:ℕ):ℝ) * (p:ℝ) ^ 2 < L
noncomputable def lowerWeight (M:ℕ) (L:ℝ):ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ M.divisors ∧ (n:ℝ) < L ∧
      LowerAdmissibleSet L n.primeFactors then (-1:ℝ) ^ n.primeFactors.card else 0,
    by simp⟩
@[simp]
theorem lowerWeight_apply (M n:ℕ) (L:ℝ) :
    lowerWeight M L n =
      if n ∈ M.divisors ∧ (n:ℝ) < L ∧ LowerAdmissibleSet L n.primeFactors
      then (-1:ℝ) ^ n.primeFactors.card else 0:=rfl
theorem lowerWeight_active {M n:ℕ} {L:ℝ} (h:lowerWeight M L n ≠ 0) :
    n ∈ M.divisors ∧ (n:ℝ) < L ∧ LowerAdmissibleSet L n.primeFactors:=by
  by_contra hn
  rw [lowerWeight_apply,if_neg hn] at h
  exact h rfl
theorem lowerWeight_boundedOne (M:ℕ) (L:ℝ):BoundedOne (lowerWeight M L):=by
  intro n
  rw [lowerWeight_apply]
  split <;> simp
theorem lowerWeight_lt_level {M n:ℕ} {L:ℝ} (h:lowerWeight M L n ≠ 0) :
    (n:ℝ) < L :=
  (lowerWeight_active h).2.1
theorem lowerWeight_supportedAt (M:ℕ) (L:ℝ) :
    SupportedAt (lowerWeight M L) L :=
  fun _ hn => (lowerWeight_lt_level hn).le
theorem lowerWeight_dvd {M n:ℕ} {L:ℝ} (h:lowerWeight M L n ≠ 0):n ∣ M :=
  (Nat.mem_divisors.mp (lowerWeight_active h).1).1
theorem lowerWeight_primeSupported (B:Finset ℕ) (L:ℝ)
    (hB : ∀ p ∈ B,p.Prime) :
    PrimeSupported B (lowerWeight (B.prod id) L):=by
  intro n hn
  have hprod:B.prod id ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hB p hp).ne_zero)
  have hsub:=Nat.primeFactors_mono (lowerWeight_dvd hn) hprod
  simpa only [id_eq,Nat.primeFactors_prod hB] using hsub
noncomputable def lowerSmallWeight (P:Finset ℕ) (D ε:ℝ):ArithmeticFunction ℝ :=
  lowerWeight ((geometricSmallPrimes P D ε).prod id) (D ^ ε)
theorem smallPrimes_prime (P:Finset ℕ) (D ε:ℝ) :
    ∀ p ∈ geometricSmallPrimes P D ε,p.Prime :=
  fun _ hp => (Finset.mem_filter.mp hp).2.1
theorem lowerSmallWeight_boundedOne (P:Finset ℕ) (D ε:ℝ) :
    BoundedOne (lowerSmallWeight P D ε) :=
  lowerWeight_boundedOne _ _
theorem lowerSmallWeight_primeSupported (P:Finset ℕ) (D ε:ℝ) :
    PrimeSupported (geometricSmallPrimes P D ε) (lowerSmallWeight P D ε) :=
  lowerWeight_primeSupported _ _ (smallPrimes_prime P D ε)
theorem lowerSmallWeight_supportedAt (P:Finset ℕ) (D ε:ℝ) :
    SupportedAt (lowerSmallWeight P D ε) (D ^ ε) :=
  lowerWeight_supportedAt _ _
def UpperAdmissibleSet (L:ℝ) (s:Finset ℕ):Prop :=
  ∀ p ∈ s, ¬Even ((s.filter (fun q => p ≤ q)).card) →
    (((s.filter (fun q => p ≤ q)).prod id:ℕ):ℝ) * (p:ℝ) ^ 2 < L
noncomputable def upperWeight (M:ℕ) (L:ℝ):ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ M.divisors ∧ (n:ℝ) < L ∧
      UpperAdmissibleSet L n.primeFactors then (-1:ℝ) ^ n.primeFactors.card else 0,
    by simp⟩
@[simp]
theorem upperWeight_apply (M n:ℕ) (L:ℝ) :
    upperWeight M L n =
      if n ∈ M.divisors ∧ (n:ℝ) < L ∧ UpperAdmissibleSet L n.primeFactors
      then (-1:ℝ) ^ n.primeFactors.card else 0:=rfl
theorem upperWeight_active {M n:ℕ} {L:ℝ} (h:upperWeight M L n ≠ 0) :
    n ∈ M.divisors ∧ (n:ℝ) < L ∧ UpperAdmissibleSet L n.primeFactors:=by
  by_contra hn
  rw [upperWeight_apply,if_neg hn] at h
  exact h rfl
theorem upperWeight_boundedOne (M:ℕ) (L:ℝ):BoundedOne (upperWeight M L):=by
  intro n
  rw [upperWeight_apply]
  split <;> simp
theorem upperWeight_lt_level {M n:ℕ} {L:ℝ} (h:upperWeight M L n ≠ 0) :
    (n:ℝ) < L :=
  (upperWeight_active h).2.1
theorem upperWeight_supportedAt (M:ℕ) (L:ℝ) :
    SupportedAt (upperWeight M L) L :=
  fun _ hn => (upperWeight_lt_level hn).le
theorem upperWeight_dvd {M n:ℕ} {L:ℝ} (h:upperWeight M L n ≠ 0):n ∣ M :=
  (Nat.mem_divisors.mp (upperWeight_active h).1).1
theorem upperWeight_primeSupported (B:Finset ℕ) (L:ℝ)
    (hB : ∀ p ∈ B,p.Prime) :
    PrimeSupported B (upperWeight (B.prod id) L):=by
  intro n hn
  have hprod:B.prod id ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hB p hp).ne_zero)
  have hsub:=Nat.primeFactors_mono (upperWeight_dvd hn) hprod
  simpa only [id_eq,Nat.primeFactors_prod hB] using hsub
noncomputable def upperSmallWeight (P:Finset ℕ) (D ε:ℝ):ArithmeticFunction ℝ :=
  upperWeight ((geometricSmallPrimes P D ε).prod id) (D ^ ε)
theorem upperSmallWeight_boundedOne (P:Finset ℕ) (D ε:ℝ) :
    BoundedOne (upperSmallWeight P D ε) :=
  upperWeight_boundedOne _ _
theorem upperSmallWeight_primeSupported (P:Finset ℕ) (D ε:ℝ) :
    PrimeSupported (geometricSmallPrimes P D ε) (upperSmallWeight P D ε) :=
  upperWeight_primeSupported _ _ (smallPrimes_prime P D ε)
theorem upperSmallWeight_supportedAt (P:Finset ℕ) (D ε:ℝ) :
    SupportedAt (upperSmallWeight P D ε) (D ^ ε) :=
  upperWeight_supportedAt _ _
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset LiLiuPrereqWFAdmissibility
open scoped Classical
noncomputable def boxProfile (label:ℕ → ℕ) (S:Finset ℕ):List ℕ :=
  (S.val.map label).sort (· ≥ ·)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction LiLiuPrereqWFAdmissibility
open scoped Classical
def LooseSign (upper:Bool) (r:ℕ):Prop :=
  if upper then Even r else ¬ Even r
def SignedTagAccepted (upper:Bool) (b c:ℕ → ℝ) (D:ℝ) (t:List ℕ):Prop :=
  Admissible upper b D t ∧
    if LooseSign upper t.length then (t.map b).prod < D
    else t.Nodup ∧ (t.map c).prod < D ∧ CubicPrefixBound upper c D t
noncomputable def signedTags (upper:Bool) (P:Finset ℕ) (D ε:ℝ)
    (label:ℕ → ℕ):Finset (List ℕ) :=
  (((P \ geometricSmallPrimes P D ε).powerset).image (boxProfile label)).filter
    (SignedTagAccepted upper (geometricLower D ε (ε ^ 9))
      (fun j => geometricLower D ε (ε ^ 9) (j + 1)) D)
noncomputable def signedSmallWeight (upper:Bool) (P:Finset ℕ) (D ε:ℝ)
    (r:ℕ):ArithmeticFunction ℝ :=
  if LooseSign upper r then SmallRosser.upperSmallWeight P D ε
  else SmallRosser.lowerSmallWeight P D ε
noncomputable def signedFamilyTerm (upper:Bool) (P:Finset ℕ) (D ε:ℝ)
    (t:List ℕ):ArithmeticFunction ℝ :=
  (-1:ℝ) ^ t.length •
    geometricBoxTerm P D ε (ε ^ 9) t (signedSmallWeight upper P D ε t.length)
theorem signedSmallWeight_primeSupported (upper:Bool) (P:Finset ℕ) (D ε:ℝ)
    (r:ℕ) :
    PrimeSupported (geometricSmallPrimes P D ε) (signedSmallWeight upper P D ε r):=by
  unfold signedSmallWeight
  split
  · exact SmallRosser.upperSmallWeight_primeSupported P D ε
  · exact SmallRosser.lowerSmallWeight_primeSupported P D ε
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
noncomputable def geometricSieveLabel (D ε:ℝ) (p:ℕ):ℕ :=
  if h : ∃ j:ℕ,(p:ℝ) < geometricLower D ε (ε ^ 9) (j + 1)
  then Nat.find h else 0
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
noncomputable def externalInternalLevel (Q ε:ℝ):ℝ :=
  Q ^ (1 + ε + ε ^ 9)⁻¹
theorem external_dilation_bounds {ε:ℝ} (hε:0 < ε) (hεsmall:ε < 1 / 8) :
    1 < 1 + ε + ε ^ 9 ∧ 1 + ε + ε ^ 9 ≤ 1 + 2 * ε ∧
      1 + ε + ε ^ 9 < 3 / 2:=by
  have hp:ε ^ 9 ≤ ε:=by
    have h8:ε ^ 8 ≤ 1:=pow_le_one₀ hε.le (by linarith)
    calc
      ε ^ 9 = ε ^ 8 * ε:=by ring
      _ ≤ 1 * ε:=mul_le_mul_of_nonneg_right h8 hε.le
      _ = ε:=one_mul _
  have hp0:0 ≤ ε ^ 9:=pow_nonneg hε.le _
  constructor
  · linarith
  constructor <;> linarith
theorem externalInternalLevel_level {Q ε:ℝ} (hQ:0 ≤ Q)
    (hε:0 < ε) (hεsmall:ε < 1 / 8) :
    externalInternalLevel Q ε ^ (1 + ε + ε ^ 9) = Q:=by
  have hc:1 + ε + ε ^ 9 ≠ 0:=by
    linarith [(external_dilation_bounds hε hεsmall).1]
  rw [externalInternalLevel, ← Real.rpow_mul hQ,inv_mul_cancel₀ hc,Real.rpow_one]
theorem externalInternalLevel_ge_threshold {D₀ Q ε:ℝ} (hD₀:0 ≤ D₀)
    (hε:0 < ε) (hεsmall:ε < 1 / 8)
    (hQ:D₀ ^ (1 + ε + ε ^ 9) ≤ Q) :
    D₀ ≤ externalInternalLevel Q ε:=by
  have hc:0 < 1 + ε + ε ^ 9:=by
    linarith [(external_dilation_bounds hε hεsmall).1]
  have hp:=Real.rpow_le_rpow (Real.rpow_nonneg hD₀ _) hQ (inv_nonneg.mpr hc.le)
  rw [← Real.rpow_mul hD₀,mul_inv_cancel₀ hc.ne',Real.rpow_one] at hp
  exact hp
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction SmallRosser
open scoped Classical
noncomputable def externalEdgePrimes (P:Finset ℕ) (D:ℝ):Finset ℕ :=
  P.filter (fun p => (p:ℝ) < Real.sqrt D)
noncomputable def externalTags (upper:Bool) (P:Finset ℕ) (D ε z:ℝ) :
    Finset (List ℕ) :=
  if z ≤ Real.sqrt D then signedTags upper P D ε (geometricSieveLabel D ε)
  else if upper then
    signedTags true (externalEdgePrimes P D) D ε (geometricSieveLabel D ε)
  else {[]}
noncomputable def externalTerm (upper:Bool) (P:Finset ℕ) (D ε z:ℝ)
    (t:List ℕ):ArithmeticFunction ℝ :=
  if z ≤ Real.sqrt D then signedFamilyTerm upper P D ε t
  else if upper then signedFamilyTerm true (externalEdgePrimes P D) D ε t else 0
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace TwinH2.PrimeConditions
private theorem totient_square_bounds (n:ℕ) :
    (n % 2 = 1 → n ≤ n.totient ^ 2) ∧ n ≤ 2 * n.totient ^ 2:=by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.totient_prime_pow_succ hp]
      have hp1:1 ≤ p ^ k:=Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
      have hpk:p ^ k ≤ (p ^ k) ^ 2:=by nlinarith
      by_cases hp2:p = 2
      · subst p
        constructor
        · intro hodd
          simp [pow_succ,Nat.mul_mod] at hodd
        · simp only [Nat.reduceSub,mul_one,pow_succ]
          nlinarith
      · have hp3:3 ≤ p:=by have:=hp.two_le; omega
        have hsub:p - 1 + 1 = p:=Nat.sub_add_cancel (by omega)
        have hbase:p ≤ (p - 1) ^ 2:=by nlinarith
        have hprod:=Nat.mul_le_mul hpk hbase
        have hbound:p ^ (k + 1) ≤ (p ^ k * (p - 1)) ^ 2:=by
          rw [pow_succ]
          nlinarith [hprod]
        exact ⟨fun _ => hbound,by omega⟩
  | coprime m n hm hn hmn ihm ihn =>
    rw [Nat.totient_mul hmn]
    have hoddm (ho:(m * n) % 2 = 1):m % 2 = 1:=by
      have hlt:=Nat.mod_lt m (by omega:0 < 2)
      by_contra h
      have hz:m % 2 = 0:=by omega
      simp [Nat.mul_mod,hz] at ho
    have hoddn (ho:(m * n) % 2 = 1):n % 2 = 1:=by
      have hlt:=Nat.mod_lt n (by omega:0 < 2)
      by_contra h
      have hz:n % 2 = 0:=by omega
      simp [Nat.mul_mod,hz] at ho
    constructor
    · intro ho
      have hprod:=Nat.mul_le_mul (ihm.1 (hoddm ho)) (ihn.1 (hoddn ho))
      simpa [mul_pow] using hprod
    · by_cases hm0:m % 2 = 0
      · have hn1:n % 2 = 1:=by
          have hlt:=Nat.mod_lt n (by omega:0 < 2)
          by_contra h
          have hn0:n % 2 = 0:=by omega
          exact Nat.not_coprime_of_dvd_of_dvd (by omega:1 < 2)
            (Nat.dvd_of_mod_eq_zero hm0) (Nat.dvd_of_mod_eq_zero hn0) hmn
        have hprod:=Nat.mul_le_mul ihm.2 (ihn.1 hn1)
        nlinarith [hprod]
      · have hm1:m % 2 = 1:=by
          have:=Nat.mod_lt m (by omega:0 < 2)
          omega
        have hprod:=Nat.mul_le_mul (ihm.1 hm1) ihn.2
        nlinarith [hprod]
theorem le_two_totient_sq (n:ℕ):n ≤ 2 * n.totient ^ 2 :=
  (totient_square_bounds n).2
theorem reciprocal_totient_le_two_div_sqrt {q:ℕ} (hq:0 < q) :
    (1:ℝ) / q.totient ≤ 2 / Real.sqrt q:=by
  have hφ:(0:ℝ) < q.totient:=by exact_mod_cast Nat.totient_pos.mpr hq
  have hqR:(0:ℝ) < q:=by exact_mod_cast hq
  have hs:0 < Real.sqrt q:=Real.sqrt_pos.2 hqR
  have hbound:(q:ℝ) ≤ 2 * (q.totient:ℝ) ^ 2:=by
    exact_mod_cast le_two_totient_sq q
  have hsquare:=Real.sq_sqrt hqR.le
  have hroot:Real.sqrt q ≤ 2 * (q.totient:ℝ):=by nlinarith
  exact (div_le_div_iff₀ hφ hs).2 (by simpa using hroot)
end TwinH2.PrimeConditions
end
/- PrimeNumberTheoremAnd.Defs -/
section
section
open ArithmeticFunction hiding log
open _root_.Nat hiding log
open Finset Topology
open BigOperators Filter Real Classical Asymptotics
open MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.Omega Chebyshev
open Classical in
noncomputable def pi (x:ℝ):ℝ :=
  Nat.primeCounting ⌊x⌋₊
end
end
section
section
noncomputable def Real.primeCountingZMod (x:ℝ) (q:ℕ) (a:ZMod q):ℕ :=
  {p:ℕ | p.Prime ∧ (p:ZMod q) = a ∧ p ≤ x}.ncard
namespace BombieriVinogradov
noncomputable def primeCounting (x:ℝ):ℝ :=
  pi x
end BombieriVinogradov
end
end
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
noncomputable def psiGlobal (x:Nat):Real :=
  Finset.sum (Finset.Icc 1 x) ArithmeticFunction.vonMangoldt
noncomputable def psiProgression (x N:Nat) (a:ZMod N):Real :=
  Finset.sum (Finset.Icc 1 x)
    (fun n => if a = (n:ZMod N) then ArithmeticFunction.vonMangoldt n else 0)
end BombieriVinogradov.WeightedBombieriVinogradov
end
section
namespace BombieriVinogradov.PrimeCountingConversion
noncomputable def thetaGlobalNat (N:Nat):Real :=
  Finset.sum (Finset.Icc 1 N) (fun n => if n.Prime then Real.log (n:Real) else 0)
noncomputable def thetaProgressionNat (N q:Nat) (a:ZMod q):Real :=
  Finset.sum (Finset.Icc 1 N)
    (fun n:Nat => if And n.Prime ((n:ZMod q) = a) then Real.log (n:Real) else 0)
def primeProgressionNat (N q:Nat) (a:ZMod q):Nat :=
  ((Finset.Icc 1 N).filter (fun n:Nat => And n.Prime ((n:ZMod q) = a))).card
def primeGlobalNat (N:Nat):Nat :=
  ((Finset.Icc 1 N).filter Nat.Prime).card
noncomputable def centeredPsiCoefficient (n q:Nat) (a:ZMod q):Real :=
  (if a = (n:ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
    ArithmeticFunction.vonMangoldt n / (q.totient:Real)
noncomputable def centeredThetaCoefficient (n q:Nat) (a:ZMod q):Real :=
  (if And n.Prime ((n:ZMod q) = a) then Real.log (n:Real) else 0) -
    (if n.Prime then Real.log (n:Real) else 0) / (q.totient:Real)
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem primeGlobalNat_eq_primeCounting (N:Nat) :
    primeGlobalNat N = N.primeCounting:=by
  unfold primeGlobalNat
  calc
    ((Finset.Icc 1 N).filter Nat.Prime).card = N.primesLE.card :=
      congrArg Finset.card (Nat.primesLE_eq_filter_Icc_one N).symm
    _ = N.primeCounting:=Nat.primesLE_card_eq_primeCounting N
theorem primeProgressionNat_eq_primeCountingZMod {x:Real} (hx:0 <= x)
    (q:Nat) (a:ZMod q) :
    primeProgressionNat (Nat.floor x) q a = Real.primeCountingZMod x q a:=by
  let S:Set Nat:={n | And n.Prime (And ((n:ZMod q) = a) ((n:Real) <= x))}
  have hSubset:S <= Set.Iic (Nat.floor x):=by
    intro n hn
    exact Nat.le_floor hn.2.2
  have hFinite:S.Finite:=(Set.finite_Iic (Nat.floor x)).subset hSubset
  have hSet:{n:Nat | And n.Prime
      (And ((n:ZMod q) = a) ((n:Real) <= x))} = S:=by rfl
  unfold Real.primeCountingZMod
  rw [hSet,Set.ncard_eq_toFinset_card S hFinite]
  unfold primeProgressionNat
  apply congrArg Finset.card
  ext n
  rw [hFinite.mem_toFinset]
  apply Iff.intro
  case mp =>
    intro hn
    have hData:=Finset.mem_filter.mp hn
    have hRange:=Finset.mem_Icc.mp hData.1
    have hnCast:(n:Real) <= (Nat.floor x:Real):=Nat.cast_le.mpr hRange.2
    exact And.intro hData.2.1
      (And.intro hData.2.2 (hnCast.trans (Nat.floor_le hx)))
  case mpr =>
    intro hn
    have hUpper:n <= Nat.floor x:=Nat.le_floor hn.2.2
    exact Finset.mem_filter.mpr
      (And.intro (Finset.mem_Icc.mpr (And.intro hn.1.one_le hUpper))
        (And.intro hn.1 hn.2.1))
end BombieriVinogradov.PrimeCountingConversion
end
section
section
open Finset _root_.Nat Real
def BombieriVinogradov:Prop :=
  ∀ theta < (1 / 2:ℝ), ∀ A ≥ (1:ℝ), ∃ c > (0:ℝ), ∀ x ≥ (3:ℝ),
    ∑ q ∈ Icc (1:ℕ) ⌊x ^ theta⌋₊,
      ⨆ a:(ZMod q)ˣ,
        |((Real.primeCountingZMod x q a:ℝ) - pi x / q.totient:ℝ)| ≤
          c * x / x.log ^ A
namespace BombieriVinogradov
noncomputable def primeDiscrepancy (x:Real) (q:Nat) (a:(ZMod q)ˣ):Real :=
  |(Real.primeCountingZMod x q a:Real) - primeCounting x / q.totient|
noncomputable def maxPrimeDiscrepancy (x:Real) (q:Nat):Real :=
  ⨆ a:(ZMod q)ˣ,primeDiscrepancy x q a
noncomputable def averagePrimeDiscrepancy (x theta:Real):Real :=
  ∑ q ∈ Icc (1:Nat) ⌊x ^ theta⌋₊, maxPrimeDiscrepancy x q
def Statement:Prop :=
  _root_.BombieriVinogradov
theorem statement_iff_average:Statement ↔
    ∀ theta < (1 / 2:Real), ∀ A ≥ (1:Real), ∃ c > (0:Real), ∀ x ≥ (3:Real),
      averagePrimeDiscrepancy x theta ≤ c * x / x.log ^ A:=by
  rfl
end BombieriVinogradov
end
end
section
open Filter Finset
open BombieriVinogradov.PrimeCountingConversion
namespace TwinH2.PrimeConditions
theorem primeProgressionNat_le_div_add_one (N q:ℕ) (a:ZMod q) :
    primeProgressionNat N q a ≤ N / q + 1:=by
  classical
  let S:=(Icc 1 N).filter (fun n:ℕ => n.Prime ∧ (n:ZMod q) = a)
  have hinj:Set.InjOn (fun n:ℕ => n / q) S:=by
    intro m hm n hn he
    have hcast:(m:ZMod q) = n :=
      (mem_filter.mp hm).2.2.trans (mem_filter.mp hn).2.2.symm
    have hmod:m % q = n % q:=by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val hcast
    change m / q = n / q at he
    calc
      m = m % q + q * (m / q):=(Nat.mod_add_div m q).symm
      _ = n % q + q * (n / q):=by rw [hmod,he]
      _ = n:=Nat.mod_add_div n q
  have himage:S.image (fun n => n / q) ⊆ range (N / q + 1):=by
    intro k hk
    obtain ⟨n,hn,rfl⟩:=mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
  calc
    primeProgressionNat N q a = S.card:=rfl
    _ = (S.image (fun n => n / q)).card:=(card_image_of_injOn hinj).symm
    _ ≤ (range (N / q + 1)).card:=card_le_card himage
    _ = _ := card_range _
theorem primeGlobalNat_le (N:ℕ):primeGlobalNat N ≤ N:=by
  unfold primeGlobalNat
  calc
    _ ≤ (Icc 1 N).card:=card_filter_le _ _
    _ = N:=by simp
theorem primeCounting_le {x:ℝ} (hx:0 ≤ x) :
    BombieriVinogradov.primeCounting x ≤ x:=by
  change (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x
  rw [← primeGlobalNat_eq_primeCounting]
  exact (Nat.cast_le.mpr (primeGlobalNat_le _)).trans (Nat.floor_le hx)
theorem primeCountingZMod_le {x:ℝ} (hx:0 ≤ x) {q:ℕ} (hq:0 < q)
    (a:ZMod q) :
    (Real.primeCountingZMod x q a:ℝ) ≤ x / q + 1:=by
  rw [← primeProgressionNat_eq_primeCountingZMod hx]
  have hn:=Nat.mul_le_mul_left q (primeProgressionNat_le_div_add_one ⌊x⌋₊ q a)
  have hd:=Nat.mul_div_le ⌊x⌋₊ q
  have hb:q * primeProgressionNat ⌊x⌋₊ q a ≤ ⌊x⌋₊ + q:=by
    nlinarith
  have hcast:(q:ℝ) * primeProgressionNat ⌊x⌋₊ q a ≤ x + q :=
    (by exact_mod_cast hb:(q:ℝ) * primeProgressionNat ⌊x⌋₊ q a ≤
      (⌊x⌋₊ : ℝ) + q).trans (add_le_add (Nat.floor_le hx) le_rfl)
  have hqR:(0:ℝ) < q:=by exact_mod_cast hq
  have hh:(primeProgressionNat ⌊x⌋₊ q a:ℝ) ≤ (x + (q:ℝ)) / q :=
    (le_div_iff₀ hqR).2 (by simpa [mul_comm] using hcast)
  calc
    _ ≤ (x + q) / q:=hh
    _ = x / q + 1:=by field_simp
theorem large_modulus_scalar {x:ℝ} (hx:1 ≤ x) {q:ℕ}
    (hq:0 < q) (hlarge:x ^ (1/3:ℝ) ≤ (q:ℝ)) :
    x / q + 1 + 2*x / Real.sqrt q ≤ 4 * x ^ (5/6:ℝ):=by
  have hx0:0 < x:=by linarith
  have hqR:(0:ℝ) < q:=by exact_mod_cast hq
  have hpow:0 < x ^ (1/6:ℝ):=Real.rpow_pos_of_pos hx0 _
  have hsix:x ^ (1/6:ℝ) ≤ x ^ (1/3:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hsqrt:x ^ (1/6:ℝ) ≤ Real.sqrt q:=by
    calc
      _ = Real.sqrt (x ^ (1/3:ℝ)):=by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
        norm_num
      _ ≤ Real.sqrt q:=Real.sqrt_le_sqrt hlarge
  have hdiv:x / x ^ (1/6:ℝ) = x ^ (5/6:ℝ):=by
    calc
      _ = x ^ (1:ℝ) / x ^ (1/6:ℝ):=by rw [Real.rpow_one]
      _ = x ^ ((1:ℝ) - 1/6):=(Real.rpow_sub hx0 _ _).symm
      _ = _ := by norm_num
  have hqbound:x / q ≤ x ^ (5/6:ℝ):=by
    rw [← hdiv]
    exact div_le_div_of_nonneg_left hx0.le hpow (hsix.trans hlarge)
  have hsbound:2 * x / Real.sqrt q ≤ 2 * x ^ (5/6:ℝ):=by
    calc
      _ ≤ 2 * x / x ^ (1/6:ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hpow hsqrt
      _ = _ := by rw [mul_div_assoc,hdiv]
  have hone:1 ≤ x ^ (5/6:ℝ):=Real.one_le_rpow hx (by norm_num)
  linarith
theorem log_rpow_le_rpow_eventually (A:ℝ) {δ:ℝ} (hδ:0 < δ) :
    ∀ᶠ x:ℝ in atTop,(Real.log x) ^ A ≤ x ^ δ:=by
  have h:=(isLittleO_log_rpow_rpow_atTop A hδ).bound (by norm_num:(0:ℝ)<1)
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with x hb hx
  simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) A),
    abs_of_nonneg (Real.rpow_nonneg (by linarith:0 ≤ x) δ),one_mul] using hb
end TwinH2.PrimeConditions
end
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2.PrimeConditions
noncomputable def classDefect (q r p:ℕ):ℝ :=
  (if p % q = r % q then 1 else 0) -
    (if p.Coprime q then 1 else 0) / (q.totient:ℝ)
theorem abs_classDefect_le_one {q:ℕ} (hq:0 < q) (r p:ℕ) :
    |classDefect q r p| ≤ 1:=by
  have hnat:1 ≤ q.totient:=Nat.totient_pos.mpr hq
  have hφ:(1:ℝ) ≤ (q.totient:ℝ):=by exact_mod_cast hnat
  have hpos:(0:ℝ) < (q.totient:ℝ):=by linarith
  have hlo:0 ≤ (1:ℝ) / (q.totient:ℝ):=by positivity
  have hhi:(1:ℝ) / (q.totient:ℝ) ≤ 1:=(div_le_iff₀ hpos).mpr (by linarith)
  unfold classDefect
  split_ifs <;> rw [abs_le] <;> constructor <;> (try simp only [zero_div]) <;> linarith
theorem prime_deletion_bound (s:Finset ℕ) (hs : ∀ p ∈ s,p.Prime) {d:ℕ}
    (hd:d ≠ 0) (f:ℕ → ℝ) (hf : ∀ p ∈ s, |f p| ≤ 1) :
    |(∑ p ∈ s.filter (fun p => p.Coprime d),f p) - ∑ p ∈ s,f p| ≤
      (d.primeFactors.card:ℝ):=by
  classical
  let bad:=s.filter (fun p => ¬p.Coprime d)
  have hsub:bad ⊆ d.primeFactors:=by
    intro p hp
    obtain ⟨hps,hnc⟩:=Finset.mem_filter.mp hp
    have hpprime:=hs p hps
    have hdvd:p ∣ d:=by
      by_contra hn
      exact hnc (hpprime.coprime_iff_not_dvd.mpr hn)
    exact Nat.mem_primeFactors.mpr ⟨hpprime,hdvd,hd⟩
  have hpart:=Finset.sum_filter_add_sum_filter_not s (fun p => p.Coprime d) f
  have he:(∑ p ∈ s.filter (fun p => p.Coprime d),f p) - ∑ p ∈ s,f p =
      -(∑ p ∈ bad,f p):=by
    rw [← hpart]
    dsimp only [bad]
    abel
  rw [he,abs_neg]
  calc
    _ ≤ ∑ p ∈ bad, |f p| := by simpa only [Real.norm_eq_abs] using (norm_sum_le bad f)
    _ ≤ ∑ _ ∈ bad,(1:ℝ):=Finset.sum_le_sum (fun p hp => hf p (Finset.mem_filter.mp hp).1)
    _ = (bad.card:ℝ):=by simp
    _ ≤ _ := by exact_mod_cast (Finset.card_le_card hsub)
theorem siegelWalfisz_auxiliary (s:Finset ℕ) (hs : ∀ p ∈ s,p.Prime)
    {q d:ℕ} (hq:0 < q) (hd:d ≠ 0) (r:ℕ) :
    |∑ p ∈ s.filter (fun p => p.Coprime d),classDefect q r p| ≤
      |∑ p ∈ s,classDefect q r p| + (d.primeFactors.card:ℝ):=by
  have h:=prime_deletion_bound s hs hd (classDefect q r)
    (fun p _ => abs_classDefect_le_one hq r p)
  let u := ∑ p ∈ s.filter (fun p => p.Coprime d),classDefect q r p
  let v := ∑ p ∈ s,classDefect q r p
  change |u - v| ≤ _ at h
  change |u| ≤ |v| + _
  calc
    |u| = |(u-v) + v| := by rw [sub_add_cancel]
    _ ≤ |u-v| + |v| := abs_add_le _ _
    _ ≤ _ := by linarith
end TwinH2.PrimeConditions
end
section
open Finset Real
open scoped BigOperators
namespace TwinH2.PrimeConditions
noncomputable def ordinaryDefect (s:Finset ℕ) (q r:ℕ):ℝ :=
  ((s.filter (fun p => p % q = r % q)).card:ℝ) - (s.card:ℝ) / q.totient
theorem short_prime_two_corrections (s:Finset ℕ) (hs : ∀ p ∈ s,p.Prime) {q d:ℕ}
    (hq:0 < q) (hd:d ≠ 0) (r:ℕ) :
    |∑ p ∈ s.filter (fun p => p.Coprime d),classDefect q r p| ≤ |ordinaryDefect s q r| +
      (q.primeFactors.card:ℝ) / q.totient + (d.primeFactors.card:ℝ):=by
  classical
  let G:ℝ:=((s.filter (fun p => p.Coprime q)).card:ℝ)
  have hφ:(0:ℝ) < (q.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr hq
  have hcount : |G - (s.card:ℝ)| ≤ (q.primeFactors.card:ℝ):=by
    simpa [G] using prime_deletion_bound s hs hq.ne' (fun _ => (1:ℝ)) (by simp)
  have hsum:(∑ p ∈ s,classDefect q r p) =
      ordinaryDefect s q r - (G - s.card) / q.totient:=by
    simp only [classDefect,Finset.sum_sub_distrib, ← Finset.sum_div,Finset.sum_boole,
      ordinaryDefect,G]
    ring
  have hsieve:=siegelWalfisz_auxiliary s hs hq hd r
  rw [hsum] at hsieve
  refine hsieve.trans (add_le_add ?_ le_rfl)
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_pos hφ]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hcount hφ.le)
end TwinH2.PrimeConditions
end
section
open Filter Finset
open scoped BigOperators
open BombieriVinogradov.PrimeCountingConversion
namespace TwinH2.PrimeConditions
noncomputable def endpointPrimes (x:ℝ):Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter Nat.Prime
noncomputable def shortPrimeInterval (u v:ℝ):Finset ℕ :=
  endpointPrimes v \ endpointPrimes u
noncomputable def centeredPrimeEndpoint (x:ℝ) (q r:ℕ):ℝ :=
  ∑ p ∈ endpointPrimes x,classDefect q r p
theorem endpointPrimes_prime {x:ℝ} {p:ℕ} (hp:p ∈ endpointPrimes x):p.Prime :=
  (mem_filter.mp hp).2
theorem endpointPrimes_mono {u v:ℝ} (huv:u ≤ v) :
    endpointPrimes u ⊆ endpointPrimes v:=by
  apply filter_subset_filter
  exact Icc_subset_Icc_right (Nat.floor_mono huv)
theorem mem_endpointPrimes {x:ℝ} (hx:0 ≤ x) (p:ℕ) :
    p ∈ endpointPrimes x ↔ p.Prime ∧ (p:ℝ) ≤ x:=by
  constructor
  · intro hp
    obtain ⟨hI,hP⟩:=mem_filter.mp hp
    exact ⟨hP,(Nat.cast_le.mpr (mem_Icc.mp hI).2).trans (Nat.floor_le hx)⟩
  · rintro ⟨hP,hpx⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hP.one_le,Nat.le_floor hpx⟩,hP⟩
theorem mem_shortPrimeInterval {u v:ℝ} (hu:0 ≤ u) (huv:u ≤ v) (p:ℕ) :
    p ∈ shortPrimeInterval u v ↔ p.Prime ∧ u < (p:ℝ) ∧ (p:ℝ) ≤ v:=by
  constructor
  · intro hp
    obtain ⟨hpv,hpu⟩:=Finset.mem_sdiff.mp hp
    obtain ⟨hP,hv⟩:=(mem_endpointPrimes (hu.trans huv) p).mp hpv
    refine ⟨hP, ?_, hv⟩
    exact lt_of_not_ge (fun h => hpu ((mem_endpointPrimes hu p).mpr ⟨hP,h⟩))
  · rintro ⟨hP,hpu,hpv⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨(mem_endpointPrimes (hu.trans huv) p).mpr ⟨hP,hpv⟩, ?_⟩
    intro h
    exact (not_le_of_gt hpu) ((mem_endpointPrimes hu p).mp h).2
theorem endpointPrimes_card (x:ℝ) :
    ((endpointPrimes x).card:ℝ) = BombieriVinogradov.primeCounting x:=by
  change (primeGlobalNat ⌊x⌋₊ : ℝ) = (Nat.primeCounting ⌊x⌋₊ : ℝ)
  rw [primeGlobalNat_eq_primeCounting]
theorem endpointPrimes_residue_card {x:ℝ} (hx:0 ≤ x) (q r:ℕ) :
    ((endpointPrimes x).filter (fun p => p % q = r % q)).card =
      Real.primeCountingZMod x q (r:ZMod q):=by
  rw [← primeProgressionNat_eq_primeCountingZMod hx]
  unfold endpointPrimes primeProgressionNat
  rw [filter_filter]
  congr 1
  ext p
  simp only [mem_filter,ZMod.natCast_eq_natCast_iff,Nat.ModEq]
theorem ordinaryDefect_endpoint {x:ℝ} (hx:0 ≤ x) {q r:ℕ} (hr:r.Coprime q) :
    |ordinaryDefect (endpointPrimes x) q r| =
      BombieriVinogradov.primeDiscrepancy x q (ZMod.unitOfCoprime r hr):=by
  unfold ordinaryDefect BombieriVinogradov.primeDiscrepancy
  rw [endpointPrimes_residue_card hx,endpointPrimes_card,ZMod.coe_unitOfCoprime]
theorem primeFactors_card_le (q:ℕ):q.primeFactors.card ≤ q:=by
  have hsub:q.primeFactors ⊆ Icc 1 q:=by
    intro p hp
    obtain ⟨hpP,hpq,hq⟩:=Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨hpP.one_le,Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hpq⟩
  calc
    _ ≤ (Icc 1 q).card:=card_le_card hsub
    _ = q:=by simp
theorem centeredPrimeEndpoint_le_ordinary {x:ℝ} {q r:ℕ} (hq:0 < q) :
    |centeredPrimeEndpoint x q r| ≤ |ordinaryDefect (endpointPrimes x) q r| + q:=by
  have h:=short_prime_two_corrections (endpointPrimes x)
    (fun p hp => endpointPrimes_prime hp) hq (by decide:(1:ℕ) ≠ 0) r
  have h' : |centeredPrimeEndpoint x q r| ≤ |ordinaryDefect (endpointPrimes x) q r| +
      (q.primeFactors.card:ℝ) / q.totient:=by
    simpa [centeredPrimeEndpoint] using h
  have hφ:(1:ℝ) ≤ q.totient:=by exact_mod_cast Nat.totient_pos.mpr hq
  have hcorrection:(q.primeFactors.card:ℝ) / q.totient ≤ q:=by
    calc
      _ ≤ (q.primeFactors.card:ℝ):=div_le_self (Nat.cast_nonneg _) hφ
      _ ≤ (q:ℝ):=by exact_mod_cast primeFactors_card_le q
  exact h'.trans (add_le_add le_rfl hcorrection)
theorem centeredPrimeEndpoint_trivial {x:ℝ} (hx:0 ≤ x) {q r:ℕ}
    (hq:0 < q) :
    |centeredPrimeEndpoint x q r| ≤ x / q + 1 + 2*x / Real.sqrt q:=by
  classical
  let s:=endpointPrimes x
  have hAP:(((s.filter (fun p => p % q = r % q)).card:ℕ):ℝ) ≤ x / q + 1:=by
    dsimp only [s]
    rw [endpointPrimes_residue_card hx]
    exact primeCountingZMod_le hx hq _
  have htotal:((s.filter (fun p => p.Coprime q)).card:ℝ) ≤ x:=by
    calc
      _ ≤ (s.card:ℝ):=by exact_mod_cast card_filter_le s (fun p:ℕ => p.Coprime q)
      _ = BombieriVinogradov.primeCounting x:=endpointPrimes_card x
      _ ≤ x:=primeCounting_le hx
  have hsum:centeredPrimeEndpoint x q r =
      ((s.filter (fun p => p % q = r % q)).card:ℝ) -
        ((s.filter (fun p => p.Coprime q)).card:ℝ) / q.totient:=by
    simp only [centeredPrimeEndpoint,classDefect,s,sum_sub_distrib,
      ← sum_div,sum_boole]
  rw [hsum]
  calc
    _ ≤ |((s.filter (fun p => p % q = r % q)).card:ℝ)| +
      |((s.filter (fun p => p.Coprime q)).card:ℝ) / q.totient| := abs_sub _ _
    _ = ((s.filter (fun p => p % q = r % q)).card:ℝ) +
      ((s.filter (fun p => p.Coprime q)).card:ℝ) / q.totient:=by
      rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    _ ≤ (x / q + 1) + x / (q.totient:ℝ) :=
      add_le_add hAP (div_le_div_of_nonneg_right htotal (Nat.cast_nonneg _))
    _ ≤ (x / q + 1) + 2*x / Real.sqrt q:=by
      apply add_le_add le_rfl
      have hφ:=mul_le_mul_of_nonneg_left (reciprocal_totient_le_two_div_sqrt hq) hx
      convert hφ using 1 <;> ring
theorem centeredPrimeInterval_eq_sub {u v:ℝ} (huv:u ≤ v) (q r:ℕ) :
    (∑ p ∈ shortPrimeInterval u v,classDefect q r p) =
      centeredPrimeEndpoint v q r - centeredPrimeEndpoint u q r:=by
  exact sum_sdiff_eq_sub (endpointPrimes_mono huv)
theorem primeFactors_card_le_divisors_card {d:ℕ} (hd:d ≠ 0) :
    d.primeFactors.card ≤ d.divisors.card:=by
  apply card_le_card
  intro p hp
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_primeFactors.mp hp).2.1,hd⟩
theorem divisors_card_pos {d:ℕ} (hd:d ≠ 0):0 < d.divisors.card:=by
  apply card_pos.mpr
  exact ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _, hd⟩⟩
end TwinH2.PrimeConditions
end
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
noncomputable def maximalWeightedDiscrepancy (X:Real) (q:Nat):Real :=
  iSup (fun a:Units (ZMod q) => iSup (fun y:Fin (Nat.floor X + 1) =>
    abs (psiProgression y.val q (a:ZMod q) - psiGlobal y.val / (q.totient:Real))))
noncomputable def averageWeightedDiscrepancy (X:Real) (Q:Nat):Real :=
  Finset.sum (Finset.Icc 1 Q) (maximalWeightedDiscrepancy X)
end BombieriVinogradov.WeightedBombieriVinogradov
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_Ioc_mul_eq_abel (F g:Nat -> Real) {R Q:Nat} (hRQ:R <= Q) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n * g n) =
      Finset.sum (Finset.Icc 1 Q) F * g Q -
        Finset.sum (Finset.Icc 1 R) F * g R +
          Finset.sum (Finset.Ico R Q)
            (fun k => Finset.sum (Finset.Icc 1 k) F * (g k - g (k + 1))):=by
  induction Q,hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    rw [Finset.sum_Ioc_succ_top hRQ,Finset.sum_Ico_succ_top hRQ,
      Finset.sum_Icc_succ_top (Nat.succ_pos Q),ih]
    ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_Icc_div_log_eq_abel (F:Nat -> Real) {N:Nat}
    (hN:2 <= N) (hOne:F 1 = 0) :
    Finset.sum (Finset.Icc 2 N) (fun n => F n / Real.log (n:Real)) =
      Finset.sum (Finset.Icc 1 N) F / Real.log (N:Real) +
        Finset.sum (Finset.Ico 2 N) (fun k =>
          Finset.sum (Finset.Icc 1 k) F *
            (1 / Real.log (k:Real) - 1 / Real.log ((k:Real) + 1))):=by
  have hAbel:=sum_Ioc_mul_eq_abel F (fun n => 1 / Real.log (n:Real)) hN
  have hInitial:Finset.sum (Finset.Icc 1 2) F = F 2:=by
    norm_num [Finset.sum_Icc_succ_top,hOne]
  have hIntervals:Finset.Icc 2 N = insert 2 (Finset.Ioc 2 N) :=
    (Finset.Ioc_insert_left hN).symm
  calc
    Finset.sum (Finset.Icc 2 N) (fun n => F n / Real.log (n:Real)) =
        F 2 / Real.log ((2:Nat):Real) +
          Finset.sum (Finset.Ioc 2 N) (fun n => F n / Real.log (n:Real)):=by
      rw [hIntervals,Finset.sum_insert]
      simp
    _ = F 2 / Real.log ((2:Nat):Real) +
        Finset.sum (Finset.Ioc 2 N) (fun n => F n * (1 / Real.log (n:Real))):=by
      apply congrArg (fun z:Real => F 2 / Real.log ((2:Nat):Real) + z)
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ = F 2 / Real.log ((2:Nat):Real) +
        (Finset.sum (Finset.Icc 1 N) F * (1 / Real.log (N:Real)) -
          Finset.sum (Finset.Icc 1 2) F * (1 / Real.log ((2:Nat):Real)) +
            Finset.sum (Finset.Ico 2 N) (fun k =>
              Finset.sum (Finset.Icc 1 k) F *
                (1 / Real.log (k:Real) - 1 / Real.log ((k:Real) + 1)))):=by
      congr 1
      simpa only [Nat.cast_add,Nat.cast_one] using hAbel
    _ = Finset.sum (Finset.Icc 1 N) F / Real.log (N:Real) +
        Finset.sum (Finset.Ico 2 N) (fun k =>
          Finset.sum (Finset.Icc 1 k) F *
            (1 / Real.log (k:Real) - 1 / Real.log ((k:Real) + 1))):=by
      rw [hInitial]
      ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem log_reciprocal_difference_nonneg {k:Nat} (hk:2 <= k) :
    0 <= 1 / Real.log (k:Real) - 1 / Real.log ((k:Real) + 1):=by
  have hkPos:(0:Real) < (k:Real):=by positivity
  have hLogPos:0 < Real.log (k:Real):=Real.log_pos (by
    have hkCast:(2:Real) <= (k:Real):=Nat.cast_le.mpr hk
    linarith)
  have hLogLe:Real.log (k:Real) <= Real.log ((k:Real) + 1) :=
    Real.log_le_log hkPos (by linarith)
  exact sub_nonneg.mpr (one_div_le_one_div_of_le hLogPos hLogLe)
theorem sum_log_reciprocal_differences {N:Nat} (hN:2 <= N) :
    Finset.sum (Finset.Ico 2 N) (fun k =>
      1 / Real.log (k:Real) - 1 / Real.log ((k:Real) + 1)) =
        1 / Real.log (2:Real) - 1 / Real.log (N:Real):=by
  induction N,hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN,ih]
    simp only [Nat.cast_add,Nat.cast_one]
    ring
theorem abs_sum_Icc_div_log_le (F:Nat -> Real) {N:Nat} {D:Real}
    (hN:2 <= N) (hOne:F 1 = 0)
    (hBound:forall k:Nat,1 <= k -> k <= N ->
      abs (Finset.sum (Finset.Icc 1 k) F) <= D) :
    abs (Finset.sum (Finset.Icc 2 N) (fun n => F n / Real.log (n:Real))) <=
      D / Real.log (2:Real):=by
  have hLogN:0 < Real.log (N:Real):=Real.log_pos (by
    have hNCast:(2:Real) <= (N:Real):=Nat.cast_le.mpr hN
    linarith)
  rw [sum_Icc_div_log_eq_abel F hN hOne]
  calc
    abs (Finset.sum (Finset.Icc 1 N) F / Real.log (N:Real) +
        Finset.sum (Finset.Ico 2 N) (fun k =>
          Finset.sum (Finset.Icc 1 k) F *
            (1 / Real.log (k:Real) - 1 / Real.log ((k:Real) + 1)))) <=
      abs (Finset.sum (Finset.Icc 1 N) F / Real.log (N:Real)) +
        abs (Finset.sum (Finset.Ico 2 N) (fun k =>
          Finset.sum (Finset.Icc 1 k) F *
            (1 / Real.log (k:Real) - 1 / Real.log ((k:Real) + 1)))) :=
      abs_add_le _ _
    _ <= D / Real.log (N:Real) +
        Finset.sum (Finset.Ico 2 N) (fun k =>
          D * (1 / Real.log (k:Real) - 1 / Real.log ((k:Real) + 1))):=by
      exact add_le_add (by
        rw [abs_div,abs_of_pos hLogN]
        exact div_le_div_of_nonneg_right
          (hBound N (by linarith) (le_refl N)) hLogN.le) (by
        calc
          abs (Finset.sum (Finset.Ico 2 N) (fun k =>
              Finset.sum (Finset.Icc 1 k) F *
                (1 / Real.log (k:Real) - 1 / Real.log ((k:Real) + 1)))) <=
            Finset.sum (Finset.Ico 2 N) (fun k =>
              abs (Finset.sum (Finset.Icc 1 k) F *
                (1 / Real.log (k:Real) - 1 / Real.log ((k:Real) + 1)))) :=
              Finset.abs_sum_le_sum_abs _ _
          _ <= Finset.sum (Finset.Ico 2 N) (fun k =>
              D * (1 / Real.log (k:Real) - 1 / Real.log ((k:Real) + 1))):=by
            apply Finset.sum_le_sum
            intro k hk
            have hkData:=Finset.mem_Ico.mp hk
            have hDiff:=log_reciprocal_difference_nonneg hkData.1
            rw [abs_mul,abs_of_nonneg hDiff]
            exact mul_le_mul_of_nonneg_right
              (hBound k (by linarith) hkData.2.le) hDiff)
    _ = D / Real.log (2:Real):=by
      rw [show Finset.sum (Finset.Ico 2 N) (fun k =>
        D * (1 / Real.log (k:Real) - 1 / Real.log ((k:Real) + 1))) =
          D * Finset.sum (Finset.Ico 2 N) (fun k =>
            1 / Real.log (k:Real) - 1 / Real.log ((k:Real) + 1)) by
              exact (Finset.mul_sum _ _ _).symm,
        sum_log_reciprocal_differences hN]
      ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem sum_centeredPsiCoefficient (N q:Nat) (a:ZMod q) :
    Finset.sum (Finset.Icc 1 N) (fun n => centeredPsiCoefficient n q a) =
      WeightedBombieriVinogradov.psiProgression N q a -
        WeightedBombieriVinogradov.psiGlobal N / (q.totient:Real):=by
  unfold centeredPsiCoefficient WeightedBombieriVinogradov.psiProgression
    WeightedBombieriVinogradov.psiGlobal
  rw [Finset.sum_sub_distrib,Finset.sum_div]
theorem sum_centeredThetaCoefficient (N q:Nat) (a:ZMod q) :
    Finset.sum (Finset.Icc 1 N) (fun n => centeredThetaCoefficient n q a) =
      thetaProgressionNat N q a - thetaGlobalNat N / (q.totient:Real):=by
  unfold centeredThetaCoefficient thetaProgressionNat thetaGlobalNat
  rw [Finset.sum_sub_distrib,Finset.sum_div]
theorem centeredThetaCoefficient_one (q:Nat) (a:ZMod q) :
    centeredThetaCoefficient 1 q a = 0:=by
  simp [centeredThetaCoefficient]
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem sum_globalPrimeLog_div_log (N:Nat) :
    Finset.sum (Finset.Icc 2 N) (fun n =>
      (if n.Prime then Real.log (n:Real) else 0) / Real.log (n:Real)) =
      (primeGlobalNat N:Real):=by
  have hSets:(Finset.Icc 2 N).filter Nat.Prime =
      (Finset.Icc 1 N).filter Nat.Prime:=by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Icc]
    apply Iff.intro
    case mp =>
      intro h
      exact And.intro (And.intro (by linarith) h.1.2) h.2
    case mpr =>
      intro h
      exact And.intro (And.intro h.2.two_le h.1.2) h.2
  have hRewrite:Finset.sum (Finset.Icc 2 N) (fun n =>
      (if n.Prime then Real.log (n:Real) else 0) / Real.log (n:Real)) =
      Finset.sum (Finset.Icc 2 N) (fun n =>
        if n.Prime then Real.log (n:Real) / Real.log (n:Real) else 0):=by
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h:n.Prime
    case pos => simp [h]
    case neg => simp [h]
  calc
    Finset.sum (Finset.Icc 2 N) (fun n =>
        (if n.Prime then Real.log (n:Real) else 0) / Real.log (n:Real)) =
      Finset.sum ((Finset.Icc 2 N).filter Nat.Prime)
        (fun n => Real.log (n:Real) / Real.log (n:Real)):=by
          rw [hRewrite,Finset.sum_filter]
    _ = Finset.sum ((Finset.Icc 2 N).filter Nat.Prime) (fun n => (1:Real)):=by
      apply Finset.sum_congr rfl
      intro n hn
      have hnPrime:=(Finset.mem_filter.mp hn).2
      have hLogPos:0 < Real.log (n:Real):=by
        apply Real.log_pos
        have hnRaw:(((2:Nat):Real) <= (n:Real)):=Nat.cast_le.mpr hnPrime.two_le
        have hnTwo:(2:Real) <= (n:Real):=by
          simpa only [Nat.cast_ofNat] using hnRaw
        linarith
      exact div_self (ne_of_gt hLogPos)
    _ = (((Finset.Icc 2 N).filter Nat.Prime).card:Real):=by simp
    _ = (((Finset.Icc 1 N).filter Nat.Prime).card:Real):=by rw [hSets]
    _ = (primeGlobalNat N:Real):=by rfl
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem sum_progressionPrimeLog_div_log {N q:Nat} (a:ZMod q) :
    Finset.sum (Finset.Icc 2 N) (fun n =>
      (if And n.Prime ((n:ZMod q) = a) then Real.log (n:Real) else 0) /
        Real.log (n:Real)) = (primeProgressionNat N q a:Real):=by
  let P:Nat -> Prop:=fun n => And n.Prime ((n:ZMod q) = a)
  have hSets:(Finset.Icc 2 N).filter P = (Finset.Icc 1 N).filter P:=by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Icc]
    apply Iff.intro
    case mp =>
      intro h
      exact And.intro (And.intro (by linarith) h.1.2) h.2
    case mpr =>
      intro h
      exact And.intro (And.intro h.2.1.two_le h.1.2) h.2
  have hRewrite:Finset.sum (Finset.Icc 2 N) (fun n =>
      (if And n.Prime ((n:ZMod q) = a) then Real.log (n:Real) else 0) /
        Real.log (n:Real)) = Finset.sum (Finset.Icc 2 N) (fun n =>
      if P n then Real.log (n:Real) / Real.log (n:Real) else 0):=by
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h:P n
    case pos => simp [P,h]
    case neg => simp [P,h]
  calc
    Finset.sum (Finset.Icc 2 N) (fun n =>
        (if And n.Prime ((n:ZMod q) = a) then Real.log (n:Real) else 0) /
          Real.log (n:Real)) =
      Finset.sum ((Finset.Icc 2 N).filter P)
        (fun n => Real.log (n:Real) / Real.log (n:Real)):=by
          rw [hRewrite,Finset.sum_filter]
    _ = Finset.sum ((Finset.Icc 2 N).filter P) (fun n => (1:Real)):=by
      apply Finset.sum_congr rfl
      intro n hn
      have hnPrime:=(Finset.mem_filter.mp hn).2.1
      have hLogPos:0 < Real.log (n:Real):=by
        apply Real.log_pos
        have hnRaw:(((2:Nat):Real) <= (n:Real)):=Nat.cast_le.mpr hnPrime.two_le
        have hnTwo:(2:Real) <= (n:Real):=by
          simpa only [Nat.cast_ofNat] using hnRaw
        linarith
      exact div_self (ne_of_gt hLogPos)
    _ = (((Finset.Icc 2 N).filter P).card:Real):=by simp
    _ = (((Finset.Icc 1 N).filter P).card:Real):=by rw [hSets]
    _ = (primeProgressionNat N q a:Real):=by rfl
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem sum_centeredTheta_div_log {N q:Nat} (a:ZMod q) :
    Finset.sum (Finset.Icc 2 N)
      (fun n => centeredThetaCoefficient n q a / Real.log (n:Real)) =
      (primeProgressionNat N q a:Real) -
        (primeGlobalNat N:Real) / (q.totient:Real):=by
  unfold centeredThetaCoefficient
  calc
    Finset.sum (Finset.Icc 2 N) (fun n =>
        ((if And n.Prime ((n:ZMod q) = a) then Real.log (n:Real) else 0) -
          (if n.Prime then Real.log (n:Real) else 0) / (q.totient:Real)) /
            Real.log (n:Real)) =
      Finset.sum (Finset.Icc 2 N) (fun n =>
        (if And n.Prime ((n:ZMod q) = a) then Real.log (n:Real) else 0) /
          Real.log (n:Real) -
        ((if n.Prime then Real.log (n:Real) else 0) / Real.log (n:Real)) /
          (q.totient:Real)):=by
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ = Finset.sum (Finset.Icc 2 N) (fun n =>
        (if And n.Prime ((n:ZMod q) = a) then Real.log (n:Real) else 0) /
          Real.log (n:Real)) -
      Finset.sum (Finset.Icc 2 N) (fun n =>
        ((if n.Prime then Real.log (n:Real) else 0) / Real.log (n:Real)) /
          (q.totient:Real)):=by rw [Finset.sum_sub_distrib]
    _ = (primeProgressionNat N q a:Real) -
        (primeGlobalNat N:Real) / (q.totient:Real):=by
      rw [show Finset.sum (Finset.Icc 2 N) (fun n =>
        ((if n.Prime then Real.log (n:Real) else 0) / Real.log (n:Real)) /
          (q.totient:Real)) =
        Finset.sum (Finset.Icc 2 N) (fun n =>
          (if n.Prime then Real.log (n:Real) else 0) / Real.log (n:Real)) /
            (q.totient:Real) from by rw [Finset.sum_div],
        sum_progressionPrimeLog_div_log a,sum_globalPrimeLog_div_log N]
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem abs_sum_centeredPsiCoefficient_le_maximal {X:Real} {q k:Nat}
    (a:Units (ZMod q)) (hk:k <= Nat.floor X) :
    abs (Finset.sum (Finset.Icc 1 k)
      (fun n => centeredPsiCoefficient n q (a:ZMod q))) <=
      WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q:=by
  let F:Units (ZMod q) -> Real:=fun u =>
    iSup (fun y:Fin (Nat.floor X + 1) =>
      abs (WeightedBombieriVinogradov.psiProgression y.val q (u:ZMod q) -
        WeightedBombieriVinogradov.psiGlobal y.val / (q.totient:Real)))
  let H:Fin (Nat.floor X + 1) -> Real:=fun y =>
    abs (WeightedBombieriVinogradov.psiProgression y.val q (a:ZMod q) -
      WeightedBombieriVinogradov.psiGlobal y.val / (q.totient:Real))
  let y:Fin (Nat.floor X + 1) :=
    { val:=k,isLt:=Nat.lt_succ_of_le hk }
  unfold WeightedBombieriVinogradov.maximalWeightedDiscrepancy
  change abs (Finset.sum (Finset.Icc 1 k)
    (fun n => centeredPsiCoefficient n q (a:ZMod q))) <= iSup F
  calc
    abs (Finset.sum (Finset.Icc 1 k)
      (fun n => centeredPsiCoefficient n q (a:ZMod q))) = H y:=by
        dsimp [H,y]
        rw [sum_centeredPsiCoefficient]
    _ <= iSup H:=le_ciSup (Set.finite_range H).bddAbove y
    _ = F a:=by rfl
    _ <= iSup F:=le_ciSup (Set.finite_range F).bddAbove a
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem psiGlobal_eq_chebyshevPsi (N:Nat) :
    WeightedBombieriVinogradov.psiGlobal N = Chebyshev.psi (N:Real):=by
  unfold WeightedBombieriVinogradov.psiGlobal Chebyshev.psi
  simp only [Nat.floor_natCast]
  apply Finset.sum_congr
  exact Finset.Icc_succ_left_eq_Ioc 0 N
  intro n hn
  rfl
theorem thetaGlobalNat_eq_chebyshevTheta (N:Nat) :
    thetaGlobalNat N = Chebyshev.theta (N:Real):=by
  unfold thetaGlobalNat Chebyshev.theta
  simp only [Nat.floor_natCast,Finset.sum_filter]
  apply Finset.sum_congr
  exact Finset.Icc_succ_left_eq_Ioc 0 N
  intro n hn
  rfl
theorem progression_primePower_error_bounds (N q:Nat) (a:ZMod q) :
    And (0 <= WeightedBombieriVinogradov.psiProgression N q a -
      thetaProgressionNat N q a)
      (WeightedBombieriVinogradov.psiProgression N q a - thetaProgressionNat N q a <=
        WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N):=by
  have hProgression:WeightedBombieriVinogradov.psiProgression N q a -
      thetaProgressionNat N q a =
        Finset.sum (Finset.Icc 1 N) (fun n =>
          if And (Not n.Prime) (a = (n:ZMod q))
          then ArithmeticFunction.vonMangoldt n else 0):=by
    unfold WeightedBombieriVinogradov.psiProgression thetaProgressionNat
    calc
      Finset.sum (Finset.Icc 1 N)
          (fun n => if a = (n:ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
          Finset.sum (Finset.Icc 1 N) (fun n =>
            if And n.Prime ((n:ZMod q) = a) then Real.log (n:Real) else 0) =
        Finset.sum (Finset.Icc 1 N) (fun n =>
          (if a = (n:ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
            (if And n.Prime ((n:ZMod q) = a) then Real.log (n:Real) else 0)):=by
          rw [Finset.sum_sub_distrib]
      _ = Finset.sum (Finset.Icc 1 N) (fun n =>
          if And (Not n.Prime) (a = (n:ZMod q))
          then ArithmeticFunction.vonMangoldt n else 0):=by
        apply Finset.sum_congr rfl
        intro n hn
        by_cases hp:n.Prime
        case pos => simp [hp,ArithmeticFunction.vonMangoldt_apply_prime hp,eq_comm]
        case neg => simp [hp,eq_comm]
  have hGlobal:WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N =
      Finset.sum (Finset.Icc 1 N) (fun n =>
        if Not n.Prime then ArithmeticFunction.vonMangoldt n else 0):=by
    unfold WeightedBombieriVinogradov.psiGlobal thetaGlobalNat
    calc
      Finset.sum (Finset.Icc 1 N) ArithmeticFunction.vonMangoldt -
          Finset.sum (Finset.Icc 1 N)
            (fun n => if n.Prime then Real.log (n:Real) else 0) =
        Finset.sum (Finset.Icc 1 N) (fun n =>
          ArithmeticFunction.vonMangoldt n -
            (if n.Prime then Real.log (n:Real) else 0)):=by
          rw [Finset.sum_sub_distrib]
      _ = Finset.sum (Finset.Icc 1 N) (fun n =>
          if Not n.Prime then ArithmeticFunction.vonMangoldt n else 0):=by
        apply Finset.sum_congr rfl
        intro n hn
        by_cases hp:n.Prime
        case pos => simp [hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
        case neg => simp [hp]
  rw [hProgression,hGlobal]
  refine And.intro (Finset.sum_nonneg (fun n hn => by
    split <;> positivity)) ?_
  apply Finset.sum_le_sum
  intro n hn
  by_cases hp:n.Prime
  case pos => simp [hp]
  case neg =>
    by_cases ha:a = (n:ZMod q)
    case pos => simp [hp,ha]
    case neg => simp [hp,ha,ArithmeticFunction.vonMangoldt_nonneg]
theorem progression_primePower_error_le {N q:Nat} (a:ZMod q) (hN:1 <= N) :
    WeightedBombieriVinogradov.psiProgression N q a - thetaProgressionNat N q a <=
      2 * Real.sqrt (N:Real) * Real.log (N:Real):=by
  have hGlobal:=(progression_primePower_error_bounds N q a).2
  rw [psiGlobal_eq_chebyshevPsi,thetaGlobalNat_eq_chebyshevTheta] at hGlobal
  have hNRaw:(((1:Nat):Real) <= (N:Real)):=Nat.cast_le.mpr hN
  have hNReal:(1:Real) <= (N:Real):=by simpa only [Nat.cast_one] using hNRaw
  exact hGlobal.trans (Chebyshev.psi_sub_theta_le hNReal)
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem global_primePower_error_bounds {N:Nat} (hN:1 <= N) :
    And (0 <= WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N)
      (WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N <=
        2 * Real.sqrt (N:Real) * Real.log (N:Real)):=by
  rw [psiGlobal_eq_chebyshevPsi,thetaGlobalNat_eq_chebyshevTheta]
  have hNRaw:(((1:Nat):Real) <= (N:Real)):=Nat.cast_le.mpr hN
  have hNReal:(1:Real) <= (N:Real):=by simpa only [Nat.cast_one] using hNRaw
  exact And.intro (sub_nonneg.mpr (Chebyshev.theta_le_psi (N:Real)))
    (Chebyshev.psi_sub_theta_le hNReal)
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem abs_sum_centeredThetaCoefficient_le {X:Real} {q N:Nat}
    (a:Units (ZMod q)) (hX:3 <= X) (hq:1 <= q)
    (hN:1 <= N) (hNX:N <= Nat.floor X) :
    abs (Finset.sum (Finset.Icc 1 N)
      (fun n => centeredThetaCoefficient n q (a:ZMod q))) <=
      WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
        4 * Real.sqrt X * Real.log X:=by
  have hXPos:0 < X:=by linarith
  have hNPos:(0:Real) < (N:Real):=by
    have hNRaw:(((1:Nat):Real) <= (N:Real)):=Nat.cast_le.mpr hN
    have hNOne:(1:Real) <= (N:Real):=by
      simpa only [Nat.cast_one] using hNRaw
    linarith
  have hNXCast:(N:Real) <= X:=by
    have hFloorCast:(N:Real) <= (Nat.floor X:Real):=Nat.cast_le.mpr hNX
    exact hFloorCast.trans (Nat.floor_le hXPos.le)
  have hErrorScale :
      2 * Real.sqrt (N:Real) * Real.log (N:Real) <=
        2 * Real.sqrt X * Real.log X:=by
    gcongr
  have hProgression:=progression_primePower_error_bounds N q (a:ZMod q)
  have hProgressionX:=(progression_primePower_error_le (a:ZMod q) hN).trans hErrorScale
  have hGlobal:=global_primePower_error_bounds hN
  have hGlobalX:=hGlobal.2.trans hErrorScale
  have hPhiNat:1 <= q.totient :=
    Nat.totient_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have hPhiRaw:(((1:Nat):Real) <= (q.totient:Real)):=Nat.cast_le.mpr hPhiNat
  have hPhiOne:(1:Real) <= (q.totient:Real):=by
    simpa only [Nat.cast_one] using hPhiRaw
  have hPhiPos:(0:Real) < (q.totient:Real):=by linarith
  have hGlobalDiv :
      (WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
          (q.totient:Real) <=
        2 * Real.sqrt X * Real.log X :=
    (div_le_self hGlobal.1 hPhiOne).trans hGlobalX
  have hPsi:=abs_sum_centeredPsiCoefficient_le_maximal (X:=X)
    (q:=q) a hNX
  rw [sum_centeredThetaCoefficient]
  rw [sum_centeredPsiCoefficient] at hPsi
  have hRelation:thetaProgressionNat N q (a:ZMod q) -
      thetaGlobalNat N / (q.totient:Real) =
        (WeightedBombieriVinogradov.psiProgression N q (a:ZMod q) -
          WeightedBombieriVinogradov.psiGlobal N / (q.totient:Real)) -
        (WeightedBombieriVinogradov.psiProgression N q (a:ZMod q) -
          thetaProgressionNat N q (a:ZMod q)) +
        (WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
          (q.totient:Real):=by ring
  rw [hRelation]
  have hAbs:abs ((WeightedBombieriVinogradov.psiProgression N q (a:ZMod q) -
        WeightedBombieriVinogradov.psiGlobal N / (q.totient:Real)) -
      (WeightedBombieriVinogradov.psiProgression N q (a:ZMod q) -
        thetaProgressionNat N q (a:ZMod q)) +
      (WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
        (q.totient:Real)) <=
      abs (WeightedBombieriVinogradov.psiProgression N q (a:ZMod q) -
        WeightedBombieriVinogradov.psiGlobal N / (q.totient:Real)) +
      (WeightedBombieriVinogradov.psiProgression N q (a:ZMod q) -
        thetaProgressionNat N q (a:ZMod q)) +
      (WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
        (q.totient:Real):=by
    calc
      _ <= abs ((WeightedBombieriVinogradov.psiProgression N q (a:ZMod q) -
          WeightedBombieriVinogradov.psiGlobal N / (q.totient:Real)) -
        (WeightedBombieriVinogradov.psiProgression N q (a:ZMod q) -
          thetaProgressionNat N q (a:ZMod q))) +
        abs ((WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
          (q.totient:Real)):=abs_add_le _ _
      _ <= (abs (WeightedBombieriVinogradov.psiProgression N q (a:ZMod q) -
          WeightedBombieriVinogradov.psiGlobal N / (q.totient:Real)) +
        abs (WeightedBombieriVinogradov.psiProgression N q (a:ZMod q) -
          thetaProgressionNat N q (a:ZMod q))) +
        abs ((WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
          (q.totient:Real)):=by
        exact add_le_add (abs_sub _ _) (le_refl _)
      _ = _ := by
        rw [abs_of_nonneg hProgression.1,abs_div,abs_of_nonneg hGlobal.1,
          abs_of_pos hPhiPos]
  linarith
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem primeNatDiscrepancy_le {X:Real} {q:Nat}
    (a:Units (ZMod q)) (hX:3 <= X) (hq:1 <= q) :
    abs ((primeProgressionNat (Nat.floor X) q (a:ZMod q):Real) -
      (primeGlobalNat (Nat.floor X):Real) / (q.totient:Real)) <=
      (WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
        4 * Real.sqrt X * Real.log X) / Real.log (2:Real):=by
  have hTwoThree:(2:Real) <= 3:=by norm_num
  have hFloor:2 <= Nat.floor X:=Nat.le_floor (hTwoThree.trans hX)
  rw [Eq.symm (sum_centeredTheta_div_log (N:=Nat.floor X)
    (q:=q) (a:ZMod q))]
  exact RealAnalysis.abs_sum_Icc_div_log_le
    (fun n => centeredThetaCoefficient n q (a:ZMod q)) hFloor
    (centeredThetaCoefficient_one q (a:ZMod q)) (by
      intro k hk hkFloor
      exact abs_sum_centeredThetaCoefficient_le a hX hq hk hkFloor)
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem primeDiscrepancy_le {X:Real} {q:Nat}
    (a:Units (ZMod q)) (hX:3 <= X) (hq:1 <= q) :
    primeDiscrepancy X q a <=
      (WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
        4 * Real.sqrt X * Real.log X) / Real.log (2:Real):=by
  have hXNonneg:0 <= X:=le_trans (by norm_num) hX
  have hBound:=primeNatDiscrepancy_le a hX hq
  rw [primeProgressionNat_eq_primeCountingZMod hXNonneg q (a:ZMod q),
    primeGlobalNat_eq_primeCounting] at hBound
  simpa only [primeDiscrepancy,primeCounting,pi] using hBound
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem maxPrimeDiscrepancy_le {X:Real} {q:Nat}
    (hX:3 <= X) (hq:1 <= q) :
    maxPrimeDiscrepancy X q <=
      (WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
        4 * Real.sqrt X * Real.log X) / Real.log (2:Real):=by
  unfold maxPrimeDiscrepancy
  apply ciSup_le
  intro a
  exact primeDiscrepancy_le a hX hq
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem sum_maxPrimeDiscrepancy_le {X:Real} (Q:Nat) (hX:3 <= X) :
    Finset.sum (Finset.Icc 1 Q) (maxPrimeDiscrepancy X) <=
      (WeightedBombieriVinogradov.averageWeightedDiscrepancy X Q +
        (Q:Real) * (4 * Real.sqrt X * Real.log X)) / Real.log (2:Real):=by
  calc
    Finset.sum (Finset.Icc 1 Q) (maxPrimeDiscrepancy X) <=
        Finset.sum (Finset.Icc 1 Q) (fun q =>
          (WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
            4 * Real.sqrt X * Real.log X) / Real.log (2:Real)):=by
      apply Finset.sum_le_sum
      intro q hq
      exact maxPrimeDiscrepancy_le hX (Finset.mem_Icc.mp hq).1
    _ = Finset.sum (Finset.Icc 1 Q) (fun q =>
        WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
          4 * Real.sqrt X * Real.log X) / Real.log (2:Real):=by
      rw [Finset.sum_div]
    _ = (WeightedBombieriVinogradov.averageWeightedDiscrepancy X Q +
        (Q:Real) * (4 * Real.sqrt X * Real.log X)) /
          Real.log (2:Real):=by
      unfold WeightedBombieriVinogradov.averageWeightedDiscrepancy
      rw [Finset.sum_add_distrib,Finset.sum_const,Nat.card_Icc,
        Nat.add_sub_cancel,nsmul_eq_mul]
theorem averagePrimeDiscrepancy_le {X theta:Real} (hX:3 <= X) :
    averagePrimeDiscrepancy X theta <=
      (WeightedBombieriVinogradov.averageWeightedDiscrepancy X
          (Nat.floor (X ^ theta)) +
        (Nat.floor (X ^ theta):Real) *
          (4 * Real.sqrt X * Real.log X)) / Real.log (2:Real):=by
  unfold averagePrimeDiscrepancy
  exact sum_maxPrimeDiscrepancy_le (Nat.floor (X ^ theta)) hX
end BombieriVinogradov.PrimeCountingConversion
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
def primitiveCharacters (q:Nat):Finset (DirichletCharacter Complex q):=by
  classical
  exact Finset.univ.filter DirichletCharacter.IsPrimitive
def intervalCharacterSum (a:Int -> Complex) (M:Int) (N q:Nat)
    (chi:DirichletCharacter Complex q):Complex :=
  ∑ n ∈ Ioc M (M + (N:Int)),a n * chi (n:ZMod q)
def unitCharacterSum {q:Nat} (a:(ZMod q)ˣ -> Complex)
    (chi:DirichletCharacter Complex q):Complex:=by
  letI:Fintype (ZMod q)ˣ:=Fintype.ofFinite _
  exact ∑ x,a x * chi (x:ZMod q)
end BombieriVinogradov.LargeSieve
end
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
def positiveIntervalCoefficients (a:Nat -> Complex) (n:Int):Complex :=
  a n.toNat
def positiveCharacterSum (a:Nat -> Complex) (M q:Nat)
    (chi:DirichletCharacter Complex q):Complex :=
  intervalCharacterSum (positiveIntervalCoefficients a) 0 M q chi
def positiveCoefficientMass (a:Nat -> Complex) (M:Nat):Real :=
  ∑ n ∈ Ioc (0:Int) (M:Int), ‖positiveIntervalCoefficients a n‖ ^ 2
def bilinearCharacterProduct (a b:Nat -> Complex) (M N q:Nat)
    (chi:DirichletCharacter Complex q):Complex :=
  positiveCharacterSum a M q chi * positiveCharacterSum b N q chi
end BombieriVinogradov.VaughanMeanValue
end
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
noncomputable local instance unitFintype (q:Nat):Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _
theorem primitiveSum_le_all (q:Nat) (f:DirichletCharacter Complex q -> Real)
    (hf : ∀ chi,0 <= f chi) :
    ∑ chi ∈ primitiveCharacters q,f chi <= ∑ chi,f chi:=by
  classical
  exact Finset.sum_le_univ_sum_of_nonneg (s:=primitiveCharacters q) hf
theorem star_character_apply_unit {q:Nat} (chi:DirichletCharacter Complex q)
    (x:(ZMod q)ˣ) :
    star (chi (x:ZMod q)) = chi ((x:ZMod q)⁻¹):=by
  rw [MulChar.star_apply']
  rw [MulChar.inv_apply_eq_inv']
  simp
theorem characterOrthogonalityOnUnits {q:Nat} [NeZero q]
    (x y:(ZMod q)ˣ) :
    (∑ chi:DirichletCharacter Complex q,
        star (chi (x:ZMod q)) * chi (y:ZMod q)) =
      if x = y then (q.totient:Complex) else 0:=by
  simp_rw [star_character_apply_unit]
  simpa only [Units.val_inj] using
    (DirichletCharacter.sum_char_inv_mul_char_eq (R:=Complex)
      x.isUnit (y:ZMod q))
theorem characterParseval {q:Nat} [NeZero q]
    (a:(ZMod q)ˣ -> Complex) :
    (∑ chi:DirichletCharacter Complex q,
        star (unitCharacterSum a chi) * unitCharacterSum a chi) =
      (q.totient:Complex) * ∑ x,star (a x) * a x:=by
  classical
  unfold unitCharacterSum
  simp_rw [star_sum,star_mul,Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,y]
    rw [Finset.sum_comm]
  have rearrange (chi:DirichletCharacter Complex q) (x y:(ZMod q)ˣ) :
      star (chi (x:ZMod q)) * star (a x) *
          (a y * chi (y:ZMod q)) =
        (star (a x) * a y) *
          (star (chi (x:ZMod q)) * chi (y:ZMod q)):=by
    ring
  simp_rw [rearrange]
  simp_rw [← Finset.mul_sum]
  simp_rw [characterOrthogonalityOnUnits]
  simp [mul_ite]
  rw [← Finset.sum_mul]
  ring
theorem characterParseval_normSq {q:Nat} [NeZero q]
    (a:(ZMod q)ˣ -> Complex) :
    (∑ chi:DirichletCharacter Complex q, ‖unitCharacterSum a chi‖ ^ 2) =
      (q.totient:Real) * ∑ x, ‖a x‖ ^ 2:=by
  apply Complex.ofReal_injective
  simp_rw [← Complex.normSq_eq_norm_sq]
  push_cast
  simpa only [Complex.normSq_eq_conj_mul_self,RCLike.star_def] using
    (characterParseval a)
theorem primitiveCharacterParseval_le {q:Nat} [NeZero q]
    (a:(ZMod q)ˣ -> Complex) :
    ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum a chi‖ ^ 2 <=
      (q.totient:Real) * ∑ x, ‖a x‖ ^ 2:=by
  calc
    _ <= ∑ chi:DirichletCharacter Complex q,
        ‖unitCharacterSum a chi‖ ^ 2 :=
      primitiveSum_le_all q _ (fun chi => sq_nonneg ‖unitCharacterSum a chi‖)
    _ = _ := characterParseval_normSq a
end BombieriVinogradov.LargeSieve
end
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
theorem dirichletCharacterEnergy {q:Nat} [NeZero q]
    (chi:DirichletCharacter Complex q) :
    (∑ x:ZMod q,star (chi x) * chi x) = (q.totient:Complex):=by
  calc
    _ = ∑ x:ZMod q,(star chi * chi) x:=by
      simp only [MulChar.star_apply,MulChar.mul_apply]
    _ = ∑ x:ZMod q,(1:DirichletCharacter Complex q) x:=by
      rw [MulChar.star_eq_inv]
      simp
    _ = _ := by
      rw [MulChar.sum_one_eq_card_units]
      norm_cast
      exact ZMod.card_units_eq_totient q
theorem gaussSumShiftParseval {q:Nat} [NeZero q]
    (chi:DirichletCharacter Complex q) :
    (∑ a:ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a)) *
          gaussSum chi ((ZMod.stdAddChar).mulShift a)) =
      (q:Complex) * (q.totient:Complex):=by
  calc
    _ = ∑ a:ZMod q,
        star (additiveTransform (fun x => chi x) a) *
          additiveTransform (fun x => chi x) a:=by
      simp only [additiveTransform,gaussSum,AddChar.mulShift_apply,mul_comm]
    _ = (q:Complex) * ∑ x:ZMod q,star (chi x) * chi x :=
      additiveParseval (fun x => chi x)
    _ = _ := by rw [dirichletCharacterEnergy]
theorem gaussSumShiftEnergy_of_isPrimitive {q:Nat} [NeZero q]
    {chi:DirichletCharacter Complex q} (hchi:DirichletCharacter.IsPrimitive chi) :
    (∑ a:ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a)) *
          gaussSum chi ((ZMod.stdAddChar).mulShift a)) =
      (q.totient:Complex) *
        (star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar):=by
  simp_rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hchi]
  simp_rw [star_mul]
  have rearrange (a:ZMod q) :
      star (gaussSum chi ZMod.stdAddChar) * star (chi⁻¹ a) *
          (chi⁻¹ a * gaussSum chi ZMod.stdAddChar) =
        (star (chi⁻¹ a) * chi⁻¹ a) *
          (star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar):=by
    ring
  simp_rw [rearrange]
  rw [← Finset.sum_mul]
  rw [dirichletCharacterEnergy (chi:=chi⁻¹)]
theorem gaussSum_star_mul_self_of_isPrimitive {q:Nat} [NeZero q]
    {chi:DirichletCharacter Complex q} (hchi:DirichletCharacter.IsPrimitive chi) :
    star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar =
      (q:Complex):=by
  have htotient:(q.totient:Complex) ≠ 0:=by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply mul_left_cancel₀ htotient
  calc
    (q.totient:Complex) *
        (star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar) =
      ∑ a:ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a)) *
          gaussSum chi ((ZMod.stdAddChar).mulShift a) :=
      (gaussSumShiftEnergy_of_isPrimitive hchi).symm
    _ = (q:Complex) * (q.totient:Complex):=gaussSumShiftParseval chi
    _ = (q.totient:Complex) * (q:Complex):=by ring
theorem normSq_gaussSum_stdAddChar {q:Nat} [NeZero q]
    {chi:DirichletCharacter Complex q} (hchi:DirichletCharacter.IsPrimitive chi) :
    Complex.normSq (gaussSum chi ZMod.stdAddChar) = (q:Real):=by
  apply Complex.ofReal_injective
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  simpa only [RCLike.star_def] using gaussSum_star_mul_self_of_isPrimitive hchi
theorem norm_gaussSum_stdAddChar_sq {q:Nat} [NeZero q]
    {chi:DirichletCharacter Complex q} (hchi:DirichletCharacter.IsPrimitive chi) :
    ‖gaussSum chi ZMod.stdAddChar‖ ^ 2 = (q:Real):=by
  rw [← Complex.normSq_eq_norm_sq]
  exact normSq_gaussSum_stdAddChar hchi
end BombieriVinogradov.LargeSieve
end
end
section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
theorem schurBoundFinset {ι:Type*} [DecidableEq ι] (s:Finset ι)
    (k:ι -> ι -> Real) (hk : ∀ i ∈ s, ∀ j ∈ s,0 <= k i j)
    (hsymm : ∀ i ∈ s, ∀ j ∈ s,k i j = k j i)
    {B:Real} (hrow : ∀ i ∈ s, ∑ j ∈ s,k i j <= B) (b:ι -> Real) :
    ∑ i ∈ s, ∑ j ∈ s,b i * b j * k i j <=
      B * ∑ i ∈ s,b i ^ 2:=by
  have hpoint (i:ι) (hi:i ∈ s) (j:ι) (hj:j ∈ s) :
      2 * (b i * b j * k i j) <= b i ^ 2 * k i j + b j ^ 2 * k i j:=by
    have hab:2 * (b i * b j) <= b i ^ 2 + b j ^ 2:=by
      nlinarith [sq_nonneg (b i - b j)]
    nlinarith [mul_le_mul_of_nonneg_right hab (hk i hi j hj)]
  have hcol (j:ι) (hj:j ∈ s) : ∑ i ∈ s,k i j <= B:=by
    calc
      ∑ i ∈ s,k i j = ∑ i ∈ s,k j i:=by
        apply Finset.sum_congr rfl
        intro i hi
        exact hsymm i hi j hj
      _ <= B:=hrow j hj
  have hdouble :
      2 * (∑ i ∈ s, ∑ j ∈ s,b i * b j * k i j) <=
        2 * (B * ∑ i ∈ s,b i ^ 2):=by
    calc
      2 * (∑ i ∈ s, ∑ j ∈ s,b i * b j * k i j) =
          ∑ i ∈ s, ∑ j ∈ s,2 * (b i * b j * k i j):=by
        simp_rw [Finset.mul_sum]
      _ <= ∑ i ∈ s, ∑ j ∈ s,
          (b i ^ 2 * k i j + b j ^ 2 * k i j):=by
        exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          hpoint i hi j hj
      _ = (∑ i ∈ s,b i ^ 2 * ∑ j ∈ s,k i j) +
          (∑ i ∈ s, ∑ j ∈ s,b j ^ 2 * k i j):=by
        simp_rw [Finset.sum_add_distrib,Finset.mul_sum]
      _ = (∑ i ∈ s,b i ^ 2 * ∑ j ∈ s,k i j) +
          (∑ j ∈ s,b j ^ 2 * ∑ i ∈ s,k i j):=by
        congr 1
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ <= (∑ i ∈ s,b i ^ 2 * B) + (∑ j ∈ s,b j ^ 2 * B):=by
        apply add_le_add
        · exact Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg (b i))
        · exact Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hcol j hj) (sq_nonneg (b j))
      _ = 2 * (B * ∑ i ∈ s,b i ^ 2):=by
        simp_rw [← Finset.sum_mul]
        ring
  linarith
end BombieriVinogradov.LargeSieve
end
section
noncomputable section
open Complex Finset
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
theorem complexEnergyFinset_eq_gram {ρ ι:Type*}
    [DecidableEq ρ] [DecidableEq ι] (sr:Finset ρ) (si:Finset ι)
    (A:ρ -> ι -> Complex) (b:ι -> Complex) :
    (((∑ r ∈ sr, ‖∑ i ∈ si,A r i * b i‖ ^ 2:Real):Real):Complex) =
      ∑ i ∈ si, ∑ j ∈ si,conj (b i) * b j *
        ∑ r ∈ sr,conj (A r i) * A r j:=by
  have hterm (z:Complex):((‖z‖ ^ 2:Real):Complex) = conj z * z:=by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  rw [Complex.ofReal_sum]
  simp_rw [hterm]
  simp_rw [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro r hr
  ring
theorem complexGramSchurBoundFinset {ρ ι:Type*}
    [DecidableEq ρ] [DecidableEq ι] (sr:Finset ρ) (si:Finset ι)
    (A:ρ -> ι -> Complex) (b:ι -> Complex)
    (k:ι -> ι -> Real)
    (hk : ∀ i ∈ si, ∀ j ∈ si,0 <= k i j)
    (hsymm : ∀ i ∈ si, ∀ j ∈ si,k i j = k j i)
    {B:Real} (hrow : ∀ i ∈ si, ∑ j ∈ si,k i j <= B)
    (hgram : ∀ i ∈ si, ∀ j ∈ si,
      ‖∑ r ∈ sr,conj (A r i) * A r j‖ <= k i j) :
    ∑ r ∈ sr, ‖∑ i ∈ si,A r i * b i‖ ^ 2 <=
      B * ∑ i ∈ si, ‖b i‖ ^ 2:=by
  let G:Complex := ∑ i ∈ si, ∑ j ∈ si,conj (b i) * b j *
    ∑ r ∈ sr,conj (A r i) * A r j
  have henergy:=complexEnergyFinset_eq_gram sr si A b
  change ((∑ r ∈ sr, ‖∑ i ∈ si,A r i * b i‖ ^ 2:Real):Complex) = G at henergy
  have hre : ∑ r ∈ sr, ‖∑ i ∈ si,A r i * b i‖ ^ 2 = G.re:=by
    calc
      ∑ r ∈ sr, ‖∑ i ∈ si,A r i * b i‖ ^ 2 =
          (((∑ r ∈ sr, ‖∑ i ∈ si,A r i * b i‖ ^ 2:Real):Complex)).re :=
        (Complex.ofReal_re _).symm
      _ = G.re:=congrArg Complex.re henergy
  calc
    ∑ r ∈ sr, ‖∑ i ∈ si,A r i * b i‖ ^ 2 = G.re:=hre
    _ <= ‖G‖ := Complex.re_le_norm G
    _ <= ∑ i ∈ si, ‖∑ j ∈ si,conj (b i) * b j *
          ∑ r ∈ sr,conj (A r i) * A r j‖ := by
      exact norm_sum_le _ _
    _ <= ∑ i ∈ si, ∑ j ∈ si, ‖conj (b i) * b j *
          ∑ r ∈ sr,conj (A r i) * A r j‖ := by
      exact Finset.sum_le_sum fun i hi => norm_sum_le _ _
    _ = ∑ i ∈ si, ∑ j ∈ si, ‖b i‖ * ‖b j‖ *
          ‖∑ r ∈ sr,conj (A r i) * A r j‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      simp only [norm_mul,norm_conj]
    _ <= ∑ i ∈ si, ∑ j ∈ si, ‖b i‖ * ‖b j‖ * k i j:=by
      exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hgram i hi j hj)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ <= B * ∑ i ∈ si, ‖b i‖ ^ 2 :=
      schurBoundFinset si k hk hsymm hrow (fun i => ‖b i‖)
theorem sum_comp_le_sum_of_injective {α β:Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (e:α -> β) (he:Function.Injective e)
    (g:β -> Real) (hg : ∀ b,0 <= g b) :
    ∑ a,g (e a) <= ∑ b,g b:=by
  have hsubset:Finset.univ.image e ⊆ (Finset.univ:Finset β):=by
    exact fun b hb => Finset.mem_univ b
  calc
    ∑ a,g (e a) = ∑ b ∈ Finset.univ.image e,g b :=
      (Finset.sum_image he.injOn).symm
    _ <= ∑ b,g b :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
        intro b hb hnot
        exact hg b)
end BombieriVinogradov.LargeSieve
end
end
section
namespace BombieriVinogradov.LargeSieve
theorem ratAbsLowerBound {D:Nat} (hD:0 < D) {z:Rat}
    (hzden:z.den <= D) (hz:Ne z 0) :
    (1:Real) / (D:Real) <= |(z:Real)| := by
  have hnumNat:1 <= z.num.natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hz))
  have hnum:(1:Real) <= |(z.num:Real)| := by
    calc
      (1:Real) <= (z.num.natAbs:Real):=by exact_mod_cast hnumNat
      _ = |(z.num:Real)| := by simp
  have hDReal:0 < (D:Real):=by exact_mod_cast hD
  have hdenReal:0 < (z.den:Real):=by exact_mod_cast z.den_pos
  have hrecip:(1:Real) / (D:Real) <= 1 / (z.den:Real):=by
    gcongr
  calc
    (1:Real) / (D:Real) <= 1 / (z.den:Real):=hrecip
    _ <= |(z.num:Real)| / (z.den:Real):=by gcongr
    _ = |(z:Real)| := by
      rw [Rat.cast_def,abs_div,abs_of_pos hdenReal]
theorem ratAbsSubLowerBound {Q:Nat} (hQ:0 < Q) {x y:Rat}
    (hx:x.den <= Q) (hy:y.den <= Q) (hxy:Ne x y) :
    (1:Real) / (Q:Real) ^ 2 <= |(x:Real) - (y:Real)| := by
  let z:Rat:=x - y
  have hz:Ne z 0:=sub_ne_zero.mpr hxy
  have hden:z.den <= x.den * y.den :=
    Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
  have hdenQ:z.den <= Q ^ 2:=by
    calc
      z.den <= x.den * y.den:=hden
      _ <= Q * Q:=Nat.mul_le_mul hx hy
      _ = Q ^ 2:=by ring
  simpa [z,Nat.cast_pow] using
    ratAbsLowerBound (D:=Q ^ 2) (Nat.pow_pos hQ) hdenQ hz
def ratCircleDistance (x y:Rat):Real :=
  min |(x:Real) - (y:Real)| (1 - |(x:Real) - (y:Real)|)
theorem ratCircleSeparation {Q:Nat} (hQ:0 < Q) {x y:Rat}
    (hx0:0 <= x) (hx1:x < 1) (hy0:0 <= y) (hy1:y < 1)
    (hxden:x.den <= Q) (hyden:y.den <= Q) (hxy:Ne x y) :
    (1:Real) / (Q:Real) ^ 2 <= ratCircleDistance x y:=by
  have hlinear:=ratAbsSubLowerBound hQ hxden hyden hxy
  have hsub_lt_one : |x - y| < (1:Rat):=by
    rw [abs_lt]
    constructor <;> linarith
  let w:Rat:=1 - |x - y|
  have hwpos:0 < w:=sub_pos.mpr hsub_lt_one
  have hwden:w.den <= Q ^ 2:=by
    have hxyden:(x - y).den <= Q ^ 2:=by
      apply Nat.le_trans
      · exact Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
      · simpa [pow_two] using Nat.mul_le_mul hxden hyden
    simpa [w] using hxyden
  have hcircular:(1:Real) / (Q:Real) ^ 2 <= |(w:Real)| := by
    simpa only [Nat.cast_pow] using
      ratAbsLowerBound (D:=Q ^ 2) (Nat.pow_pos hQ) hwden hwpos.ne'
  have hwcast : |(w:Real)| = 1 - |(x:Real) - (y:Real)| := by
    rw [abs_of_pos]
    · simp [w]
    · exact_mod_cast hwpos
  rw [ratCircleDistance,le_min_iff]
  exact And.intro hlinear (hwcast ▸ hcircular)
end BombieriVinogradov.LargeSieve
end
section
namespace BombieriVinogradov.LargeSieve
def unitFraction {q:Nat} (a:(ZMod q)ˣ):Rat :=
  (a.val.val:Rat) / (q:Rat)
theorem unitFraction_coprime {q:Nat} [NeZero q] (a:(ZMod q)ˣ) :
    Nat.Coprime a.val.val q:=by
  rw [← ZMod.isUnit_iff_coprime]
  simpa only [ZMod.natCast_zmod_val] using a.isUnit
theorem unitFraction_den {q:Nat} [NeZero q] (a:(ZMod q)ˣ) :
    (unitFraction a).den = q:=by
  have hqInt:(0:Int) < q:=by exact_mod_cast NeZero.pos q
  have hcInt:Nat.Coprime (a.val.val:Int).natAbs (q:Int).natAbs:=by
    change Nat.Coprime a.val.val q
    exact unitFraction_coprime a
  have hden:((unitFraction a).den:Int) = (q:Int):=by
    simpa [unitFraction] using Rat.den_div_eq_of_coprime hqInt hcInt
  exact Int.ofNat_inj.mp hden
theorem unitFraction_num {q:Nat} [NeZero q] (a:(ZMod q)ˣ) :
    (unitFraction a).num = (a.val.val:Int):=by
  have hqInt:(0:Int) < q:=by exact_mod_cast NeZero.pos q
  have hcInt:Nat.Coprime (a.val.val:Int).natAbs (q:Int).natAbs:=by
    change Nat.Coprime a.val.val q
    exact unitFraction_coprime a
  simpa [unitFraction] using Rat.num_div_eq_of_coprime hqInt hcInt
abbrev FareyIndex (Q:Nat) :=
  Sigma fun q:{q:Nat // q ∈ Finset.Icc 1 Q} => (ZMod q.1)ˣ
def fareyValue {Q:Nat} (i:FareyIndex Q):Rat :=
  unitFraction i.2
theorem fareyValue_den {Q:Nat} (i:FareyIndex Q) :
    (fareyValue i).den = i.1.1:=by
  let _ : NeZero i.1.1:=⟨Nat.ne_of_gt (Finset.mem_Icc.mp i.1.2).1⟩
  exact unitFraction_den i.2
theorem fareyValue_nonneg {Q:Nat} (i:FareyIndex Q) :
    0 <= fareyValue i:=by
  unfold fareyValue unitFraction
  positivity
theorem fareyValue_lt_one {Q:Nat} (i:FareyIndex Q) :
    fareyValue i < 1:=by
  let _ : NeZero i.1.1:=⟨Nat.ne_of_gt (Finset.mem_Icc.mp i.1.2).1⟩
  unfold fareyValue unitFraction
  rw [div_lt_one]
  · exact_mod_cast ZMod.val_lt i.2.val
  · exact_mod_cast NeZero.pos i.1.1
theorem fareyValue_injective (Q:Nat) :
    Function.Injective (fareyValue (Q:=Q)):=by
  intro x y hxy
  have hxpos:0 < x.1.1:=(Finset.mem_Icc.mp x.1.2).1
  have hypos:0 < y.1.1:=(Finset.mem_Icc.mp y.1.2).1
  let _ : NeZero x.1.1:=⟨hxpos.ne'⟩
  let _ : NeZero y.1.1:=⟨hypos.ne'⟩
  have hq:x.1.1 = y.1.1:=by
    calc
      x.1.1 = (fareyValue x).den:=(fareyValue_den x).symm
      _ = (fareyValue y).den:=congrArg Rat.den hxy
      _ = y.1.1:=fareyValue_den y
  cases x with
  | mk q a =>
      cases y with
      | mk r b =>
          simp only at hq
          have hqr:q = r:=Subtype.ext hq
          subst r
          have hnum:(a.val.val:Int) = (b.val.val:Int):=by
            calc
              (a.val.val:Int) = (unitFraction a).num:=(unitFraction_num a).symm
              _ = (unitFraction b).num:=congrArg Rat.num hxy
              _ = (b.val.val:Int):=unitFraction_num b
          have habNat:a.val.val = b.val.val:=Int.ofNat_inj.mp hnum
          have habZMod:a.val = b.val:=ZMod.val_injective q.1 habNat
          have hab:a = b:=Units.ext habZMod
          subst b
          rfl
theorem fareyValue_circle_separation {Q:Nat} (hQ:0 < Q)
    {x y:FareyIndex Q} (hxy:Ne x y) :
    (1:Real) / (Q:Real) ^ 2 <= ratCircleDistance (fareyValue x) (fareyValue y):=by
  apply ratCircleSeparation hQ
  · exact fareyValue_nonneg x
  · exact fareyValue_lt_one x
  · exact fareyValue_nonneg y
  · exact fareyValue_lt_one y
  · rw [fareyValue_den]
    exact (Finset.mem_Icc.mp x.1.2).2
  · rw [fareyValue_den]
    exact (Finset.mem_Icc.mp y.1.2).2
  · intro hvalue
    exact hxy (fareyValue_injective Q hvalue)
end BombieriVinogradov.LargeSieve
end
section
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
def additivePhase (x:Real):Complex :=
  circleMap 0 1 (2 * Real.pi * x)
@[simp]
theorem norm_additivePhase (x:Real) : ‖additivePhase x‖ = 1:=by
  simp [additivePhase]
theorem additivePhase_add (x y:Real) :
    additivePhase (x + y) = additivePhase x * additivePhase y:=by
  simpa [additivePhase,mul_add] using
    (circleMap_zero_mul 1 1 (2 * Real.pi * x) (2 * Real.pi * y)).symm
theorem additivePhase_nat_mul (n:Nat) (x:Real) :
    additivePhase ((n:Real) * x) = additivePhase x ^ n:=by
  rw [additivePhase,additivePhase,circleMap_zero,circleMap_zero]
  norm_num
  rw [← Complex.exp_nat_mul]
  congr 1
  ring
@[simp]
theorem additivePhase_one:additivePhase 1 = 1:=by
  simp [additivePhase,circleMap_zero,Complex.exp_two_pi_mul_I]
@[simp]
theorem additivePhase_nat (n:Nat):additivePhase (n:Real) = 1:=by
  calc
    additivePhase (n:Real) = additivePhase ((n:Real) * 1):=by simp
    _ = additivePhase 1 ^ n:=additivePhase_nat_mul n 1
    _ = 1:=by simp
@[simp]
theorem conj_additivePhase (x:Real) :
    conj (additivePhase x) = additivePhase (-x):=by
  rw [additivePhase,additivePhase,conj_circleMap_zero]
  congr 2
  ring
def phaseSum (N:Nat) (x:Real):Complex :=
  ∑ j ∈ range N,additivePhase ((j:Real) * x)
theorem conj_phaseSum (N:Nat) (x:Real) :
    conj (phaseSum N x) = phaseSum N (-x):=by
  simp [phaseSum,conj_additivePhase]
theorem phaseSum_one_sub (N:Nat) (x:Real) :
    phaseSum N (1 - x) = conj (phaseSum N x):=by
  rw [phaseSum,phaseSum]
  simp_rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    additivePhase ((j:Real) * (1 - x)) =
        additivePhase ((j:Real) + (-((j:Real) * x))):=by
      congr 1
      ring
    _ = additivePhase (j:Real) * additivePhase (-((j:Real) * x)) :=
      additivePhase_add _ _
    _ = 1 * conj (additivePhase ((j:Real) * x)):=by
      rw [additivePhase_nat,conj_additivePhase]
    _ = conj (additivePhase ((j:Real) * x)):=one_mul _
@[simp]
theorem norm_phaseSum_neg (N:Nat) (x:Real) :
    ‖phaseSum N (-x)‖ = ‖phaseSum N x‖ := by
  rw [← conj_phaseSum]
  exact norm_conj _
@[simp]
theorem norm_phaseSum_one_sub (N:Nat) (x:Real) :
    ‖phaseSum N (1 - x)‖ = ‖phaseSum N x‖ := by
  rw [phaseSum_one_sub]
  exact norm_conj _
@[simp]
theorem norm_phaseSum_abs (N:Nat) (x:Real) :
    ‖phaseSum N |x|‖ = ‖phaseSum N x‖ := by
  by_cases hx:0 <= x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx),norm_phaseSum_neg]
def phaseDistance (x:Real):Real:=min |x| (1 - |x|)
theorem phaseDistance_pos {x:Real} (hx0:Ne x 0) (hx1 : |x| < 1) :
    0 < phaseDistance x:=by
  rw [phaseDistance,lt_min_iff]
  exact And.intro (abs_pos.mpr hx0) (sub_pos.mpr hx1)
def fejerKernel (N:Nat) (x:Real):Real :=
  (2 / (N:Real)) * ‖phaseSum N x‖ ^ 2
@[simp]
theorem fejerKernel_neg (N:Nat) (x:Real) :
    fejerKernel N (-x) = fejerKernel N x:=by
  unfold fejerKernel
  rw [norm_phaseSum_neg]
theorem fejerKernel_nonneg (N:Nat) (x:Real) :
    0 <= fejerKernel N x:=by
  unfold fejerKernel
  positivity
@[simp]
theorem fejerKernel_zero (x:Real):fejerKernel 0 x = 0:=by
  simp [fejerKernel]
theorem norm_phaseSum_le (N:Nat) (x:Real) :
    ‖phaseSum N x‖ <= N:=by
  calc
    ‖phaseSum N x‖ <= ∑ j ∈ range N, ‖additivePhase ((j:Real) * x)‖ :=
      norm_sum_le _ _
    _ = N:=by simp
theorem fejerKernel_le (N:Nat) (x:Real) :
    fejerKernel N x <= 2 * N:=by
  by_cases hN:N = 0
  · simp [hN]
  have hNpos:(0:Real) < N:=by exact_mod_cast Nat.pos_of_ne_zero hN
  have hsq : ‖phaseSum N x‖ ^ 2 <= (N:Real) ^ 2:=by
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_phaseSum_le N x) 2
  calc
    fejerKernel N x <= (2 / (N:Real)) * (N:Real) ^ 2:=by
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 2 * N:=by field_simp
theorem phaseSum_eq_geom (N:Nat) (x:Real) :
    phaseSum N x = ∑ j ∈ range N,additivePhase x ^ j:=by
  apply Finset.sum_congr rfl
  intro j hj
  exact additivePhase_nat_mul j x
theorem phaseSum_mul_sub_one (N:Nat) (x:Real) :
    phaseSum N x * (additivePhase x - 1) = additivePhase x ^ N - 1:=by
  rw [phaseSum_eq_geom]
  exact geom_sum_mul (additivePhase x) N
theorem norm_additivePhase_sub_one_lower {x:Real}
    (hx0:0 <= x) (hx:x <= 1 / 2) :
    4 * x <= ‖additivePhase x - 1‖ := by
  have hpix0:0 <= Real.pi * x:=mul_nonneg Real.pi_pos.le hx0
  have hpix : |Real.pi * x| <= Real.pi / 2:=by
    rw [abs_of_nonneg hpix0]
    nlinarith [Real.pi_pos]
  have hsin:=Real.mul_abs_le_abs_sin hpix
  rw [abs_of_nonneg hpix0] at hsin
  rw [additivePhase,circleMap_zero]
  norm_num
  have harg:(2:Complex) * Real.pi * x * I =
      I * ((2 * Real.pi * x:Real):Complex):=by
    push_cast
    ring
  rw [harg,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * Real.pi * x) / 2 = Real.pi * x by ring]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num:(0:Real) <= 2)]
  have hcancel:2 / Real.pi * (Real.pi * x) = 2 * x:=by
    field_simp [Real.pi_ne_zero]
  nlinarith [Real.pi_pos]
theorem norm_phaseSum_le_inv {N:Nat} {x:Real}
    (hx0:0 < x) (hx:x <= 1 / 2) :
    ‖phaseSum N x‖ <= 1 / (2 * x):=by
  have hden:=norm_additivePhase_sub_one_lower hx0.le hx
  have hgeom:=congrArg norm (phaseSum_mul_sub_one N x)
  rw [norm_mul] at hgeom
  have hright : ‖additivePhase x ^ N - 1‖ <= 2:=by
    calc
      ‖additivePhase x ^ N - 1‖ <=
          ‖additivePhase x ^ N‖ + ‖(1:Complex)‖ := norm_sub_le _ _
      _ = 2:=by norm_num [norm_additivePhase]
  have hprod : ‖phaseSum N x‖ * ‖additivePhase x - 1‖ <= 2:=by
    rw [hgeom]
    exact hright
  have hscaled : ‖phaseSum N x‖ * (4 * x) <= 2:=by
    calc
      ‖phaseSum N x‖ * (4 * x) <=
          ‖phaseSum N x‖ * ‖additivePhase x - 1‖ :=
        mul_le_mul_of_nonneg_left hden (norm_nonneg _)
      _ <= 2:=hprod
  have htwo : ‖phaseSum N x‖ * (2 * x) <= 1:=by
    nlinarith [norm_nonneg (phaseSum N x)]
  exact (le_div_iff₀ (mul_pos (by norm_num) hx0)).2 htwo
theorem norm_phaseSum_le_phaseDistance {N:Nat} {x:Real}
    (hx0:Ne x 0) (hx1 : |x| < 1) :
    ‖phaseSum N x‖ <= 1 / (2 * phaseDistance x):=by
  have habs0:0 < |x| := abs_pos.mpr hx0
  by_cases hhalf : |x| <= 1 / 2
  · have hmin:min |x| (1 - |x|) = |x| := min_eq_left (by linarith)
    calc
      ‖phaseSum N x‖ = ‖phaseSum N |x|‖ := (norm_phaseSum_abs N x).symm
      _ <= 1 / (2 * |x|):=norm_phaseSum_le_inv habs0 hhalf
      _ = 1 / (2 * phaseDistance x):=by rw [phaseDistance,hmin]
  · have hhalf':1 - |x| <= 1 / 2:=by linarith
    have hcomp0:0 < 1 - |x| := sub_pos.mpr hx1
    have hmin:min |x| (1 - |x|) = 1 - |x| := min_eq_right (by linarith)
    calc
      ‖phaseSum N x‖ = ‖phaseSum N |x|‖ := (norm_phaseSum_abs N x).symm
      _ = ‖phaseSum N (1 - |x|)‖ := (norm_phaseSum_one_sub N |x|).symm
      _ <= 1 / (2 * (1 - |x|)):=norm_phaseSum_le_inv hcomp0 hhalf'
      _ = 1 / (2 * phaseDistance x):=by rw [phaseDistance,hmin]
theorem fejerKernel_le_inv_phaseDistance {N:Nat} (hN:0 < N)
    {x:Real} (hx0:Ne x 0) (hx1 : |x| < 1) :
    fejerKernel N x <= 1 / (2 * (N:Real) * phaseDistance x ^ 2):=by
  have hdist:=phaseDistance_pos hx0 hx1
  have hnorm:=norm_phaseSum_le_phaseDistance (N:=N) hx0 hx1
  have hsq : ‖phaseSum N x‖ ^ 2 <= (1 / (2 * phaseDistance x)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  unfold fejerKernel
  calc
    2 / (N:Real) * ‖phaseSum N x‖ ^ 2 <=
        2 / (N:Real) * (1 / (2 * phaseDistance x)) ^ 2:=by
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / (2 * (N:Real) * phaseDistance x ^ 2):=by
      field_simp [Nat.ne_of_gt hN,ne_of_gt hdist]
theorem fejerKernel_rat_sub_le {N:Nat} (hN:0 < N)
    {x y:Rat} (hx0:0 <= x) (hx1:x < 1)
    (hy0:0 <= y) (hy1:y < 1) (hxy:Ne x y) :
    fejerKernel N ((x:Real) - (y:Real)) <=
      1 / (2 * (N:Real) * ratCircleDistance x y ^ 2):=by
  have hx0':(0:Real) <= x:=by exact_mod_cast hx0
  have hx1':(x:Real) < 1:=by exact_mod_cast hx1
  have hy0':(0:Real) <= y:=by exact_mod_cast hy0
  have hy1':(y:Real) < 1:=by exact_mod_cast hy1
  have hcast:Ne (x:Real) (y:Real):=by exact_mod_cast hxy
  have hsub:Ne ((x:Real) - (y:Real)) 0:=sub_ne_zero.mpr hcast
  have habs : |(x:Real) - (y:Real)| < 1:=by
    rw [abs_lt]
    constructor <;> linarith
  exact fejerKernel_le_inv_phaseDistance hN hsub habs
end BombieriVinogradov.LargeSieve
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
def packingBin (delta x:Real):Nat:=Nat.floor (x / delta)
theorem abs_sub_lt_of_packingBin_eq {delta x y:Real} (hdelta:0 < delta)
    (hx:0 <= x) (hy:0 <= y)
    (hbin:packingBin delta x = packingBin delta y) :
    |x - y| < delta:=by
  have hxq0:0 <= x / delta:=div_nonneg hx hdelta.le
  have hyq0:0 <= y / delta:=div_nonneg hy hdelta.le
  have hxlo:((packingBin delta x:Nat):Real) <= x / delta :=
    Nat.floor_le hxq0
  have hxhi:x / delta < (packingBin delta x:Nat) + 1 :=
    Nat.lt_floor_add_one _
  have hylo:((packingBin delta y:Nat):Real) <= y / delta :=
    Nat.floor_le hyq0
  have hyhi:y / delta < (packingBin delta y:Nat) + 1 :=
    Nat.lt_floor_add_one _
  have hxyq:x / delta - y / delta < 1:=by
    rw [hbin] at hxhi
    linarith
  have hyxq:y / delta - x / delta < 1:=by
    rw [hbin] at hxlo
    linarith
  have hxy:x - y < delta:=by
    rw [← sub_div] at hxyq
    exact (div_lt_one hdelta).mp hxyq
  have hyx:y - x < delta:=by
    rw [← sub_div] at hyxq
    exact (div_lt_one hdelta).mp hyxq
  rw [abs_lt]
  exact And.intro (by linarith) hxy
def fejerRankMajorant (N:Nat) (delta:Real) (k:Nat):Real :=
  if k = 0 then 0
  else min (2 * (N:Real))
    (1 / (2 * (N:Real) * ((k:Real) * delta) ^ 2))
theorem fejerRankMajorant_nonneg {N:Nat} (hN:0 < N)
    {delta:Real} (hdelta:0 < delta) (k:Nat) :
    0 <= fejerRankMajorant N delta k:=by
  rw [fejerRankMajorant]
  split_ifs
  · exact le_rfl
  · rw [le_min_iff]
    exact And.intro (by positivity) (by positivity)
theorem fejerRankMajorant_le_diagonal (N:Nat) (delta:Real) (k:Nat) :
    fejerRankMajorant N delta k <= 2 * (N:Real):=by
  rw [fejerRankMajorant]
  split_ifs
  · positivity
  · exact min_le_left _ _
theorem fejerRankMajorant_le_inv {N k:Nat} (hN:0 < N) (hk:Ne k 0)
    {delta:Real} (hdelta:0 < delta) :
    fejerRankMajorant N delta k <=
      (1 / (2 * (N:Real) * delta ^ 2)) * (((k:Real) ^ 2)⁻¹):=by
  rw [fejerRankMajorant,if_neg hk]
  calc
    min (2 * (N:Real))
        (1 / (2 * (N:Real) * ((k:Real) * delta) ^ 2)) <=
      1 / (2 * (N:Real) * ((k:Real) * delta) ^ 2):=min_le_right _ _
    _ = (1 / (2 * (N:Real) * delta ^ 2)) * (((k:Real) ^ 2)⁻¹):=by
      field_simp [Nat.ne_of_gt hN,hk,ne_of_gt hdelta]
theorem sum_fejerRankMajorant_le {N:Nat} (hN:0 < N)
    {delta:Real} (hdelta:0 < delta) (K:Nat) :
    ∑ k ∈ range K,fejerRankMajorant N delta k <=
      4 * (N:Real) + 5 / (2 * delta):=by
  let a:Real:=1 / ((N:Real) * delta)
  let A:Nat:=Nat.ceil a
  have ha0:0 < a:=by simp [a]; positivity
  have hAone:1 <= A:=Nat.one_le_ceil_iff.mpr ha0
  have hAne:Ne A 0:=Nat.ne_of_gt (Nat.zero_lt_one.trans_le hAone)
  have hApos:(0:Real) < A:=by exact_mod_cast hAone
  have hAle:a <= (A:Real):=Nat.le_ceil a
  have hAlt:(A:Real) < a + 1:=Nat.ceil_lt_add_one ha0.le
  let head:Finset Nat:=(range K).filter fun k => k <= A
  let tail:Finset Nat:=(range K).filter fun k => ¬k <= A
  have hhead_subset:head ⊆ range (A + 1):=by
    intro k hk
    simp only [head,mem_filter] at hk
    exact mem_range.mpr (Nat.lt_succ_iff.mpr hk.2)
  have hhead_card:(head.card:Real) <= A + 1:=by
    have hcardNat:head.card <= A + 1:=by
      simpa using Finset.card_le_card hhead_subset
    exact_mod_cast hcardNat
  have hhead : ∑ k ∈ head,fejerRankMajorant N delta k <=
      2 * (N:Real) * (A + 1):=by
    calc
      ∑ k ∈ head,fejerRankMajorant N delta k <=
          ∑ k ∈ head,2 * (N:Real) :=
        Finset.sum_le_sum fun k hk => fejerRankMajorant_le_diagonal N delta k
      _ = head.card * (2 * (N:Real)):=by simp
      _ <= 2 * (N:Real) * (A + 1):=by
        nlinarith
  have hhead_final : ∑ k ∈ head,fejerRankMajorant N delta k <=
      4 * (N:Real) + 2 / delta:=by
    apply hhead.trans
    have hAone':(A:Real) + 1 <= a + 2:=by linarith
    calc
      2 * (N:Real) * ((A:Real) + 1) <=
          2 * (N:Real) * (a + 2):=by gcongr
      _ = 4 * (N:Real) + 2 / delta:=by
        dsimp [a]
        field_simp [Nat.ne_of_gt hN,ne_of_gt hdelta]
        ring
  have htail_subset:tail ⊆ Ioc A (max A K):=by
    intro k hk
    simp only [tail,mem_filter,mem_range] at hk
    exact mem_Ioc.mpr ⟨Nat.lt_of_not_ge hk.2,(Nat.le_of_lt hk.1).trans (le_max_right _ _)⟩
  have htail_inv : ∑ k ∈ tail,(((k:Real) ^ 2)⁻¹) <= ((A:Real)⁻¹):=by
    calc
      ∑ k ∈ tail,(((k:Real) ^ 2)⁻¹) <=
          ∑ k ∈ Ioc A (max A K),(((k:Real) ^ 2)⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg htail_subset (by
          intro k hk hnot
          positivity)
      _ <= (A:Real)⁻¹ - (((max A K:Nat):Real)⁻¹) :=
        sum_Ioc_inv_sq_le_sub hAne (le_max_left _ _)
      _ <= (A:Real)⁻¹:=by
        exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  have htail : ∑ k ∈ tail,fejerRankMajorant N delta k <=
      (1 / (2 * (N:Real) * delta ^ 2)) * ((A:Real)⁻¹):=by
    calc
      ∑ k ∈ tail,fejerRankMajorant N delta k <=
          ∑ k ∈ tail,
            (1 / (2 * (N:Real) * delta ^ 2)) * (((k:Real) ^ 2)⁻¹):=by
        apply Finset.sum_le_sum
        intro k hk
        have hkA:A < k:=by
          simp only [tail,mem_filter] at hk
          exact Nat.lt_of_not_ge hk.2
        have hk0:Ne k 0:=by omega
        exact fejerRankMajorant_le_inv hN hk0 hdelta
      _ = (1 / (2 * (N:Real) * delta ^ 2)) *
          ∑ k ∈ tail,(((k:Real) ^ 2)⁻¹):=by rw [Finset.mul_sum]
      _ <= (1 / (2 * (N:Real) * delta ^ 2)) * ((A:Real)⁻¹):=by
        gcongr
  have hAinv:((A:Real)⁻¹) <= (N:Real) * delta:=by
    apply (inv_le_iff_one_le_mul₀ hApos).2
    have hmul:=mul_le_mul_of_nonneg_left hAle
      (mul_nonneg (Nat.cast_nonneg N) hdelta.le)
    have hcancel:(N:Real) * delta * a = 1:=by
      dsimp [a]
      field_simp [Nat.ne_of_gt hN,ne_of_gt hdelta]
    nlinarith
  have htail_final : ∑ k ∈ tail,fejerRankMajorant N delta k <=
      1 / (2 * delta):=by
    apply htail.trans
    calc
      (1 / (2 * (N:Real) * delta ^ 2)) * ((A:Real)⁻¹) <=
          (1 / (2 * (N:Real) * delta ^ 2)) * ((N:Real) * delta):=by
        gcongr
      _ = 1 / (2 * delta):=by
        field_simp [Nat.ne_of_gt hN,ne_of_gt hdelta]
  have hsplit:=Finset.sum_filter_add_sum_filter_not
    (range K) (fun k => k <= A) (fejerRankMajorant N delta)
  change (∑ k ∈ head,fejerRankMajorant N delta k) +
      (∑ k ∈ tail,fejerRankMajorant N delta k) =
        ∑ k ∈ range K,fejerRankMajorant N delta k at hsplit
  calc
    ∑ k ∈ range K,fejerRankMajorant N delta k =
        (∑ k ∈ head,fejerRankMajorant N delta k) +
          (∑ k ∈ tail,fejerRankMajorant N delta k):=hsplit.symm
    _ <= (4 * (N:Real) + 2 / delta) + 1 / (2 * delta) :=
      add_le_add hhead_final htail_final
    _ = 4 * (N:Real) + 5 / (2 * delta):=by ring
theorem sum_le_sum_range_of_injective {ι:Type*} [DecidableEq ι]
    (s:Finset ι) (e:ι -> Nat) (K:Nat)
    (he : ∀ i ∈ s,e i < K) (hinj:Set.InjOn e (s:Set ι))
    (g:Nat -> Real) (hg : ∀ k,0 <= g k)
    (w:ι -> Real) (hw : ∀ i ∈ s,w i <= g (e i)) :
    ∑ i ∈ s,w i <= ∑ k ∈ range K,g k:=by
  have hsubset:s.image e ⊆ range K:=by
    intro k hk
    rw [mem_image] at hk
    obtain ⟨i,hi,rfl⟩:=hk
    exact mem_range.mpr (he i hi)
  calc
    ∑ i ∈ s,w i <= ∑ i ∈ s,g (e i) :=
      Finset.sum_le_sum fun i hi => hw i hi
    _ = ∑ k ∈ s.image e,g k:=(Finset.sum_image hinj).symm
    _ <= ∑ k ∈ range K,g k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
        intro k hk hnot
        exact hg k)
theorem packedFejerSum {ι:Type*} [DecidableEq ι]
    {N:Nat} (hN:0 < N) {delta:Real} (hdelta:0 < delta)
    (s:Finset ι) (d:ι -> Real)
    (hd0 : ∀ i ∈ s,delta <= d i) (hd1 : ∀ i ∈ s,d i < 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s,Ne i j -> delta <= |d i - d j|)
    (w:ι -> Real)
    (hw : ∀ i ∈ s,w i <=
      min (2 * (N:Real)) (1 / (2 * (N:Real) * d i ^ 2))) :
    ∑ i ∈ s,w i <= 4 * (N:Real) + 5 / (2 * delta):=by
  let e:ι -> Nat:=fun i => packingBin delta (d i)
  let K:Nat:=Nat.ceil (1 / delta)
  have hdnonneg : ∀ i ∈ s,0 <= d i:=by
    intro i hi
    exact hdelta.le.trans (hd0 i hi)
  have heinj:Set.InjOn e (s:Set ι):=by
    intro i hi j hj heq
    by_contra hij
    have hlt:=abs_sub_lt_of_packingBin_eq hdelta
      (hdnonneg i hi) (hdnonneg j hj) heq
    exact (not_lt_of_ge (hsep i hi j hj hij)) hlt
  have heK : ∀ i ∈ s,e i < K:=by
    intro i hi
    apply Nat.floor_lt_ceil_of_lt_of_pos
    · exact (div_lt_div_iff_of_pos_right hdelta).2 (hd1 i hi)
    · positivity
  have hweight : ∀ i ∈ s,w i <= fejerRankMajorant N delta (e i):=by
    intro i hi
    have hquot:((1:Nat):Real) <= d i / delta :=
      (le_div_iff₀ hdelta).2 (by simpa using hd0 i hi)
    have heone:1 <= e i:=Nat.le_floor hquot
    have he0:Ne (e i) 0:=Nat.ne_of_gt (Nat.zero_lt_one.trans_le heone)
    have hfloor:((e i:Nat):Real) <= d i / delta :=
      Nat.floor_le (div_nonneg (hdnonneg i hi) hdelta.le)
    have helower:(e i:Real) * delta <= d i:=by
      have hmul:=mul_le_mul_of_nonneg_right hfloor hdelta.le
      rwa [div_mul_cancel₀ _ (ne_of_gt hdelta)] at hmul
    apply (hw i hi).trans
    rw [fejerRankMajorant,if_neg he0]
    apply min_le_min le_rfl
    apply one_div_le_one_div_of_le
    · positivity
    · have hesq:((e i:Real) * delta) ^ 2 <= d i ^ 2:=by
        exact pow_le_pow_left₀ (by positivity) helower 2
      nlinarith [show (0:Real) < N by exact_mod_cast hN]
  calc
    ∑ i ∈ s,w i <= ∑ k ∈ range K,fejerRankMajorant N delta k :=
      sum_le_sum_range_of_injective s e K heK heinj
        (fejerRankMajorant N delta)
        (fejerRankMajorant_nonneg hN hdelta) w hweight
    _ <= 4 * (N:Real) + 5 / (2 * delta) :=
      sum_fejerRankMajorant_le hN hdelta K
end BombieriVinogradov.LargeSieve
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
theorem fareyFejerSubsum {Q N:Nat} (hQ:0 < Q) (hN:0 < N)
    (x:FareyIndex Q) (s:Finset (FareyIndex Q)) (d:FareyIndex Q -> Real)
    (hdist : ∀ y ∈ s,ratCircleDistance (fareyValue x) (fareyValue y) = d y)
    (hdlt : ∀ y ∈ s,d y < 1)
    (hdiff : ∀ y ∈ s, ∀ z ∈ s,
      |d y - d z| = |(fareyValue y:Real) - (fareyValue z:Real)|)
    (hne : ∀ y ∈ s,Ne x y) :
    ∑ y ∈ s,
        fejerKernel N ((fareyValue x:Real) - (fareyValue y:Real)) <=
      4 * (N:Real) + 5 / (2 * ((1:Real) / (Q:Real) ^ 2)):=by
  let delta:Real:=(1:Real) / (Q:Real) ^ 2
  have hdelta:0 < delta:=by
    dsimp [delta]
    positivity
  apply packedFejerSum hN hdelta s d
  · intro y hy
    rw [← hdist y hy]
    exact fareyValue_circle_separation hQ (hne y hy)
  · exact hdlt
  · intro y hy z hz hyz
    calc
      delta <= ratCircleDistance (fareyValue y) (fareyValue z) :=
        fareyValue_circle_separation hQ hyz
      _ <= |(fareyValue y:Real) - (fareyValue z:Real)| := by
        exact min_le_left _ _
      _ = |d y - d z| := (hdiff y hy z hz).symm
  · intro y hy
    rw [le_min_iff]
    constructor
    · exact fejerKernel_le N _
    · have hvalue:Ne (fareyValue x) (fareyValue y):=by
        intro hxy
        exact hne y hy (fareyValue_injective Q hxy)
      have hinv:=fejerKernel_rat_sub_le hN
          (fareyValue_nonneg x) (fareyValue_lt_one x)
          (fareyValue_nonneg y) (fareyValue_lt_one y) hvalue
      rwa [hdist y hy] at hinv
def fareyIndices (Q:Nat):Finset (FareyIndex Q) :=
  (Icc 1 Q).attach.sigma fun q => by
    letI:Fintype (ZMod q.1)ˣ:=Fintype.ofFinite _
    exact Finset.univ
@[simp]
theorem mem_fareyIndices {Q:Nat} (x:FareyIndex Q):x ∈ fareyIndices Q:=by
  rcases x with ⟨q,a⟩
  simp [fareyIndices]
def fareyRightNear {Q:Nat} (x:FareyIndex Q):Finset (FareyIndex Q) :=
  (fareyIndices Q).filter fun y =>
    (fareyValue x:Real) < (fareyValue y:Real) ∧
      (fareyValue y:Real) - (fareyValue x:Real) <= 1 / 2
def fareyRightFar {Q:Nat} (x:FareyIndex Q):Finset (FareyIndex Q) :=
  (fareyIndices Q).filter fun y =>
    (fareyValue x:Real) < (fareyValue y:Real) ∧
      1 / 2 < (fareyValue y:Real) - (fareyValue x:Real)
def fareyLeftNear {Q:Nat} (x:FareyIndex Q):Finset (FareyIndex Q) :=
  (fareyIndices Q).filter fun y =>
    (fareyValue y:Real) < (fareyValue x:Real) ∧
      (fareyValue x:Real) - (fareyValue y:Real) <= 1 / 2
def fareyLeftFar {Q:Nat} (x:FareyIndex Q):Finset (FareyIndex Q) :=
  (fareyIndices Q).filter fun y =>
    (fareyValue y:Real) < (fareyValue x:Real) ∧
      1 / 2 < (fareyValue x:Real) - (fareyValue y:Real)
theorem fareyRightNear_disjoint_rightFar {Q:Nat} (x:FareyIndex Q) :
    Disjoint (fareyRightNear x) (fareyRightFar x):=by
  rw [Finset.disjoint_left]
  intro y hyNear hyFar
  simp only [fareyRightNear,fareyRightFar,mem_filter] at hyNear hyFar
  linarith [hyNear.2.2,hyFar.2.2]
theorem fareyLeftNear_disjoint_leftFar {Q:Nat} (x:FareyIndex Q) :
    Disjoint (fareyLeftNear x) (fareyLeftFar x):=by
  rw [Finset.disjoint_left]
  intro y hyNear hyFar
  simp only [fareyLeftNear,fareyLeftFar,mem_filter] at hyNear hyFar
  linarith [hyNear.2.2,hyFar.2.2]
theorem fareyRight_disjoint_left {Q:Nat} (x:FareyIndex Q) :
    Disjoint (fareyRightNear x ∪ fareyRightFar x)
      (fareyLeftNear x ∪ fareyLeftFar x):=by
  rw [Finset.disjoint_left]
  intro y hyRight hyLeft
  simp only [mem_union] at hyRight hyLeft
  rcases hyRight with hyNear | hyFar
  · rcases hyLeft with hzNear | hzFar
    · simp only [fareyRightNear,fareyLeftNear,mem_filter] at hyNear hzNear
      linarith [hyNear.2.1,hzNear.2.1]
    · simp only [fareyRightNear,fareyLeftFar,mem_filter] at hyNear hzFar
      linarith [hyNear.2.1,hzFar.2.1]
  · rcases hyLeft with hzNear | hzFar
    · simp only [fareyRightFar,fareyLeftNear,mem_filter] at hyFar hzNear
      linarith [hyFar.2.1,hzNear.2.1]
    · simp only [fareyRightFar,fareyLeftFar,mem_filter] at hyFar hzFar
      linarith [hyFar.2.1,hzFar.2.1]
theorem fareyOffdiag_partition {Q:Nat} (x:FareyIndex Q) :
    (fareyIndices Q).erase x =
      (fareyRightNear x ∪ fareyRightFar x) ∪
        (fareyLeftNear x ∪ fareyLeftFar x):=by
  ext y
  simp only [mem_erase,mem_fareyIndices,and_true,mem_union,
    fareyRightNear,fareyRightFar,fareyLeftNear,fareyLeftFar,mem_filter]
  constructor
  · intro hy
    have hvalue:Ne (fareyValue y:Real) (fareyValue x:Real):=by
      intro hxy
      have hrat:fareyValue y = fareyValue x:=by exact_mod_cast hxy
      exact hy (fareyValue_injective Q hrat)
    rcases lt_or_gt_of_ne hvalue with hyx | hxy
    · by_cases hhalf:(fareyValue x:Real) - (fareyValue y:Real) <= 1 / 2
      · exact Or.inr (Or.inl ⟨trivial,hyx,hhalf⟩)
      · exact Or.inr (Or.inr ⟨trivial,hyx,lt_of_not_ge hhalf⟩)
    · by_cases hhalf:(fareyValue y:Real) - (fareyValue x:Real) <= 1 / 2
      · exact Or.inl (Or.inl ⟨trivial,hxy,hhalf⟩)
      · exact Or.inl (Or.inr ⟨trivial,hxy,lt_of_not_ge hhalf⟩)
  · intro hy
    rcases hy with (⟨_, hxy, _⟩ | ⟨_, hxy, _⟩) |
      (⟨_, hyx, _⟩ | ⟨_, hyx, _⟩)
    · exact fun heq => by subst y; exact lt_irrefl _ hxy
    · exact fun heq => by subst y; exact lt_irrefl _ hxy
    · exact fun heq => by subst y; exact lt_irrefl _ hyx
    · exact fun heq => by subst y; exact lt_irrefl _ hyx
theorem fareyRightNear_sum {Q N:Nat} (hQ:0 < Q) (hN:0 < N)
    (x:FareyIndex Q) :
    ∑ y ∈ fareyRightNear x,
        fejerKernel N ((fareyValue x:Real) - (fareyValue y:Real)) <=
      4 * (N:Real) + 5 / (2 * ((1:Real) / (Q:Real) ^ 2)):=by
  apply fareyFejerSubsum hQ hN x (fareyRightNear x)
    (fun y => (fareyValue y:Real) - (fareyValue x:Real))
  · intro y hy
    simp only [fareyRightNear,mem_filter] at hy
    rw [ratCircleDistance]
    have habs : |(fareyValue x:Real) - (fareyValue y:Real)| =
        (fareyValue y:Real) - (fareyValue x:Real):=by
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hy.2.1)),neg_sub]
    rw [habs,min_eq_left]
    linarith [hy.2.2]
  · intro y hy
    simp only [fareyRightNear,mem_filter] at hy
    have hx0:(0:Real) <= fareyValue x:=by
      exact_mod_cast fareyValue_nonneg x
    have hy1:(fareyValue y:Real) < 1:=by
      exact_mod_cast fareyValue_lt_one y
    linarith
  · intro y hy z hz
    congr 1
    ring
  · intro y hy hxy
    subst y
    simp only [fareyRightNear,mem_filter] at hy
    exact (lt_irrefl _ hy.2.1)
theorem fareyRightFar_sum {Q N:Nat} (hQ:0 < Q) (hN:0 < N)
    (x:FareyIndex Q) :
    ∑ y ∈ fareyRightFar x,
        fejerKernel N ((fareyValue x:Real) - (fareyValue y:Real)) <=
      4 * (N:Real) + 5 / (2 * ((1:Real) / (Q:Real) ^ 2)):=by
  apply fareyFejerSubsum hQ hN x (fareyRightFar x)
    (fun y => 1 - ((fareyValue y:Real) - (fareyValue x:Real)))
  · intro y hy
    simp only [fareyRightFar,mem_filter] at hy
    rw [ratCircleDistance]
    have habs : |(fareyValue x:Real) - (fareyValue y:Real)| =
        (fareyValue y:Real) - (fareyValue x:Real):=by
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hy.2.1)),neg_sub]
    rw [habs,min_eq_right]
    linarith [hy.2.2]
  · intro y hy
    simp only [fareyRightFar,mem_filter] at hy
    linarith [hy.2.1]
  · intro y hy z hz
    rw [show
      (1 - ((fareyValue y:Real) - (fareyValue x:Real))) -
          (1 - ((fareyValue z:Real) - (fareyValue x:Real))) =
        -((fareyValue y:Real) - (fareyValue z:Real)) by ring,abs_neg]
  · intro y hy hxy
    subst y
    simp only [fareyRightFar,mem_filter] at hy
    exact (lt_irrefl _ hy.2.1)
theorem fareyLeftNear_sum {Q N:Nat} (hQ:0 < Q) (hN:0 < N)
    (x:FareyIndex Q) :
    ∑ y ∈ fareyLeftNear x,
        fejerKernel N ((fareyValue x:Real) - (fareyValue y:Real)) <=
      4 * (N:Real) + 5 / (2 * ((1:Real) / (Q:Real) ^ 2)):=by
  apply fareyFejerSubsum hQ hN x (fareyLeftNear x)
    (fun y => (fareyValue x:Real) - (fareyValue y:Real))
  · intro y hy
    simp only [fareyLeftNear,mem_filter] at hy
    rw [ratCircleDistance]
    have habs : |(fareyValue x:Real) - (fareyValue y:Real)| =
        (fareyValue x:Real) - (fareyValue y:Real):=by
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hy.2.1))]
    rw [habs,min_eq_left]
    linarith [hy.2.2]
  · intro y hy
    simp only [fareyLeftNear,mem_filter] at hy
    have hx1:(fareyValue x:Real) < 1:=by
      exact_mod_cast fareyValue_lt_one x
    have hy0:(0:Real) <= fareyValue y:=by
      exact_mod_cast fareyValue_nonneg y
    linarith
  · intro y hy z hz
    rw [show
      ((fareyValue x:Real) - (fareyValue y:Real)) -
          ((fareyValue x:Real) - (fareyValue z:Real)) =
        -((fareyValue y:Real) - (fareyValue z:Real)) by ring,abs_neg]
  · intro y hy hxy
    subst y
    simp only [fareyLeftNear,mem_filter] at hy
    exact (lt_irrefl _ hy.2.1)
theorem fareyLeftFar_sum {Q N:Nat} (hQ:0 < Q) (hN:0 < N)
    (x:FareyIndex Q) :
    ∑ y ∈ fareyLeftFar x,
        fejerKernel N ((fareyValue x:Real) - (fareyValue y:Real)) <=
      4 * (N:Real) + 5 / (2 * ((1:Real) / (Q:Real) ^ 2)):=by
  apply fareyFejerSubsum hQ hN x (fareyLeftFar x)
    (fun y => 1 - ((fareyValue x:Real) - (fareyValue y:Real)))
  · intro y hy
    simp only [fareyLeftFar,mem_filter] at hy
    rw [ratCircleDistance]
    have habs : |(fareyValue x:Real) - (fareyValue y:Real)| =
        (fareyValue x:Real) - (fareyValue y:Real):=by
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hy.2.1))]
    rw [habs,min_eq_right]
    linarith [hy.2.2]
  · intro y hy
    simp only [fareyLeftFar,mem_filter] at hy
    linarith [hy.2.1]
  · intro y hy z hz
    congr 1
    ring
  · intro y hy hxy
    subst y
    simp only [fareyLeftFar,mem_filter] at hy
    exact (lt_irrefl _ hy.2.1)
theorem fareyFejerRowSum {Q N:Nat} (hQ:0 < Q) (hN:0 < N)
    (x:FareyIndex Q) :
    ∑ y ∈ fareyIndices Q,
        fejerKernel N ((fareyValue x:Real) - (fareyValue y:Real)) <=
      18 * ((N:Real) + (Q:Real) ^ 2):=by
  let f:FareyIndex Q -> Real:=fun y =>
    fejerKernel N ((fareyValue x:Real) - (fareyValue y:Real))
  let B:Real:=4 * (N:Real) + 5 / (2 * ((1:Real) / (Q:Real) ^ 2))
  have hpartition : ∑ y ∈ (fareyIndices Q).erase x,f y =
      (∑ y ∈ fareyRightNear x,f y) + (∑ y ∈ fareyRightFar x,f y) +
        ((∑ y ∈ fareyLeftNear x,f y) + (∑ y ∈ fareyLeftFar x,f y)):=by
    rw [fareyOffdiag_partition]
    rw [Finset.sum_union (fareyRight_disjoint_left x)]
    rw [Finset.sum_union (fareyRightNear_disjoint_rightFar x)]
    rw [Finset.sum_union (fareyLeftNear_disjoint_leftFar x)]
  have hrightNear : ∑ y ∈ fareyRightNear x,f y <= B:=by
    exact fareyRightNear_sum hQ hN x
  have hrightFar : ∑ y ∈ fareyRightFar x,f y <= B:=by
    exact fareyRightFar_sum hQ hN x
  have hleftNear : ∑ y ∈ fareyLeftNear x,f y <= B:=by
    exact fareyLeftNear_sum hQ hN x
  have hleftFar : ∑ y ∈ fareyLeftFar x,f y <= B:=by
    exact fareyLeftFar_sum hQ hN x
  have hoffdiag : ∑ y ∈ (fareyIndices Q).erase x,f y <= 4 * B:=by
    rw [hpartition]
    linarith
  have hdiag:f x <= 2 * (N:Real):=by
    simpa [f] using fejerKernel_le N 0
  have htotal:=add_le_add hoffdiag hdiag
  have hdecomp:=Finset.sum_erase_add (fareyIndices Q) f (mem_fareyIndices x)
  change (∑ y ∈ (fareyIndices Q).erase x,f y) + f x =
    ∑ y ∈ fareyIndices Q,f y at hdecomp
  calc
    ∑ y ∈ fareyIndices Q,f y =
        (∑ y ∈ (fareyIndices Q).erase x,f y) + f x:=hdecomp.symm
    _ <= 4 * B + 2 * (N:Real):=htotal
    _ <= 18 * ((N:Real) + (Q:Real) ^ 2):=by
      dsimp [B]
      have hQreal:(0:Real) < Q:=by exact_mod_cast hQ
      field_simp [ne_of_gt hQreal]
      nlinarith
end BombieriVinogradov.LargeSieve
end
end
section
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
def doubledPhaseMatrix {ι:Type*} (L:Nat) (x:ι -> Real)
    (r:Fin L × Fin L) (i:ι):Complex :=
  additivePhase ((r.1:Nat) * x i) * additivePhase (-((r.2:Nat) * x i))
theorem doubledPhase_gram {ι:Type*} (L:Nat) (x:ι -> Real) (i j:ι) :
    ∑ r:Fin L × Fin L,
        conj (doubledPhaseMatrix L x r i) * doubledPhaseMatrix L x r j =
      phaseSum L (x j - x i) * conj (phaseSum L (x j - x i)):=by
  rw [Fintype.sum_prod_type]
  simp_rw [doubledPhaseMatrix,map_mul,conj_additivePhase]
  simp only [neg_neg]
  have hterm (u v:Fin L) :
      (additivePhase (-((u:Nat) * x i)) * additivePhase ((v:Nat) * x i)) *
          (additivePhase ((u:Nat) * x j) * additivePhase (-((v:Nat) * x j))) =
        additivePhase ((u:Nat) * (x j - x i)) *
          additivePhase (-((v:Nat) * (x j - x i))):=by
    calc
      (additivePhase (-((u:Nat) * x i)) * additivePhase ((v:Nat) * x i)) *
          (additivePhase ((u:Nat) * x j) * additivePhase (-((v:Nat) * x j))) =
        additivePhase (-((u:Nat) * x i) + (v:Nat) * x i) *
          additivePhase ((u:Nat) * x j + (-((v:Nat) * x j))):=by
            rw [additivePhase_add,additivePhase_add]
      _ = additivePhase
          ((-((u:Nat) * x i) + (v:Nat) * x i) +
            ((u:Nat) * x j + (-((v:Nat) * x j)))) :=
        (additivePhase_add _ _).symm
      _ = additivePhase
          ((u:Nat) * (x j - x i) + (-((v:Nat) * (x j - x i)))):=by
        congr 1
        ring
      _ = additivePhase ((u:Nat) * (x j - x i)) *
          additivePhase (-((v:Nat) * (x j - x i))):=additivePhase_add _ _
  simp_rw [hterm]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hpos:(∑ u:Fin L,additivePhase ((u:Nat) * (x j - x i))) =
      phaseSum L (x j - x i):=by
    rw [phaseSum]
    exact (Finset.sum_range (fun u => additivePhase ((u:Real) * (x j - x i)))).symm
  have hneg:(∑ v:Fin L,additivePhase (-((v:Nat) * (x j - x i)))) =
      conj (phaseSum L (x j - x i)):=by
    calc
      (∑ v:Fin L,additivePhase (-((v:Nat) * (x j - x i)))) =
          ∑ v:Fin L,conj (additivePhase ((v:Nat) * (x j - x i))):=by
        apply Finset.sum_congr rfl
        intro v hv
        rw [conj_additivePhase]
      _ = conj (∑ v:Fin L,additivePhase ((v:Nat) * (x j - x i))):=by
        rw [map_sum]
      _ = conj (phaseSum L (x j - x i)):=by rw [hpos]
  rw [hpos,hneg]
theorem norm_doubledPhase_gram {ι:Type*} {N:Nat} (hN:0 < N)
    (x:ι -> Real) (i j:ι) :
    ‖∑ r:Fin (2 * N) × Fin (2 * N),
        conj (doubledPhaseMatrix (2 * N) x r i) *
          doubledPhaseMatrix (2 * N) x r j‖ =
      (N:Real) * fejerKernel (2 * N) (x j - x i):=by
  rw [doubledPhase_gram,norm_mul,norm_conj]
  unfold fejerKernel
  have hNreal:Ne (N:Real) 0:=by exact_mod_cast Nat.ne_of_gt hN
  push_cast
  field_simp [hNreal]
theorem fareyDoubledWindowEnergy {Q N:Nat} (hQ:0 < Q) (hN:0 < N)
    (b:FareyIndex Q -> Complex) :
    ∑ r ∈ (Finset.univ:Finset (Fin (2 * N) × Fin (2 * N))),
        ‖∑ i ∈ fareyIndices Q,
          doubledPhaseMatrix (2 * N)
            (fun y => (fareyValue y:Real)) r i * b i‖ ^ 2 <=
      ((N:Real) * 18 * ((2 * N:Nat) + (Q:Real) ^ 2)) *
        ∑ i ∈ fareyIndices Q, ‖b i‖ ^ 2:=by
  let xv:FareyIndex Q -> Real:=fun y => (fareyValue y:Real)
  let k:FareyIndex Q -> FareyIndex Q -> Real:=fun i j =>
    (N:Real) * fejerKernel (2 * N) (xv j - xv i)
  apply complexGramSchurBoundFinset
    (Finset.univ:Finset (Fin (2 * N) × Fin (2 * N)))
    (fareyIndices Q) (doubledPhaseMatrix (2 * N) xv) b k
  · intro i hi j hj
    dsimp [k]
    exact mul_nonneg (Nat.cast_nonneg N) (fejerKernel_nonneg _ _)
  · intro i hi j hj
    dsimp [k,xv]
    congr 1
    rw [show (fareyValue j:Real) - (fareyValue i:Real) =
      -((fareyValue i:Real) - (fareyValue j:Real)) by ring,fejerKernel_neg]
  · intro i hi
    have hrow:=fareyFejerRowSum hQ
      (Nat.mul_pos (by norm_num:0 < 2) hN) i
    dsimp [k,xv]
    calc
      ∑ j ∈ fareyIndices Q,(N:Real) *
          fejerKernel (2 * N) ((fareyValue j:Real) - (fareyValue i:Real)) =
        (N:Real) * ∑ j ∈ fareyIndices Q,
          fejerKernel (2 * N) ((fareyValue j:Real) - (fareyValue i:Real)):=by
            rw [Finset.mul_sum]
      _ = (N:Real) * ∑ j ∈ fareyIndices Q,
          fejerKernel (2 * N) ((fareyValue i:Real) - (fareyValue j:Real)):=by
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [show (fareyValue j:Real) - (fareyValue i:Real) =
          -((fareyValue i:Real) - (fareyValue j:Real)) by ring,fejerKernel_neg]
      _ <= (N:Real) *
          (18 * (((2 * N:Nat):Real) + (Q:Real) ^ 2)):=by
        gcongr
      _ = (N:Real) * 18 * ((2 * N:Nat) + (Q:Real) ^ 2):=by ring
  · intro i hi j hj
    simpa using (norm_doubledPhase_gram hN xv i j).le
def fareyDualSample {Q:Nat} (b:FareyIndex Q -> Complex) (n:Nat):Complex :=
  ∑ i ∈ fareyIndices Q,
    additivePhase ((n:Real) * (fareyValue i:Real)) * b i
def doubledWindowEmbedding (N:Nat) :
    Fin N × Fin N -> Fin (2 * N) × Fin (2 * N):=fun p =>
  (⟨p.1.1 + p.2.1,by omega⟩,⟨p.2.1,by omega⟩)
theorem doubledWindowEmbedding_injective (N:Nat) :
    Function.Injective (doubledWindowEmbedding N):=by
  intro p q hpq
  have hsecond:p.2.1 = q.2.1:=congrArg (fun z => z.2.1) hpq
  have hfirst:p.1.1 + p.2.1 = q.1.1 + q.2.1 :=
    congrArg (fun z => z.1.1) hpq
  apply Prod.ext
  · apply Fin.ext
    omega
  · apply Fin.ext
    exact hsecond
theorem doubledWindowEmbedding_apply {Q N:Nat}
    (b:FareyIndex Q -> Complex) (p:Fin N × Fin N) :
    ∑ i ∈ fareyIndices Q,
        doubledPhaseMatrix (2 * N) (fun y => (fareyValue y:Real))
          (doubledWindowEmbedding N p) i * b i =
      fareyDualSample b p.1.1:=by
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [doubledPhaseMatrix,doubledWindowEmbedding,fareyDualSample]
  congr 1
  rw [← additivePhase_add]
  congr 1
  push_cast
  ring
theorem fareyDualSample_le_doubledWindow {Q N:Nat}
    (b:FareyIndex Q -> Complex) :
    (N:Real) * ∑ n:Fin N, ‖fareyDualSample b n.1‖ ^ 2 <=
      ∑ r:Fin (2 * N) × Fin (2 * N),
        ‖∑ i ∈ fareyIndices Q,
          doubledPhaseMatrix (2 * N) (fun y => (fareyValue y:Real)) r i * b i‖ ^ 2:=by
  let g:(Fin (2 * N) × Fin (2 * N)) -> Real:=fun r =>
    ‖∑ i ∈ fareyIndices Q,
      doubledPhaseMatrix (2 * N) (fun y => (fareyValue y:Real)) r i * b i‖ ^ 2
  have hinj:=doubledWindowEmbedding_injective N
  have hle:=sum_comp_le_sum_of_injective (doubledWindowEmbedding N) hinj g
    (fun r => sq_nonneg _)
  have heq : ∑ p:Fin N × Fin N,g (doubledWindowEmbedding N p) =
      (N:Real) * ∑ n:Fin N, ‖fareyDualSample b n.1‖ ^ 2:=by
    rw [Fintype.sum_prod_type]
    simp_rw [g,doubledWindowEmbedding_apply]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [Finset.mul_sum]
  rw [← heq]
  exact hle
theorem fareyDualEnergy {Q N:Nat} (hQ:0 < Q) (hN:0 < N)
    (b:FareyIndex Q -> Complex) :
    ∑ n:Fin N, ‖fareyDualSample b n.1‖ ^ 2 <=
      36 * ((N:Real) + (Q:Real) ^ 2) *
        ∑ i ∈ fareyIndices Q, ‖b i‖ ^ 2:=by
  have hmajor:=fareyDualSample_le_doubledWindow (N:=N) b
  have hwindow:=fareyDoubledWindowEnergy hQ hN b
  have hmul:(N:Real) * ∑ n:Fin N, ‖fareyDualSample b n.1‖ ^ 2 <=
      (N:Real) *
        (18 * (((2 * N:Nat):Real) + (Q:Real) ^ 2) *
          ∑ i ∈ fareyIndices Q, ‖b i‖ ^ 2):=by
    exact hmajor.trans (by simpa [mul_assoc] using hwindow)
  have hNreal:(0:Real) < N:=by exact_mod_cast hN
  have hbase : ∑ n:Fin N, ‖fareyDualSample b n.1‖ ^ 2 <=
      18 * (((2 * N:Nat):Real) + (Q:Real) ^ 2) *
        ∑ i ∈ fareyIndices Q, ‖b i‖ ^ 2 :=
    (mul_le_mul_iff_of_pos_left hNreal).mp hmul
  apply hbase.trans
  have hmass:0 <= ∑ i ∈ fareyIndices Q, ‖b i‖ ^ 2:=by positivity
  have hcoef:18 * (((2 * N:Nat):Real) + (Q:Real) ^ 2) <=
      36 * ((N:Real) + (Q:Real) ^ 2):=by
    push_cast
    nlinarith [sq_nonneg (Q:Real)]
  exact mul_le_mul_of_nonneg_right hcoef hmass
def fareyAdditiveSample {Q:Nat} (a:Nat -> Complex) (N:Nat)
    (i:FareyIndex Q):Complex :=
  ∑ n ∈ range N,
    a n * additivePhase ((n:Real) * (fareyValue i:Real))
theorem fareyAdditive_duality {Q N:Nat} (a:Nat -> Complex) :
    (((∑ i ∈ fareyIndices Q, ‖fareyAdditiveSample a N i‖ ^ 2:Real):Real) :
        Complex) =
      ∑ n ∈ range N,a n *
        fareyDualSample (Q:=Q)
          (fun i:FareyIndex Q => conj (fareyAdditiveSample (Q:=Q) a N i)) n:=by
  have hterm (z:Complex):((‖z‖ ^ 2:Real):Complex) = conj z * z:=by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  rw [Complex.ofReal_sum]
  simp_rw [hterm,fareyAdditiveSample,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [fareyDualSample,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro i hi
  ring
theorem additiveLargeSieve {Q N:Nat} (hQ:0 < Q) (hN:0 < N)
    (a:Nat -> Complex) :
    ∑ i ∈ fareyIndices Q, ‖fareyAdditiveSample a N i‖ ^ 2 <=
      36 * ((N:Real) + (Q:Real) ^ 2) *
        ∑ n ∈ range N, ‖a n‖ ^ 2:=by
  let S:FareyIndex Q -> Complex:=fun i => fareyAdditiveSample a N i
  let E:Real := ∑ i ∈ fareyIndices Q, ‖S i‖ ^ 2
  let mass:Real := ∑ n ∈ range N, ‖a n‖ ^ 2
  let b:FareyIndex Q -> Complex:=fun i => conj (S i)
  let T:Nat -> Complex:=fun n => fareyDualSample b n
  let B:Real:=36 * ((N:Real) + (Q:Real) ^ 2)
  have hE0:0 <= E:=by dsimp [E]; positivity
  have hid:=fareyAdditive_duality (Q:=Q) (N:=N) a
  change (E:Complex) = ∑ n ∈ range N,a n * T n at hid
  have hnorm:E = ‖∑ n ∈ range N,a n * T n‖ := by
    calc
      E = ‖(E:Complex)‖ := by simp [abs_of_nonneg hE0]
      _ = ‖∑ n ∈ range N,a n * T n‖ := congrArg norm hid
  have htri:E <= ∑ n ∈ range N, ‖a n‖ * ‖T n‖ := by
    calc
      E = ‖∑ n ∈ range N,a n * T n‖ := hnorm
      _ <= ∑ n ∈ range N, ‖a n * T n‖ := norm_sum_le _ _
      _ = ∑ n ∈ range N, ‖a n‖ * ‖T n‖ := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [norm_mul]
  have hsq:E ^ 2 <= (∑ n ∈ range N, ‖a n‖ * ‖T n‖) ^ 2 :=
    pow_le_pow_left₀ hE0 htri 2
  have hcs:=Finset.sum_mul_sq_le_sq_mul_sq (range N)
    (fun n => ‖a n‖) (fun n => ‖T n‖)
  have hpre:E ^ 2 <= mass * ∑ n ∈ range N, ‖T n‖ ^ 2:=by
    exact hsq.trans (by simpa [mass] using hcs)
  have hdualFin:=fareyDualEnergy hQ hN b
  have hdual : ∑ n ∈ range N, ‖T n‖ ^ 2 <= B * E:=by
    rw [Finset.sum_range]
    simpa [T,B,b,E] using hdualFin
  have hmass0:0 <= mass:=by dsimp [mass]; positivity
  have hE2:E ^ 2 <= mass * (B * E) :=
    hpre.trans (mul_le_mul_of_nonneg_left hdual hmass0)
  by_cases hEz:E = 0
  · change E <= B * mass
    rw [hEz]
    dsimp [B,mass]
    positivity
  · have hEpos:0 < E:=lt_of_le_of_ne hE0 (Ne.symm hEz)
    have hcancel:E <= mass * B:=by
      apply (mul_le_mul_iff_of_pos_right hEpos).mp
      nlinarith [hE2]
    change E <= B * mass
    nlinarith
end BombieriVinogradov.LargeSieve
end
end
section
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
noncomputable local instance characterReductionUnitFintype
    (q:Nat):Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _
theorem additivePhase_int_unitFraction {q:Nat} [NeZero q]
    (n:Int) (u:(ZMod q)ˣ) :
    additivePhase ((n:Real) * (unitFraction u:Real)) =
      ZMod.stdAddChar ((n:ZMod q) * (u:ZMod q)):=by
  rw [show (n:ZMod q) * (u:ZMod q) =
    (n * u.val.val:Int) by norm_num]
  rw [ZMod.stdAddChar_coe]
  rw [additivePhase,circleMap_zero]
  unfold unitFraction
  push_cast
  field_simp [NeZero.ne q]
theorem sum_units_eq_sum_residues {q:Nat} [NeZero q]
    (chi:DirichletCharacter Complex q) (f:ZMod q -> Complex) :
    ∑ u:(ZMod q)ˣ,chi (u:ZMod q) * f u =
      ∑ x:ZMod q,chi x * f x:=by
  classical
  let s:Finset (ZMod q):=Finset.univ.filter IsUnit
  have hunits:(∑ u:(ZMod q)ˣ,chi (u:ZMod q) * f u) =
      ∑ x ∈ s,chi x * f x:=by
    apply Finset.sum_bij (s:=(Finset.univ:Finset (ZMod q)ˣ))
      (t:=s) (fun u hu => (u:ZMod q))
    · intro u hu
      simp [s,u.isUnit]
    · intro u hu v hv huv
      exact Units.ext huv
    · intro x hx
      have hxunit:IsUnit x:=by simpa [s] using hx
      exact ⟨hxunit.unit,Finset.mem_univ _, hxunit.unit_spec⟩
    · intro u hu
      rfl
  rw [hunits]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hxuniv hxnot
  have hxnonunit : ¬IsUnit x:=by simpa [s] using hxnot
  rw [MulChar.map_nonunit chi hxnonunit,zero_mul]
def intervalAdditiveResidueSum (a:Int -> Complex) (M:Int) (N q:Nat)
    [NeZero q] (u:(ZMod q)ˣ):Complex :=
  ∑ n ∈ Ioc M (M + (N:Int)),
    a n * ZMod.stdAddChar ((n:ZMod q) * (u:ZMod q))
theorem gauss_mul_intervalCharacterSum {q:Nat} [NeZero q]
    {chi:DirichletCharacter Complex q} (hchi:DirichletCharacter.IsPrimitive chi)
    (a:Int -> Complex) (M:Int) (N:Nat) :
    gaussSum chi⁻¹ ZMod.stdAddChar * intervalCharacterSum a M N q chi =
      unitCharacterSum (intervalAdditiveResidueSum a M N q) chi⁻¹:=by
  classical
  have hchiInv:DirichletCharacter.IsPrimitive chi⁻¹:=by
    rw [DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_inv]
    exact hchi
  have hshift (n:Int) :
      ∑ u:(ZMod q)ˣ,
          chi⁻¹ (u:ZMod q) *
            ZMod.stdAddChar ((n:ZMod q) * (u:ZMod q)) =
        chi (n:ZMod q) * gaussSum chi⁻¹ ZMod.stdAddChar:=by
    calc
      _ = ∑ x:ZMod q,
          chi⁻¹ x * ZMod.stdAddChar ((n:ZMod q) * x) :=
        sum_units_eq_sum_residues chi⁻¹ _
      _ = gaussSum chi⁻¹ (ZMod.stdAddChar.mulShift (n:ZMod q)):=by
        simp only [gaussSum,AddChar.mulShift_apply]
      _ = _ := by
        simpa using
          (gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hchiInv (n:ZMod q))
  unfold intervalCharacterSum unitCharacterSum intervalAdditiveResidueSum
  rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  calc
    gaussSum chi⁻¹ ZMod.stdAddChar * (a n * chi (n:ZMod q)) =
        a n * (chi (n:ZMod q) * gaussSum chi⁻¹ ZMod.stdAddChar):=by ring
    _ = a n * ∑ u:(ZMod q)ˣ,
        chi⁻¹ (u:ZMod q) * ZMod.stdAddChar ((n:ZMod q) * (u:ZMod q)):=by
      rw [hshift n]
    _ = ∑ u:(ZMod q)ˣ,
        a n * (chi⁻¹ (u:ZMod q) *
          ZMod.stdAddChar ((n:ZMod q) * (u:ZMod q))):=by
      rw [Finset.mul_sum]
    _ = ∑ u:(ZMod q)ˣ,
        a n * ZMod.stdAddChar ((n:ZMod q) * (u:ZMod q)) *
          chi⁻¹ (u:ZMod q):=by
      apply Finset.sum_congr rfl
      intro u hu
      ring
theorem q_mul_norm_intervalCharacterSum_sq {q:Nat} [NeZero q]
    {chi:DirichletCharacter Complex q} (hchi:DirichletCharacter.IsPrimitive chi)
    (a:Int -> Complex) (M:Int) (N:Nat) :
    (q:Real) * ‖intervalCharacterSum a M N q chi‖ ^ 2 =
      ‖unitCharacterSum (intervalAdditiveResidueSum a M N q) chi⁻¹‖ ^ 2:=by
  have hchiInv:DirichletCharacter.IsPrimitive chi⁻¹:=by
    rw [DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_inv]
    exact hchi
  calc
    (q:Real) * ‖intervalCharacterSum a M N q chi‖ ^ 2 =
        ‖gaussSum chi⁻¹ ZMod.stdAddChar‖ ^ 2 *
          ‖intervalCharacterSum a M N q chi‖ ^ 2:=by
      rw [norm_gaussSum_stdAddChar_sq hchiInv]
    _ = ‖gaussSum chi⁻¹ ZMod.stdAddChar * intervalCharacterSum a M N q chi‖ ^ 2:=by
      rw [norm_mul]
      ring
    _ = _ := by
      rw [gauss_mul_intervalCharacterSum hchi a M N]
theorem sum_primitive_inv (q:Nat) (f:DirichletCharacter Complex q -> Real) :
    ∑ chi ∈ primitiveCharacters q,f chi⁻¹ =
      ∑ chi ∈ primitiveCharacters q,f chi:=by
  classical
  apply Finset.sum_bij (s:=primitiveCharacters q) (t:=primitiveCharacters q)
    (fun chi hchi => chi⁻¹)
  · intro chi hchi
    have hprimitive:DirichletCharacter.IsPrimitive chi:=by
      simpa [primitiveCharacters] using hchi
    have hinv:DirichletCharacter.IsPrimitive chi⁻¹:=by
      rw [DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_inv]
      exact hprimitive
    simpa [primitiveCharacters] using hinv
  · intro chi hchi psi hpsi heq
    simpa only [inv_inv] using congrArg Inv.inv heq
  · intro psi hpsi
    refine ⟨psi⁻¹, ?_, ?_⟩
    · have hprimitive:DirichletCharacter.IsPrimitive psi:=by
        simpa [primitiveCharacters] using hpsi
      have hinv:DirichletCharacter.IsPrimitive psi⁻¹:=by
        rw [DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_inv]
        exact hprimitive
      simpa [primitiveCharacters] using hinv
    · simp
  · intro chi hchi
    rfl
theorem weightedPrimitiveCharacterSum_le_additive {q:Nat} [NeZero q]
    (a:Int -> Complex) (M:Int) (N:Nat) :
    ((q:Real) / (q.totient:Real)) *
        ∑ chi ∈ primitiveCharacters q,
          ‖intervalCharacterSum a M N q chi‖ ^ 2 <=
      ∑ u:(ZMod q)ˣ, ‖intervalAdditiveResidueSum a M N q u‖ ^ 2:=by
  classical
  let b:(ZMod q)ˣ -> Complex:=intervalAdditiveResidueSum a M N q
  let S:Real := ∑ chi ∈ primitiveCharacters q,
    ‖intervalCharacterSum a M N q chi‖ ^ 2
  let E:Real := ∑ u:(ZMod q)ˣ, ‖b u‖ ^ 2
  have hscaled:(q:Real) * S =
      ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi⁻¹‖ ^ 2:=by
    dsimp [S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro chi hchi
    have hprimitive:DirichletCharacter.IsPrimitive chi:=by
      simpa [primitiveCharacters] using hchi
    exact q_mul_norm_intervalCharacterSum_sq hprimitive a M N
  have hinv :
      (∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi⁻¹‖ ^ 2) =
        ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi‖ ^ 2:=by
    exact sum_primitive_inv q (fun chi => ‖unitCharacterSum b chi‖ ^ 2)
  have hparseval :
      ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi‖ ^ 2 <=
        (q.totient:Real) * E:=by
    simpa [E] using primitiveCharacterParseval_le b
  have hcore:(q:Real) * S <= (q.totient:Real) * E:=by
    rw [hscaled,hinv]
    exact hparseval
  have hphi:0 < (q.totient:Real):=by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  change ((q:Real) / (q.totient:Real)) * S <= E
  calc
    ((q:Real) / (q.totient:Real)) * S =
        ((q:Real) * S) / (q.totient:Real):=by ring
    _ <= ((q.totient:Real) * E) / (q.totient:Real):=by
      exact (div_le_div_iff_of_pos_right hphi).2 hcore
    _ = E:=by field_simp
theorem sum_int_Ioc_eq_sum_range {R:Type*} [AddCommMonoid R]
    (f:Int -> R) (M:Int) (N:Nat) :
    ∑ n ∈ Ioc M (M + (N:Int)),f n =
      ∑ k ∈ range N,f (M + (k:Int) + 1):=by
  induction N with
  | zero => simp
  | succ N ih =>
      have hle:M <= M + (N:Int):=by omega
      rw [Nat.cast_succ]
      rw [← add_assoc]
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hle]
      rw [Finset.sum_insert]
      · rw [Finset.sum_range_succ,ih]
        simp [add_comm,add_assoc]
      · simp
def shiftedIntervalCoefficients (a:Int -> Complex) (M:Int) (k:Nat):Complex :=
  a (M + (k:Int) + 1)
theorem intervalAdditiveResidueSum_eq_phase_mul_fareySample
    {Q q:Nat} [NeZero q] (hq:q ∈ Icc 1 Q)
    (a:Int -> Complex) (M:Int) (N:Nat) (u:(ZMod q)ˣ) :
    intervalAdditiveResidueSum a M N q u =
      additivePhase (((M + 1:Int):Real) * (unitFraction u:Real)) *
        fareyAdditiveSample (shiftedIntervalCoefficients a M) N ⟨⟨q,hq⟩,u⟩:=by
  rw [intervalAdditiveResidueSum,sum_int_Ioc_eq_sum_range]
  unfold fareyAdditiveSample shiftedIntervalCoefficients fareyValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← additivePhase_int_unitFraction (M + (k:Int) + 1) u]
  rw [show (((M + (k:Int) + 1:Int):Real) * (unitFraction u:Real)) =
      (((M + 1:Int):Real) * (unitFraction u:Real)) +
        ((k:Real) * (unitFraction u:Real)) by
    push_cast
    ring]
  rw [additivePhase_add]
  ring
theorem norm_intervalAdditiveResidueSum_eq_fareySample
    {Q q:Nat} [NeZero q] (hq:q ∈ Icc 1 Q)
    (a:Int -> Complex) (M:Int) (N:Nat) (u:(ZMod q)ˣ) :
    ‖intervalAdditiveResidueSum a M N q u‖ =
      ‖fareyAdditiveSample (shiftedIntervalCoefficients a M) N ⟨⟨q,hq⟩,u⟩‖ := by
  rw [intervalAdditiveResidueSum_eq_phase_mul_fareySample hq a M N u]
  rw [norm_mul,norm_additivePhase,one_mul]
theorem sum_fareyIndices_eq_sum_attach {Q:Nat} (f:FareyIndex Q -> Real) :
    ∑ i ∈ fareyIndices Q,f i =
      ∑ q ∈ (Icc 1 Q).attach, ∑ u:(ZMod q.1)ˣ,f ⟨q,u⟩:=by
  unfold fareyIndices
  rw [Finset.sum_sigma]
def modulusAdditiveEnergy (a:Int -> Complex) (M:Int) (N q:Nat):Real :=
  if hq:q = 0 then 0 else
    letI:NeZero q:=⟨hq⟩
    ∑ u:(ZMod q)ˣ, ‖intervalAdditiveResidueSum a M N q u‖ ^ 2
theorem modulusAdditiveEnergy_eq {q:Nat} [NeZero q]
    (a:Int -> Complex) (M:Int) (N:Nat) :
    modulusAdditiveEnergy a M N q =
      ∑ u:(ZMod q)ˣ, ‖intervalAdditiveResidueSum a M N q u‖ ^ 2:=by
  simp [modulusAdditiveEnergy,NeZero.ne q]
theorem sum_modulusAdditiveEnergy_eq_fareySamples
    (Q:Nat) (a:Int -> Complex) (M:Int) (N:Nat) :
    ∑ q ∈ Icc 1 Q,modulusAdditiveEnergy a M N q =
      ∑ i ∈ fareyIndices Q,
        ‖fareyAdditiveSample (shiftedIntervalCoefficients a M) N i‖ ^ 2:=by
  rw [sum_fareyIndices_eq_sum_attach]
  rw [← Finset.sum_attach (Icc 1 Q) (modulusAdditiveEnergy a M N)]
  apply Finset.sum_congr rfl
  intro q hqattach
  let _ : NeZero q.1:=⟨Nat.ne_of_gt (Finset.mem_Icc.mp q.2).1⟩
  rw [modulusAdditiveEnergy_eq]
  apply Finset.sum_congr rfl
  intro u hu
  rw [norm_intervalAdditiveResidueSum_eq_fareySample q.2 a M N u]
theorem characterLargeSieveNat (M:Int) (N Q:Nat) (a:Int -> Complex)
    (hQ:1 <= Q) :
    ∑ q ∈ Icc 1 Q,((q:Real) / (q.totient:Real)) *
        ∑ chi ∈ primitiveCharacters q,
          ‖intervalCharacterSum a M N q chi‖ ^ 2 <=
      36 * ((N:Real) + (Q:Real) ^ 2) *
        ∑ n ∈ Ioc M (M + (N:Int)), ‖a n‖ ^ 2:=by
  by_cases hNzero:N = 0
  · subst N
    simp [intervalCharacterSum]
  have hN:0 < N:=Nat.pos_of_ne_zero hNzero
  have hQpos:0 < Q:=Nat.zero_lt_of_lt hQ
  have hfixed :
      (∑ q ∈ Icc 1 Q,((q:Real) / (q.totient:Real)) *
          ∑ chi ∈ primitiveCharacters q,
            ‖intervalCharacterSum a M N q chi‖ ^ 2) <=
        ∑ q ∈ Icc 1 Q,modulusAdditiveEnergy a M N q:=by
    apply Finset.sum_le_sum
    intro q hq
    let _ : NeZero q:=⟨Nat.ne_of_gt (Finset.mem_Icc.mp hq).1⟩
    rw [modulusAdditiveEnergy_eq]
    exact weightedPrimitiveCharacterSum_le_additive a M N
  calc
    _ <= ∑ q ∈ Icc 1 Q,modulusAdditiveEnergy a M N q:=hfixed
    _ = ∑ i ∈ fareyIndices Q,
        ‖fareyAdditiveSample (shiftedIntervalCoefficients a M) N i‖ ^ 2 :=
      sum_modulusAdditiveEnergy_eq_fareySamples Q a M N
    _ <= 36 * ((N:Real) + (Q:Real) ^ 2) *
        ∑ k ∈ range N, ‖shiftedIntervalCoefficients a M k‖ ^ 2 :=
      additiveLargeSieve hQpos hN (shiftedIntervalCoefficients a M)
    _ = 36 * ((N:Real) + (Q:Real) ^ 2) *
        ∑ n ∈ Ioc M (M + (N:Int)), ‖a n‖ ^ 2:=by
      rw [sum_int_Ioc_eq_sum_range (fun n => ‖a n‖ ^ 2) M N]
      rfl
end BombieriVinogradov.LargeSieve
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
abbrev PrimitiveCharacterIndex :=
  Sigma fun q:Nat => DirichletCharacter Complex q
def primitiveCharacterIndices (Q:Nat):Finset PrimitiveCharacterIndex :=
  (Icc 1 Q).sigma primitiveCharacters
theorem positiveCharacterEnergy (M Q:Nat) (a:Nat -> Complex)
    (hQ:1 <= Q) :
    ∑ q ∈ Icc 1 Q,((q:Real) / (q.totient:Real)) *
        ∑ chi ∈ primitiveCharacters q, ‖positiveCharacterSum a M q chi‖ ^ 2 <=
      36 * ((M:Real) + (Q:Real) ^ 2) * positiveCoefficientMass a M:=by
  simpa [positiveCharacterSum,positiveCoefficientMass] using
    (characterLargeSieveNat 0 M Q (positiveIntervalCoefficients a) hQ)
theorem nonmaximalBilinearLargeSieve
    (M N Q:Nat) (a b:Nat -> Complex) (hQ:1 <= Q) :
    ∑ q ∈ Icc 1 Q,((q:Real) / (q.totient:Real)) *
        ∑ chi ∈ primitiveCharacters q,
          ‖bilinearCharacterProduct a b M N q chi‖ <=
      Real.sqrt (36 * ((M:Real) + (Q:Real) ^ 2) *
          positiveCoefficientMass a M) *
        Real.sqrt (36 * ((N:Real) + (Q:Real) ^ 2) *
          positiveCoefficientMass b N):=by
  let weight:PrimitiveCharacterIndex -> Real:=fun i =>
    (i.1:Real) / (i.1.totient:Real)
  let left:PrimitiveCharacterIndex -> Real:=fun i =>
    ‖positiveCharacterSum a M i.1 i.2‖
  let right:PrimitiveCharacterIndex -> Real:=fun i =>
    ‖positiveCharacterSum b N i.1 i.2‖
  let leftWeighted:PrimitiveCharacterIndex -> Real:=fun i =>
    Real.sqrt (weight i) * left i
  let rightWeighted:PrimitiveCharacterIndex -> Real:=fun i =>
    Real.sqrt (weight i) * right i
  have hweight (i:PrimitiveCharacterIndex) (hi:i ∈ primitiveCharacterIndices Q) :
      0 <= weight i:=by
    dsimp [weight]
    positivity
  have hleftSquare :
      ∑ i ∈ primitiveCharacterIndices Q,leftWeighted i ^ 2 =
        ∑ q ∈ Icc 1 Q,((q:Real) / (q.totient:Real)) *
          ∑ chi ∈ primitiveCharacters q, ‖positiveCharacterSum a M q chi‖ ^ 2:=by
    unfold primitiveCharacterIndices
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro chi hchi
    have hw:0 <= (q:Real) / (q.totient:Real):=by positivity
    dsimp [leftWeighted,weight,left]
    rw [mul_pow,Real.sq_sqrt hw]
  have hrightSquare :
      ∑ i ∈ primitiveCharacterIndices Q,rightWeighted i ^ 2 =
        ∑ q ∈ Icc 1 Q,((q:Real) / (q.totient:Real)) *
          ∑ chi ∈ primitiveCharacters q, ‖positiveCharacterSum b N q chi‖ ^ 2:=by
    unfold primitiveCharacterIndices
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro chi hchi
    have hw:0 <= (q:Real) / (q.totient:Real):=by positivity
    dsimp [rightWeighted,weight,right]
    rw [mul_pow,Real.sq_sqrt hw]
  have hcauchy:=Real.sum_mul_le_sqrt_mul_sqrt
    (primitiveCharacterIndices Q) leftWeighted rightWeighted
  have hflatten :
      (∑ q ∈ Icc 1 Q,((q:Real) / (q.totient:Real)) *
          ∑ chi ∈ primitiveCharacters q,
            ‖bilinearCharacterProduct a b M N q chi‖) =
        ∑ i ∈ primitiveCharacterIndices Q,leftWeighted i * rightWeighted i:=by
    unfold primitiveCharacterIndices
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro chi hchi
    have hw:0 <= (q:Real) / (q.totient:Real):=by positivity
    rw [show bilinearCharacterProduct a b M N q chi =
      positiveCharacterSum a M q chi * positiveCharacterSum b N q chi by rfl]
    rw [norm_mul]
    dsimp [leftWeighted,rightWeighted,weight,left,right]
    calc
      ((q:Real) / (q.totient:Real)) *
          (‖positiveCharacterSum a M q chi‖ *
            ‖positiveCharacterSum b N q chi‖) =
        (Real.sqrt ((q:Real) / (q.totient:Real)) *
            Real.sqrt ((q:Real) / (q.totient:Real))) *
          ‖positiveCharacterSum a M q chi‖ *
          ‖positiveCharacterSum b N q chi‖ := by
            rw [Real.mul_self_sqrt hw]
            ring
      _ = (Real.sqrt ((q:Real) / (q.totient:Real)) *
              ‖positiveCharacterSum a M q chi‖) *
            (Real.sqrt ((q:Real) / (q.totient:Real)) *
              ‖positiveCharacterSum b N q chi‖):=by ring
  rw [hflatten]
  apply hcauchy.trans
  rw [hleftSquare,hrightSquare]
  have hleftEnergy:=positiveCharacterEnergy M Q a hQ
  have hrightEnergy:=positiveCharacterEnergy N Q b hQ
  gcongr
end BombieriVinogradov.VaughanMeanValue
end
end
section
noncomputable section
open Complex Finset MeasureTheory Real Set
open scoped BigOperators FourierTransform
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.LogCutoff
theorem positiveCharacterSum_eq_sum_nat (a:Nat -> Complex) (M q:Nat)
    (chi:DirichletCharacter Complex q) :
    positiveCharacterSum a M q chi =
      ∑ m ∈ Icc 1 M,a m * chi (m:ZMod q):=by
  unfold positiveCharacterSum intervalCharacterSum
  apply Finset.sum_bij (fun n _ => n.toNat)
  · intro n hn
    simp only [Finset.mem_Ioc] at hn
    have hnpos:(0:Int) < n:=by omega
    have hnle:n <= (M:Int):=by omega
    simp only [Finset.mem_Icc]
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr fun hzero =>
        (not_le_of_gt hnpos) (Int.toNat_eq_zero.mp hzero)
    · have hcast:(n.toNat:Int) <= (M:Int):=by
        simpa [Int.toNat_of_nonneg hnpos.le] using hnle
      exact_mod_cast hcast
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_Ioc] at hn₁ hn₂
    have hn₁pos:(0:Int) < n₁:=by omega
    have hn₂pos:(0:Int) < n₂:=by omega
    calc
      n₁ = (n₁.toNat:Int):=(Int.toNat_of_nonneg hn₁pos.le).symm
      _ = (n₂.toNat:Int):=by exact_mod_cast heq
      _ = n₂:=Int.toNat_of_nonneg hn₂pos.le
  · intro m hm
    refine ⟨(m:Int), ?_, ?_⟩
    · simp only [Finset.mem_Ioc]
      constructor
      · exact_mod_cast (show 0 < m from (Finset.mem_Icc.mp hm).1)
      · simpa using (show (m:Int) <= (M:Int) by
          exact_mod_cast (Finset.mem_Icc.mp hm).2)
    · simp
  · intro n hn
    have hnpos:(0:Int) <= n:=by
      have:=Finset.mem_Ioc.mp hn
      omega
    rw [show n = (n.toNat:Int) by exact (Int.toNat_of_nonneg hnpos).symm]
    simp [positiveIntervalCoefficients]
end BombieriVinogradov.VaughanMeanValue
end
end
section
namespace BombieriVinogradov.RealAnalysis
theorem quadratic_div_boundary_le (a b c q r:Real)
    (ha:0 <= a) (hr:0 < r) (hrq:r <= q) :
    (a + b * q + c * q ^ 2) / q <= a / r + b + c * q:=by
  have hq:0 < q:=hr.trans_le hrq
  have hqZero:Ne q 0:=by positivity
  have hIdentity:(a + b * q + c * q ^ 2) / q = a / q + b + c * q:=by
    field_simp
  have hConstant:a / q <= a / r:=div_le_div_of_nonneg_left ha hr hrq
  rw [hIdentity]
  linarith
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem quadratic_div_reciprocal_kernel_le (a b c k:Real) (hc:0 <= c) (hk:0 < k) :
    (a + b * k + c * k ^ 2) / (k * (k + 1)) <=
      a / (k * (k + 1)) + b / (k + 1) + c:=by
  have hkZero:Ne k 0:=by positivity
  have hkOne:Ne (k + 1) 0:=by positivity
  have hIdentity:(a + b * k + c * k ^ 2) / (k * (k + 1)) =
      a / (k * (k + 1)) + b / (k + 1) + c - c / (k + 1):=by
    field_simp
    ring
  have hRemainder:0 <= c / (k + 1):=by positivity
  rw [hIdentity]
  linarith
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem mul_sub_reciprocal_eq_div_mul (a x:Real)
    (hx:Ne x 0) (hxOne:Ne (x + 1) 0) :
    a * (1 / x - 1 / (x + 1)) = a / (x * (x + 1)):=by
  field_simp
  ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_reciprocal_product_Ico {R Q:Nat} (hR:1 <= R) (hRQ:R <= Q) :
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k:Real) * ((k:Real) + 1))) =
      1 / (R:Real) - 1 / (Q:Real):=by
  induction Q,hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    have hQ:0 < Q:=Nat.lt_of_lt_of_le Nat.zero_lt_one (hR.trans hRQ)
    have hQReal:(0:Real) < (Q:Real):=Nat.cast_pos.mpr hQ
    have hDiff:1 / (Q:Real) - 1 / ((Q:Real) + 1) =
        1 / ((Q:Real) * ((Q:Real) + 1)):=by
      simpa only [one_mul] using mul_sub_reciprocal_eq_div_mul 1 (Q:Real)
        (by positivity) (by positivity)
    rw [Finset.sum_Ico_succ_top hRQ,ih, <- hDiff]
    simp only [Nat.cast_add,Nat.cast_one]
    ring
theorem sum_reciprocal_product_Ico_le {R Q:Nat} (hR:1 <= R) (hRQ:R <= Q) :
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k:Real) * ((k:Real) + 1))) <=
      1 / (R:Real):=by
  rw [sum_reciprocal_product_Ico hR hRQ]
  have hInv:(0:Real) <= 1 / (Q:Real):=by positivity
  linarith
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_one_div_Icc_le_one_add_log (Q:Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n:Nat => 1 / (n:Real)) <=
      1 + Real.log (Q:Real):=by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n:Nat => 1 / (n:Real)) = (harmonic Q:Real):=by
      rw [harmonic_eq_sum_Icc,Rat.cast_sum]
      simp only [Rat.cast_inv,Rat.cast_natCast,one_div]
    _ <= 1 + Real.log (Q:Real):=harmonic_le_one_add_log Q
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_one_div_add_one_Ico_le {R Q:Nat} (hR:1 <= R) :
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k:Real) + 1)) <=
      1 + Real.log (Q:Real):=by
  have hSubset:forall k,(Finset.Ico R Q:Set Nat) k ->
      (Finset.Icc 1 Q:Set Nat) k:=by
    intro k hk
    exact Finset.mem_Icc.mpr (And.intro (hR.trans (Finset.mem_Ico.mp hk).1)
      (Finset.mem_Ico.mp hk).2.le)
  calc
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k:Real) + 1)) <=
        Finset.sum (Finset.Ico R Q) (fun k => 1 / (k:Real)):=by
      apply Finset.sum_le_sum
      intro k hk
      have hkPos:0 < k:=Nat.lt_of_lt_of_le Nat.zero_lt_one
        (hR.trans (Finset.mem_Ico.mp hk).1)
      have hkReal:(0:Real) < (k:Real):=Nat.cast_pos.mpr hkPos
      exact one_div_le_one_div_of_le hkReal (by linarith)
    _ <= Finset.sum (Finset.Icc 1 Q) (fun k => 1 / (k:Real)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun k _ _ => by positivity)
    _ <= 1 + Real.log (Q:Real):=sum_one_div_Icc_le_one_add_log Q
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_quadratic_div_reciprocal_kernel_le (a b c:Real)
    (ha:0 <= a) (hb:0 <= b) (hc:0 <= c) {R Q:Nat}
    (hR:1 <= R) (hRQ:R <= Q) :
    Finset.sum (Finset.Ico R Q)
        (fun k => (a + b * (k:Real) + c * (k:Real) ^ 2) /
          ((k:Real) * ((k:Real) + 1))) <=
      a / (R:Real) + b * (1 + Real.log (Q:Real)) + c * (Q:Real):=by
  have hCard:((Finset.Ico R Q).card:Real) <= (Q:Real):=by
    rw [Nat.card_Ico]
    exact Nat.cast_le.mpr (Nat.sub_le Q R)
  have hConstant:=mul_le_mul_of_nonneg_left
    (sum_reciprocal_product_Ico_le hR hRQ) ha
  have hLinear:=mul_le_mul_of_nonneg_left
    (sum_one_div_add_one_Ico_le (Q:=Q) hR) hb
  have hQuadratic:=mul_le_mul_of_nonneg_right hCard hc
  calc
    Finset.sum (Finset.Ico R Q)
        (fun k => (a + b * (k:Real) + c * (k:Real) ^ 2) /
          ((k:Real) * ((k:Real) + 1))) <=
        Finset.sum (Finset.Ico R Q)
          (fun k => a / ((k:Real) * ((k:Real) + 1)) +
            b / ((k:Real) + 1) + c):=by
      apply Finset.sum_le_sum
      intro k hk
      have hkPos:0 < k:=Nat.lt_of_lt_of_le Nat.zero_lt_one
        (hR.trans (Finset.mem_Ico.mp hk).1)
      exact quadratic_div_reciprocal_kernel_le a b c (k:Real) hc
        (Nat.cast_pos.mpr hkPos)
    _ = a * Finset.sum (Finset.Ico R Q)
          (fun k => 1 / ((k:Real) * ((k:Real) + 1))) +
        b * Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k:Real) + 1)) +
        ((Finset.Ico R Q).card:Real) * c:=by
      simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
        Finset.mul_sum,mul_one_div]
    _ <= a * (1 / (R:Real)) + b * (1 + Real.log (Q:Real)) + (Q:Real) * c :=
      add_le_add (add_le_add hConstant hLinear) hQuadratic
    _ = a / (R:Real) + b * (1 + Real.log (Q:Real)) + c * (Q:Real):=by
      rw [mul_one_div]
      ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_Ioc_div_eq_abel (F:Nat -> Real) {R Q:Nat}
    (hR:1 <= R) (hRQ:R <= Q) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n:Real)) =
      Finset.sum (Finset.Icc 1 Q) F / (Q:Real) -
        Finset.sum (Finset.Icc 1 R) F / (R:Real) +
          Finset.sum (Finset.Ico R Q)
            (fun k => Finset.sum (Finset.Icc 1 k) F / ((k:Real) * ((k:Real) + 1))):=by
  have hAbel:=sum_Ioc_mul_eq_abel F (fun n => 1 / (n:Real)) hRQ
  simp only [mul_one_div] at hAbel
  rw [hAbel]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkPos:0 < k:=Nat.lt_of_lt_of_le Nat.zero_lt_one
    (hR.trans (Finset.mem_Ico.mp hk).1)
  have hkReal:(0:Real) < (k:Real):=Nat.cast_pos.mpr hkPos
  simp only [Nat.cast_add,Nat.cast_one]
  exact mul_sub_reciprocal_eq_div_mul (Finset.sum (Finset.Icc 1 k) F) (k:Real)
    (by positivity) (by positivity)
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_Ioc_div_le_of_quadratic_partial_sums (F:Nat -> Real) (a b c:Real)
    (ha:0 <= a) (hb:0 <= b) (hc:0 <= c) (hF:forall n,0 <= F n)
    {R Q:Nat} (hR:1 <= R) (hRQ:R <= Q)
    (hBound:forall k:Nat,1 <= k -> k <= Q ->
      Finset.sum (Finset.Icc 1 k) F <= a + b * (k:Real) + c * (k:Real) ^ 2) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n:Real)) <=
      2 * a / (R:Real) + b * (2 + Real.log (Q:Real)) + 2 * c * (Q:Real):=by
  have hRReal:(0:Real) < (R:Real) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hR)
  have hRQReal:(R:Real) <= (Q:Real):=Nat.cast_le.mpr hRQ
  have hBoundary:Finset.sum (Finset.Icc 1 Q) F / (Q:Real) <=
      a / (R:Real) + b + c * (Q:Real) :=
    (div_le_div_of_nonneg_right (hBound Q (hR.trans hRQ) (Nat.le_refl Q))
      (Nat.cast_nonneg Q)).trans
      (quadratic_div_boundary_le a b c (Q:Real) (R:Real) ha hRReal hRQReal)
  have hKernel :
      Finset.sum (Finset.Ico R Q)
        (fun k => Finset.sum (Finset.Icc 1 k) F / ((k:Real) * ((k:Real) + 1))) <=
      Finset.sum (Finset.Ico R Q)
        (fun k => (a + b * (k:Real) + c * (k:Real) ^ 2) /
          ((k:Real) * ((k:Real) + 1))):=by
    apply Finset.sum_le_sum
    intro k hk
    exact div_le_div_of_nonneg_right
      (hBound k (hR.trans (Finset.mem_Ico.mp hk).1) (Finset.mem_Ico.mp hk).2.le)
      (by positivity)
  have hKernelBound:=hKernel.trans
    (sum_quadratic_div_reciprocal_kernel_le a b c ha hb hc hR hRQ)
  have hDiscard:0 <= Finset.sum (Finset.Icc 1 R) F / (R:Real) :=
    div_nonneg (Finset.sum_nonneg (fun n _ => hF n)) (Nat.cast_nonneg R)
  rw [sum_Ioc_div_eq_abel F hR hRQ]
  calc
    Finset.sum (Finset.Icc 1 Q) F / (Q:Real) -
        Finset.sum (Finset.Icc 1 R) F / (R:Real) +
          Finset.sum (Finset.Ico R Q)
            (fun k => Finset.sum (Finset.Icc 1 k) F / ((k:Real) * ((k:Real) + 1))) <=
        (a / (R:Real) + b + c * (Q:Real)) +
          (a / (R:Real) + b * (1 + Real.log (Q:Real)) + c * (Q:Real)):=by
      linarith
    _ = 2 * a / (R:Real) + b * (2 + Real.log (Q:Real)) +
        2 * c * (Q:Real):=by ring
theorem sum_Ioc_div_le_of_scaled_quadratic_partial_sums
    (F:Nat -> Real) (L a b c:Real) (hL:0 <= L)
    (ha:0 <= a) (hb:0 <= b) (hc:0 <= c) (hF:forall n,0 <= F n)
    {R Q:Nat} (hR:1 <= R) (hRQ:R <= Q)
    (hBound:forall k:Nat,1 <= k -> k <= Q ->
      Finset.sum (Finset.Icc 1 k) F <= L * (a + b * (k:Real) + c * (k:Real) ^ 2)) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n:Real)) <=
      L * (2 * a / (R:Real) + b * (2 + Real.log (Q:Real)) +
        2 * c * (Q:Real)):=by
  have hScaled:forall k:Nat,1 <= k -> k <= Q ->
      Finset.sum (Finset.Icc 1 k) F <=
        L * a + (L * b) * (k:Real) + (L * c) * (k:Real) ^ 2:=by
    intro k hk hkQ
    calc
      Finset.sum (Finset.Icc 1 k) F <=
          L * (a + b * (k:Real) + c * (k:Real) ^ 2):=hBound k hk hkQ
      _ = L * a + (L * b) * (k:Real) + (L * c) * (k:Real) ^ 2:=by ring
  calc
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n:Real)) <=
        2 * (L * a) / (R:Real) + (L * b) * (2 + Real.log (Q:Real)) +
          2 * (L * c) * (Q:Real) :=
      sum_Ioc_div_le_of_quadratic_partial_sums F (L * a) (L * b) (L * c)
        (by positivity) (by positivity) (by positivity) hF hR hRQ hScaled
    _ = L * (2 * a / (R:Real) + b * (2 + Real.log (Q:Real)) +
        2 * c * (Q:Real)):=by ring
end BombieriVinogradov.RealAnalysis
end
section
open Finset
namespace BombieriVinogradov
theorem sum_character_range_modulus_eq_zero {N:ℕ} [NeZero N]
    (chi:DirichletCharacter ℂ N) (hchi:chi ≠ 1) :
    ∑ n ∈ range N,chi n = 0:=by
  calc
    ∑ n ∈ range N,chi n = ∑ a:ZMod N,chi a:=by
      refine Finset.sum_bij (s:=range N) (t:=univ)
        (f:=fun n:ℕ => chi n) (g:=fun a:ZMod N => chi a)
        (fun n _hn => (n:ZMod N)) ?_ ?_ ?_ ?_
      · intro n hn
        simp
      · intro a ha b hb hab
        have hval:=congrArg ZMod.val hab
        simpa [ZMod.val_natCast_of_lt (mem_range.mp ha),
          ZMod.val_natCast_of_lt (mem_range.mp hb)] using hval
      · intro a ha
        exact ⟨a.val,mem_range.mpr a.val_lt,a.natCast_zmod_val⟩
      · intro n hn
        rfl
    _ = 0:=chi.sum_eq_zero_of_ne_one hchi
end BombieriVinogradov
end
section
namespace BombieriVinogradov.DirichletCharacter
theorem primitiveCharacter_ne_one_of_ne_one {N:Nat} [NeZero N]
    (chi : _root_.DirichletCharacter Complex N) (hchi:chi ≠ 1) :
    chi.primitiveCharacter ≠ 1:=by
  intro hprimitive
  apply hchi
  rw [← chi.changeLevel_primitiveCharacter,hprimitive]
  simp
end BombieriVinogradov.DirichletCharacter
end
section
open scoped Classical
namespace BombieriVinogradov.DirichletCharacter
theorem card_nonprincipal_add_one_eq_totient {N:Nat} [NeZero N] :
    (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card + 1 = N.totient:=by
  have hCard:=Finset.card_erase_add_one
    (Finset.mem_univ (1 : _root_.DirichletCharacter Complex N))
  rw [Finset.card_univ, <- Nat.card_eq_fintype_card,
    _root_.DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity Complex N] at hCard
  exact hCard
end BombieriVinogradov.DirichletCharacter
end
section
open scoped Classical
namespace BombieriVinogradov.DirichletCharacter
theorem card_primitive_nonprincipal_le_totient {N:Nat} [NeZero N] :
    ((LargeSieve.primitiveCharacters N).erase 1).card <= N.totient:=by
  calc
    ((LargeSieve.primitiveCharacters N).erase 1).card <=
        (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card :=
      Finset.card_le_card (Finset.erase_subset_erase 1
        (Finset.subset_univ (LargeSieve.primitiveCharacters N)))
    _ <= (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card + 1 :=
      Nat.le_succ _
    _ = N.totient:=card_nonprincipal_add_one_eq_totient
end BombieriVinogradov.DirichletCharacter
end
section
namespace BombieriVinogradov.RealAnalysis
theorem rpow_mul_rpow_le_div_of_saving {X L b t delta w p:Real}
    (hX:1 <= X) (hL:1 <= L) (hLog:L ^ b <= X ^ delta)
    (hDegree:w + p <= b) (hGap:t + delta <= 1) :
    X ^ t * L ^ p <= X / L ^ w:=by
  have hXPos:0 < X:=zero_lt_one.trans_le hX
  have hLPos:0 < L:=zero_lt_one.trans_le hL
  have hWPos:0 < L ^ w:=Real.rpow_pos_of_pos hLPos w
  have hWNe:Ne (L ^ w) 0:=ne_of_gt hWPos
  have hLogDegree:L ^ (w + p) <= X ^ delta :=
    (Real.rpow_le_rpow_of_exponent_le hL hDegree).trans hLog
  have hProduct:(X ^ t * L ^ p) * L ^ w <= X:=by
    calc
      (X ^ t * L ^ p) * L ^ w = X ^ t * L ^ (w + p):=by
        rw [Real.rpow_add hLPos w p]
        ring
      _ <= X ^ t * X ^ delta :=
        mul_le_mul_of_nonneg_left hLogDegree (Real.rpow_nonneg hXPos.le t)
      _ = X ^ (t + delta):=(Real.rpow_add hXPos t delta).symm
      _ <= X ^ (1:Real):=Real.rpow_le_rpow_of_exponent_le hX hGap
      _ = X:=Real.rpow_one X
  calc
    X ^ t * L ^ p = (X ^ t * L ^ p) * L ^ w / L ^ w:=by field_simp
    _ <= X / L ^ w:=div_le_div_of_nonneg_right hProduct hWPos.le
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov
theorem divisorSigma_pair_inj (Q:Nat) :
    Set.InjOn (fun p:Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2))
      (Finset.sigma (Finset.Icc 1 Q) Nat.divisors:Set (Sigma (fun _ : Nat => Nat))):=by
  intro p hp q hq h
  have hDivisor:p.2 = q.2:=congrArg Prod.fst h
  have hQuotient:p.1 / p.2 = q.1 / q.2:=congrArg Prod.snd h
  have hpDvd:=Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2
  have hqDvd:=Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hq).2
  have hLevel:p.1 = q.1:=by
    calc
      p.1 = p.2 * (p.1 / p.2):=(Nat.mul_div_cancel' hpDvd).symm
      _ = q.2 * (q.1 / q.2):=by rw [hQuotient,hDivisor]
      _ = q.1:=Nat.mul_div_cancel' hqDvd
  exact Sigma.ext hLevel (heq_of_eq hDivisor)
theorem divisorSigma_pair_mem_product {Q:Nat} (p:Sigma (fun _ : Nat => Nat))
    (hp:(Finset.sigma (Finset.Icc 1 Q) Nat.divisors :
      Set (Sigma (fun _ : Nat => Nat))) p) :
    ((Finset.Icc 1 Q).product (Finset.Icc 1 Q):Set (Prod Nat Nat))
      (Prod.mk p.2 (p.1 / p.2)):=by
  have hData:=Finset.mem_sigma.mp hp
  have hRange:=Finset.mem_Icc.mp hData.1
  have hLevelPos:=Nat.lt_of_lt_of_le Nat.zero_lt_one hRange.1
  have hDvd:=Nat.dvd_of_mem_divisors hData.2
  have hDivisorPos:=Nat.pos_of_mem_divisors hData.2
  have hDivisorLe:=Nat.le_of_dvd hLevelPos hDvd
  exact Finset.mem_product.mpr (And.intro
    (Finset.mem_Icc.mpr (And.intro (Nat.succ_le_iff.mpr hDivisorPos)
      (hDivisorLe.trans hRange.2)))
    (Finset.mem_Icc.mpr (And.intro
      (Nat.succ_le_iff.mpr (Nat.div_pos hDivisorLe hDivisorPos))
      ((Nat.div_le_self p.1 p.2).trans hRange.2))))
end BombieriVinogradov
end
section
namespace BombieriVinogradov
theorem sum_divisors_le_sum_product (Q:Nat) (h g:Nat -> Nat -> Real)
    (hBound:forall n d:Nat,(Finset.Icc 1 Q:Set Nat) n ->
      (n.divisors:Set Nat) d -> h n d <= g d (n / d))
    (hNonneg:forall a b:Nat,(Finset.Icc 1 Q:Set Nat) a ->
      (Finset.Icc 1 Q:Set Nat) b -> 0 <= g a b) :
    Finset.sum (Finset.Icc 1 Q) (fun n => Finset.sum n.divisors (h n)) <=
      Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q) (g a)):=by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n => Finset.sum n.divisors (h n)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p:Sigma (fun _ : Nat => Nat) => h p.1 p.2) :=
      (Finset.sum_sigma (Finset.Icc 1 Q) Nat.divisors
        (fun p:Sigma (fun _ : Nat => Nat) => h p.1 p.2)).symm
    _ <= Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
        (fun p:Sigma (fun _ : Nat => Nat) => g p.2 (p.1 / p.2)) :=
      Finset.sum_le_sum (fun p hp =>
        hBound p.1 p.2 (Finset.mem_sigma.mp hp).1 (Finset.mem_sigma.mp hp).2)
    _ = Finset.sum ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
        (fun p:Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)))
        (fun z => g z.1 z.2) :=
      (Finset.sum_image (f:=fun z:Prod Nat Nat => g z.1 z.2) (divisorSigma_pair_inj Q)).symm
    _ <= Finset.sum ((Finset.Icc 1 Q).product (Finset.Icc 1 Q))
        (fun z => g z.1 z.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr (fun p hp => divisorSigma_pair_mem_product p hp))
        (fun z hz _ => hNonneg z.1 z.2 (Finset.mem_product.mp hz).1
          (Finset.mem_product.mp hz).2)
    _ = Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q) (g a)) :=
      Finset.sum_product (Finset.Icc 1 Q) (Finset.Icc 1 Q) (fun z:Prod Nat Nat => g z.1 z.2)
end BombieriVinogradov
end
section
namespace BombieriVinogradov
theorem one_div_nat_eq_divisor_reciprocal_product {n d:Nat} (hd:Dvd.dvd d n) :
    1 / (n:Real) = 1 / (d:Real) * (1 / ((n / d:Nat):Real)):=by
  rw [one_div_mul_one_div, <- Nat.cast_mul,Nat.mul_div_cancel' hd]
end BombieriVinogradov
end
section
namespace BombieriVinogradov
theorem sum_divisor_card_div_le_sum_one_div_sq (Q:Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n:Nat => (n.divisors.card:Real) / (n:Real)) <=
      (Finset.sum (Finset.Icc 1 Q) (fun n:Nat => 1 / (n:Real))) ^ 2:=by
  have hExpand :
      Finset.sum (Finset.Icc 1 Q) (fun n:Nat => (n.divisors.card:Real) / (n:Real)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p:Sigma (fun _ : Nat => Nat) => 1 / (p.1:Real)):=by
    rw [Finset.sum_sigma (Finset.Icc 1 Q) Nat.divisors
      (fun p:Sigma (fun _ : Nat => Nat) => 1 / (p.1:Real))]
    apply Finset.sum_congr rfl
    intro n _hn
    change (n.divisors.card:Real) / (n:Real) =
      Finset.sum n.divisors (fun _ => 1 / (n:Real))
    rw [Finset.sum_const,nsmul_eq_mul]
    ring
  have hSubset:forall z:Prod Nat Nat,
      ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
        (fun p:Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)) :
          Set (Prod Nat Nat)) z ->
      ((Finset.Icc 1 Q).product (Finset.Icc 1 Q):Set (Prod Nat Nat)) z:=by
    intro z hz
    have hData:=Finset.mem_image.mp hz
    rw [<- hData.choose_spec.2]
    exact divisorSigma_pair_mem_product hData.choose hData.choose_spec.1
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n:Nat => (n.divisors.card:Real) / (n:Real)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p:Sigma (fun _ : Nat => Nat) => 1 / (p.1:Real)):=hExpand
    _ = Finset.sum ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
          (fun p:Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)))
        (fun z => 1 / (z.1:Real) * (1 / (z.2:Real))):=by
      rw [Finset.sum_image (divisorSigma_pair_inj Q)]
      apply Finset.sum_congr rfl
      intro p hp
      exact one_div_nat_eq_divisor_reciprocal_product
        (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2)
    _ <= Finset.sum ((Finset.Icc 1 Q).product (Finset.Icc 1 Q))
        (fun z => 1 / (z.1:Real) * (1 / (z.2:Real))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun z _ _ =>
        mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg z.1))
          (one_div_nonneg.mpr (Nat.cast_nonneg z.2)))
    _ = Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q)
        (fun b => 1 / (a:Real) * (1 / (b:Real)))) :=
      Finset.sum_product (Finset.Icc 1 Q) (Finset.Icc 1 Q)
        (fun z:Prod Nat Nat => 1 / (z.1:Real) * (1 / (z.2:Real)))
    _ = (Finset.sum (Finset.Icc 1 Q) (fun n:Nat => 1 / (n:Real))) ^ 2:=by
      rw [<- Finset.sum_mul_sum]
      ring
end BombieriVinogradov
end
section
namespace BombieriVinogradov
theorem le_totient_mul_card_divisors {n:Nat} (hn:0 < n) :
    n <= n.totient * n.divisors.card:=by
  calc
    n = Finset.sum n.divisors Nat.totient:=(Nat.sum_totient n).symm
    _ <= Finset.sum n.divisors (fun _ => n.totient) :=
      Finset.sum_le_sum (fun d hd => Nat.le_of_dvd (Nat.totient_pos.mpr hn)
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
    _ = n.totient * n.divisors.card:=by
      rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
end BombieriVinogradov
end
section
namespace BombieriVinogradov
theorem one_div_totient_le_divisor_card_div {n:Nat} (hn:0 < n) :
    1 / (n.totient:Real) <= (n.divisors.card:Real) / (n:Real):=by
  have hnReal:(0:Real) < (n:Real):=Nat.cast_pos.mpr hn
  have hPhi:(0:Real) < (n.totient:Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have hCast:(n:Real) <= ((n.totient * n.divisors.card:Nat):Real) :=
    Nat.cast_le.mpr (le_totient_mul_card_divisors hn)
  rw [Nat.cast_mul] at hCast
  have hFirst:=div_le_div_of_nonneg_right hCast hPhi.le
  have hCancel :
      ((n.totient:Real) * (n.divisors.card:Real)) / (n.totient:Real) =
        (n.divisors.card:Real):=by field_simp
  rw [hCancel] at hFirst
  have hSecond:=div_le_div_of_nonneg_right hFirst hnReal.le
  have hNormalize :
      (n:Real) / (n.totient:Real) / (n:Real) = 1 / (n.totient:Real):=by field_simp
  rw [hNormalize] at hSecond
  exact hSecond
end BombieriVinogradov
end
section
namespace BombieriVinogradov
theorem sum_one_div_totient_le_sum_one_div_sq (Q:Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n:Nat => 1 / (n.totient:Real)) <=
      (Finset.sum (Finset.Icc 1 Q) (fun n:Nat => 1 / (n:Real))) ^ 2:=by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n:Nat => 1 / (n.totient:Real)) <=
        Finset.sum (Finset.Icc 1 Q) (fun n:Nat => (n.divisors.card:Real) / (n:Real)) :=
      Finset.sum_le_sum (fun n hn => one_div_totient_le_divisor_card_div
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1))
    _ <= (Finset.sum (Finset.Icc 1 Q) (fun n:Nat => 1 / (n:Real))) ^ 2 :=
      sum_divisor_card_div_le_sum_one_div_sq Q
theorem sum_one_div_totient_le_one_add_log_sq (Q:Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n:Nat => 1 / (n.totient:Real)) <=
      (1 + Real.log (Q:Real)) ^ 2:=by
  have hUpper:=RealAnalysis.sum_one_div_Icc_le_one_add_log Q
  have hNonneg:0 <= Finset.sum (Finset.Icc 1 Q) (fun n:Nat => 1 / (n:Real)) :=
    Finset.sum_nonneg (fun n _ => one_div_nonneg.mpr (Nat.cast_nonneg n))
  have hSquare :
      Finset.sum (Finset.Icc 1 Q) (fun n:Nat => 1 / (n:Real)) *
        Finset.sum (Finset.Icc 1 Q) (fun n:Nat => 1 / (n:Real)) <=
      (1 + Real.log (Q:Real)) * (1 + Real.log (Q:Real)) :=
    (mul_le_mul_of_nonneg_right hUpper hNonneg).trans
      (mul_le_mul_of_nonneg_left hUpper (hNonneg.trans hUpper))
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n:Nat => 1 / (n.totient:Real)) <=
        (Finset.sum (Finset.Icc 1 Q) (fun n:Nat => 1 / (n:Real))) ^ 2 :=
      sum_one_div_totient_le_sum_one_div_sq Q
    _ = Finset.sum (Finset.Icc 1 Q) (fun n:Nat => 1 / (n:Real)) *
        Finset.sum (Finset.Icc 1 Q) (fun n:Nat => 1 / (n:Real)):=by ring
    _ <= (1 + Real.log (Q:Real)) * (1 + Real.log (Q:Real)):=hSquare
    _ = (1 + Real.log (Q:Real)) ^ 2:=by ring
end BombieriVinogradov
end
section
namespace BombieriVinogradov.DirichletCharacter
theorem primitive_sigma_eq_of_lift_eq {d e N:Nat} [NeZero N]
    (hd:Dvd.dvd d N) (he:Dvd.dvd e N)
    (chi : _root_.DirichletCharacter Complex d) (psi : _root_.DirichletCharacter Complex e)
    (hchi:chi.IsPrimitive) (hpsi:psi.IsPrimitive)
    (h : _root_.DirichletCharacter.changeLevel hd chi =
      _root_.DirichletCharacter.changeLevel he psi) :
    (Sigma.mk d chi:Sigma (fun q:Nat => _root_.DirichletCharacter Complex q)) =
      Sigma.mk e psi:=by
  have hConductor:=congrArg
    (fun eta : _root_.DirichletCharacter Complex N => eta.conductor) h
  rw [_root_.DirichletCharacter.conductor_changeLevel,
    _root_.DirichletCharacter.conductor_changeLevel] at hConductor
  rw [(_root_.DirichletCharacter.isPrimitive_def chi).mp hchi,
    (_root_.DirichletCharacter.isPrimitive_def psi).mp hpsi] at hConductor
  subst e
  have hChar := _root_.DirichletCharacter.changeLevel_injective hd h
  cases hChar
  rfl
theorem primitiveCharacter_sigma_changeLevel_eq {d N:Nat} [NeZero N]
    (hd:Dvd.dvd d N) (chi : _root_.DirichletCharacter Complex d)
    (hchi:chi.IsPrimitive) :
    (Sigma.mk (_root_.DirichletCharacter.changeLevel hd chi).conductor
      (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter :
        Sigma (fun q:Nat => _root_.DirichletCharacter Complex q)) = Sigma.mk d chi:=by
  exact primitive_sigma_eq_of_lift_eq
    (_root_.DirichletCharacter.changeLevel hd chi).conductor_dvd_level hd
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter chi
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter_isPrimitive hchi
    (_root_.DirichletCharacter.changeLevel hd chi).changeLevel_primitiveCharacter
end BombieriVinogradov.DirichletCharacter
end
section
open scoped Classical
namespace BombieriVinogradov.DirichletCharacter
theorem sum_nonprincipal_eq_sum_primitive_conductors {N:Nat} [NeZero N]
    (F:(q:Nat) -> _root_.DirichletCharacter Complex q -> Real) :
    Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
      (fun chi => F chi.conductor chi.primitiveCharacter) =
    Finset.sum N.divisors (fun q =>
      Finset.sum ((LargeSieve.primitiveCharacters q).erase 1) (F q)):=by
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p hp => _root_.DirichletCharacter.changeLevel
      (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2)
    ?mem ?inj ?surj ?weight
  case mem =>
    intro p hp
    have hChar:=(Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1
    apply Finset.mem_erase.mpr
    exact And.intro
      (fun h => hChar ((_root_.DirichletCharacter.changeLevel_eq_one_iff _).mp h))
      (Finset.mem_univ _)
  case inj =>
    intro p hp q hq h
    exact primitive_sigma_eq_of_lift_eq _ _ p.2 q.2
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).2).2 h
  case surj =>
    intro chi hchi
    exact Exists.intro (Sigma.mk chi.conductor chi.primitiveCharacter)
      (Exists.intro (Finset.mem_sigma.mpr (And.intro
        (Nat.mem_divisors.mpr (And.intro chi.conductor_dvd_level (NeZero.ne N)))
        (Finset.mem_erase.mpr (And.intro
          (primitiveCharacter_ne_one_of_ne_one chi (Finset.mem_erase.mp hchi).1)
          (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _)
            chi.primitiveCharacter_isPrimitive)))))) chi.changeLevel_primitiveCharacter)
  case weight =>
    intro p hp
    exact (congrArg (fun z:Sigma (fun q:Nat => _root_.DirichletCharacter Complex q) =>
      F z.1 z.2) (primitiveCharacter_sigma_changeLevel_eq
        (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2
        (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2)).symm
end BombieriVinogradov.DirichletCharacter
end
section
namespace BombieriVinogradov.DirichletCharacter
theorem principal_natCast_eq_indicator (N n:Nat) :
    (1 : _root_.DirichletCharacter Complex N) (n:ZMod N) =
      if Nat.Coprime n N then 1 else 0:=by
  by_cases h:Nat.Coprime n N
  case pos =>
    rw [if_pos h]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr h)
  case neg =>
    rw [if_neg h]
    exact (1 : _root_.DirichletCharacter Complex N).map_nonunit
      (fun hUnit => h ((ZMod.isUnit_iff_coprime n N).mp hUnit))
end BombieriVinogradov.DirichletCharacter
end
section
namespace BombieriVinogradov.RealAnalysis
theorem eventually_log_rpow_le_rpow (b:Real) {delta:Real} (hDelta:0 < delta) :
    Filter.Eventually (fun X:Real => (Real.log X) ^ b <= X ^ delta) Filter.atTop:=by
  have hBound:=(_root_.isLittleO_log_rpow_rpow_atTop b hDelta).def
    (show (0:Real) < 1 from zero_lt_one)
  refine (hBound.and (Filter.eventually_ge_atTop (1:Real))).mono ?_
  intro X h
  have hX:0 <= X:=zero_le_one.trans h.2
  have hLog:0 <= (Real.log X) ^ b:=Real.rpow_nonneg (Real.log_nonneg h.2) b
  have hPower:0 <= X ^ delta:=Real.rpow_nonneg hX delta
  simpa only [Real.norm_of_nonneg hLog,Real.norm_of_nonneg hPower,one_mul] using h.1
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem floor_rpow_le_self {X theta:Real} (hX:1 <= X) (hTheta:theta <= 1) :
    (Nat.floor (X ^ theta):Real) <= X:=by
  calc
    (Nat.floor (X ^ theta):Real) <= X ^ theta :=
      Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hX) theta)
    _ <= X ^ (1:Real):=Real.rpow_le_rpow_of_exponent_le hX hTheta
    _ = X:=Real.rpow_one X
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
section
theorem weighted_bombieri_vinogradov (evidenceBV : FixedFee.Facts)
    (theta:Real) (hTheta:theta < 1 / 2) (A:Real) (hA:1 <= A) :
    exists C:Real,And (0 < C) (forall {X:Real},3 <= X ->
      averageWeightedDiscrepancy X (Nat.floor (X ^ theta)) <=
        C * (X / (Real.log X) ^ A)) :=
  evidenceBV.bv theta hTheta A hA
end
end BombieriVinogradov.WeightedBombieriVinogradov
end
section
namespace BombieriVinogradov.RealAnalysis
theorem bounded_log_rescaling {X T A K:Real}
    (hX:3 <= X) (hXT:X <= T) (hA:1 <= A) (hK:0 <= K) :
    K <= ((K + 1) * (Real.log T) ^ A) *
      (X / (Real.log X) ^ A):=by
  have hXPos:0 < X:=by linarith
  have hTPos:0 < T:=hXPos.trans_le hXT
  have hXOne:1 <= X:=by linarith
  have hLogXOne:1 <= Real.log X:=by
    have hLogThree:1 <= Real.log (3:Real):=by
      rw [Real.le_log_iff_exp_le (by linarith:(0:Real) < 3)]
      exact Real.exp_one_lt_three.le
    exact hLogThree.trans (Real.log_le_log (by linarith) hX)
  have hLogOrder:Real.log X <= Real.log T :=
    Real.log_le_log hXPos hXT
  have hPower:(Real.log X) ^ A <= (Real.log T) ^ A :=
    Real.rpow_le_rpow (by linarith) hLogOrder (by linarith)
  have hPowerPos:0 < (Real.log X) ^ A :=
    Real.rpow_pos_of_pos (by linarith) A
  have hProduct :
      (Real.log X) ^ A <= (Real.log T) ^ A * X:=by
    calc
      (Real.log X) ^ A = (Real.log X) ^ A * 1:=by ring
      _ <= (Real.log T) ^ A * X :=
        mul_le_mul hPower hXOne (by linarith)
          (Real.rpow_nonneg (by linarith) A)
  have hScale :
      1 <= (Real.log T) ^ A * (X / (Real.log X) ^ A):=by
    apply le_of_mul_le_mul_right
    case a0 => exact hPowerPos
    case bc =>
      calc
        1 * (Real.log X) ^ A = (Real.log X) ^ A:=by ring
        _ <= (Real.log T) ^ A * X:=hProduct
        _ = ((Real.log T) ^ A * (X / (Real.log X) ^ A)) *
            (Real.log X) ^ A:=by field_simp
  calc
    K <= K + 1:=by linarith
    _ = (K + 1) * 1:=by ring
    _ <= (K + 1) *
        ((Real.log T) ^ A * (X / (Real.log X) ^ A)) :=
      mul_le_mul_of_nonneg_left hScale (by linarith)
    _ = ((K + 1) * (Real.log T) ^ A) *
        (X / (Real.log X) ^ A):=by ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem eventually_primePowerMeanError
    (theta:Real) (hTheta:theta < 1 / 2) (A:Real) :
    Filter.Eventually (fun X:Real =>
      (Nat.floor (X ^ theta):Real) *
          (4 * Real.sqrt X * Real.log X) <=
        4 * (X / (Real.log X) ^ A)) Filter.atTop:=by
  let delta:Real:=1 / 2 - theta
  have hDelta:0 < delta:=by
    dsimp [delta]
    linarith
  have hSaving :=
    RealAnalysis.eventually_log_rpow_le_rpow (A + 1) hDelta
  have hLarge:=Filter.eventually_ge_atTop (Real.exp (4:Real))
  refine (hSaving.and hLarge).mono ?_
  intro X h
  have hX:Real.exp (4:Real) <= X:=h.2
  have hXPos:0 < X:=(Real.exp_pos (4:Real)).trans_le hX
  have hXOne:1 <= X :=
    (Real.one_le_exp (show (0:Real) <= 4 by positivity)).trans hX
  have hLogFour:4 <= Real.log X :=
    (Real.le_log_iff_exp_le hXPos).mpr hX
  have hLogOne:1 <= Real.log X:=by linarith
  have hCutoff:(Nat.floor (X ^ theta):Real) <= X ^ theta :=
    Nat.floor_le (Real.rpow_nonneg hXPos.le theta)
  have hTransfer :
      X ^ (theta + 1 / 2) * (Real.log X) ^ (1:Real) <=
        X / (Real.log X) ^ A :=
    RealAnalysis.rpow_mul_rpow_le_div_of_saving hXOne hLogOne h.1
      (by linarith) (by dsimp [delta]; linarith)
  calc
    (Nat.floor (X ^ theta):Real) *
        (4 * Real.sqrt X * Real.log X) <=
      X ^ theta * (4 * Real.sqrt X * Real.log X) :=
        mul_le_mul_of_nonneg_right hCutoff (by positivity)
    _ = 4 * (X ^ (theta + 1 / 2) * (Real.log X) ^ (1:Real)):=by
      rw [Real.sqrt_eq_rpow,Real.rpow_add hXPos theta (1 / 2),
        Real.rpow_one]
      ring
    _ <= 4 * (X / (Real.log X) ^ A) :=
      mul_le_mul_of_nonneg_left hTransfer (by positivity)
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem primePowerMeanError_global
    (theta:Real) (hTheta:theta < 1 / 2)
    (A:Real) (hA:1 <= A) :
    exists C:Real,And (0 < C) (forall {X:Real},3 <= X ->
      (Nat.floor (X ^ theta):Real) *
          (4 * Real.sqrt X * Real.log X) <=
        C * (X / (Real.log X) ^ A)):=by
  have hEventually:=eventually_primePowerMeanError theta hTheta A
  choose M hTail using Filter.eventually_atTop.mp hEventually
  let T:Real:=max 3 M
  let K:Real:=T * (4 * Real.sqrt T * Real.log T)
  let Cb:Real:=(K + 1) * (Real.log T) ^ A
  have hMT:M <= T:=le_max_right 3 M
  have hThreeT:3 <= T:=le_max_left 3 M
  have hTPos:0 < T:=by linarith
  have hLogTPos:0 < Real.log T:=Real.log_pos (by linarith)
  have hK:0 <= K:=by
    dsimp [K]
    positivity
  have hCb:0 < Cb:=by
    dsimp [Cb]
    positivity
  refine Exists.intro (4 + Cb) (And.intro (by positivity) ?_)
  intro X hX
  have hXPos:0 < X:=by linarith
  have hXOne:1 <= X:=by linarith
  have hLogXPos:0 < Real.log X:=Real.log_pos (by linarith)
  have hScaleNonneg:0 <= X / (Real.log X) ^ A :=
    div_nonneg hXPos.le (Real.rpow_nonneg hLogXPos.le A)
  by_cases hLarge:T <= X
  case pos =>
    have hEvent:=hTail X (hMT.trans hLarge)
    calc
      (Nat.floor (X ^ theta):Real) *
          (4 * Real.sqrt X * Real.log X) <=
        4 * (X / (Real.log X) ^ A):=hEvent
      _ <= (4 + Cb) * (X / (Real.log X) ^ A) :=
        mul_le_mul_of_nonneg_right (by linarith) hScaleNonneg
  case neg =>
    have hXT:X <= T:=(lt_of_not_ge hLarge).le
    have hThetaOne:theta <= 1:=by linarith
    have hCutoffX:(Nat.floor (X ^ theta):Real) <= X :=
      RealAnalysis.floor_rpow_le_self hXOne hThetaOne
    have hCutoffT:(Nat.floor (X ^ theta):Real) <= T :=
      hCutoffX.trans hXT
    have hLogOrder:Real.log X <= Real.log T :=
      Real.log_le_log hXPos hXT
    have hFourSqrt:4 * Real.sqrt X <= 4 * Real.sqrt T :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hXT) (by positivity)
    have hInner:4 * Real.sqrt X * Real.log X <=
        4 * Real.sqrt T * Real.log T :=
      mul_le_mul hFourSqrt hLogOrder (Real.log_nonneg hXOne) (by positivity)
    have hBound:(Nat.floor (X ^ theta):Real) *
        (4 * Real.sqrt X * Real.log X) <= K:=by
      dsimp [K]
      exact mul_le_mul hCutoffT hInner (by positivity) (by linarith)
    have hRescale:K <= Cb * (X / (Real.log X) ^ A):=by
      simpa only [Cb] using
        (RealAnalysis.bounded_log_rescaling hX hXT hA hK)
    calc
      (Nat.floor (X ^ theta):Real) *
          (4 * Real.sqrt X * Real.log X) <=
        Cb * (X / (Real.log X) ^ A):=hBound.trans hRescale
      _ <= (4 + Cb) * (X / (Real.log X) ^ A) :=
        mul_le_mul_of_nonneg_right (by linarith) hScaleNonneg
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
section
theorem weighted_to_prime_counting (evidenceBV : FixedFee.Facts):Statement:=by
  rw [statement_iff_average]
  intro theta hTheta A hA
  choose Cw hCw hWeighted using
    WeightedBombieriVinogradov.weighted_bombieri_vinogradov (evidenceBV := evidenceBV)
      theta hTheta A hA
  choose Cp hCp hPrimePower using
    primePowerMeanError_global theta hTheta A hA
  have hLogTwo:0 < Real.log (2:Real):=Real.log_pos (by norm_num)
  let C:Real:=(Cw + Cp) / Real.log (2:Real)
  have hC:0 < C:=by
    dsimp [C]
    positivity
  refine Exists.intro C (And.intro hC ?_)
  intro X hX
  have hWeightedX:=hWeighted hX
  have hPrimePowerX:=hPrimePower hX
  have hAverage :=
    averagePrimeDiscrepancy_le (theta:=theta) hX
  have hNumerator :
      WeightedBombieriVinogradov.averageWeightedDiscrepancy X
          (Nat.floor (X ^ theta)) +
        (Nat.floor (X ^ theta):Real) *
          (4 * Real.sqrt X * Real.log X) <=
      (Cw + Cp) * (X / (Real.log X) ^ A):=by
    calc
      WeightedBombieriVinogradov.averageWeightedDiscrepancy X
            (Nat.floor (X ^ theta)) +
          (Nat.floor (X ^ theta):Real) *
            (4 * Real.sqrt X * Real.log X) <=
        Cw * (X / (Real.log X) ^ A) +
          Cp * (X / (Real.log X) ^ A) :=
            add_le_add hWeightedX hPrimePowerX
      _ = (Cw + Cp) * (X / (Real.log X) ^ A):=by ring
  calc
    averagePrimeDiscrepancy X theta <=
        (WeightedBombieriVinogradov.averageWeightedDiscrepancy X
            (Nat.floor (X ^ theta)) +
          (Nat.floor (X ^ theta):Real) *
            (4 * Real.sqrt X * Real.log X)) /
              Real.log (2:Real):=hAverage
    _ <= ((Cw + Cp) * (X / (Real.log X) ^ A)) /
        Real.log (2:Real) :=
      div_le_div_of_nonneg_right hNumerator hLogTwo.le
    _ = C * X / (Real.log X) ^ A:=by
      dsimp [C]
      ring
end
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov
section
theorem bombieriVinogradov (evidenceBV : FixedFee.Facts) : _root_.BombieriVinogradov:=by
  exact PrimeCountingConversion.weighted_to_prime_counting (evidenceBV := evidenceBV)
end
end BombieriVinogradov
end
section
open Finset Real
open scoped BigOperators
namespace TwinH2.PrimeConditions
private theorem residue_discrepancy_le {x:ℝ} {q:ℕ} (hq:0 < q) (a:(ZMod q)ˣ) :
    BombieriVinogradov.primeDiscrepancy x q a ≤ BombieriVinogradov.maxPrimeDiscrepancy x q:=by
  letI:NeZero q:=⟨hq.ne'⟩
  exact le_ciSup (Set.finite_range (BombieriVinogradov.primeDiscrepancy x q)).bddAbove a
private theorem residue_max_nonneg (x:ℝ) (q:ℕ) (hq:0 < q) :
    0 ≤ BombieriVinogradov.maxPrimeDiscrepancy x q :=
  (abs_nonneg _).trans (residue_discrepancy_le hq 1)
section
theorem prime_residue_endpoint (evidenceBV : FixedFee.Facts) {A:ℝ} (hA:1 ≤ A) :
    ∃ C:ℝ,0 < C ∧ ∀ x:ℝ,3 ≤ x → ∀ q:ℕ,0 < q → (q:ℝ) ≤ x ^ (1/3:ℝ) →
      ∀ a:(ZMod q)ˣ,BombieriVinogradov.primeDiscrepancy x q a ≤ C*x/(Real.log x)^A:=by
  have hAverage := BombieriVinogradov.statement_iff_average.mp
    (BombieriVinogradov.bombieriVinogradov evidenceBV)
  obtain ⟨C,hC,h⟩ := hAverage (1/3:ℝ) (by norm_num) A hA
  refine ⟨C,hC, ?_⟩
  intro x hx q hq hbound a
  have hmem:q ∈ Icc (1:ℕ) ⌊x^(1/3:ℝ)⌋₊ := Finset.mem_Icc.mpr ⟨hq,Nat.le_floor hbound⟩
  calc
    _ ≤ BombieriVinogradov.maxPrimeDiscrepancy x q:=residue_discrepancy_le hq a
    _ ≤ BombieriVinogradov.averagePrimeDiscrepancy x (1/3):=by
      apply Finset.single_le_sum _ hmem
      exact fun i hi => residue_max_nonneg x i (Finset.mem_Icc.mp hi).1
    _ ≤ _ := h x hx
end
end TwinH2.PrimeConditions
end
section
open Filter Finset
open scoped BigOperators
namespace TwinH2.PrimeConditions
theorem five_sixths_le_log_quotient {x A:ℝ} (hx:1 < x)
    (hlog:(Real.log x)^A ≤ x^(1/6:ℝ)) :
    x^(5/6:ℝ) ≤ x / (Real.log x)^A:=by
  have hx0:0 < x:=by linarith
  have hl:0 < (Real.log x)^A:=Real.rpow_pos_of_pos (Real.log_pos hx) _
  apply (le_div_iff₀ hl).2
  calc
    x^(5/6:ℝ) * (Real.log x)^A ≤ x^(5/6:ℝ) * x^(1/6:ℝ) :=
      mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx0.le _)
    _ = x:=by rw [← Real.rpow_add hx0]; norm_num
section
theorem centered_prime_endpoint_all_moduli (evidenceBV : FixedFee.Facts) {A:ℝ} (hA:1 ≤ A) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ x:ℝ in atTop, ∀ q:ℕ,0 < q →
      ∀ r:ℕ,r.Coprime q →
      |centeredPrimeEndpoint x q r| ≤ C*x/(Real.log x)^A:=by
  obtain ⟨C,hC,hsmall⟩:=prime_residue_endpoint (evidenceBV := evidenceBV) hA
  refine ⟨C+4,by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ),
    log_rpow_le_rpow_eventually A (by norm_num:(0:ℝ)<1/6)] with x hx hlog
  intro q hq r hr
  have hx1:1 < x:=by linarith
  have hx0:0 < x:=by linarith
  have hl:0 < (Real.log x)^A:=Real.rpow_pos_of_pos (Real.log_pos hx1) _
  have hpower:=five_sixths_le_log_quotient hx1 hlog
  by_cases hqsmall:(q:ℝ) ≤ x^(1/3:ℝ)
  · have hs:=hsmall x hx q hq hqsmall (ZMod.unitOfCoprime r hr)
    rw [← ordinaryDefect_endpoint hx0.le hr] at hs
    have hqbound:(q:ℝ) ≤ x / (Real.log x)^A :=
      hqsmall.trans ((Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)).trans hpower)
    calc
      _ ≤ |ordinaryDefect (endpointPrimes x) q r| + q :=
        centeredPrimeEndpoint_le_ordinary hq
      _ ≤ C*x/(Real.log x)^A + x/(Real.log x)^A:=add_le_add hs hqbound
      _ = (C+1)*x/(Real.log x)^A:=by ring
      _ ≤ (C+4)*x/(Real.log x)^A :=
        div_le_div_of_nonneg_right (by nlinarith) hl.le
  · have hlarge:x^(1/3:ℝ) ≤ (q:ℝ):=le_of_lt (lt_of_not_ge hqsmall)
    calc
      _ ≤ x/q + 1 + 2*x/Real.sqrt q:=centeredPrimeEndpoint_trivial hx0.le hq
      _ ≤ 4*x^(5/6:ℝ):=large_modulus_scalar hx1.le hq hlarge
      _ ≤ 4*(x/(Real.log x)^A):=mul_le_mul_of_nonneg_left hpower (by norm_num)
      _ ≤ (C+4)*(x/(Real.log x)^A) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (C+4)*x/(Real.log x)^A:=by ring
end
section
theorem centered_prime_interval_all_moduli (evidenceBV : FixedFee.Facts) {A:ℝ} (hA:1 ≤ A) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ T:ℝ in atTop,
      ∀ u v:ℝ,T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q:ℕ,0 < q → ∀ r:ℕ,r.Coprime q →
      |∑ p ∈ shortPrimeInterval u v,classDefect q r p| ≤ C*T/(Real.log T)^A:=by
  obtain ⟨C,hC,he⟩:=centered_prime_endpoint_all_moduli (evidenceBV := evidenceBV) hA
  obtain ⟨T₀,hT₀⟩:=eventually_atTop.1 he
  refine ⟨4*C,by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max T₀ 3)] with T hT
  have hT0:T₀ ≤ T:=(le_max_left _ _).trans hT
  have hT3:3 ≤ T:=(le_max_right _ _).trans hT
  have hTpos:0 < T:=by linarith
  have hlogT:0 < Real.log T:=Real.log_pos (by linarith)
  have hpT:0 < (Real.log T)^A:=Real.rpow_pos_of_pos hlogT _
  have hscale (x:ℝ) (hx:T ≤ x) (hx2:x ≤ 2*T) :
      C*x/(Real.log x)^A ≤ 2*C*T/(Real.log T)^A:=by
    have hx0:0 ≤ x:=hTpos.le.trans hx
    have hlogx:Real.log T ≤ Real.log x:=Real.log_le_log hTpos hx
    have hpow:(Real.log T)^A ≤ (Real.log x)^A :=
      Real.rpow_le_rpow hlogT.le hlogx (by linarith)
    calc
      _ ≤ C*x/(Real.log T)^A :=
        div_le_div_of_nonneg_left (by positivity) hpT hpow
      _ ≤ C*(2*T)/(Real.log T)^A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 hC.le) hpT.le
      _ = _ := by ring
  intro u v hTu huv hvT q hq r hr
  have hu:=(hT₀ u (hT0.trans hTu) q hq r hr).trans (hscale u hTu (huv.trans hvT))
  have hv:=(hT₀ v (hT0.trans (hTu.trans huv)) q hq r hr).trans
    (hscale v (hTu.trans huv) hvT)
  rw [centeredPrimeInterval_eq_sub huv]
  calc
    _ ≤ |centeredPrimeEndpoint v q r| + |centeredPrimeEndpoint u q r| := abs_sub _ _
    _ ≤ 2*C*T/(Real.log T)^A + 2*C*T/(Real.log T)^A:=add_le_add hv hu
    _ = _ := by ring
end
section
theorem prime_interval_siegelWalfisz (evidenceBV : FixedFee.Facts) {A:ℝ} (hA:1 ≤ A) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ T:ℝ in atTop,
      ∀ u v:ℝ,T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q d:ℕ,0 < q → 0 < d → ∀ r:ℕ,r.Coprime q →
      |∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          classDefect q r p| ≤ C*T*(d.divisors.card:ℝ)/(Real.log T)^A:=by
  obtain ⟨C,hC,hinterval⟩:=centered_prime_interval_all_moduli (evidenceBV := evidenceBV) hA
  refine ⟨C+1,by linarith, ?_⟩
  filter_upwards [hinterval,eventually_ge_atTop (3:ℝ),
    log_rpow_le_rpow_eventually A (by norm_num:(0:ℝ)<1)] with T hT hT3 hlog
  intro u v hTu huv hvT q d hq hd r hr
  have hlogT:0 < (Real.log T)^A :=
    Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hbase:1 ≤ T/(Real.log T)^A:=by
    apply (le_div_iff₀ hlogT).2
    simpa only [one_mul,Real.rpow_one] using hlog
  have hτ:(1:ℝ) ≤ d.divisors.card:=by exact_mod_cast divisors_card_pos hd.ne'
  have hω:(d.primeFactors.card:ℝ) ≤ d.divisors.card:=by
    exact_mod_cast primeFactors_card_le_divisors_card hd.ne'
  have he:=siegelWalfisz_auxiliary (shortPrimeInterval u v)
    (fun p hp => endpointPrimes_prime (Finset.mem_sdiff.mp hp).1) hq hd.ne' r
  have hc:=hT u v hTu huv hvT q hq r hr
  calc
    _ ≤ |∑ p ∈ shortPrimeInterval u v,classDefect q r p| + d.primeFactors.card:=he
    _ ≤ C*T/(Real.log T)^A + (d.divisors.card:ℝ):=add_le_add hc hω
    _ ≤ C*(T/(Real.log T)^A)*(d.divisors.card:ℝ) +
        (T/(Real.log T)^A)*(d.divisors.card:ℝ):=by
      apply add_le_add
      · have hmul:=mul_le_mul_of_nonneg_left hτ
          (mul_nonneg hC.le (by linarith:0 ≤ T/(Real.log T)^A))
        simpa only [mul_one,mul_div_assoc] using hmul
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hbase
          (Nat.cast_nonneg d.divisors.card)
    _ = (C+1)*T*(d.divisors.card:ℝ)/(Real.log T)^A:=by ring
end
section
theorem prime_interval_siegelWalfisz_any_power (evidenceBV : FixedFee.Facts) (A:ℝ) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ T:ℝ in atTop,
      ∀ u v:ℝ,T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q d:ℕ,0 < q → 0 < d → ∀ r:ℕ,r.Coprime q →
      |∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          classDefect q r p| ≤ C*T*(d.divisors.card:ℝ)/(Real.log T)^A:=by
  obtain ⟨C,hC,h⟩:=prime_interval_siegelWalfisz (evidenceBV := evidenceBV) (A:=max 1 A) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (3:ℝ)] with T hT hlog hT3
  intro u v hTu huv hvT q d hq hd r hr
  have hp:(Real.log T)^A ≤ (Real.log T)^(max 1 A) :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _)
  exact (hT u v hTu huv hvT q d hq hd r hr).trans
    (div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos (by linarith:0 < Real.log T) A) hp)
end
section
theorem prime_interval_siegelWalfisz_complex (evidenceBV : FixedFee.Facts) (A:ℝ) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ T:ℝ in atTop,
      ∀ u v:ℝ,T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q d:ℕ,0 < q → 0 < d → ∀ r:ℕ,r.Coprime q →
      ‖∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          (classDefect q r p:ℂ)‖ ≤ C*T*(d.divisors.card:ℝ)/(Real.log T)^A:=by
  obtain ⟨C,hC,h⟩:=prime_interval_siegelWalfisz_any_power (evidenceBV := evidenceBV) A
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T hT
  intro u v hTu huv hvT q d hq hd r hr
  simpa only [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] using
    hT u v hTu huv hvT q d hq hd r hr
end
end TwinH2.PrimeConditions
end
section
open Filter Finset
open scoped BigOperators
namespace TwinH2.PrimeConditions
theorem character_residue_expansion (s:Finset ℕ) {q:ℕ} (hq:0 < q)
    (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1) :
    (∑ p ∈ s,χ (p:ZMod q)) =
      ∑ r ∈ range q,χ (r:ZMod q) *
        ∑ p ∈ s,(classDefect q r p:ℂ):=by
  classical
  letI:NeZero q:=⟨hq.ne'⟩
  have hz:(∑ r ∈ range q,χ (r:ZMod q)) = 0 :=
    BombieriVinogradov.sum_character_range_modulus_eq_zero χ hχ
  have he (p:ℕ) :
      (∑ r ∈ range q,χ (r:ZMod q) *
        (classDefect q r p:ℂ)) = χ (p:ZMod q):=by
    have hi :
        (∑ r ∈ range q,χ (r:ZMod q) *
          (if p % q = r % q then (1:ℂ) else 0)) = χ (p:ZMod q):=by
      calc
        _ = ∑ r ∈ range q,if r = p % q then χ (r:ZMod q) else 0:=by
          apply sum_congr rfl
          intro r hr
          have hrmod:r % q = r:=Nat.mod_eq_of_lt (mem_range.mp hr)
          rw [hrmod]
          by_cases hp:r = p % q
          · simp [hp]
          · simp [hp,Ne.symm hp]
        _ = χ ((p % q:ℕ):ZMod q):=by
          simp [Nat.mod_lt _ hq]
        _ = χ (p:ZMod q):=by simp
    simp only [classDefect,Complex.ofReal_sub,Complex.ofReal_div,
      Complex.ofReal_natCast,apply_ite,Complex.ofReal_one,
      Complex.ofReal_zero]
    simp_rw [mul_sub]
    rw [sum_sub_distrib,hi, ← sum_mul,hz,zero_mul,sub_zero]
  calc
    _ = ∑ p ∈ s, ∑ r ∈ range q,
        χ (r:ZMod q) * (classDefect q r p:ℂ):=by
      apply sum_congr rfl
      intro p _
      exact (he p).symm
    _ = ∑ r ∈ range q, ∑ p ∈ s,
        χ (r:ZMod q) * (classDefect q r p:ℂ):=sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro r _
      rw [mul_sum]
theorem character_norm_le_residue_bound (s:Finset ℕ) {q:ℕ} (hq:0 < q)
    (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1) {K:ℝ} (hK:0 ≤ K)
    (hres : ∀ r:ℕ,r.Coprime q →
      ‖∑ p ∈ s,(classDefect q r p:ℂ)‖ ≤ K) :
    ‖∑ p ∈ s,χ (p:ZMod q)‖ ≤ (q:ℝ)*K:=by
  classical
  rw [character_residue_expansion s hq χ hχ]
  calc
    _ ≤ ∑ r ∈ range q, ‖χ (r:ZMod q) *
        ∑ p ∈ s,(classDefect q r p:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ range q,K:=by
      apply sum_le_sum
      intro r _
      by_cases hr:r.Coprime q
      · rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans
          (by simpa only [one_mul] using hres r hr)
      · have hzero:χ (r:ZMod q) = 0 :=
          χ.map_nonunit (fun hu => hr ((ZMod.isUnit_iff_coprime r q).mp hu))
        simpa only [hzero,zero_mul,norm_zero] using hK
    _ = _ := by simp
section
theorem prime_character_siegelWalfisz_auxiliary (evidenceBV : FixedFee.Facts) (A B:ℝ) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ T:ℝ in atTop,
      ∀ u v:ℝ,T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q d:ℕ,0 < q → 0 < d → (q:ℝ) ≤ (Real.log T)^B →
      ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 →
      ‖∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          χ (p:ZMod q)‖ ≤ C*T*(d.divisors.card:ℝ)/(Real.log T)^A:=by
  obtain ⟨C,hC,he⟩:=prime_interval_siegelWalfisz_complex (evidenceBV := evidenceBV) (A+B)
  refine ⟨C,hC,?_⟩
  filter_upwards [he,eventually_ge_atTop (3:ℝ)] with T hT hT3
  intro u v hTu huv hvT q d hq hd hqB χ hχ
  have hTpos:0 < T:=by linarith
  have hlog:0 < Real.log T:=Real.log_pos (by linarith)
  have hA:0 < (Real.log T)^A:=Real.rpow_pos_of_pos hlog _
  have hB:0 < (Real.log T)^B:=Real.rpow_pos_of_pos hlog _
  have hK:0 ≤ C*T*(d.divisors.card:ℝ)/(Real.log T)^(A+B):=by positivity
  calc
    _ ≤ (q:ℝ) * (C*T*(d.divisors.card:ℝ)/(Real.log T)^(A+B)) :=
      character_norm_le_residue_bound _ hq χ hχ hK
        (fun r hr => hT u v hTu huv hvT q d hq hd r hr)
    _ ≤ (Real.log T)^B *
        (C*T*(d.divisors.card:ℝ)/(Real.log T)^(A+B)) :=
      mul_le_mul_of_nonneg_right hqB hK
    _ = _ := by
      rw [Real.rpow_add hlog]
      field_simp
end
section
theorem prime_character_siegelWalfisz (evidenceBV : FixedFee.Facts) (A B:ℝ) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ T:ℝ in atTop,
      ∀ u v:ℝ,T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q:ℕ,0 < q → (q:ℝ) ≤ (Real.log T)^B →
      ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 →
      ‖∑ p ∈ shortPrimeInterval u v,χ (p:ZMod q)‖ ≤
        C*T/(Real.log T)^A:=by
  obtain ⟨C,hC,he⟩:=prime_character_siegelWalfisz_auxiliary (evidenceBV := evidenceBV) A B
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with T hT
  intro u v hTu huv hvT q hq hqB χ hχ
  simpa using hT u v hTu huv hvT q 1 hq (by norm_num) hqB χ hχ
end
end TwinH2.PrimeConditions
end
section
noncomputable section
open Finset Real
open scoped BigOperators
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanMeanValue
namespace TwinH2.CharacterBilinear
def coprimeMask (a:ℕ → ℂ) (k:ℕ) (n:ℕ):ℂ :=
  if n.Coprime k then a n else 0
theorem coprimeMask_mass_le (a:ℕ → ℂ) (k M:ℕ) :
    positiveCoefficientMass (coprimeMask a k) M ≤ positiveCoefficientMass a M:=by
  unfold positiveCoefficientMass positiveIntervalCoefficients
  apply sum_le_sum
  intro n hn
  unfold coprimeMask
  split_ifs
  · exact le_rfl
  · simp
theorem masked_primitive_bilinear (a b:ℕ → ℂ) (k M N Q:ℕ)
    (hQ:1 ≤ Q) :
    (∑ q ∈ Icc 1 Q,((q:ℝ) / (q.totient:ℝ)) *
      ∑ chi ∈ primitiveCharacters q,
        ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k)
          M N q chi‖) ≤
      Real.sqrt (36 * ((M:ℝ) + (Q:ℝ) ^ 2) * positiveCoefficientMass a M) *
      Real.sqrt (36 * ((N:ℝ) + (Q:ℝ) ^ 2) * positiveCoefficientMass b N):=by
  apply (nonmaximalBilinearLargeSieve M N Q (coprimeMask a k)
    (coprimeMask b k) hQ).trans
  gcongr
  · exact coprimeMask_mass_le a k M
  · exact coprimeMask_mass_le b k N
theorem positive_mass_le (a:ℕ → ℂ) (M:ℕ) (A:ℝ)
    (ha : ∀ n:ℕ, ‖a n‖ ≤ A) :
    positiveCoefficientMass a M ≤ (M:ℝ) * A ^ 2:=by
  unfold positiveCoefficientMass positiveIntervalCoefficients
  calc
    _ ≤ ∑ n ∈ Ioc (0:ℤ) M,A ^ 2:=by
      apply sum_le_sum
      intro n hn
      exact pow_le_pow_left₀ (norm_nonneg _) (ha n.toNat) 2
    _ = (M:ℝ) * A ^ 2:=by simp
end TwinH2.CharacterBilinear
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanMeanValue
namespace TwinH2.CharacterBilinear
theorem changeLevel_nat_mask (q k n:ℕ) (chi:DirichletCharacter ℂ q) :
    DirichletCharacter.changeLevel (dvd_mul_right q k) chi (n:ZMod (q * k)) =
      if n.Coprime k then chi (n:ZMod q) else 0:=by
  by_cases hnk:n.Coprime k
  · rw [if_pos hnk]
    by_cases hnq:n.Coprime q
    · have hh:=DirichletCharacter.changeLevel_eq_cast_of_dvd' chi
        (dvd_mul_right q k) (Nat.isCoprime_iff_coprime.mpr (hnq.mul_right hnk))
      simpa only [Int.cast_natCast] using hh
    · have hqzero:chi (n:ZMod q) = 0 :=
        chi.map_nonunit (by simpa only [ZMod.isUnit_iff_coprime] using hnq)
      have hfull : ¬ n.Coprime (q * k):=fun h => hnq (h.of_dvd_right (dvd_mul_right q k))
      rw [hqzero]
      exact (DirichletCharacter.changeLevel (dvd_mul_right q k) chi).map_nonunit
        (by simpa only [ZMod.isUnit_iff_coprime] using hfull)
  · rw [if_neg hnk]
    have hfull : ¬ n.Coprime (q * k):=fun h => hnk (h.of_dvd_right (dvd_mul_left k q))
    exact (DirichletCharacter.changeLevel (dvd_mul_right q k) chi).map_nonunit
      (by simpa only [ZMod.isUnit_iff_coprime] using hfull)
theorem positive_sum_changeLevel_mask (a:ℕ → ℂ) (M q k:ℕ)
    (chi:DirichletCharacter ℂ q) :
    positiveCharacterSum a M (q * k)
        (DirichletCharacter.changeLevel (dvd_mul_right q k) chi) =
      positiveCharacterSum (coprimeMask a k) M q chi:=by
  unfold positiveCharacterSum intervalCharacterSum positiveIntervalCoefficients
  apply sum_congr rfl
  intro n hn
  have hn0:0 ≤ n:=le_of_lt (mem_Ioc.mp hn).1
  have hcast (d:ℕ):(n.toNat:ZMod d) = (n:ZMod d):=by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hn0]
  rw [← hcast (q * k), ← hcast q,changeLevel_nat_mask]
  unfold coprimeMask
  split_ifs <;> simp
theorem bilinear_changeLevel_mask (a b:ℕ → ℂ) (M N q k:ℕ)
    (chi:DirichletCharacter ℂ q) :
    bilinearCharacterProduct a b M N (q * k)
        (DirichletCharacter.changeLevel (dvd_mul_right q k) chi) =
      bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k) M N q chi:=by
  unfold bilinearCharacterProduct
  rw [positive_sum_changeLevel_mask,positive_sum_changeLevel_mask]
theorem bilinear_changeLevel_mask_of_dvd (a b:ℕ → ℂ) (M N:ℕ)
    {d q:ℕ} (hd:d ∣ q) (hq:0 < q) (chi:DirichletCharacter ℂ d) :
    bilinearCharacterProduct a b M N q (DirichletCharacter.changeLevel hd chi) =
      bilinearCharacterProduct (coprimeMask a (q / d)) (coprimeMask b (q / d))
        M N d chi:=by
  have hdpos:0 < d:=Nat.pos_of_dvd_of_pos hd hq
  obtain ⟨k,rfl⟩:=hd
  simpa only [Nat.mul_div_cancel_left _ hdpos] using
    bilinear_changeLevel_mask a b M N d k chi
theorem inv_totient_product_le (d k:ℕ) (hd:0 < d) (hk:0 < k) :
    1 / ((d * k).totient:ℝ) ≤ (1 / (d.totient:ℝ)) * (1 / (k.totient:ℝ)):=by
  have hdphi:(0:ℝ) < d.totient:=by exact_mod_cast Nat.totient_pos.mpr hd
  have hkphi:(0:ℝ) < k.totient:=by exact_mod_cast Nat.totient_pos.mpr hk
  have hphi:(d.totient:ℝ) * k.totient ≤ (d * k).totient:=by
    exact_mod_cast Nat.totient_super_multiplicative d k
  calc
    1 / ((d * k).totient:ℝ) ≤ 1 / ((d.totient:ℝ) * k.totient) :=
      one_div_le_one_div_of_le (mul_pos hdphi hkphi) hphi
    _ = _ := by ring
end TwinH2.CharacterBilinear
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanMeanValue
namespace TwinH2.CharacterBilinear
theorem bilinear_eq_double (a b:ℕ → ℂ) (M N q:ℕ)
    (chi:DirichletCharacter ℂ q) :
    bilinearCharacterProduct a b M N q chi =
      ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
        a m * b n * chi ((m * n:ℕ):ZMod q):=by
  rw [bilinearCharacterProduct,positiveCharacterSum_eq_sum_nat,
    positiveCharacterSum_eq_sum_nat,sum_mul_sum]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  simp only [Nat.cast_mul,map_mul]
  ring
end TwinH2.CharacterBilinear
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanMeanValue
namespace TwinH2.CharacterBilinear
def energyScale (a b:ℕ → ℂ) (M N:ℕ):ℝ :=
  36 * Real.sqrt (positiveCoefficientMass a M) *
    Real.sqrt (positiveCoefficientMass b N)
theorem energyScale_nonneg (a b:ℕ → ℂ) (M N:ℕ) :
    0 ≤ energyScale a b M N:=by
  unfold energyScale
  positivity
private theorem sqrt_factor_le {x t E:ℝ}
    (hx:0 ≤ x) (ht:0 ≤ t) (hE:0 ≤ E) :
    Real.sqrt (36 * (x + t ^ 2) * E) ≤
      6 * (Real.sqrt x + t) * Real.sqrt E:=by
  have hs:Real.sqrt (x + t ^ 2) ≤ Real.sqrt x + t:=by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hx,mul_nonneg (Real.sqrt_nonneg x) ht]
  calc
    _ = 6 * Real.sqrt (x + t ^ 2) * Real.sqrt E:=by
      rw [Real.sqrt_mul (by positivity:0 ≤ 36 * (x + t ^ 2)),
        Real.sqrt_mul (by norm_num:(0:ℝ) ≤ 36)]
      norm_num
    _ ≤ _ := by gcongr
theorem masked_primitive_bilinear_expanded (a b:ℕ → ℂ) (k M N Q:ℕ)
    (hQ:1 ≤ Q) :
    (∑ q ∈ Icc 1 Q,((q:ℝ) / (q.totient:ℝ)) *
      ∑ chi ∈ primitiveCharacters q,
        ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k)
          M N q chi‖) ≤
      energyScale a b M N *
        (Real.sqrt M * Real.sqrt N + (Real.sqrt M + Real.sqrt N) * Q + (Q:ℝ) ^ 2):=by
  have hEa:0 ≤ positiveCoefficientMass a M:=by
    unfold positiveCoefficientMass
    positivity
  have hEb:0 ≤ positiveCoefficientMass b N:=by
    unfold positiveCoefficientMass
    positivity
  apply (masked_primitive_bilinear a b k M N Q hQ).trans
  calc
    _ ≤ (6 * (Real.sqrt M + Q) * Real.sqrt (positiveCoefficientMass a M)) *
        (6 * (Real.sqrt N + Q) * Real.sqrt (positiveCoefficientMass b N)) :=
      mul_le_mul
        (sqrt_factor_le (Nat.cast_nonneg M) (Nat.cast_nonneg Q) hEa)
        (sqrt_factor_le (Nat.cast_nonneg N) (Nat.cast_nonneg Q) hEb)
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by unfold energyScale; ring
def tailMajorant (a b:ℕ → ℂ) (M N R Q:ℕ):ℝ :=
  energyScale a b M N *
    (2 * (Real.sqrt M * Real.sqrt N) / (R:ℝ) +
      (Real.sqrt M + Real.sqrt N) * (2 + Real.log Q) + 2 * Q)
theorem masked_primitive_bilinear_tail (a b:ℕ → ℂ) (k M N R Q:ℕ)
    (hR:1 ≤ R) (hRQ:R ≤ Q) :
    (∑ q ∈ Ioc R Q,(1 / (q.totient:ℝ)) *
      ∑ chi ∈ primitiveCharacters q,
        ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k)
          M N q chi‖) ≤ tailMajorant a b M N R Q:=by
  let F:ℕ → ℝ:=fun q => ((q:ℝ) / q.totient) *
    ∑ chi ∈ primitiveCharacters q,
      ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k) M N q chi‖
  have hF : ∀ n,0 ≤ F n:=by intro n; dsimp [F]; positivity
  have hb : ∀ j:ℕ,1 ≤ j → j ≤ Q →
      ∑ q ∈ Icc 1 j,F q ≤ energyScale a b M N *
        (Real.sqrt M * Real.sqrt N + (Real.sqrt M + Real.sqrt N) * j + (j:ℝ) ^ 2):=by
    intro j hj hjQ
    exact masked_primitive_bilinear_expanded a b k M N j hj
  have htail:=BombieriVinogradov.RealAnalysis.sum_Ioc_div_le_of_scaled_quadratic_partial_sums
    F (energyScale a b M N) (Real.sqrt M * Real.sqrt N) (Real.sqrt M + Real.sqrt N) 1
    (energyScale_nonneg a b M N) (by positivity) (by positivity) (by norm_num) hF hR hRQ
    (by intro j hj hjQ; simpa only [one_mul] using hb j hj hjQ)
  have heq :
      (∑ q ∈ Ioc R Q,(1 / (q.totient:ℝ)) *
        ∑ chi ∈ primitiveCharacters q,
          ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k) M N q chi‖) =
        ∑ q ∈ Ioc R Q,F q / (q:ℝ):=by
    apply sum_congr rfl
    intro q hq
    have hqpos:0 < q:=lt_of_le_of_lt (Nat.zero_le R) (mem_Ioc.mp hq).1
    have hqne:(q:ℝ) ≠ 0:=by exact_mod_cast hqpos.ne'
    have hphine:(q.totient:ℝ) ≠ 0:=by exact_mod_cast (Nat.totient_pos.mpr hqpos).ne'
    dsimp [F]
    field_simp [hqne,hphine]
  rw [heq]
  simpa only [tailMajorant,one_mul,mul_one] using htail
end TwinH2.CharacterBilinear
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanMeanValue
namespace TwinH2.CharacterBilinear
def primitiveMaskedNorm (a b:ℕ → ℂ) (M N d k:ℕ):ℝ :=
  ∑ chi ∈ (primitiveCharacters d).erase 1,
    ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k) M N d chi‖
theorem primitiveMaskedNorm_nonneg (a b:ℕ → ℂ) (M N d k:ℕ) :
    0 ≤ primitiveMaskedNorm a b M N d k:=by
  unfold primitiveMaskedNorm
  positivity
theorem primitive_masked_tail (a b:ℕ → ℂ) (M N k R Q:ℕ)
    (hR:1 ≤ R) (hRQ:R ≤ Q) :
    (∑ d ∈ Ioc R Q,(1 / (d.totient:ℝ)) * primitiveMaskedNorm a b M N d k) ≤
      tailMajorant a b M N R Q:=by
  apply le_trans _ (masked_primitive_bilinear_tail a b k M N R Q hR hRQ)
  apply sum_le_sum
  intro d hd
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold primitiveMaskedNorm
  apply sum_le_sum_of_subset_of_nonneg (erase_subset 1 _)
  intro chi hchi hchinot
  positivity
end TwinH2.CharacterBilinear
end
end
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem common_inv_totient_sum_le (R:ℕ) (hR:1 ≤ R) :
    (∑ t ∈ Icc 1 R,1/(t.totient:ℝ)) ≤ (1+Real.log R)^2:=by
  have h:=sum_fouvryTau_div_totient_le_real 1 (x:=(R:ℝ))
    (by exact_mod_cast hR)
  have hi:Ioc 0 R = Icc 1 R:=by
    ext n
    simp only [mem_Ioc,mem_Icc]
    omega
  rw [Nat.floor_natCast,hi] at h
  have he:(∑ t ∈ Icc 1 R,(fouvryTau 1 t:ℝ)/(t.totient:ℝ)) =
      ∑ t ∈ Icc 1 R,1/(t.totient:ℝ):=by
    apply sum_congr rfl
    intro t ht
    rw [fouvryTau_order_one (Nat.ne_of_gt (mem_Icc.mp ht).1),Nat.cast_one]
  simpa only [he,Nat.mul_one] using h
end TwinH2.CommonModulusLS
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
namespace TwinH2.Linnik
theorem changeLevel_nat_full_mask {d q:ℕ} (hdq:d ∣ q)
    (χ:DirichletCharacter ℂ d) (n:ℕ) :
    DirichletCharacter.changeLevel hdq χ (n:ZMod q) =
      if n.Coprime q then χ (n:ZMod d) else 0:=by
  by_cases hnq:n.Coprime q
  · rw [if_pos hnq]
    have hh:=DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hdq
      (Nat.isCoprime_iff_coprime.mpr hnq)
    simpa only [Int.cast_natCast] using hh
  · rw [if_neg hnq]
    exact (DirichletCharacter.changeLevel hdq χ).map_nonunit
      (by simpa only [ZMod.isUnit_iff_coprime] using hnq)
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
def commonHarmonic (S:ℕ):ℝ := ∑ r ∈ Icc 1 S,1/(r:ℝ)
theorem commonHarmonic_nonneg (S:ℕ):0 ≤ commonHarmonic S:=by
  exact sum_nonneg (fun _ _ => by positivity)
theorem sum_one_div_multiples_eq (S h:ℕ) (hh:0 < h) :
    (∑ r ∈ Icc 1 S,if h ∣ r then 1/(r:ℝ) else 0) =
      commonHarmonic (S/h)/(h:ℝ):=by
  rw [← sum_filter]
  symm
  rw [commonHarmonic,sum_div]
  refine sum_bij (fun k _ => h*k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_filter,mem_Icc]
    have hk':=mem_Icc.mp hk
    exact ⟨⟨Nat.mul_pos hh hk'.1,
      (Nat.mul_le_mul_left h hk'.2).trans (Nat.mul_div_le S h)⟩,
      dvd_mul_right h k⟩
  · intro k1 hk1 k2 hk2 he
    exact Nat.eq_of_mul_eq_mul_left hh he
  · intro r hr
    rw [mem_filter,mem_Icc] at hr
    refine ⟨r/h, ?_, Nat.mul_div_cancel' hr.2⟩
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr.1.1 hr.2) hh,
      Nat.div_le_div_right hr.1.2⟩
  · intro k hk
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
theorem sum_one_div_multiples_le (S h:ℕ) (hh:0 < h) :
    (∑ r ∈ Icc 1 S,if h ∣ r then 1/(r:ℝ) else 0) ≤
      commonHarmonic S/(h:ℝ):=by
  rw [sum_one_div_multiples_eq S h hh]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold commonHarmonic
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self S h))
  intro r hr hnot
  positivity
end TwinH2.Linnik
end
end
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
open TwinH2.Linnik
noncomputable def commonLowEnergy (H:ℝ) (E:ℕ → ℝ) (d:ℕ):ℝ :=
  if (d:ℝ) ≤ H then E d else 0
theorem common_low_divisor_sum_le (G:ℕ) {H K:ℝ} (hH:0 ≤ H) (hK:0 ≤ K)
    (E:ℕ → ℝ) (hE : ∀ d,0 ≤ E d)
    (hpoint : ∀ d:ℕ,0 < d → (d:ℝ) ≤ H → E d ≤ (d:ℝ)*K) :
    (∑ d ∈ G.divisors,commonLowEnergy H E d) ≤ H^2*K:=by
  have hsub:G.divisors.filter (fun d:ℕ => (d:ℝ) ≤ H) ⊆ Icc 1 ⌊H⌋₊ := by
    intro d hd
    obtain ⟨hd,hHd⟩:=mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_floor hHd⟩
  calc
    _ = ∑ d ∈ G.divisors.filter (fun d:ℕ => (d:ℝ) ≤ H),E d:=by
      rw [sum_filter]
      rfl
    _ ≤ ∑ d ∈ Icc 1 ⌊H⌋₊, E d :=
      sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hE d)
    _ ≤ ∑ _d ∈ Icc 1 ⌊H⌋₊, H*K:=by
      apply sum_le_sum
      intro d hd
      have hdH:(d:ℝ) ≤ H :=
        (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans (Nat.floor_le hH)
      exact (hpoint d (mem_Icc.mp hd).1 hdH).trans
        (mul_le_mul_of_nonneg_right hdH hK)
    _ = (⌊H⌋₊:ℝ)*(H*K):=by simp
    _ ≤ H*(H*K):=mul_le_mul_of_nonneg_right (Nat.floor_le hH) (mul_nonneg hH hK)
    _ = _ := by ring
theorem common_harmonic_sum_le (S:ℕ) :
    (∑ h ∈ Icc 1 S,1/(h:ℝ)) ≤ 1+Real.log S:=by
  simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log S
end TwinH2.CommonModulusLS
end
section
open Finset Real TwinH2 TwinH2.Iwaniec
namespace H1Transfer
noncomputable section
def switchingPrimes (w z:ℝ):Finset ℕ :=
  oddSievePrimes z \ oddSievePrimes w
theorem mem_switchingPrimes {r:ℕ} {w z:ℝ} :
    r ∈ switchingPrimes w z ↔ r.Prime ∧ 2 < r ∧ w ≤ (r:ℝ) ∧ (r:ℝ) < z:=by
  rw [switchingPrimes,mem_sdiff]
  constructor
  · rintro ⟨h,hn⟩
    obtain ⟨hp,h₂,hz⟩:=mem_oddSievePrimes.mp h
    exact ⟨hp,h₂,le_of_not_gt (fun hw => hn (mem_oddSievePrimes.mpr ⟨hp,h₂,hw⟩)),hz⟩
  · rintro ⟨hp,h₂,hw,hz⟩
    exact ⟨mem_oddSievePrimes.mpr ⟨hp,h₂,hz⟩,fun h => hw.not_gt (mem_oddSievePrimes.mp h).2.2⟩
end
end H1Transfer
end
section
open Finset Filter Real Set H1Transfer
open scoped Interval Topology
namespace H1AWu
noncomputable section
def chenAngle (x u:ℝ) (p:ℕ):ℝ:=log (p:ℝ)/(u*log x)
theorem rpow_chenAngle {x u:ℝ} {p:ℕ} (hx:1 < x) (hu:0 < u) (hp:0 < p) :
    x^(u*chenAngle x u p) = (p:ℝ):=by
  have hp':0 < (p:ℝ):=by exact_mod_cast hp
  rw [rpow_def_of_pos (zero_lt_one.trans hx)]
  have he:log x*(u*chenAngle x u p) = log (p:ℝ):=by
    unfold chenAngle
    field_simp [hu.ne',(log_pos hx).ne']
  rw [he,exp_log hp']
theorem switchingPrimes_sum_adjacent (f:ℕ → ℝ) {a b c:ℝ} (hab:a ≤ b) (hbc:b ≤ c) :
    (∑ p ∈ switchingPrimes a c,f p) =
      (∑ p ∈ switchingPrimes a b,f p)+(∑ p ∈ switchingPrimes b c,f p):=by
  have h:Disjoint (switchingPrimes a b) (switchingPrimes b c) :=
    Finset.disjoint_left.mpr fun p hp hq =>
      (mem_switchingPrimes.mp hq).2.2.1.not_gt (mem_switchingPrimes.mp hp).2.2.2
  have hU:switchingPrimes a c = switchingPrimes a b ∪ switchingPrimes b c:=by
    ext p
    change p ∈ switchingPrimes a c ↔ p ∈ switchingPrimes a b ∪ switchingPrimes b c
    rw [Finset.mem_union]
    simp only [mem_switchingPrimes]
    constructor
    · rintro ⟨hprime,h₂,ha,hc⟩
      by_cases hb:(p:ℝ) < b
      · exact Or.inl ⟨hprime,h₂,ha,hb⟩
      · exact Or.inr ⟨hprime,h₂,le_of_not_gt hb,hc⟩
    · rintro (⟨hprime,h₂,ha,hb⟩ | ⟨hprime,h₂,hb,hc⟩)
      · exact ⟨hprime,h₂,ha,hb.trans_le hbc⟩
      · exact ⟨hprime,h₂,hab.trans hb,hc⟩
  rw [hU,sum_union h]
theorem switchingPrimes_sum_mesh (f:ℕ → ℝ) {cut:ℕ → ℝ} (hcut:Monotone cut) (n:ℕ) :
    (∑ p ∈ switchingPrimes (cut 0) (cut n),f p) =
      ∑ i ∈ Finset.range n, ∑ p ∈ switchingPrimes (cut i) (cut (i+1)),f p:=by
  induction n with
  | zero => simp [switchingPrimes]
  | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact switchingPrimes_sum_adjacent f (hcut (Nat.zero_le n)) (hcut (Nat.le_succ n))
end
end H1AWu
end
section
namespace H1Head.Pascadi
def labelMass {α:Type*} (w:α → ℝ) (L:List α):ℝ :=
  (L.map w).sum
end H1Head.Pascadi
end
section
namespace H1Head.Pascadi
def SquarePrefixes {α:Type*} (w:α → ℝ):ℝ → List α → Prop
  | _, [] => True
  | D,a :: l => 2*w a ≤ D ∧ SquarePrefixes w (D-w a) l
end H1Head.Pascadi
end
section
open Finset Real TwinH2 TwinH2.Iwaniec H1ShellCounts
open MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Transfer
noncomputable section
abbrev SwitchedTuple:=ℕ × ℕ × ℕ × ℕ × ℕ
def switchedProduct:SwitchedTuple → ℕ
  | (q,r₁,r₂,r₃,n) => q*(r₁*r₂*r₃*n)
def switchedShift (a:SwitchedTuple):ℕ:=switchedProduct a-2
private def switchedShellWith (x w z:ℝ) (Q:Finset ℕ) (keep:ℕ → Prop)
    [DecidablePred keep]:Finset SwitchedTuple :=
  let R:=switchingPrimes w z
  (Q ×ˢ (R ×ˢ (R ×ˢ (R ×ˢ Icc 1 (⌊2*x⌋₊+2))))).filter (fun a =>
    let (_, r₁,r₂,r₃,n):=a
    r₁ < r₂ ∧ r₂ < r₃ ∧
      (∀ p ∈ n.primeFactors,r₂ ≤ p) ∧ keep (switchedShift a))
def switchedShellCandidates (x w z:ℝ) (Q:Finset ℕ):Finset SwitchedTuple :=
  switchedShellWith x w z Q (fun p => p ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊)
end
end H1Transfer
end
section
noncomputable section
open Finset Real H1Transfer H1Head.Pascadi
open scoped Classical
namespace H1Tail
private theorem labelMass_append_part2 {α:Type*} (w:α → ℝ) (l r:List α) :
    labelMass w (l++r) = labelMass w l+labelMass w r:=by
  simp only [labelMass,List.map_append,List.sum_append]
private theorem labelMass_nonneg_part2 {α:Type*} (w:α → ℝ) (l:List α)
    (h : ∀ a ∈ l,0 ≤ w a):0 ≤ labelMass w l:=by
  induction l with
  | nil => simp [labelMass]
  | cons a l ih => exact add_nonneg (h a (by simp)) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
private theorem squarePrefix_cross {α:Type*} (w:α → ℝ) (l:List α)
    {b d target:ℝ} (hSq:SquarePrefixes w (d-b) l) (hb:b ≤ target)
    (hd:target ≤ d) (hTotal:target ≤ b+labelMass w l) :
    ∃ left right,left++right = l ∧ target ≤ b+labelMass w left ∧
      b+labelMass w left ≤ (d+target)/2:=by
  induction l generalizing b with
  | nil =>
    simp only [labelMass,List.map_nil,List.sum_nil,add_zero] at hTotal
    refine ⟨[],[],rfl,?_,?_⟩
    · simpa [labelMass] using hTotal
    · simpa [labelMass] using (show b ≤ (d+target)/2 by linarith only [hb,hd])
  | cons a l ih =>
    obtain ⟨hA,hTail⟩:=hSq
    by_cases hStep:target ≤ b+w a
    · refine ⟨[a],l,rfl,?_,?_⟩
      · simpa [labelMass] using hStep
      · simpa [labelMass] using (show b+w a ≤ (d+target)/2 by linarith only [hA,hb])
    · have hTail':SquarePrefixes w (d-(b+w a)) l:=by
        simpa only [sub_add_eq_sub_sub] using hTail
      have hSum:target ≤ b+w a+labelMass w l:=by
        change target ≤ b+(w a+labelMass w l) at hTotal
        rwa [add_assoc]
      obtain ⟨left,right,he,hL,hU⟩:=ih hTail' (le_of_not_ge hStep) hSum
      refine ⟨a::left,right,by rw [List.cons_append,he],?_,?_⟩
      · change target ≤ b+(w a+labelMass w left)
        rwa [← add_assoc]
      · change b+(w a+labelMass w left) ≤ _
        rwa [← add_assoc]
theorem switched_ancestors_grouping {α:Type*} (w:α → ℝ) (ancestors:List α)
    {r₁ r₂ r₃:α} {d:ℝ} (hd:0 ≤ d) (hSq:SquarePrefixes w d ancestors)
    (hPos : ∀ a ∈ ancestors,0 ≤ w a) :
    let residual:=d-labelMass w ancestors
    w r₁ ≤ w r₂ → w r₂ ≤ w r₃ → residual/5 ≤ w r₁ → w r₃ ≤ 4*residual/9 →
    ∃ left right:List α,(left++right).Perm (ancestors++[r₁,r₂,r₃]) ∧
      3*d/5 ≤ labelMass w left ∧ labelMass w left ≤ 9*d/10:=by
  intro residual h₁₂ h₂₃ hLow hHigh
  let A:=labelMass w ancestors
  have hA:0 ≤ A:=labelMass_nonneg_part2 w ancestors hPos
  change (d-A)/5 ≤ w r₁ at hLow
  change w r₃ ≤ 4*(d-A)/9 at hHigh
  by_cases hLarge:3*d/5 ≤ A
  · have hSq':SquarePrefixes w (d-0) ancestors:=by simpa only [sub_zero] using hSq
    obtain ⟨left,right,hSplit,hL,hU⟩:=squarePrefix_cross w ancestors hSq'
      (by linarith only [hd]:(0:ℝ) ≤ 3*d/5) (by linarith only [hd])
      (by simpa only [zero_add] using hLarge)
    refine ⟨left,right++[r₁,r₂,r₃],?_,by rwa [zero_add] at hL,by linarith only [hU,hd]⟩
    rw [← List.append_assoc,hSplit]
  · have hSmall:=le_of_not_ge hLarge
    by_cases hOne:3*d/5 ≤ A+w r₃
    · refine ⟨ancestors++[r₃],[r₁,r₂],?_,?_,?_⟩
      · simpa only [List.append_assoc,List.cons_append,List.nil_append] using
          (List.perm_append_comm:([r₃]++[r₁,r₂]).Perm ([r₁,r₂]++[r₃])).append_left ancestors
      · rw [labelMass_append_part2]
        change 3*d/5 ≤ A+(w r₃+0)
        linarith only [hOne]
      · rw [labelMass_append_part2]
        change A+(w r₃+0) ≤ _
        linarith only [hSmall,hHigh,hd]
    · have hOne':=le_of_not_ge hOne
      by_cases hTwo:3*d/5 ≤ w r₂+w r₃
      · refine ⟨[r₂,r₃],ancestors++[r₁],?_,?_,?_⟩
        · simpa only [List.append_assoc,List.singleton_append] using
            (List.perm_append_comm:([r₂,r₃]++(ancestors++[r₁])).Perm ((ancestors++[r₁])++[r₂,r₃]))
        · change 3*d/5 ≤ w r₂+(w r₃+0)
          linarith only [hTwo]
        · change w r₂+(w r₃+0) ≤ 9*d/10
          linarith only [hHigh,hA,h₂₃,hd]
      · have hTwo':=le_of_not_ge hTwo
        by_cases hWithAncestors:3*d/5 ≤ A+w r₂+w r₃
        · refine ⟨ancestors++[r₂,r₃],[r₁],?_,?_,?_⟩
          · simpa only [List.append_assoc,List.cons_append,List.nil_append] using
              (List.perm_append_comm:([r₂,r₃]++[r₁]).Perm ([r₁]++[r₂,r₃])).append_left ancestors
          · rw [labelMass_append_part2]
            change 3*d/5 ≤ A+(w r₂+(w r₃+0))
            linarith only [hWithAncestors]
          · rw [labelMass_append_part2]
            change A+(w r₂+(w r₃+0)) ≤ 9*d/10
            rcases le_total A (3*d/10) with h | h
            · linarith only [h,hTwo']
            · linarith only [h,hOne',h₂₃]
        · refine ⟨ancestors++[r₁,r₂,r₃],[],by simp,?_,?_⟩
          · rw [labelMass_append_part2]
            change 3*d/5 ≤ A+(w r₁+(w r₂+(w r₃+0)))
            linarith only [hLow,h₁₂,h₂₃,hA]
          · rw [labelMass_append_part2]
            change A+(w r₁+(w r₂+(w r₃+0))) ≤ 9*d/10
            linarith only [le_of_not_ge hWithAncestors,h₁₂,h₂₃,hA]
theorem switched_li_exponents_adaptive {v ell t κ:ℝ}
    (hκ:0 < κ) (hκmax:κ ≤ 1/1000) (ht:1/3 ≤ t)
    (hv₀:(2+t)/5-κ ≤ v) (hv₁:v ≤ 1/2+κ/20000)
    (hell₀:0 ≤ ell) (hell₁:ell ≤ (14+2*t)/25-κ) :
    let s:=min ell (v-2*(κ/100))
    let r:=ell-s
    0 ≤ s ∧ s ≤ ell ∧ ∀ (s' r':ℝ),s' ≤ s+κ/200 → r' ≤ r+κ/200 →
      s'+κ/100 ≤ v ∧ v/2+s'/2+4*r' ≤ 1-κ ∧ v+s'/2+(5/2)*r' ≤ 1-κ:=by
  intro s r
  have hs₀:0 ≤ s:=le_min hell₀ (by linarith only [hv₀,ht,hκmax])
  have hs₁:s ≤ ell:=min_le_left ..
  have hs₂:s ≤ v-2*(κ/100):=min_le_right ..
  refine ⟨hs₀,hs₁,?_⟩
  intro s' r' hS hR
  change r' ≤ ell-s+κ/200 at hR
  refine ⟨by linarith only [hS,hs₂,hκ],?_⟩
  rcases le_total ell (v-2*(κ/100)) with h | h
  · have he:s = ell:=min_eq_left h
    exact ⟨by linarith only [hv₁,hS,hR,hs₂,he,hκ,hκmax],
      by linarith only [hv₁,hS,hR,hs₂,he,hκ,hκmax]⟩
  · have he:s = v-2*(κ/100):=min_eq_right h
    exact ⟨by linarith only [hv₀,hS,hR,he,hell₁,ht,hκ,hκmax],
      by linarith only [hv₀,hS,hR,he,hell₁,hκ]⟩
private theorem squarePrefixes_residual_lower {α:Type*} (w:α → ℝ) (l:List α)
    {d:ℝ} (hd:0 ≤ d) (h:SquarePrefixes w d l) :
    d/(2:ℝ)^l.length ≤ d-labelMass w l:=by
  induction l generalizing d with
  | nil => simp [labelMass]
  | cons a l ih =>
    obtain ⟨hA,hTail⟩:=h
    have hR:0 ≤ d-w a:=by linarith only [hd,hA]
    have hLower:=ih hR hTail
    have hTwo:0 < (2:ℝ)^l.length:=by positivity
    simp only [List.length_cons,pow_succ,labelMass,List.map_cons,List.sum_cons]
    change d/((2:ℝ)^l.length*2) ≤ d-(w a+labelMass w l)
    calc
      _ = (d/2)/(2:ℝ)^l.length:=by rw [div_div,mul_comm (2:ℝ)]
      _ ≤ (d-w a)/(2:ℝ)^l.length:=div_le_div_of_nonneg_right (by linarith only [hA]) hTwo.le
      _ ≤ d-w a-labelMass w l:=hLower
      _ = _ := by ring
theorem switched_ancestor_residual_sizes {α:Type*} (w:α → ℝ) (ancestors:List α)
    {t κ S:ℝ} (ht:t ≤ 2/5) (hκ:κ ≤ 1/1000) (hS:0 < S) (hS':S ≤ 5)
    (hSq:SquarePrefixes w ((2-4*t)/3-κ) ancestors) :
    let d:=(2-4*t)/3-κ-labelMass w ancestors
    13/(100*(2:ℝ)^ancestors.length) ≤ d ∧
      13/(500*(2:ℝ)^ancestors.length) ≤ d/S:=by
  intro d
  have hD:(13/100:ℝ) ≤ (2-4*t)/3-κ:=by linarith only [ht,hκ]
  have h₀:0 ≤ (2-4*t)/3-κ:=(by norm_num:(0:ℝ) ≤ 13/100).trans hD
  have hR:=squarePrefixes_residual_lower w ancestors h₀ hSq
  have hPos:0 < (2:ℝ)^ancestors.length:=by positivity
  have hLower:13/(100*(2:ℝ)^ancestors.length) ≤ d:=by
    rw [← div_div]
    exact (div_le_div_of_nonneg_right hD hPos.le).trans hR
  refine ⟨hLower,?_⟩
  have hd:0 ≤ d:=(by positivity:0 ≤ 13/(100*(2:ℝ)^ancestors.length)).trans hLower
  calc
    _ = (13/(100*(2:ℝ)^ancestors.length))/5:=by rw [div_div]; congr 1; ring
    _ ≤ d/5:=div_le_div_of_nonneg_right hLower (by norm_num)
    _ ≤ d/S:=div_le_div_of_nonneg_left hd hS hS'
end H1Tail
end
end
section
open Finset Real H1Transfer H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1AWu
noncomputable section
structure MarkState where
  support:Finset ℕ
  weight:ℕ → ℝ
  weight_nonneg : ∀ d ∈ support,0 ≤ weight d
namespace MarkState
def root (Q:Finset ℕ):MarkState:=⟨Q,fun _ => 1,fun _ _ => zero_le_one⟩
def extend (J:MarkState) (R:Finset ℕ):MarkState where
  support:=(J.support ×ˢ R).image (fun a => a.1*a.2)
  weight m := ∑ a ∈ (J.support ×ˢ R).filter (fun a => a.1*a.2 = m),J.weight a.1
  weight_nonneg:=by
    intro m _
    exact sum_nonneg (fun a ha => J.weight_nonneg a.1
      ((mem_product.mp (mem_filter.mp ha).1).1))
theorem extend_sum (J:MarkState) (R:Finset ℕ) (f:ℕ → ℝ) :
    (∑ m ∈ (J.extend R).support,(J.extend R).weight m * f m) =
      ∑ d ∈ J.support,J.weight d * ∑ r ∈ R,f (d*r):=by
  classical
  let T:=J.support ×ˢ R
  let product (a:ℕ × ℕ):=a.1*a.2
  have hmap : ∀ a ∈ T,product a ∈ T.image product:=fun a ha =>
    mem_image.mpr ⟨a,ha,rfl⟩
  change ∑ m ∈ T.image product,(∑ a ∈ T.filter (fun a => product a = m),J.weight a.1)*f m = _
  calc
    _ = ∑ m ∈ T.image product, ∑ a ∈ T.filter (fun a => product a = m),
          J.weight a.1 * f (product a):=by
      apply sum_congr rfl
      intro m _
      rw [sum_mul]
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ = ∑ a ∈ T,J.weight a.1 * f (product a) :=
      sum_fiberwise_of_maps_to hmap _
    _ = _ := by
      rw [sum_product]
      apply sum_congr rfl
      intro d _
      simp only [product,mul_sum]
end MarkState
end
end H1AWu
end
section
open ArithmeticFunction Finset H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace H1Transfer
noncomputable section
def switchedCoprimeCount (I:Finset SwitchedTuple) (d:ℕ):ℝ :=
  ((I.filter (fun a => (switchedProduct a).Coprime d)).card:ℝ)
def switchedProgressionDiscrepancy (I:Finset SwitchedTuple) (d:ℕ):ℝ :=
  (∑ a ∈ I,if switchedProduct a ≡ 2 [MOD d] then (1:ℝ) else 0) -
    switchedCoprimeCount I d / (d.totient:ℝ)
def switchedSieveTags (L ε v:ℝ):Finset (List ℕ) :=
  externalTags true (oddSievePrimes v) (externalInternalLevel L ε) ε v
def switchedSieveWeight (L ε v:ℝ) (t:List ℕ):ArithmeticFunction ℝ :=
  externalTerm true (oddSievePrimes v) (externalInternalLevel L ε) ε v t
def switchedProgressionError (L ε v:ℝ) (I:Finset SwitchedTuple):ℝ :=
  ∑ t ∈ switchedSieveTags L ε v, ∑ d ∈ ((oddSievePrimes v).prod id).divisors,
    switchedSieveWeight L ε v t d * switchedProgressionDiscrepancy I d
end
end H1Transfer
end

section
open Filter Finset Real H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
structure FixedFee.Factorization : Prop where
  wf : ∀ θ ε:ℝ,0<θ → 0<ε → ε<1/8 → ∀ᶠ x:ℝ in atTop,
    ((switchedSieveTags (x^θ) ε (x^(θ/3))).card:ℝ)<exp (8*(ε⁻¹)^3) ∧
      ∀ t ∈ switchedSieveTags (x^θ) ε (x^(θ/3)),
        WellFactorable (switchedSieveWeight (x^θ) ε (x^(θ/3)) t) (x^θ)
end
section
open Finset Real H1Transfer TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace H1AWu
noncomputable section
namespace MarkState
def switchedRemainder (J:MarkState) (L ε v x w z:ℝ):ℝ :=
  ∑ d ∈ J.support,J.weight d * switchedProgressionError L ε v (switchedShellCandidates x w z {d})
end MarkState
end
end H1AWu
end
section
open Finset Filter Real H1AWu H1Tail H1Tail.WuGrid
open scoped BigOperators Interval Topology
namespace H1Tail.WuGrid.Fixed
def theta:ℚ:=44/75-2/1000000
end H1Tail.WuGrid.Fixed
end
section
open Finset Filter Real H1ShellCounts H1Transfer
open scoped Topology
namespace H1Tail
noncomputable section
def tailPrimeBand (x:ℝ):Finset ℕ :=
  (Icc 0 ⌊2*x+2⌋₊).filter fun q =>
    q.Prime ∧ x < (q:ℝ)^3 ∧ (q:ℝ)^5 ≤ (2*x)^2
end
end H1Tail
end
section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2
open scoped Topology
namespace H1Tail
def tailInteriorPrimeBand (x:ℝ):Finset ℕ :=
  (tailPrimeBand x).filter (fun q:ℕ => 2*x < (q:ℝ)^3 ∧ (q:ℝ)^5 ≤ x^2)
end H1Tail
end
end
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology Interval
namespace H1Tail.Uniform
def level (t:ℝ):ℝ:=(2-4*t)/3-1/1000000
def markTime (x:ℝ) (q:ℕ):ℝ:=chenAngle x 1 q
end H1Tail.Uniform
end
end
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology
namespace H1Tail.Uniform
def box (x a b:ℝ):Finset ℕ :=
  (tailInteriorPrimeBand x).filter fun q => a < markTime x q ∧ markTime x q ≤ b
end H1Tail.Uniform
end
end
section
open Finset
open scoped BigOperators Classical
namespace H1AWu
def primeBoxRepresentations:List (Finset ℕ) → Finset (List ℕ)
  | [] => {[]}
  | R :: tail => (R ×ˢ primeBoxRepresentations tail).image (fun a => a.1 :: a.2)
theorem sum_primeBoxRepresentations_cons (R:Finset ℕ) (tail:List (Finset ℕ))
    (f:List ℕ → ℝ) :
    (∑ r ∈ primeBoxRepresentations (R :: tail),f r) =
      ∑ p ∈ R, ∑ r ∈ primeBoxRepresentations tail,f (p :: r):=by
  rw [primeBoxRepresentations,sum_image,sum_product]
  intro a _ b _ h
  simpa [Prod.ext_iff] using h
namespace MarkState
noncomputable def appendPrimeBoxes (J:MarkState):List (Finset ℕ) → MarkState
  | [] => J
  | R :: tail => (J.extend R).appendPrimeBoxes tail
theorem appendPrimeBoxes_sum (J:MarkState) (boxes:List (Finset ℕ)) (f:ℕ → ℝ) :
    (∑ d ∈ (J.appendPrimeBoxes boxes).support,(J.appendPrimeBoxes boxes).weight d * f d) =
      ∑ d ∈ J.support,J.weight d *
        ∑ p ∈ primeBoxRepresentations boxes,f (d*p.prod):=by
  induction boxes generalizing J with
  | nil => simp [appendPrimeBoxes,primeBoxRepresentations]
  | cons R tail ih =>
      rw [appendPrimeBoxes,ih,extend_sum]
      apply sum_congr rfl
      intro d hd
      rw [sum_primeBoxRepresentations_cons]
      congr 1
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro r hr
      simp only [List.prod_cons,mul_assoc]
theorem root_appendPrimeBoxes_sum (Q:Finset ℕ) (boxes:List (Finset ℕ)) (f:ℕ → ℝ) :
    let J:=(root Q).appendPrimeBoxes boxes
    (∑ d ∈ J.support,J.weight d*f d) =
      ∑ p ∈ primeBoxRepresentations (Q :: boxes),f p.prod:=by
  dsimp only
  rw [appendPrimeBoxes_sum,sum_primeBoxRepresentations_cons]
  simp [root,List.prod_cons]
end MarkState
end H1AWu
end
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer H1AWu H1Tail.WuGrid.Fixed
open scoped Topology
namespace H1Tail.Uniform
def bottom (x a:ℝ):=max (x^a) ((2*x)^(1/3:ℝ))
theorem box_interval {x a b:ℝ} (hx:1 < x) (hb:b ≤ 2/5) :
    box x a b = (Ioc ⌊bottom x a⌋₊ ⌊x^b⌋₊).filter Nat.Prime:=by
  have hx₀:=zero_lt_one.trans hx
  have hbot:0 ≤ bottom x a:=le_max_of_le_left (rpow_nonneg hx₀.le _)
  have ht:0 < (2*x)^(1/3:ℝ):=by positivity
  have he:((2*x)^(1/3:ℝ))^3 = 2*x:=by
    rw [← rpow_natCast,← rpow_mul (by positivity:0 ≤ 2*x)]
    norm_num
  have hxb:x^b ≤ x:=by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le (by linarith:b ≤ 1)
  have h5:(x^b)^5 ≤ x^2:=by
    rw [← rpow_natCast,← rpow_mul hx₀.le,← rpow_two]
    exact rpow_le_rpow_of_exponent_le hx.le (by push_cast; linarith)
  have htq {q:ℕ} (hq:q.Prime):x^(markTime x q) = (q:ℝ):=by
    simpa only [one_mul,markTime] using rpow_chenAngle hx zero_lt_one hq.pos
  ext q
  rw [box,mem_filter,mem_filter,mem_Ioc,Nat.floor_lt hbot,Nat.le_floor_iff (rpow_nonneg hx₀.le _)]
  constructor
  · rintro ⟨hQ,ha,hb'⟩
    obtain ⟨hh,h₃,_⟩:=mem_filter.mp hQ
    have hq:=(mem_filter.mp hh).2.1
    refine ⟨⟨max_lt ?_ ?_,?_⟩,hq⟩
    · exact (rpow_lt_rpow_of_exponent_lt hx ha).trans_eq (htq hq)
    · apply lt_of_not_ge
      intro h
      have h':=pow_le_pow_left₀ (Nat.cast_nonneg q) h 3
      linarith only [h',he,h₃]
    · exact (htq hq).symm.le.trans (rpow_le_rpow_of_exponent_le hx.le hb')
  · rintro ⟨⟨hlo,hhi⟩,hq⟩
    obtain ⟨h₁,h₂⟩:=max_lt_iff.mp hlo
    have h₃:2*x < (q:ℝ)^3:=he.symm.trans_lt (pow_lt_pow_left₀ h₂ ht.le (by decide))
    have h₅:=(pow_le_pow_left₀ (Nat.cast_nonneg q) hhi 5).trans h5
    have hN:q ≤ ⌊2*x+2⌋₊ := Nat.le_floor ((hhi.trans hxb).trans (by linarith))
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hN⟩,hq,
      by linarith only [h₃,hx₀],h₅.trans (pow_le_pow_left₀ hx₀.le (by linarith) _)⟩,h₃,h₅⟩,
      (rpow_lt_rpow_left_iff hx).mp (h₁.trans_eq (htq hq).symm),
      (rpow_le_rpow_left_iff hx).mp ((htq hq).le.trans hhi)⟩
def PrimeBoxes (x u:ℝ) (boxes:List (Finset ℕ)) :=
  ∀ R ∈ boxes, ∀ p ∈ R,Nat.Prime p ∧ x^u ≤ (p:ℝ)
end H1Tail.Uniform
end
end
section
open scoped BigOperators Classical
namespace H1AWu
noncomputable def weightedCount {α:Type*} (S:Finset α)
    (c:α → ℝ) (P:α → Prop):ℝ :=
  ∑ a ∈ S,if P a then c a else 0
noncomputable def weightedResidueDefect {α:Type*}
    (S:Finset α) (c:α → ℝ) (value:α → ℕ) (q a:ℕ):ℝ :=
  weightedCount S c (fun n => value n % q = a % q) -
    weightedCount S c (fun n => Nat.Coprime (value n) q) / (q.totient:ℝ)
end H1AWu
end
section
open Finset
open scoped BigOperators Classical
namespace H1AWu
noncomputable def groupedProductWeight {α:Type*} (U:Finset α)
    (weight:α → ℝ) (otherProduct:α → ℕ) (m:ℕ):ℝ :=
  ∑ a ∈ U.filter (fun a => otherProduct a = m),weight a
end H1AWu
end
section
open Finset
open scoped BigOperators Classical
namespace H1AWu
theorem weightedCount_eq_grouped_values {α:Type*} (S:Finset α)
    (c:α → ℝ) (value:α → ℕ) (V:Finset ℕ)
    (hV : ∀ a ∈ S,value a ∈ V) (P:ℕ → Prop) :
    weightedCount S c (fun a => P (value a)) =
      ∑ n ∈ V,if P n then groupedProductWeight S c value n else 0:=by
  unfold weightedCount
  rw [← sum_fiberwise_of_maps_to hV (fun a => if P (value a) then c a else 0)]
  apply sum_congr rfl
  intro n hn
  calc
    _ = ∑ a ∈ S.filter (fun a => value a = n),if P n then c a else 0:=by
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ = _ := by by_cases hp:P n <;> simp [hp,groupedProductWeight]
theorem weightedResidueDefect_eq_of_grouped_values {α β:Type*}
    (S:Finset α) (R:Finset β) (c:α → ℝ) (d:β → ℝ)
    (value:α → ℕ) (refinedValue:β → ℕ)
    (h : ∀ n,groupedProductWeight S c value n = groupedProductWeight R d refinedValue n)
    (q a:ℕ) :
    weightedResidueDefect S c value q a = weightedResidueDefect R d refinedValue q a:=by
  let V:=S.image value ∪ R.image refinedValue
  have hs : ∀ b ∈ S,value b ∈ V:=fun b hb =>
    mem_union_left _ (mem_image.mpr ⟨b,hb,rfl⟩)
  have hr : ∀ b ∈ R,refinedValue b ∈ V:=fun b hb =>
    mem_union_right _ (mem_image.mpr ⟨b,hb,rfl⟩)
  have hcount (P:ℕ → Prop) :
      weightedCount S c (fun b => P (value b)) =
        weightedCount R d (fun b => P (refinedValue b)):=by
    rw [weightedCount_eq_grouped_values S c value V hs P,
      weightedCount_eq_grouped_values R d refinedValue V hr P]
    apply sum_congr rfl
    intro n _
    rw [h n]
  unfold weightedResidueDefect
  rw [hcount (fun n => n % q = a % q),hcount (fun n => n.Coprime q)]
end H1AWu
end
section
open Finset H1Transfer H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped BigOperators Classical
namespace H1AWu
noncomputable section
abbrev IndexedSwitchedTuple:=Σ _ : ℕ,SwitchedTuple
def switchedSupportedModuli (L v:ℝ):Finset ℕ :=
  ((oddSievePrimes v).prod id).divisors.filter (fun q => (q:ℝ) ≤ L)
theorem switchedSieveWeight_eq_zero_off_supported (L ε v:ℝ) (t:List ℕ)
    (ht:WellFactorable (switchedSieveWeight L ε v t) L)
    (q:ℕ) (hq:q ∈ ((oddSievePrimes v).prod id).divisors)
    (hOut:q ∉ switchedSupportedModuli L v):switchedSieveWeight L ε v t q = 0:=by
  by_contra h
  exact hOut (mem_filter.mpr ⟨hq,ht.2.2.1 q h⟩)
theorem switchedSupportedModuli_subset (L v:ℝ) :
    switchedSupportedModuli L v ⊆
      (Icc 1 ⌊L⌋₊).filter (fun q => Nat.Coprime 2 q):=by
  intro q hq
  obtain ⟨hqD,hqL⟩:=mem_filter.mp hq
  obtain ⟨hdiv,hProd⟩:=Nat.mem_divisors.mp hqD
  have hqpos:0 < q:=by
    by_contra hn
    have hq0:q = 0:=by omega
    exact hProd (by simpa [hq0] using hdiv)
  have hcop:Nat.Coprime 2 ((oddSievePrimes v).prod id):=by
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨hP,hp₂,_⟩:=mem_oddSievePrimes.mp hp
    exact Nat.coprime_two_left.mpr (hP.odd_of_ne_two (by omega))
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hqpos,Nat.le_floor hqL⟩,hcop.coprime_dvd_right hdiv⟩
namespace MarkState
def indexedSwitchedCandidates (J:MarkState) (x w z:ℝ) :
    Finset IndexedSwitchedTuple :=
  J.support.sigma (fun d => switchedShellCandidates x w z {d})
def indexedSwitchWeight (J:MarkState) (a:IndexedSwitchedTuple):ℝ :=
  if a.1 ∈ J.support then J.weight a.1 else 0
def indexedSwitchValue (a:IndexedSwitchedTuple):ℕ:=switchedProduct a.2
theorem indexedCandidate_weightedCount (J:MarkState) (x w z:ℝ)
    (P:SwitchedTuple → Prop) :
    weightedCount (J.indexedSwitchedCandidates x w z) J.indexedSwitchWeight
      (fun a => P a.2) =
      ∑ d ∈ J.support,J.weight d *
        ∑ a ∈ switchedShellCandidates x w z {d},if P a then (1:ℝ) else 0:=by
  rw [weightedCount,indexedSwitchedCandidates,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hP:P a <;> simp [hP,indexedSwitchWeight,hd]
theorem indexedSwitchDefect_eq (J:MarkState) (x w z:ℝ) (q:ℕ) :
    weightedResidueDefect (J.indexedSwitchedCandidates x w z) J.indexedSwitchWeight
      indexedSwitchValue q 2 =
      ∑ d ∈ J.support,J.weight d *
        switchedProgressionDiscrepancy (switchedShellCandidates x w z {d}) q:=by
  unfold weightedResidueDefect
  change weightedCount _ _ (fun a:IndexedSwitchedTuple => switchedProduct a.2 ≡ 2 [MOD q]) -
    weightedCount _ _ (fun a:IndexedSwitchedTuple => (switchedProduct a.2).Coprime q)/(q.totient:ℝ) = _
  rw [indexedCandidate_weightedCount J x w z (fun a => switchedProduct a ≡ 2 [MOD q]),
    indexedCandidate_weightedCount J x w z (fun a => (switchedProduct a).Coprime q)]
  simp only [div_eq_mul_inv,Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hc:(∑ a ∈ switchedShellCandidates x w z {d},
      @ite ℝ ((switchedProduct a).Coprime q) (Classical.propDecidable _) 1 0) =
      switchedCoprimeCount (switchedShellCandidates x w z {d}) q:=calc
    _ = ∑ a ∈ switchedShellCandidates x w z {d},
        if (switchedProduct a).Coprime q then (1:ℝ) else 0:=by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h:(switchedProduct a).Coprime q <;> simp [h]
    _ = _ := by
      rw [← Finset.sum_filter,switchedCoprimeCount]
      simp
  have hr:(∑ a ∈ switchedShellCandidates x w z {d},
      @ite ℝ (switchedProduct a ≡ 2 [MOD q]) (Classical.propDecidable _) 1 0) =
      ∑ a ∈ switchedShellCandidates x w z {d},
        if switchedProduct a ≡ 2 [MOD q] then (1:ℝ) else 0:=by
    apply Finset.sum_congr rfl
    intro a _
    by_cases h:switchedProduct a ≡ 2 [MOD q] <;> simp [h]
  rw [hc,hr,switchedProgressionDiscrepancy,mul_sub]
  ring
end MarkState
end
end H1AWu
end
section
open Finset
open scoped BigOperators Classical
namespace H1AWu
def shellProductValue {α:Type*} (m:α → ℕ) (t:α × ℕ):ℕ:=m t.1*t.2
noncomputable def productShell {α:Type*} (U:Finset α) (Q:Finset ℕ)
    (m:α → ℕ) (A B:ℝ):Finset (α × ℕ) :=
  (U ×ˢ Q).filter (fun t => (shellProductValue m t:ℝ) ∈ Set.Ioc A B)
end H1AWu
end
section
open Finset H1Transfer TwinH2
open scoped BigOperators Classical
namespace H1AWu
abbrev SwitchLongFactors:=ℕ × ℕ × ℕ × ℕ
abbrev MarkedSwitchLong:=List ℕ × SwitchLongFactors
def switchLongFactorValue:SwitchLongFactors → ℕ
  | (r₁,r₂,r₃,n) => r₁*r₂*r₃*n
def switchLongFactorCondition:SwitchLongFactors → Prop
  | (r₁,r₂,r₃,n) => r₁ < r₂ ∧ r₂ < r₃ ∧ ∀ p ∈ n.primeFactors,r₂ ≤ p
noncomputable def switchLongFactors (x w z:ℝ):Finset SwitchLongFactors :=
  let R:=switchingPrimes w z
  (R ×ˢ (R ×ˢ (R ×ˢ Icc 1 (⌊2*x⌋₊+2)))).filter switchLongFactorCondition
def markedSwitchLongValue (t:MarkedSwitchLong):ℕ :=
  t.1.prod * switchLongFactorValue t.2
noncomputable def markedSwitchLong (boxes:List (Finset ℕ)) (x w z:ℝ) :
    Finset MarkedSwitchLong :=
  primeBoxRepresentations boxes ×ˢ switchLongFactors x w z
noncomputable def switchShellLower (x:ℝ):ℝ:=(⌊x⌋₊ : ℝ)+2
noncomputable def switchShellUpper (x:ℝ):ℝ:=(⌊2*x⌋₊ : ℝ)+2
theorem switchedShift_mem_Ioc_iff (x:ℝ) (N:ℕ) :
    N-2 ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊ ↔ (N:ℝ) ∈ Set.Ioc (switchShellLower x) (switchShellUpper x):=by
  have h:N-2 ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊ ↔ ⌊x⌋₊+2 < N ∧ N ≤ ⌊2*x⌋₊+2:=by
    simp only [mem_Ioc]
    omega
  have hl:((⌊x⌋₊+2:ℕ):ℝ) = (⌊x⌋₊ : ℝ)+2:=by norm_cast
  have hu:((⌊2*x⌋₊+2:ℕ):ℝ) = (⌊2*x⌋₊ : ℝ)+2:=by norm_cast
  rw [h,Set.mem_Ioc,switchShellLower,switchShellUpper,← hl,← hu,Nat.cast_lt,Nat.cast_le]
theorem switchedShellCandidates_split (x w z:ℝ) (D:Finset ℕ) :
    switchedShellCandidates x w z D =
      (D ×ˢ switchLongFactors x w z).filter (fun t =>
        ((t.1 * switchLongFactorValue t.2:ℕ):ℝ) ∈
          Set.Ioc (switchShellLower x) (switchShellUpper x)):=by
  let R:=switchingPrimes w z
  ext t
  rcases t with ⟨d,r₁,r₂,r₃,n⟩
  change
    (d,r₁,r₂,r₃,n) ∈
      (D ×ˢ (R ×ˢ (R ×ˢ (R ×ˢ Icc 1 (⌊2*x⌋₊+2))))).filter
        (fun a =>
          let (_,s₁,s₂,s₃,m):=a
          s₁<s₂ ∧ s₂<s₃ ∧ (∀ p ∈ m.primeFactors,s₂ ≤ p) ∧
            switchedShift a ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊) ↔ _
  constructor
  · intro ht
    obtain ⟨hRaw,hs₁,hs₂,hRough,hShell⟩:=mem_filter.mp ht
    obtain ⟨hd,hRest⟩:=mem_product.mp hRaw
    have hTail:(r₁,r₂,r₃,n) ∈ switchLongFactors x w z :=
      mem_filter.mpr ⟨hRest,hs₁,hs₂,hRough⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hd,hTail⟩,
      (switchedShift_mem_Ioc_iff x (d*(r₁*r₂*r₃*n))).1 hShell⟩
  · intro ht
    obtain ⟨hRaw,hShell⟩:=mem_filter.mp ht
    obtain ⟨hd,hRest⟩:=mem_product.mp hRaw
    obtain ⟨hTail,hs₁,hs₂,hRough⟩:=mem_filter.mp hRest
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hd,hTail⟩,hs₁,hs₂,hRough,
      (switchedShift_mem_Ioc_iff x (d*(r₁*r₂*r₃*n))).2 hShell⟩
private theorem switchedShellCandidates_singleton_sum
    (x w z:ℝ) (d:ℕ) (f:ℕ → ℝ) :
    (∑ a ∈ switchedShellCandidates x w z {d},f (switchedProduct a)) =
      ∑ t ∈ switchLongFactors x w z,
        if ((d * switchLongFactorValue t:ℕ):ℝ) ∈
          Set.Ioc (switchShellLower x) (switchShellUpper x)
        then f (d * switchLongFactorValue t) else 0:=by
  rw [switchedShellCandidates_split,Finset.sum_filter,Finset.sum_product,Finset.sum_singleton]
  apply sum_congr rfl
  intro t ht
  rcases t with ⟨r₁,r₂,r₃,n⟩
  rfl
theorem indexedSwitch_shell_weightedCount (Q:Finset ℕ) (boxes:List (Finset ℕ))
    (x w z:ℝ) (P:ℕ → Prop) :
    let J:=(MarkState.root Q).appendPrimeBoxes boxes
    weightedCount (J.indexedSwitchedCandidates x w z) J.indexedSwitchWeight
        (fun a => P (MarkState.indexedSwitchValue a)) =
      weightedCount (productShell (markedSwitchLong boxes x w z) Q markedSwitchLongValue
        (switchShellLower x) (switchShellUpper x)) (fun _ => 1)
        (fun t => P (shellProductValue markedSwitchLongValue t)):=by
  dsimp only
  change weightedCount _ _ (fun a:IndexedSwitchedTuple => P (switchedProduct a.2)) = _
  rw [MarkState.indexedCandidate_weightedCount _ x w z (fun a => P (switchedProduct a)),
    MarkState.root_appendPrimeBoxes_sum,sum_primeBoxRepresentations_cons]
  unfold weightedCount productShell
  rw [Finset.sum_filter,Finset.sum_product_right]
  apply sum_congr rfl
  intro q hq
  unfold markedSwitchLong
  rw [Finset.sum_product]
  apply sum_congr rfl
  intro labels hl
  rw [List.prod_cons,switchedShellCandidates_singleton_sum x w z _ (fun n => if P n then (1:ℝ) else 0)]
  apply sum_congr rfl
  intro t ht
  simp only [shellProductValue,markedSwitchLongValue,mul_assoc,mul_left_comm,mul_comm]
private theorem groupedProductWeight_eq_weightedCount {α:Type*} (S:Finset α)
    (c:α → ℝ) (value:α → ℕ) (n:ℕ) :
    groupedProductWeight S c value n = weightedCount S c (fun a => value a = n):=by
  simp only [groupedProductWeight,Finset.sum_filter,weightedCount]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h:value a = n <;> simp [h]
theorem indexedSwitch_shell_fibres (Q:Finset ℕ) (boxes:List (Finset ℕ))
    (x w z:ℝ) (n:ℕ) :
    let J:=(MarkState.root Q).appendPrimeBoxes boxes
    groupedProductWeight (J.indexedSwitchedCandidates x w z) J.indexedSwitchWeight
        MarkState.indexedSwitchValue n =
      groupedProductWeight (productShell (markedSwitchLong boxes x w z) Q markedSwitchLongValue
        (switchShellLower x) (switchShellUpper x)) (fun _ => 1)
        (shellProductValue markedSwitchLongValue) n:=by
  dsimp only
  rw [groupedProductWeight_eq_weightedCount,groupedProductWeight_eq_weightedCount]
  exact indexedSwitch_shell_weightedCount Q boxes x w z (fun v => v=n)
end H1AWu
end
section
open Finset
open scoped BigOperators
namespace H1AWu
theorem bad_prime_mask_card_lt (S:Finset ℕ) {T:ℝ} {k K:ℕ}
    (hT:1 < T) (hk:0 < k) (hkT:(k:ℝ) < T ^ K)
    (hS : ∀ p ∈ S,p.Prime ∧ T ≤ (p:ℝ)) :
    (S.filter (fun p => ¬ p.Coprime k)).card < K:=by
  let bad:=S.filter (fun p => ¬ p.Coprime k)
  have hsub:bad ⊆ k.primeFactors:=by
    intro p hp
    have hbad:=mem_filter.mp hp
    have hP:=hS p hbad.1
    apply (Nat.mem_primeFactors_of_ne_zero hk.ne').2
    exact ⟨hP.1,by by_contra hp'; exact hbad.2 (hP.1.coprime_iff_not_dvd.mpr hp')⟩
  have hdiv:=(Finset.prod_dvd_prod_of_subset bad k.primeFactors id hsub).trans
    (Nat.prod_primeFactors_dvd k)
  have hprod:(∏ p ∈ bad,(p:ℝ)) ≤ (k:ℝ):=by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hk hdiv
  have hbase:T ^ bad.card ≤ ∏ p ∈ bad,(p:ℝ):=by
    simpa only [Finset.prod_const] using
      (Finset.prod_le_prod (s:=bad) (f:=fun _ => T) (g:=fun p:ℕ => (p:ℝ))
        (fun _ _ => (zero_lt_one.trans hT).le)
        (fun p hp => (hS p (mem_filter.mp hp).1).2))
  exact (pow_right_strictMono₀ hT).lt_iff_lt.mp ((hbase.trans hprod).trans_lt hkT)
theorem prime_character_mask_cost (S:Finset ℕ) {T:ℝ} {k K q:ℕ}
    [NeZero q] (hT:1 < T) (hk:0 < k) (hkT:(k:ℝ) < T ^ K)
    (hS : ∀ p ∈ S,p.Prime ∧ T ≤ (p:ℝ)) (χ:DirichletCharacter ℂ q) :
    ‖∑ p ∈ S.filter (fun p => p.Coprime k),χ (p:ZMod q)‖ ≤
      ‖∑ p ∈ S,χ (p:ZMod q)‖ + K:=by
  have hcard:=(bad_prime_mask_card_lt S hT hk hkT hS).le
  have hsplit:=sum_filter_add_sum_filter_not S (fun p => p.Coprime k)
    (fun p => χ (p:ZMod q))
  have hbad : ‖∑ p ∈ S.filter (fun p => ¬ p.Coprime k),χ (p:ZMod q)‖ ≤ (K:ℝ):=by
    calc
      _ ≤ ∑ p ∈ S.filter (fun p => ¬ p.Coprime k), ‖χ (p:ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ S.filter (fun p => ¬ p.Coprime k),(1:ℝ) :=
        sum_le_sum fun p _ => χ.norm_le_one _
      _ = ((S.filter (fun p => ¬ p.Coprime k)).card:ℝ):=by simp
      _ ≤ _ := Nat.cast_le.mpr hcard
  calc
    _ = ‖(∑ p ∈ S,χ (p:ZMod q)) -
        (∑ p ∈ S.filter (fun p => ¬ p.Coprime k),χ (p:ZMod q))‖ := by
      rw [← hsplit,add_sub_cancel_right]
    _ ≤ ‖∑ p ∈ S,χ (p:ZMod q)‖ +
        ‖∑ p ∈ S.filter (fun p => ¬ p.Coprime k),χ (p:ZMod q)‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add le_rfl hbad
end H1AWu
end
section
open Finset Real
open scoped Classical
namespace H1AWu
noncomputable def largePrimeFactors (n:ℕ) (Y:ℝ):Finset ℕ :=
  n.primeFactors.filter (fun p => Y ≤ (p:ℝ))
theorem mem_largePrimeFactors_iff {n p:ℕ} {Y:ℝ} (hn:n ≠ 0) :
    p ∈ largePrimeFactors n Y ↔ p.Prime ∧ p ∣ n ∧ Y ≤ (p:ℝ):=by
  rw [largePrimeFactors,mem_filter,Nat.mem_primeFactors_of_ne_zero hn]
  tauto
theorem largePrimeFactors_card_le {n k:ℕ} {X η:ℝ}
    (hX:4 ≤ X) (hη:0 < η) (hk:2 < η*(k:ℝ))
    (hn:(n:ℝ) ≤ 4*X) :
    (largePrimeFactors n (X^η)).card ≤ k:=by
  by_cases hn₀:n = 0
  · subst n
    simp [largePrimeFactors]
  have hX₀:0 < X:=by linarith
  have hX₁:1 < X:=by linarith
  let D:=largePrimeFactors n (X^η)
  have hs (p:ℕ) (hp:p ∈ D):p.Prime ∧ p ∣ n ∧ X^η ≤ (p:ℝ) :=
    (mem_largePrimeFactors_iff hn₀).1 hp
  have hD:D.filter (fun p => ¬p.Coprime n) = D:=by
    apply filter_eq_self.mpr
    intro p hp hp'
    exact ((hs p hp).1.coprime_iff_not_dvd.mp hp') (hs p hp).2.1
  have hnX:(n:ℝ) < (X^η)^k:=calc
    _ ≤ 4*X:=hn
    _ ≤ X^(2:ℝ):=by
      rw [rpow_two]
      nlinarith [mul_nonneg hX₀.le (sub_nonneg.mpr hX)]
    _ < X^(η*(k:ℝ)):=rpow_lt_rpow_of_exponent_lt hX₁ hk
    _ = _ := by rw [rpow_mul hX₀.le,rpow_natCast]
  have h:=bad_prime_mask_card_lt D (one_lt_rpow hX₁ hη) (Nat.pos_of_ne_zero hn₀)
      hnX (fun p hp => ⟨(hs p hp).1,(hs p hp).2.2⟩)
  rw [hD] at h
  exact h.le
theorem card_le_pow_of_listLabels {α:Type*} (S:Finset α) (D:Finset ℕ)
    (labels:α → List ℕ) (k:ℕ)
    (hlen : ∀ a ∈ S,(labels a).length = k)
    (hD : ∀ a ∈ S, ∀ p ∈ labels a,p ∈ D)
    (hi:Set.InjOn labels (S:Set α)) :
    S.card ≤ D.card^k:=by
  let f (a:S) (i:Fin k):D :=
    ⟨(labels a.1).get (i.cast (hlen a.1 a.2).symm),
      hD a.1 a.2 _ (List.get_mem _ _)⟩
  have hf:Function.Injective f:=by
    intro a b h
    apply Subtype.ext
    apply hi a.2 b.2
    apply List.ext_getElem ((hlen a.1 a.2).trans (hlen b.1 b.2).symm)
    intro j hja hjb
    have hj:j < k:=(hlen a.1 a.2) ▸ hja
    exact congrArg Subtype.val (congrFun h ⟨j,hj⟩)
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective f hf
theorem card_productFibre_le {α:Type*} (W:Finset α)
    (labels:α → List ℕ) (cofactor value:α → ℕ) (k K n:ℕ)
    {X η:ℝ} (hX:4 ≤ X) (hη:0 < η) (hK:2 < η*(K:ℝ)) (hn:(n:ℝ) ≤ 4*X)
    (hLen : ∀ a ∈ W,(labels a).length = k)
    (hLabels : ∀ a ∈ W, ∀ p ∈ labels a,p.Prime ∧ X^η ≤ (p:ℝ))
    (hCofactor : ∀ a ∈ W,0 < cofactor a)
    (hValue : ∀ a ∈ W,value a = (labels a).prod*cofactor a)
    (hInj:Set.InjOn (fun a => (labels a,cofactor a)) (W:Set α)) :
    (W.filter (fun a => value a = n)).card ≤ K^k:=by
  let S:=W.filter (fun a => value a = n)
  let D:=largePrimeFactors n (X^η)
  have hPos (a:α) (ha:a ∈ W):0 < (labels a).prod :=
    List.prod_pos (fun p hp => (hLabels a ha p hp).1.pos)
  by_cases hn₀:n = 0
  · have hEmpty:S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨haW,hav⟩:=mem_filter.mp ha
      rw [hn₀,hValue a haW] at hav
      exact (Nat.mul_pos (hPos a haW) (hCofactor a haW)).ne' hav
    rw [show W.filter (fun a => value a = n) = S from rfl,hEmpty]
    simp
  · have hLabelInj:Set.InjOn labels (S:Set α):=by
      intro a ha b hb hab
      obtain ⟨haW,haN⟩:=mem_filter.mp ha
      obtain ⟨hbW,hbN⟩:=mem_filter.mp hb
      apply hInj haW hbW
      have hc:=haN.trans hbN.symm
      rw [hValue a haW,hValue b hbW,← hab] at hc
      exact Prod.ext hab (Nat.eq_of_mul_eq_mul_left (hPos a haW) hc)
    have hMaps (a:α) (ha:a ∈ S) (p:ℕ) (hp:p ∈ labels a):p ∈ D:=by
      obtain ⟨haW,haN⟩:=mem_filter.mp ha
      obtain ⟨hpp,hpX⟩:=hLabels a haW p hp
      apply (mem_largePrimeFactors_iff hn₀).2
      refine ⟨hpp,?_,hpX⟩
      rw [← haN,hValue a haW]
      exact (List.dvd_prod hp).trans (dvd_mul_right _ _)
    exact (card_le_pow_of_listLabels S D labels k
      (fun a ha => hLen a (mem_filter.mp ha).1) hMaps hLabelInj).trans
        (Nat.pow_le_pow_left (largePrimeFactors_card_le hX hη hK hn) k)
end H1AWu
end
section
open Finset H1Transfer TwinH2
open scoped BigOperators Classical
namespace H1AWu
theorem primeBoxRepresentations_length {boxes:List (Finset ℕ)} {l:List ℕ}
    (hl:l ∈ primeBoxRepresentations boxes):l.length = boxes.length:=by
  induction boxes generalizing l with
  | nil => simpa [primeBoxRepresentations] using hl
  | cons R boxes ih =>
      obtain ⟨⟨p,s⟩,hps,rfl⟩:=mem_image.mp hl
      simp only [List.length_cons,ih (mem_product.mp hps).2]
theorem primeBoxRepresentations_mem_box {boxes:List (Finset ℕ)} {l:List ℕ}
    (hl:l ∈ primeBoxRepresentations boxes) {p:ℕ} (hp:p ∈ l) :
    ∃ R ∈ boxes,p ∈ R:=by
  induction boxes generalizing l with
  | nil =>
      have hl₀:l = []:=by simpa [primeBoxRepresentations] using hl
      simp [hl₀] at hp
  | cons R boxes ih =>
      obtain ⟨⟨q,s⟩,hqs,rfl⟩:=mem_image.mp hl
      obtain ⟨hq,hs⟩:=mem_product.mp hqs
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨R,by simp,hq⟩
      · obtain ⟨A,hA,hpA⟩:=ih hs hp
        exact ⟨A,List.mem_cons_of_mem _ hA,hpA⟩
def markedSwitchLongLabels:MarkedSwitchLong → List ℕ
  | (labels,r₁,r₂,r₃,_) => labels ++ [r₁,r₂,r₃]
def markedSwitchLongCofactor:MarkedSwitchLong → ℕ
  | (_,_,_,_,n) => n
theorem markedSwitchLongValue_factor (t:MarkedSwitchLong) :
    markedSwitchLongValue t = (markedSwitchLongLabels t).prod * markedSwitchLongCofactor t:=by
  rcases t with ⟨labels,r₁,r₂,r₃,n⟩
  simp [markedSwitchLongValue,markedSwitchLongLabels,switchLongFactorValue,
    markedSwitchLongCofactor,List.prod_append,mul_assoc]
theorem markedSwitchLongLabels_length {boxes:List (Finset ℕ)} {x w z:ℝ}
    {t:MarkedSwitchLong} (ht:t ∈ markedSwitchLong boxes x w z) :
    (markedSwitchLongLabels t).length = boxes.length+3:=by
  rcases t with ⟨labels,r₁,r₂,r₃,n⟩
  simp [markedSwitchLongLabels,primeBoxRepresentations_length (mem_product.mp ht).1]
theorem markedSwitchLong_labels_prime_ge {boxes:List (Finset ℕ)} {x w z Y:ℝ}
    {t:MarkedSwitchLong} (ht:t ∈ markedSwitchLong boxes x w z)
    (hBox : ∀ R ∈ boxes, ∀ p ∈ R,p.Prime ∧ Y ≤ (p:ℝ))
    (hY:Y ≤ w) (p:ℕ) (hp:p ∈ markedSwitchLongLabels t) :
    p.Prime ∧ Y ≤ (p:ℝ):=by
  rcases t with ⟨l,r₁,r₂,r₃,n⟩
  obtain ⟨hl,hr⟩:=mem_product.mp ht
  have hTuple:=(mem_filter.mp hr).1
  obtain ⟨h₁,hRest₁⟩:=mem_product.mp hTuple
  obtain ⟨h₂,hRest₂⟩:=mem_product.mp hRest₁
  obtain ⟨h₃, _⟩:=mem_product.mp hRest₂
  have getPrime (r:ℕ) (hr:r ∈ switchingPrimes w z):r.Prime ∧ Y ≤ (r:ℝ):=by
    obtain ⟨hP,_,hW,_⟩:=mem_switchingPrimes.mp hr
    exact ⟨hP,hY.trans hW⟩
  simp only [markedSwitchLongLabels,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | rfl | rfl | rfl
  · obtain ⟨R,hR,hpR⟩:=primeBoxRepresentations_mem_box hl hp
    exact hBox R hR p hpR
  · exact getPrime _ h₁
  · exact getPrime _ h₂
  · exact getPrime _ h₃
theorem markedSwitchLong_cofactor_pos {boxes:List (Finset ℕ)} {x w z:ℝ}
    {t:MarkedSwitchLong} (ht:t ∈ markedSwitchLong boxes x w z) :
    0 < markedSwitchLongCofactor t:=by
  rcases t with ⟨l,r₁,r₂,r₃,n⟩
  have hr:=(mem_product.mp ht).2
  have hn:=(mem_product.mp (mem_product.mp (mem_product.mp (mem_filter.mp hr).1).2).2).2
  exact (mem_Icc.mp hn).1
private theorem markedSwitchLong_pair_inj (boxes:List (Finset ℕ)) (x w z:ℝ) :
    Set.InjOn (fun t => (markedSwitchLongLabels t,markedSwitchLongCofactor t))
      (markedSwitchLong boxes x w z:Set MarkedSwitchLong):=by
  intro a ha b hb h
  rcases a with ⟨la,a₁,a₂,a₃,an⟩
  rcases b with ⟨lb,b₁,b₂,b₃,bn⟩
  have hla:=primeBoxRepresentations_length (mem_product.mp ha).1
  have hlb:=primeBoxRepresentations_length (mem_product.mp hb).1
  have hLabels:la ++ [a₁,a₂,a₃] = lb ++ [b₁,b₂,b₃]:=congrArg Prod.fst h
  have hN:an = bn:=congrArg Prod.snd h
  obtain ⟨hl,hrs⟩:=List.append_inj hLabels (hla.trans hlb.symm)
  simp only [List.cons.injEq,and_true] at hrs
  obtain ⟨h₁,h₂,h₃⟩:=hrs
  simp [hl,h₁,h₂,h₃,hN]
theorem markedSwitchLong_fibre_card_le (boxes:List (Finset ℕ)) (x w z:ℝ)
    {η:ℝ} {K n:ℕ}
    (hx:4 ≤ x) (hη:0 < η) (hK:2 < η*(K:ℝ)) (hn:(n:ℝ) ≤ 4*x)
    (hBox : ∀ R ∈ boxes, ∀ p ∈ R,p.Prime ∧ x^η ≤ (p:ℝ))
    (hw:x^η ≤ w) :
    ((markedSwitchLong boxes x w z).filter (fun a => markedSwitchLongValue a = n)).card ≤
      K^(boxes.length+3) :=
  card_productFibre_le (markedSwitchLong boxes x w z) markedSwitchLongLabels markedSwitchLongCofactor
    markedSwitchLongValue (boxes.length+3) K n hx hη hK hn
    (fun _ h => markedSwitchLongLabels_length h)
    (fun _ h => markedSwitchLong_labels_prime_ge h hBox hw)
    (fun _ h => markedSwitchLong_cofactor_pos h)
    (fun t _ => markedSwitchLongValue_factor t) (markedSwitchLong_pair_inj boxes x w z)
end H1AWu
end
section
open Filter Finset Real
open scoped BigOperators Classical
namespace H1AWu
section
theorem eventually_shortPrime_character_masked (evidenceBV : FixedFee.Facts) {η A B:ℝ}
    (hη:0 < η) (hA:0 ≤ A) (hB:0 ≤ B) :
    ∃ C:ℝ,0 < C ∧ ∃ K:ℕ, ∀ᶠ X:ℝ in atTop,
      ∀ T u v:ℝ,X^η ≤ T → T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ k q:ℕ,0 < k → (k:ℝ) ≤ X^(1/2:ℝ) →
        0 < q → (q:ℝ) ≤ (log X)^B →
      ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 →
      ‖∑ p ∈ (TwinH2.PrimeConditions.shortPrimeInterval u v).filter
          (fun p => p.Coprime k),χ (p:ZMod q)‖ ≤ C*T/(log X)^A + K:=by
  obtain ⟨C,hC,hsw⟩:=TwinH2.PrimeConditions.prime_character_siegelWalfisz (evidenceBV := evidenceBV) A (2*B)
  obtain ⟨T₀,hT₀⟩:=eventually_atTop.mp hsw
  obtain ⟨K,hK⟩:=exists_nat_gt (1/(2*η))
  have hηA:0 < η^A:=rpow_pos_of_pos hη _
  refine ⟨C/(η^A),div_pos hC hηA,K,?_⟩
  filter_upwards [(tendsto_rpow_atTop hη).eventually_ge_atTop T₀,
    tendsto_log_atTop.eventually_ge_atTop (1/η^2),
    eventually_gt_atTop (1:ℝ)] with X hXscale hXlarge hX
  intro T u v hXT hTu huv hvT k q hk hkX hq hqX χ hχ
  have hX0:0 < X:=zero_lt_one.trans hX
  have hlogX:0 < log X:=log_pos hX
  have hT:1 < T:=(one_lt_rpow hX hη).trans_le hXT
  have hT0:0 < T:=zero_lt_one.trans hT
  have hlogT:0 < log T:=log_pos hT
  have hfactor:η*log X ≤ log T:=by
    have hl:=log_le_log (rpow_pos_of_pos hX0 _) hXT
    rwa [log_rpow hX0] at hl
  have hηsq:0 < η^2:=by positivity
  have hlower:1 ≤ η^2 * log X:=by
    have hm:=(div_le_iff₀ hηsq).1 hXlarge
    simpa only [mul_comm] using hm
  have hηlog:1 ≤ η * log T:=by
    nlinarith only [hlower,mul_le_mul_of_nonneg_left hfactor hη.le]
  have hlogCompare:log X ≤ (log T)^2:=by
    apply (mul_le_mul_iff_right₀ hη).1
    have hm:=mul_le_mul_of_nonneg_right hηlog hlogT.le
    nlinarith only [hfactor,hm]
  have hqT:(q:ℝ) ≤ (log T)^(2*B):=by
    apply hqX.trans
    calc
      _ ≤ ((log T)^2)^B:=rpow_le_rpow hlogX.le hlogCompare hB
      _ = _ := by rw [rpow_mul hlogT.le,rpow_two]
  have hSW:=hT₀ T (hXscale.trans hXT) u v hTu huv hvT q hq hqT χ hχ
  have hpow:η^A*(log X)^A ≤ (log T)^A:=by
    rw [← mul_rpow hη.le hlogX.le]
    exact rpow_le_rpow (by positivity) hfactor hA
  have hηK:(1/2:ℝ) < η*(K:ℝ):=by
    have h:=(div_lt_iff₀ (by positivity:0 < 2*η)).1 hK
    nlinarith only [h]
  have hkT:(k:ℝ) < T^K:=by
    apply hkX.trans_lt
    calc
      _ < X^(η*(K:ℝ)):=rpow_lt_rpow_of_exponent_lt hX hηK
      _ = (X^η)^K:=by rw [rpow_mul hX0.le,rpow_natCast]
      _ ≤ _ := pow_le_pow_left₀ (rpow_nonneg hX0.le _) hXT K
  letI:NeZero q:=⟨hq.ne'⟩
  have hS (p:ℕ) (hp:p ∈ TwinH2.PrimeConditions.shortPrimeInterval u v) :
      p.Prime ∧ T ≤ (p:ℝ):=by
    obtain ⟨hpP,hpu,_⟩ :=
      (TwinH2.PrimeConditions.mem_shortPrimeInterval (hT0.le.trans hTu) huv p).1 hp
    exact ⟨hpP,hTu.trans hpu.le⟩
  apply (prime_character_mask_cost _ hT hk hkT hS χ).trans
  apply add_le_add _ le_rfl
  calc
    _ ≤ C*T/(log T)^A:=hSW
    _ ≤ C*T/(η^A*(log X)^A) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    _ = _ := by rw [div_mul_eq_div_div]; ring
end
end H1AWu
end
section
open Filter Finset Real
open scoped BigOperators Classical
namespace H1AWu
theorem switchShellUpper_le {x:ℝ} (hx:0 ≤ x) :
    switchShellUpper x ≤ 2*x+2:=by
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl
theorem switchShellLower_nonneg (x:ℝ):0 ≤ switchShellLower x:=by
  unfold switchShellLower
  positivity
end H1AWu
end
section
open Finset H1Transfer TwinH2
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped BigOperators Classical
namespace H1AWu
noncomputable def MarkState.switchedTagRemainder (J:MarkState)
    (L ε v x w z:ℝ) (τ:List ℕ):ℝ :=
  ∑ d ∈ J.support,J.weight d *
    ∑ q ∈ ((oddSievePrimes v).prod id).divisors,
      switchedSieveWeight L ε v τ q *
        switchedProgressionDiscrepancy (switchedShellCandidates x w z {d}) q
theorem MarkState.switchedRemainder_eq_sum_tags (J:MarkState)
    (L ε v x w z:ℝ) :
    J.switchedRemainder L ε v x w z =
      ∑ τ ∈ switchedSieveTags L ε v,J.switchedTagRemainder L ε v x w z τ:=by
  unfold MarkState.switchedRemainder MarkState.switchedTagRemainder switchedProgressionError
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
theorem switchedTagRemainder_eq_relativeShell (Q:Finset ℕ) (boxes:List (Finset ℕ))
    (L ε v x w z:ℝ) (τ:List ℕ)
    (hWF:WellFactorable (switchedSieveWeight L ε v τ) L) :
    ((MarkState.root Q).appendPrimeBoxes boxes).switchedTagRemainder L ε v x w z τ =
      ∑ q ∈ switchedSupportedModuli L v,switchedSieveWeight L ε v τ q *
        weightedResidueDefect (productShell (markedSwitchLong boxes x w z) Q markedSwitchLongValue
          (switchShellLower x) (switchShellUpper x)) (fun _ => 1)
          (shellProductValue markedSwitchLongValue) q 2:=by
  let J:=(MarkState.root Q).appendPrimeBoxes boxes
  let S:=productShell (markedSwitchLong boxes x w z) Q markedSwitchLongValue
    (switchShellLower x) (switchShellUpper x)
  let qs:=((oddSievePrimes v).prod id).divisors
  let wt:=switchedSieveWeight L ε v τ
  let err (d q:ℕ):=switchedProgressionDiscrepancy (switchedShellCandidates x w z {d}) q
  have hcount (q:ℕ) :
      (∑ d ∈ J.support,J.weight d * err d q) =
        weightedResidueDefect S (fun _ => 1) (shellProductValue markedSwitchLongValue) q 2:=by
    rw [← J.indexedSwitchDefect_eq x w z q]
    exact weightedResidueDefect_eq_of_grouped_values _ _ _ _ _ _
      (indexedSwitch_shell_fibres Q boxes x w z) q 2
  calc
    _ = ∑ d ∈ J.support, ∑ q ∈ qs,wt q * (J.weight d * err d q):=by
      unfold MarkState.switchedTagRemainder
      simp only [J,qs,wt,err,mul_sum,mul_assoc,mul_left_comm,mul_comm]
    _ = ∑ q ∈ qs,wt q * ∑ d ∈ J.support,J.weight d * err d q:=by
      rw [Finset.sum_comm]
      simp only [mul_sum]
    _ = ∑ q ∈ qs,wt q *
        weightedResidueDefect S (fun _ => 1) (shellProductValue markedSwitchLongValue) q 2:=by
      simp only [hcount]
    _ = _ := by
      symm
      apply sum_subset (filter_subset _ _)
      intro q hq hnot
      rw [show wt q = 0 from switchedSieveWeight_eq_zero_off_supported L ε v τ hWF q hq hnot,
        zero_mul]
end H1AWu
end
section
noncomputable section
open Filter Finset Real H1AWu H1Transfer H1Head.Pascadi H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail
def chenSignedSwitchBox (Q:Finset ℕ) (boxes:List (Finset ℕ))
    (L ε v x w z:ℝ) (τ:List ℕ):ℝ :=
  ∑ q ∈ switchedSupportedModuli L v,switchedSieveWeight L ε v τ q *
    weightedResidueDefect (productShell (markedSwitchLong boxes x w z) Q markedSwitchLongValue
      (switchShellLower x) (switchShellUpper x)) (fun _ => 1)
      (shellProductValue markedSwitchLongValue) q 2
theorem chen_switchedRemainder_le (Q:Finset ℕ) (boxes:List (Finset ℕ))
    (L ε v x w z:ℝ) {B:ℝ} (hB:0 ≤ B)
    (hc:((switchedSieveTags L ε v).card:ℝ) ≤ exp (8*(ε⁻¹)^3))
    (hWF : ∀ τ ∈ switchedSieveTags L ε v,WellFactorable (switchedSieveWeight L ε v τ) L)
    (hupper : ∀ τ ∈ switchedSieveTags L ε v,
      chenSignedSwitchBox Q boxes L ε v x w z τ ≤ B/exp (8*(ε⁻¹)^3)) :
    ((MarkState.root Q).appendPrimeBoxes boxes).switchedRemainder L ε v x w z ≤ B:=by
  rw [MarkState.switchedRemainder_eq_sum_tags]
  calc
    _ ≤ ∑ _ ∈ switchedSieveTags L ε v,B/exp (8*(ε⁻¹)^3):=by
      apply sum_le_sum
      intro τ hτ
      rw [switchedTagRemainder_eq_relativeShell Q boxes L ε v x w z τ (hWF τ hτ)]
      exact hupper τ hτ
    _ ≤ exp (8*(ε⁻¹)^3)*(B/exp (8*(ε⁻¹)^3)):=by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (div_nonneg hB (exp_pos _).le)
    _ = _ := mul_div_cancel₀ _ (exp_pos _).ne'
section
theorem eventually_chen_switchedRemainder_le (evidenceBV : FixedFee.Facts) (evidenceFactors : FixedFee.Factorization) {θ ε:ℝ} (hθ:0 < θ)
    (hε:0 < ε) (hε8:ε < 1/8) :
    ∀ᶠ x:ℝ in atTop, ∀ (Q:Finset ℕ) (boxes:List (Finset ℕ)) (w z B:ℝ),0 ≤ B →
      (∀ τ ∈ switchedSieveTags (x^θ) ε (x^(θ/3)),
        chenSignedSwitchBox Q boxes (x^θ) ε (x^(θ/3)) x w z τ ≤ B/exp (8*(ε⁻¹)^3)) →
      ((MarkState.root Q).appendPrimeBoxes boxes).switchedRemainder
        (x^θ) ε (x^(θ/3)) x w z ≤ B :=
  by
    filter_upwards [evidenceFactors.wf _ _ hθ hε hε8] with x h
    intro Q boxes w z B hB hp
    exact chen_switchedRemainder_le Q boxes _ _ _ _ _ _ hB h.1.le h.2 hp
end
end H1Tail
end
end
section
noncomputable section
open Filter Finset Real H1AWu H1Transfer H1Head.Pascadi H1ShellCounts TwinH2
open scoped Classical Topology
namespace H1Tail
def chenSwitchRows (Q:Finset ℕ) (boxes:List (Finset ℕ)) (x w z:ℝ) :=
  productShell (markedSwitchLong boxes x w z) Q markedSwitchLongValue
    (switchShellLower x) (switchShellUpper x)
def ChenSwitchMesh (x η:ℝ) (boxes:List (Finset ℕ)) (B:List ℝ):Prop :=
  List.Forall₂ (fun (R:Finset ℕ) (b:ℝ) => ∀ p ∈ R,(p:ℝ) ∈ Set.Icc (x^(b-η)) (x^b)) boxes B
def ChenLiDyad (x κ t N:ℝ):Prop :=
  ∀ ell:ℝ,0 ≤ ell → ell ≤ 44/75-2*κ →
    let v:=log N/log x
    let s₀:=min ell (v-2*((2*κ)/100))
    let r₀:=ell-s₀
    x^v = N ∧ (2+t)/5-2*κ ≤ v ∧ v ≤ 1/2+κ/10000 ∧ 0 ≤ s₀ ∧ s₀ ≤ ell ∧
      ∀ (s' r':ℝ),s' ≤ s₀+(2*κ)/200 → r' ≤ r₀+(2*κ)/200 →
        s'+(2*κ)/100 ≤ v ∧
          v/2+s'/2+4*r' ≤ 1-2*κ ∧ v+s'/2+(5/2)*r' ≤ 1-2*κ
end H1Tail
end
end
section
noncomputable section
open Filter Finset Real H1AWu H1Transfer H1Head.Pascadi H1Tail.WuGrid.Fixed
open scoped Topology
namespace H1Tail.Flow
def small:ℝ:=1/(2:ℝ)^170
def reserve (k:ℕ):ℝ:=1/(8*(2:ℝ)^k)
theorem small_pos:0 < small:=by unfold small; positivity
theorem small_le {k:ℕ} (hk:k ≤ 160):7*small ≤ reserve k:=by
  have hh:(2:ℝ)^k ≤ 2^160:=pow_le_pow_right₀ (by norm_num) hk
  have h:reserve 160 ≤ reserve k :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hh (by norm_num))
  exact le_trans (by norm_num [small,reserve]) h
structure Band where
  a:ℝ
  b:ℝ
  lo:1/3 ≤ a
  lt:a < b
  hi:b ≤ 2/5
  narrow:b-a ≤ 1/100000000
structure Axis where
  l:ℝ
  r:ℝ
  lower:small ≤ l
  order:l ≤ r
  width:r-l ≤ meshWidth
def Axis.box (I:Axis) (x:ℝ):=switchingPrimes (x^I.l) (x^I.r)
abbrev Chain:=List Axis
def boxes (T:Chain) (x:ℝ):=T.map fun I => I.box x
def ends (T:Chain):=T.map Axis.r
def cost (T:Chain):=(ends T).sum
theorem box_primes (T:Chain) {x:ℝ} (hx:1 < x):Uniform.PrimeBoxes x small (boxes T x):=by
  intro R hR p hp
  obtain ⟨I,_,rfl⟩:=List.mem_map.mp hR
  have h:=mem_switchingPrimes.mp hp
  exact ⟨h.1,(rpow_le_rpow_of_exponent_le hx.le I.lower).trans h.2.2.1⟩
theorem mesh (T:Chain) {x:ℝ} (hx:1 < x):ChenSwitchMesh x meshWidth (boxes T x) (ends T):=by
  induction T with
  | nil => exact .nil
  | cons I T ih =>
    refine List.Forall₂.cons ?_ ih
    intro p hp
    obtain ⟨_,_,hlo,hhi⟩:=mem_switchingPrimes.mp hp
    exact ⟨(rpow_le_rpow_of_exponent_le hx.le (show I.r-meshWidth ≤ I.l by
      linarith only [I.width])).trans hlo,hhi.le⟩
namespace Band
def level (A:Band) (T:Chain):=Uniform.level A.a-cost T
def Allowed (A:Band) (T:Chain):Prop :=
  SquarePrefixes id (Uniform.level A.a) (ends T) ∧ reserve T.length ≤ A.level T
end Band
end H1Tail.Flow
end
end
section
noncomputable section
namespace H1Tail.TypeIII
theorem powerSaving_absorbs_logLoss {σ:ℝ} (hσ:0 < σ) (A C:ℕ) :
    ∃ K:ℝ,0 < K ∧ ∀ {x:ℝ},1 ≤ x →
      x^(1-σ)*(1+Real.log x)^C ≤ K*x/(1+Real.log x)^A:=by
  let n:=A+C
  let d:ℝ:=σ/((n:ℝ)+1)
  let K:ℝ:=(1+d⁻¹)^n
  have hd:0 < d:=by dsimp only [d]; positivity
  have hK:0 < K:=by dsimp only [K]; positivity
  refine ⟨K,hK, ?_⟩
  intro x hx
  have hx₀:0 < x:=zero_lt_one.trans_le hx
  have hx₁:(1:ℝ) ≤ x^d:=Real.one_le_rpow hx hd.le
  have hl:=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx₀ d)
  rw [Real.log_rpow hx₀] at hl
  have hlog:Real.log x ≤ x^d/d:=(le_div_iff₀ hd).mpr (by linarith)
  have hL:0 < 1+Real.log x:=by linarith [Real.log_nonneg hx]
  have hbase:1+Real.log x ≤ (1+d⁻¹)*x^d:=by
    simpa only [add_mul,one_mul,div_eq_mul_inv,mul_comm (d⁻¹)] using add_le_add hx₁ hlog
  have hdeg:d*(n:ℝ) ≤ σ:=by
    change (σ/((n:ℝ)+1))*(n:ℝ) ≤ σ
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < (n:ℝ)+1 by positivity)).mpr
    nlinarith
  have hmon:(x^d)^n ≤ x^σ:=by
    have he:(x^d)^n = x^(d*(n:ℝ)):=by
      rw [Real.rpow_mul hx₀.le,Real.rpow_natCast]
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_le hx hdeg
  have hpow:(1+Real.log x)^n ≤ K*x^σ:=by
    calc
      _ ≤ ((1+d⁻¹)*x^d)^n:=pow_le_pow_left₀ hL.le hbase n
      _ = K*(x^d)^n:=by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmon hK.le
  apply (le_div_iff₀ (pow_pos hL A)).mpr
  calc
    _ = x^(1-σ)*(1+Real.log x)^n:=by
      simp only [n,pow_add]; ring
    _ ≤ x^(1-σ)*(K*x^σ):=mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx₀.le _)
    _ = K*x:=by
      have hp:x^(1-σ)*x^σ = x:=by
        rw [← Real.rpow_add hx₀,sub_add_cancel,Real.rpow_one]
      rw [mul_left_comm (x^(1-σ)),hp]
end H1Tail.TypeIII
end
end
section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section
namespace H1Tail.TypeIII
private theorem valuation_succ_le_two_pow (e:ℕ):e+1 ≤ (2:ℕ)^e:=by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    omega
private theorem divisor_small_prime_factor {δ:ℝ} (hδ:0 < δ)
    {L:ℕ} (hL:0 < L) (hLinv:δ⁻¹ ≤ (L:ℝ))
    {p:ℕ} (hp:2 ≤ p) (e:ℕ) :
    (e:ℝ)+1 ≤ (L:ℝ)*((p^e:ℕ):ℝ)^δ:=by
  have hL₀:0 ≤ (L:ℝ):=Nat.cast_nonneg _
  have he:((e/L:ℕ):ℝ) ≤ δ*(e:ℝ):=by
    have hq:δ⁻¹*((e/L:ℕ):ℝ) ≤ (e:ℝ):=calc
      _ ≤ (L:ℝ)*((e/L:ℕ):ℝ) :=
        mul_le_mul_of_nonneg_right hLinv (Nat.cast_nonneg _)
      _ ≤ _ := by exact_mod_cast
        (show L*(e/L) ≤ e by rw [Nat.mul_comm]; exact Nat.div_mul_le_self e L)
    calc
      _ = δ*(δ⁻¹*((e/L:ℕ):ℝ)):=by
        rw [← mul_assoc,mul_inv_cancel₀ hδ.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hδ.le
  have hh:e+1 ≤ L*(e/L+1):=Nat.succ_le_iff.mpr (Nat.lt_mul_div_succ e hL)
  have h2:((e/L:ℕ):ℝ)+1 ≤ (2:ℝ)^(e/L):=by
    exact_mod_cast valuation_succ_le_two_pow (e/L)
  have hp':(2:ℝ) ≤ p:=by exact_mod_cast hp
  calc
    _ ≤ (L:ℝ)*(((e/L:ℕ):ℝ)+1):=by exact_mod_cast hh
    _ ≤ (L:ℝ)*(2:ℝ)^(e/L):=mul_le_mul_of_nonneg_left h2 hL₀
    _ = (L:ℝ)*(2:ℝ)^((e/L:ℕ):ℝ):=by rw [Real.rpow_natCast]
    _ ≤ (L:ℝ)*(2:ℝ)^((e:ℝ)*δ):=mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa only [mul_comm δ] using he)) hL₀
    _ ≤ (L:ℝ)*(p:ℝ)^((e:ℝ)*δ):=mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) hp' (mul_nonneg (Nat.cast_nonneg _) hδ.le)) hL₀
    _ = _ := by rw [Real.rpow_mul (Nat.cast_nonneg p),Real.rpow_natCast,Nat.cast_pow]
private theorem divisor_large_prime_factor {δ:ℝ} {p:ℕ}
    (hp:(2:ℝ) ≤ (p:ℝ)^δ) (e:ℕ) :
    (e:ℝ)+1 ≤ ((p^e:ℕ):ℝ)^δ:=by
  calc
    _ ≤ (2:ℝ)^e:=by exact_mod_cast valuation_succ_le_two_pow e
    _ ≤ ((p:ℝ)^δ)^e:=pow_le_pow_left₀ (by norm_num) hp e
    _ = _ := by rw [Real.rpow_pow_comm (Nat.cast_nonneg p),Nat.cast_pow]
private theorem divisor_prod_rpow_natCast (S:Finset ℕ) (f:ℕ → ℕ) (δ:ℝ) :
    (∏ p ∈ S,(f p:ℝ)^δ) = ((∏ p ∈ S,f p:ℕ):ℝ)^δ:=by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp,prod_insert hp,Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),ih]
theorem fouvryTau_two_subpower {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C ∧ ∀ n:ℕ,0 < n →
      (fouvryTau 2 n:ℝ) ≤ C*(n:ℝ)^δ:=by
  classical
  let L:ℕ := ⌈δ⁻¹⌉₊
  let T:ℕ := ⌈(2:ℝ)^δ⁻¹⌉₊
  have hLinv:δ⁻¹ ≤ (L:ℝ):=Nat.le_ceil _
  have hL:0 < L:=Nat.cast_pos.mp ((inv_pos.mpr hδ).trans_le hLinv)
  have hL₁:(1:ℝ) ≤ (L:ℝ):=by exact_mod_cast (show 1 ≤ L from hL)
  have hT:(2:ℝ) ≤ (T:ℝ)^δ:=by
    have hceil:(2:ℝ)^δ⁻¹ ≤ (T:ℝ):=Nat.le_ceil _
    calc
      (2:ℝ) = ((2:ℝ)^δ⁻¹)^δ:=by
        rw [← Real.rpow_mul (by norm_num:(0:ℝ) ≤ 2),
          inv_mul_cancel₀ hδ.ne',Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hceil hδ.le
  refine ⟨(L:ℝ)^T,pow_pos (Nat.cast_pos.mpr hL) _, ?_⟩
  intro n hn
  let e (p:ℕ):=n.factorization p
  let w (p:ℕ):ℝ:=if p < T then (L:ℝ) else 1
  have hTau:(fouvryTau 2 n:ℝ) = ∏ p ∈ n.primeFactors,((e p:ℝ)+1):=by
    rw [(fouvryTau_multiplicative 2).multiplicative_factorization _ hn.ne']
    simp only [Finsupp.prod,Nat.support_factorization,Nat.cast_prod]
    refine prod_congr rfl ?_
    intro p hp
    rw [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp),Nat.multichoose_eq]
    rw [show 2+n.factorization p-1 = n.factorization p+1 by omega,
      Nat.choose_succ_self_right,Nat.cast_add,Nat.cast_one]
  have hsmallCard:(n.primeFactors.filter fun p => p < T).card ≤ T:=by
    have hsub:(n.primeFactors.filter fun p => p < T) ⊆ range T :=
      fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa only [card_range] using card_le_card hsub
  have hsmall:(∏ p ∈ n.primeFactors,w p) ≤ (L:ℝ)^T:=by
    dsimp only [w]
    rw [← prod_filter,prod_const]
    exact pow_le_pow_right₀ hL₁ hsmallCard
  have hpoint (p:ℕ) (hp:p ∈ n.primeFactors) :
      (e p:ℝ)+1 ≤ w p*((p^e p:ℕ):ℝ)^δ:=by
    by_cases hpT:p < T
    · simp only [w,if_pos hpT]
      exact divisor_small_prime_factor hδ hL hLinv (Nat.prime_of_mem_primeFactors hp).two_le _
    · simp only [w,if_neg hpT,one_mul]
      have hTp:(T:ℝ) ≤ (p:ℝ):=by exact_mod_cast (le_of_not_gt hpT:T ≤ p)
      exact divisor_large_prime_factor
        (hT.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hTp hδ.le)) _
  have hprod:(∏ p ∈ n.primeFactors,p^e p) = n:=by
    simpa only [e,Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
  calc
    _ = ∏ p ∈ n.primeFactors,((e p:ℝ)+1):=hTau
    _ ≤ ∏ p ∈ n.primeFactors,w p*((p^e p:ℕ):ℝ)^δ :=
      prod_le_prod (fun _ _ => by positivity) hpoint
    _ = (∏ p ∈ n.primeFactors,w p)*(∏ p ∈ n.primeFactors,((p^e p:ℕ):ℝ)^δ):=by
      rw [prod_mul_distrib]
    _ ≤ (L:ℝ)^T*(∏ p ∈ n.primeFactors,((p^e p:ℕ):ℝ)^δ) :=
      mul_le_mul_of_nonneg_right hsmall (prod_nonneg fun _ _ => by positivity)
    _ = _ := by rw [divisor_prod_rpow_natCast n.primeFactors (fun p => p^e p) δ,hprod]
private theorem fouvryTau_order_succ_le_two_pow (k:ℕ) {n:ℕ} (hn:n ≠ 0) :
    fouvryTau (k+1) n ≤ (fouvryTau 2 n)^k:=by
  induction k generalizing n with
  | zero => simp [fouvryTau_order_one hn]
  | succ k ih =>
    have hmono (d:ℕ) (hd:d ∈ n.divisors):fouvryTau 2 d ≤ fouvryTau 2 n:=by
      rw [fouvryTau_two,fouvryTau_two]
      apply card_le_card
      intro u hu
      exact Nat.mem_divisors.mpr
        ⟨(Nat.dvd_of_mem_divisors hu).trans (Nat.dvd_of_mem_divisors hd),hn⟩
    rw [fouvryTau_succ]
    calc
      _ ≤ ∑ _d ∈ n.divisors,(fouvryTau 2 n)^k:=by
        refine sum_le_sum fun d hd => ?_
        exact (ih (Nat.pos_of_mem_divisors hd).ne').trans
          (pow_le_pow_left₀ (Nat.zero_le _) (hmono d hd) k)
      _ = n.divisors.card*(fouvryTau 2 n)^k:=by simp [nsmul_eq_mul]
      _ = _ := by rw [← fouvryTau_two,pow_succ,mul_comm]
theorem fouvryTau_subpower (k:ℕ) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C ∧ ∀ n:ℕ,0 < n →
      (fouvryTau k n:ℝ) ≤ C*(n:ℝ)^δ:=by
  cases k with
  | zero =>
    refine ⟨1,zero_lt_one, ?_⟩
    intro n hn
    have hτ:fouvryTau 0 n ≤ 1:=by
      rw [fouvryTau,pow_zero,ArithmeticFunction.one_apply]
      split_ifs <;> norm_num
    have hn₁:(1:ℝ) ≤ (n:ℝ):=by exact_mod_cast (show 1 ≤ n from hn)
    simpa only [one_mul] using
      (show (fouvryTau 0 n:ℝ) ≤ 1 by exact_mod_cast hτ).trans (Real.one_le_rpow hn₁ hδ.le)
  | succ k =>
    let ρ:ℝ:=δ/((k:ℝ)+1)
    have hρ:0 < ρ:=by dsimp only [ρ]; positivity
    obtain ⟨C,hC,hτ⟩:=fouvryTau_two_subpower hρ
    refine ⟨C^k,pow_pos hC _,?_⟩
    intro n hn
    have hn₁:(1:ℝ) ≤ (n:ℝ):=by exact_mod_cast (show 1 ≤ n from hn)
    have hn₀:0 ≤ (n:ℝ):=Nat.cast_nonneg _
    have hρk:ρ*(k:ℝ) ≤ δ:=by
      change (δ/((k:ℝ)+1))*(k:ℝ) ≤ δ
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (show 0 < (k:ℝ)+1 by positivity)).mpr
      nlinarith
    calc
      _ ≤ (fouvryTau 2 n:ℝ)^k:=by exact_mod_cast fouvryTau_order_succ_le_two_pow k hn.ne'
      _ ≤ (C*(n:ℝ)^ρ)^k:=pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ n hn) k
      _ = C^k*(n:ℝ)^(ρ*(k:ℝ)):=by
        rw [mul_pow,Real.rpow_mul hn₀,Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ hρk)
        (pow_nonneg hC.le _)
theorem fouvryTau_rpow_subpower (k:ℕ) {A ε:ℝ} (hA:0 < A) (hε:0 < ε) :
    ∃ C:ℝ,0 < C ∧ ∀ n:ℕ,0 < n →
      (fouvryTau k n:ℝ)^A ≤ C*(n:ℝ)^ε:=by
  obtain ⟨C,hC,hτ⟩:=fouvryTau_subpower k (div_pos hε hA)
  refine ⟨C^A,Real.rpow_pos_of_pos hC _, ?_⟩
  intro n hn
  calc
    _ ≤ (C*(n:ℝ)^(ε/A))^A :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (hτ n hn) hA.le
    _ = _ := by
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        ← Real.rpow_mul (Nat.cast_nonneg n),div_mul_cancel₀ ε hA.ne']
private theorem fixed_log_power_subpower (B:ℕ) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C ∧ ∀ {x:ℝ},1 ≤ x → (1+Real.log x)^B ≤ C*x^δ:=by
  obtain ⟨C,hC,hbound⟩:=powerSaving_absorbs_logLoss hδ 0 B
  refine ⟨C,hC,?_⟩
  intro x hx
  have hx₀:0 < x:=zero_lt_one.trans_le hx
  have hpow:x^(1-δ)*(C*x^δ) = C*x:=calc
    _ = C*(x^(1-δ)*x^δ):=by ring
    _ = _ := by rw [← Real.rpow_add hx₀,show 1-δ+δ = 1 by ring,Real.rpow_one]
  have hb:x^(1-δ)*(1+Real.log x)^B ≤ C*x:=by
    simpa only [pow_zero,div_one] using hbound hx
  exact (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hx₀ (1-δ))).mp (hb.trans_eq hpow.symm)
theorem fouvryTau_log_rpow_of_cap (k B:ℕ) {A ε K d:ℝ}
    (hA:0 < A) (hε:0 < ε) (hK:0 < K) (hd:0 ≤ d) :
    ∃ C:ℝ,0 < C ∧ ∀ {x:ℝ} (hx:1 ≤ x) {n:ℕ} (hn:0 < n)
      (hcap:(n:ℝ) ≤ K*x^d),
      (fouvryTau k n:ℝ)^A*(1+Real.log x)^B ≤ C*x^ε:=by
  let δ:=ε/(d+1)
  have hδ:0 < δ:=div_pos hε (by linarith)
  obtain ⟨C,hC,hτ⟩:=fouvryTau_rpow_subpower k hA hδ
  obtain ⟨L,hL,hlog⟩:=fixed_log_power_subpower B hδ
  refine ⟨(C*K^δ)*L,by positivity, ?_⟩
  intro x hx n hn hcap
  have hx₀:0 < x:=zero_lt_one.trans_le hx
  have hbound:(fouvryTau k n:ℝ)^A ≤ (C*K^δ)*x^(d*δ):=calc
    _ ≤ C*(n:ℝ)^δ:=hτ n hn
    _ ≤ C*(K*x^d)^δ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hcap hδ.le) hC.le
    _ = _ := by rw [Real.mul_rpow hK.le (Real.rpow_nonneg hx₀.le _), ← Real.rpow_mul hx₀.le,mul_assoc]
  have htotal:d*δ+δ = ε:=calc
    _ = δ*(d+1):=by ring
    _ = ε:=div_mul_cancel₀ _ (show d+1 ≠ 0 by linarith)
  have hln:0 ≤ (1+Real.log x)^B:=pow_nonneg (by linarith [Real.log_nonneg hx]) _
  calc
    _ ≤ ((C*K^δ)*x^(d*δ))*(L*x^δ):=mul_le_mul hbound (hlog hx) hln (by positivity)
    _ = ((C*K^δ)*L)*(x^(d*δ)*x^δ):=by ring
    _ = _ := by rw [← Real.rpow_add hx₀,htotal]
end H1Tail.TypeIII
end
end
section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace H1Transfer
private def rowSign (b:Bool):ℝ:=if b then 1 else -1
private theorem rowSign_abs (b:Bool) : |rowSign b| = 1:=by
  cases b <;> simp [rowSign]
private theorem rowSign_mul_self (b:Bool):rowSign b * rowSign b = 1:=by
  cases b <;> simp [rowSign]
private theorem rowSign_not (b:Bool):rowSign (!b) = -rowSign b:=by
  cases b <;> simp [rowSign]
private theorem sum_rowSign_mul {ι:Type*} [Fintype ι] [DecidableEq ι] (i j:ι) :
    (∑ σ:ι → Bool,rowSign (σ i) * rowSign (σ j)) =
      if i = j then (Fintype.card (ι → Bool):ℝ) else 0:=by
  by_cases h:i = j
  · subst j
    simp [rowSign_mul_self]
  · let flip (σ:ι → Bool):=Function.update σ i (!σ i)
    have hFlip:Function.Involutive flip:=by
      intro σ
      funext k
      by_cases hk:k = i
      · subst k
        simp [flip]
      · simp [flip,Function.update_of_ne hk]
    let F (σ:ι → Bool):=rowSign (σ i) * rowSign (σ j)
    have hVal (σ:ι → Bool):F (flip σ) = -F σ:=by
      simp only [F,flip,Function.update_self,Function.update_of_ne (Ne.symm h),rowSign_not,neg_mul]
    let e:(ι → Bool) ≃ (ι → Bool):=⟨flip,flip,hFlip,hFlip⟩
    have hSum:(∑ σ,F σ) = ∑ σ, -F σ :=
      Fintype.sum_equiv e F (fun σ => -F σ) (by
        intro σ
        change F σ = -F (flip σ)
        rw [hVal,neg_neg])
    rw [sum_neg_distrib] at hSum
    rw [if_neg h]
    change (∑ σ,F σ) = 0
    linarith only [hSum]
theorem signedRowSum_matching_le {α β ι:Type*} [Fintype ι] [DecidableEq ι]
    (A:Finset α) (B:Finset β) (F:α → β → ℝ) (f:α → ι) (g:β → ι)
    {K:ℝ}
    (hSigned : ∀ (u:α → ℝ) (v:β → ℝ),(∀ a ∈ A, |u a| ≤ 1) →
      (∀ b ∈ B, |v b| ≤ 1) → |∑ a ∈ A, ∑ b ∈ B,u a * v b * F a b| ≤ K)
    (u:α → ℝ) (v:β → ℝ) (hu : ∀ a ∈ A, |u a| ≤ 1) (hv : ∀ b ∈ B, |v b| ≤ 1) :
    |∑ a ∈ A, ∑ b ∈ B,if f a = g b then u a * v b * F a b else 0| ≤ K:=by
  let C:ℝ:=Fintype.card (ι → Bool)
  have hC:0 < C:=Nat.cast_pos.mpr Fintype.card_pos
  let J (σ:ι → Bool) :=
    ∑ a ∈ A, ∑ b ∈ B,(u a * rowSign (σ (f a))) * (v b * rowSign (σ (g b))) * F a b
  let D := ∑ a ∈ A, ∑ b ∈ B,if f a = g b then u a * v b * F a b else 0
  have hJ (σ:ι → Bool) : |J σ| ≤ K:=by
    apply hSigned
    · intro a ha
      rw [abs_mul,rowSign_abs,mul_one]
      exact hu a ha
    · intro b hb
      rw [abs_mul,rowSign_abs,mul_one]
      exact hv b hb
  have hD:(∑ σ,J σ) = C * D:=by
    unfold J D
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro a _
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro b _
    have hSplit (σ:ι → Bool) :
        (u a * rowSign (σ (f a))) * (v b * rowSign (σ (g b))) * F a b =
          (rowSign (σ (f a)) * rowSign (σ (g b))) * (u a * v b * F a b):=by ring
    simp_rw [hSplit]
    rw [← sum_mul,sum_rowSign_mul]
    split_ifs <;> simp [C]
  change |D| ≤ K
  apply (mul_le_mul_iff_of_pos_left hC).mp
  calc
    C * |D| = |∑ σ,J σ| := by rw [hD,abs_mul,abs_of_pos hC]
    _ ≤ ∑ σ, |J σ| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ:ι → Bool,K:=sum_le_sum fun σ _ => hJ σ
    _ = C * K:=by simp only [sum_const,nsmul_eq_mul,card_univ,C]
theorem signedRowSum_lt_le {α β:Type*}
    (A:Finset α) (B:Finset β) (F:α → β → ℝ) {K:ℝ}
    (hSigned : ∀ (u:α → ℝ) (v:β → ℝ),(∀ a ∈ A, |u a| ≤ 1) →
      (∀ b ∈ B, |v b| ≤ 1) → |∑ a ∈ A, ∑ b ∈ B,u a * v b * F a b| ≤ K)
    (d:ℕ) (f:α → ℕ) (g:β → ℕ)
    (hf : ∀ a ∈ A,f a < 2 ^ d) (hg : ∀ b ∈ B,g b < 2 ^ d)
    (u:α → ℝ) (v:β → ℝ) (hu : ∀ a ∈ A, |u a| ≤ 1) (hv : ∀ b ∈ B, |v b| ≤ 1) :
    |∑ a ∈ A, ∑ b ∈ B,if f a < g b then u a * v b * F a b else 0| ≤ (d:ℝ) * K:=by
  induction d generalizing f g with
  | zero =>
    have hZero (a:α) (ha:a ∈ A) (b:β) (hb:b ∈ B) : ¬f a < g b:=by
      have h₁:=hf a ha
      have h₂:=hg b hb
      simp only [pow_zero] at h₁ h₂
      omega
    have h:(∑ a ∈ A, ∑ b ∈ B,if f a < g b then u a * v b * F a b else 0) = 0:=by
      apply sum_eq_zero
      intro a ha
      exact sum_eq_zero fun b hb => if_neg (hZero a ha b hb)
    simp [h]
  | succ d ih =>
    let f' (a:α):=f a / 2
    let g' (b:β):=g b / 2
    have hf' (a:α) (ha:a ∈ A):f' a < 2 ^ d:=by
      have h:=hf a ha
      rw [pow_succ] at h
      change f a / 2 < _
      omega
    have hg' (b:β) (hb:b ∈ B):g' b < 2 ^ d:=by
      have h:=hg b hb
      rw [pow_succ] at h
      change g b / 2 < _
      omega
    let idx (k:ℕ):Fin (2 ^ d + 1):=⟨min k (2 ^ d),Nat.lt_succ_of_le (min_le_right ..)⟩
    let u' (a:α):=if f a % 2 = 0 then u a else 0
    let v' (b:β):=if g b % 2 = 1 then v b else 0
    have hu' (a:α) (ha:a ∈ A) : |u' a| ≤ 1:=by
      dsimp only [u']
      split_ifs <;> simp [hu a ha]
    have hv' (b:β) (hb:b ∈ B) : |v' b| ≤ 1:=by
      dsimp only [v']
      split_ifs <;> simp [hv b hb]
    have hCell (a:α) (ha:a ∈ A) (b:β) (hb:b ∈ B) :
        (if f a < g b then u a * v b * F a b else 0) =
          (if f' a < g' b then u a * v b * F a b else 0) +
            (if idx (f' a) = idx (g' b) then u' a * v' b * F a b else 0):=by
      have hEq:idx (f' a) = idx (g' b) ↔ f' a = g' b:=by
        rw [Fin.ext_iff]
        change min (f' a) (2 ^ d) = min (g' b) (2 ^ d) ↔ _
        rw [min_eq_left (hf' a ha).le,min_eq_left (hg' b hb).le]
      rw [if_congr hEq rfl rfl]
      dsimp only [f',g',u',v']
      split_ifs <;> first | omega | simp
    have hSum :
        (∑ a ∈ A, ∑ b ∈ B,if f a < g b then u a * v b * F a b else 0) =
          (∑ a ∈ A, ∑ b ∈ B,if f' a < g' b then u a * v b * F a b else 0) +
            (∑ a ∈ A, ∑ b ∈ B,
              if idx (f' a) = idx (g' b) then u' a * v' b * F a b else 0):=by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro a ha
      rw [← sum_add_distrib]
      exact sum_congr rfl fun b hb => hCell a ha b hb
    rw [hSum]
    exact (abs_add_le _ _).trans <| (add_le_add (ih f' g' hf' hg')
      (signedRowSum_matching_le A B F (idx ∘ f') (idx ∘ g') hSigned u' v' hu' hv')).trans_eq
        (by rw [Nat.cast_succ]; ring)
end H1Transfer
end
end
section
noncomputable section
open Finset Real H1AWu H1Transfer H1Head.Pascadi
open scoped Classical
namespace H1Tail
structure ChenCell where
  axis:Finset ℕ
  b:ℝ
  slot:ℕ
abbrev ChenCode:=ℕ × ℕ × ℕ × ℕ
def ChenCell.code (c:ChenCell) (p:ℕ):ChenCode :=
  (p,if c.slot = 1 then p else 1,if c.slot = 2 then p else 1,if c.slot = 3 then p else 1)
def ChenCell.valid (x η:ℝ) (c:ChenCell) :=
  ∀ p ∈ c.axis,(p:ℝ) ∈ Set.Icc (x^(c.b-η)) (x^c.b)
def chenCode:List ChenCell → List ℕ → ChenCode
  | c :: C,p :: l => c.code p * chenCode C l
  | _, _ => 1
def chenCellReps (C:List ChenCell):=primeBoxRepresentations (C.map ChenCell.axis)
def chenCellSum (C:List ChenCell) (f:ChenCode → ℝ) :=
  ∑ l ∈ chenCellReps C,f (chenCode C l)
theorem chenCellSum_nil (f:ChenCode → ℝ):chenCellSum [] f = f 1:=by
  simp [chenCellSum,chenCellReps,primeBoxRepresentations,chenCode]
theorem chenCellSum_cons (c:ChenCell) (C:List ChenCell) (f:ChenCode → ℝ) :
    chenCellSum (c::C) f = ∑ p ∈ c.axis,chenCellSum C (fun v => f (c.code p*v)):=by
  unfold chenCellSum chenCellReps
  rw [List.map_cons,sum_primeBoxRepresentations_cons]
  simp only [chenCode]
theorem chenCellSum_append (L R:List ChenCell) (f:ChenCode → ℝ) :
    chenCellSum (L++R) f = chenCellSum L (fun a => chenCellSum R (fun b => f (a*b))):=by
  induction L generalizing f with
  | nil => simp only [List.nil_append,chenCellSum_nil,one_mul]
  | cons c L ih =>
    rw [List.cons_append,chenCellSum_cons,chenCellSum_cons]
    apply sum_congr rfl
    intro p hp
    rw [ih]
    simp only [mul_assoc]
theorem chenCellSum_perm {L R:List ChenCell} (hp:L.Perm R) (f:ChenCode → ℝ) :
    chenCellSum L f = chenCellSum R f:=by
  induction hp generalizing f with
  | nil => rfl
  | cons c _ ih =>
    rw [chenCellSum_cons,chenCellSum_cons]
    exact sum_congr rfl (fun p _ => ih _)
  | swap c d T =>
    simp only [chenCellSum_cons]
    rw [sum_comm]
    exact sum_congr rfl (fun p _ => sum_congr rfl (fun q _ => by
      simp only [mul_left_comm (d.code q) (c.code p)]))
  | trans _ _ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)
theorem ChenSwitchMesh.cells {x η:ℝ} {boxes:List (Finset ℕ)} {B:List ℝ}
    (h:ChenSwitchMesh x η boxes B) :
    ∃ C:List ChenCell,C.map ChenCell.axis = boxes ∧ C.map ChenCell.b = B ∧
      ∀ c ∈ C,c.slot = 0 ∧ c.valid x η:=by
  unfold ChenSwitchMesh at h
  induction h with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | @cons R b boxes B hr _ ih =>
    obtain ⟨C,ha,hb,hc⟩:=ih
    refine ⟨⟨R,b,0⟩::C,by simp [ha],by simp [hb],?_⟩
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨rfl,hr⟩
    · exact hc c h
theorem chenCode_plain {C:List ChenCell} (hc : ∀ c ∈ C,c.slot = 0)
    {l:List ℕ} (hl:l ∈ chenCellReps C):chenCode C l = (l.prod,1,1,1):=by
  induction C generalizing l with
  | nil =>
    have he:l = []:=mem_singleton.mp hl
    subst l
    rfl
  | cons c C ih =>
    obtain ⟨⟨p,l⟩,hp,rfl⟩:=mem_image.mp hl
    have h:=ih (fun e he => hc e (List.mem_cons_of_mem _ he)) (mem_product.mp hp).2
    simp [chenCode,h,ChenCell.code,hc c (by simp),Prod.mk_mul_mk]
theorem chenCellSum_plain {C:List ChenCell} (hc : ∀ c ∈ C,c.slot = 0)
    (f:ChenCode → ℝ):chenCellSum C f = ∑ l ∈ chenCellReps C,f (l.prod,1,1,1) :=
  sum_congr rfl fun l hl => congrArg f (chenCode_plain hc hl)
def chenSwitchCells (R₁ R₂ R₃:Finset ℕ) (b₁ b₂ b₃:ℝ):List ChenCell :=
  [⟨R₁,b₁,1⟩,⟨R₂,b₂,2⟩,⟨R₃,b₃,3⟩]
theorem chenCellSum_switch (R₁ R₂ R₃:Finset ℕ) (b₁ b₂ b₃:ℝ) (f:ChenCode → ℝ) :
    chenCellSum (chenSwitchCells R₁ R₂ R₃ b₁ b₂ b₃) f =
      ∑ p ∈ R₁, ∑ q ∈ R₂, ∑ r ∈ R₃,f (p*q*r,p,q,r):=by
  simp [chenSwitchCells,chenCellSum_cons,chenCellSum_nil,ChenCell.code,Prod.mk_mul_mk,mul_assoc]
theorem chenCellSum_split {C L R:List ChenCell} (hc : ∀ c ∈ C,c.slot = 0)
    {R₁ R₂ R₃:Finset ℕ} {b₁ b₂ b₃:ℝ}
    (hp:(L++R).Perm (C++chenSwitchCells R₁ R₂ R₃ b₁ b₂ b₃)) (f:ChenCode → ℝ) :
    (∑ l ∈ chenCellReps C, ∑ p ∈ R₁, ∑ q ∈ R₂, ∑ r ∈ R₃,f (l.prod*(p*q*r),p,q,r)) =
      ∑ a ∈ chenCellReps L, ∑ b ∈ chenCellReps R,f (chenCode L a * chenCode R b):=by
  change _ = chenCellSum L (fun a => chenCellSum R (fun b => f (a*b)))
  rw [← chenCellSum_append,chenCellSum_perm hp,chenCellSum_append,chenCellSum_plain hc]
  simp only [chenCellSum_switch,Prod.mk_mul_mk,one_mul]
theorem chenCode_bounds {x η:ℝ} (hx:1 < x) {C:List ChenCell}
    (hc : ∀ c ∈ C,c.valid x η) {l:List ℕ} (hl:l ∈ chenCellReps C) :
    let a:=chenCode C l
    let b:=labelMass ChenCell.b C
    a.1 = l.prod ∧ (a.1:ℝ) ∈ Set.Icc (x^(b-(C.length:ℝ)*η)) (x^b) ∧
      0 < a.2.1 ∧ 0 < a.2.2.1 ∧ 0 < a.2.2.2:=by
  have hx₀:=zero_lt_one.trans hx
  induction C generalizing l with
  | nil =>
    have he:l = []:=mem_singleton.mp hl
    subst l
    simp [chenCode,labelMass]
  | cons c C ih =>
    obtain ⟨⟨p,l⟩,hp,rfl⟩:=mem_image.mp hl
    obtain ⟨hpC,hl⟩:=mem_product.mp hp
    obtain ⟨he,hs,h₁,h₂,h₃⟩:=ih (fun e he => hc e (List.mem_cons_of_mem _ he)) hl
    obtain ⟨hlo,hhi⟩:=hc c (by simp) p hpC
    have hp₀:=Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le hlo)
    let b:=labelMass ChenCell.b C
    change (c.code p * chenCode C l).1 = _ ∧ _
    refine ⟨show p*(chenCode C l).1 = p*l.prod by rw [he],?_,?_,?_,?_⟩
    · change ((p*(chenCode C l).1:ℕ):ℝ) ∈ Set.Icc (x^(c.b+b-((c::C).length:ℝ)*η)) (x^(c.b+b))
      rw [Nat.cast_mul,List.length_cons,Nat.cast_add,Nat.cast_one,
        show c.b+b-((C.length:ℝ)+1)*η = c.b-η+(b-(C.length:ℝ)*η) by ring,
        rpow_add hx₀,rpow_add hx₀]
      exact ⟨mul_le_mul hlo hs.1 (by positivity) (Nat.cast_nonneg _),
        mul_le_mul hhi hs.2 (Nat.cast_nonneg _) (by positivity)⟩
    · exact Nat.mul_pos (show 0 < if c.slot = 1 then p else 1 by split <;> omega) h₁
    · exact Nat.mul_pos (show 0 < if c.slot = 2 then p else 1 by split <;> omega) h₂
    · exact Nat.mul_pos (show 0 < if c.slot = 3 then p else 1 by split <;> omega) h₃
end H1Tail
end
end
section
noncomputable section
open Finset H1Transfer
open scoped Classical
namespace H1Tail
variable {α β : Type*} {A : Finset α} {B : Finset β}
def ChenNested (A:Finset α) (B:Finset β) (P:α → β → Prop):Prop :=
  ∀ a ∈ A, ∀ a' ∈ A,(∀ b ∈ B,P a b → P a' b) ∨ (∀ b ∈ B,P a' b → P a b)
def ChenSignedBound (A:Finset α) (B:Finset β) (F:α → β → ℝ) (K:ℝ):Prop :=
  ∀ (u:α → ℝ) (v:β → ℝ),(∀ a ∈ A, |u a| ≤ 1) → (∀ b ∈ B, |v b| ≤ 1) →
    |∑ a ∈ A, ∑ b ∈ B,u a*v b*F a b| ≤ K
def chenRankBits (A:Finset α):ℕ:=Nat.log 2 A.card+1
theorem ChenNested.rank {P:α → β → Prop} (h:ChenNested A B P) :
    ∃ (f:α → ℕ) (g:β → ℕ),(∀ a ∈ A,f a < 2^chenRankBits A) ∧
      (∀ b ∈ B,g b < 2^chenRankBits A) ∧ ∀ a ∈ A, ∀ b ∈ B,P a b ↔ f a < g b:=by
  let U (a:α):=A.filter fun a' => ∃ b ∈ B,P a' b ∧ ¬ P a b
  let V (b:β):=A.filter fun a => P a b
  have hA:A.card < 2^chenRankBits A:=Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨fun a => (U a).card,fun b => (V b).card,
    fun a _ => (card_filter_le _ _).trans_lt hA,fun b _ => (card_filter_le _ _).trans_lt hA,?_⟩
  intro a ha b hb
  constructor
  · intro hp
    apply card_lt_card
    refine ⟨?_,?_⟩
    · intro a' ha'
      obtain ⟨ha',b',hb',hp',hn⟩:=mem_filter.mp ha'
      refine mem_filter.mpr ⟨ha',?_⟩
      rcases h a ha a' ha' with h₁ | h₂
      · exact h₁ b hb hp
      · exact (hn (h₂ b' hb' hp')).elim
    · intro hsub
      obtain ⟨_,b',_,hp',hn⟩:=mem_filter.mp (hsub (mem_filter.mpr ⟨ha,hp⟩))
      exact hn hp'
  · intro hlt
    by_contra hn
    apply hlt.not_ge
    apply card_le_card
    intro a' ha'
    obtain ⟨ha',hp⟩:=mem_filter.mp ha'
    exact mem_filter.mpr ⟨ha',b,hb,hp,hn⟩
theorem ChenSignedBound.cut {F:α → β → ℝ} {K:ℝ} (h:ChenSignedBound A B F K)
    {P:α → β → Prop} (hp:ChenNested A B P) :
    ChenSignedBound A B (fun a b => if P a b then F a b else 0) ((chenRankBits A:ℝ)*K):=by
  obtain ⟨f,g,hf,hg,hiff⟩:=hp.rank
  intro u v hu hv
  refine le_trans (le_of_eq ?_) (signedRowSum_lt_le A B F h (chenRankBits A) f g hf hg u v hu hv)
  congr 1
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  by_cases hh:P a b
  · simp [hh,(hiff a ha b hb).mp hh]
  · simp [hh,mt (hiff a ha b hb).mpr hh]
theorem ChenSignedBound.unweighted {F:α → β → ℝ} {K:ℝ} (h:ChenSignedBound A B F K) :
    |∑ a ∈ A, ∑ b ∈ B,F a b| ≤ K:=by
  simpa only [one_mul] using h (fun _ => 1) (fun _ => 1) (by simp) (by simp)
theorem ChenSignedBound.five {F:α → β → ℝ} {K:ℝ} (h:ChenSignedBound A B F K)
    {P Q R S T:α → β → Prop} (hp:ChenNested A B P) (hq:ChenNested A B Q)
    (hr:ChenNested A B R) (hs:ChenNested A B S) (ht:ChenNested A B T) :
    |∑ a ∈ A, ∑ b ∈ B,if P a b ∧ Q a b ∧ R a b ∧ S a b ∧ T a b then F a b else 0| ≤
      (chenRankBits A:ℝ)^5*K:=by
  have hb:=(((((h.cut ht).cut hs).cut hr).cut hq).cut hp).unweighted
  simp only [ite_and] at *
  exact hb.trans_eq (by ring)
theorem chenNested_lt_mul (A:Finset α) (B:Finset β)
    (f g:α → ℕ) (u v:β → ℕ) (hg : ∀ a ∈ A,0 < g a) :
    ChenNested A B (fun a b => f a*u b < g a*v b):=by
  have hmono (a a':α) (ha:a ∈ A) (ha':a' ∈ A) (h:f a'*g a ≤ f a*g a') :
      ∀ b ∈ B,f a*u b < g a*v b → f a'*u b < g a'*v b:=by
    intro b _ hb
    apply Nat.lt_of_mul_lt_mul_left
    calc
      g a*(f a'*u b) = (f a'*g a)*u b:=by ac_rfl
      _ ≤ (f a*g a')*u b:=Nat.mul_le_mul_right _ h
      _ = g a'*(f a*u b):=by ac_rfl
      _ < g a'*(g a*v b):=Nat.mul_lt_mul_of_pos_left hb (hg _ ha')
      _ = g a*(g a'*v b):=by ac_rfl
  intro a ha a' ha'
  exact (le_total (f a'*g a) (f a*g a')).imp (hmono a a' ha ha') (hmono a' a ha' ha)
theorem chenNested_rough (A:Finset α) (B:Finset β)
    (f:α → ℕ) (u n:β → ℕ) :
    ChenNested A B (fun a b => ∀ p ∈ (n b).primeFactors,f a*u b ≤ p):=by
  intro a _ a' _
  rcases le_total (f a') (f a) with h | h
  · exact Or.inl (fun b _ hp p hq => (Nat.mul_le_mul_right (u b) h).trans (hp p hq))
  · exact Or.inr (fun b _ hp p hq => (Nat.mul_le_mul_right (u b) h).trans (hp p hq))
theorem chenNested_lower (A:Finset α) (B:Finset β) (f:α → ℕ) (g:β → ℕ) (L:ℕ) :
    ChenNested A B (fun a b => L < f a*g b):=by
  intro a _ a' _
  rcases le_total (f a) (f a') with h | h
  · exact Or.inl (fun b _ hp => hp.trans_le (Nat.mul_le_mul_right (g b) h))
  · exact Or.inr (fun b _ hp => hp.trans_le (Nat.mul_le_mul_right (g b) h))
theorem chenNested_upper (A:Finset α) (B:Finset β) (f:α → ℕ) (g:β → ℕ) (U:ℕ) :
    ChenNested A B (fun a b => f a*g b ≤ U):=by
  intro a _ a' _
  rcases le_total (f a') (f a) with h | h
  · exact Or.inl (fun b _ hp => (Nat.mul_le_mul_right (g b) h).trans hp)
  · exact Or.inr (fun b _ hp => (Nat.mul_le_mul_right (g b) h).trans hp)
end H1Tail
end
end
section
noncomputable section
open Finset Filter Real H1AWu H1Transfer H1Head.Pascadi
open scoped Classical Topology
namespace H1Tail
theorem chenCell_square {C:List ChenCell} {d:ℝ} :
    SquarePrefixes id d (C.map ChenCell.b) → SquarePrefixes ChenCell.b d C:=by
  induction C generalizing d with
  | nil => intro _; trivial
  | cons c C ih =>
    intro h
    exact ⟨h.1,ih h.2⟩
def ChenMarkedRange (x κ t:ℝ) (L:List ChenCell):Prop :=
  ∀ q:ℕ,(q:ℝ) ∈ Set.Icc (x^t) (x^(t+κ/100)) →
    ∀ l ∈ chenCellReps L,((q*l.prod:ℕ):ℝ) ∈
      Set.Icc (x^((2+t)/5-κ)) (x^(1-((2+t)/5-κ)))
theorem chenCell_split {x κ t η:ℝ} (hx:1 < x) (ht':t ≤ 2/5)
    (hκ:0 < κ) (hκ':κ ≤ 1/2000) (hη:0 ≤ η)
    (C:List ChenCell) (r₁ r₂ r₃:ChenCell)
    (hC : ∀ c ∈ C++[r₁,r₂,r₃],c.valid x η)
    (hwidth:((C.length:ℝ)+3)*η ≤ 2*κ/5)
    (hpos : ∀ c ∈ C,0 ≤ c.b) :
    let d:=(2-4*t)/3-κ
    let e:=d-labelMass ChenCell.b C
    SquarePrefixes ChenCell.b d C →
    r₁.b ≤ r₂.b → r₂.b ≤ r₃.b → e/5 ≤ r₁.b → r₃.b ≤ 4*e/9 →
    ∃ L R:List ChenCell,(L++R).Perm (C++[r₁,r₂,r₃]) ∧
      (∀ c ∈ L,c.valid x η) ∧ (∀ c ∈ R,c.valid x η) ∧
      labelMass ChenCell.b L ≤ 9*d/10 ∧ ChenMarkedRange x κ t L:=by
  intro d e hsq h₁₂ h₂₃ hlo hhi
  have hd:0 ≤ d:=by dsimp only [d]; linarith only [ht',hκ']
  obtain ⟨L,R,hperm,hL,hU⟩:=switched_ancestors_grouping ChenCell.b C
    hd hsq hpos h₁₂ h₂₃ hlo hhi
  have hvl (c:ChenCell) (h:c ∈ L):=hC c (hperm.mem_iff.mp (List.mem_append_left _ h))
  have hvr (c:ChenCell) (h:c ∈ R):=hC c (hperm.mem_iff.mp (List.mem_append_right _ h))
  have hlen:(L.length:ℝ) ≤ (C.length:ℝ)+3:=by
    have hlen:=hperm.length_eq
    simp only [List.length_append,List.length_cons,List.length_nil] at hlen
    exact_mod_cast (show L.length ≤ C.length+3 by omega)
  have hw:=(mul_le_mul_of_nonneg_right hlen hη).trans hwidth
  refine ⟨L,R,hperm,hvl,hvr,hU,?_⟩
  intro q hq l hl
  have hx₀:=zero_lt_one.trans hx
  obtain ⟨he,hs,_⟩:=chenCode_bounds hx hvl hl
  rw [Nat.cast_mul,← he]
  dsimp only [d] at hL hU
  constructor
  · refine le_trans ?_ (mul_le_mul hq.1 hs.1 (by positivity) (Nat.cast_nonneg _))
    rw [← rpow_add hx₀]
    exact rpow_le_rpow_of_exponent_le hx.le (by linarith only [hw,hL])
  · refine (mul_le_mul hq.2 hs.2 (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← rpow_add hx₀]
    exact rpow_le_rpow_of_exponent_le hx.le (by linarith only [hU,hκ])
theorem eventually_chenMarkedRange_li {κ:ℝ} (hκ:0 < κ) (hκ':κ ≤ 1/2000) :
    ∀ᶠ x:ℝ in atTop, ∀ {t:ℝ},1/3 ≤ t →
      ∀ {L:List ChenCell},ChenMarkedRange x κ t L →
      ∀ {q:ℕ},(q:ℝ) ∈ Set.Icc (x^t) (x^(t+κ/100)) →
      ∀ {l:List ℕ},l ∈ chenCellReps L →
      ∀ {n:ℕ},(((q*l.prod)*n:ℕ):ℝ) ∈ Set.Ioc (switchShellLower x) (switchShellUpper x) →
      ∀ {N:ℝ},N ≤ min ((q*l.prod:ℕ):ℝ) (n:ℝ) → min ((q*l.prod:ℕ):ℝ) (n:ℝ) ≤ 2*N →
      ChenLiDyad x κ t N:=by
  filter_upwards [eventually_ge_atTop (2:ℝ),(tendsto_rpow_atTop hκ).eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (show 0 < κ/10000 by positivity)).eventually_ge_atTop (3:ℝ)]
    with x hx₂ hTwo hThree
  intro t ht L hL q hq l hl n hprod N hN hN' ell hell hell' v s₀ r₀
  have hx:1 < x:=by linarith only [hx₂]
  have hx₀:=zero_lt_one.trans hx
  let a:=(2+t)/5-κ
  let m:=((q*l.prod:ℕ):ℝ)
  have hm:m ∈ Set.Icc (x^a) (x^(1-a)):=hL q hq l hl
  have hm₀:=(rpow_pos_of_pos hx₀ a).trans_le hm.1
  have hmn:x ≤ m*n ∧ m*n ≤ 3*x:=by
    rw [Nat.cast_mul] at hprod
    have hu:=hprod.2.trans (switchShellUpper_le hx₀.le)
    have hl':=hprod.1
    unfold switchShellLower at hl'
    dsimp only [m]
    constructor <;> linarith only [hl',Nat.lt_floor_add_one x,hu,hx₂]
  have hn:x^a ≤ (n:ℝ):=by
    apply (mul_le_mul_iff_of_pos_left hm₀).mp
    calc
      _ ≤ x^(1-a)*x^a:=mul_le_mul_of_nonneg_right hm.2 (by positivity)
      _ = x:=by rw [← rpow_add hx₀,sub_add_cancel,rpow_one]
      _ ≤ _ := hmn.1
  have hmin:x^a ≤ min m (n:ℝ):=le_min hm.1 hn
  have hN₀:0 < N:=by
    have h:=(rpow_pos_of_pos hx₀ a).trans_le (hmin.trans hN')
    linarith only [h]
  have hv:x^v = N:=by
    dsimp only [v]
    rw [rpow_def_of_pos hx₀,mul_comm (log x),div_mul_cancel₀ _ (log_pos hx).ne',exp_log hN₀]
  have hlo:(2+t)/5-2*κ ≤ v:=by
    have h:=(rpow_le_rpow_left_iff hx).mp (calc
      x^a ≤ 2*N:=hmin.trans hN'
      _ ≤ x^κ*x^v:=by rw [hv]; exact mul_le_mul_of_nonneg_right hTwo hN₀.le
      _ = x^(κ+v):=(rpow_add hx₀ _ _).symm)
    dsimp only [a] at h
    linarith only [h]
  have hhi:v ≤ 1/2+κ/10000:=by
    have h:=(rpow_le_rpow_left_iff hx).mp (calc
      x^(v+v) = N*N:=by rw [rpow_add hx₀,hv]
      _ ≤ m*n:=mul_le_mul (hN.trans (min_le_left _ _)) (hN.trans (min_le_right _ _)) hN₀.le hm₀.le
      _ ≤ 3*x:=hmn.2
      _ ≤ x^(κ/10000)*x:=mul_le_mul_of_nonneg_right hThree hx₀.le
      _ = x^(1+κ/10000):=by rw [rpow_add hx₀,rpow_one,mul_comm])
    linarith only [h,hκ]
  exact ⟨hv,hlo,hhi,switched_li_exponents_adaptive (κ:=2*κ) (by positivity)
    (by linarith only [hκ']) ht hlo (by linarith only [hhi]) hell (by linarith only [hell',ht])⟩
end H1Tail
end
end
section
noncomputable section
open Finset Real H1AWu H1Transfer H1Head.Pascadi
open scoped Classical
namespace H1Tail
abbrev ChenSide:=List ℕ × ℕ
def chenSide (C:List ChenCell) (Q:Finset ℕ):Finset ChenSide:=chenCellReps C ×ˢ Q
def chenSideValue (C:List ChenCell) (a:ChenSide):ℕ:=(chenCode C a.1).1*a.2
def chenCrossTerm (x:ℝ) (F:ℕ → ℝ) (q n:ℕ) (v:ChenCode) :=
  if v.2.1 < v.2.2.1 ∧ v.2.2.1 < v.2.2.2 ∧ (∀ p ∈ n.primeFactors,v.2.2.1 ≤ p) ∧
      ⌊x⌋₊+2 < v.1*q*n ∧ v.1*q*n ≤ ⌊2*x⌋₊+2 then F (v.1*q*n) else 0
def chenOrderedCell (boxes:List (Finset ℕ)) (R₁ R₂ R₃ Q N:Finset ℕ)
    (x:ℝ) (F:ℕ → ℝ):ℝ :=
  ∑ l ∈ primeBoxRepresentations boxes, ∑ p ∈ R₁, ∑ q ∈ R₂, ∑ r ∈ R₃,
    ∑ m ∈ Q, ∑ n ∈ N,chenCrossTerm x F m n (l.prod*(p*q*r),p,q,r)
theorem chenOrderedCell_split {C L R:List ChenCell} (hc : ∀ c ∈ C,c.slot = 0)
    {R₁ R₂ R₃:Finset ℕ} {b₁ b₂ b₃:ℝ}
    (hp:(L++R).Perm (C++chenSwitchCells R₁ R₂ R₃ b₁ b₂ b₃))
    (Q N:Finset ℕ) (x:ℝ) (F:ℕ → ℝ) :
    chenOrderedCell (C.map ChenCell.axis) R₁ R₂ R₃ Q N x F =
      ∑ a ∈ chenSide L Q, ∑ b ∈ chenSide R N,
        chenCrossTerm x F a.2 b.2 (chenCode L a.1*chenCode R b.1):=by
  refine (chenCellSum_split hc hp (fun v => ∑ q ∈ Q, ∑ n ∈ N,chenCrossTerm x F q n v)).trans ?_
  simp only [chenSide,sum_product]
  exact sum_congr rfl (fun l hl => sum_comm)
theorem chenCard_le {A:Finset ℕ} {Y:ℝ} (hY:0 ≤ Y)
    (h : ∀ p ∈ A,0 < p ∧ (p:ℝ) ≤ Y):(A.card:ℝ) ≤ Y:=by
  have hsub:A ⊆ Icc 1 ⌊Y⌋₊ := fun p hp => mem_Icc.mpr ⟨(h p hp).1,Nat.le_floor (h p hp).2⟩
  have hle:=card_le_card hsub
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hle
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hY)
theorem chenCellReps_card {x η:ℝ} (hx:1 < x) {C:List ChenCell}
    (hc : ∀ c ∈ C,c.valid x η) :
    ((chenCellReps C).card:ℝ) ≤ x^(labelMass ChenCell.b C):=by
  have hx₀:=zero_lt_one.trans hx
  induction C with
  | nil => simp [chenCellReps,primeBoxRepresentations,labelMass]
  | cons c C ih =>
    have hc' (p:ℕ) (hp:p ∈ c.axis):0 < p ∧ (p:ℝ) ≤ x^c.b :=
      ⟨Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le (hc c (by simp) p hp).1),
        (hc c (by simp) p hp).2⟩
    have hle:(chenCellReps (c::C)).card ≤ (c.axis ×ˢ chenCellReps C).card:=card_image_le
    rw [card_product] at hle
    refine (Nat.cast_le.mpr hle).trans ?_
    rw [Nat.cast_mul,show labelMass ChenCell.b (c::C) = c.b+labelMass ChenCell.b C from rfl,
      rpow_add hx₀]
    exact mul_le_mul (chenCard_le (by positivity) hc') (ih (fun c' h => hc c' (List.mem_cons_of_mem _ h)))
      (Nat.cast_nonneg _) (by positivity)
theorem chenMarkedRange_card {x κ t η:ℝ} (hx:1 < x) {L:List ChenCell} {Q:Finset ℕ}
    (hl : ∀ c ∈ L,c.valid x η) (hκ:0 < κ) (ht:1/3 ≤ t)
    (hm:labelMass ChenCell.b L ≤ 9*((2-4*t)/3-κ)/10)
    (hQ : ∀ q ∈ Q,(q:ℝ) ∈ Set.Icc (x^t) (x^(t+κ/100))) :
    ((chenSide L Q).card:ℝ) ≤ x:=by
  have hx₀:=zero_lt_one.trans hx
  have hq:(Q.card:ℝ) ≤ x^(t+κ/100):=chenCard_le (by positivity)
    (fun q h => ⟨Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le (hQ q h).1),(hQ q h).2⟩)
  rw [chenSide,card_product,Nat.cast_mul]
  refine (mul_le_mul (chenCellReps_card hx hl) hq (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [← rpow_add hx₀]
  exact (rpow_le_rpow_of_exponent_le hx.le
    (show labelMass ChenCell.b L+(t+κ/100) ≤ 1 by linarith only [hm,hκ,ht])).trans_eq (rpow_one _)
end H1Tail
end
end
section
noncomputable section
open Finset Real H1AWu H1Transfer H1Head.Pascadi H1ShellCounts TwinH2
open scoped Classical
namespace H1Tail
def chenSwitchKernel (L ε v:ℝ) (τ:List ℕ) (n:ℕ):ℝ :=
  ∑ d ∈ switchedSupportedModuli L v,switchedSieveWeight L ε v τ d *
    ((if n % d = 2 % d then 1 else 0) -
      (if n.Coprime d then 1 else 0)/(d.totient:ℝ))
theorem chenSwitchRows_eq_ordered (Q:Finset ℕ) (boxes:List (Finset ℕ))
    (x w z:ℝ) (F:ℕ → ℝ) :
    let R:=switchingPrimes w z
    (∑ a ∈ chenSwitchRows Q boxes x w z,F (shellProductValue markedSwitchLongValue a)) =
      chenOrderedCell boxes R R R Q (Icc 1 (⌊2*x⌋₊+2)) x F:=by
  intro R
  unfold chenSwitchRows productShell markedSwitchLong chenOrderedCell
  rw [sum_filter,sum_product,sum_product]
  apply sum_congr rfl
  intro l hl
  unfold switchLongFactors
  simp only [sum_filter,sum_product]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro r hr
  rw [sum_comm (s:=Q)]
  apply sum_congr rfl
  intro n hn
  rw [ite_sum_zero]
  apply sum_congr rfl
  intro m hm
  have hprod:shellProductValue markedSwitchLongValue ((l,p,q,r,n),m) =
      l.prod*(p*q*r)*m*n:=by
    simp only [shellProductValue,markedSwitchLongValue,switchLongFactorValue]
    ac_rfl
  have hmem {a:ℕ}:(a:ℝ) ∈ Set.Ioc (switchShellLower x) (switchShellUpper x) ↔
      ⌊x⌋₊+2 < a ∧ a ≤ ⌊2*x⌋₊+2:=by
    rw [← switchedShift_mem_Ioc_iff,mem_Ioc]
    omega
  simp only [hprod,hmem,switchLongFactorCondition,chenCrossTerm,← ite_and,and_assoc]
theorem chenOrderedCell_mesh (boxes:List (Finset ℕ)) (Q N:Finset ℕ)
    (x:ℝ) (F:ℕ → ℝ) {cut:ℕ → ℝ} (hcut:Monotone cut) (k:ℕ) :
    let R:=switchingPrimes (cut 0) (cut k)
    let U:=fun i => switchingPrimes (cut i) (cut (i+1))
    chenOrderedCell boxes R R R Q N x F =
      ∑ i ∈ range k, ∑ j ∈ range k, ∑ l ∈ range k,chenOrderedCell boxes (U i) (U j) (U l) Q N x F:=by
  intro R U
  let G (a:List ℕ) (p q r:ℕ) :=
    ∑ m ∈ Q, ∑ n ∈ N,chenCrossTerm x F m n (a.prod*(p*q*r),p,q,r)
  let A:=primeBoxRepresentations boxes
  have hm (f:ℕ → ℝ):(∑ p ∈ R,f p) = ∑ i ∈ range k, ∑ p ∈ U i,f p :=
    switchingPrimes_sum_mesh f hcut k
  change (∑ a ∈ A, ∑ p ∈ R, ∑ q ∈ R, ∑ r ∈ R,G a p q r) =
    ∑ i ∈ range k, ∑ j ∈ range k, ∑ l ∈ range k,
      ∑ a ∈ A, ∑ p ∈ U i, ∑ q ∈ U j, ∑ r ∈ U l,G a p q r
  simp only [hm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp_rw [sum_comm (s:=U i) (t:=range k)]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  simp_rw [sum_comm (s:=U j) (t:=range k),sum_comm (s:=U i) (t:=range k)]
  rw [sum_comm]
end H1Tail
end
end
section
noncomputable section
open Finset Real Filter H1AWu H1Transfer TwinH2.PrimeConditions
open scoped Classical Topology
namespace H1Tail
section
theorem eventually_chen_prime_SW (evidenceBV : FixedFee.Facts) (A B:ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ x:ℝ in atTop, ∀ a b:ℝ,x^(1/3:ℝ) ≤ a → a ≤ b → b ≤ 2*a →
      ∀ d q:ℕ,0 < d → (d:ℝ) ≤ x → 0 < q → (q:ℝ) ≤ (log x)^B →
      ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 →
      ‖∑ p ∈ (shortPrimeInterval a b).filter (fun p => p.Coprime d),χ (p:ZMod q)‖ ≤
        C*a/(log x)^A:=by
  obtain ⟨C,hC,K,hsw⟩:=eventually_shortPrime_character_masked (evidenceBV := evidenceBV)
    (by norm_num:0 < (1/6:ℝ)) (Nat.cast_nonneg A) (Nat.cast_nonneg B)
  have hpow : ∀ᶠ x:ℝ in atTop,(log x)^A ≤ x^(1/3:ℝ):=by
    have h:=(isLittleO_log_rpow_rpow_atTop (A:ℝ) (by norm_num:(0:ℝ) < 1/3)).bound
      (by norm_num:(0:ℝ) < 1)
    filter_upwards [h,eventually_ge_atTop (1:ℝ)] with x h hx
    simpa only [norm_eq_abs,rpow_natCast,one_mul,abs_of_nonneg (pow_nonneg (log_nonneg hx) A),
      abs_of_nonneg (rpow_nonneg (zero_le_one.trans hx) _)] using h
  refine ⟨C+K,by positivity,?_⟩
  filter_upwards [(tendsto_pow_atTop (by decide:2 ≠ 0)).eventually hsw,hpow,
    eventually_gt_atTop (1:ℝ)] with x hx hpow hx'
  intro a b ha hab hb d q hd hd' hq hq' χ hχ
  have hx₀:=zero_lt_one.trans hx'
  have hlog:=log_pos hx'
  have hlog':log x ≤ log (x^2):=log_le_log hx₀ (le_self_pow₀ hx'.le (by decide))
  have ha₀:0 < a:=(rpow_pos_of_pos hx₀ _).trans_le ha
  have hT:(x^2)^(1/6:ℝ) ≤ a:=by
    rw [← rpow_natCast x 2,← rpow_mul hx₀.le]
    norm_num
    exact ha
  have hdX:(d:ℝ) ≤ (x^2)^(1/2:ℝ):=by rwa [← sqrt_eq_rpow,sqrt_sq hx₀.le]
  have hqX:(q:ℝ) ≤ log (x^2)^(B:ℝ):=by
    rw [rpow_natCast]
    exact hq'.trans (pow_le_pow_left₀ hlog.le hlog' B)
  have hh:=hx a a b hT le_rfl hab hb d q hd hdX hq hqX χ hχ
  rw [rpow_natCast] at hh
  refine hh.trans ?_
  rw [add_mul,add_div]
  exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hlog.le hlog' A)) ((le_div_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (hpow.trans ha) (Nat.cast_nonneg K)))
end
def chenPrimeSlice (x:ℝ) (m:ℕ) (Q:Finset ℕ) :=
  Q.filter (fun p => ((m*p:ℕ):ℝ) ∈ Set.Ioc (switchShellLower x) (switchShellUpper x))
theorem chenPrimeSlice_interval {x a b:ℝ} (hx:4 ≤ x) (ha:x^(1/3:ℝ) ≤ a) (hab:a ≤ b)
    {m:ℕ} (hm:0 < m) (hne:(chenPrimeSlice x m (shortPrimeInterval a b)).Nonempty) :
    ∃ A B:ℝ,x^(1/3:ℝ) ≤ A ∧ A ≤ B ∧ B ≤ 2*A ∧ A ≤ 3*x/m ∧
      chenPrimeSlice x m (shortPrimeInterval a b) = shortPrimeInterval A B:=by
  let A:=max a (switchShellLower x/m)
  let B:=min b (switchShellUpper x/m)
  have hm':0 < (m:ℝ):=Nat.cast_pos.mpr hm
  have hx₀:0 < x:=by linarith only [hx]
  have ha₀:0 < a:=(rpow_pos_of_pos hx₀ _).trans_le ha
  have hA:a ≤ A:=le_max_left ..
  have hmem (p:ℕ):p ∈ chenPrimeSlice x m (shortPrimeInterval a b) ↔
      p.Prime ∧ A < (p:ℝ) ∧ (p:ℝ) ≤ B:=by
    rw [chenPrimeSlice,mem_filter,mem_shortPrimeInterval ha₀.le hab,Set.mem_Ioc,Nat.cast_mul,
      mul_comm (m:ℝ)]
    simp only [A,B,max_lt_iff,le_min_iff,div_lt_iff₀ hm',le_div_iff₀ hm']
    tauto
  obtain ⟨p,hp⟩:=hne
  have hAB:=((hmem p).mp hp).2.1.le.trans ((hmem p).mp hp).2.2
  have hBA:switchShellUpper x ≤ 2*switchShellLower x:=by
    have h:=switchShellUpper_le hx₀.le
    unfold switchShellLower
    linarith only [h,Nat.lt_floor_add_one x]
  have hB:B ≤ switchShellUpper x/m:=min_le_right ..
  refine ⟨A,B,ha.trans hA,hAB,?_,?_,?_⟩
  · refine hB.trans ((div_le_div_of_nonneg_right hBA hm'.le).trans ?_)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)
  · exact (hAB.trans hB).trans (div_le_div_of_nonneg_right
      ((switchShellUpper_le hx₀.le).trans (by linarith only [hx])) hm'.le)
  · ext p
    exact (hmem p).trans (mem_shortPrimeInterval (ha₀.le.trans hA) hAB p).symm
section
theorem eventually_chen_prime_slice_SW (evidenceBV : FixedFee.Facts) (A B:ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ x:ℝ in atTop, ∀ a b:ℝ,x^(1/3:ℝ) ≤ a → a ≤ b →
      ∀ m d q:ℕ,0 < m → 0 < d → (d:ℝ) ≤ x → 0 < q → (q:ℝ) ≤ (log x)^B →
      ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 →
      ‖∑ p ∈ chenPrimeSlice x m (shortPrimeInterval a b),
        if (m*p).Coprime d then χ ((m*p:ℕ):ZMod q) else 0‖ ≤
        (C*x/(log x)^A)*(1/(m:ℝ)):=by
  obtain ⟨C,hC,hsw⟩:=eventually_chen_prime_SW (evidenceBV := evidenceBV) A B
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [hsw,eventually_ge_atTop (4:ℝ)] with x hsw hx
  intro a b ha hab m d q hm hd hd' hq hq' χ hχ
  have hx':1 < x:=by linarith only [hx]
  have hlog:=log_pos hx'
  have hnn:0 ≤ (3*C*x/(log x)^A)*(1/(m:ℝ)):=by positivity
  by_cases hmd:m.Coprime d
  swap
  · simpa [Nat.coprime_mul_iff_left,hmd] using hnn
  by_cases hne:(chenPrimeSlice x m (shortPrimeInterval a b)).Nonempty
  swap
  · rwa [not_nonempty_iff_eq_empty.mp hne,sum_empty,norm_zero]
  obtain ⟨l,r,hl,hlr,hr,hlup,he⟩:=chenPrimeSlice_interval hx ha hab hm hne
  rw [he]
  have hs:=hsw l r hl hlr hr d q hd hd' hq hq' χ hχ
  have heq:(∑ p ∈ shortPrimeInterval l r,
      if (m*p).Coprime d then χ ((m*p:ℕ):ZMod q) else 0) =
      χ (m:ZMod q)*∑ p ∈ (shortPrimeInterval l r).filter (fun p => p.Coprime d),χ (p:ZMod q):=by
    rw [mul_sum,sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hp:p.Coprime d
    · rw [if_pos (Nat.coprime_mul_iff_left.mpr ⟨hmd,hp⟩),if_pos hp,Nat.cast_mul,map_mul]
    · rw [if_neg (fun h => hp (Nat.coprime_mul_iff_left.mp h).2),if_neg hp]
  rw [heq,norm_mul]
  refine ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans hs).trans ?_
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlup hC.le) (by positivity)).trans_eq
    (by ring)
end
end H1Tail
end
end
section
noncomputable section
open Finset Real Filter H1AWu H1Transfer TwinH2.PrimeConditions TwinH2.CommonModulusLS
open scoped Classical Topology
namespace H1Tail
theorem chenSwitchRows_sum {M:Type*} [AddCommMonoid M] (Q:Finset ℕ)
    (boxes:List (Finset ℕ)) (x w z:ℝ) (F:ℕ → M) :
    (∑ a ∈ chenSwitchRows Q boxes x w z,F (shellProductValue markedSwitchLongValue a)) =
      ∑ t ∈ markedSwitchLong boxes x w z, ∑ p ∈ chenPrimeSlice x (markedSwitchLongValue t) Q,
        F (markedSwitchLongValue t*p):=by
  unfold chenSwitchRows productShell chenPrimeSlice
  rw [sum_filter,sum_product]
  exact sum_congr rfl fun t _ => by rw [sum_filter]; rfl
theorem chenLong_mass {x u w z:ℝ} {D:ℕ} (hx:4 ≤ x) (hu:0 < u) (hD:2 < u*(D:ℝ))
    {boxes:List (Finset ℕ)} (hb : ∀ R ∈ boxes, ∀ p ∈ R,p.Prime ∧ x^u ≤ (p:ℝ)) (hw:x^u ≤ w)
    (Q:Finset ℕ) :
    let A:=(markedSwitchLong boxes x w z).filter
      (fun t => (chenPrimeSlice x (markedSwitchLongValue t) Q).Nonempty)
    (∑ t ∈ A,1/(markedSwitchLongValue t:ℝ)) ≤ (D:ℝ)^(boxes.length+3)*(1+log (4*x)):=by
  intro A
  have hx₀:0 < x:=by linarith only [hx]
  have hn (t:MarkedSwitchLong) (ht:t ∈ A):markedSwitchLongValue t ∈ Icc 1 ⌊4*x⌋₊ := by
    obtain ⟨_,p,hp⟩:=mem_filter.mp ht
    have h:=(mem_filter.mp hp).2
    have hpos:=Nat.cast_pos.mp ((switchShellLower_nonneg x).trans_lt h.1)
    refine mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right hpos,Nat.le_floor ?_⟩
    have h':(markedSwitchLongValue t:ℝ) ≤ ((markedSwitchLongValue t*p:ℕ):ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd hpos (dvd_mul_right _ _))
    exact h'.trans (h.2.trans ((switchShellUpper_le hx₀.le).trans (by linarith only [hx])))
  have hf (n:ℕ) (hn:n ∈ Icc 1 ⌊4*x⌋₊) :
      ((A.filter (fun t => markedSwitchLongValue t = n)).card:ℝ) ≤ (D:ℝ)^(boxes.length+3):=by
    have hn':=(Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity:0 ≤ 4*x))
    have hle:=(card_le_card (filter_subset_filter (fun t => markedSwitchLongValue t = n)
      (show A ⊆ markedSwitchLong boxes x w z from filter_subset _ _))).trans
      (markedSwitchLong_fibre_card_le boxes x w z hx hu hD hn' hb hw)
    exact_mod_cast hle
  have hfloor:(1:ℝ) ≤ (⌊4*x⌋₊:ℝ):=by
    exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ 4*x by push_cast; linarith only [hx]))
  have hlog:=log_le_log (zero_lt_one.trans_le hfloor) (Nat.floor_le (by positivity:0 ≤ 4*x))
  rw [← sum_fiberwise_of_maps_to hn (fun t => 1/(markedSwitchLongValue t:ℝ))]
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊4*x⌋₊,(D:ℝ)^(boxes.length+3)*(1/(n:ℝ)):=by
      apply sum_le_sum
      intro n hn
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hf n hn) (by positivity:0 ≤ 1/(n:ℝ)))
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((common_harmonic_sum_le _).trans
        (add_le_add le_rfl hlog)) (by positivity)
def chenMaskedCharacter (d:ℕ) {q:ℕ} (χ:DirichletCharacter ℂ q) (n:ℕ):ℂ :=
  if n.Coprime d then χ (n:ZMod q) else 0
section
theorem eventually_chen_character (evidenceBV : FixedFee.Facts) (A B:ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ x:ℝ in atTop, ∀ {u w z a b:ℝ} {D:ℕ},0 < u → 2 < u*(D:ℝ) →
      ∀ {boxes:List (Finset ℕ)},(∀ R ∈ boxes, ∀ p ∈ R,p.Prime ∧ x^u ≤ (p:ℝ)) → x^u ≤ w →
      x^(1/3:ℝ) ≤ a → a ≤ b → ∀ d q:ℕ,0 < d → (d:ℝ) ≤ x → 0 < q → (q:ℝ) ≤ (log x)^B →
      ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 →
      ‖∑ t ∈ chenSwitchRows (shortPrimeInterval a b) boxes x w z,
        chenMaskedCharacter d χ (shellProductValue markedSwitchLongValue t)‖ ≤
          C*(D:ℝ)^(boxes.length+3)*x/(log x)^A:=by
  obtain ⟨C,hC,hsw⟩:=eventually_chen_prime_slice_SW (evidenceBV := evidenceBV) (A+1) B
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [hsw,eventually_ge_atTop (4:ℝ),tendsto_log_atTop.eventually_ge_atTop 1]
    with x hs hx hlog
  intro u w z a b D hu hD boxes hb hw ha hab d q hd hd' hq hq' χ hχ
  let Q:=shortPrimeInterval a b
  let V:=markedSwitchLong boxes x w z
  let U:=V.filter (fun t => (chenPrimeSlice x (markedSwitchLongValue t) Q).Nonempty)
  let f:=fun t => ∑ p ∈ chenPrimeSlice x (markedSwitchLongValue t) Q,
    chenMaskedCharacter d χ (markedSwitchLongValue t*p)
  have ha':0 < x:=by linarith only [hx]
  have hl:=zero_lt_one.trans_le hlog
  have hsum:(∑ t ∈ V,f t) = ∑ t ∈ U,f t:=by
    symm
    apply sum_subset (filter_subset _ _)
    intro t ht hn
    have h : ¬ (chenPrimeSlice x (markedSwitchLongValue t) Q).Nonempty :=
      fun h => hn (mem_filter.mpr ⟨ht,h⟩)
    simp only [f,not_nonempty_iff_eq_empty.mp h,sum_empty]
  have hpoint (t:MarkedSwitchLong) (ht:t ∈ U) :
      ‖f t‖ ≤ (C*x/(log x)^(A+1))*(1/(markedSwitchLongValue t:ℝ)):=by
    obtain ⟨_,p,hp⟩:=mem_filter.mp ht
    have hpos:=Nat.cast_pos.mp ((switchShellLower_nonneg x).trans_lt (mem_filter.mp hp).2.1)
    exact hs a b ha hab _ d q (Nat.pos_of_mul_pos_right hpos) hd hd' hq hq' χ hχ
  have hm:(∑ t ∈ U,1/(markedSwitchLongValue t:ℝ)) ≤ (D:ℝ)^(boxes.length+3)*(3*log x):=by
    refine (chenLong_mass (z:=z) hx hu hD hb hw Q).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [log_mul (by norm_num) ha'.ne']
    linarith only [hlog,log_le_log (by norm_num:(0:ℝ) < 4) hx]
  rw [chenSwitchRows_sum Q boxes x w z (chenMaskedCharacter d χ)]
  change ‖∑ t ∈ V,f t‖ ≤ _
  rw [hsum]
  refine (norm_sum_le _ _).trans ((sum_le_sum hpoint).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hm (by positivity:0 ≤ C*x/(log x)^(A+1))).trans_eq ?_
  rw [pow_succ]
  field_simp
end
end H1Tail
end
end
section
noncomputable section
open Finset Real Filter H1AWu H1Transfer TwinH2.PrimeConditions TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology ComplexConjugate
namespace H1Tail
def chenPrimitiveTerm (d:ℕ) {q:ℕ} (χ:DirichletCharacter ℂ q) (n:ℕ):ℝ :=
  (conj (χ (2:ZMod q))*chenMaskedCharacter d χ n).re
def chenSmallPart (d:ℕ) (H:ℝ) (n:ℕ):ℝ :=
  ∑ q ∈ d.divisors,if (q:ℝ) ≤ H then
    ∑ χ ∈ (primitiveCharacters q).erase 1,chenPrimitiveTerm d χ n else 0
def chenSwitchSmall (L ε v H:ℝ) (τ:List ℕ) (n:ℕ):ℝ :=
  ∑ d ∈ switchedSupportedModuli L v,
    switchedSieveWeight L ε v τ d*(1/(d.totient:ℝ))*chenSmallPart d H n
def chenSwitchHigh (L ε v H:ℝ) (τ:List ℕ) (n:ℕ):ℝ :=
  chenSwitchKernel L ε v τ n-chenSwitchSmall L ε v H τ n


def weightedKernel (L v:ℝ) (W:ArithmeticFunction ℝ) (n:ℕ):ℝ :=
  ∑ d ∈ switchedSupportedModuli L v,W d*
    ((if n % d = 2 % d then 1 else 0)-
      (if n.Coprime d then 1 else 0)/(d.totient:ℝ))

def weightedSmall (L v H:ℝ) (W:ArithmeticFunction ℝ) (n:ℕ):ℝ :=
  ∑ d ∈ switchedSupportedModuli L v,W d*(1/(d.totient:ℝ))*chenSmallPart d H n

def weightedBox (Q:Finset ℕ) (boxes:List (Finset ℕ))
    (L v x w z:ℝ) (W:ArithmeticFunction ℝ):ℝ :=
  ∑ a ∈ chenSwitchRows Q boxes x w z,
    weightedKernel L v W (shellProductValue markedSwitchLongValue a)

theorem chenSmallPart_le {α:Type*} (Z:Finset α) (f:α → ℕ) (d:ℕ)
    {H M:ℝ} (hH:0 ≤ H) (hM:0 ≤ M)
    (hsw : ∀ q:ℕ,0 < q → (q:ℝ) ≤ H → ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 →
      ‖∑ a ∈ Z,chenMaskedCharacter d χ (f a)‖ ≤ M) :
    |∑ a ∈ Z,chenSmallPart d H (f a)| ≤ H^2*M:=by
  let T (q:ℕ) (χ:DirichletCharacter ℂ q) := ∑ a ∈ Z,chenPrimitiveTerm d χ (f a)
  let E (q:ℕ) := ∑ χ ∈ (primitiveCharacters q).erase 1, |T q χ|
  have hE (q:ℕ):0 ≤ E q:=sum_nonneg (fun χ h => abs_nonneg _)
  have hb (q:ℕ) (hq:0 < q) (h:(q:ℝ) ≤ H):E q ≤ (q:ℝ)*M:=by
    have hi (χ:DirichletCharacter ℂ q) (hχ:χ ∈ (primitiveCharacters q).erase 1) : |T q χ| ≤ M:=by
      unfold T chenPrimitiveTerm
      rw [← Complex.re_sum,← mul_sum]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul,Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
        (hsw q hq h χ (mem_erase.mp hχ).1)
    have hc:(((primitiveCharacters q).erase 1).card:ℝ) ≤ q:=by
      have hnat := (@BombieriVinogradov.DirichletCharacter.card_primitive_nonprincipal_le_totient
        q ⟨hq.ne'⟩).trans (Nat.totient_le q)
      have herase (d₁ d₂ : DecidableEq (DirichletCharacter ℂ q)) :
          @Finset.erase _ d₁ (primitiveCharacters q) 1 =
            @Finset.erase _ d₂ (primitiveCharacters q) 1 :=
        congrArg (fun d => @Finset.erase _ d (primitiveCharacters q) 1)
          (Subsingleton.elim d₁ d₂)
      have hcard : ((primitiveCharacters q).erase 1).card ≤ q :=
        (le_of_eq (congrArg (fun A : Finset (DirichletCharacter ℂ q) => A.card)
          (herase _ _))).trans hnat
      exact_mod_cast hcard
    refine (sum_le_sum hi).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc hM
  unfold chenSmallPart
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (common_low_divisor_sum_le d hH hM E hE hb))
  apply sum_le_sum
  intro q hq
  by_cases hh:(q:ℝ) ≤ H
  · simp only [commonLowEnergy,if_pos hh]
    rw [sum_comm]
    exact abs_sum_le_sum_abs _ _
  · simp [commonLowEnergy,hh]
theorem chenSupported_totient_le {x L v:ℝ} (hx:1 ≤ log x) (hx':1 ≤ x) (hL:L ≤ x) :
    (∑ d ∈ switchedSupportedModuli L v,1/(d.totient:ℝ)) ≤ 4*(log x)^2:=by
  have hfx:1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx')
  have hf:(1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hfx
  have hsub:switchedSupportedModuli L v ⊆ Icc 1 ⌊x⌋₊ := by
    intro d hd
    obtain ⟨hpos,hle⟩:=mem_Icc.mp (mem_filter.mp (switchedSupportedModuli_subset L v hd)).1
    exact mem_Icc.mpr ⟨hpos,hle.trans (Nat.floor_mono hL)⟩
  have hh:=log_le_log (zero_lt_one.trans_le hf) (Nat.floor_le (zero_le_one.trans hx'))
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    ((common_inv_totient_sum_le _ hfx).trans ?_)
  have hle:1+log (⌊x⌋₊:ℝ) ≤ 2*log x:=by linarith only [hh,hx]
  exact (pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg hf)) hle 2).trans_eq (by ring)
theorem weightedSmall_le {α:Type*} (Z:Finset α) (f:α → ℕ)
    {x L v H M:ℝ} {W:ArithmeticFunction ℝ} (hx:1 ≤ log x) (hx':1 ≤ x) (hL:L ≤ x)
    (hW:BoundedOne W) (hH:0 ≤ H) (hM:0 ≤ M)
    (hsw : ∀ d q:ℕ,0 < d → (d:ℝ) ≤ x → 0 < q → (q:ℝ) ≤ H →
      ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 → ‖∑ a ∈ Z,chenMaskedCharacter d χ (f a)‖ ≤ M) :
    |∑ a ∈ Z,weightedSmall L v H W (f a)| ≤ 4*(log x)^2*(H^2*M):=by
  unfold weightedSmall
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (chenSupported_totient_le (v:=v) hx hx' hL) (by positivity:0 ≤ H^2*M)))
  rw [sum_mul]
  apply sum_le_sum
  intro d hd
  have hd₀:=(mem_Icc.mp (mem_filter.mp (switchedSupportedModuli_subset L v hd)).1).1
  have hd':=(mem_filter.mp hd).2.trans hL
  rw [← mul_sum,abs_mul,abs_mul,abs_of_nonneg (by positivity:0 ≤ 1/(d.totient:ℝ))]
  exact mul_le_mul (mul_le_of_le_one_left (by positivity) (hW d))
    (chenSmallPart_le Z f d hH hM (fun q => hsw d q hd₀ hd')) (abs_nonneg _) (by positivity)
section
theorem eventually_weightedSmall (evidenceBV : FixedFee.Facts) (A B:ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ x:ℝ in atTop, ∀ {u w z a b:ℝ} {D:ℕ},0 < u → 2 < u*(D:ℝ) →
      ∀ {boxes:List (Finset ℕ)},(∀ R ∈ boxes, ∀ p ∈ R,p.Prime ∧ x^u ≤ (p:ℝ)) → x^u ≤ w →
      x^(1/3:ℝ) ≤ a → a ≤ b → ∀ {L v:ℝ} {W:ArithmeticFunction ℝ},L ≤ x →
      BoundedOne W →
      |∑ t ∈ chenSwitchRows (shortPrimeInterval a b) boxes x w z,
        weightedSmall L v ((log x)^B) W (shellProductValue markedSwitchLongValue t)| ≤
          C*(D:ℝ)^(boxes.length+3)*x/(log x)^A:=by
  obtain ⟨C,hC,hsw⟩:=eventually_chen_character (evidenceBV := evidenceBV) (A+B*2+2) B
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [hsw,eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1]
    with x hs hx hlog
  intro u w z a b D hu hD boxes hb hw ha hab L v W hL hW
  have hl:=zero_lt_one.trans_le hlog
  have h:=weightedSmall_le (v := v) (chenSwitchRows (shortPrimeInterval a b) boxes x w z)
    (shellProductValue markedSwitchLongValue) hlog hx hL hW
    (by positivity:0 ≤ (log x)^B)
    (by positivity:0 ≤ C*(D:ℝ)^(boxes.length+3)*x/(log x)^(A+B*2+2))
    (hs hu hD hb hw ha hab)
  refine h.trans_eq ?_
  rw [pow_add (log x) (A+B*2) 2,pow_add (log x) A (B*2),pow_mul (log x) B 2]
  field_simp
end
end H1Tail
end
end
section
noncomputable section
open Finset H1AWu H1Transfer TwinH2.Linnik BombieriVinogradov.LargeSieve
open scoped Classical ComplexConjugate
namespace H1Tail
theorem chenPrimitiveTerm_lift {d:ℕ} (hd:Nat.Coprime 2 d)
    (χ:DirichletCharacter ℂ d) (n:ℕ) :
    chenPrimitiveTerm d χ.primitiveCharacter n =
      (conj (χ ((2:ℕ):ZMod d))*χ (n:ZMod d)).re:=by
  have he (k:ℕ):χ (k:ZMod d) = chenMaskedCharacter d χ.primitiveCharacter k:=by
    exact (congrArg (fun ψ:DirichletCharacter ℂ d => ψ (k:ZMod d))
      χ.changeLevel_primitiveCharacter).symm.trans
        (changeLevel_nat_full_mask χ.conductor_dvd_level χ.primitiveCharacter k)
  rw [he 2,he n,chenPrimitiveTerm]
  simp only [chenMaskedCharacter,if_pos hd,Nat.cast_ofNat]
theorem chenPrimitiveTerm_sum {d:ℕ} (hd₀:0 < d) (hd:Nat.Coprime 2 d) (n:ℕ) :
    (∑ q ∈ d.divisors, ∑ χ ∈ (primitiveCharacters q).erase 1,chenPrimitiveTerm d χ n) =
      (d.totient:ℝ)*(if n % d = 2 % d then 1 else 0)-(if n.Coprime d then 1 else 0):=by
  let:NeZero d:=⟨hd₀.ne'⟩
  let U:=(univ:Finset (DirichletCharacter ℂ d)).erase 1
  have hid:(∑ χ ∈ U,(conj (χ ((2:ℕ):ZMod d))*χ (n:ZMod d)).re) =
      ∑ q ∈ d.divisors, ∑ χ ∈ (primitiveCharacters q).erase 1,chenPrimitiveTerm d χ n:=by
    refine Eq.trans ?_ (BombieriVinogradov.DirichletCharacter.sum_nonprincipal_eq_sum_primitive_conductors
      (N:=d) (fun _ χ => chenPrimitiveTerm d χ n))
    refine sum_congr ?_ (fun χ hχ => (chenPrimitiveTerm_lift hd χ n).symm)
    ext χ
    simp only [U,mem_erase,mem_univ]
  have hu:=(ZMod.isUnit_iff_coprime 2 d).mpr hd
  have hconj (χ:DirichletCharacter ℂ d):conj (χ ((2:ℕ):ZMod d)) =
      χ (((2:ℕ):ZMod d)⁻¹):=by
    exact star_character_apply_unit χ (ZMod.unitOfCoprime 2 hd)
  have hone:(1:DirichletCharacter ℂ d) (((2:ℕ):ZMod d)⁻¹) = 1:=by
    change (1:DirichletCharacter ℂ d) (((ZMod.unitOfCoprime 2 hd):ZMod d)⁻¹) = 1
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply_coe _
  have he:=sum_erase_add (s:=(univ:Finset (DirichletCharacter ℂ d)))
    (f:=fun χ => χ (((2:ℕ):ZMod d)⁻¹)*χ (n:ZMod d)) (mem_univ (1:DirichletCharacter ℂ d))
  rw [DirichletCharacter.sum_char_inv_mul_char_eq (R:=ℂ) hu,hone,one_mul,
    BombieriVinogradov.DirichletCharacter.principal_natCast_eq_indicator] at he
  have heq:((2:ℕ):ZMod d) = (n:ZMod d) ↔ n % d = 2 % d :=
    eq_comm.trans (ZMod.natCast_eq_natCast_iff' n 2 d)
  rw [← hid,← Complex.re_sum]
  simp_rw [hconj]
  rw [← eq_sub_iff_add_eq] at he
  unfold U
  rw [he]
  simp only [heq,Complex.sub_re,apply_ite Complex.re,Complex.natCast_re,Complex.one_re,Complex.zero_re]
  split_ifs <;> ring
def chenLargePart (d:ℕ) (H:ℝ) (n:ℕ):ℝ :=
  ∑ q ∈ d.divisors,if H < (q:ℝ) then
    ∑ χ ∈ (primitiveCharacters q).erase 1,chenPrimitiveTerm d χ n else 0
theorem chenLargePart_eq {d:ℕ} (hd₀:0 < d) (hd:Nat.Coprime 2 d) (H:ℝ) (n:ℕ) :
    (1/(d.totient:ℝ))*chenLargePart d H n =
      ((if n % d = 2 % d then 1 else 0) - (if n.Coprime d then 1 else 0)/(d.totient:ℝ)) -
        (1/(d.totient:ℝ))*chenSmallPart d H n:=by
  have hφ:(d.totient:ℝ) ≠ 0:=(Nat.cast_pos.mpr (Nat.totient_pos.mpr hd₀)).ne'
  have h:chenLargePart d H n+chenSmallPart d H n =
      (d.totient:ℝ)*(if n % d = 2 % d then 1 else 0)-(if n.Coprime d then 1 else 0):=by
    rw [← chenPrimitiveTerm_sum hd₀ hd,chenLargePart,chenSmallPart,← sum_add_distrib]
    apply sum_congr rfl
    intro q hq
    rcases le_or_gt (q:ℝ) H with h | h
    · rw [if_neg h.not_gt,if_pos h,zero_add]
    · rw [if_pos h,if_neg h.not_ge,add_zero]
  rw [eq_sub_iff_add_eq,← mul_add,h]
  field_simp


def weightedHigh (L v H:ℝ) (W:ArithmeticFunction ℝ) (n:ℕ):ℝ :=
  ∑ d ∈ switchedSupportedModuli L v,W d*(1/(d.totient:ℝ))*chenLargePart d H n

theorem weightedKernel_split (L v H:ℝ) (W:ArithmeticFunction ℝ) (n:ℕ) :
    weightedKernel L v W n = weightedSmall L v H W n+weightedHigh L v H W n:=by
  rw [weightedKernel,weightedSmall,weightedHigh,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hd',hc⟩:=mem_filter.mp (switchedSupportedModuli_subset L v hd)
  rw [mul_assoc (W d) _ (chenLargePart d H n),chenLargePart_eq (mem_Icc.mp hd').1 hc]
  ring
end H1Tail
end
end
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.CharacterBilinear TwinH2.Linnik
open BombieriVinogradov.LargeSieve BombieriVinogradov.VaughanMeanValue
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical ComplexConjugate
namespace H1Tail
def chenBil (A B:Finset ℕ) (u v:ℕ → ℝ) (F:ℕ → ℝ):ℝ :=
  ∑ m ∈ A, ∑ n ∈ B,u m*v n*F (m*n)
def chenExtend (A:Finset ℕ) (u:ℕ → ℝ) (n:ℕ):ℂ :=
  if n ∈ A then u n else 0
theorem chenExtend_norm {A:Finset ℕ} {u:ℕ → ℝ} (hu : ∀ m ∈ A, |u m| ≤ 1) (m:ℕ) :
    ‖chenExtend A u m‖ ≤ 1:=by
  by_cases hm:m ∈ A
  · simpa [chenExtend,hm] using hu m hm
  · simp [chenExtend,hm]
variable {A B : Finset ℕ} {M N : ℕ} (u v : ℕ → ℝ)
theorem chenBil_sum {ι:Type*} (S:Finset ι) (F:ι → ℕ → ℝ) :
    chenBil A B u v (fun n => ∑ i ∈ S,F i n) = ∑ i ∈ S,chenBil A B u v (F i):=by
  unfold chenBil
  simp_rw [mul_sum]
  rw [sum_comm (s:=S)]
  exact sum_congr rfl (fun m _ => sum_comm)
theorem chenBil_mul (c:ℝ) (F:ℕ → ℝ) :
    chenBil A B u v (fun n => c*F n) = c*chenBil A B u v F:=by
  simp only [chenBil,mul_sum]
  exact sum_congr rfl (fun m _ => sum_congr rfl (fun n _ => by ring))
theorem chenBil_primitive (hA:A ⊆ Icc 1 M) (hB:B ⊆ Icc 1 N)
    {d q:ℕ} (hd:0 < d) (hq:q ∣ d) (χ:DirichletCharacter ℂ q) :
    |chenBil A B u v (chenPrimitiveTerm d χ)| ≤
    ‖bilinearCharacterProduct (coprimeMask (chenExtend A u) (d/q))
      (coprimeMask (chenExtend B v) (d/q)) M N q χ‖ := by
  rw [← bilinear_changeLevel_mask_of_dvd _ _ M N hq hd]
  let z:=bilinearCharacterProduct (chenExtend A u) (chenExtend B v) M N d
    (DirichletCharacter.changeLevel hq χ)
  have heq:chenBil A B u v (chenPrimitiveTerm d χ) = (conj (χ (2:ZMod q))*z).re:=by
    unfold chenBil z
    rw [bilinear_eq_double,mul_sum,Complex.re_sum]
    rw [← sum_subset hA (f:=fun m => (conj (χ (2:ZMod q))*
      (∑ n ∈ Icc 1 N,chenExtend A u m*chenExtend B v n*
       DirichletCharacter.changeLevel hq χ ((m*n:ℕ):ZMod d))).re)
        (fun m _ hm => by simp [chenExtend,hm])]
    apply sum_congr rfl
    intro m hm
    rw [mul_sum,Complex.re_sum]
    symm
    refine (sum_subset hB ?_).symm.trans ?_
    · intro n _ hn
      simp [chenExtend,hn]
    apply sum_congr rfl
    intro n hn
    rw [show DirichletCharacter.changeLevel hq χ ((m*n:ℕ):ZMod d) =
        chenMaskedCharacter d χ (m*n) from changeLevel_nat_full_mask hq χ (m*n)]
    simp only [chenExtend,if_pos hm,if_pos hn,chenPrimitiveTerm,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [heq]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
def chenBandNorm (a b:ℕ → ℂ) (M N R Q q k:ℕ):ℝ :=
  if q ∈ Ioc R Q then primitiveMaskedNorm a b M N q k else 0
theorem chenBandNorm_nonneg (a b:ℕ → ℂ) (M N R Q q k:ℕ) :
    0 ≤ chenBandNorm a b M N R Q q k:=by
  unfold chenBandNorm
  split
  · exact primitiveMaskedNorm_nonneg ..
  · exact le_rfl
theorem chenBil_band (hA:A ⊆ Icc 1 M) (hB:B ⊆ Icc 1 N)
    {d:ℕ} (hd:0 < d) {H U:ℝ} (hH:0 ≤ H) (hHU:H ≤ U) :
    |chenBil A B u v (fun n => chenLargePart d H n-chenLargePart d U n)| ≤
    ∑ q ∈ d.divisors,chenBandNorm (chenExtend A u) (chenExtend B v) M N ⌊H⌋₊ ⌊U⌋₊ q (d/q):=by
  simp only [chenLargePart,← sum_sub_distrib]
  rw [chenBil_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro q hq
  have hmem:q ∈ Ioc ⌊H⌋₊ ⌊U⌋₊ ↔ H < (q:ℝ) ∧ (q:ℝ) ≤ U:=by
    rw [mem_Ioc,Nat.floor_lt hH,Nat.le_floor_iff (hH.trans hHU)]
  rw [chenBandNorm]
  by_cases hq₀:H < (q:ℝ)
  · by_cases hq₁:U < (q:ℝ)
    · have he:=mt hmem.mp (fun h => hq₁.not_ge h.2)
      simp [he,hq₀,hq₁,chenBil]
    · have he:=hmem.mpr ⟨hq₀,le_of_not_gt hq₁⟩
      simp only [if_pos he,if_pos hq₀,if_neg hq₁,sub_zero]
      rw [chenBil_sum]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun χ _ =>
        chenBil_primitive u v hA hB hd (Nat.dvd_of_mem_divisors hq) χ)
  · have hq₁ : ¬ U < (q:ℝ):=fun h => hq₀ (hHU.trans_lt h)
    have he:=mt hmem.mp (fun h => hq₀ h.1)
    simp [he,hq₀,hq₁,chenBil]
end H1Tail
end
end
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.CharacterBilinear
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace H1Tail
def chenBandMass (a b:ℕ → ℂ) (M N R Q d:ℕ):ℝ :=
  (1/(d.totient:ℝ)) * ∑ q ∈ d.divisors,chenBandNorm a b M N R Q q (d/q)
theorem chenBandMass_nonneg (a b:ℕ → ℂ) (M N R Q d:ℕ) :
    0 ≤ chenBandMass a b M N R Q d :=
  mul_nonneg (by positivity) (sum_nonneg (fun _ _ => chenBandNorm_nonneg ..))
theorem chenBandMass_le (a b:ℕ → ℂ) (M N R Q X:ℕ) (hR:1 ≤ R) (hRQ:R ≤ Q) :
    (∑ d ∈ Icc 1 X,chenBandMass a b M N R Q d) ≤
      (1 + Real.log X)^2 * tailMajorant a b M N R Q:=by
  let h (d q:ℕ):=(1/(d.totient:ℝ))*chenBandNorm a b M N R Q q (d/q)
  let g (q k:ℕ):=(1/(q.totient:ℝ))*(1/(k.totient:ℝ))*chenBandNorm a b M N R Q q k
  have hsum:(∑ d ∈ Icc 1 X,chenBandMass a b M N R Q d) ≤
      ∑ q ∈ Icc 1 X, ∑ k ∈ Icc 1 X,g q k:=by
    simp only [chenBandMass,mul_sum]
    apply BombieriVinogradov.sum_divisors_le_sum_product X h g
    · intro d q hd hq
      have hmem:d ∈ Icc 1 X:=hd
      have hd₀:0 < d:=(mem_Icc.mp hmem).1
      have hdvd:=Nat.dvd_of_mem_divisors hq
      have hq₀:=Nat.pos_of_dvd_of_pos hdvd hd₀
      have hk₀:=Nat.div_pos (Nat.le_of_dvd hd₀ hdvd) hq₀
      have hw:=inv_totient_product_le q (d/q) hq₀ hk₀
      rw [Nat.mul_div_cancel' hdvd] at hw
      exact mul_le_mul_of_nonneg_right hw (chenBandNorm_nonneg ..)
    · intro q k _ _
      exact mul_nonneg (by positivity) (chenBandNorm_nonneg ..)
  have hlog:0 ≤ log (Q:ℝ):=log_nonneg (by exact_mod_cast hR.trans hRQ)
  have htail:0 ≤ tailMajorant a b M N R Q:=by
    unfold tailMajorant
    exact mul_nonneg (energyScale_nonneg ..) (by positivity)
  refine hsum.trans ?_
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (BombieriVinogradov.sum_one_div_totient_le_one_add_log_sq X) htail)
  rw [sum_mul]
  apply sum_le_sum
  intro k hk
  have heq:(∑ q ∈ Icc 1 X,g q k) =
      (1/(k.totient:ℝ)) * ∑ q ∈ (Icc 1 X).filter (fun q => q ∈ Ioc R Q),
        (1/(q.totient:ℝ))*primitiveMaskedNorm a b M N q k:=by
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro q _
    unfold g chenBandNorm
    split_ifs <;> ring
  rw [heq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (primitive_masked_tail a b M N k R Q hR hRQ)
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ => mul_nonneg (by positivity) (primitiveMaskedNorm_nonneg ..))
end H1Tail
end
end
section
noncomputable section
open Finset Real Filter H1AWu H1Transfer TwinH2.CharacterBilinear
open MathlibNt.SieveTheory.LiLiuPrereqWF
open BombieriVinogradov.LargeSieve BombieriVinogradov.VaughanMeanValue
open scoped Classical Topology
namespace H1Tail
private theorem chenMedium_algebra {s t Y l H R Q J:ℝ}
    (hs:0 ≤ s) (ht:0 ≤ t) (_hY:0 ≤ Y) (hl:1 ≤ l)
    (hH:0 < H) (hR:0 < R) (hRH:H ≤ 2*R) (hQ:Q*H ≤ Y)
    (hJ:J ≤ l) (hm:H*l ≤ s) (hn:H*l ≤ t) (hp:s*t ≤ 4*Y) :
    (2*(s*t)/R+(s+t)*(2+J)+2*Q)*H ≤ 42*Y:=by
  have h₁:2*(s*t)/R*H ≤ 4*(s*t):=by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hR).mpr (by linarith only [mul_le_mul_of_nonneg_left hRH (mul_nonneg hs ht)])
  have h₂:(s+t)*(2+J)*H ≤ 6*(s*t):=by
    calc
      _ ≤ (s+t)*(3*l)*H:=by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hJ,hl]) (add_nonneg hs ht)) hH.le
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hm ht,mul_le_mul_of_nonneg_left hn hs]
  linarith only [h₁,h₂,hQ,hp]
theorem chenMedium_tail {a b:ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    {M N:ℕ} {x H:ℝ} (hx:1 ≤ x) (hl:1 ≤ log x)
    (hH:1 ≤ H) (hU:H ≤ sqrt x/H)
    (hm:(H*log x)^2 ≤ M) (hn:(H*log x)^2 ≤ N) (hp:(M:ℝ)*N ≤ 12*x) :
    tailMajorant a b M N ⌊H⌋₊ ⌊sqrt x/H⌋₊ ≤ 6048*x/H:=by
  let R:=⌊H⌋₊
  let Q:=⌊sqrt x/H⌋₊
  have hx₀:0 < x:=zero_lt_one.trans_le hx
  have hH₀:=zero_lt_one.trans_le hH
  have hR₁:1 ≤ R:=Nat.le_floor (by exact_mod_cast hH)
  have hR:(1:ℝ) ≤ R:=by exact_mod_cast hR₁
  have hQ:(1:ℝ) ≤ Q:=hR.trans (Nat.cast_le.mpr (Nat.floor_mono hU))
  have hq:=Nat.floor_le ((zero_le_one.trans hH).trans hU)
  have hq':(Q:ℝ) ≤ x:=hq.trans ((div_le_self (sqrt_nonneg _) hH).trans (sqrt_le_iff.mpr ⟨hx₀.le,by nlinarith only [hx]⟩))
  have hlog:=log_le_log (zero_lt_one.trans_le hQ) hq'
  have hlog':=log_nonneg hQ
  have hs:=sqrt_nonneg (M:ℝ)
  have ht:=sqrt_nonneg (N:ℝ)
  have hP:sqrt (M:ℝ)*sqrt (N:ℝ) ≤ 4*sqrt x:=by
    rw [← sqrt_mul (Nat.cast_nonneg _)]
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt hx₀.le]
    linarith only [hp,hx₀]
  have he:energyScale a b M N ≤ 144*sqrt x:=by
    have hm':=sqrt_le_sqrt (show positiveCoefficientMass a M ≤ (M:ℝ) by
      simpa using positive_mass_le a M 1 ha)
    have hn':=sqrt_le_sqrt (show positiveCoefficientMass b N ≤ (N:ℝ) by
      simpa using positive_mass_le b N 1 hb)
    unfold energyScale
    rw [mul_assoc]
    calc
      _ ≤ 36*(sqrt (M:ℝ)*sqrt (N:ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hm' hn' (sqrt_nonneg _) hs) (by norm_num)
      _ ≤ _ := by linarith only [hP]
  have ht':=chenMedium_algebra hs ht (sqrt_nonneg _) hl hH₀ (zero_lt_one.trans_le hR)
    (by linarith only [Nat.lt_floor_add_one H,show (1:ℝ) ≤ ⌊H⌋₊ from hR]:H ≤ 2*(R:ℝ))
    ((le_div_iff₀ hH₀).mp hq) hlog (le_sqrt_of_sq_le hm) (le_sqrt_of_sq_le hn) hP
  apply (le_div_iff₀ hH₀).mpr
  unfold tailMajorant
  rw [mul_assoc]
  calc
    _ ≤ energyScale a b M N * (42*sqrt x):=mul_le_mul_of_nonneg_left ht' (energyScale_nonneg ..)
    _ ≤ 144*sqrt x * (42*sqrt x):=mul_le_mul_of_nonneg_right he (by positivity)
    _ = 6048*x:=by nlinarith only [sq_sqrt hx₀.le]
theorem chenMedium_dyad {x t κ:ℝ} (hx:1 ≤ x) (ht:1/3 ≤ t) (hκ:κ ≤ 1/2000)
    {i j:ℕ} (h:ChenLiDyad x κ t ((2:ℝ)^(min i j))) :
    x^(2/5:ℝ) ≤ 2*(2:ℝ)^i ∧ x^(2/5:ℝ) ≤ 2*(2:ℝ)^j:=by
  obtain ⟨he,hl,_⟩:=h 0 le_rfl (by linarith only [hκ])
  have hmin:x^(2/5:ℝ) ≤ (2:ℝ)^min i j :=
    (rpow_le_rpow_of_exponent_le hx (by linarith only [ht,hκ,hl])).trans_eq he
  have hpow (k:ℕ) (hk:min i j ≤ k):x^(2/5:ℝ) ≤ 2*(2:ℝ)^k :=
    hmin.trans ((pow_le_pow_right₀ (by norm_num:(1:ℝ) ≤ 2) hk).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num)))
  exact ⟨hpow _ (min_le_left ..),hpow _ (min_le_right ..)⟩
theorem chenMedium_log (B:ℕ) : ∀ᶠ x:ℝ in atTop,
    let H:=(log x)^B
    H ≤ sqrt x/H ∧ (H*log x)^2 ≤ x^(2/5:ℝ):=by
  have h:=(isLittleO_log_rpow_rpow_atTop (((B+1)*2:ℕ):ℝ) (by norm_num:(0:ℝ) < 2/5)).bound
    (by norm_num:(0:ℝ) < 1)
  filter_upwards [h,eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1] with x hp hx hl
  have h₀:=zero_lt_one.trans_le hl
  have hh:((log x)^B*log x)^2 ≤ x^(2/5:ℝ):=by
    rw [← pow_succ,← pow_mul]
    simpa only [norm_eq_abs,rpow_natCast,one_mul,abs_of_nonneg (pow_nonneg h₀.le _),
      abs_of_nonneg (rpow_nonneg (zero_le_one.trans hx) _)] using hp
  refine ⟨(le_div_iff₀ (pow_pos h₀ _)).mpr ?_,hh⟩
  rw [← sq,Real.sqrt_eq_rpow]
  exact (pow_le_pow_left₀ (pow_nonneg h₀.le _) (le_mul_of_one_le_right (by positivity) hl) 2).trans
    (hh.trans (rpow_le_rpow_of_exponent_le hx (by norm_num)))
end H1Tail
end
end
section
noncomputable section
open Finset Real H1AWu H1Transfer H1Head.Pascadi
open scoped Classical
namespace H1Tail
def chenEdge (a b:ℝ) (k i:ℕ):=a+(b-a)*i/k
def chenBand (x:ℝ) (c:ℕ → ℝ) (i:ℕ):=switchingPrimes (x^(c i)) (x^(c (i+1)))
theorem chenEdge_mesh {a b η:ℝ} {k:ℕ} (ha:0 ≤ a) (hab:a ≤ b) (hb:b ≤ 1)
    (hk:0 < k) (hη:1 ≤ (k:ℝ)*η) :
    let c:=chenEdge a b k
    c 0 = a ∧ c k = b ∧ Monotone c ∧ ∀ i,c (i+1)-η ≤ c i:=by
  intro c
  have hk':0 < (k:ℝ):=Nat.cast_pos.mpr hk
  refine ⟨by simp [c,chenEdge],?_,?_,?_⟩
  · dsimp only [c,chenEdge]
    rw [mul_div_cancel_right₀ _ hk'.ne']
    ring
  · intro i j hij
    exact add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (sub_nonneg.mpr hab)) hk'.le) _
  · intro i
    have hw:(b-a)/(k:ℝ) ≤ η:=(div_le_iff₀ hk').mpr (by linarith only [hη,hb,ha])
    dsimp only [c,chenEdge]
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_div]
    linarith only [hw]
theorem chenBand_valid {x η:ℝ} (hx:1 < x) {c:ℕ → ℝ} (hc : ∀ i,c (i+1)-η ≤ c i)
    (i slot:ℕ):ChenCell.valid x η ⟨chenBand x c i,c (i+1),slot⟩:=by
  intro p hp
  obtain ⟨_,_,hlo,hhi⟩:=mem_switchingPrimes.mp hp
  exact ⟨(rpow_le_rpow_of_exponent_le hx.le (hc i)).trans hlo,hhi.le⟩
theorem chenBand_order {x:ℝ} (hx:1 < x) {c:ℕ → ℝ} (hc:Monotone c)
    {p q i j:ℕ} (hp:p ∈ chenBand x c i) (hq:q ∈ chenBand x c j) (hpq:p < q):i ≤ j:=by
  by_contra! h
  have hh:=((mem_switchingPrimes.mp hq).2.2.2.trans_le
    (rpow_le_rpow_of_exponent_le hx.le (hc (show j+1 ≤ i from h)))).trans_le
    (mem_switchingPrimes.mp hp).2.2.1
  exact (Nat.cast_lt.mpr hpq:(p:ℝ) < q).asymm hh
theorem chenBand_cell_zero {x:ℝ} (hx:1 < x) {c:ℕ → ℝ} (hc:Monotone c)
    (boxes:List (Finset ℕ)) (Q N:Finset ℕ) (F:ℕ → ℝ) {i j l:ℕ}
    (h : ¬ (i ≤ j ∧ j ≤ l)) :
    chenOrderedCell boxes (chenBand x c i) (chenBand x c j) (chenBand x c l) Q N x F = 0:=by
  unfold chenOrderedCell
  refine sum_eq_zero (fun a ha => sum_eq_zero (fun p hp => sum_eq_zero (fun q hq =>
    sum_eq_zero (fun r hr => sum_eq_zero (fun m hm => sum_eq_zero (fun n hn => ?_))))))
  apply if_neg
  intro hg
  exact h ⟨chenBand_order hx hc hp hq hg.1,chenBand_order hx hc hq hr hg.2.1⟩
theorem chenBand_sum_le {x:ℝ} (hx:1 < x) {c:ℕ → ℝ} (hc:Monotone c)
    (boxes:List (Finset ℕ)) (Q N:Finset ℕ) (F:ℕ → ℝ) {k:ℕ}
    {K:ℝ} (hK:0 ≤ K)
    (hcell : ∀ i j l:ℕ,i ≤ j → j ≤ l → l < k →
      |chenOrderedCell boxes (chenBand x c i) (chenBand x c j) (chenBand x c l) Q N x F| ≤ K) :
    let R:=switchingPrimes (x^(c 0)) (x^(c k))
    |chenOrderedCell boxes R R R Q N x F| ≤ (k:ℝ)^3*K:=by
  intro R
  have hcut:Monotone (fun i => x^(c i)):=fun _ _ hij => rpow_le_rpow_of_exponent_le hx.le (hc hij)
  rw [chenOrderedCell_mesh boxes Q N x F hcut k]
  have hsum {f:ℕ → ℝ} {M:ℝ} (h : ∀ i ∈ range k, |f i| ≤ M) :
      |∑ i ∈ range k,f i| ≤ (k:ℝ)*M:=by
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq
      (by rw [sum_const,card_range,nsmul_eq_mul]))
  rw [show (k:ℝ)^3*K = k*(k*(k*K)) by ring]
  refine hsum (fun i _ => hsum (fun j _ => hsum (fun l hl => ?_)))
  by_cases h:i ≤ j ∧ j ≤ l
  · exact hcell i j l h.1 h.2 (mem_range.mp hl)
  · change |chenOrderedCell boxes (chenBand x c i) (chenBand x c j) (chenBand x c l) Q N x F| ≤ K
    rw [chenBand_cell_zero hx hc boxes Q N F h,abs_zero]
    exact hK
theorem chenBand_split {x κ t η s S:ℝ} (hx:1 < x) (ht:1/3 ≤ t) (ht':t ≤ 2/5)
    (hκ:0 < κ) (hκ':κ ≤ 1/2000) (hη:0 ≤ η)
    (hs:9/4 ≤ s) (hsS:s ≤ S) (hS':S ≤ 5)
    {C:List ChenCell} (hC : ∀ c ∈ C,c.valid x η) (hpos : ∀ c ∈ C,0 ≤ c.b)
    (hwidth:((C.length:ℝ)+3)*η ≤ 2*κ/5) {k:ℕ} (hk:0 < k) (hkη:1 ≤ (k:ℝ)*η) :
    let d:=(2-4*t)/3-κ
    let e:=d-labelMass ChenCell.b C
    let c:=chenEdge (e/S) (e/s) k
    SquarePrefixes ChenCell.b d C →
    c 0 = e/S ∧ c k = e/s ∧ Monotone c ∧
      ∀ i j l:ℕ,i ≤ j → j ≤ l → l < k →
      ∃ L R:List ChenCell,
        (L++R).Perm (C++chenSwitchCells (chenBand x c i) (chenBand x c j)
          (chenBand x c l) (c (i+1)) (c (j+1)) (c (l+1))) ∧
        (∀ a ∈ L,a.valid x η) ∧ (∀ a ∈ R,a.valid x η) ∧
        labelMass ChenCell.b L ≤ 9*d/10 ∧ ChenMarkedRange x κ t L:=by
  intro d e c hsq
  have hs₀:0 < s:=by linarith only [hs]
  have hS₀:=hs₀.trans_le hsS
  have hel:=(switched_ancestor_residual_sizes ChenCell.b C ht'
    (hκ'.trans (by norm_num)) hS₀ hS' hsq).1
  have he:0 ≤ e:=(by positivity:0 ≤ 13/(100*(2:ℝ)^C.length)).trans hel
  have hsum:0 ≤ labelMass ChenCell.b C:=List.sum_nonneg
    (fun a ha => by obtain ⟨p,hp,rfl⟩:=List.mem_map.mp ha; exact hpos p hp)
  have hbu:e/s ≤ 1:=(div_le_iff₀ hs₀).mpr (by dsimp only [e,d]; linarith only [hs,hκ,ht,hsum])
  obtain ⟨hzero,hend,hmono,hstep⟩:=chenEdge_mesh (div_nonneg he hS₀.le)
    (div_le_div_of_nonneg_left he hs₀ hsS) hbu hk hkη
  refine ⟨hzero,hend,hmono,?_⟩
  intro i j l hij hjl hl
  refine chenCell_split hx ht' hκ hκ' hη C
    ⟨chenBand x c i,c (i+1),1⟩ ⟨chenBand x c j,c (j+1),2⟩ ⟨chenBand x c l,c (l+1),3⟩
    ?_ hwidth hpos hsq (hmono (Nat.succ_le_succ hij)) (hmono (Nat.succ_le_succ hjl)) ?_ ?_
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hC a h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl <;> exact chenBand_valid hx hstep _ _
  · exact (div_le_div_of_nonneg_left he hS₀ hS').trans (hzero.symm.le.trans (hmono (Nat.zero_le _)))
  · exact (hmono (show l+1 ≤ k from hl)).trans (hend.le.trans
      ((div_le_div_of_nonneg_left he (by norm_num) hs).trans_eq (by ring)))
end H1Tail
end
end
section
noncomputable section
open Finset Real H1AWu H1Transfer
open scoped Classical
namespace H1Tail
variable {α β : Type*}
def chenDyad (A:Finset α) (f:α → ℕ) (i:ℕ):=A.filter fun a => Nat.log 2 (f a) = i
def chenTouches (x:ℝ) (A:Finset α) (B:Finset β) (f:α → ℕ) (g:β → ℕ):Prop :=
  ∃ a ∈ A, ∃ b ∈ B,⌊x⌋₊+2 < f a*g b ∧ f a*g b ≤ ⌊2*x⌋₊+2
def chenSwitchBits (x:ℝ):=Nat.log 2 (⌊2*x⌋₊+2)+1
theorem chenDyad_sum_le (A:Finset α) (f:α → ℕ) (F:α → ℝ) {M:ℕ} {K:ℝ}
    (hzero : ∀ a ∈ A,M < f a → F a = 0)
    (hb : ∀ i ∈ range (Nat.log 2 M+1), |∑ a ∈ chenDyad A f i,F a| ≤ K) :
    |∑ a ∈ A,F a| ≤ ((Nat.log 2 M+1:ℕ):ℝ)*K:=by
  let S:=A.filter (fun a => f a ≤ M)
  let I:=range (Nat.log 2 M+1)
  have he:(∑ a ∈ A,F a) = ∑ a ∈ S,F a:=by
    symm
    apply sum_subset (filter_subset _ _)
    intro a ha hs
    exact hzero a ha (lt_of_not_ge (fun h => hs (mem_filter.mpr ⟨ha,h⟩)))
  have hi (a:α) (ha:a ∈ S):Nat.log 2 (f a) ∈ I :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_filter.mp ha).2))
  have he' (i:ℕ):(∑ a ∈ chenDyad S f i,F a) = ∑ a ∈ chenDyad A f i,F a:=by
    apply sum_subset (filter_subset_filter _ (filter_subset _ _))
    intro a ha hs
    obtain ⟨ha,h⟩:=mem_filter.mp ha
    exact hzero a ha (lt_of_not_ge (fun h' => hs (mem_filter.mpr ⟨mem_filter.mpr ⟨ha,h'⟩,h⟩)))
  have he'':(∑ i ∈ I, ∑ a ∈ chenDyad S f i,F a) = ∑ a ∈ S,F a :=
    sum_fiberwise_of_maps_to hi _
  rw [he,← he'']
  simp_rw [he']
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hb).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
theorem chenDyad_double_le (x:ℝ) (A:Finset α) (B:Finset β) (f:α → ℕ) (g:β → ℕ)
    (F:α → β → ℝ) {K:ℝ} (hK:0 ≤ K)
    (hzero : ∀ a ∈ A, ∀ b ∈ B,F a b ≠ 0 →
      ⌊x⌋₊+2 < f a*g b ∧ f a*g b ≤ ⌊2*x⌋₊+2)
    (hb : ∀ i j:ℕ,chenTouches x (chenDyad A f i) (chenDyad B g j) f g →
      |∑ a ∈ chenDyad A f i, ∑ b ∈ chenDyad B g j,F a b| ≤ K) :
    |∑ a ∈ A, ∑ b ∈ B,F a b| ≤ (chenSwitchBits x:ℝ)^2*K:=by
  let M:=⌊2*x⌋₊+2
  have hsmall {a:α} (ha:a ∈ A) {b:β} (hb:b ∈ B) (h:F a b ≠ 0) :
      f a ≤ M ∧ g b ≤ M:=by
    obtain ⟨hl,hu⟩:=hzero a ha b hb h
    have hp:=(Nat.zero_le _).trans_lt hl
    exact ⟨(Nat.le_of_dvd hp (dvd_mul_right _ _)).trans hu,
      (Nat.le_of_dvd hp (dvd_mul_left _ _)).trans hu⟩
  rw [sq,mul_assoc]
  refine chenDyad_sum_le A f _ (M:=M) ?_ ?_
  · intro a ha hh
    exact sum_eq_zero fun b hb => by_contra fun h => hh.not_ge (hsmall ha hb h).1
  intro i hi
  rw [sum_comm]
  refine chenDyad_sum_le B g _ (M:=M) ?_ ?_
  · intro b hb hh
    exact sum_eq_zero fun a ha => by_contra fun h => hh.not_ge (hsmall (mem_filter.mp ha).1 hb h).2
  intro j hj
  rw [sum_comm]
  by_cases h:chenTouches x (chenDyad A f i) (chenDyad B g j) f g
  · exact hb i j h
  have he:(∑ a ∈ chenDyad A f i, ∑ b ∈ chenDyad B g j,F a b) = 0:=by
    refine sum_eq_zero (fun a ha => sum_eq_zero (fun b hb => ?_))
    by_contra hn
    exact h ⟨a,ha,b,hb,hzero a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn⟩
  rw [he,abs_zero]
  exact hK
theorem chenTouches.dyadic {x:ℝ} {A:Finset α} {B:Finset β} {f:α → ℕ} {g:β → ℕ}
    {i j:ℕ} (h:chenTouches x (chenDyad A f i) (chenDyad B g j) f g) :
    ∃ a ∈ A, ∃ b ∈ B,(((f a)*(g b):ℕ):ℝ) ∈ Set.Ioc (switchShellLower x) (switchShellUpper x) ∧
      (2:ℝ)^(min i j) ≤ min (f a:ℝ) (g b:ℝ) ∧ min (f a:ℝ) (g b:ℝ) ≤ 2*(2:ℝ)^(min i j):=by
  obtain ⟨a,ha,b,hb,hlo,hhi⟩:=h
  obtain ⟨ha,rfl⟩:=mem_filter.mp ha
  obtain ⟨hb,rfl⟩:=mem_filter.mp hb
  have hp:=(Nat.zero_le _).trans_lt hlo
  have ha':=Nat.pos_of_mul_pos_right hp
  have hb':=Nat.pos_of_mul_pos_left hp
  have hlog:min (Nat.log 2 (f a)) (Nat.log 2 (g b)) = Nat.log 2 (min (f a) (g b)):=by
    rcases le_total (f a) (g b) with h | h
    · rw [min_eq_left h,min_eq_left (Nat.log_mono_right h)]
    · rw [min_eq_right h,min_eq_right (Nat.log_mono_right h)]
  have hmul:(((f a)*(g b):ℕ):ℝ) ∈ Set.Ioc (switchShellLower x) (switchShellUpper x):=by
    rw [← switchedShift_mem_Ioc_iff,mem_Ioc]
    omega
  refine ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,hmul,?_⟩
  rw [hlog,← Nat.cast_min]
  have hl:=Nat.pow_log_le_self 2 (lt_min ha' hb').ne'
  have hu:=(Nat.lt_pow_succ_log_self (by decide:1 < 2) (min (f a) (g b))).le
  rw [pow_succ,mul_comm] at hu
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩
end H1Tail
end
end
section
noncomputable section
open Finset Real H1AWu H1Transfer
open scoped Classical
namespace H1Tail
def ChenLargeCells (x u:ℝ) (C:List ChenCell):Prop :=
  ∀ c ∈ C, ∀ p ∈ c.axis,p.Prime ∧ x^u ≤ (p:ℝ)
theorem ChenLargeCells.rep {x u:ℝ} {C:List ChenCell} (h:ChenLargeCells x u C)
    {l:List ℕ} (hl:l ∈ chenCellReps C) :
    ∀ p ∈ l,p.Prime ∧ x^u ≤ (p:ℝ):=by
  intro p hp
  obtain ⟨S,hS,hp⟩:=primeBoxRepresentations_mem_box hl hp
  obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hS
  exact h c hc p hp
theorem chenSideValue_eq {C:List ChenCell} {M:Finset ℕ} {a:ChenSide} (h:a ∈ chenSide C M) :
    chenSideValue C a = a.1.prod*a.2:=by
  have he {C:List ChenCell} {l:List ℕ} (hl:l ∈ chenCellReps C):(chenCode C l).1 = l.prod:=by
    induction C generalizing l with
    | nil =>
      have he:l = []:=mem_singleton.mp hl
      subst l
      rfl
    | cons c C ih =>
      obtain ⟨⟨p,l⟩,hp,rfl⟩:=mem_image.mp hl
      exact congrArg (fun n => p*n) (ih (mem_product.mp hp).2)
  exact congrArg (fun n => n*a.2) (he (mem_product.mp h).1)
theorem ChenLargeCells.fibre {x u:ℝ} {C:List ChenCell} (h:ChenLargeCells x u C)
    {M:Finset ℕ} (hM : ∀ m ∈ M,0 < m) {K:ℕ}
    (hx:4 ≤ x) (hu:0 < u) (hK:2 < u*(K:ℝ)) {n:ℕ} (hn:(n:ℝ) ≤ 4*x)
    {A:Finset ChenSide} (ha:A ⊆ chenSide C M) :
    (A.filter (fun a => chenSideValue C a = n)).card ≤ K^C.length:=by
  apply card_productFibre_le A Prod.fst Prod.snd (chenSideValue C) C.length K n hx hu hK hn
  · intro a h
    simpa only [List.length_map] using primeBoxRepresentations_length (mem_product.mp (ha h)).1
  · exact fun a h' => h.rep (mem_product.mp (ha h')).1
  · exact fun a h' => hM a.2 (mem_product.mp (ha h')).2
  · exact fun a h' => chenSideValue_eq (ha h')
  · exact fun _ _ _ _ he => he
variable {α β : Type*}
def chenGroup (A:Finset α) (f:α → ℕ) (w:α → ℝ) (n:ℕ) :=
  ∑ a ∈ A.filter (fun a => f a = n),w a
theorem chenGroup_le {A:Finset α} {f:α → ℕ} {w:α → ℝ} (hw : ∀ a ∈ A, |w a| ≤ 1)
    {n t:ℕ} (h:(A.filter (fun a => f a = n)).card ≤ t) :
    |chenGroup A f w n| ≤ (t:ℝ):=by
  unfold chenGroup
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun a ha => hw a (mem_filter.mp ha).1)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr h
theorem chenGroup_sum {A:Finset α} {f:α → ℕ} {I:Finset ℕ}
    (hf : ∀ a ∈ A,f a ∈ I) (w:α → ℝ) (F:ℕ → ℝ) :
    (∑ a ∈ A,w a*F (f a)) = ∑ n ∈ I,chenGroup A f w n*F n:=by
  rw [← sum_fiberwise_of_maps_to hf (fun a => w a*F (f a))]
  apply sum_congr rfl
  intro n hn
  rw [chenGroup,sum_mul]
  exact sum_congr rfl (fun a ha => by rw [(mem_filter.mp ha).2])
theorem chenGroup_double {A:Finset α} {B:Finset β} {f:α → ℕ} {g:β → ℕ} {I J:Finset ℕ}
    (hf : ∀ a ∈ A,f a ∈ I) (hg : ∀ b ∈ B,g b ∈ J) (u:α → ℝ) (v:β → ℝ) (F:ℕ → ℝ) :
    (∑ a ∈ A, ∑ b ∈ B,u a*v b*F (f a*g b)) =
      ∑ m ∈ I, ∑ n ∈ J,chenGroup A f u m*chenGroup B g v n*F (m*n):=by
  simp only [mul_assoc,← mul_sum]
  rw [chenGroup_sum hf u (fun m => ∑ b ∈ B,v b*F (m*g b))]
  exact sum_congr rfl (fun m _ => congrArg (fun r => chenGroup A f u m*r)
    (chenGroup_sum hg v (fun n => F (m*n))))
theorem chenSignedBound_group {A:Finset α} {B:Finset β} {f:α → ℕ} {g:β → ℕ} {I J:Finset ℕ}
    (hf : ∀ a ∈ A,f a ∈ I) (hg : ∀ b ∈ B,g b ∈ J) {s t:ℕ} (hs:0 < s) (ht:0 < t)
    (ha : ∀ m ∈ I,(A.filter (fun a => f a = m)).card ≤ s)
    (hb : ∀ n ∈ J,(B.filter (fun b => g b = n)).card ≤ t)
    {F:ℕ → ℝ} {K:ℝ} (h:ChenSignedBound I J (fun m n => F (m*n)) K) :
    ChenSignedBound A B (fun a b => F (f a*g b)) ((s:ℝ)*t*K):=by
  intro u v hu hv
  have hs':0 < (s:ℝ):=Nat.cast_pos.mpr hs
  have ht':0 < (t:ℝ):=Nat.cast_pos.mpr ht
  have h₁ (m:ℕ) (hm:m ∈ I) : |chenGroup A f u m/s| ≤ 1:=by
    rw [abs_div,abs_of_pos hs',div_le_iff₀ hs',one_mul]
    exact chenGroup_le hu (ha m hm)
  have h₂ (n:ℕ) (hn:n ∈ J) : |chenGroup B g v n/t| ≤ 1:=by
    rw [abs_div,abs_of_pos ht',div_le_iff₀ ht',one_mul]
    exact chenGroup_le hv (hb n hn)
  rw [chenGroup_double hf hg u v F]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h _ _ h₁ h₂)
    (by positivity:0 ≤ (s:ℝ)*t))
  rw [← abs_of_pos (mul_pos hs' ht'),← abs_mul]
  congr 1
  simp only [mul_sum]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  field_simp
end H1Tail
end
end
section
noncomputable section
open Finset Real Filter H1AWu H1Transfer
open scoped Classical Topology
namespace H1Tail
def chenIntDyad (i:ℕ):=Ico (2^i) (2*2^i)
def ChenIntegerBound (x κ t:ℝ) (F:ℕ → ℝ) (K:ℝ):Prop :=
  ∀ i j:ℕ,ChenLiDyad x κ t ((2:ℝ)^(min i j)) →
    x ≤ 4*((2:ℝ)^i*2^j) → (2:ℝ)^i*2^j ≤ 3*x →
    ChenSignedBound (chenIntDyad i) (chenIntDyad j) (fun m n => F (m*n)) K
theorem chenIntDyad_mem {n i:ℕ} (hn:0 < n) (hi:Nat.log 2 n = i) :
    n ∈ chenIntDyad i:=by
  subst i
  exact mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hn.ne',
    by simpa only [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide:1 < 2) n⟩
theorem chenIntDyad_scales {x:ℝ} (hx:4 ≤ x) {i j a b:ℕ}
    (ha:a ∈ chenIntDyad i) (hb:b ∈ chenIntDyad j)
    (hs:((a*b:ℕ):ℝ) ∈ Set.Ioc (switchShellLower x) (switchShellUpper x)) :
    x ≤ 4*((2:ℝ)^i*2^j) ∧ (2:ℝ)^i*2^j ≤ 3*x:=by
  have hu:=hs.2.trans (switchShellUpper_le (by linarith))
  have hl:=hs.1
  unfold switchShellLower at hl
  have hlo:(2:ℝ)^i*2^j ≤ ((a*b:ℕ):ℝ):=by
    exact_mod_cast Nat.mul_le_mul (mem_Ico.mp ha).1 (mem_Ico.mp hb).1
  have hhi:((a*b:ℕ):ℝ) ≤ 2*(2:ℝ)^i*(2*2^j):=by
    exact_mod_cast Nat.mul_le_mul (mem_Ico.mp ha).2.le (mem_Ico.mp hb).2.le
  exact ⟨by linarith only [hhi,hl,Nat.lt_floor_add_one x],by linarith only [hu,hlo,hx]⟩
theorem ChenLargeCells.dyad {x u:ℝ} {C:List ChenCell} (h:ChenLargeCells x u C)
    {M:Finset ℕ} (hM : ∀ m ∈ M,0 < m)
    {a:ChenSide} {i:ℕ} (ha:a ∈ chenDyad (chenSide C M) (chenSideValue C) i) :
    chenSideValue C a ∈ chenIntDyad i:=by
  obtain ⟨ha,he⟩:=mem_filter.mp ha
  refine chenIntDyad_mem ?_ he
  rw [chenSideValue_eq ha]
  exact Nat.mul_pos (List.prod_pos (fun p hp => (h.rep (mem_product.mp ha).1 p hp).1.pos))
    (hM _ (mem_product.mp ha).2)
theorem ChenLargeCells.fibre_dyad {x u:ℝ} {C:List ChenCell} (h:ChenLargeCells x u C)
    {M:Finset ℕ} (hM : ∀ m ∈ M,0 < m) {K:ℕ} (hx:4 ≤ x)
    (hu:0 < u) (hK:4 < u*(K:ℝ)) {i:ℕ} (hi:(2:ℝ)^i ≤ 3*x)
    (n:ℕ) (hn:n ∈ chenIntDyad i) :
    ((chenDyad (chenSide C M) (chenSideValue C) i).filter
      (fun a => chenSideValue C a = n)).card ≤ K^C.length:=by
  have hx₀:0 < x:=by linarith only [hx]
  have hh:(2*x)^(u/2) ≤ x^u:=by
    have h₁:2*x ≤ x^2:=by nlinarith only [hx,mul_nonneg (sub_nonneg.mpr hx) hx₀.le]
    refine (rpow_le_rpow (by positivity) h₁ (by positivity:0 ≤ u/2)).trans_eq ?_
    rw [← rpow_natCast x 2,← rpow_mul hx₀.le]
    congr 1
    push_cast
    ring
  have h':ChenLargeCells (2*x) (u/2) C:=fun a ha p hp =>
    ⟨(h a ha p hp).1,hh.trans (h a ha p hp).2⟩
  have hn':(n:ℝ) ≤ 2*(2:ℝ)^i:=by exact_mod_cast (mem_Ico.mp hn).2.le
  exact h'.fibre hM (by linarith only [hx]) (by positivity) (by linarith only [hK])
    (by linarith only [hn',hi,hx]) (filter_subset _ _)
theorem eventually_chenSide_dyadic_bound {κ:ℝ} (hκ:0 < κ) (hκ':κ ≤ 1/2000) :
    ∀ᶠ x:ℝ in atTop, ∀ {t u:ℝ} {D:ℕ},1/3 ≤ t → 0 < u → 4 < u*(D:ℝ) →
    ∀ {L R:List ChenCell},ChenLargeCells x u L → ChenLargeCells x u R → ChenMarkedRange x κ t L →
    ∀ {Q N:Finset ℕ},(∀ q ∈ Q,(q:ℝ) ∈ Set.Icc (x^t) (x^(t+κ/100))) → (∀ n ∈ N,0 < n) →
    ∀ {F:ℕ → ℝ} {K:ℝ},ChenIntegerBound x κ t F K →
    ∀ i j:ℕ,let A:=chenDyad (chenSide L Q) (chenSideValue L) i
               let B:=chenDyad (chenSide R N) (chenSideValue R) j
               chenTouches x A B (chenSideValue L) (chenSideValue R) →
               ChenSignedBound A B (fun a b => F (chenSideValue L a*chenSideValue R b))
                 ((D:ℝ)^(L.length+R.length)*K):=by
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_chenMarkedRange_li hκ hκ'] with x hx hli
  intro t u D ht hu hD L R hL hR hm Q N hQ hN F K hF i j A B htouch
  have hx₀:0 < x:=by linarith only [hx]
  have hq (q:ℕ) (hq:q ∈ Q):0 < q :=
    Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le (hQ q hq).1)
  have hD':0 < D:=by
    by_contra! hh
    have hD₀:D = 0:=by omega
    norm_num [hD₀] at hD
  obtain ⟨a,ha,b,hb,hprod,hlo,hhi⟩:=htouch.dyadic
  have hea:chenSideValue L a = a.2*a.1.prod:=(chenSideValue_eq ha).trans (Nat.mul_comm _ _)
  have hscale:=hli ht hm (hQ _ (mem_product.mp ha).2) (mem_product.mp ha).1
    (n:=chenSideValue R b) (by rwa [← hea]) (N:=(2:ℝ)^min i j) (by rwa [← hea]) (by rwa [← hea])
  obtain ⟨a',ha',b',hb',hl',hu'⟩:=htouch
  have hp:((chenSideValue L a'*chenSideValue R b':ℕ):ℝ) ∈
      Set.Ioc (switchShellLower x) (switchShellUpper x):=by
    rw [← switchedShift_mem_Ioc_iff,mem_Ioc]
    omega
  obtain ⟨hlo',hhi'⟩:=chenIntDyad_scales hx (hL.dyad hq ha') (hR.dyad hN hb') hp
  have hi:(2:ℝ)^i ≤ 3*x:=(le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by norm_num:(1:ℝ) ≤ 2))).trans hhi'
  have hj:(2:ℝ)^j ≤ 3*x:=(le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by norm_num:(1:ℝ) ≤ 2))).trans hhi'
  rw [pow_add,← Nat.cast_pow,← Nat.cast_pow]
  exact chenSignedBound_group (fun _ h => hL.dyad hq h) (fun _ h => hR.dyad hN h)
    (pow_pos hD' _) (pow_pos hD' _) (hL.fibre_dyad hq hx hu hD hi) (hR.fibre_dyad hN hx hu hD hj)
    (hF i j hscale hlo' hhi')
end H1Tail
end
end
section
noncomputable section
open Finset Real Filter H1AWu H1Transfer TwinH2.CharacterBilinear
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail
theorem chenIntDyad_subset (i:ℕ):chenIntDyad i ⊆ Icc 1 (2*2^i):=by
  intro n hn
  obtain ⟨h₁,h₂⟩:=mem_Ico.mp hn
  exact mem_Icc.mpr ⟨(show 1 ≤ (2:ℕ)^i from Nat.succ_le_of_lt (pow_pos (by decide) i)).trans h₁,h₂.le⟩
end H1Tail
end
end
section
noncomputable section
open Finset Real Filter H1AWu H1Transfer H1Head.Pascadi
open scoped Classical Topology
namespace H1Tail
theorem chenCrossTerm_support {x:ℝ} {L R:List ChenCell} {F:ℕ → ℝ} {a b:ChenSide}
    (h:chenCrossTerm x F a.2 b.2 (chenCode L a.1*chenCode R b.1) ≠ 0) :
    ⌊x⌋₊+2 < chenSideValue L a*chenSideValue R b ∧
    chenSideValue L a*chenSideValue R b ≤ ⌊2*x⌋₊+2:=by
  have he:(chenCode L a.1*chenCode R b.1).1*a.2*b.2 = chenSideValue L a*chenSideValue R b:=by
    change (chenCode L a.1).1*(chenCode R b.1).1*a.2*b.2 = _
    unfold chenSideValue
    ac_rfl
  unfold chenCrossTerm at h
  rw [he] at h
  split at h
  · rename_i hp
    exact hp.2.2.2
  · contradiction
theorem chenCutOn_le {x η:ℝ} (hx:1 < x) {L R:List ChenCell}
    (hvl : ∀ c ∈ L,c.valid x η) {Q:Finset ℕ}
    {A B:Finset ChenSide} (ha:A ⊆ chenSide L Q) (hcard:((chenSide L Q).card:ℝ) ≤ x)
    {F:ℕ → ℝ} {K:ℝ} (hK:0 ≤ K)
    (h:ChenSignedBound A B (fun a b => F (chenSideValue L a*chenSideValue R b)) K) :
    |∑ a ∈ A, ∑ b ∈ B,chenCrossTerm x F a.2 b.2 (chenCode L a.1*chenCode R b.1)| ≤
      (chenSwitchBits x:ℝ)^5*K:=by
  let f (a:ChenSide):=chenCode L a.1
  let g (b:ChenSide):=chenCode R b.1
  have hpos (a:ChenSide) (ha':a ∈ A) :
      0 < (f a).2.2.1 ∧ 0 < (f a).2.2.2 :=
    (chenCode_bounds hx hvl (mem_product.mp (ha ha')).1).2.2.2
  have h₁:=chenNested_lt_mul A B (fun a => (f a).2.1) (fun a => (f a).2.2.1)
    (fun b => (g b).2.1) (fun b => (g b).2.2.1) (fun a ha => (hpos a ha).1)
  have h₂:=chenNested_lt_mul A B (fun a => (f a).2.2.1) (fun a => (f a).2.2.2)
    (fun b => (g b).2.2.1) (fun b => (g b).2.2.2) (fun a ha => (hpos a ha).2)
  have h₃:=chenNested_rough A B (fun a => (f a).2.2.1) (fun b => (g b).2.2.1) Prod.snd
  have h₄:=chenNested_lower A B (chenSideValue L) (chenSideValue R) (⌊x⌋₊+2)
  have h₅:=chenNested_upper A B (chenSideValue L) (chenSideValue R) (⌊2*x⌋₊+2)
  have hbound:chenRankBits A ≤ chenSwitchBits x:=Nat.succ_le_succ (Nat.log_mono_right
    ((card_le_card ha).trans ((Nat.le_floor
      (hcard.trans (by linarith only [hx]:x ≤ 2*x))).trans (Nat.le_add_right _ 2))))
  refine le_trans (le_of_eq ?_) ((h.five h₁ h₂ h₃ h₄ h₅).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hbound) _) hK))
  congr 1
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  have hprod:(chenCode L a.1*chenCode R b.1).1*a.2*b.2 = chenSideValue L a*chenSideValue R b:=by
    change (f a).1*(g b).1*a.2*b.2 = (f a).1*a.2*((g b).1*b.2)
    ac_rfl
  unfold chenCrossTerm
  rw [hprod]
  congr 1
theorem eventually_chenCell_integer {κ:ℝ} (hκ:0 < κ) (hκ':κ ≤ 1/2000) :
    ∀ᶠ x:ℝ in atTop, ∀ {t u η:ℝ} {D:ℕ},1/3 ≤ t → 0 < u → 4 < u*(D:ℝ) →
    ∀ {C L R:List ChenCell} {R₁ R₂ R₃:Finset ℕ} {b₁ b₂ b₃:ℝ},
      (∀ c ∈ C,c.slot = 0) → (∀ c ∈ L,c.valid x η) →
      (L++R).Perm (C++chenSwitchCells R₁ R₂ R₃ b₁ b₂ b₃) →
      ChenLargeCells x u (C++chenSwitchCells R₁ R₂ R₃ b₁ b₂ b₃) →
      labelMass ChenCell.b L ≤ 9*((2-4*t)/3-κ)/10 → ChenMarkedRange x κ t L →
    ∀ {Q N:Finset ℕ},(∀ q ∈ Q,(q:ℝ) ∈ Set.Icc (x^t) (x^(t+κ/100))) → (∀ n ∈ N,0 < n) →
    ∀ {F:ℕ → ℝ} {K:ℝ},0 ≤ K → ChenIntegerBound x κ t F K →
      |chenOrderedCell (C.map ChenCell.axis) R₁ R₂ R₃ Q N x F| ≤
        (chenSwitchBits x:ℝ)^7*(D:ℝ)^(C.length+3)*K:=by
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_chenSide_dyadic_bound hκ hκ'] with x hx hside
  intro t u η D ht hu hD C L R R₁ R₂ R₃ b₁ b₂ b₃ hC hvl hp hbig hmass hm Q N hQ hN F K hK hF
  have hL:ChenLargeCells x u L:=fun c hc => hbig c (hp.mem_iff.mp (List.mem_append_left _ hc))
  have hR:ChenLargeCells x u R:=fun c hc => hbig c (hp.mem_iff.mp (List.mem_append_right _ hc))
  have hcard:=chenMarkedRange_card hx hvl hκ ht hmass hQ
  have hlen:L.length+R.length = C.length+3:=by
    simpa only [List.length_append,chenSwitchCells,List.length_cons,List.length_nil] using hp.length_eq
  have hb:=hside ht hu hD hL hR hm hQ hN hF
  rw [chenOrderedCell_split hC hp]
  let B:=(D:ℝ)^(L.length+R.length)*K
  have hB:0 ≤ B:=by unfold B; positivity
  refine le_trans (chenDyad_double_le x (chenSide L Q) (chenSide R N) (chenSideValue L)
    (chenSideValue R) _ (K:=(chenSwitchBits x:ℝ)^5*B) (by positivity) ?_ ?_) ?_
  · intro a ha b hb hn
    exact chenCrossTerm_support hn
  · intro i j ht
    exact chenCutOn_le hx hvl (filter_subset _ _) hcard hB (hb i j ht)
  · unfold B
    rw [hlen]
    exact le_of_eq (by ring)
theorem chenBand_large {x u:ℝ} (hx:1 < x) {c:ℕ → ℝ} (hc:Monotone c) (hu:u ≤ c 0)
    {C:List ChenCell} (hC:ChenLargeCells x u C) (i j l:ℕ) :
    ChenLargeCells x u (C++chenSwitchCells (chenBand x c i) (chenBand x c j)
      (chenBand x c l) (c (i+1)) (c (j+1)) (c (l+1))):=by
  have hh (d:ℕ) (p:ℕ) (hp:p ∈ chenBand x c d):p.Prime ∧ x^u ≤ (p:ℝ) :=
    ⟨(mem_switchingPrimes.mp hp).1,(rpow_le_rpow_of_exponent_le hx.le
      (hu.trans (hc (Nat.zero_le _)))).trans (mem_switchingPrimes.mp hp).2.2.1⟩
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hC a h
  · simp only [chenSwitchCells,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact hh i
    · exact hh j
    · exact hh l
theorem eventually_chenOrdered_integer {κ:ℝ} (hκ:0 < κ) (hκ':κ ≤ 1/2000) :
    ∀ᶠ x:ℝ in atTop, ∀ {t u η s S:ℝ} {D k:ℕ},
      1/3 ≤ t → t ≤ 2/5 → 0 < u → 4 < u*(D:ℝ) → 0 ≤ η → 0 < k → 1 ≤ (k:ℝ)*η →
      9/4 ≤ s → s ≤ S → S ≤ 5 →
    ∀ {boxes:List (Finset ℕ)} {B:List ℝ},ChenSwitchMesh x η boxes B →
      (∀ R ∈ boxes, ∀ p ∈ R,p.Prime ∧ x^u ≤ (p:ℝ)) → (∀ b ∈ B,0 ≤ b) →
      ((boxes.length:ℝ)+3)*η ≤ 2*κ/5 →
      let d:=(2-4*t)/3-κ
      let e:=d-B.sum
      SquarePrefixes id d B → u ≤ e/S →
    ∀ {Q N:Finset ℕ},(∀ q ∈ Q,(q:ℝ) ∈ Set.Icc (x^t) (x^(t+κ/100))) → (∀ n ∈ N,0 < n) →
    ∀ {F:ℕ → ℝ} {K:ℝ},0 ≤ K → ChenIntegerBound x κ t F K →
      let R:=switchingPrimes (x^(e/S)) (x^(e/s))
      |chenOrderedCell boxes R R R Q N x F| ≤
        (k:ℝ)^3*((chenSwitchBits x:ℝ)^7*(D:ℝ)^(boxes.length+3)*K):=by
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_chenCell_integer hκ hκ'] with x hx hcell
  intro t u η s S D k ht ht' hu hD hη hk hkη hs hsS hS boxes B hm hbig hpos hwidth d e hsq he
    Q N hQ hN F K hK hF R
  obtain ⟨C,hboxes,hB,hC⟩:=hm.cells
  have hlen:boxes.length = C.length:=hboxes.symm ▸ List.length_map ..
  have hc:ChenLargeCells x u C:=by
    intro a ha
    exact hbig a.axis (hboxes ▸ List.mem_map_of_mem ha)
  have hb (a:ChenCell) (ha:a ∈ C):0 ≤ a.b:=hpos _ (hB ▸ List.mem_map_of_mem ha)
  have heq:e = d-labelMass ChenCell.b C:=by rw [show labelMass ChenCell.b C = B.sum by
    unfold labelMass; rw [hB]]
  let c:=chenEdge (e/S) (e/s) k
  have hsplit:=chenBand_split hx ht ht' hκ hκ' hη hs hsS hS (C:=C)
    (fun a ha => (hC a ha).2) hb (by rwa [← hlen]) hk hkη (chenCell_square (by rwa [hB]))
  rw [← heq] at hsplit
  obtain ⟨hzero,hend,hmono,hcells⟩:=hsplit
  have hR:R = switchingPrimes (x^(c 0)) (x^(c k)):=by rw [show c 0 = _ from hzero,show c k = _ from hend]
  rw [hR,hlen]
  refine chenBand_sum_le hx hmono boxes Q N F (by positivity) ?_
  intro i j l hij hjl hl
  obtain ⟨L,R',hp,hvl,_,hmass,hrange⟩:=hcells i j l hij hjl hl
  rw [← hboxes]
  exact hcell ht hu hD (fun a ha => (hC a ha).1) hvl hp
    (chenBand_large hx hmono (he.trans_eq hzero.symm) hc i j l) hmass hrange hQ hN hK hF
end H1Tail
end
end
section
noncomputable section
open Finset Real Filter H1AWu H1Transfer H1Head.Pascadi TwinH2.PrimeConditions
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail
theorem chenSwitchBits_le {x:ℝ} (hx:4 ≤ x) (hl:1 ≤ log x) :
    (chenSwitchBits x:ℝ) ≤ (1+2/log 2)*log x:=by
  have h₂:=log_pos (by norm_num:(1:ℝ) < 2)
  have hf:=Nat.floor_le (by linarith only [hx]:(0:ℝ) ≤ 2*x)
  have hp:(2:ℝ)^(Nat.log 2 (⌊2*x⌋₊+2)) ≤ x^2:=by
    have h:(2:ℝ)^(Nat.log 2 (⌊2*x⌋₊+2)) ≤ ((⌊2*x⌋₊+2:ℕ):ℝ):=by
      exact_mod_cast Nat.pow_log_le_self 2 (show ⌊2*x⌋₊+2 ≠ 0 by omega)
    push_cast at h
    nlinarith only [hf,h,hx]
  have hlo:=log_le_log (by positivity) hp
  rw [log_pow,log_pow] at hlo
  push_cast at hlo
  have hh:(Nat.log 2 (⌊2*x⌋₊+2):ℝ) ≤ 2/log 2 * log x:=by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ h₂).mpr hlo
  unfold chenSwitchBits
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  linarith only [hh,hl]

theorem weightedBox_split (Q:Finset ℕ) (boxes:List (Finset ℕ))
    (L v x w z H:ℝ) (W:ArithmeticFunction ℝ) :
    let R:=switchingPrimes w z
    weightedBox Q boxes L v x w z W =
      (∑ a ∈ chenSwitchRows Q boxes x w z,
        weightedSmall L v H W (shellProductValue markedSwitchLongValue a)) +
      chenOrderedCell boxes R R R Q (Icc 1 (⌊2*x⌋₊+2)) x (weightedHigh L v H W):=by
  intro R
  rw [← chenSwitchRows_eq_ordered]
  simp only [weightedBox,weightedKernel_split L v H W,sum_add_distrib]
section
theorem eventually_chenSwitchWF (evidenceBV : FixedFee.Facts) (evidenceFactors : FixedFee.Factorization) {θ ε:ℝ} (hθ:0 < θ) (hε:0 < ε) (hε8:ε < 1/8) :
    ∀ᶠ x:ℝ in atTop, ∀ τ ∈ switchedSieveTags (x^θ) ε (x^(θ/3)),
      WellFactorable (switchedSieveWeight (x^θ) ε (x^(θ/3)) τ) (x^θ) :=
  (evidenceFactors.wf _ _ hθ hε hε8).mono fun _ h => h.2
end
end H1Tail
end
noncomputable section
open Finset Real Filter H1AWu H1Transfer H1Head.Pascadi TwinH2.PrimeConditions
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail
theorem chenPayment_cost {x C J:ℝ} (hx:4 ≤ x) (hl:1 ≤ log x)
    (hJ:0 ≤ J) (k D n:ℕ) :
    C*(D:ℝ)^(n+3)*x/(log x)^3+
      (k:ℝ)^3*((chenSwitchBits x:ℝ)^7*(D:ℝ)^(n+3)*(24192*x/(log x)^10+J*x/(log x)^10)) ≤
    (C+(k:ℝ)^3*(1+2/log 2)^7*(24192+J))*(D:ℝ)^(n+3)*x/(log x)^3:=by
  have h₀:=zero_lt_one.trans_le hl
  have h₁:0 < x:=by linarith only [hx]
  have h₂:=pow_le_pow_left₀ (Nat.cast_nonneg _) (chenSwitchBits_le hx hl) 7
  calc
    _ ≤ C*(D:ℝ)^(n+3)*x/(log x)^3+
        (k:ℝ)^3*(((1+2/log 2)*log x)^7*(D:ℝ)^(n+3)*
          (24192*x/(log x)^10+J*x/(log x)^10)):=by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (by positivity))
          (by positivity)) (by positivity))
    _ = _ := by field_simp
end H1Tail
end
end
section
noncomputable section
open Filter Finset Real H1AWu H1Transfer H1ShellCounts TwinH2 TwinH2.PrimeConditions
open H1Tail.WuGrid H1Tail.WuGrid.Fixed H1Tail.Sparse H1Tail.Sparse.Cost
open scoped Topology
namespace H1Tail.Flow
def margin:ℝ:=1/1000000
theorem Band.switch_interval (A:Band) :
    ∀ᶠ x:ℝ in atTop,
      x^(1/3:ℝ) ≤ Uniform.bottom x A.a ∧ Uniform.bottom x A.a ≤ x^A.b ∧
      Uniform.box x A.a A.b = shortPrimeInterval (Uniform.bottom x A.a) (x^A.b) ∧
      ∀ q ∈ shortPrimeInterval (Uniform.bottom x A.a) (x^A.b),
        (q:ℝ) ∈ Set.Icc (x^A.a) (x^(A.a+margin/100)):=by
  have hpos:0 < A.b-1/3:=sub_pos.mpr (A.lo.trans_lt A.lt)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hpos).eventually_ge_atTop ((2:ℝ)^(1/3:ℝ))] with x hx hlarge
  have hx₀:=zero_lt_one.trans hx
  have hlow:x^A.a ≤ Uniform.bottom x A.a:=le_max_left _ _
  have ha:=(rpow_nonneg hx₀.le A.a).trans hlow
  have hab:Uniform.bottom x A.a ≤ x^A.b:=by
    apply max_le (rpow_le_rpow_of_exponent_le hx.le A.lt.le)
    rw [mul_rpow (by norm_num:(0:ℝ) ≤ 2) hx₀.le]
    exact (mul_le_mul_of_nonneg_right hlarge (rpow_nonneg hx₀.le (1/3:ℝ))).trans_eq
      (by rw [← rpow_add hx₀,sub_add_cancel])
  refine ⟨(rpow_le_rpow_of_exponent_le hx.le A.lo).trans hlow,hab,?_,?_⟩
  · ext q
    rw [Uniform.box_interval hx A.hi,mem_filter,mem_Ioc,Nat.floor_lt ha,
      Nat.le_floor_iff (rpow_nonneg hx₀.le _),mem_shortPrimeInterval ha hab]
    tauto
  · intro q hq
    obtain ⟨_,hl,hr⟩:=(mem_shortPrimeInterval ha hab q).mp hq
    exact ⟨hlow.trans hl.le,hr.trans (rpow_le_rpow_of_exponent_le hx.le
      (by unfold margin; linarith only [A.narrow]))⟩
theorem Band.mesh_bounds (T:Chain) (hT:T.length ≤ 160) (x:ℝ) :
    (∀ b ∈ ends T,0 ≤ b) ∧ (((boxes T x).length:ℝ)+3)*meshWidth ≤ 2*margin/5:=by
  constructor
  · intro b hb
    obtain ⟨I,_,rfl⟩:=List.mem_map.mp hb
    exact (small_pos.le.trans I.lower).trans I.order
  have hl:((boxes T x).length:ℝ) ≤ 160:=by
    rw [boxes,List.length_map]
    exact_mod_cast hT
  exact (mul_le_mul_of_nonneg_right (add_le_add_left hl 3) meshWidth_pos.le).trans
    (by norm_num [meshWidth,margin])
end H1Tail.Flow
end
end
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace H1Tail
theorem chenLargePart_zero {d:ℕ} {U:ℝ} (hd:(d:ℝ) ≤ U) (n:ℕ) :
    chenLargePart d U n = 0:=by
  apply sum_eq_zero
  intro q hq
  exact if_neg ((Nat.cast_le.mpr (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hq).2) (Nat.dvd_of_mem_divisors hq))).trans hd).not_gt
private theorem chenFactorFibre {Q R:ℝ} {f g:ArithmeticFunction ℝ}
    (hf:SupportedAt f Q) (hg:SupportedAt g R) {d:ℕ} (hd:d ≠ 0) :
    (∑ qr ∈ ((Icc 1 ⌊Q⌋₊) ×ˢ (Icc 1 ⌊R⌋₊)).filter
      (fun t:ℕ × ℕ => t.1*t.2 = d),f qr.1*g qr.2) = (f*g) d:=by
  rw [ArithmeticFunction.mul_apply]
  refine sum_subset (fun _ h => Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp h).2,hd⟩) ?_
  rintro ⟨q,r⟩ hqr hn
  have he:q*r = d:=(Nat.mem_divisorsAntidiagonal.mp hqr).1
  by_cases hq:f q = 0
  · simp [hq]
  by_cases hr:g r = 0
  · simp [hr]
  have hq₀:1 ≤ q:=Nat.pos_of_ne_zero (by intro hz; simp [hz,hd.symm] at he)
  have hr₀:1 ≤ r:=Nat.pos_of_ne_zero (by intro hz; simp [hz,hd.symm] at he)
  exact (hn (mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hq₀,Nat.le_floor (hf q hq)⟩,
    mem_Icc.mpr ⟨hr₀,Nat.le_floor (hg r hr)⟩⟩,he⟩)).elim
theorem chenModulusPair {Q R:ℝ} (hQ:1 ≤ Q) (hR:1 ≤ R) (z:ℝ)
    {q r:ℕ} (hq:q ∈ Icc 1 ⌊Q⌋₊) (hr:r ∈ Icc 1 ⌊R⌋₊) :
    q*r ∈ switchedSupportedModuli (Q*R) z ↔
      q ∈ switchedSupportedModuli Q z ∧ r ∈ switchedSupportedModuli R z ∧ q.Coprime r:=by
  have hq':=(Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le (zero_le_one.trans hQ))
  have hr':=(Nat.cast_le.mpr (mem_Icc.mp hr).2).trans (Nat.floor_le (zero_le_one.trans hR))
  have hs:=(odd_sieve_product_properties z).1
  have hqr:((q*r:ℕ):ℝ) ≤ Q*R:=by
    rw [Nat.cast_mul]
    exact mul_le_mul hq' hr' (Nat.cast_nonneg _) (zero_le_one.trans hQ)
  simp only [switchedSupportedModuli,mem_filter,Nat.mem_divisors,hq',hr',hqr,and_true]
  constructor
  · rintro ⟨h,hp⟩
    have hs':Squarefree (q*r):=hs.squarefree_of_dvd h
    exact ⟨⟨(dvd_mul_right q r).trans h,hp⟩,⟨(dvd_mul_left r q).trans h,hp⟩,
      Nat.coprime_iff_isRelPrime.mpr (squarefree_mul_iff.mp hs').1⟩
  · rintro ⟨⟨h₁,hp⟩,⟨h₂,_⟩,h₃⟩
    exact ⟨h₃.mul_dvd_of_dvd_of_dvd h₁ h₂,hp⟩
theorem chenFactorExpand {Q R:ℝ} {f g:ArithmeticFunction ℝ}
    (hQ:1 ≤ Q) (hR:1 ≤ R) (hf:SupportedAt f Q) (hg:SupportedAt g R)
    (z:ℝ) (F:ℕ → ℝ) :
    (∑ d ∈ switchedSupportedModuli (Q*R) z,(f*g) d*F d) =
      ∑ q ∈ switchedSupportedModuli Q z, ∑ r ∈ switchedSupportedModuli R z,
        if q.Coprime r then f q*g r*F (q*r) else 0:=by
  let S:=(Icc 1 ⌊Q⌋₊) ×ˢ (Icc 1 ⌊R⌋₊)
  let D:=switchedSupportedModuli (Q*R) z
  let T:=switchedSupportedModuli Q z ×ˢ switchedSupportedModuli R z
  have hset:(S.filter fun qr:ℕ × ℕ => qr.1*qr.2 ∈ D) =
      T.filter fun qr => qr.1.Coprime qr.2:=by
    ext ⟨q,r⟩
    simp only [S,T,D,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨hq,hr⟩,h⟩
      obtain ⟨h₁,h₂,h₃⟩:=(chenModulusPair hQ hR z hq hr).mp h
      exact ⟨⟨h₁,h₂⟩,h₃⟩
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      have hq:=(mem_filter.mp (switchedSupportedModuli_subset Q z h₁)).1
      have hr:=(mem_filter.mp (switchedSupportedModuli_subset R z h₂)).1
      exact ⟨⟨hq,hr⟩,(chenModulusPair hQ hR z hq hr).mpr ⟨h₁,h₂,h₃⟩⟩
  calc
    _ = ∑ d ∈ D, ∑ qr ∈ S.filter (fun qr:ℕ × ℕ => qr.1*qr.2 = d),
        f qr.1*g qr.2*F (qr.1*qr.2):=by
      apply sum_congr rfl
      intro d hd
      have hd₀:=(mem_Icc.mp (mem_filter.mp (switchedSupportedModuli_subset _ _ hd)).1).1
      rw [← chenFactorFibre hf hg (Nat.ne_of_gt hd₀),sum_mul]
      apply sum_congr rfl
      intro qr hqr
      rw [(mem_filter.mp hqr).2]
    _ = ∑ qr ∈ S.filter (fun qr:ℕ × ℕ => qr.1*qr.2 ∈ D),
        f qr.1*g qr.2*F (qr.1*qr.2):=sum_fiberwise_eq_sum_filter _ _ _ _
    _ = _ := by rw [hset,sum_filter]; unfold T; rw [sum_product]
def chenHighModulus (U:ℝ) (d n:ℕ):ℝ:=(1/(d.totient:ℝ))*chenLargePart d U n
end H1Tail
end
end
section
noncomputable section
open Finset Real Filter H1AWu H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology
namespace H1Tail
theorem chenLi_split {x N κ t:ℝ} (hx:1 ≤ x) (hκ:0 < κ) (hκ':κ ≤ 1/2000)
    (ht:1/3 ≤ t) (hli:ChenLiDyad x κ t N) :
    let θ:=44/75-2*κ
    let s:=log N/log x-4*κ/100
    let r:=θ-s
    0 ≤ r ∧ r ≤ s ∧ 1 ≤ x^r ∧ x^r ≤ x^s ∧ x^s*x^r = x^θ ∧ x^s*x^(κ/25) = N ∧
      (log N/log x)/2+s/2+4*r ≤ 1-2*κ ∧ log N/log x+s/2+(5/2)*r ≤ 1-2*κ:=by
  intro θ s r
  have hθ:0 ≤ θ:=by unfold θ; linarith only [hκ']
  obtain ⟨he,hl,hh,_,_,hb⟩:=hli θ hθ le_rfl
  have hs:s ≤ θ:=by unfold s θ; linarith only [hh,hκ,hκ']
  have hrs:r ≤ s:=by unfold r s θ; linarith only [hl,ht,hκ']
  have hr:=sub_nonneg.mpr hs
  refine ⟨hr,hrs,one_le_rpow hx hr,rpow_le_rpow_of_exponent_le hx hrs,?_,?_,?_⟩
  · rw [← rpow_add (zero_lt_one.trans_le hx),add_sub_cancel]
  · rw [← rpow_add (zero_lt_one.trans_le hx),show s+κ/25 = log N/log x by unfold s;ring]
    exact he
  · have heq:min θ (log N/log x-2*(2*κ/100)) = s:=by
      rw [show 2*(2*κ/100) = 4*κ/100 by ring]
      exact min_eq_right hs
    rw [heq] at hb
    exact (hb s r (by linarith only [hκ]) (by unfold r; linarith only [hκ])).2
end H1Tail
end
end
section
noncomputable section
open Finset Real Filter H1AWu H1Transfer TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
open scoped Classical Topology
namespace H1Tail
def ChenRough (Y:ℝ) (g:ArithmeticFunction ℝ):Prop :=
  ∀ r,g r ≠ 0 → ∀ p ∈ r.primeFactors,Y ≤ (p:ℝ)
def ChenRoughSplit (Q R Y:ℝ) (w:ArithmeticFunction ℝ):Prop :=
  ∃ f g:ArithmeticFunction ℝ,BoundedOne f ∧ SupportedAt f Q ∧
    BoundedOne g ∧ SupportedAt g R ∧ ChenRough Y g ∧ w = f*g
theorem chenSplit_boxes (t:List ℕ) (B:ℕ → Finset ℕ) (U:ℕ → ℝ)
    (B₀:Finset ℕ) (ψ:ArithmeticFunction ℝ) {S M R Y:ℝ}
    (hS:0 ≤ S) (hM:1 ≤ M) (hR:1 ≤ R)
    (hU : ∀ i ∈ t.toFinset,0 ≤ U i)
    (hB : ∀ i ∈ t.toFinset, ∀ p ∈ B i,p.Prime → (p:ℝ) ≤ U i)
    (hY : ∀ i ∈ t.toFinset, ∀ p ∈ B i,Y ≤ (p:ℝ))
    (hdisj : ∀ ⦃i⦄, i ∈ t.toFinset → ∀ ⦃j⦄, j ∈ t.toFinset → i ≠ j → Disjoint (B i) (B j))
    (hsep:Disjoint B₀ (t.toFinset.biUnion B))
    (hψ:PrimeSupported B₀ ψ) (hψb:BoundedOne ψ) (hψs:SupportedAt ψ S)
    (hprefix:PrefixSquareBound U (M*R) t) :
    ChenRoughSplit (S*M) R Y (ψ*boxProduct t.toFinset B t.count):=by
  obtain ⟨l,r,hp,hl,hr⟩:=exists_boxPartition_of_prefixSquareBound U hM hR t hprefix
  have hls:l.toFinset ⊆ t.toFinset :=
    fun i hi => List.mem_toFinset.mpr (hp.sublists.1.subset (List.mem_toFinset.mp hi))
  have hrs:r.toFinset ⊆ t.toFinset :=
    fun i hi => List.mem_toFinset.mpr (hp.sublists.2.subset (List.mem_toFinset.mp hi))
  have hcount (i:ℕ) (_ : i ∈ t.toFinset):l.count i+r.count i = t.count i:=by
    simpa only [List.count_append] using hp.perm.count_eq i
  obtain ⟨he,hf,hg⟩:=smallWeight_boxProduct_bounded_split t.toFinset B t.count l.count r.count
    hcount hdisj B₀ ψ hsep hψ hψb
  refine ⟨_,_,hf,?_,hg,?_,?_,he⟩
  · apply supportedAt_mul hψs _ hS
    apply supportedAt_mono (boxLeftProduct_supportedAt _ _ _ _ U hU hB)
    rw [prod_pow_list_count_of_subset _ l U hls]
    exact hl
  · apply supportedAt_mono (boxProduct_supportedAt _ _ _ U hU hB)
    rw [prod_pow_list_count_of_subset _ r U hrs]
    exact hr
  · intro n hn p hp
    obtain ⟨i,hi,hp⟩:=mem_biUnion.mp (boxProduct_primeSupported t.toFinset B r.count n hn hp)
    exact hY i hi p hp
theorem chenSplit_signed {D ε Q R:ℝ} (hD:2 ≤ D) (hε:0 < ε) (hε8:ε < 1/8)
    (hQ:1 ≤ Q) (hR:1 ≤ R) (hRQ:R ≤ Q) (hqr:Q*R = D^(1+ε+ε^9))
    (P:Finset ℕ) (τ:List ℕ) (hadm:Admissible true (geometricLower D ε (ε^9)) D τ) :
    ChenRoughSplit Q R (D^(ε^2)) (signedFamilyTerm true P D ε τ):=by
  let S:=D^ε
  let T:=D^(1+ε^9)
  let ψ:=signedSmallWeight true P D ε τ.length
  have hD':1 ≤ D:=by linarith only [hD]
  have hD₀:=zero_lt_one.trans_le hD'
  have hS:1 ≤ S:=one_le_rpow hD' hε.le
  have hS₀:=zero_lt_one.trans_le hS
  have hε':0 ≤ ε^9:=by positivity
  have hST:S ≤ T:=rpow_le_rpow_of_exponent_le hD' (by linarith only [hε8,hε'])
  have hqr':Q*R = S*T:=by
    unfold S T
    rw [← rpow_add hD₀,hqr]
    congr 1
    ring
  have hM:1 ≤ Q/S:=(le_div_iff₀ hS₀).mpr
    (by rw [one_mul]; exact small_level_le_large_factor hS hST hQ hRQ hqr')
  have hMR:Q/S*R = T:=by
    rw [div_mul_eq_mul_div,hqr',mul_div_cancel_left₀ _ hS₀.ne']
  have hψ:PrimeSupported (geometricSmallPrimes P D ε) ψ :=
    signedSmallWeight_primeSupported true P D ε τ.length
  have hψb:BoundedOne ψ:=by
    unfold ψ signedSmallWeight
    split
    · exact upperSmallWeight_boundedOne P D ε
    · exact lowerSmallWeight_boundedOne P D ε
  have hψs:SupportedAt ψ S:=by
    unfold ψ signedSmallWeight
    split
    · exact upperSmallWeight_supportedAt P D ε
    · exact lowerSmallWeight_supportedAt P D ε
  have hprefix:=admissible_dilated_prefix hadm hε'
  rw [show D^(1+ε^9) = Q/S*R from hMR.symm] at hprefix
  have h:=chenSplit_boxes τ (geometricPrimeBox P D ε (ε^9))
    (fun i => geometricLower D ε (ε^9) i ^ (1+ε^9)) (geometricSmallPrimes P D ε) ψ
    hS₀.le hM hR (fun i _ => rpow_nonneg (zero_le_one.trans (geometricLower_one_le hD' hε' i)) _)
    (fun i _ p hp _ => (geometricPrimeBox_upper P hD₀.le i p hp).le)
    (Y:=D^(ε^2)) (fun i _ p hp => by
      have hl:=geometricLower_monotone (ε:=ε) hD' hε' (Nat.zero_le i)
      have hb:D^(ε^2) ≤ geometricLower D ε (ε^9) i:=by
        simpa only [geometricLower,pow_zero,mul_one] using hl
      exact hb.trans ((mem_geometricPrimeBox _ _ _ _ _ _).mp hp).2.2.1)
    (fun _ _ _ _ hne => geometricPrimeBox_disjoint P hD' hε' hne)
    (geometricSmallPrimes_disjoint P hD' hε' _) hψ hψb hψs hprefix
  rw [mul_div_cancel₀ _ hS₀.ne'] at h
  obtain ⟨f,g,hf,hf',hg,hg',hy,he⟩:=h
  let c:=(-1:ℝ)^τ.length
  have hca : |c| = 1:=by simp [c]
  refine ⟨c • f,g,?_,supportedAt_smul _ hf',hg,hg',hy,?_⟩
  · intro n
    simpa only [ArithmeticFunction.smul_map,smul_eq_mul,abs_mul,hca,one_mul] using hf n
  · change c • (ψ*boxProduct _ _ _) = _
    rw [he,smul_mul_assoc]
theorem chenSplit_external {L ε Q R:ℝ} (hD:2 ≤ externalInternalLevel L ε)
    (hε:0 < ε) (hε8:ε < 1/8) (hQ:1 ≤ Q) (hR:1 ≤ R) (hRQ:R ≤ Q)
    (hqr:Q*R = L) (v:ℝ) {τ:List ℕ} (hτ:τ ∈ switchedSieveTags L ε v) :
    ChenRoughSplit Q R ((externalInternalLevel L ε)^(ε^2)) (switchedSieveWeight L ε v τ):=by
  have hL:0 ≤ L:=hqr ▸ mul_nonneg (zero_le_one.trans hQ) (zero_le_one.trans hR)
  have he:=hqr.trans (externalInternalLevel_level hL hε hε8).symm
  unfold switchedSieveTags externalTags at hτ
  unfold switchedSieveWeight externalTerm
  by_cases hv:v ≤ sqrt (externalInternalLevel L ε)
  · rw [if_pos hv] at hτ ⊢
    exact chenSplit_signed hD hε hε8 hQ hR hRQ he _ τ (mem_filter.mp hτ).2.1
  · simp only [if_neg hv,if_true] at hτ ⊢
    exact chenSplit_signed hD hε hε8 hQ hR hRQ he _ τ (mem_filter.mp hτ).2.1
end H1Tail
end
end
section
noncomputable section
open Finset Real Filter H1AWu H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail
theorem chenIntDyad_card (i:ℕ):((chenIntDyad i).card:ℝ) = (2:ℝ)^i:=by
  unfold chenIntDyad
  rw [Nat.card_Ico,show 2*2^i-2^i = (2:ℕ)^i by omega]
  push_cast
  rfl
theorem chenIntDyad_mem_real {i m:ℕ} (hm:m ∈ chenIntDyad i) :
    (m:ℝ) ∈ Set.Icc ((2:ℝ)^i) (2*2^i):=by
  obtain ⟨h₁,h₂⟩:=mem_Ico.mp hm
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂.le⟩
end H1Tail
end
end
section
noncomputable section
open Finset Real Filter H1AWu H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail
theorem chenSignedBound_swap {i j:ℕ} {F:ℕ → ℝ} {K:ℝ}
    (h:ChenSignedBound (chenIntDyad i) (chenIntDyad j) (fun m n => F (m*n)) K) :
    ChenSignedBound (chenIntDyad j) (chenIntDyad i) (fun m n => F (m*n)) K:=by
  intro u v hu hv
  rw [sum_comm]
  simpa only [mul_comm (v _) (u _),Nat.mul_comm] using h v u hv hu
theorem chenIntegerBound_ordered {x κ t:ℝ} {F:ℕ → ℝ} {K:ℝ}
    (h : ∀ i j:ℕ,j ≤ i → ChenLiDyad x κ t ((2:ℝ)^j) →
      x ≤ 4*((2:ℝ)^i*2^j) → (2:ℝ)^i*2^j ≤ 3*x →
      ChenSignedBound (chenIntDyad i) (chenIntDyad j) (fun m n => F (m*n)) K) :
    ChenIntegerBound x κ t F K:=by
  intro i j hs hlo hhi
  rcases le_total j i with hij|hij
  · rw [min_eq_right hij] at hs
    exact h i j hij hs hlo hhi
  · rw [min_eq_left hij] at hs
    rw [mul_comm ((2:ℝ)^i)] at hlo hhi
    exact chenSignedBound_swap (h j i hij hs hlo hhi)
end H1Tail
end
end
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.Linnik
open scoped Classical
namespace H1Tail
variable {X Q R U T z Y : ℝ} {m N q p r : ℕ} {B : Finset ℕ}
theorem chenPrimeFactors_card {r:ℕ} (hr:0 < r) :
    r.primeFactors.card ≤ r.divisors.card:=by
  exact card_le_card (fun p hp => Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp,hr.ne'⟩)
theorem chenCommonPrime {r s:ℕ} (hr:0 < r) (h : ¬r.Coprime s) :
    ∃ p ∈ r.primeFactors,p ∣ s:=by
  have hn:r.gcd s ≠ 1:=h
  obtain ⟨p,hp,hg⟩:=Nat.exists_prime_and_dvd hn
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hg.trans (Nat.gcd_dvd_left ..),hr.ne'⟩,
    hg.trans (Nat.gcd_dvd_right ..)⟩
end H1Tail
end
end
section
noncomputable section
open Finset Real H1AWu H1Transfer Filter
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail
theorem eventually_chenRow_cap {a:ℝ} (ha:0 < a) :
    ∀ᶠ x:ℝ in atTop,1+log (x^2) ≤ x^a ∧
      ∀ n:ℕ,(n:ℝ) ≤ x^2 → (n.divisors.card:ℝ) ≤ x^a:=by
  obtain ⟨C,hC,hτ⟩:=H1Tail.TypeIII.fouvryTau_log_rpow_of_cap 2 0 (A:=1)
    (K:=1) (d:=2) (by norm_num) (half_pos ha) (by norm_num) (by norm_num)
  have hlog:=(isLittleO_log_rpow_rpow_atTop (1:ℝ) ha).bound (by norm_num:(0:ℝ) < 1/4)
  filter_upwards [eventually_ge_atTop (1:ℝ),hlog,(tendsto_rpow_atTop ha).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (half_pos ha)).eventually_ge_atTop C] with x hx hl h₂ h₁
  have hx₀:=zero_lt_one.trans_le hx
  constructor
  · rw [rpow_one,norm_eq_abs,norm_eq_abs,abs_of_nonneg (log_nonneg hx),
      abs_of_nonneg (rpow_nonneg hx₀.le _)] at hl
    rw [log_pow]
    push_cast
    linarith only [hl,h₂]
  · intro n hn
    by_cases hz:n = 0
    · simp only [hz,Nat.divisors_zero,card_empty,Nat.cast_zero]
      positivity
    have hn':(n:ℝ) ≤ 1*x^(2:ℝ):=by rw [one_mul,rpow_two]; exact hn
    have h:(n.divisors.card:ℝ) ≤ C*x^(a/2):=by
      simpa only [fouvryTau_two,rpow_one,pow_zero,mul_one] using hτ hx (Nat.pos_of_ne_zero hz) hn'
    exact h.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity:0 ≤ x^(a/2))).trans_eq
      (by rw [← rpow_add hx₀,add_halves]))
end H1Tail
end
end
section
noncomputable section
open Finset Real H1AWu H1Transfer
open BombieriVinogradov.LargeSieve
open scoped Classical
namespace H1Tail
def chenHit (d n:ℕ):ℝ:=if n%d = 2%d then 1 else 0
def chenUnitAverage (r n:ℕ):ℝ:=(if n.Coprime r then 1 else 0)/(r.totient:ℝ)
def chenCentered (q r n:ℕ):ℝ:=chenHit (q*r) n-chenUnitAverage r n*chenHit q n
theorem chenSmallDivisor {H Y:ℝ} (hY:H < Y) {r:ℕ} (hr:0 < r)
    (hrough : ∀ p ∈ r.primeFactors,Y ≤ (p:ℝ)) {c q:ℕ} (hc:0 < c) (hch:(c:ℝ) ≤ H)
    (hd:c ∣ q*r):c ∣ q:=by
  have h:r.Coprime c:=by
    by_contra hh
    obtain ⟨p,hp,hpc⟩:=chenCommonPrime hr hh
    exact hY.not_ge ((hrough p hp).trans ((Nat.cast_le.mpr (Nat.le_of_dvd hc hpc)).trans hch))
  exact h.symm.dvd_of_dvd_mul_right hd
theorem chenSmallPart_rough {H Y:ℝ} (hY:H < Y) {q r:ℕ}
    (hq:0 < q) (hr:0 < r) (hrough : ∀ p ∈ r.primeFactors,Y ≤ (p:ℝ)) (n:ℕ) :
    chenSmallPart (q*r) H n = if n.Coprime r then chenSmallPart q H n else 0:=by
  by_cases hn:n.Coprime r
  · rw [if_pos hn]
    have hh:n.Coprime (q*r) ↔ n.Coprime q:=Nat.coprime_mul_iff_right.trans (and_iff_left hn)
    simp only [chenSmallPart,chenPrimitiveTerm,chenMaskedCharacter,hh]
    symm
    apply sum_subset (Nat.divisors_subset_of_dvd (Nat.mul_pos hq hr).ne' (dvd_mul_right q r))
    intro c hc hnq
    exact if_neg (fun h => hnq (Nat.mem_divisors.mpr
      ⟨chenSmallDivisor hY hr hrough (Nat.pos_of_mem_divisors hc) h (Nat.dvd_of_mem_divisors hc),hq.ne'⟩))
  · simp [chenSmallPart,chenPrimitiveTerm,chenMaskedCharacter,Nat.coprime_mul_iff_right,hn]
theorem chenHighModulus_rough {H Y:ℝ} (hY:H < Y) {q r:ℕ}
    (hq:0 < q) (hr:0 < r) (hqo:Nat.Coprime 2 q) (hro:Nat.Coprime 2 r)
    (hqr:q.Coprime r) (hrough : ∀ p ∈ r.primeFactors,Y ≤ (p:ℝ)) (n:ℕ) :
    chenHighModulus H (q*r) n =
      chenCentered q r n+chenUnitAverage r n*chenHighModulus H q n:=by
  rw [chenHighModulus,chenHighModulus,chenLargePart_eq (Nat.mul_pos hq hr) (hqo.mul_right hro),
    chenLargePart_eq hq hqo,chenSmallPart_rough hY hq hr hrough,
    Nat.totient_mul hqr,Nat.cast_mul,chenCentered,chenUnitAverage,chenHit,chenHit]
  simp only [Nat.coprime_mul_iff_right,div_eq_mul_inv,mul_inv]
  split_ifs <;> first | ring1 | tauto
end H1Tail
end
end
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.Linnik
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace H1Tail
theorem chenProper_rough {Y:ℝ} (hY:0 < Y) {d r:ℕ} (hr:0 < r)
    (hy : ∀ p ∈ r.primeFactors,Y ≤ (p:ℝ)) (hd:d ∣ r) (hne:d ≠ r) :
    (d:ℝ) ≤ (r:ℝ)/Y:=by
  have hx:r/d ≠ 1:=by
    intro h
    exact hne (by simpa only [h,mul_one] using Nat.mul_div_cancel' hd)
  obtain ⟨p,hp,hdp⟩:=Nat.exists_prime_and_dvd hx
  have hpr:p ∣ r:=hdp.trans (Nat.div_dvd_of_dvd hd)
  have hle:=(hy p (Nat.mem_primeFactors.mpr ⟨hp,hpr,hr.ne'⟩)).trans
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hr hd)
      (Nat.pos_of_dvd_of_pos hd hr)) hdp))
  apply (le_div_iff₀ hY).mpr
  exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg d)).trans_eq
    (by exact_mod_cast Nat.mul_div_cancel' hd)
theorem chenTotient_rough {Y:ℝ} (hY:0 < Y) {r:ℕ} (hr:0 < r)
    (hy : ∀ p ∈ r.primeFactors,Y ≤ (p:ℝ)) :
    (r:ℝ)-r.totient ≤ (r.divisors.card:ℝ)*(r/Y):=by
  have hid:(r:ℝ) = ∑ d ∈ r.divisors,(d.totient:ℝ):=by exact_mod_cast (Nat.sum_totient r).symm
  have hr':=Nat.mem_divisors.mpr (show r ∣ r ∧ r ≠ 0 from ⟨dvd_refl _,hr.ne'⟩)
  have hsum:(r:ℝ)-r.totient = ∑ d ∈ r.divisors.erase r,(d.totient:ℝ):=by
    rw [sub_eq_iff_eq_add,Finset.sum_erase_add _ _ hr']
    exact hid
  rw [hsum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (erase_subset r r.divisors))) (by positivity:0 ≤ (r:ℝ)/Y))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hd
  obtain ⟨hne,hmem⟩:=mem_erase.mp hd
  exact (Nat.cast_le.mpr (Nat.totient_le d)).trans
    (chenProper_rough hY hr hy (Nat.dvd_of_mem_divisors hmem) hne)
theorem chenUnitAverage_rough {Y:ℝ} (hY:0 < Y) {n r:ℕ} (hn:0 < n) (hr:0 < r)
    (hy : ∀ p ∈ r.primeFactors,Y ≤ (p:ℝ)) :
    |chenUnitAverage r n-1/(r:ℝ)| ≤
      (r.divisors.card:ℝ)/Y*(1/(r.totient:ℝ))+
        ∑ p ∈ n.primeFactors,if Y ≤ (p:ℝ) ∧ p ∣ r then 1/(r:ℝ) else 0:=by
  have hr':(0:ℝ) < r:=Nat.cast_pos.mpr hr
  have hφ:(0:ℝ) < r.totient:=Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)
  rw [chenUnitAverage]
  by_cases hc:n.Coprime r
  · rw [if_pos hc,abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hφ
      (Nat.cast_le.mpr (Nat.totient_le r))))]
    refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg (fun _ _ => by split_ifs <;> positivity)))
    calc
      _ = ((r:ℝ)-r.totient)/(r*r.totient:ℝ):=by field_simp
      _ ≤ ((r.divisors.card:ℝ)*(r/Y))/(r*r.totient:ℝ) :=
        div_le_div_of_nonneg_right (chenTotient_rough hY hr hy) (by positivity)
      _ = _ := by field_simp
  · obtain ⟨p,hp,hpr⟩:=chenCommonPrime hn hc
    have hp':=Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hpr,hr.ne'⟩
    rw [if_neg hc,zero_div,zero_sub,abs_neg,abs_of_pos (by positivity:0 < 1/(r:ℝ))]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine le_trans ?_ (single_le_sum (f:=fun p:ℕ =>
      if Y ≤ (p:ℝ) ∧ p ∣ r then 1/(r:ℝ) else 0) (fun _ _ => by split_ifs <;> positivity) hp)
    rw [if_pos ⟨hy p hp',hpr⟩]
end H1Tail
end
end
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.Linnik
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace H1Tail
theorem chenPrimeAverage {Y:ℝ} (hY:0 < Y) {X:ℕ} {S:Finset ℕ}
    (hs:S ⊆ Icc 1 X) {n:ℕ} (hn:0 < n) :
    (∑ r ∈ S, ∑ p ∈ n.primeFactors,if Y ≤ (p:ℝ) ∧ p ∣ r then 1/(r:ℝ) else 0) ≤
      (n.divisors.card:ℝ)*(commonHarmonic X/Y):=by
  have hX:=commonHarmonic_nonneg X
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (chenPrimeFactors_card hn))
    (by positivity:0 ≤ commonHarmonic X/Y))
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  by_cases hpy:Y ≤ (p:ℝ)
  · have hp₀:=(Nat.prime_of_mem_primeFactors hp).pos
    simp only [hpy,true_and]
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by split_ifs <;> positivity)).trans ?_
    exact (sum_one_div_multiples_le X p hp₀).trans (div_le_div_of_nonneg_left hX hY hpy)
  · simp only [hpy,false_and,if_false,sum_const_zero]
    positivity
theorem chenDensity_sum {Y T:ℝ} (hY:0 < Y) (hT:1 ≤ T) {X:ℕ}
    (hlog:1+log X ≤ T) (hX:1 ≤ X) (hτ : ∀ m ≤ X,(m.divisors.card:ℝ) ≤ T)
    {S:Finset ℕ} (hs:S ⊆ Icc 1 X) {n:ℕ} (hn:0 < n) (hnX:n ≤ X)
    {g:ArithmeticFunction ℝ} (hg:BoundedOne g) (hy:ChenRough Y g) :
    (∑ r ∈ S, |g r| * |chenUnitAverage r n-1/(r:ℝ)|) ≤ 2*T^3/Y:=by
  have ht:=zero_le_one.trans hT
  have hh:commonHarmonic X ≤ T :=
    (BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log X).trans hlog
  have hφ:(∑ r ∈ S,1/(r.totient:ℝ)) ≤ T^2:=by
    have h₀:(1:ℝ) ≤ X:=by exact_mod_cast hX
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
    exact (BombieriVinogradov.sum_one_div_totient_le_one_add_log_sq X).trans
      (pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg h₀)) hlog _)
  calc
    _ ≤ ∑ r ∈ S,(T/Y*(1/(r.totient:ℝ))+
        ∑ p ∈ n.primeFactors,if Y ≤ (p:ℝ) ∧ p ∣ r then 1/(r:ℝ) else 0):=by
      apply sum_le_sum
      intro r hr
      obtain ⟨hr₀,hrx⟩:=mem_Icc.mp (hs hr)
      by_cases hgr:g r = 0
      · rw [hgr,abs_zero,zero_mul]
        exact add_nonneg (by positivity) (sum_nonneg (fun _ _ => by split_ifs <;> positivity))
      refine (mul_le_of_le_one_left (abs_nonneg _) (hg r)).trans ?_
      refine (chenUnitAverage_rough hY hn hr₀ (hy r hgr)).trans ?_
      exact add_le_add (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hτ _ hrx) hY.le) (by positivity)) le_rfl
    _ ≤ T/Y*T^2+T*(T^2/Y):=by
      rw [sum_add_distrib,← mul_sum]
      have hhh:commonHarmonic X ≤ T^2:=hh.trans (by nlinarith only [hT])
      exact add_le_add (mul_le_mul_of_nonneg_left hφ (by positivity))
        ((chenPrimeAverage hY hs hn).trans (mul_le_mul (hτ _ hnX)
          (div_le_div_of_nonneg_right hhh hY.le) (div_nonneg (commonHarmonic_nonneg _) hY.le) ht))
    _ = _ := by ring
theorem chenHit_sum {S:Finset ℕ} {n:ℕ} (hn:2 < n) :
    (∑ q ∈ S, |chenHit q n|) ≤ ((n-2).divisors.card:ℝ):=by
  let T:=S.filter (fun q => n%q = 2%q)
  have hT:T ⊆ (n-2).divisors:=by
    intro q hq
    have he:n ≡ 2 [MOD q]:=(mem_filter.mp hq).2
    exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' hn.le).mp he.symm,(Nat.sub_pos_of_lt hn).ne'⟩
  have he (q:ℕ) : |chenHit q n| = (if n%q = 2%q then (1:ℝ) else 0):=by
    unfold chenHit
    split_ifs <;> simp
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card hT)
end H1Tail
end
end
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.CharacterBilinear
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace H1Tail
def chenFirstKernel (Q z H:ℝ) (f:ℕ → ℝ) (n:ℕ):ℝ :=
  ∑ q ∈ switchedSupportedModuli Q z,f q*chenHighModulus H q n
def chenKeepUnit (r:ℕ) (v:ℕ → ℝ) (n:ℕ):ℝ:=if n.Coprime r then v n else 0
theorem chenKeepUnit_le {A:Finset ℕ} {v:ℕ → ℝ} (hv : ∀ n ∈ A, |v n| ≤ 1)
    (r:ℕ) : ∀ n ∈ A, |chenKeepUnit r v n| ≤ 1:=by
  intro n hn
  unfold chenKeepUnit
  split_ifs
  · exact hv n hn
  · norm_num
theorem chenKeepUnit_bil (A B:Finset ℕ) (u v F:ℕ → ℝ) (r:ℕ) :
    chenBil A B u v (fun n => chenUnitAverage r n*F n) =
      (1/(r.totient:ℝ))*chenBil A B (chenKeepUnit r u) (chenKeepUnit r v) F:=by
  simp only [chenBil,chenUnitAverage,chenKeepUnit,mul_sum,Nat.coprime_mul_iff_left]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  split_ifs <;> first | ring1 | tauto
theorem chenFirstKernel_le {A B:Finset ℕ} {M N:ℕ} (u v:ℕ → ℝ)
    (hA:A ⊆ Icc 1 M) (hB:B ⊆ Icc 1 N)
    {Q z x H U:ℝ} (hQ:Q ≤ x) (hH:1 ≤ H) (hHU:H ≤ U)
    (hQU:Q ≤ U) {f:ℕ → ℝ} (hf : ∀ q, |f q| ≤ 1) :
    |chenBil A B u v (chenFirstKernel Q z H f)| ≤
      (1+log ⌊x⌋₊)^2 * tailMajorant (chenExtend A u) (chenExtend B v) M N ⌊H⌋₊ ⌊U⌋₊ := by
  have hR:1 ≤ ⌊H⌋₊ := Nat.le_floor (by exact_mod_cast hH)
  have hsub:switchedSupportedModuli Q z ⊆ Icc 1 ⌊x⌋₊ := by
    intro d hd
    obtain ⟨hpos,hle⟩:=mem_Icc.mp (mem_filter.mp (switchedSupportedModuli_subset Q z hd)).1
    exact mem_Icc.mpr ⟨hpos,hle.trans (Nat.floor_mono hQ)⟩
  refine le_trans ?_ (chenBandMass_le _ _ _ _ _ _ _ hR (Nat.floor_mono hHU))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => chenBandMass_nonneg ..))
  unfold chenFirstKernel
  rw [chenBil_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro q hq
  have hq₀:0 < q:=(mem_Icc.mp (hsub hq)).1
  have hb:=chenBil_band u v hA hB hq₀ (zero_le_one.trans hH) hHU
  simp only [chenLargePart_zero ((mem_filter.mp hq).2.trans hQU),sub_zero] at hb
  unfold chenHighModulus
  rw [chenBil_mul,chenBil_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity:0 ≤ 1/(q.totient:ℝ))]
  exact (mul_le_of_le_one_left (by positivity) (hf q)).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))
theorem chenFirstKernel_dyad {x H Q z:ℝ} (hx:1 ≤ x) (hl:1 ≤ log x)
    (hH:1 ≤ H) (hHU:H ≤ sqrt x/H) (hQ:Q ≤ x) (hQU:Q ≤ sqrt x/H)
    {i j:ℕ} (hm:(H*log x)^2 ≤ 2*(2:ℝ)^i) (hn:(H*log x)^2 ≤ 2*(2:ℝ)^j)
    (hp:(2:ℝ)^i*2^j ≤ 3*x)
    {f u v:ℕ → ℝ} (hf : ∀ q, |f q| ≤ 1) (hu : ∀ m ∈ chenIntDyad i, |u m| ≤ 1)
    (hv : ∀ n ∈ chenIntDyad j, |v n| ≤ 1) :
    |chenBil (chenIntDyad i) (chenIntDyad j) u v (chenFirstKernel Q z H f)| ≤
      (2*log x)^2*(6048*x/H):=by
  have htail:=chenMedium_tail (M:=2*2^i) (N:=2*2^j) (chenExtend_norm hu) (chenExtend_norm hv)
    hx hl hH hHU (by push_cast; exact hm) (by push_cast; exact hn)
      (by push_cast; linarith only [hp])
  have hfx:1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hfx':(1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hfx
  have hle:=log_le_log (zero_lt_one.trans_le hfx') (Nat.floor_le (zero_le_one.trans hx))
  have hpow:=pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg hfx'))
    (show 1+log (⌊x⌋₊:ℝ) ≤ 2*log x by linarith only [hl,hle]) 2
  refine (chenFirstKernel_le u v (chenIntDyad_subset i) (chenIntDyad_subset j)
      hQ hH hHU hQU hf).trans ?_
  refine (mul_le_mul_of_nonneg_left htail (sq_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_right hpow (div_nonneg (by positivity) (zero_le_one.trans hH))
end H1Tail
end
end
section
noncomputable section
open Finset Real H1AWu H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace H1Tail
def chenRestrict (f:ℕ → ℝ) (r q:ℕ):ℝ:=if q.Coprime r then f q else 0
def chenFirstLift (Q R z H:ℝ) (f g:ℕ → ℝ) (n:ℕ):ℝ :=
  ∑ r ∈ switchedSupportedModuli R z,g r*(chenUnitAverage r n*chenFirstKernel Q z H (chenRestrict f r) n)
def chenCenterSum (Q R z:ℝ) (f g:ℕ → ℝ) (n:ℕ):ℝ :=
  ∑ q ∈ switchedSupportedModuli Q z, ∑ r ∈ switchedSupportedModuli R z,
    if q.Coprime r then f q*g r*chenCentered q r n else 0
theorem weightedCenterSum_eq {Q R z H Y:ℝ} {W:ArithmeticFunction ℝ} (hQ:1 ≤ Q) (hR:1 ≤ R)
    (hY:H < Y) {f g:ArithmeticFunction ℝ} (hf:SupportedAt f Q) (hg:SupportedAt g R)
    (hrough:ChenRough Y g) (hw:W = f*g) (n:ℕ) :
    weightedHigh (Q*R) z H W n =
      chenCenterSum Q R z f g n+chenFirstLift Q R z H f g n:=by
  have he:weightedHigh (Q*R) z H W n = ∑ q ∈ switchedSupportedModuli Q z,
      ∑ r ∈ switchedSupportedModuli R z,
        if q.Coprime r then f q*g r*chenHighModulus H (q*r) n else 0:=by
    rw [weightedHigh,hw]
    simpa only [chenHighModulus,mul_assoc] using
      chenFactorExpand hQ hR hf hg z (fun d => chenHighModulus H d n)
  rw [he,chenFirstLift,chenCenterSum]
  simp only [chenFirstKernel,mul_sum]
  rw [sum_comm (s:=switchedSupportedModuli R z) (t:=switchedSupportedModuli Q z),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  obtain ⟨hq,hqo⟩:=mem_filter.mp (switchedSupportedModuli_subset _ _ hq)
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  obtain ⟨hr,hro⟩:=mem_filter.mp (switchedSupportedModuli_subset _ _ hr)
  by_cases hgr:g r = 0
  · simp [hgr]
  by_cases hqr:q.Coprime r
  · simp only [chenRestrict,if_pos hqr,chenHighModulus_rough hY (mem_Icc.mp hq).1
      (mem_Icc.mp hr).1 hqo hro hqr (hrough r hgr)]
    ring
  · simp [chenRestrict,hqr]
theorem chenFirstLift_dyad {x H Q R z:ℝ} (hx:1 ≤ x) (hl:1 ≤ log x)
    (hH:1 ≤ H) (hHU:H ≤ sqrt x/H) (hQ:Q ≤ x) (hR:R ≤ x) (hQU:Q ≤ sqrt x/H)
    {i j:ℕ} (hm:(H*log x)^2 ≤ 2*(2:ℝ)^i) (hn:(H*log x)^2 ≤ 2*(2:ℝ)^j)
    (hp:(2:ℝ)^i*2^j ≤ 3*x)
    {f g u v:ℕ → ℝ} (hf : ∀ q, |f q| ≤ 1) (hg : ∀ r, |g r| ≤ 1)
    (hu : ∀ m ∈ chenIntDyad i, |u m| ≤ 1) (hv : ∀ n ∈ chenIntDyad j, |v n| ≤ 1) :
    |chenBil (chenIntDyad i) (chenIntDyad j) u v (chenFirstLift Q R z H f g)| ≤
      4*(log x)^2*((2*log x)^2*(6048*x/H)):=by
  have hH₀:=zero_lt_one.trans_le hH
  unfold chenFirstLift
  rw [chenBil_sum]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (chenSupported_totient_le (v:=z) hl hx hR) (by positivity:0 ≤ (2*log x)^2*(6048*x/H))))
  rw [sum_mul]
  apply sum_le_sum
  intro r hr
  rw [chenBil_mul,chenKeepUnit_bil,abs_mul,abs_mul,
    abs_of_nonneg (by positivity:0 ≤ 1/(r.totient:ℝ))]
  refine (mul_le_of_le_one_left (by positivity) (hg r)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hf' (q:ℕ) : |chenRestrict f r q| ≤ 1:=by
    unfold chenRestrict
    split_ifs
    · exact hf q
    · norm_num
  exact chenFirstKernel_dyad hx hl hH hHU hQ hQU hm hn hp hf'
    (chenKeepUnit_le hu r) (chenKeepUnit_le hv r)
end H1Tail
end
end
section
noncomputable section
open Finset Real H1AWu H1Transfer Filter
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail
def chenPlain (q r k n:ℕ):ℝ :=
  chenHit (q*r) n-(if k.Coprime r then 1/(r:ℝ) else 0)*chenHit q n
def chenPlainSum (Q R z:ℝ) (f g:ℕ → ℝ) (k n:ℕ):ℝ :=
  ∑ q ∈ switchedSupportedModuli Q z, ∑ r ∈ switchedSupportedModuli R z,
    if q.Coprime r then f q*g r*chenPlain q r k n else 0
theorem chenCenterSum_plain_le {Y T:ℝ} (hY:0 < Y) (hT:1 ≤ T) {X:ℕ}
    (hlog:1+log X ≤ T) (hX:1 ≤ X) (hτ : ∀ m ≤ X,(m.divisors.card:ℝ) ≤ T)
    {Q R z:ℝ} (hR:⌊R⌋₊ ≤ X) {k n:ℕ} (hk:k ∣ n) (hn:2 < n) (hnX:n ≤ X)
    {f g:ArithmeticFunction ℝ} (hf:BoundedOne f) (hg:BoundedOne g) (hy:ChenRough Y g) :
    |chenCenterSum Q R z f g n-chenPlainSum Q R z f g k n| ≤ 2*T^4/Y:=by
  let S:=switchedSupportedModuli R z
  let V:=switchedSupportedModuli Q z
  have ht:=zero_le_one.trans hT
  have hs:S ⊆ Icc 1 X:=by
    intro r hr
    obtain ⟨hr₀,hrx⟩:=mem_Icc.mp (mem_filter.mp (switchedSupportedModuli_subset R z hr)).1
    exact mem_Icc.mpr ⟨hr₀,hrx.trans hR⟩
  have h₁:=(chenHit_sum (S:=V) hn).trans (hτ _ ((Nat.sub_le _ _).trans hnX))
  have h₂:=chenDensity_sum hY hT hlog hX hτ hs (by omega:0 < n) hnX hg hy
  refine le_trans ?_ ((mul_le_mul h₁ h₂ (sum_nonneg (fun _ _ => by positivity)) ht).trans_eq (by ring))
  unfold chenCenterSum chenPlainSum
  rw [← sum_sub_distrib,sum_mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro q hq
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro r hr
  split_ifs
  · by_cases hc:k.Coprime r
    swap
    · have hn' : ¬n.Coprime r:=fun h => hc (h.of_dvd_left hk)
      simp only [chenCentered,chenPlain,chenUnitAverage,if_neg hc,if_neg hn',zero_div,sub_self,abs_zero]
      positivity
    have he:chenCentered q r n-chenPlain q r k n =
        -(chenUnitAverage r n-1/(r:ℝ))*chenHit q n:=by rw [chenCentered,chenPlain,if_pos hc]; ring
    rw [← mul_sub,he,abs_mul,abs_mul,abs_mul,abs_neg]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (hf q))
      (by positivity)).trans_eq (by ring)
  · rw [sub_zero,abs_zero]
    positivity
theorem eventually_chenCenterSum_plain {γ:ℝ} (hγ:0 < γ) :
    ∀ᶠ x:ℝ in atTop, ∀ {Y Q R z:ℝ},x^γ ≤ Y → R ≤ x →
    ∀ {f g:ArithmeticFunction ℝ},BoundedOne f → BoundedOne g → ChenRough Y g →
    ∀ {k n:ℕ},k ∣ n → 2 < n → (n:ℝ) ≤ x^2 →
      |chenCenterSum Q R z f g n-chenPlainSum Q R z f g k n| ≤ 2/x^(γ/2):=by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_chenRow_cap
    (show 0 < γ/8 by positivity)] with x hx hcap
  intro Y Q R z hY hR f g hf hg hy k n hk hn hnX
  have hx₀:=zero_lt_one.trans_le hx
  have hX:1 ≤ ⌊x^2⌋₊ := Nat.le_floor (by simpa using (one_le_pow₀ hx:1 ≤ x^2))
  have hX':(1:ℝ) ≤ ⌊x^2⌋₊ := by exact_mod_cast hX
  have hlog:=(add_le_add le_rfl (log_le_log (zero_lt_one.trans_le hX')
    (Nat.floor_le (sq_nonneg x)))).trans hcap.1
  have hτ (m:ℕ) (hm:m ≤ ⌊x^2⌋₊) :=
    hcap.2 m ((Nat.cast_le.mpr hm).trans (Nat.floor_le (sq_nonneg x)))
  have ht:1 ≤ x^(γ/8):=one_le_rpow hx (by positivity)
  have hR':=Nat.floor_mono (hR.trans (by nlinarith only [hx]:x ≤ x^2))
  refine (chenCenterSum_plain_le ((rpow_pos_of_pos hx₀ _).trans_le hY)
    ht hlog hX hτ hR' hk hn (Nat.le_floor hnX) hf hg hy).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hY).trans_eq ?_
  rw [← rpow_natCast _ 4,← rpow_mul hx₀.le,show (γ/8)*((4:ℕ):ℝ) = γ/2 by push_cast; ring,
    show x^γ = x^(γ/2)*x^(γ/2) by rw [← rpow_add hx₀,add_halves]]
  field_simp
end H1Tail
end
end
section
noncomputable section
open Finset Real H1AWu H1Transfer H1Head.Pascadi TwinH2.PrimeConditions
open scoped Classical
namespace H1Tail
def ChenSifted (Y:ℝ) (n:ℕ):Prop := ∀ p:ℕ,p.Prime → p ∣ n → Y ≤ (p:ℝ)
def chenSift (Y:ℝ) (F:ℕ → ℝ) (n:ℕ):ℝ:=if ChenSifted Y n then F n else 0
theorem chenSifted_mul (Y:ℝ) (m n:ℕ) :
    ChenSifted Y (m*n) ↔ ChenSifted Y m ∧ ChenSifted Y n:=by
  constructor
  · intro h
    exact ⟨fun p hp hd => h p hp (hd.trans (dvd_mul_right m n)),
      fun p hp hd => h p hp (hd.trans (dvd_mul_left n m))⟩
  · intro h p hp hd
    exact (hp.dvd_mul.mp hd).elim (h.1 p hp) (h.2 p hp)
theorem chenSifted_prime {Y:ℝ} {p:ℕ} (hp:p.Prime) (hy:Y ≤ (p:ℝ)) :
    ChenSifted Y p:=by
  intro r hr hd
  rwa [(Nat.prime_dvd_prime_iff_eq hr hp).mp hd]
theorem chenSifted_prod {Y:ℝ} {l:List ℕ} (h : ∀ p ∈ l,p.Prime ∧ Y ≤ (p:ℝ)) :
    ChenSifted Y l.prod:=by
  induction l with
  | nil =>
    intro p hp hd
    exact (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | cons p l ih =>
    obtain ⟨hp,hy⟩:=h p List.mem_cons_self
    rw [List.prod_cons,chenSifted_mul]
    exact ⟨chenSifted_prime hp hy,ih (fun r hr => h r (List.mem_cons_of_mem _ hr))⟩
theorem chenSifted_ordered {x Y:ℝ} {boxes:List (Finset ℕ)}
    (hb : ∀ R ∈ boxes, ∀ p ∈ R,p.Prime ∧ Y ≤ (p:ℝ))
    {R Q N:Finset ℕ} (hr : ∀ p ∈ R,p.Prime ∧ Y ≤ (p:ℝ))
    (hq : ∀ p ∈ Q,p.Prime ∧ Y ≤ (p:ℝ)) (hn : ∀ n ∈ N,0 < n) (F:ℕ → ℝ) :
    chenOrderedCell boxes R R R Q N x F = chenOrderedCell boxes R R R Q N x (chenSift Y F):=by
  unfold chenOrderedCell
  refine sum_congr rfl (fun l hl => sum_congr rfl (fun p hp => sum_congr rfl
    (fun q hq' => sum_congr rfl (fun r hr' => sum_congr rfl (fun m hm => sum_congr rfl
      (fun n hn' => ?_))))))
  have hl':ChenSifted Y l.prod:=by
    apply chenSifted_prod
    intro a ha
    obtain ⟨S,hS,ha'⟩:=primeBoxRepresentations_mem_box hl ha
    exact hb S hS a ha'
  have harr {a:ℕ} (ha:a ∈ R):=chenSifted_prime (hr a ha).1 (hr a ha).2
  have hm':=chenSifted_prime (hq m hm).1 (hq m hm).2
  unfold chenCrossTerm
  split_ifs with hc
  · have hn'':ChenSifted Y n:=by
      intro a ha had
      have hqa:q ≤ a:=hc.2.2.1 a (Nat.mem_primeFactors.mpr ⟨ha,had,(hn n hn').ne'⟩)
      exact (hr q hq').2.trans (Nat.cast_le.mpr hqa)
    have hprod:ChenSifted Y (l.prod*(p*q*r)*m*n):=by
      simp only [chenSifted_mul]
      exact ⟨⟨⟨hl',⟨⟨harr hp,harr hq'⟩,harr hr'⟩⟩,hm'⟩,hn''⟩
    exact (if_pos hprod).symm
  · rfl
theorem chenSift_le {Y:ℝ} {A:Finset ℕ} {u:ℕ → ℝ} (hu : ∀ n ∈ A, |u n| ≤ 1) :
    ∀ n ∈ A, |chenSift Y u n| ≤ 1:=by
  intro n hn
  unfold chenSift
  split_ifs
  · exact hu n hn
  · norm_num
theorem chenSift_bil (Y:ℝ) (A B:Finset ℕ) (u v F:ℕ → ℝ) :
    chenBil A B u v (chenSift Y F) = chenBil A B (chenSift Y u) (chenSift Y v) F:=by
  simp only [chenBil,chenSift,chenSifted_mul]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  split_ifs <;> first | ring1 | tauto
end H1Tail
end
end
section
noncomputable section
open Finset Real H1AWu H1Transfer Filter
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail
theorem ChenSignedBound.pointwise {A B:Finset ℕ} {F G:ℕ → ℕ → ℝ} {K E:ℝ}
    (hp:ChenSignedBound A B G K) (h : ∀ m ∈ A, ∀ n ∈ B, |F m n-G m n| ≤ E) :
    ChenSignedBound A B F (K+(A.card:ℝ)*((B.card:ℝ)*E)):=by
  intro u v hu hv
  have h₁:=hp u v hu hv
  have he:(∑ m ∈ A, ∑ n ∈ B,u m*v n*F m n) =
      (∑ m ∈ A, ∑ n ∈ B,u m*v n*G m n)+
        ∑ m ∈ A, ∑ n ∈ B,u m*v n*(F m n-G m n):=by
    simp only [mul_sub,sum_sub_distrib]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add h₁ ?_)
  rw [← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro m hm
  rw [← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro n hn
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left (abs_nonneg _) (hu m hm)).trans (hv n hn))).trans (h m hm n hn)
theorem chenFirstLift_cost {x:ℝ} (hl:0 < log x) :
    4*(log x)^2*((2*log x)^2*(6048*x/(log x)^14)) = 96768*x/(log x)^10:=by
  field_simp
  ring
theorem eventually_chenOuter_log {κ:ℝ} (hκ:0 < κ) (hκ':κ ≤ 1/2000) (B:ℕ) :
    ∀ᶠ x:ℝ in atTop, ∀ {t N:ℝ},ChenLiDyad x κ t N →
    x^(log N/log x-4*κ/100) ≤ sqrt x/(log x)^B:=by
  have hlog:=(isLittleO_log_rpow_rpow_atTop (B:ℝ)
    (show 0 < κ/50 by positivity)).bound zero_lt_one
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually_gt_atTop 0,hlog]
    with x hx hl h t N hli
  have hx₀:=zero_lt_one.trans_le hx
  have hh:(log x)^B ≤ x^(κ/50):=by
    simpa only [norm_eq_abs,rpow_natCast,abs_of_nonneg (pow_nonneg hl.le _),one_mul,
      abs_of_nonneg (rpow_nonneg hx₀.le _)] using h
  obtain ⟨_,_,hN,_⟩:=hli 0 le_rfl (by linarith only [hκ'])
  apply (le_div_iff₀ (pow_pos hl _)).mpr
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [← rpow_add hx₀,sqrt_eq_rpow]
  exact rpow_le_rpow_of_exponent_le hx (by linarith only [hN,hκ])
end H1Tail
end
end
section
noncomputable section
open Finset Real Filter H1AWu H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail
theorem eventually_chenPlain_sift {γ:ℝ} (hγ:0 < γ) :
    ∀ᶠ x:ℝ in atTop, ∀ {Y Q R z K Z:ℝ},x^γ ≤ Y → R ≤ x →
    ∀ {i j:ℕ},x ≤ 4*((2:ℝ)^i*2^j) → (2:ℝ)^i*2^j ≤ 3*x →
    ∀ {f g:ArithmeticFunction ℝ},BoundedOne f → BoundedOne g → ChenRough Y g →
      ChenSignedBound (chenIntDyad i) (chenIntDyad j)
        (fun m n => chenSift Z (chenPlainSum Q R z f g n) (m*n)) (K*x/(log x)^10) →
      ChenSignedBound (chenIntDyad i) (chenIntDyad j)
        (fun m n => chenSift Z (chenCenterSum Q R z f g) (m*n)) ((K+1)*x/(log x)^10):=by
  have hlog:=(isLittleO_log_rpow_rpow_atTop ((10:ℕ):ℝ) (half_pos hγ)).bound
    (by norm_num:(0:ℝ) < 1/6)
  filter_upwards [eventually_ge_atTop (13:ℝ),tendsto_log_atTop.eventually_gt_atTop 0,
    eventually_chenCenterSum_plain hγ,hlog] with x hx hl h₀ hpow
  intro Y Q R z K Z hy hR i j hlo hhi f g hf hg hgy hp
  have hx₀:0 < x:=by linarith only [hx]
  have hh:6*(log x)^10 ≤ x^(γ/2):=by
    rw [norm_eq_abs,norm_eq_abs,rpow_natCast,abs_of_nonneg (pow_nonneg hl.le _),
      abs_of_nonneg (rpow_nonneg hx₀.le _)] at hpow
    linarith only [hpow]
  have he (m:ℕ) (hm:m ∈ chenIntDyad i) (n:ℕ) (hn:n ∈ chenIntDyad j) :
      |chenSift Z (chenCenterSum Q R z f g) (m*n)-chenSift Z (chenPlainSum Q R z f g n) (m*n)| ≤
        2/x^(γ/2):=by
    unfold chenSift
    split_ifs
    swap
    · rw [sub_zero,abs_zero]
      positivity
    obtain ⟨hm₁,hm₂⟩:=chenIntDyad_mem_real hm
    obtain ⟨hn₁,hn₂⟩:=chenIntDyad_mem_real hn
    refine h₀ hy hR hf hg hgy (dvd_mul_left n m) ?_ ?_
    · have hh':(2:ℝ) < (m:ℝ)*n:=by
        linarith only [mul_le_mul hm₁ hn₁ (by positivity) (Nat.cast_nonneg _),hx,hlo]
      exact_mod_cast hh'
    · rw [Nat.cast_mul]
      nlinarith only [mul_le_mul hm₂ hn₂ (Nat.cast_nonneg _) (by positivity),hx,hhi]
  intro u v hu hv
  refine (hp.pointwise (F:=fun m n => chenSift Z (chenCenterSum Q R z f g) (m*n)) he u v hu hv).trans ?_
  rw [chenIntDyad_card,chenIntDyad_card,add_mul,add_div,one_mul]
  apply add_le_add le_rfl
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hhi (by positivity:0 ≤ 2/x^(γ/2))).trans ?_
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left hh hx₀.le]
theorem weightedCenterSum_sift {x Q R z Y K Z:ℝ} (hx:1 ≤ x) (hl:1 ≤ log x)
    (hQ:1 ≤ Q) (hR:1 ≤ R) (hQx:Q ≤ x) (hRx:R ≤ x)
    (hU:(log x)^14 ≤ sqrt x/(log x)^14) (hQU:Q ≤ sqrt x/(log x)^14)
    (hy:(log x)^14 < Y) {i j:ℕ}
    (hm:((log x)^14*log x)^2 ≤ 2*(2:ℝ)^i)
    (hn:((log x)^14*log x)^2 ≤ 2*(2:ℝ)^j)
    (hp:(2:ℝ)^i*2^j ≤ 3*x)
    {W:ArithmeticFunction ℝ} {f g:ArithmeticFunction ℝ} (hf:BoundedOne f) (hg:BoundedOne g)
    (hf':SupportedAt f Q) (hg':SupportedAt g R) (hgy:ChenRough Y g)
    (hw:W = f*g)
    (h:ChenSignedBound (chenIntDyad i) (chenIntDyad j)
        (fun m n => chenSift Z (chenCenterSum Q R z f g) (m*n)) (K*x/(log x)^10)) :
    ChenSignedBound (chenIntDyad i) (chenIntDyad j)
      (fun m n => chenSift Z (weightedHigh (Q*R) z ((log x)^14) W) (m*n)) ((K+96768)*x/(log x)^10):=by
  intro u v hu hv
  have hh:=chenFirstLift_dyad (z:=z) hx hl (one_le_pow₀ hl) hU hQx hRx hQU hm hn hp
    (fun q => hf q) (fun r => hg r) (chenSift_le (Y:=Z) hu) (chenSift_le (Y:=Z) hv)
  have hb:=h u v hu hv
  change |chenBil _ _ u v (chenSift Z (chenCenterSum Q R z f g))| ≤ _ at hb
  change |chenBil _ _ u v (chenSift Z (weightedHigh (Q*R) z ((log x)^14) W))| ≤ _
  rw [chenSift_bil] at hb ⊢
  unfold chenBil at hb ⊢
  rw [chenFirstLift_cost (zero_lt_one.trans_le hl)] at hh
  simp only [weightedCenterSum_eq hQ hR hy hf' hg' hgy hw,mul_add,sum_add_distrib]
  exact (abs_add_le _ _).trans ((add_le_add hb hh).trans_eq (by ring))
end H1Tail
end
end
section
noncomputable section
open Finset Real Filter H1AWu H1Transfer H1Head.Pascadi TwinH2.PrimeConditions
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail
def ChenSiftDyads (x κ t ε K Z:ℝ):Prop :=
  ∀ i j:ℕ,j ≤ i →
    let M:=(2:ℝ)^i
    let N:=(2:ℝ)^j
    let θ:=44/75-2*κ
    let s:=log N/log x-4*κ/100
    let r:=θ-s
    let Y:=(externalInternalLevel (x^θ) ε)^(ε^2)
    ChenLiDyad x κ t N → x ≤ 4*(M*N) → M*N ≤ 3*x →
    ∀ f g:ArithmeticFunction ℝ,BoundedOne f → BoundedOne g → ChenRough Y g →
      ChenSignedBound (chenIntDyad i) (chenIntDyad j)
        (fun m n => chenSift Z (chenPlainSum (x^s) (x^r) (x^(θ/3)) f g n) (m*n)) (K*x/(log x)^10)


def OrderedRoughCuts (L ε:ℝ) (W:ArithmeticFunction ℝ):Prop :=
  ∀ Q R:ℝ,1 ≤ Q → 1 ≤ R → R ≤ Q → Q*R=L →
    ChenRoughSplit Q R ((externalInternalLevel L ε)^(ε^2)) W

section
end
end H1Tail
end
end
section
noncomputable section
open Filter Finset Real H1AWu H1Transfer H1ShellCounts TwinH2 TwinH2.PrimeConditions
open H1Tail.WuGrid H1Tail.WuGrid.Fixed H1Tail.Sparse H1Tail.Sparse.Cost
open scoped Topology
namespace H1Tail.Flow
def SiftSwitch:Prop :=
  ∀ t:ℝ,1/3 ≤ t → t ≤ 2/5 → ∀ ε:ℝ,0 < ε → ε < 1/8 →
    ∃ J ≥ (0:ℝ), ∀ᶠ x:ℝ in atTop,ChenSiftDyads x margin t ε J (x^small)
theorem theta_eq_sift:(theta:ℝ) = 44/75-2*margin:=by norm_num [theta,margin]
section
end
end H1Tail.Flow
open H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox H1Tail.TypeIII H1LowTail
end
end

noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2 H1AWu H1Tail
open H1Tail.Flow
open H1Head.Pascadi (SquarePrefixes)
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Topology BigOperators Classical Interval
namespace H1Tail.Flow.Band
def marks (A:Band) (T:Chain) (x:ℝ) :=
  (MarkState.root (Uniform.box x A.a A.b)).appendPrimeBoxes (boxes T x)
end H1Tail.Flow.Band
namespace H1Tail.Flow.FixedNumerical
abbrev Path:=List (ℝ × ℝ)
def unbox (T:Chain):Path:=T.map (fun I => (I.l,I.r))
def remainderLevel (A:Band) (T:Path):ℝ:=(Uniform.level A.a)-(T.map Prod.snd).sum
theorem unbox_level (A:Band) (T:Chain) :
    remainderLevel A (unbox T) = A.level T:=by
  simp only [remainderLevel,unbox,List.map_map,Band.level,cost,ends,Function.comp_def]

end H1Tail.Flow.FixedNumerical
end

noncomputable section
open Filter Finset Real H1AWu H1Tail H1Tail.Flow H1Tail.Flow.FixedNumerical
open H1AWu H1ShellCounts H1Transfer TwinH2 H1Tail.WuGrid
open H1Tail.WuGrid.Fixed (theta)
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators
namespace H1Astra109

end H1Astra109
end


noncomputable section
open Filter Finset Real H1AWu H1Tail H1Tail.Flow TwinH2 H1Transfer
open scoped BigOperators Topology Classical

namespace H1Astra111


theorem card_le_reciprocal {ι:Type*} (S I:Finset ι) (f:ι→ℕ) (X:ℝ)
    (hSI:S⊆I) (hX:0≤X) (hS:∀ i∈S,0<f i ∧ (f i:ℝ)≤X) :
    (S.card:ℝ)≤X*(∑ i∈I,(1:ℝ)/f i) := by
  calc
    (S.card:ℝ) = ∑ _i∈S,(1:ℝ) := by simp
    _ ≤ ∑ i∈S, X/(f i:ℝ) := by
      apply sum_le_sum
      intro i hi
      apply (le_div_iff₀ (Nat.cast_pos.mpr (hS i hi).1)).mpr
      simpa only [one_mul] using (hS i hi).2
    _ ≤ ∑ i∈I, X/(f i:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hSI (by intro i _ _; positivity)
    _ = X*(∑ i∈I,(1:ℝ)/f i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [one_div, div_eq_mul_inv, one_mul]


theorem eventually_correction_small {a D B K δ:ℝ}
    (ha:0<a) (hD:0≤D) (hB:0≤B) (hK:0≤K) (hδ:0<δ) :
    ∀ᶠ x:ℝ in atTop,∀ Q C:ℝ,1≤Q → Q≤x → 0≤C → C≤K*x*x^(a/2) →
      D*(C*(B*((1+log (⌊Q⌋₊:ℝ))^2/(x^a-1)))) ≤ δ*(x/(log x)^2) := by
  let k:ℝ:=8*D*B*K
  let e:=δ/(k+1)
  have hk:0≤k:=by unfold k; positivity
  have hk1:0<k+1:=by linarith only [hk]
  have he:0<e:=div_pos hδ hk1
  have hs : k*e≤δ := by
    unfold e
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hk1).mpr
    linarith only [hδ]
  have hl := (isLittleO_log_rpow_rpow_atTop (4:ℝ) (half_pos ha)).bound he
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop ha).eventually_ge_atTop (2:ℝ),hl] with x hx hlog hlarge hL
  intro Q C hQ hQx hC hCK
  let l:=log x
  let y:=x^(a/2)
  have hx0:0<x:=zero_lt_one.trans_le hx
  have hl0:0<l:=zero_lt_one.trans_le hlog
  have hy:0<y:=rpow_pos_of_pos hx0 _
  have hy2:x^a=y*y:=by
    unfold y
    rw [← rpow_add hx0,show a/2+a/2=a by ring]
  have hsmall:l^4≤e*y:=by
    refine (le_abs_self (l^4)).trans ?_
    have hpow : log x ^ (4 : ℝ) = log x ^ (4 : ℕ) := Real.rpow_natCast _ 4
    simpa only [l, y, Real.norm_eq_abs, hpow, abs_of_nonneg hy.le] using hL
  have hQn:1≤⌊Q⌋₊:=Nat.le_floor (by simpa using hQ)
  have hQf:0<(⌊Q⌋₊:ℝ):=zero_lt_one.trans_le (by exact_mod_cast hQn)
  have hQlog:log (⌊Q⌋₊:ℝ)≤l:=
    log_le_log hQf ((Nat.floor_le (zero_le_one.trans hQ)).trans hQx)
  have hQlg0:0≤log (⌊Q⌋₊:ℝ):=log_nonneg (by exact_mod_cast hQn)
  have htop:(1+log (⌊Q⌋₊:ℝ))^2≤4*l^2:=by
    have heq: (2*l)^2=4*l^2:=by ring
    apply (pow_le_pow_left₀ (by positivity : 0≤1+log (⌊Q⌋₊:ℝ)) _ 2).trans_eq heq
    linarith only [hQlog,hlog]
  have hden:0<x^a-1:=by linarith only [hlarge]
  have hratio:((1+log (⌊Q⌋₊:ℝ))^2/(x^a-1))≤(4*l^2)/(x^a/2):=
    (div_le_div_of_nonneg_right htop hden.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<x^a/2)
        (by linarith only [hlarge]))
  have hh:k*l^4≤δ*y:=
    (mul_le_mul_of_nonneg_left hsmall hk).trans
      ((le_of_eq (by ring : k*(e*y)=(k*e)*y)).trans
        (mul_le_mul_of_nonneg_right hs hy.le))
  calc
    _ ≤ D*(C*(B*((4*l^2)/(x^a/2)))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hratio hB) hC) hD
    _ ≤ D*((K*x*y)*(B*((4*l^2)/(x^a/2)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCK (by positivity)) hD
    _ = k*(x*l^2/y) := by
      rw [hy2]
      unfold k
      field_simp [hy.ne'] <;> ring
    _ ≤ δ*(x/(log x)^2) := by
      change k*(x*l^2/y) ≤ δ*(x/l^2)
      have hh' : k*(x*l^2/y) ≤ (δ*x)/l^2 := by
        apply (le_div_iff₀ (sq_pos_of_pos hl0)).mpr
        calc
          _ = (x/y)*(k*l^4) := by ring
          _ ≤ (x/y)*(δ*y) := mul_le_mul_of_nonneg_left hh (by positivity)
          _ = _ := by field_simp [hy.ne'] <;> ring
      simpa only [mul_div_assoc] using hh' 

end H1Astra111

namespace H1Astra112


theorem row_bounds (Q:Finset ℕ) (T:List (Finset ℕ)) (x w z:ℝ)
    (a : MarkedSwitchLong × ℕ) (ha:a ∈ chenSwitchRows Q T x w z) :
    2 ≤ shellProductValue markedSwitchLongValue a ∧
      shellProductValue markedSwitchLongValue a ≤ ⌊2*x⌋₊+2 := by
  have h : (shellProductValue markedSwitchLongValue a:ℝ) ∈
      Set.Ioc (switchShellLower x) (switchShellUpper x) := (mem_filter.mp ha).2
  have hlo:=h.1
  have hhi:=h.2
  rw [switchShellLower] at hlo
  rw [switchShellUpper] at hhi
  constructor
  · exact_mod_cast (show (2:ℝ)≤(shellProductValue markedSwitchLongValue a:ℝ) from
      by linarith only [hlo, (Nat.cast_nonneg ⌊x⌋₊ : (0 : ℝ) ≤ (⌊x⌋₊ : ℝ))])
  · have h : (shellProductValue markedSwitchLongValue a:ℝ) ≤
        ((⌊2*x⌋₊+2:ℕ):ℝ) := by push_cast; exact hhi
    exact_mod_cast h


theorem row_rough {Y x w z:ℝ} {Q:Finset ℕ} {T:List (Finset ℕ)}
    (hT:∀ R∈T,∀ p∈R,p.Prime∧Y≤(p:ℝ))
    (hQ:∀ p∈Q,p.Prime∧Y≤(p:ℝ)) (hY:Y≤w)
    (a : MarkedSwitchLong × ℕ) (ha:a∈chenSwitchRows Q T x w z) :
    ChenSifted Y (shellProductValue markedSwitchLongValue a) := by
  rcases a with ⟨⟨l,⟨p,q,r,k⟩⟩,m⟩
  have hrow : ((l,⟨p,q,r,k⟩),m) ∈ markedSwitchLong T x w z ×ˢ Q :=
    (mem_filter.mp ha).1
  obtain ⟨hm',hm⟩:=mem_product.mp hrow
  have hm'' : (l,⟨p,q,r,k⟩) ∈ primeBoxRepresentations T ×ˢ switchLongFactors x w z := hm'
  obtain ⟨hl,hr⟩:=mem_product.mp hm''
  have hmem : (p,q,r,k) ∈ switchingPrimes w z ×ˢ
        (switchingPrimes w z ×ˢ (switchingPrimes w z ×ˢ Icc 1 (⌊2*x⌋₊+2))) ∧
        switchLongFactorCondition (p,q,r,k) := mem_filter.mp hr
  obtain ⟨hp,hqrs⟩:=mem_product.mp hmem.1
  obtain ⟨hq,hrs⟩:=mem_product.mp hqrs
  obtain ⟨hr',hk⟩:=mem_product.mp hrs
  have harr {t:ℕ} (ht:t∈switchingPrimes w z) : ChenSifted Y t :=
    chenSifted_prime (mem_switchingPrimes.mp ht).1 (hY.trans (mem_switchingPrimes.mp ht).2.2.1)
  have hkr : ChenSifted Y k := by
    intro d hd hdk
    have hs : q≤d:=hmem.2.2.2 d
      (Nat.mem_primeFactors.mpr ⟨hd, hdk, Nat.ne_of_gt (mem_Icc.mp hk).1⟩)
    exact (hY.trans (mem_switchingPrimes.mp hq).2.2.1).trans (Nat.cast_le.mpr hs)
  have hls : ChenSifted Y l.prod := by
    apply chenSifted_prod
    intro t ht
    obtain ⟨R,hR,ht'⟩:=primeBoxRepresentations_mem_box hl ht
    exact hT R hR t ht'
  change ChenSifted Y (l.prod*(p*q*r*k)*m)
  simp only [chenSifted_mul]
  exact ⟨⟨hls,⟨⟨⟨harr hp,harr hq⟩,harr hr'⟩,hkr⟩⟩,chenSifted_prime (hQ m hm).1 (hQ m hm).2⟩


theorem reciprocal_box_product (T:List (Finset ℕ)) :
    (∑ l∈primeBoxRepresentations T,(1:ℝ)/l.prod) =
      (T.map (fun (R : Finset ℕ) => ∑ p∈R, (1 : ℝ) / (p : ℝ))).prod := by
  induction T with
  | nil => simp [primeBoxRepresentations]
  | cons R T h =>
    rw [sum_primeBoxRepresentations_cons,List.map_cons,List.prod_cons,← h]
    simp only [List.prod_cons,Nat.cast_mul]
    calc
      (∑ p∈R,∑ l∈primeBoxRepresentations T,(1:ℝ)/((p:ℝ)*l.prod)) =
          ∑ p∈R,∑ l∈primeBoxRepresentations T,((1:ℝ)/p)*((1:ℝ)/l.prod) := by
        apply sum_congr rfl
        intro p _
        refine sum_congr rfl fun l _=>?_ 
        simp only [one_div, mul_inv_rev, mul_comm]
      _ = _ := by simp only [← mul_sum,← sum_mul]


theorem shell_card_reciprocal (Q:Finset ℕ) (T:List (Finset ℕ)) (x w z:ℝ) :
    let I:=chenSwitchRows Q T x w z
    let F:=markedSwitchLong T x w z ×ˢ Q
    (I.card:ℝ) ≤ ((⌊2*x⌋₊+2:ℕ):ℝ) *
      (∑ a∈F,(1:ℝ)/shellProductValue markedSwitchLongValue a) := by
  intro I F
  apply H1Astra111.card_le_reciprocal I F _ _
      (filter_subset _ _) (Nat.cast_nonneg _)
  intro a ha
  obtain ⟨ha2,ha'⟩:=row_bounds Q T x w z a ha
  exact ⟨(by omega),Nat.cast_le.mpr ha'⟩


open TwinH2.CommonModulusLS


theorem shell_reciprocal_factor (Q:Finset ℕ) (T:List (Finset ℕ)) (x w z:ℝ) :
    let R:=switchingPrimes w z
    let N:=Icc 1 (⌊2*x⌋₊+2)
    let h (S:Finset ℕ):ℝ:=∑ a∈S,(1:ℝ)/a
    let F:=markedSwitchLong T x w z ×ˢ Q
    (∑ a∈F,(1:ℝ)/shellProductValue markedSwitchLongValue a) ≤
      (T.map h).prod*(h R)^3*h N*h Q := by
  intro R N h F
  let G := (primeBoxRepresentations T ×ˢ (R ×ˢ (R ×ˢ (R ×ˢ N)))) ×ˢ Q
  have hFG:F⊆G:=by
    intro a ha
    obtain ⟨ha',hm⟩:=mem_product.mp ha
    obtain ⟨ht,hp⟩:=mem_product.mp ha'
    exact mem_product.mpr ⟨mem_product.mpr ⟨ht,(mem_filter.mp hp).1⟩,hm⟩
  refine (sum_le_sum_of_subset_of_nonneg hFG (by intro i _ _; positivity)).trans_eq ?_
  have hmul (l:List ℕ) (p q r n m:ℕ) :
      (1:ℝ)/shellProductValue markedSwitchLongValue ((l,⟨p,q,r,n⟩),m) =
        (1/(l.prod:ℝ))*(1/(p:ℝ))*(1/(q:ℝ))*(1/(r:ℝ))*(1/(n:ℝ))*(1/(m:ℝ)) := by
    simp only [shellProductValue,markedSwitchLongValue,switchLongFactorValue,
      Nat.cast_mul,one_div,mul_inv_rev]
    ring
  unfold G
  simp only [Finset.sum_product, hmul, mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [reciprocal_box_product]
  unfold h
  ring


theorem shell_card_harmonic (Q:Finset ℕ) (T:List (Finset ℕ)) (x w z:ℝ)
    (hk:T.length≤160)
    (hT:∀ R∈T,R⊆Icc 1 (⌊2*x⌋₊+2))
    (hQ:Q⊆Icc 1 (⌊2*x⌋₊+2))
    (hR:switchingPrimes w z⊆Icc 1 (⌊2*x⌋₊+2)) :
    ((chenSwitchRows Q T x w z).card:ℝ) ≤
      ((⌊2*x⌋₊+2:ℕ):ℝ)*(1+log (⌊2*x⌋₊+2:ℕ))^165 := by
  let N:ℕ:=⌊2*x⌋₊+2
  let C:ℝ:=1+log N
  let h (S:Finset ℕ):ℝ:=∑ a∈S,(1:ℝ)/a
  have hN : 1 ≤ N := by dsimp [N]; omega
  have h1 : 1 ≤ C := by
    unfold C
    exact le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hN))
  have hn (S:Finset ℕ):0≤h S:=sum_nonneg fun _ _=>by positivity
  have hle {S:Finset ℕ} (hS:S⊆Icc 1 N):h S≤C:=
    (sum_le_sum_of_subset_of_nonneg hS (by intro i _ _; positivity)).trans (common_harmonic_sum_le N)
  have H (P:List (Finset ℕ)) (hP:∀ R∈P,R⊆Icc 1 N):
      (P.map h).prod≤C^P.length:=by
    induction P with
    | nil => simp
    | cons R P ih =>
      simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ]
      rw [mul_comm (C^P.length) C]
      exact mul_le_mul (hle (hP R (by simp))) (ih (fun S hS=>hP S (List.mem_cons_of_mem _ hS)))
        (List.prod_nonneg (fun t ht=>by obtain ⟨S,_,rfl⟩:=List.mem_map.mp ht; exact hn S))
        (zero_le_one.trans h1)
  calc
    _ ≤ (N:ℝ)*((T.map h).prod*(h (switchingPrimes w z))^3*h (Icc 1 N)*h Q) :=
      (shell_card_reciprocal Q T x w z).trans
        (mul_le_mul_of_nonneg_left (shell_reciprocal_factor Q T x w z) (Nat.cast_nonneg _))
    _ ≤ (N:ℝ)*(C^T.length*C^3*C*C) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hRC := pow_le_pow_left₀ (hn (switchingPrimes w z)) (hle hR) 3
      have hC := zero_le_one.trans h1
      exact mul_le_mul (mul_le_mul (mul_le_mul (H T hT) hRC (by positivity) (by positivity))
        (hle (fun _ h => h)) (hn _) (by positivity)) (hle hQ) (hn _) (by positivity)
    _ = (N:ℝ)*C^(T.length+5) := by
      rw [pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1 (show T.length+5≤165 by omega)) (Nat.cast_nonneg _)


theorem eventually_shell_card_margin {u:ℝ} (hu:0<u) :
    ∀ᶠ x:ℝ in atTop,∀ (Q:Finset ℕ) (T:List (Finset ℕ)) (w z:ℝ),
      T.length≤160 →
      (∀ R∈T,R⊆Icc 1 (⌊2*x⌋₊+2)) →
      Q⊆Icc 1 (⌊2*x⌋₊+2) →
      switchingPrimes w z⊆Icc 1 (⌊2*x⌋₊+2) →
      ((chenSwitchRows Q T x w z).card:ℝ) ≤ 3*x*x^(u/2) := by
  let A:=2+log 3
  have hA:0<A:=by unfold A; have :0≤log (3:ℝ):=log_nonneg (by norm_num); linarith
  have ho := (isLittleO_log_rpow_rpow_atTop (165:ℝ) (half_pos hu)).bound
    (inv_pos.mpr (pow_pos hA 165))
  filter_upwards [eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually_ge_atTop 1,ho] with x hx hl hh
  intro Q T w z hk hT hQ hR
  let N:ℕ:=⌊2*x⌋₊+2
  have hx0:0<x:=by linarith only [hx]
  have hN:(N:ℝ)≤3*x:=by
    unfold N
    push_cast
    linarith only [Nat.floor_le (show 0≤2*x by positivity),hx]
  have hN1 : 1 ≤ (N : ℝ) := by
    have hN' : 1 ≤ N := by dsimp [N]; omega
    exact_mod_cast hN'
  have hlog:1+log N≤A*log x:=by
    have h : log N ≤ log (3*x):=log_le_log (zero_lt_one.trans_le hN1) hN
    rw [log_mul (by norm_num : (3:ℝ) ≠ 0) hx0.ne'] at h
    unfold A
    nlinarith only [h,hl,log_nonneg (by norm_num : (1:ℝ) ≤ 3)]
  have hNlog:0≤1+log (N:ℝ):=add_nonneg zero_le_one (log_nonneg hN1)
  have hsmall:(log x)^165≤(A^165)⁻¹*x^(u/2):=by
    refine (le_abs_self ((log x)^165)).trans ?_
    have hpow : log x ^ (165 : ℝ) = log x ^ (165 : ℕ) := Real.rpow_natCast _ 165
    simpa only [Real.norm_eq_abs, hpow,
      abs_of_nonneg (rpow_nonneg hx0.le (u/2))] using hh
  have hpow :(A*log x)^165≤x^(u/2):=by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans_eq (by
      rw [← mul_assoc,mul_inv_cancel₀ (pow_pos hA _).ne',one_mul])
  exact (shell_card_harmonic Q T x w z hk hT hQ hR).trans
    (mul_le_mul hN ((pow_le_pow_left₀ hNlog hlog _).trans hpow) (by positivity) (by positivity))


/- The precise rough-product bound from R2-H1/src/H1SwitchingTransfer.lean. -/
theorem cutoff_distinctPrime_bound {n : ℕ} {x η : ℝ}
    (hx : 1 < x) (hη : 0 < η) (hn : 0 < n) (hnx : (n : ℝ) ≤ x^2)
    (h : ∀ r ∈ n.primeFactors, x^η ≤ (r : ℝ)) :
    (n.primeFactors.card : ℝ) ≤ 2/η := by
  have hxpos : 0 ≤ x := by linarith
  have hp : (x^η)^n.primeFactors.card ≤ x^2 := calc
    _ = ∏ _ ∈ n.primeFactors, x^η := (prod_const _).symm
    _ ≤ ∏ r ∈ n.primeFactors, (r : ℝ) := prod_le_prod (fun _ _ => rpow_nonneg hxpos _) h
    _ ≤ (n : ℝ) := by
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
    _ ≤ _ := hnx
  have hleft : (x^η)^n.primeFactors.card = x^(η*(n.primeFactors.card : ℝ)) := by
    rw [← rpow_natCast, ← rpow_mul hxpos]
  rw [hleft, ← rpow_two] at hp
  exact (le_div_iff₀ hη).mpr (by
    linarith [(rpow_le_rpow_left_iff hx).mp hp])


theorem eventually_shell_noncoprime_payment {u ε δ:ℝ}
    (hu:0<u) (hδ:0<δ) :
    ∀ᶠ x:ℝ in atTop,
    ∀ (Q:Finset ℕ) (T:List (Finset ℕ)) (w z L:ℝ),
      T.length≤160 →
      (∀ R∈T,R⊆Icc 1 (⌊2*x⌋₊+2)) →
      Q⊆Icc 1 (⌊2*x⌋₊+2) →
      switchingPrimes w z⊆Icc 1 (⌊2*x⌋₊+2) →
      (∀ R∈T,∀ p∈R,p.Prime∧x^u≤(p:ℝ)) →
      (∀ p∈Q,p.Prime∧x^u≤(p:ℝ)) →
      x^u≤w → 1≤L → L≤x →
      let I:=chenSwitchRows Q T x w z
      let n:=shellProductValue markedSwitchLongValue
      1<x^u ∧ (∀ a∈I,2≤n a) ∧
      (∀ a∈I,(∀ p∈(n a).primeFactors,x^u≤(p:ℝ))∧
        ((n a).primeFactors.card:ℝ)≤2/u) ∧
      exp (8*(ε⁻¹)^3)*((I.card:ℝ)*((2/u)*((1+log (⌊L⌋₊:ℝ))^2/(x^u-1))))
        ≤ δ*(x/(log x)^2) := by
  filter_upwards [eventually_ge_atTop (4:ℝ),
    (tendsto_rpow_atTop hu).eventually_ge_atTop (2:ℝ),
    eventually_shell_card_margin hu,
    H1Astra111.eventually_correction_small (a:=u) (D:=exp (8*(ε⁻¹)^3)) (B:=2/u) (K:=3)
      hu (exp_pos _).le (div_nonneg (by norm_num) hu.le) (by norm_num) hδ] with x hx hxu hcard hp
  intro Q T w z L hT hT' hQ hR hTr hQr hw hL hLx I n
  have hx0:0≤x:=by linarith only [hx]
  refine ⟨(by norm_num:(1:ℝ)<2).trans_le hxu,?_,?_,?_⟩
  · intro a ha
    exact (row_bounds Q T x w z a ha).1
  · intro a ha
    have hr:=row_rough hTr hQr hw a ha
    have hs (p:ℕ) (hp':p∈(n a).primeFactors):x^u≤(p:ℝ):=
      hr p (Nat.prime_of_mem_primeFactors hp') (Nat.dvd_of_mem_primeFactors hp')
    have hn := (row_bounds Q T x w z a ha)
    have hnx : (n a:ℝ)≤x^2:=by
      have hh : (n a:ℝ)≤((⌊2*x⌋₊+2:ℕ):ℝ):=Nat.cast_le.mpr hn.2
      push_cast at hh
      nlinarith only [hh,Nat.floor_le (show 0≤2*x by positivity),hx,
        mul_nonneg hx0 (show 0≤x-4 by linarith only [hx])]
    exact ⟨hs,cutoff_distinctPrime_bound (by linarith only [hx]) hu (zero_lt_two.trans_le hn.1) hnx hs⟩
  · exact hp L I.card hL hLx (Nat.cast_nonneg _) (hcard Q T w z hT hT' hQ hR)

/- H4's actual band and marked boxes: the four auxiliary set and roughness
premises of the noncoprime payment hold on these rows, uniformly in x. -/
private abbrev fine116 : ℝ := 1/(2:ℝ)^170
private abbrev lev116 (a:ℝ) (T:List (ℝ×ℝ)) : ℝ :=
  (2-4*a)/3-1/1000000-(T.map Prod.snd).sum
private noncomputable abbrev band116 (x a b:ℝ) : Finset ℕ :=
  (Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)
private noncomputable abbrev boxes116 (x:ℝ) (T:List (ℝ×ℝ)) :=
  T.map fun p => switchingPrimes (x^p.1) (x^p.2)

theorem eventually_physical_band_payment {a b s S ε δ:ℝ} {T:List (ℝ×ℝ)}
    (ha:1/3≤a) (hk:T.length≤160)
    (hlev:1/(8*(2:ℝ)^T.length)≤lev116 a T)
    (haxes:∀ e∈T,fine116≤e.1 ∧ e.1≤e.2)
    (hs : 9 / 4 ≤ s) (hsS : s ≤ S) (hS : S ≤ 4) (hδ : 0 < δ) :
    ∀ᶠ x:ℝ in atTop,∀ L:ℝ,1≤L→L≤x→
    let I:=chenSwitchRows (band116 x a b) (boxes116 x T) x
      (x^(lev116 a T/S)) (x^(lev116 a T/s))
    let n:=shellProductValue markedSwitchLongValue
    1<x^fine116 ∧ (∀ i∈I,2≤n i) ∧
      (∀ i∈I,(∀ p∈(n i).primeFactors,x^fine116≤(p:ℝ)) ∧
        ((n i).primeFactors.card:ℝ)≤2/fine116) ∧
      exp (8*(ε⁻¹)^3)*((I.card:ℝ)*((2/fine116)*((1+log (⌊L⌋₊:ℝ))^2/(x^fine116-1)))) ≤
        δ*(x/(log x)^2) := by
  have hu : 0<fine116 := by norm_num [fine116]
  have hn : ∀ y∈T.map Prod.snd,(0:ℝ)≤y := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hy
    exact ((hu.le.trans (haxes e he).1).trans (haxes e he).2)
  have hsum (v:List ℝ) (hv:∀ y∈v,0≤y) : ∀ y∈v,y≤v.sum := by
    induction v with
    | nil => simp
    | cons z v ih =>
      intro y hy
      have hz : 0≤z := hv _ (by simp)
      have hv' : ∀ y∈v,0≤y := fun t ht => hv t (List.mem_cons_of_mem _ ht)
      rw [List.sum_cons]
      rcases List.mem_cons.mp hy with rfl|hy
      · exact le_add_of_nonneg_right (List.sum_nonneg hv')
      · exact (ih hv' y hy).trans (le_add_of_nonneg_left hz)
  have hr : 0 < 1/(8*(2:ℝ)^T.length) := by positivity
  have hl0 := hr.trans_le hlev
  have hcost : (T.map Prod.snd).sum ≤ 1 := by
    dsimp only [lev116] at hl0
    linarith only [ha,hl0]
  have ht1 : lev116 a T ≤ 1 := by
    dsimp only [lev116]
    linarith only [ha,List.sum_nonneg hn]
  have hup (e:ℝ×ℝ) (he:e∈T) : e.2≤1 :=
    (hsum _ hn _ (List.mem_map.mpr ⟨e,he,rfl⟩)).trans hcost
  have hsmall : 4*fine116 ≤ 1/(8*(2:ℝ)^T.length) := by
    calc
      4*fine116 ≤ 1/(8*(2:ℝ)^160) := by norm_num [fine116]
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk) (by norm_num))
  have hs0 : 0<s := by linarith
  have hwu : fine116≤lev116 a T/S := by
    apply (le_div_iff₀ (hs0.trans_le hsS)).mpr
    calc
      fine116*S ≤ fine116*4 := mul_le_mul_of_nonneg_left hS hu.le
      _ = 4*fine116 := mul_comm _ _
      _ ≤ _ := hsmall.trans hlev
  have hzu : lev116 a T/s≤1 := (div_le_iff₀ hs0).mpr (by linarith only [ht1,hs])
  have hua : fine116≤a := (by norm_num [fine116] : fine116≤1/3).trans ha
  filter_upwards [eventually_gt_atTop (1:ℝ),
    eventually_shell_noncoprime_payment (u:=fine116) (ε:=ε) hu hδ] with x hx hpay
  intro L hL hLx
  have hx0 := zero_lt_one.trans hx
  have hpow {v:ℝ} (hv:v≤1) : x^v≤x :=
    (rpow_le_rpow_of_exponent_le hx.le hv).trans_eq (rpow_one _)
  have hcap {p:ℕ} (hpr:p.Prime) (h:(p:ℝ)≤2*x+2) : p∈Icc 1 (⌊2*x⌋₊+2) := by
    have hh : (p:ℝ)<(⌊2*x⌋₊:ℝ)+3 := by linarith only [h,Nat.lt_floor_add_one (2*x)]
    have hh' : p<⌊2*x⌋₊+3 := by exact_mod_cast hh
    exact mem_Icc.mpr ⟨hpr.pos,by omega⟩
  have hb {R:Finset ℕ} (hR:R∈boxes116 x T) {p:ℕ} (hp:p∈R) :
      p.Prime ∧ x^fine116≤(p:ℝ) ∧ (p:ℝ)≤x := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hR
    have z:=mem_switchingPrimes.mp hp
    exact ⟨z.1,(rpow_le_rpow_of_exponent_le hx.le (haxes e he).1).trans z.2.2.1,
      z.2.2.2.le.trans (hpow (hup e he))⟩
  have hq {q:ℕ} (hq:q∈band116 x a b) :
      q.Prime ∧ x^fine116≤(q:ℝ) ∧ (q:ℝ)≤2*x+2 := by
    obtain ⟨hi,hpr,_,_,_,_,hloga,_⟩ := mem_filter.mp hq
    refine ⟨hpr,?_,(Nat.cast_le.mpr (mem_Icc.mp hi).2).trans (Nat.floor_le (by linarith only [hx]))⟩
    calc
      x^fine116 ≤ x^a := rpow_le_rpow_of_exponent_le hx.le hua
      _ = exp (log x*a) := Real.rpow_def_of_pos hx0 _
      _ ≤ exp (log (q:ℝ)) := Real.exp_le_exp.mpr (by linarith only [(lt_div_iff₀ (log_pos hx)).mp hloga])
      _ = (q:ℝ) := Real.exp_log (by exact_mod_cast hpr.pos)
  exact hpay (band116 x a b) (boxes116 x T) (x^(lev116 a T/S)) (x^(lev116 a T/s)) L (by simpa [boxes116] using hk)
    (fun _ hR p hp => hcap (hb hR hp).1 (by linarith only [(hb hR hp).2.2,hx]))
    (fun q hq' => hcap (hq hq').1 (hq hq').2.2)
    (fun p hp => hcap (mem_switchingPrimes.mp hp).1
      (by linarith only [(mem_switchingPrimes.mp hp).2.2.2,(hpow hzu),hx]))
    (fun _ hR _ hp => ⟨(hb hR hp).1,(hb hR hp).2.1⟩)
    (fun _ hp => ⟨(hq hp).1,(hq hp).2.1⟩)
    (rpow_le_rpow_of_exponent_le hx.le hwu) hL hLx

open H1Tail.Flow.FixedNumerical in
theorem native_band_noncoprime_payment (A:Band) (T:Chain) (hk:T.length≤160)
    (ht:A.Allowed T) {s S ε δ:ℝ} (hs : 9 / 4 ≤ s) (hsS : s ≤ S) (hS : S ≤ 4) (hδ : 0 < δ) :
    ∀ᶠ x:ℝ in atTop,∀ L:ℝ,1≤L→L≤x→
    let I:=chenSwitchRows (Uniform.box x A.a A.b) (boxes T x) x
      (x^(A.level T/S)) (x^(A.level T/s))
    let n:=shellProductValue markedSwitchLongValue
    1<x^small ∧ (∀ i∈I,2≤n i) ∧
      (∀ i∈I,(∀ p∈(n i).primeFactors,x^small≤(p:ℝ)) ∧
        ((n i).primeFactors.card:ℝ)≤2/small) ∧
      exp (8*(ε⁻¹)^3)*((I.card:ℝ)*((2/small)*((1+log (⌊L⌋₊:ℝ))^2/(x^small-1)))) ≤
        δ*(x/(log x)^2) := by
  have hl : lev116 A.a (unbox T)=A.level T := unbox_level A T
  have hr : 1/(8*(2:ℝ)^(unbox T).length)≤lev116 A.a (unbox T) := by
    rw [hl]
    simpa only [unbox,List.length_map,reserve] using ht.2
  have hb (x:ℝ) : band116 x A.a A.b=Uniform.box x A.a A.b := by
    ext q
    simp only [band116,Uniform.box,tailInteriorPrimeBand,tailPrimeBand,Uniform.markTime,
      chenAngle,one_mul,Finset.mem_filter,and_assoc]
  have hm (x:ℝ) : boxes116 x (unbox T)=boxes T x := by
    simp only [boxes116,unbox,boxes,Axis.box,List.map_map,Function.comp_def]
  simpa only [hl, hb, hm, fine116, H1Tail.Flow.small] using
    (eventually_physical_band_payment (a:=A.a) (b:=A.b) (T:=unbox T) (ε:=ε)
      A.lo (by simpa only [unbox,List.length_map] using hk) hr
      (by intro p hp; obtain ⟨v,_,rfl⟩:=List.mem_map.mp hp; exact ⟨v.lower,v.order⟩)
      hs hsS hS hδ)

end H1Astra112
end



/- A Chen row carries its full path, not merely the value of its marked product.
Inject the entire row into the five-Nat carrier of the site certificate. The same
tag weights, residue classes, and coprimality-corrected main terms are used.
No equidistribution estimate is assumed in this finite relabeling. -/
namespace H1Astra139
open Filter Finset Real
open scoped Classical Topology BigOperators
abbrev SiteRow := ℕ × ℕ × ℕ × ℕ × ℕ

private def embed {ι : Type*} [Encodable ι] : ι ↪ SiteRow where
  toFun i := (Encodable.encode i, 0, 0, 0, 0)
  inj' := by
    intro i j h
    have q := congrArg (fun k : SiteRow => (Encodable.decode k.1 : Option ι)) h
    simpa only [Encodable.encodek, Option.some.injEq] using q

private def readN {ι : Type*} [Encodable ι] (n : ι → ℕ) (k : SiteRow) : ℕ :=
  ((Encodable.decode k.1).map n).getD 0

private theorem readN_embed {ι : Type*} [Encodable ι] (n : ι→ℕ) (i : ι) :
    readN n (embed i) = n i := by
  change ((Encodable.decode (Encodable.encode i)).map n).getD 0 = n i
  rw [Encodable.encodek] <;> rfl

private theorem count_filter {ι : Type*} [Encodable ι] (I : Finset ι)
    (n : ι→ℕ) (d : ℕ) :
    (((I.map embed).filter (fun k => (readN n k).Coprime d)).card) =
      (I.filter (fun i => (n i).Coprime d)).card := by
  classical
  have e : (I.map embed).filter (fun k => (readN n k).Coprime d) =
      (I.filter (fun i => (n i).Coprime d)).map embed := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_map]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,hk⟩
      exact ⟨i,⟨hi,by simpa only [readN_embed] using hk⟩,rfl⟩
    · rintro ⟨i,⟨hi,hc⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,by simpa only [readN_embed] using hc⟩
  rw [e,Finset.card_map]

def CertificateAt (ι : Type*) (P : Finset ℕ) (Q μ E : ℝ)
    (T : Finset (List ℕ)) (W : List ℕ → ArithmeticFunction ℝ) : Prop :=
  ∀ I : Finset ι,∀ n : ι → ℕ,(∀i∈I,2≤n i)→∀Y H : ℝ,1<Y→0≤H→
   (∀i∈I,(∀p∈(n i).primeFactors,Y≤(p:ℝ))∧((n i).primeFactors.card:ℝ)≤H)→
   (∑i∈I,if (n i-2).Coprime (P.prod id) then (1:ℝ) else 0) ≤ I.card*μ+
     (∑j∈T,∑d∈(P.prod id).divisors,W j d*((∑i∈I,if n i≡2 [MOD d] then (1:ℝ) else 0)-
       ((I.filter fun a=>(n a).Coprime d).card:ℝ)/(d.totient:ℝ)))+
     E*(I.card*(H*((1+log (⌊Q⌋₊:ℝ))^2/(Y-1))))

theorem lift_certificate {ι:Type*} [Encodable ι] (P : Finset ℕ)
    (Q μ E : ℝ) (T : Finset (List ℕ)) (W : List ℕ → ArithmeticFunction ℝ)
    (cert : CertificateAt SiteRow P Q μ E T W) : CertificateAt ι P Q μ E T W := by
  classical
  intro I n hn Y H hY hH hR
  have lb : ∀ k∈I.map embed, 2≤readN n k := by
    intro k hk
    obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hk
    simpa only [readN_embed] using hn i hi
  have rough : ∀ k∈I.map embed,(∀p∈(readN n k).primeFactors,Y≤(p:ℝ))∧
      ((readN n k).primeFactors.card:ℝ)≤H := by
    intro k hk
    obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hk
    simpa only [readN_embed] using hR i hi
  have full:=cert (I.map embed) (readN n) lb Y H hY hH rough
  simpa only [count_filter,Finset.card_map,Finset.sum_map,readN_embed] using full
end H1Astra139


noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2 H1AWu H1Tail
open H1Tail.Flow
open H1Head.Pascadi (SquarePrefixes)
open scoped Topology BigOperators Classical Interval
namespace H1Tail.Flow.FixedNumerical
def goodPath (A:Band) (T:Path):Prop :=
  T.length ≤ 160 ∧ 1/(8*2^T.length) ≤ remainderLevel A T ∧
  (∀ p ∈ T,1/(2:ℝ)^170 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2-p.1 ≤ 1/(2:ℝ)^200) ∧
  ∀ S p R,T = S++(p::R) → 2*p.2 ≤ remainderLevel A S

def foldWeight (T:Path) (x:ℝ) (h:ℕ → ℝ):ℕ → ℝ :=
  T.foldr (fun p g n => ∑ r ∈ switchingPrimes (x^p.1) (x^p.2),g (n*r)) h
def literalBox (x a b:ℝ):Finset ℕ:=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)

private theorem box_data (x a b:ℝ):Uniform.box x a b = literalBox x a b:=by
  ext q
  simp only [literalBox,Uniform.box,tailInteriorPrimeBand,tailPrimeBand,Uniform.markTime,
    chenAngle,one_mul,Finset.mem_filter,and_assoc]

def rawWeight (A:Band) (T:Path) (x:ℝ) (h:ℕ → ℝ):ℝ :=
  ∑ q ∈ literalBox x A.a A.b,foldWeight T x h q
theorem foldWeight_sum (T:Chain) (x:ℝ) (h:ℕ → ℝ) (J:MarkState) :
    (∑ n ∈ (J.appendPrimeBoxes (boxes T x)).support,
      (J.appendPrimeBoxes (boxes T x)).weight n * h n) =
    ∑ q ∈ J.support,J.weight q * foldWeight (unbox T) x h q:=by
  induction T generalizing J with
  | nil => rfl
  | cons I T ih =>
    change (∑ n ∈ ((J.extend (I.box x)).appendPrimeBoxes (boxes T x)).support,
      ((J.extend (I.box x)).appendPrimeBoxes (boxes T x)).weight n * h n) = _
    rw [ih]
    exact J.extend_sum (I.box x) (foldWeight (unbox T) x h)

theorem unbox_sum (A:Band) (T:Chain) (x:ℝ) (h:ℕ → ℝ) :
    rawWeight A (unbox T) x h =
      ∑ q ∈ (A.marks T x).support,(A.marks T x).weight q * h q:=by
  unfold Band.marks
  rw [foldWeight_sum]
  simp only [MarkState.root,one_mul,rawWeight,box_data]

theorem box_path {T:Path}
    (h : ∀ p ∈ T,1/(2:ℝ)^170 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2-p.1 ≤ 1/(2:ℝ)^200) :
    ∃ R:Chain,unbox R = T:=by
  induction T with
  | nil => exact ⟨[],rfl⟩
  | cons p T ih =>
    obtain ⟨hl,ho,hw⟩:=h p List.mem_cons_self
    obtain ⟨R,hR⟩:=ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨⟨p.1,p.2,hl,ho,hw⟩ :: R,?_⟩
    change (p.1,p.2) :: unbox R = p :: T
    rw [hR]

theorem square_of_parts {T:Path} {d:ℝ}
    (h : ∀ S p R,T = S++(p::R) → 2*p.2 ≤ d-(S.map Prod.snd).sum) :
    SquarePrefixes id d (T.map Prod.snd):=by
  induction T generalizing d with
  | nil => exact trivial
  | cons p T ih =>
    rw [List.map_cons,SquarePrefixes]
    refine ⟨?_,ih ?_⟩
    · simpa only [List.map_nil,List.sum_nil,sub_zero,id] using h [] p T rfl
    · intro S q R he
      have hp:=h (p::S) q R (by rw [List.cons_append,he])
      simpa only [id,List.map_cons,List.sum_cons,sub_sub] using hp

theorem represent {A:Band} {T:Path} (h:goodPath A T) :
    ∃ R:Chain,unbox R = T ∧ R.length ≤ 160 ∧ A.Allowed R:=by
  obtain ⟨R,rfl⟩:=box_path h.2.2.1
  refine ⟨R,rfl,by simpa only [unbox,List.length_map] using h.1,?_,?_⟩
  · have hs:=square_of_parts (d:=(Uniform.level A.a)) h.2.2.2
    simpa only [unbox,List.map_map,Function.comp_def,ends] using hs
  · have hv:=h.2.1
    rw [unbox_level] at hv
    simpa only [reserve,unbox,List.length_map] using hv



end H1Tail.Flow.FixedNumerical
end
noncomputable section
open Filter Finset Real H1AWu H1ShellCounts H1Tail H1Transfer TwinH2
open H1Tail.Flow H1Tail.Flow.FixedNumerical H1Tail.WuGrid
open H1Tail.WuGrid.Fixed (theta)
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators
namespace H1Astra141

def pick (x w z:ℝ) (V:Finset ℕ) (d:ℕ):Finset SwitchedTuple :=
  let R:=switchingPrimes w z
  ({d}×ˢ(R×ˢ(R×ˢ(R×ˢIcc 1 (⌊2*x⌋₊+2))))).filter fun ⟨q,i,j,k,n⟩=>
    i<j∧j<k∧(∀p∈n.primeFactors,j≤p)∧q*(i*j*k*n)-2∈V
private theorem pick_shell (x w z:ℝ) (d:ℕ) :
    pick x w z (Ioc ⌊x⌋₊ ⌊2*x⌋₊) d = switchedShellCandidates x w z {d} := by
  ext a
  rcases a with ⟨q,i,j,k,n⟩
  rfl
/-- Equality of weighted *representations*, not of sets of product values. -/
private theorem fold_rows (A:Band) (T:Chain) (x w z:ℝ) (p:ℕ→Prop) :
    rawWeight A (unbox T) x (fun d=>∑ a∈switchedShellCandidates x w z {d},
      if p (switchedProduct a) then (1:ℝ) else 0) =
    ∑ a∈chenSwitchRows (Uniform.box x A.a A.b) (boxes T x) x w z,
      if p (shellProductValue markedSwitchLongValue a) then (1:ℝ) else 0 := by
  let M:=A.marks T x
  calc
    _ = ∑ d∈M.support,M.weight d * ∑ a∈switchedShellCandidates x w z {d},
          if p (switchedProduct a) then (1:ℝ) else 0 := unbox_sum _ _ _ _
    _ = weightedCount (M.indexedSwitchedCandidates x w z) M.indexedSwitchWeight
          (fun a=>p (MarkState.indexedSwitchValue a)) :=
        (MarkState.indexedCandidate_weightedCount M x w z (fun a=>p (switchedProduct a))).symm
    _ = _ := indexedSwitch_shell_weightedCount (Uniform.box x A.a A.b) (boxes T x) x w z p

private theorem shell_total (A:Band) (T:Chain) (x w z:ℝ) :
    rawWeight A (unbox T) x (fun d=>((pick x w z (Ioc ⌊x⌋₊ ⌊2*x⌋₊) d).card:ℝ)) =
    ((chenSwitchRows (Uniform.box x A.a A.b) (boxes T x) x w z).card:ℝ) := by
  simpa only [pick_shell,if_true,Finset.sum_const,nsmul_eq_mul,mul_one]
    using fold_rows A T x w z (fun _=>True)

private theorem prime_le_sift (Q:Finset ℕ) (T:List (Finset ℕ)) {x:ℝ} (hx:1<x) (w z:ℝ) :
    let I:=chenSwitchRows Q T x w z
    let P:=oddSievePrimes (x^((theta:ℝ)/3))
    let n:=shellProductValue markedSwitchLongValue
    (∑a∈I,if (n a-2).Prime then (1:ℝ) else 0) ≤
      ∑a∈I,if (n a-2).Coprime (P.prod id) then (1:ℝ) else 0 := by
  intro I P n
  apply Finset.sum_le_sum
  intro a ha
  by_cases h:(n a-2).Prime
  · have shell:(n a:ℝ)∈Set.Ioc (switchShellLower x) (switchShellUpper x):=(mem_filter.mp ha).2
    have hnat:=Nat.succ_le_of_lt (Finset.mem_Ioc.mp ((switchedShift_mem_Ioc_iff x (n a)).2 shell)).1
    have hcast : (⌊x⌋₊:ℝ)+1≤((n a-2:ℕ):ℝ) := by exact_mod_cast hnat
    have hlarge:x<((n a-2:ℕ):ℝ):=(Nat.lt_floor_add_one x).trans_le hcast
    have hpow:x^((theta:ℝ)/3)≤x :=
      (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num [theta] : (theta:ℝ)/3≤1)).trans_eq
        (Real.rpow_one x)
    have hc:(n a-2).Coprime (P.prod id) := by
      apply Nat.Coprime.symm
      apply Nat.coprime_prod_left_iff.mpr
      intro p hp
      have m:=mem_oddSievePrimes.mp hp
      have lt:p<n a-2:=by exact_mod_cast ((m.2.2.trans_le hpow).trans hlarge)
      exact (Nat.coprime_primes m.1 h).mpr (ne_of_lt lt)
    simp only [if_pos h,if_pos hc,le_refl]
  · rw [if_neg h]
    split <;> norm_num

def euler:ℝ:=∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/(↑p-1)^2 else 1

private theorem pick_filter (x w z:ℝ) (d:ℕ) (p:ℕ→Prop) :
    pick x w z ((Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter p) d =
      (switchedShellCandidates x w z {d}).filter (fun a=>p (switchedShift a)) := by
  rw [←pick_shell]
  ext a
  rcases a with ⟨q,i,j,k,n⟩
  simp only [pick,Finset.mem_filter,switchedShift,switchedProduct]
  tauto
def rawK (A:Band) (T:Chain) (x w z:ℝ) (V:Finset ℕ):ℝ :=
  rawWeight A (unbox T) x (fun d=>((pick x w z V d).card:ℝ))
private theorem filter_total (A:Band) (T:Chain) (x w z:ℝ) (p:ℕ→Prop) :
    rawK A T x w z ((Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter p) =
    ∑ a∈chenSwitchRows (Uniform.box x A.a A.b) (boxes T x) x w z,
      if p (shellProductValue markedSwitchLongValue a-2) then (1:ℝ) else 0 := by
  have eq (d:ℕ):((pick x w z ((Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter p) d).card:ℝ) =
      ∑ a∈switchedShellCandidates x w z {d}, if p (switchedProduct a-2) then (1:ℝ) else 0 := by
    rw [pick_filter,←Finset.sum_filter]
    simp only [switchedShift,Finset.sum_const,nsmul_eq_mul,mul_one] <;> rfl
  simpa only [rawK,eq] using fold_rows A T x w z (fun n=>p (n-2))
private theorem unshift (A:Band) (T:Chain) (x w z:ℝ) (p:ℕ→Prop) [DecidablePred p] :
    rawK A T x w z ((Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n=>p (n+2))) =
    ∑ a∈chenSwitchRows (Uniform.box x A.a A.b) (boxes T x) x w z,
      if p (shellProductValue markedSwitchLongValue a) then (1:ℝ) else 0 := by
  let V := Ioc ⌊x⌋₊ ⌊2*x⌋₊
  have hf : V.filter (fun n => p (n+2)) =
      @Finset.filter ℕ (fun n => p (n+2)) (fun n => Classical.propDecidable _) V := by
    ext n
    simp only [Finset.mem_filter]
  change rawK A T x w z (V.filter (fun n => p (n+2))) = _
  rw [hf, filter_total A T x w z (fun n => p (n+2))]
  apply Finset.sum_congr rfl
  intro a ha
  have low : 2 ≤ shellProductValue markedSwitchLongValue a := by
    have h : (shellProductValue markedSwitchLongValue a:ℝ)∈Set.Ioc (switchShellLower x) (switchShellUpper x):=(Finset.mem_filter.mp ha).2
    have t:=h.1
    rw [switchShellLower] at t
    exact_mod_cast (show (2:ℝ)≤(shellProductValue markedSwitchLongValue a:ℝ) from
      by linarith only [t, (Nat.cast_nonneg ⌊x⌋₊ : (0 : ℝ) ≤ (⌊x⌋₊ : ℝ))])
  rw [Nat.sub_add_cancel low]
  all_goals
    by_cases hp : p (shellProductValue markedSwitchLongValue a)
    · simp only [if_pos hp]
    · simp only [if_neg hp]
def rawDiff (A:Band) (T:Chain) (x w z:ℝ) (d:ℕ):ℝ :=
  rawK A T x w z ((Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n=>n+2≡2 [MOD d])) -
    rawK A T x w z ((Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n=>(n+2).Coprime d)) / ↑(d.totient)
set_option maxHeartbeats 2400000 in
private theorem raw_diff (A:Band) (T:Chain) (x w z:ℝ) (d:ℕ) :
    let I:=chenSwitchRows (Uniform.box x A.a A.b) (boxes T x) x w z
    let n:=shellProductValue markedSwitchLongValue
    rawDiff A T x w z d = (∑a∈I,if n a≡2 [MOD d] then (1:ℝ) else 0)-
        ((I.filter fun a=>(n a).Coprime d).card:ℝ)/↑(d.totient) := by
  intro I n
  have h : (∑a∈I,if (n a).Coprime d then (1:ℝ) else 0) =
        ((I.filter fun a=>(n a).Coprime d).card:ℝ) := by rw [← Finset.sum_filter]; simp
  calc
    _ = (∑ a∈I, if n a ≡ 2 [MOD d] then (1 : ℝ) else 0) -
          (∑ a∈I, if (n a).Coprime d then (1 : ℝ) else 0) / (d.totient : ℝ) :=
      congrArg₂ (fun u v : ℝ => u - v / (d.totient : ℝ))
        (unshift A T x w z (fun m => m ≡ 2 [MOD d]))
        (unshift A T x w z (fun m => m.Coprime d))
    _ = _ := by rw [h]
end H1Astra141
open H1Astra141
set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  dsimp only [OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2]
  intro envelope a b ha hab hb hn T hk hm hbx hsq s S hs hss h4 dispersion t ht δ hd
  let A:Band:=⟨a,b,ha,hab,by linarith only [hb],hn⟩
  have good:goodPath A T:=⟨hk,hm,hbx,hsq⟩
  obtain ⟨R,rfl,hkR,hR⟩:=represent good
  obtain ⟨ε,he,he8,_,witness⟩:=envelope t ht 1 zero_lt_one
  let E:=exp (8*(ε⁻¹)^3)
  have hE:0<E:=exp_pos _
  let k:= (δ/2)/E
  have hk':0<k:=div_pos (half_pos hd) hE
  have pay:=dispersion ε k he he8 hk'
  have correction:=H1Astra112.native_band_noncoprime_payment A R hkR hR
    (ε:=ε) hs hss h4 (half_pos hd)
  have θlit:(theta:ℝ)=44/75-2/1000000:=by norm_num [theta]
  filter_upwards [pay,correction,witness,eventually_gt_atTop (1:ℝ)] with x H hn' fam hx
  obtain ⟨J,W,hJ,hW,cert⟩:=fam
  simp only [←θlit] at H hW cert
  let L:=x^(theta:ℝ)
  let P:=oddSievePrimes (x^((theta:ℝ)/3))
  let w:=x^(A.level R/S)
  let z:=x^(A.level R/s)
  let I:=chenSwitchRows (Uniform.box x A.a A.b) (boxes R x) x w z
  let n:=shellProductValue markedSwitchLongValue
  let μ:ℝ:=(4*euler+t)/((44/75-2/1000000)*log x)
  have cert':H1Astra139.CertificateAt H1Astra139.SiteRow P L μ E J W := by
    dsimp only [μ]
    rw [←θlit]
    exact cert
  have hL0:1≤L:=Real.one_le_rpow hx.le (by norm_num [theta])
  have hLx:L≤x:=(Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num [theta]:(theta:ℝ)≤1)).trans_eq (Real.rpow_one _)
  obtain ⟨hy,hmin,hrough,hnc⟩:=hn' L hL0 hLx
  have hsmall:0≤2/small:=div_nonneg (by norm_num) small_pos.le
  have hmajor:=H1Astra139.lift_certificate P L μ E J W cert' I n hmin (x^small) (2/small) hy hsmall hrough
  let G (j:List ℕ):ℝ:=∑d∈(P.prod id).divisors,W j d *
    ((∑a∈I,if n a≡2 [MOD d] then (1:ℝ) else 0)-((I.filter (fun a=>(n a).Coprime d)).card:ℝ)/↑(d.totient))
  have per (j:List ℕ) (hj:j∈J):|G j|≤k*countScale x := by
    obtain ⟨hsize,factor⟩:=hW j hj
    have val:=H (W j) hsize (by
      intro l r hr hrl hlr
      obtain ⟨f,g,hf,hg,hw,hc⟩:=factor l r (hr.trans hrl) hr hlr
      exact ⟨f,g,hf,hg,hw,hc hrl⟩)
    change |∑d∈(P.prod id).divisors,W j d*rawDiff A R x (x^(remainderLevel A (unbox R)/S))
      (x^(remainderLevel A (unbox R)/s)) d|≤k*countScale x at val
    rw [unbox_level] at val
    simpa only [raw_diff] using val
  have hn0:0≤countScale x:=div_nonneg (zero_lt_one.trans hx).le (sq_nonneg _)
  have total:(∑j∈J,G j)≤(δ/2)*countScale x := by
    calc
      _ ≤ |∑j∈J,G j| := le_abs_self _
      _ ≤ ∑j∈J,|G j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑_j∈J,k*countScale x := Finset.sum_le_sum per
      _ = (J.card:ℝ)*(k*countScale x) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ E*(k*countScale x) := mul_le_mul_of_nonneg_right hJ.le (mul_nonneg hk'.le hn0)
      _ = _ := by dsimp only [k]; field_simp [hE.ne'] <;> ring
  let fee:=E*(I.card*((2/small)*((1+log (⌊L⌋₊:ℝ))^2/(x^small-1))))
  change fee≤(δ/2)*countScale x at hnc
  have hraw:(∑i∈I,if (n i-2).Coprime (P.prod id) then (1:ℝ) else 0)≤I.card*μ+δ*countScale x := by
    calc
      _ ≤ I.card*μ+(∑j∈J,G j)+fee := hmajor
      _ ≤ (I.card*μ+(δ/2)*countScale x)+(δ/2)*countScale x :=
        add_le_add (add_le_add le_rfl total) hnc
      _ = _ := by ring
  let interval := Ioc ⌊x⌋₊ ⌊2*x⌋₊
  let primes := @Finset.filter ℕ Nat.Prime (fun m => Classical.propDecidable (Nat.Prime m)) interval
  have hFilter : interval.filter Nat.Prime = primes := by
    ext m
    simp only [primes, Finset.mem_filter]
  have hPrime : rawK A R x w z (interval.filter Nat.Prime) =
      ∑ i∈I, if (n i-2).Prime then (1:ℝ) else 0 := by
    calc
      _ = rawK A R x w z primes := congrArg (rawK A R x w z) hFilter
      _ = ∑ i∈I, @ite ℝ (n i-2).Prime (Classical.propDecidable _) 1 0 :=
        filter_total A R x w z Nat.Prime
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hp : (n i-2).Prime
        · simp only [if_pos hp]
        · simp only [if_neg hp]
  change rawK A R x (x^(remainderLevel A (unbox R)/S)) (x^(remainderLevel A (unbox R)/s))
    (interval.filter Nat.Prime) ≤
    rawK A R x (x^(remainderLevel A (unbox R)/S)) (x^(remainderLevel A (unbox R)/s))
      interval*μ+δ*countScale x
  rw [unbox_level, hPrime, rawK, shell_total]
  exact (prime_le_sift (Uniform.box x A.a A.b) (boxes R x) hx w z).trans hraw
end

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
