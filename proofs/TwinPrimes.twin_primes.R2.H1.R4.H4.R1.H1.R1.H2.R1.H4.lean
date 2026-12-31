import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1
import Mathlib
namespace Vol12Aux
open Filter Finset Real
open scoped Classical Topology Interval BigOperators
noncomputable section
def init (b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant
def step:ℕ → Bool → ℝ → ℝ :=
  Nat.rec (fun b _ => init b)
    (fun _ f b s => init b + ∫ t in (2:ℝ)..max 2 s,f (!b) (t-1)/max 1 (t-1))
def V (b:Bool) (s:ℝ) := exp (-eulerMascheroniConstant)*(step ⌈s⌉₊ b s/s)
def Cof : Prop :=
  ∀ α η:ℝ,0<α→α<1→0<η→∃ M≥(2:ℝ),∀ A B y:ℝ,0≤A→B/3≤B-A→M≤y→y≤B→
  let P:=((range (⌊y⌋₊+1)).filter Nat.Prime).filter fun p:ℕ=>(p:ℝ)<y
  (((Ioc ⌊A⌋₊ ⌊B⌋₊).filter (fun n=>n.Coprime (P.prod id))).card:ℝ)≤
    (B-A)/log y*(V false (α*log B/log y)+η)
end
end Vol12Aux
/-!
December 2026 update: explicit evidence in place of project-specific typeclass assumptions.
The real angular update at the physical marked state, with its positive
cofactor tolerance and the signed return from the dyadic estimation.
Adapted in part from Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean
at 9d4c3a4 (Apache-2.0), including material copyright 2026 by Nous Research.
-/
section
open Filter Finset Real
open scoped Classical Topology Interval BigOperators

namespace RoughInput
def ProductData:Prop :=
  ∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→
    let P:=(Ioc 0 n).filter Nat.Prime
    |(∑ p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧
    ∃ E:ℝ,|E|≤K/log n∧(∏ p∈P,(1-(1:ℝ)/p))=exp (-eulerMascheroniConstant)*exp E/log n
structure Facts : Prop where
  products:ProductData
private theorem same_primes (n:ℕ) :
    (Ioc 0 n).filter Nat.Prime = (range (n+1)).filter Nat.Prime:=by
  ext p
  simp only [mem_filter,mem_Ioc,mem_range]
  constructor
  · rintro ⟨⟨_,hp⟩,hprime⟩
    exact ⟨Nat.lt_succ_of_le hp,hprime⟩
  · rintro ⟨hp,hprime⟩
    exact ⟨⟨hprime.pos,Nat.le_of_lt_succ hp⟩,hprime⟩

theorem second (h:ProductData) :
    ∃ B C:ℝ, ∀ n:ℕ,2 ≤ n →
      |(∑ p ∈ (range (n+1)).filter Nat.Prime,(1:ℝ)/p) - (log (log n)+B)| ≤ C / log n:=by
  obtain ⟨B,C,_,hb⟩:=h
  refine ⟨B,C,fun n hn => ?_⟩
  rw [← same_primes n]
  exact (hb n hn).1

theorem product_limit (h:ProductData) :
    Tendsto (fun n:ℕ => (∏ p ∈ (range (n+1)).filter Nat.Prime,(1-(1:ℝ)/p))*log n)
      atTop (𝓝 (exp (-eulerMascheroniConstant))):=by
  obtain ⟨_,C,_,hb⟩:=h
  have hex (n:ℕ) : ∃ v:ℝ,2 ≤ n → |v| ≤ C/log n ∧
      (∏ p ∈ (range (n+1)).filter Nat.Prime,(1-(1:ℝ)/p)) =
        exp (-eulerMascheroniConstant)*exp v/log n:=by
    by_cases hn:2 ≤ n
    · obtain ⟨v,hv,he⟩:=(hb n hn).2
      rw [same_primes n] at he
      exact ⟨v,fun _ => ⟨hv,he⟩⟩
    · exact ⟨0,fun h' => (hn h').elim⟩
  choose v hv using hex
  have hl:Tendsto (fun n:ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero:Tendsto v atTop (𝓝 0):=by
    apply squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hl :
      Tendsto (fun n:ℕ => C/log (n:ℝ)) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    rw [Real.norm_eq_abs]
    exact (hv n hn).1
  have hlim:Tendsto (fun n:ℕ => exp (-eulerMascheroniConstant)*exp (v n))
      atTop (𝓝 (exp (-eulerMascheroniConstant))):=by
    simpa only [Function.comp_apply,Real.exp_zero,mul_one] using
      (((Real.continuous_exp.tendsto 0).comp hzero).const_mul (exp (-eulerMascheroniConstant)))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hm:0 < log (n:ℝ):=log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [(hv n hn).2,div_mul_cancel₀ _ hm.ne']

end RoughInput
end
section
namespace FixedFamilyFacts
namespace MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
end MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
namespace MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
end MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
/- MathlibNt.SieveTheory.LiLiuPrereqWFDividedPowers -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
private def primeBox (B:Finset ℕ):ArithmeticFunction ℕ :=
  ⟨fun n => if n ∈ B ∧ n.Prime then 1 else 0,by simp [Nat.not_prime_zero]⟩
private noncomputable def dividedPower (f:ArithmeticFunction ℝ) (k:ℕ) :
    ArithmeticFunction ℝ :=
  (k.factorial:ℝ)⁻¹ • f ^ k
private noncomputable def boxWeight (B:Finset ℕ) (k:ℕ):ArithmeticFunction ℝ :=
  dividedPower (primeBox B:ArithmeticFunction ℝ) k
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSeparated -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
private noncomputable def boxProduct {ι:Type*} (s:Finset ι)
    (B:ι → Finset ℕ) (k:ι → ℕ):ArithmeticFunction ℝ :=
  ∏ i ∈ s,boxWeight (B i) (k i)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
open LiLiuPrereqWFBoxAllocation
variable {ι : Type*}
end MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFGeometricBoxes -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset LiLiuPrereqWFAdmissibility
private noncomputable def geometricLower (D ε θ:ℝ) (j:ℕ):ℝ :=
  D ^ (ε ^ 2 * (1 + θ) ^ j)
private noncomputable def geometricPrimeBox (P:Finset ℕ) (D ε θ:ℝ) (j:ℕ):Finset ℕ :=
  P.filter (fun p => p.Prime ∧ geometricLower D ε θ j ≤ (p:ℝ) ∧
    (p:ℝ) < geometricLower D ε θ (j + 1))
private noncomputable def geometricSmallPrimes (P:Finset ℕ) (D ε:ℝ):Finset ℕ :=
  P.filter (fun p => p.Prime ∧ (p:ℝ) < D ^ (ε ^ 2))
private noncomputable def geometricBoxTerm (P:Finset ℕ) (D ε θ:ℝ)
    (input:List ℕ) (ψ:ArithmeticFunction ℝ):ArithmeticFunction ℝ :=
  ψ * boxProduct input.toFinset (geometricPrimeBox P D ε θ) input.count
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSmallRosser -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset LiLiuPrereqWFAdmissibility
open scoped Classical
private noncomputable def lowerWeight (M:ℕ) (L:ℝ):ArithmeticFunction ℝ :=
  ⟨fun n =>
      let keep:Prop:=(∀ p ∈ n.primeFactors,Even ((n.primeFactors.filter (fun q => p ≤ q)).card) →
        (((n.primeFactors.filter (fun q => p ≤ q)).prod id:ℕ):ℝ) * (p:ℝ)^2 < L)
      letI:Decidable keep:=Classical.propDecidable _
      if n ∈ M.divisors ∧ (n:ℝ) < L ∧ keep then (-1:ℝ) ^ n.primeFactors.card else 0,
    by simp⟩
private noncomputable def lowerSmallWeight (P:Finset ℕ) (D ε:ℝ):ArithmeticFunction ℝ :=
  lowerWeight ((geometricSmallPrimes P D ε).prod id) (D ^ ε)
private noncomputable def upperWeight (M:ℕ) (L:ℝ):ArithmeticFunction ℝ :=
  ⟨fun n =>
      let keep:Prop:=(∀ p ∈ n.primeFactors, ¬Even ((n.primeFactors.filter (fun q => p ≤ q)).card) →
        (((n.primeFactors.filter (fun q => p ≤ q)).prod id:ℕ):ℝ) * (p:ℝ)^2 < L)
      letI:Decidable keep:=Classical.propDecidable _
      if n ∈ M.divisors ∧ (n:ℝ) < L ∧ keep then (-1:ℝ) ^ n.primeFactors.card else 0,
    by simp⟩
private noncomputable def upperSmallWeight (P:Finset ℕ) (D ε:ℝ):ArithmeticFunction ℝ :=
  upperWeight ((geometricSmallPrimes P D ε).prod id) (D ^ ε)
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFBoxProfiles -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset LiLiuPrereqWFAdmissibility
open scoped Classical
private noncomputable def boxProfile (label:ℕ → ℕ) (S:Finset ℕ):List ℕ :=
  (S.val.map label).sort (· ≥ ·)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSignedFamily -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction LiLiuPrereqWFAdmissibility
open scoped Classical
private noncomputable def signedTags (upper:Bool) (P:Finset ℕ) (D ε:ℝ)
    (label:ℕ → ℕ):Finset (List ℕ) :=
  let tagCore (t:List ℕ):Prop :=
      let b:=geometricLower D ε (ε ^ 9)
      let c:=fun j => geometricLower D ε (ε ^ 9) (j + 1)
      let cubic (u:ℕ → ℝ) :=
        ∀ (i:ℕ) (hi:i < t.length),
          i%2 = (if upper then 0 else 1) →
            ((t.take i).map u).prod * u t[i] ^ 3 < D
      ((∀ a ∈ t,1 ≤ b a) ∧
       (∀ (i j:ℕ) (hi:i < t.length) (hj:j < t.length),i ≤ j → b t[j] ≤ b t[i]) ∧
       (∀ (h:0 < t.length),b t[0] < Real.sqrt D) ∧ cubic b) ∧
      let direct:=if upper then Even t.length else ¬Even t.length
      letI:Decidable direct:=Classical.propDecidable _
      if direct then (t.map b).prod < D
      else t.Nodup ∧ (t.map c).prod < D ∧ cubic c
  letI:DecidablePred tagCore:=fun _ => Classical.propDecidable _
  (((P \ geometricSmallPrimes P D ε).powerset).image (boxProfile label)).filter tagCore
private noncomputable def signedSmallWeight (upper:Bool) (P:Finset ℕ) (D ε:ℝ)
    (r:ℕ):ArithmeticFunction ℝ :=
  let direct:=if upper then Even r else ¬Even r
  letI:Decidable direct:=Classical.propDecidable _
  if direct then SmallRosser.upperSmallWeight P D ε
  else SmallRosser.lowerSmallWeight P D ε
private noncomputable def signedFamilyTerm (upper:Bool) (P:Finset ℕ) (D ε:ℝ)
    (t:List ℕ):ArithmeticFunction ℝ :=
  (-1:ℝ) ^ t.length •
    geometricBoxTerm P D ε (ε ^ 9) t (signedSmallWeight upper P D ε t.length)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSignedSieve -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
private noncomputable def geometricSieveLabel (D ε:ℝ) (p:ℕ):ℕ :=
  if h : ∃ j:ℕ,(p:ℝ) < geometricLower D ε (ε ^ 9) (j + 1)
  then Nat.find h else 0
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSmallDensity -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset
open scoped Classical
private noncomputable def primeDensity (ω:ArithmeticFunction ℝ):ArithmeticFunction ℝ :=
  ⟨fun n => ω n / (n:ℝ),by simp⟩
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSignedRemainder -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
variable {ι : Type*}
private noncomputable def sequenceDivisibility (I:Finset ι) (a:ι → ℕ) (d:ℕ):ℝ :=
  ∑ i ∈ I,if d ∣ a i then 1 else 0
private noncomputable def sequenceSifted (I:Finset ι) (a:ι → ℕ) (P:Finset ℕ):ℝ :=
  ∑ i ∈ I,if (a i).Coprime (P.prod id) then 1 else 0
private noncomputable def sequenceRemainder (I:Finset ι) (a:ι → ℕ) (X:ℝ)
    (g:ArithmeticFunction ℝ) (d:ℕ):ℝ :=
  sequenceDivisibility I a d - X * g d
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFExternalParameters -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
private noncomputable def externalInternalLevel (Q ε:ℝ):ℝ :=
  Q ^ (1 + ε + ε ^ 9)⁻¹
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFExternalFamily -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction SmallRosser
open scoped Classical
private noncomputable def externalEdgePrimes (P:Finset ℕ) (D:ℝ):Finset ℕ :=
  P.filter (fun p => (p:ℝ) < Real.sqrt D)
private noncomputable def externalTags (upper:Bool) (P:Finset ℕ) (D ε z:ℝ) :
    Finset (List ℕ) :=
  if z ≤ Real.sqrt D then signedTags upper P D ε (geometricSieveLabel D ε)
  else if upper then
    signedTags true (externalEdgePrimes P D) D ε (geometricSieveLabel D ε)
  else {[]}
private noncomputable def externalTerm (upper:Bool) (P:Finset ℕ) (D ε z:ℝ)
    (t:List ℕ):ArithmeticFunction ℝ :=
  if z ≤ Real.sqrt D then signedFamilyTerm upper P D ε t
  else if upper then signedFamilyTerm true (externalEdgePrimes P D) D ε t else 0
private noncomputable def externalDensity (upper:Bool) (P:Finset ℕ) (D ε z:ℝ)
    (g:ArithmeticFunction ℝ):ℝ :=
  ∑ t ∈ externalTags upper P D ε z, ∑ d ∈ (P.prod id).divisors,
    externalTerm upper P D ε z t d * g d
private noncomputable def externalRemainder {ι:Type*} (upper:Bool) (P:Finset ℕ)
    (D ε z:ℝ) (I:Finset ι) (a:ι → ℕ) (X:ℝ) (g:ArithmeticFunction ℝ):ℝ :=
  ∑ t ∈ externalTags upper P D ε z, ∑ d ∈ (P.prod id).divisors,
    externalTerm upper P D ε z t d * sequenceRemainder I a X g d
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
open Filter Finset Real
open scoped Classical Topology BigOperators Interval
private noncomputable def delay:ℕ → Bool → ℝ → ℝ :=
  let a (b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant
  Nat.rec (fun b _ => a b) (fun _ f b s => a b +
    ∫ t in (2:ℝ)..max 2 s,f (!b) (t-1)/max 1 (t-1))
end FixedFamilyFacts
open FixedFamilyFacts FixedFamilyFacts.MathlibNt.SieveTheory.LiLiuPrereqWF FixedFamilyFacts.MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open Filter Finset Real
open scoped Classical Topology Interval BigOperators
structure FixedBridge : Prop where
  products:RoughInput.ProductData
  positive:(1/2:ℝ) ≤ (∏' p:ℕ,if p.Prime ∧ 2 < p then (1:ℝ) - 1 / ((p:ℝ)-1)^2 else 1)
  cofactor : Vol12Aux.Cof

end
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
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
namespace MathlibNt.SieveTheory.MertensTheorem
end MathlibNt.SieveTheory.MertensTheorem
namespace TwinH2
end TwinH2
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
/- H1WuLimitRows -/
section
noncomputable section
open MeasureTheory Filter Real Set
open scoped Interval Topology
namespace H1Tail.Flow
abbrev Fn:=ℝ → ℝ
abbrev Amount:=ℝ → ℝ → Fn
variable {M N f g : Fn} {c d : ℝ}
def meshWidth:ℝ:=1/(2:ℝ)^200
end H1Tail.Flow
end
end
/- MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayFunctions -/
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
def delayInitial (A:ℝ) (b:Bool):ℝ:=if b then 0 else A
def delayStep (A:ℝ):ℕ → Bool → ℝ → ℝ
  | 0,b, _ => delayInitial A b
  | n + 1,b,u => delayInitial A b +
      ∫ t in (2:ℝ)..max 2 u,delayStep A n (!b) (t - 1) / max 1 (t - 1)
theorem delayStep_initial (A:ℝ) (n:ℕ) (b:Bool) {u:ℝ} (hu:u ≤ 2) :
    delayStep A n b u = delayInitial A b:=by
  cases n <;> simp [delayStep,max_eq_left hu]
theorem continuous_delayStep (A:ℝ) (n:ℕ) (b:Bool) :
    Continuous (delayStep A n b):=by
  induction n generalizing b with
  | zero => exact continuous_const
  | succ n ih =>
    have hc:Continuous (fun t:ℝ =>
        delayStep A n (!b) (t - 1) / max 1 (t - 1)) :=
      ((ih (!b)).comp (continuous_id.sub continuous_const)).div
        (continuous_const.max (continuous_id.sub continuous_const))
        (fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    exact continuous_const.add
      ((intervalIntegral.continuous_primitive (fun a c => hc.intervalIntegrable a c) 2).comp
        (continuous_const.max continuous_id))
theorem delayStep_succ_eq (A:ℝ) (n:ℕ) (b:Bool) {u:ℝ}
    (hu:u ≤ (n:ℝ) + 2) :
    delayStep A (n + 1) b u = delayStep A n b u:=by
  induction n generalizing b u with
  | zero =>
    rw [delayStep_initial A 1 b (by simpa using hu),delayStep_initial A 0 b (by simpa using hu)]
  | succ n ih =>
    simp only [delayStep]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht':t ≤ max 2 u:=(uIcc_of_le (le_max_left 2 u) ▸ ht).2
    have hb:t - 1 ≤ (n:ℝ) + 2:=by
      have:max 2 u ≤ (n:ℝ) + 3:=max_le (by have:=Nat.cast_nonneg (α:=ℝ) n; linarith) (by
        push_cast at hu
        linarith)
      linarith
    change delayStep A (n + 1) (!b) (t - 1) / max 1 (t - 1) =
      delayStep A n (!b) (t - 1) / max 1 (t - 1)
    rw [ih (!b) hb]
theorem delayStep_eq_of_le (A:ℝ) {n m:ℕ} (hnm:n ≤ m)
    (b:Bool) {u:ℝ} (hu:u ≤ (n:ℝ) + 2) :
    delayStep A m b u = delayStep A n b u:=by
  induction m,hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [delayStep_succ_eq A m b (le_trans hu (by exact_mod_cast Nat.add_le_add_right hnm 2))]
    exact ih
def delayWeight (A:ℝ) (b:Bool) (u:ℝ):ℝ :=
  delayStep A ⌈u⌉₊ b u
theorem delayWeight_eq_step (A:ℝ) (n:ℕ) (b:Bool) {u:ℝ}
    (hu:u ≤ (n:ℝ) + 2) :
    delayWeight A b u = delayStep A n b u:=by
  unfold delayWeight
  rcases le_total n ⌈u⌉₊ with h | h
  · exact delayStep_eq_of_le A h b hu
  · exact (delayStep_eq_of_le A h b (by linarith [Nat.le_ceil u])).symm
theorem delayWeight_initial (A:ℝ) (b:Bool) {u:ℝ} (hu:u ≤ 2) :
    delayWeight A b u = delayInitial A b:=by
  rw [delayWeight_eq_step A 0 b (by simpa using hu)]
  rfl
theorem continuous_delayWeight (A:ℝ) (b:Bool) :
    Continuous (delayWeight A b):=by
  rw [continuous_iff_continuousAt]
  intro u
  apply (continuous_delayStep A ⌈u⌉₊ b).continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (by linarith [Nat.le_ceil u] :
    u < (⌈u⌉₊ : ℝ) + 2)] with v hv
  exact delayWeight_eq_step A ⌈u⌉₊ b hv.le
def delayIntegrand (A:ℝ) (b:Bool) (t:ℝ):ℝ :=
  delayWeight A (!b) (t - 1) / max 1 (t - 1)
theorem continuous_delayIntegrand (A:ℝ) (b:Bool) :
    Continuous (delayIntegrand A b) :=
  ((continuous_delayWeight A (!b)).comp (continuous_id.sub continuous_const)).div
    (continuous_const.max (continuous_id.sub continuous_const))
    (fun _t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
theorem delayWeight_integral (A:ℝ) (b:Bool) {u:ℝ} (hu:2 ≤ u) :
    delayWeight A b u = delayInitial A b + ∫ t in (2:ℝ)..u,delayIntegrand A b t:=by
  rw [delayWeight_eq_step A (⌈u⌉₊ + 1) b (by
    have:=Nat.le_ceil u
    push_cast
    linarith),delayStep,max_eq_right hu]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht':t ≤ u:=(uIcc_of_le hu ▸ ht).2
  unfold delayIntegrand
  rw [delayWeight_eq_step A ⌈u⌉₊ (!b) (by linarith [Nat.le_ceil u])]
def delayFunction (A:ℝ) (b:Bool) (u:ℝ):ℝ:=delayWeight A b u / u
theorem mul_delayFunction (A:ℝ) (b:Bool) {u:ℝ} (hu:u ≠ 0) :
    u * delayFunction A b u = delayWeight A b u:=by
  unfold delayFunction
  field_simp
theorem delayFunction_initial (A:ℝ) (b:Bool) {u:ℝ} (hu:u ≤ 2) :
    delayFunction A b u = delayInitial A b / u:=by
  rw [delayFunction,delayWeight_initial A b hu]
theorem continuousOn_delayFunction (A:ℝ) (b:Bool) :
    ContinuousOn (delayFunction A b) (Ioi 0) :=
  (continuous_delayWeight A b).continuousOn.div continuousOn_id
    (fun _ hu => ne_of_gt hu)
theorem delayIntegrand_eq (A:ℝ) (b:Bool) {t:ℝ} (ht:2 ≤ t) :
    delayIntegrand A b t = delayFunction A (!b) (t - 1):=by
  simp only [delayIntegrand,delayFunction,max_eq_right (by linarith:1 ≤ t - 1)]
theorem delayFunction_integral_recurrence (A:ℝ) (b:Bool) {v u:ℝ}
    (hv:2 ≤ v) (hvu:v ≤ u) :
    u * delayFunction A b u =
      v * delayFunction A b v + ∫ t in v..u,delayFunction A (!b) (t - 1):=by
  have hu:2 ≤ u:=hv.trans hvu
  rw [mul_delayFunction A b (by linarith),mul_delayFunction A b (by linarith),
    delayWeight_integral A b hu,delayWeight_integral A b hv]
  have hc:=continuous_delayIntegrand A b
  have hadd:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable 2 v) (hc.intervalIntegrable v u)
  have heq:(∫ t in v..u,delayIntegrand A b t) =
      ∫ t in v..u,delayFunction A (!b) (t - 1):=by
    apply intervalIntegral.integral_congr
    intro t ht
    exact delayIntegrand_eq A b (hv.trans (uIcc_of_le hvu ▸ ht).1)
  rw [heq] at hadd
  linarith
theorem hasDerivAt_delayWeight (A:ℝ) (b:Bool) {u:ℝ} (hu:2 < u) :
    HasDerivAt (delayWeight A b) (delayFunction A (!b) (u - 1)) u:=by
  have hd:=((continuous_delayIntegrand A b).integral_hasStrictDerivAt 2 u).hasDerivAt
  rw [delayIntegrand_eq A b hu.le] at hd
  apply (hd.const_add (delayInitial A b)).congr_of_eventuallyEq
  filter_upwards [eventually_ge_nhds hu] with v hv
  exact delayWeight_integral A b hv
theorem delayStep_nonneg {A:ℝ} (hA:0 ≤ A) (n:ℕ) (b:Bool) (u:ℝ) :
    0 ≤ delayStep A n b u:=by
  have hi : ∀ b,0 ≤ delayInitial A b:=by
    intro b
    cases b
    · exact hA
    · exact le_rfl
  induction n generalizing b u with
  | zero => exact hi b
  | succ n ih =>
    apply add_nonneg (hi b)
    apply intervalIntegral.integral_nonneg (le_max_left 2 u)
    intro t _
    exact div_nonneg (ih (!b) (t - 1)) (le_trans zero_le_one (le_max_left _ _))
theorem delayInitial_le_delayWeight {A:ℝ} (hA:0 ≤ A) (b:Bool) (u:ℝ) :
    delayInitial A b ≤ delayWeight A b u:=by
  rw [delayWeight_eq_step A (⌈u⌉₊ + 1) b (by
    push_cast
    linarith [Nat.le_ceil u])]
  change delayInitial A b ≤ delayInitial A b + _
  apply le_add_of_nonneg_right
  apply intervalIntegral.integral_nonneg (le_max_left 2 u)
  intro t _
  exact div_nonneg (delayStep_nonneg hA _ (!b) (t - 1))
    (le_trans zero_le_one (le_max_left _ _))
def jr1965DelayConstant:ℝ:=2 * Real.exp Real.eulerMascheroniConstant
def jr1965F:ℝ → ℝ:=delayFunction jr1965DelayConstant false
def jr1965f:ℝ → ℝ:=delayFunction jr1965DelayConstant true
theorem jr1965F_initial {u:ℝ} (hu:u ≤ 2) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u:=by
  simpa [jr1965F,jr1965DelayConstant,delayInitial] using
    delayFunction_initial jr1965DelayConstant false hu
theorem jr1965f_initial {u:ℝ} (hu:u ≤ 2):jr1965f u = 0:=by
  simpa [jr1965f,delayInitial] using delayFunction_initial jr1965DelayConstant true hu
theorem continuousOn_jr1965F:ContinuousOn jr1965F (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant false
theorem continuousOn_jr1965f:ContinuousOn jr1965f (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant true
theorem jr1965F_integral_recurrence {v u:ℝ} (hv:2 ≤ v) (hvu:v ≤ u) :
    u * jr1965F u = v * jr1965F v + ∫ t in v..u,jr1965f (t - 1) :=
  delayFunction_integral_recurrence jr1965DelayConstant false hv hvu
theorem jr1965F_pos {u:ℝ} (hu:0 < u):0 < jr1965F u:=by
  have hA:0 < jr1965DelayConstant:=by
    unfold jr1965DelayConstant
    positivity
  exact div_pos (lt_of_lt_of_le hA (delayInitial_le_delayWeight hA.le false u)) hu
theorem jr1965F_eq_of_le_three {u:ℝ} (hu:u ≤ 3) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u:=by
  by_cases hsmall:u ≤ 2
  · exact jr1965F_initial hsmall
  have hlarge:2 ≤ u:=le_of_lt (lt_of_not_ge hsmall)
  have h:=jr1965F_integral_recurrence le_rfl hlarge
  have hz:(∫ t in (2:ℝ)..u,jr1965f (t - 1)) = 0:=by
    calc
      _ = ∫ _t in (2:ℝ)..u,(0:ℝ):=by
        apply intervalIntegral.integral_congr
        intro t ht
        exact jr1965f_initial (by have:=(uIcc_of_le hlarge ▸ ht).2; linarith)
      _ = 0:=by simp
  rw [hz,jr1965F_initial le_rfl] at h
  apply (eq_div_iff (by linarith:u ≠ 0)).2
  nlinarith
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end
/- MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayMonotonicity -/
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
def delayDifference (A:ℝ) (u:ℝ):ℝ :=
  delayWeight A false u - delayWeight A true u
theorem continuous_delayDifference (A:ℝ):Continuous (delayDifference A) :=
  (continuous_delayWeight A false).sub (continuous_delayWeight A true)
theorem delayDifference_initial (A:ℝ) {u:ℝ} (hu:u ≤ 2) :
    delayDifference A u = A:=by
  simp [delayDifference,delayWeight_initial A _ hu,delayInitial]
theorem hasDerivAt_delayDifference (A:ℝ) {u:ℝ} (hu:2 < u) :
    HasDerivAt (delayDifference A) (-delayDifference A (u - 1) / (u - 1)) u:=by
  apply ((hasDerivAt_delayWeight A false hu).sub
    (hasDerivAt_delayWeight A true hu)).congr_deriv
  simp only [Bool.not_false,Bool.not_true,delayFunction,delayDifference]
  ring
theorem delayDifference_renewal (A:ℝ) {u:ℝ} (hu:2 ≤ u) :
    (u - 1) * delayDifference A u = ∫ t in (u - 1)..u,delayDifference A t:=by
  let P:ℝ → ℝ:=fun x => ∫ t in (1:ℝ)..x,delayDifference A t
  let R:ℝ → ℝ:=fun x => (x - 1) * delayDifference A x - (P x - P (x - 1))
  have hc:=continuous_delayDifference A
  have hP:Continuous P:=intervalIntegral.continuous_primitive
    (fun a b => hc.intervalIntegrable a b) 1
  have hR:Continuous R:=((continuous_id.sub continuous_const).mul hc).sub
    (hP.sub (hP.comp (continuous_id.sub continuous_const)))
  have hd (x:ℝ) (hx:x ∈ interior (Icc 2 u)):HasDerivAt R 0 x:=by
    rw [interior_Icc] at hx
    have hdx:=hasDerivAt_delayDifference A hx.1
    have hp:=(hc.integral_hasStrictDerivAt 1 x).hasDerivAt
    have hq:=((hc.integral_hasStrictDerivAt 1 (x - 1)).hasDerivAt).comp x
      ((hasDerivAt_id x).sub_const 1)
    apply ((((hasDerivAt_id x).sub_const 1).mul hdx).sub (hp.sub hq)).congr_deriv
    dsimp
    field_simp [ne_of_gt (show 0 < x - 1 by linarith [hx.1])]
    ring
  have hanti:AntitoneOn R (Icc 2 u):=antitoneOn_of_deriv_nonpos (convex_Icc ..)
    hR.continuousOn (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv.le)
  have hmono:MonotoneOn R (Icc 2 u):=monotoneOn_of_deriv_nonneg (convex_Icc ..)
    hR.continuousOn (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv.ge)
  have heq:R u = R 2:=le_antisymm
    (hanti ⟨le_rfl,hu⟩ ⟨hu,le_rfl⟩ hu)
    (hmono ⟨le_rfl,hu⟩ ⟨hu,le_rfl⟩ hu)
  have hi:P 2 = A:=by
    change (∫ t in (1:ℝ)..2,delayDifference A t) = A
    calc
      _ = ∫ _t in (1:ℝ)..2,A:=by
        apply intervalIntegral.integral_congr
        intro t ht
        exact delayDifference_initial A (by
          have:=(uIcc_of_le (by norm_num:(1:ℝ) ≤ 2) ▸ ht).2
          exact this)
      _ = A:=by norm_num
  have hbase:R 2 = 0:=by
    dsimp [R]
    rw [delayDifference_initial A le_rfl,hi]
    norm_num [P]
  have hadd:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable 1 (u - 1)) (hc.intervalIntegrable (u - 1) u)
  rw [hbase] at heq
  dsimp [R,P] at heq
  linarith
private theorem exists_first_zero_on {H:ℝ → ℝ} {a b:ℝ} (hab:a ≤ b)
    (hc:ContinuousOn H (Icc a b)) (ha:0 < H a) (hb:H b ≤ 0) :
    ∃ c ∈ Ioc a b,H c = 0 ∧ ∀ x ∈ Ico a c,0 < H x:=by
  have hex : ∃ x ∈ Icc a b,H x = 0 :=
    intermediate_value_Icc' hab hc ⟨hb,ha.le⟩
  let S:=Icc a b ∩ H ⁻¹' ({0}:Set ℝ)
  have hclosed:IsClosed S:=hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact:IsCompact S:=isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  have hne:S.Nonempty:=by
    rcases hex with ⟨x,hx,hz⟩
    exact ⟨x,hx,hz⟩
  obtain ⟨c,hcS,hmin⟩:=hcompact.exists_isMinOn hne continuous_id.continuousOn
  have hcz:H c = 0:=hcS.2
  have hac:a < c:=lt_of_le_of_ne hcS.1.1 (by
    intro h
    rw [← h] at hcz
    linarith)
  refine ⟨c,⟨hac,hcS.1.2⟩,hcz, ?_⟩
  intro x hx
  by_contra hpos
  have hxnonpos:H x ≤ 0:=le_of_not_gt hpos
  obtain ⟨y,hy,hyz⟩:=intermediate_value_Icc' hx.1
    (hc.mono (Icc_subset_Icc le_rfl (hx.2.le.trans hcS.1.2))) ⟨hxnonpos,ha.le⟩
  have hcy:c ≤ y:=hmin ⟨⟨hy.1,hy.2.trans (hx.2.le.trans hcS.1.2)⟩,hyz⟩
  linarith [hy.2,hx.2]
theorem delayDifference_pos {A:ℝ} (hA:0 < A) (u:ℝ) :
    0 < delayDifference A u:=by
  by_cases hu:u ≤ 2
  · simpa [delayDifference_initial A hu] using hA
  by_contra hpos
  have hu':2 ≤ u:=(lt_of_not_ge hu).le
  obtain ⟨c,hc,hzero,hbefore⟩:=exists_first_zero_on hu'
    (continuous_delayDifference A).continuousOn
    (by simpa [delayDifference_initial A le_rfl] using hA) (le_of_not_gt hpos)
  have hposbefore (t:ℝ) (ht:t < c):0 < delayDifference A t:=by
    by_cases ht2:t ≤ 2
    · simpa [delayDifference_initial A ht2] using hA
    · exact hbefore t ⟨(lt_of_not_ge ht2).le,ht⟩
  have hint:0 < ∫ t in (c - 1)..c,delayDifference A t:=by
    apply intervalIntegral.integral_pos (by linarith) (continuous_delayDifference A).continuousOn
    · intro t ht
      rcases ht.2.eq_or_lt with h | h
      · rw [h,hzero]
      · exact (hposbefore t h).le
    · exact ⟨c - 1,⟨le_rfl,by linarith⟩,hposbefore _ (by linarith)⟩
  have hrenew:=delayDifference_renewal A hc.1.le
  rw [hzero,mul_zero] at hrenew
  linarith
theorem delayFunction_lower_lt_upper {A u:ℝ} (hA:0 < A) (hu:0 < u) :
    delayFunction A true u < delayFunction A false u:=by
  have h:=delayDifference_pos hA u
  exact (div_lt_div_iff_of_pos_right hu).2 (sub_pos.mp h)
theorem jr1965f_lt_jr1965F {u:ℝ} (hu:0 < u):jr1965f u < jr1965F u :=
  delayFunction_lower_lt_upper (by unfold jr1965DelayConstant; positivity) hu
theorem hasDerivAt_delayFunction (A:ℝ) (b:Bool) {u:ℝ} (hu:2 < u) :
    HasDerivAt (delayFunction A b)
      ((delayFunction A (!b) (u - 1) - delayFunction A b u) / u) u:=by
  apply ((hasDerivAt_delayWeight A b hu).div (hasDerivAt_id u)
    (ne_of_gt (show 0 < u by linarith))).congr_deriv
  dsimp [delayFunction]
  field_simp
theorem hasDerivAt_jr1965F {u:ℝ} (hu:2 < u) :
    HasDerivAt jr1965F ((jr1965f (u - 1) - jr1965F u) / u) u :=
  hasDerivAt_delayFunction jr1965DelayConstant false hu
theorem hasDerivAt_jr1965f {u:ℝ} (hu:2 < u) :
    HasDerivAt jr1965f ((jr1965F (u - 1) - jr1965f u) / u) u :=
  hasDerivAt_delayFunction jr1965DelayConstant true hu
private theorem hasDerivAt_jr1965F_initial {u:ℝ} (hu:0 < u) (hu3:u < 3) :
    HasDerivAt jr1965F (-jr1965DelayConstant / u ^ 2) u:=by
  have hd:=(hasDerivAt_const u jr1965DelayConstant).div
    (hasDerivAt_id u) (ne_of_gt hu)
  have hd':HasDerivAt (fun x:ℝ => jr1965DelayConstant / x)
      (-jr1965DelayConstant / u ^ 2) u:=hd.congr_deriv (by simp)
  apply hd'.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hu3] with x hx
  exact jr1965F_eq_of_le_three hx.le
private theorem jr1965F_antitoneOn_before {c:ℝ}
    (hbefore : ∀ x ∈ Ico 3 c,jr1965f (x - 1) < jr1965F x) :
    AntitoneOn jr1965F (Ioc 0 c):=by
  have hd (x:ℝ) (hx:x ∈ interior (Ioc 0 c)) :
      DifferentiableAt ℝ jr1965F x ∧ deriv jr1965F x ≤ 0:=by
    rw [interior_Ioc] at hx
    by_cases hx2:x ≤ 2
    · have h:=hasDerivAt_jr1965F_initial hx.1 (by linarith)
      refine ⟨h.differentiableAt, ?_⟩
      rw [h.deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by
        unfold jr1965DelayConstant; positivity))
        (sq_nonneg x)
    · have hx2':2 < x:=lt_of_not_ge hx2
      have h:=hasDerivAt_jr1965F hx2'
      refine ⟨h.differentiableAt, ?_⟩
      rw [h.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ hx.1.le
      apply sub_nonpos.mpr
      by_cases hx3:x ≤ 3
      · rw [jr1965f_initial (by linarith)]
        exact (jr1965F_pos hx.1).le
      · exact (hbefore x ⟨(lt_of_not_ge hx3).le,hx.2⟩).le
  exact antitoneOn_of_deriv_nonpos (convex_Ioc ..)
    (continuousOn_jr1965F.mono (fun _ hx => hx.1))
    (fun x hx => (hd x hx).1.differentiableWithinAt) (fun x hx => (hd x hx).2)
private theorem jr1965f_monotoneOn_of_upper_antitone {c:ℝ}
    (hF:AntitoneOn jr1965F (Ioc 0 c)):MonotoneOn jr1965f (Icc 2 c):=by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    (continuousOn_jr1965f.mono (fun _ hx => lt_of_lt_of_le (by norm_num) hx.1))
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_jr1965f hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_jr1965f hx.1).deriv]
    apply div_nonneg _ (by linarith [hx.1])
    apply sub_nonneg.mpr
    exact (jr1965f_lt_jr1965F (by linarith [hx.1])).le.trans
      (hF ⟨by linarith [hx.1],by linarith [hx.2]⟩
        ⟨by linarith [hx.1],hx.2.le⟩ (by linarith))
theorem jr1965f_sub_one_lt_jr1965F {u:ℝ} (hu:2 ≤ u) :
    jr1965f (u - 1) < jr1965F u:=by
  by_cases hu3:u ≤ 3
  · rw [jr1965f_initial (by linarith)]
    exact jr1965F_pos (by linarith)
  let H:ℝ → ℝ:=fun x => jr1965F x - jr1965f (x - 1)
  have hcont:ContinuousOn H (Icc 3 u):=by
    apply (continuousOn_jr1965F.mono (fun _ hx =>
      lt_of_lt_of_le (by norm_num) hx.1)).sub
    exact continuousOn_jr1965f.comp (continuousOn_id.sub continuousOn_const)
      (fun x hx => by change 0 < x - 1; linarith [hx.1])
  have h3:0 < H 3:=by
    dsimp [H]
    rw [jr1965f_initial (by norm_num),sub_zero]
    exact jr1965F_pos (by norm_num)
  by_contra h
  have huH:H u ≤ 0:=sub_nonpos.mpr (le_of_not_gt h)
  obtain ⟨c,hc,hzero,hbefore⟩ :=
    exists_first_zero_on (lt_of_not_ge hu3).le hcont h3 huH
  have hF:=jr1965F_antitoneOn_before
    (fun x hx => sub_pos.mp (hbefore x hx))
  have hf:=jr1965f_monotoneOn_of_upper_antitone hF
  have hf':jr1965f (c - 1) ≤ jr1965f c :=
    hf ⟨by linarith [hc.1],by linarith⟩
      ⟨by linarith [hc.1],le_rfl⟩ (by linarith)
  have hgap:=jr1965f_lt_jr1965F (show 0 < c by linarith [hc.1])
  dsimp [H] at hzero
  linarith
theorem antitoneOn_jr1965F:AntitoneOn jr1965F (Ioi 0):=by
  intro x hx y hy hxy
  exact jr1965F_antitoneOn_before
    (fun z hz => jr1965f_sub_one_lt_jr1965F (by linarith [hz.1]))
    ⟨hx,hxy⟩ ⟨hy,le_rfl⟩ hxy
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end
/- H1WuConvexDelay -/
section
noncomputable section
open Real Set MeasureTheory
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Interval
namespace H1Tail.WuGrid
def U (x:ℝ):=exp (-eulerMascheroniConstant)*jr1965F x
end H1Tail.WuGrid
end
end
/- H1AWuLogMesh -/
section
open Finset MeasureTheory Real Set
open scoped Interval
namespace H1AWu
theorem exists_log_upper_mesh {f:ℝ → ℝ} {a b e:ℝ}
    (ha:0 < a) (hab:a ≤ b) (he:0 < e)
    (hf:ContinuousOn f (Icc a b)) (hf₀ : ∀ t ∈ Icc a b,0 ≤ f t) :
    ∃ (n:ℕ) (edge g:ℕ → ℝ),edge 0 = a ∧ edge n = b ∧ Monotone edge ∧
      (∀ i ∈ Finset.range n,0 ≤ g i ∧ ∀ t ∈ Icc (edge i) (edge (i+1)),f t ≤ g i) ∧
      (∑ i ∈ Finset.range n,g i*log (edge (i+1)/edge i)) ≤ (∫ t in a..b,f t/t)+e:=by
  have hb:=ha.trans_le hab
  let r:=log (b/a)
  have hr:0 ≤ r:=log_nonneg ((le_div_iff₀ ha).2 (by simpa using hab))
  let τ:=e/(2*(r+1))
  have hτ:0 < τ:=div_pos he (by positivity)
  obtain ⟨κ,hκ,hU⟩:=Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) τ hτ
  obtain ⟨n,hn⟩:=exists_nat_gt ((b-a)/κ)
  have hn₀:(0:ℝ) < n:=(div_nonneg (sub_nonneg.mpr hab) hκ.le).trans_lt hn
  let d:=(b-a)/(n:ℝ)
  have hd:0 ≤ d:=div_nonneg (sub_nonneg.mpr hab) hn₀.le
  have hdκ:d < κ:=(div_lt_iff₀ hn₀).2 (by
    simpa only [mul_comm κ (n:ℝ)] using (div_lt_iff₀ hκ).1 hn)
  let edge (i:ℕ):=a+(i:ℝ)*d
  have h0:edge 0 = a:=by simp [edge]
  have hn':edge n = b:=by
    dsimp only [edge,d]
    field_simp [hn₀.ne']
    ring
  have hmono:Monotone edge:=by
    intro i j hij
    have hcast:(i:ℝ) ≤ (j:ℝ):=Nat.cast_le.mpr hij
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcast hd)
  have hEdge (i:ℕ):a ≤ edge i:=by
    rw [← h0]
    exact hmono (Nat.zero_le i)
  have hdiff (i:ℕ):edge (i+1)-edge i = d:=by
    simp only [edge,Nat.cast_add,Nat.cast_one]
    ring
  have hmem (i:ℕ) (hi:i+1 ≤ n) :
      Icc (edge i) (edge (i+1)) ⊆ Icc a b:=by
    intro v hv
    exact ⟨(hEdge i).trans hv.1,hv.2.trans (by simpa only [hn'] using hmono hi)⟩
  have hClose (i:ℕ) (hi:i+1 ≤ n) (v:ℝ) (hv:v ∈ Icc (edge i) (edge (i+1))) :
      |f v-f (edge i)| < τ:=by
    have hdist:dist v (edge i) < κ:=by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv.1)]
      linarith only [hv.2,hdiff i,hdκ]
    have hleft:edge i ∈ Icc (edge i) (edge (i+1)) :=
      ⟨le_rfl,hmono (Nat.le_succ i)⟩
    simpa only [Real.dist_eq] using hU v (hmem i hi hv) (edge i) (hmem i hi hleft) hdist
  let g (i:ℕ):=f (edge i)+τ
  have hcover (i:ℕ) (hi:i+1 ≤ n) :
      0 ≤ g i ∧ ∀ v ∈ Icc (edge i) (edge (i+1)),f v ≤ g i:=by
    have hleft:edge i ∈ Icc (edge i) (edge (i+1)) :=
      ⟨le_rfl,hmono (Nat.le_succ i)⟩
    refine ⟨add_nonneg (hf₀ _ (hmem i hi hleft)) hτ.le, ?_⟩
    intro v hv
    dsimp only [g]
    linarith only [(abs_lt.mp (hClose i hi v hv)).2]
  have hfdiv:ContinuousOn (fun t => f t/t) (Icc a b) :=
    hf.div continuousOn_id (fun v hv => (ha.trans_le hv.1).ne')
  have hInt :
      (∑ i ∈ Finset.range n, ∫ v in edge i..edge (i+1),f v/v) = ∫ v in a..b,f v/v:=by
    have haux (k:ℕ) (hk:k ≤ n) :
        (∑ i ∈ Finset.range k, ∫ v in edge i..edge (i+1),f v/v) =
          ∫ v in edge 0..edge k,f v/v:=by
      induction k with
      | zero => simp
      | succ k ih =>
          have hk':k ≤ n:=(Nat.le_succ k).trans hk
          rw [sum_range_succ,ih hk']
          apply intervalIntegral.integral_add_adjacent_intervals
          · apply ContinuousOn.intervalIntegrable_of_Icc (hmono (Nat.zero_le k))
            apply hfdiv.mono
            intro v hv
            exact ⟨by simpa only [h0] using hv.1,hv.2.trans (by simpa only [hn'] using hmono hk')⟩
          · exact ContinuousOn.intervalIntegrable_of_Icc (hmono (Nat.le_succ k))
              (hfdiv.mono (hmem k hk))
    simpa only [h0,hn'] using haux n le_rfl
  have hLog:(∑ i ∈ Finset.range n,log (edge (i+1)/edge i)) = r:=by
    have haux (k:ℕ) :
        (∑ i ∈ Finset.range k,log (edge (i+1)/edge i)) = log (edge k)-log (edge 0):=by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [sum_range_succ,ih,
            log_div (ha.trans_le (hEdge (k+1))).ne' (ha.trans_le (hEdge k)).ne']
          ring
    simpa only [h0,hn',r,log_div hb.ne' ha.ne'] using haux n
  have hCompare (i:ℕ) (hi:i+1 ≤ n) :
      g i*log (edge (i+1)/edge i) ≤
        (∫ v in edge i..edge (i+1),f v/v)+2*τ*log (edge (i+1)/edge i):=by
    have hle:edge i ≤ edge (i+1):=hmono (Nat.le_succ i)
    have hpos₁:=ha.trans_le (hEdge i)
    have hpos₂:=ha.trans_le (hEdge (i+1))
    have h₁c:ContinuousOn (fun v:ℝ => (f (edge i)-τ)/v) (Icc (edge i) (edge (i+1))) :=
      continuousOn_const.div continuousOn_id (fun v hv => (hpos₁.trans_le hv.1).ne')
    have h₁:=intervalIntegral.integral_mono_on (μ:=volume) hle
      (h₁c.intervalIntegrable_of_Icc hle) ((hfdiv.mono (hmem i hi)).intervalIntegrable_of_Icc hle)
      (fun v hv => div_le_div_of_nonneg_right
        (by linarith only [(abs_lt.mp (hClose i hi v hv)).1]) (hpos₁.trans_le hv.1).le)
    simp only [div_eq_mul_inv] at h₁
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hpos₁ hpos₂] at h₁
    change (f (edge i)-τ)*log (edge (i+1)/edge i) ≤ (∫ v in edge i..edge (i+1),f v/v) at h₁
    dsimp only [g]
    linarith only [h₁]
  refine ⟨n,edge,g,h0,hn',hmono,fun i hi => hcover i (mem_range.mp hi),?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n,
        ((∫ v in edge i..edge (i+1),f v/v)+2*τ*log (edge (i+1)/edge i)) :=
      sum_le_sum (fun i hi => hCompare i (mem_range.mp hi))
    _ = (∫ v in a..b,f v/v)+2*τ*r:=by
      rw [sum_add_distrib, ← mul_sum,hInt,hLog]
    _ ≤ _ := by
      have hτe:τ*(2*(r+1)) = e:=div_mul_cancel₀ _ (by positivity)
      apply add_le_add le_rfl
      nlinarith only [hτe,hτ.le]
end H1AWu
end
/- H1ShellCounts -/
section
open Filter Finset Real
open scoped Topology
namespace H1ShellCounts
noncomputable section
def countScale (x:ℝ):ℝ:=x / (log x)^2
theorem mem_shell_interval {x:ℝ} {n:ℕ} (hx:0 ≤ x) :
    n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊ ↔ x < (n:ℝ) ∧ (n:ℝ) ≤ 2*x:=by
  rw [mem_Ioc,Nat.floor_lt hx,Nat.le_floor_iff (by linarith)]
end
end H1ShellCounts
end
/- TwinH2Shells -/
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
noncomputable def twinEulerConstant:ℝ :=
  ∏' p:ℕ,if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
end TwinH2
end
/- TwinH2LinearSieve -/
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
theorem odd_linear_product_factorization (S:Finset ℕ) (hS : ∀ p ∈ S,2 < p) :
    (∏ p ∈ S,(1 - 1 / ((p:ℝ)-1))) =
      (∏ p ∈ S,(1 - 1 / (p:ℝ))) * (∏ p ∈ S,(1 - 1 / ((p:ℝ)-1)^2)):=by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp':(2:ℝ) < p:=by exact_mod_cast hS p hp
  have h₀:(p:ℝ) ≠ 0:=by linarith
  have h₁:(p:ℝ)-1 ≠ 0:=by linarith
  field_simp [h₀,h₁]
  <;> ring
noncomputable def oddSievePrimes (z:ℝ):Finset ℕ :=
  (Finset.range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ (p:ℝ) < z)
theorem mem_oddSievePrimes {z:ℝ} {p:ℕ} :
    p ∈ oddSievePrimes z ↔ p.Prime ∧ 2 < p ∧ (p:ℝ) < z:=by
  constructor
  · exact fun hp => (Finset.mem_filter.mp hp).2
  · intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp.2.2.le)),hp⟩
end TwinH2
end
/- AnalyticNumberTheory.Mertens.Basic -/
section
namespace AnalyticNumberTheory.Mertens
open Finset Real
def primesUpTo (x:ℕ):Finset ℕ :=
  (range (x + 1)).filter Nat.Prime
@[simp]
theorem mem_primesUpTo {p x:ℕ}:p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ x:=by
  simp [primesUpTo,and_comm]
noncomputable def primeProduct (x:ℕ):ℝ :=
  (primesUpTo x).prod fun p => 1 - 1 / (p:ℝ)
theorem abs_log_one_sub_add_le {t:ℝ} (ht0:0 < t) (htle:t ≤ 1 / 2) :
    |log (1 - t) + t| ≤ 2 * t ^ 2:=by
  have hpos:0 < 1 - t:=by linarith
  have hne:1 - t ≠ 0:=ne_of_gt hpos
  have hub:log (1 - t) ≤ -t:=by
    have h:=Real.log_le_sub_one_of_pos hpos
    linarith
  have hlb : -t - 2 * t ^ 2 ≤ log (1 - t):=by
    have hrec2:1 / (1 - t) ≤ 1 + 2 * t:=by
      rw [div_le_iff₀ hpos]
      nlinarith
    have hmul:t / (1 - t) ≤ t * (1 + 2 * t):=by
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left hrec2 (le_of_lt ht0)
    calc
      -t - 2 * t ^ 2 = -(t * (1 + 2 * t)):=by ring
      _ ≤ -(t / (1 - t)):=neg_le_neg hmul
      _ = 1 - (1 - t)⁻¹:=by field_simp [hne]; ring
      _ ≤ log (1 - t):=Real.one_sub_inv_le_log_of_pos hpos
  rw [abs_le]
  constructor <;> nlinarith
end AnalyticNumberTheory.Mertens
end
/- TwinH2IwaniecProduct -/
section
open Filter Finset Real
open scoped BigOperators Topology
namespace TwinH2.Iwaniec
open AnalyticNumberTheory.Mertens
noncomputable def oddDensity (z:ℝ):ℝ :=
  ∏ p ∈ oddSievePrimes z,(1 - 1 / ((p:ℝ) - 1))
section
end
theorem tendsto_log_floor_half_div_log :
    Tendsto (fun z:ℝ => log (⌊z / 2⌋₊ : ℝ) / log z) atTop (𝓝 1):=by
  have hlower:Tendsto (fun z:ℝ => 1 - log 4 / log z) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop:Tendsto
        (fun z:ℝ => log 4 / log z) atTop (𝓝 0)))
  have hb : ∀ᶠ z:ℝ in atTop,
      1 - log 4 / log z ≤ log (⌊z / 2⌋₊ : ℝ) / log z ∧
        log (⌊z / 2⌋₊ : ℝ) / log z ≤ 1:=by
    filter_upwards [eventually_ge_atTop (8:ℝ)] with z hz
    have hz0:0 < z:=by linarith
    have hL:0 < log z:=Real.log_pos (by linarith)
    have hnlo:z / 4 ≤ (⌊z / 2⌋₊ : ℝ):=by
      have hh:=Nat.sub_one_lt_floor (z / 2)
      linarith
    have hn0:0 < (⌊z / 2⌋₊ : ℝ) :=
      (by positivity:0 < z / 4).trans_le hnlo
    have hnhi:(⌊z / 2⌋₊ : ℝ) ≤ z :=
      (Nat.floor_le (by positivity:0 ≤ z / 2)).trans (by linarith)
    have hlo:=Real.log_le_log (by positivity:0 < z / 4) hnlo
    rw [Real.log_div hz0.ne' (by norm_num)] at hlo
    have hhi:=Real.log_le_log hn0 hnhi
    constructor
    · apply (le_div_iff₀ hL).mpr
      calc
        _ = log z - log 4:=by field_simp
        _ ≤ _ := hlo
    · exact (div_le_one hL).mpr hhi
  exact hlower.squeeze' tendsto_const_nhds
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)
section
end
end TwinH2.Iwaniec
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFDividedPowers -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
def primeBox (B:Finset ℕ):ArithmeticFunction ℕ :=
  ⟨fun n => if n ∈ B ∧ n.Prime then 1 else 0,by simp [Nat.not_prime_zero]⟩
noncomputable def dividedPower (f:ArithmeticFunction ℝ) (k:ℕ) :
    ArithmeticFunction ℝ :=
  (k.factorial:ℝ)⁻¹ • f ^ k
noncomputable def boxWeight (B:Finset ℕ) (k:ℕ):ArithmeticFunction ℝ :=
  dividedPower (primeBox B:ArithmeticFunction ℝ) k
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFCommon -/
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
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSeparated -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
noncomputable def boxProduct {ι:Type*} (s:Finset ι)
    (B:ι → Finset ℕ) (k:ι → ℕ):ArithmeticFunction ℝ :=
  ∏ i ∈ s,boxWeight (B i) (k i)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility -/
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
end MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFGeometricBoxes -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset LiLiuPrereqWFAdmissibility
noncomputable def geometricLower (D ε θ:ℝ) (j:ℕ):ℝ :=
  D ^ (ε ^ 2 * (1 + θ) ^ j)
noncomputable def geometricPrimeBox (P:Finset ℕ) (D ε θ:ℝ) (j:ℕ):Finset ℕ :=
  P.filter (fun p => p.Prime ∧ geometricLower D ε θ j ≤ (p:ℝ) ∧
    (p:ℝ) < geometricLower D ε θ (j + 1))
noncomputable def geometricSmallPrimes (P:Finset ℕ) (D ε:ℝ):Finset ℕ :=
  P.filter (fun p => p.Prime ∧ (p:ℝ) < D ^ (ε ^ 2))
noncomputable def geometricBoxTerm (P:Finset ℕ) (D ε θ:ℝ)
    (input:List ℕ) (ψ:ArithmeticFunction ℝ):ArithmeticFunction ℝ :=
  ψ * boxProduct input.toFinset (geometricPrimeBox P D ε θ) input.count
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSmallRosser -/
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
noncomputable def lowerSmallWeight (P:Finset ℕ) (D ε:ℝ):ArithmeticFunction ℝ :=
  lowerWeight ((geometricSmallPrimes P D ε).prod id) (D ^ ε)
def UpperAdmissibleSet (L:ℝ) (s:Finset ℕ):Prop :=
  ∀ p ∈ s, ¬Even ((s.filter (fun q => p ≤ q)).card) →
    (((s.filter (fun q => p ≤ q)).prod id:ℕ):ℝ) * (p:ℝ) ^ 2 < L
noncomputable def upperWeight (M:ℕ) (L:ℝ):ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ M.divisors ∧ (n:ℝ) < L ∧
      UpperAdmissibleSet L n.primeFactors then (-1:ℝ) ^ n.primeFactors.card else 0,
    by simp⟩
noncomputable def upperSmallWeight (P:Finset ℕ) (D ε:ℝ):ArithmeticFunction ℝ :=
  upperWeight ((geometricSmallPrimes P D ε).prod id) (D ^ ε)
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFBoxProfiles -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset LiLiuPrereqWFAdmissibility
open scoped Classical
noncomputable def boxProfile (label:ℕ → ℕ) (S:Finset ℕ):List ℕ :=
  (S.val.map label).sort (· ≥ ·)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSignedFamily -/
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
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSignedSieve -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
noncomputable def geometricSieveLabel (D ε:ℝ) (p:ℕ):ℕ :=
  if h : ∃ j:ℕ,(p:ℝ) < geometricLower D ε (ε ^ 9) (j + 1)
  then Nat.find h else 0
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSmallDensity -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset
open scoped Classical
noncomputable def primeDensity (ω:ArithmeticFunction ℝ):ArithmeticFunction ℝ :=
  ⟨fun n => ω n / (n:ℝ),by simp⟩
@[simp]
theorem primeDensity_apply (ω:ArithmeticFunction ℝ) (n:ℕ) :
    primeDensity ω n = ω n / (n:ℝ):=rfl
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFIntervalDensity -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open Finset
open scoped Classical
def DimensionOneProductBound (P:Finset ℕ) (g:ℕ → ℝ) (K:ℝ):Prop :=
  ∀ w z:ℝ,2 ≤ w → w < z →
    (∏ p ∈ P.filter (fun p:ℕ => p.Prime ∧ w ≤ (p:ℝ) ∧ (p:ℝ) < z),
      (1 - g p)⁻¹) ≤ Real.log z / Real.log w * (1 + K / Real.log w)
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSignedRemainder -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
variable {ι : Type*}
noncomputable def sequenceDivisibility (I:Finset ι) (a:ι → ℕ) (d:ℕ):ℝ :=
  ∑ i ∈ I,if d ∣ a i then 1 else 0
noncomputable def sequenceSifted (I:Finset ι) (a:ι → ℕ) (P:Finset ℕ):ℝ :=
  ∑ i ∈ I,if (a i).Coprime (P.prod id) then 1 else 0
noncomputable def sequenceRemainder (I:Finset ι) (a:ι → ℕ) (X:ℝ)
    (g:ArithmeticFunction ℝ) (d:ℕ):ℝ :=
  sequenceDivisibility I a d - X * g d
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFUnmaskedRemainder -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
variable {ι : Type*}
noncomputable def progressionDensity (a:ℕ):ArithmeticFunction ℝ :=
  ⟨fun d => if d.Coprime a then (d.totient:ℝ)⁻¹ else 0,by simp⟩
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFExternalParameters -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
noncomputable def externalInternalLevel (Q ε:ℝ):ℝ :=
  Q ^ (1 + ε + ε ^ 9)⁻¹
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFExternalFamily -/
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
noncomputable def externalRemainder {ι:Type*} (upper:Bool) (P:Finset ℕ)
    (D ε z:ℝ) (I:Finset ι) (a:ι → ℕ) (X:ℝ) (g:ArithmeticFunction ℝ):ℝ :=
  ∑ t ∈ externalTags upper P D ε z, ∑ d ∈ (P.prod id).divisors,
    externalTerm upper P D ε z t d * sequenceRemainder I a X g d
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
open Real MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Interval
theorem fixedPublicStep (n:ℕ):FixedFamilyFacts.delay n = delayStep jr1965DelayConstant n:=by
  induction n with
  | zero => funext b t; rw [delayStep]; rfl
  | succ n ih =>
    funext b t
    let J (b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant
    change J b + (∫ v in (2:ℝ)..max 2 t,FixedFamilyFacts.delay n (!b) (v-1)/max 1 (v-1)) = _
    rw [ih,delayStep]
    rfl
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFExternalSieve -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction SmallRosser
open JurkatRichert1965ChenGammaOneQOne
section
end
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuFouvryG9ProgressionDensity -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction SmallRosser
open scoped Classical
noncomputable def progressionOmega (v:ℕ):ArithmeticFunction ℝ :=
  ⟨fun n => (n:ℝ) * progressionDensity v n,by simp⟩
@[simp]
theorem progressionOmega_apply (v n:ℕ) :
    progressionOmega v n = (n:ℝ) * progressionDensity v n:=rfl
theorem progressionOmega_isMultiplicative (v:ℕ) :
    (progressionOmega v).IsMultiplicative:=by
  refine ⟨?_, ?_⟩
  · simp [progressionOmega,progressionDensity]
  · intro m n hmn
    change ((m * n:ℕ):ℝ) *
        (if (m * n).Coprime v then ((m * n).totient:ℝ)⁻¹ else 0) =
      ((m:ℝ) * (if m.Coprime v then (m.totient:ℝ)⁻¹ else 0)) *
      ((n:ℝ) * (if n.Coprime v then (n.totient:ℝ)⁻¹ else 0))
    simp only [Nat.totient_mul hmn,Nat.coprime_mul_iff_left,Nat.cast_mul]
    split_ifs <;> simp_all [mul_inv_rev]
    ring
@[simp]
theorem primeDensity_progressionOmega_apply (v n:ℕ) :
    primeDensity (progressionOmega v) n = progressionDensity v n:=by
  by_cases hn:n = 0
  · subst n
    simp
  · rw [primeDensity_apply,progressionOmega_apply]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast hn)
@[simp]
theorem primeDensity_progressionOmega (v:ℕ) :
    primeDensity (progressionOmega v) = progressionDensity v:=by
  ext n
  exact primeDensity_progressionOmega_apply v n
theorem progressionDensity_prime (v:ℕ) {p:ℕ} (hp:p.Prime) :
    progressionDensity v p = if p.Coprime v then 1 / ((p:ℝ) - 1) else 0:=by
  change (if p.Coprime v then (p.totient:ℝ)⁻¹ else 0) = _
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le]
  simp [one_div]
theorem progressionDensity_prime_nonneg_lt_one (v:ℕ) {p:ℕ}
    (hp:p.Prime) (hp2:2 < p) :
    0 ≤ progressionDensity v p ∧ progressionDensity v p < 1:=by
  rw [progressionDensity_prime v hp]
  have hp2r:(2:ℝ) < p:=by exact_mod_cast hp2
  split_ifs
  · constructor
    · exact div_nonneg (by norm_num) (by linarith)
    · apply (div_lt_one (by linarith:0 < (p:ℝ) - 1)).mpr
      linarith
  · norm_num
theorem progressionOmega_prime_nonneg_lt_one (v:ℕ) {p:ℕ}
    (hp:p.Prime) (hp2:2 < p) :
    0 ≤ progressionOmega v p / (p:ℝ) ∧
      progressionOmega v p / (p:ℝ) < 1:=by
  change 0 ≤ primeDensity (progressionOmega v) p ∧
    primeDensity (progressionOmega v) p < 1
  simpa only [primeDensity_progressionOmega_apply] using
    progressionDensity_prime_nonneg_lt_one v hp hp2
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.Arithmetic.MertensTheorem -/
section
namespace MathlibNt.SieveTheory.MertensTheorem
open Filter Real Finset
open scoped Topology
noncomputable def primeReciprocalSum (x:ℕ):ℝ :=
  ((range (x + 1)).filter Nat.Prime).sum (fun p => 1 / (p:ℝ))
section
theorem mertens_second_theorem (hBridge : FixedBridge) :
    ∃ B₁:ℝ, ∃ C:ℝ,
      ∀ x:ℕ,2 ≤ x →
        |primeReciprocalSum x - (log (log x) + B₁)| ≤ C / log x :=
  RoughInput.second hBridge.products
end
private lemma log_one_sub_bound {t:ℝ} (ht0:0 < t) (htle:t ≤ 1 / 2) :
    |log (1 - t) + t| ≤ 2 * t ^ 2:=by
  exact AnalyticNumberTheory.Mertens.abs_log_one_sub_add_le ht0 htle
private lemma goldbach_local_factor_pos {p:ℕ} (hp2:2 < p) :
    0 < 1 - 1 / ((p:ℝ) - 1):=by
  have hp3:(3:ℝ) ≤ p:=by exact_mod_cast hp2
  have hrec:1 / ((p:ℝ) - 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith
private lemma log_goldbach_inverse_factor_le {p:ℕ} (hp:p.Prime) (hp2:2 < p) :
    log (1 - 1 / ((p:ℝ) - 1))⁻¹ ≤
      1 / (p:ℝ) + 12 / (p:ℝ) ^ 2:=by
  have hp3:3 ≤ p:=by omega
  have hpm1:0 < (p:ℝ) - 1:=by
    have:(3:ℝ) ≤ p:=by exact_mod_cast hp3
    linarith
  have ht:0 < 1 / ((p:ℝ) - 1):=div_pos one_pos hpm1
  have htle:1 / ((p:ℝ) - 1) ≤ 1 / 2:=by
    apply one_div_le_one_div_of_le (by norm_num)
    have:(2:ℝ) ≤ (p:ℝ) - 1:=by
      have hp3r:(3:ℝ) ≤ p:=by exact_mod_cast hp3
      linarith
    linarith
  have hlocal:=log_one_sub_bound ht htle
  have hlog :
      log (1 - 1 / ((p:ℝ) - 1))⁻¹ ≤
        1 / ((p:ℝ) - 1) + 2 * (1 / ((p:ℝ) - 1)) ^ 2:=by
    rw [Real.log_inv]
    have:=(abs_le.mp hlocal).1
    nlinarith
  have hp0:(p:ℝ) ≠ 0:=by exact_mod_cast hp.ne_zero
  have hpm1ne:(p:ℝ) - 1 ≠ 0:=ne_of_gt hpm1
  have hmain :
      1 / ((p:ℝ) - 1) + 2 * (1 / ((p:ℝ) - 1)) ^ 2 ≤
        1 / (p:ℝ) + 12 / (p:ℝ) ^ 2:=by
    have hp3r:(3:ℝ) ≤ p:=by exact_mod_cast hp3
    field_simp [hp0,hpm1ne]
    nlinarith [sq_nonneg ((p:ℝ) - 3)]
  exact hlog.trans hmain
section
end
section
end
end MathlibNt.SieveTheory.MertensTheorem
end
/- MathlibNt.SieveTheory.LiLiuFouvryG9ProgressionDensityDimension -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction SmallRosser
open scoped Classical
section
end
section
end
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- BombieriVinogradov.Helpers.RealAnalysis.HarmonicIcc -/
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
/- BombieriVinogradov.Helpers.Nat.DivisorHyperbolaPairs -/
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
/- BombieriVinogradov.Helpers.RealAnalysis.DivisorReciprocal -/
section
namespace BombieriVinogradov
theorem one_div_nat_eq_divisor_reciprocal_product {n d:Nat} (hd:Dvd.dvd d n) :
    1 / (n:Real) = 1 / (d:Real) * (1 / ((n / d:Nat):Real)):=by
  rw [one_div_mul_one_div, <- Nat.cast_mul,Nat.mul_div_cancel' hd]
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.Nat.DivisorHarmonicBound -/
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
/- BombieriVinogradov.Helpers.Nat.TotientDivisorBound -/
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
/- BombieriVinogradov.Helpers.RealAnalysis.ReciprocalTotient -/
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
/- BombieriVinogradov.Helpers.Nat.ReciprocalTotientSum -/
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
/- H1SiftedShell -/
section
open Finset H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Transfer
noncomputable section
open scoped Classical
def shellPrimes (x:ℝ):Finset ℕ :=
  (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
theorem mem_shellPrimes {p:ℕ} {x:ℝ} (hx:0 ≤ x) :
    p ∈ shellPrimes x ↔ (x < (p:ℝ) ∧ (p:ℝ) ≤ 2*x) ∧ p.Prime:=by
  rw [shellPrimes,mem_filter,mem_shell_interval hx]
theorem not_two_dvd_shift {p:ℕ} (hp:p.Prime) (h:2 < p) :
    ¬2 ∣ p+2:=by
  have hod:=hp.odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩:=hod
  rintro ⟨j,hj⟩
  omega
end
end H1Transfer
end
/- H1SwitchingFactors -/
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
def switchingMarks (m:ℕ) (w z:ℝ):Finset ℕ :=
  (switchingPrimes w z).filter (· ∣ m)
private def leastPrime (S:Finset ℕ):ℕ :=
  if h:S.Nonempty then S.min' h else 1
private theorem leastPrime_mem {S:Finset ℕ} (h:S.Nonempty):leastPrime S ∈ S:=by
  rw [leastPrime,dif_pos h]
  exact min'_mem S h
private theorem leastPrime_le {S:Finset ℕ} {q:ℕ} (hq:q ∈ S):leastPrime S ≤ q:=by
  rw [leastPrime,dif_pos ⟨q,hq⟩]
  exact min'_le S q hq
def switchFirst (m:ℕ) (w z:ℝ):ℕ :=
  leastPrime (switchingMarks m w z)
def switchSecond (m:ℕ) (w z:ℝ):ℕ :=
  leastPrime ((switchingMarks m w z).erase (switchFirst m w z))
def switchThirdPrimes (m:ℕ) (w z:ℝ):Finset ℕ :=
  ((switchingMarks m w z).erase (switchFirst m w z)).erase (switchSecond m w z)
theorem switchThirdPrimes_card (m:ℕ) (w z:ℝ) :
    (switchThirdPrimes m w z).card = (switchingMarks m w z).card-2:=by
  let S:=switchingMarks m w z
  by_cases h:S.Nonempty
  · have hf:switchFirst m w z ∈ S:=leastPrime_mem h
    let T:=S.erase (switchFirst m w z)
    have hT:T.card = S.card-1:=card_erase_of_mem hf
    by_cases h₂:T.Nonempty
    · have hs:switchSecond m w z ∈ T:=leastPrime_mem h₂
      change (T.erase _).card = _
      rw [card_erase_of_mem hs,hT,Nat.sub_sub]
    · have hT₀:T = ∅ := not_nonempty_iff_eq_empty.mp h₂
      change (T.erase _).card = S.card-2
      rw [hT₀] at hT ⊢
      simp only [card_empty,erase_empty] at hT ⊢
      omega
  · have he:S = ∅ := not_nonempty_iff_eq_empty.mp h
    change ((S.erase _).erase _).card = S.card-2
    simp [he]
theorem switchThirdPrimes_card_real (m:ℕ) (w z:ℝ) :
    ((switchThirdPrimes m w z).card:ℝ) =
      max (((switchingMarks m w z).card:ℝ)-2) 0:=by
  rw [switchThirdPrimes_card]
  by_cases h:2 ≤ (switchingMarks m w z).card
  · have h':(2:ℝ) ≤ (switchingMarks m w z).card:=by exact_mod_cast h
    rw [max_eq_left (sub_nonneg.mpr h'),Nat.cast_sub h]
    norm_num
  · have h':((switchingMarks m w z).card:ℝ) ≤ 2:=by
      exact_mod_cast (show (switchingMarks m w z).card ≤ 2 by omega)
    rw [max_eq_right (sub_nonpos.mpr h'),Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
theorem switching_factorization {m c:ℕ} {w z:ℝ}
    (hm:0 < m) (hw:3 ≤ w)
    (hrough : ∀ p ∈ m.primeFactors,w ≤ (p:ℝ))
    (hsquare : ∀ p:ℕ,p.Prime → w ≤ (p:ℝ) → ¬ p^2 ∣ m)
    (hc:c ∈ switchThirdPrimes m w z) :
    let a:=switchFirst m w z
    let b:=switchSecond m w z
    let n:=m/(a*b*c)
    a ∈ switchingPrimes w z ∧ b ∈ switchingPrimes w z ∧ c ∈ switchingPrimes w z ∧
      a < b ∧ b < c ∧ 0 < n ∧ n ≤ m ∧ a*b*c*n = m ∧ ∀ p ∈ n.primeFactors,b ≤ p:=by
  dsimp only
  let S:=switchingMarks m w z
  let a:=switchFirst m w z
  let T:=S.erase a
  let b:=switchSecond m w z
  let d:=a*b*c
  let n:=m/d
  change c ∈ T.erase b at hc
  obtain ⟨hcb,hcT⟩:=mem_erase.mp hc
  have hbT:b ∈ T:=leastPrime_mem ⟨c,hcT⟩
  obtain ⟨hba,hbS⟩:=mem_erase.mp hbT
  have haS:a ∈ S:=leastPrime_mem ⟨b,hbS⟩
  have hcS:c ∈ S:=(mem_erase.mp hcT).2
  have hab:a < b:=lt_of_le_of_ne (leastPrime_le hbS) hba.symm
  have hbc:b < c:=lt_of_le_of_ne (leastPrime_le hcT) hcb.symm
  obtain ⟨har,had⟩:=mem_filter.mp haS
  obtain ⟨hbr,hbd⟩:=mem_filter.mp hbS
  obtain ⟨hcr,hcd⟩:=mem_filter.mp hcS
  have hap:=(mem_switchingPrimes.mp har).1
  have hbp:=(mem_switchingPrimes.mp hbr).1
  have hcp:=(mem_switchingPrimes.mp hcr).1
  have hAB:(a*b) ∣ m:=((Nat.coprime_primes hap hbp).mpr hab.ne).mul_dvd_of_dvd_of_dvd had hbd
  have hC:(a*b).Coprime c :=
    ((Nat.coprime_primes hap hcp).mpr (hab.trans hbc).ne).mul_left
      ((Nat.coprime_primes hbp hcp).mpr hbc.ne)
  have hd:d ∣ m:=hC.mul_dvd_of_dvd_of_dvd hAB hcd
  have hdpos:0 < d:=mul_pos (mul_pos hap.pos hbp.pos) hcp.pos
  have hn:0 < n:=Nat.div_pos (Nat.le_of_dvd hm hd) hdpos
  have hprod:d*n = m:=by rw [mul_comm]; exact Nat.div_mul_cancel hd
  change a ∈ _ ∧ b ∈ _ ∧ c ∈ _ ∧ a < b ∧ b < c ∧ 0 < n ∧ n ≤ m ∧
    d*n = m ∧ ∀ p ∈ n.primeFactors,b ≤ p
  refine ⟨har,hbr,hcr,hab,hbc,hn,Nat.div_le_self _ _, hprod, ?_⟩
  intro p hp
  obtain ⟨hpp,hpn, _⟩:=Nat.mem_primeFactors.mp hp
  have hpm:p ∣ m:=by
    rw [← hprod]
    exact hpn.trans (dvd_mul_left n d)
  have hpw:=hrough p (Nat.mem_primeFactors.mpr ⟨hpp,hpm,hm.ne'⟩)
  by_contra! h
  have hp₂:2 < p:=by
    exact_mod_cast (show (2:ℝ) < p by linarith)
  have hpz:(p:ℝ) < z :=
    (by exact_mod_cast h:(p:ℝ) < b).trans (mem_switchingPrimes.mp hbr).2.2.2
  have hpS:p ∈ S:=mem_filter.mpr ⟨mem_switchingPrimes.mpr ⟨hpp,hp₂,hpw,hpz⟩,hpm⟩
  have hpa:p ≠ a:=by
    intro hpa
    have hpd:p ∣ d:=by
      rw [hpa]
      exact (dvd_mul_right a b).trans (dvd_mul_right (a*b) c)
    exact hsquare p hpp hpw (by rw [pow_two, ← hprod]; exact Nat.mul_dvd_mul hpd hpn)
  exact (not_le_of_gt h) (leastPrime_le (mem_erase.mpr ⟨hpa,hpS⟩))
end
end H1Transfer
end
/- H1AWuPrimeIntervalMass -/
section
open Finset Filter Real H1Transfer
open MathlibNt.SieveTheory.MertensTheorem
open scoped Topology
namespace H1AWu
private theorem reciprocalPrimeInterval_eq_sub {A B:ℕ} (hAB:A ≤ B) :
    (∑ p ∈ (Ioc A B).filter Nat.Prime,1/(p:ℝ)) =
      primeReciprocalSum B-primeReciprocalSum A:=by
  let S (n:ℕ):=(range (n+1)).filter Nat.Prime
  have hsub:S A ⊆ S B:=by
    intro p hp
    have h:=mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have:=mem_range.mp h.1; omega),h.2⟩
  have hdiff:S B \ S A = (Ioc A B).filter Nat.Prime:=by
    ext p
    change p ∈ S B \ S A ↔ p ∈ (Ioc A B).filter Nat.Prime
    rw [Finset.mem_sdiff]
    simp only [S,mem_filter,mem_range,mem_Ioc]
    constructor
    · rintro ⟨⟨hB,hprime⟩,hA⟩
      exact ⟨⟨by have hn : ¬p < A+1:=fun h => hA ⟨h,hprime⟩; omega,by omega⟩,hprime⟩
    · rintro ⟨⟨hA,hB⟩,hprime⟩
      exact ⟨⟨by omega,hprime⟩,fun h => by have:=h.1; omega⟩
  rw [← hdiff]
  exact (eq_sub_iff_add_eq).2 (sum_sdiff hsub)
section
theorem exists_reciprocalPrimeInterval_log_error (hBridge : FixedBridge) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ A B:ℕ,2 ≤ A → A ≤ B →
      |(∑ p ∈ (Ioc A B).filter Nat.Prime,1/(p:ℝ)) -
        (log (log (B:ℝ))-log (log (A:ℝ)))| ≤ C/log (A:ℝ):=by
  obtain ⟨M,C,hM⟩:=(mertens_second_theorem (hBridge := hBridge))
  refine ⟨2*|C|, by positivity, ?_⟩
  intro A B hA hAB
  have hB:=hA.trans hAB
  have hA₁:1 < (A:ℝ):=by exact_mod_cast (by omega:1 < A)
  have hlogA:=log_pos hA₁
  have hlogAB:=log_le_log (zero_lt_one.trans hA₁) (by exact_mod_cast hAB:(A:ℝ) ≤ B)
  have hlogB:=hlogA.trans_le hlogAB
  let e (N:ℕ):=primeReciprocalSum N-(log (log (N:ℝ))+M)
  have hEA : |e A| ≤ |C|/log (A:ℝ):=(hM A hA).trans
    (div_le_div_of_nonneg_right (le_abs_self _) hlogA.le)
  have hEB : |e B| ≤ |C|/log (A:ℝ):=(hM B hB).trans
    ((div_le_div_of_nonneg_right (le_abs_self _) hlogB.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hlogA hlogAB))
  rw [reciprocalPrimeInterval_eq_sub hAB]
  have hdiff:primeReciprocalSum B-primeReciprocalSum A -
      (log (log (B:ℝ))-log (log (A:ℝ))) = e B-e A:=by
    dsimp only [e]
    ring
  rw [hdiff]
  calc
    _ ≤ |e B|+|e A| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (e B) (-e A)
    _ ≤ |C|/log (A:ℝ)+|C|/log (A:ℝ):=add_le_add hEB hEA
    _ = _ := by ring
end
theorem switchingPrimes_eq_ceil_interval {w z:ℝ} (hw:3 ≤ w) (hwz:w ≤ z) :
    switchingPrimes w z = (Ioc (⌈w⌉₊-1) (⌈z⌉₊-1)).filter Nat.Prime:=by
  have hwceil:0 < ⌈w⌉₊ := Nat.lt_ceil.mpr (by simp only [Nat.cast_zero]; linarith only [hw])
  have hzceil:0 < ⌈z⌉₊ := hwceil.trans_le (Nat.ceil_mono hwz)
  ext p
  rw [mem_switchingPrimes,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨hp, _, hwp,hpz⟩
    have hwp' : ⌈w⌉₊ ≤ p:=Nat.ceil_le.mpr hwp
    have hpz':p < ⌈z⌉₊ := Nat.lt_ceil.mpr hpz
    exact ⟨⟨by omega,by omega⟩,hp⟩
  · rintro ⟨⟨hl,hu⟩,hp⟩
    have hwp:w ≤ (p:ℝ):=Nat.ceil_le.mp (by omega)
    have hpz:(p:ℝ) < z:=Nat.lt_ceil.mp (by omega)
    have h₂:2 < p:=by exact_mod_cast (by linarith:(2:ℝ) < (p:ℝ))
    exact ⟨hp,h₂,hwp,hpz⟩
section
theorem exists_switchingPrimes_reciprocal_log_error (hBridge : FixedBridge) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ w z:ℝ,3 ≤ w → w ≤ z →
      let A := ⌈w⌉₊-1
      let B := ⌈z⌉₊-1
      |(∑ p ∈ switchingPrimes w z,1/(p:ℝ)) -
        (log (log (B:ℝ))-log (log (A:ℝ)))| ≤ C/log (A:ℝ):=by
  obtain ⟨C,hC,h⟩:=(exists_reciprocalPrimeInterval_log_error (hBridge := hBridge))
  refine ⟨C,hC,?_⟩
  intro w z hw hwz
  dsimp only
  rw [switchingPrimes_eq_ceil_interval hw hwz]
  have hw':3 ≤ ⌈w⌉₊ := by exact_mod_cast hw.trans (Nat.le_ceil w)
  exact h _ _ (by omega) (Nat.sub_le_sub_right (Nat.ceil_mono hwz) 1)
end
private theorem log_log_ceil_sub_one_error (w:ℝ) (hw:3 ≤ w) :
    let A:ℝ:=((⌈w⌉₊-1:ℕ):ℝ)
    0 ≤ log (log w)-log (log A) ∧
      log (log w)-log (log A) ≤ 1/(2*log A):=by
  let A:ℝ:=((⌈w⌉₊-1:ℕ):ℝ)
  have hwn:3 ≤ ⌈w⌉₊ := by exact_mod_cast hw.trans (Nat.le_ceil w)
  have hA₂:2 ≤ A:=by
    dsimp only [A]
    exact_mod_cast (by omega:2 ≤ ⌈w⌉₊-1)
  have hAt:A < w:=Nat.lt_ceil.mp (by omega)
  have hAt':w ≤ A+1:=by
    have he:((⌈w⌉₊ : ℕ):ℝ) = A+1:=by
      dsimp [A]
      rw [Nat.cast_sub (by omega:1 ≤ ⌈w⌉₊),Nat.cast_one]
      ring
    rw [← he]
    exact Nat.le_ceil w
  have hA₀:0 < A:=by linarith
  have hw₀:0 < w:=by linarith
  have hlA:0 < log A:=log_pos (by linarith)
  have hlw:0 < log w:=log_pos (by linarith)
  have h₁:(log w-log A) ≤ (w-A)/A:=by
    rw [← log_div hw₀.ne' hA₀.ne', ← div_sub_one hA₀.ne']
    exact log_le_sub_one_of_pos (div_pos hw₀ hA₀)
  have h₂:log (log w)-log (log A) ≤ (log w-log A)/log A:=by
    rw [← log_div hlw.ne' hlA.ne', ← div_sub_one hlA.ne']
    exact log_le_sub_one_of_pos (div_pos hlw hlA)
  constructor
  · exact sub_nonneg.mpr (log_le_log hlA (log_le_log hA₀ hAt.le))
  · refine h₂.trans ?_
    calc
      _ ≤ (1/A)/log A:=div_le_div_of_nonneg_right
        (h₁.trans (div_le_div_of_nonneg_right (by linarith) hA₀.le)) hlA.le
      _ ≤ (1/2)/log A:=div_le_div_of_nonneg_right
        (one_div_le_one_div_of_le (by norm_num) hA₂) hlA.le
      _ = _ := by rw [div_div]
section
theorem eventually_switchingPrimes_reciprocal_rpow (hBridge : FixedBridge) {η tolerance:ℝ}
    (hη:0 < η) (hTol:0 < tolerance) :
    ∀ᶠ x:ℝ in atTop, ∀ a b:ℝ,η ≤ a → a ≤ b →
      |(∑ p ∈ switchingPrimes (x^a) (x^b),1/(p:ℝ))-log (b/a)| ≤ tolerance:=by
  obtain ⟨C,hC,hCbound⟩:=(exists_switchingPrimes_reciprocal_log_error (hBridge := hBridge))
  let T:=exp ((C+1)/tolerance)
  have hT:0 < T:=exp_pos _
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hη).eventually_ge_atTop (max 3 (T+1))] with x hx hxη
  intro a b ha hab
  have hx₀:0 < x:=zero_lt_one.trans hx
  have hxlog:0 < log x:=log_pos hx
  have ha₀:0 < a:=hη.trans_le ha
  have hb₀:0 < b:=ha₀.trans_le hab
  let w:=x^a
  let z:=x^b
  have hwM:max 3 (T+1) ≤ w:=hxη.trans (rpow_le_rpow_of_exponent_le hx.le ha)
  have hw:3 ≤ w:=(le_max_left _ _).trans hwM
  have hwz:w ≤ z:=rpow_le_rpow_of_exponent_le hx.le hab
  let A:ℝ:=((⌈w⌉₊-1:ℕ):ℝ)
  let B:ℝ:=((⌈z⌉₊-1:ℕ):ℝ)
  have hwa:w ≤ A+1:=by
    have h3:3 ≤ ⌈w⌉₊ := by exact_mod_cast hw.trans (Nat.le_ceil w)
    have he:((⌈w⌉₊ : ℕ):ℝ) = A+1:=by
      dsimp [A]
      rw [Nat.cast_sub (by omega:1 ≤ ⌈w⌉₊),Nat.cast_one]
      ring
    rw [← he]
    exact Nat.le_ceil w
  have hTA:T ≤ A:=by linarith only [(le_max_right 3 (T+1)).trans hwM,hwa]
  have hAlog:0 < log A:=log_pos (by linarith)
  have hAB:A ≤ B:=by
    change ((⌈w⌉₊-1:ℕ):ℝ) ≤ ((⌈z⌉₊-1:ℕ):ℝ)
    exact_mod_cast Nat.sub_le_sub_right (Nat.ceil_mono hwz) 1
  have hAlogB:log A ≤ log B:=log_le_log (by linarith) hAB
  have hW:=log_log_ceil_sub_one_error w hw
  have hZ:=log_log_ceil_sub_one_error z (hw.trans hwz)
  have hE:=hCbound w z hw hwz
  let s := ∑ p ∈ switchingPrimes w z,1/(p:ℝ)
  have hE' : |s-(log (log B)-log (log A))| ≤ C/log A:=hE
  have hW' : |log (log w)-log (log A)| ≤ 1/(2*log A):=by
    rw [abs_of_nonneg hW.1]
    exact hW.2
  have hZ' : |log (log z)-log (log B)| ≤ 1/(2*log A):=by
    rw [abs_of_nonneg hZ.1]
    exact hZ.2.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hAlogB (by norm_num)))
  have hmain:log (log z)-log (log w) = log (b/a):=by
    dsimp [w,z]
    rw [log_rpow hx₀,log_rpow hx₀,log_mul hb₀.ne' hxlog.ne',log_mul ha₀.ne' hxlog.ne',
      log_div hb₀.ne' ha₀.ne']
    ring
  have hEq:s-log (b/a) = (s-(log (log B)-log (log A))) +
      (log (log w)-log (log A)) -(log (log z)-log (log B)):=by
    rw [← hmain]
    ring
  change |s-log (b/a)| ≤ tolerance
  rw [hEq]
  have hlogT:(C+1)/tolerance ≤ log A:=by
    have h:=log_le_log hT hTA
    simpa only [T,log_exp] using h
  calc
    _ ≤ |s-(log (log B)-log (log A))|+|log (log w)-log (log A)|+
        |log (log z)-log (log B)| := by
      calc
        _ ≤ |(s-(log (log B)-log (log A)))+(log (log w)-log (log A))|+
            |log (log z)-log (log B)| := by
          simpa only [sub_eq_add_neg,abs_neg] using abs_add_le
            ((s-(log (log B)-log (log A)))+(log (log w)-log (log A)))
            (-(log (log z)-log (log B)))
        _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ C/log A+1/(2*log A)+1/(2*log A):=add_le_add (add_le_add hE' hW') hZ'
    _ = (C+1)/log A:=by field_simp [hAlog.ne']; ring
    _ ≤ _ := (div_le_iff₀ hAlog).2 (by
      have h:=(div_le_iff₀ hTol).mp hlogT
      linarith only [h])
end
end H1AWu
end
/- H1AWuPrimeAngularMass -/
section
open Finset Filter Real Set H1Transfer
open scoped Interval Topology
namespace H1AWu
noncomputable section
def chenAngle (x u:ℝ) (p:ℕ):ℝ:=log (p:ℝ)/(u*log x)
theorem chenAngle_mem_Ico {x u a b:ℝ} {p:ℕ} (hx:1 < x) (hu:0 < u)
    (hp:p ∈ switchingPrimes (x^(u*a)) (x^(u*b))):chenAngle x u p ∈ Ico a b:=by
  obtain ⟨hprime,_,hlo,hhi⟩:=mem_switchingPrimes.mp hp
  have hx₀:0 < x:=zero_lt_one.trans hx
  have hp₀:0 < (p:ℝ):=by exact_mod_cast hprime.pos
  have hden:0 < u*log x:=mul_pos hu (log_pos hx)
  have h₁:=log_le_log (rpow_pos_of_pos hx₀ _) hlo
  have h₂:=log_lt_log hp₀ hhi
  rw [log_rpow hx₀] at h₁ h₂
  exact ⟨(le_div_iff₀ hden).2 (by simpa only [mul_comm u a,mul_assoc] using h₁),
    (div_lt_iff₀ hden).2 (by simpa only [mul_comm u b,mul_assoc] using h₂)⟩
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
section
theorem eventually_switchingPrimes_weighted_upper (hBridge : FixedBridge) {a b u₀ e:ℝ} {f:ℝ → ℝ}
    (ha:0 < a) (hab:a ≤ b) (hu₀:0 < u₀) (he:0 < e)
    (hf:ContinuousOn f (Icc a b)) (hf₀ : ∀ t ∈ Icc a b,0 ≤ f t) :
    ∀ᶠ x:ℝ in atTop, ∀ u ≥ u₀,
      (∑ p ∈ switchingPrimes (x^(u*a)) (x^(u*b)),1/(p:ℝ)*f (chenAngle x u p)) ≤
        (∫ t in a..b,f t/t)+e:=by
  obtain ⟨n,edge,g,hzero,hn,hmono,hg,hmesh⟩ :=
    exists_log_upper_mesh ha hab (half_pos he) hf hf₀
  have hEdge (i:ℕ):a ≤ edge i:=by rw [← hzero]; exact hmono (Nat.zero_le i)
  let G := ∑ i ∈ Finset.range n,g i
  have hG:0 ≤ G:=sum_nonneg fun i hi => (hg i hi).1
  let ε:=e/(2*(G+1))
  have hε:0 < ε:=div_pos he (by positivity)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (eventually_switchingPrimes_reciprocal_rpow (hBridge := hBridge)) (mul_pos hu₀ ha) hε] with x hx hM
  intro u hu
  have hu':0 < u:=hu₀.trans_le hu
  let cut (i:ℕ):=x^(u*edge i)
  have hcut:Monotone cut:=fun i j hij =>
    rpow_le_rpow_of_exponent_le hx.le (mul_le_mul_of_nonneg_left (hmono hij) hu'.le)
  let F (p:ℕ):=1/(p:ℝ)*f (chenAngle x u p)
  have hsum:=switchingPrimes_sum_mesh F hcut n
  have hcell (i:ℕ) (hi:i ∈ Finset.range n) :
      (∑ p ∈ switchingPrimes (cut i) (cut (i+1)),F p) ≤
        g i*log (edge (i+1)/edge i)+ε*g i:=by
    have hsmall:u₀*a ≤ u*edge i :=
      mul_le_mul hu (hEdge i) ha.le hu'.le
    have hbig:u*edge i ≤ u*edge (i+1) :=
      mul_le_mul_of_nonneg_left (hmono (Nat.le_succ i)) hu'.le
    have hMass:=hM (u*edge i) (u*edge (i+1)) hsmall hbig
    have hratio:(u*edge (i+1))/(u*edge i) = edge (i+1)/edge i:=by
      field_simp [hu'.ne',(ha.trans_le (hEdge i)).ne']
    rw [hratio] at hMass
    have hMassBound:(∑ p ∈ switchingPrimes (cut i) (cut (i+1)),1/(p:ℝ)) ≤
        log (edge (i+1)/edge i)+ε:=by
      change |(∑ p ∈ switchingPrimes (cut i) (cut (i+1)),1/(p:ℝ)) -
        log (edge (i+1)/edge i)| ≤ ε at hMass
      linarith only [(abs_le.mp hMass).2]
    calc
      _ ≤ ∑ p ∈ switchingPrimes (cut i) (cut (i+1)),g i*(1/(p:ℝ)):=by
        apply sum_le_sum
        intro p hp
        have ht:=chenAngle_mem_Ico hx hu' hp
        rw [mul_comm (g i)]
        exact mul_le_mul_of_nonneg_left ((hg i hi).2 _ ⟨ht.1,ht.2.le⟩) (by positivity)
      _ = g i*(∑ p ∈ switchingPrimes (cut i) (cut (i+1)),1/(p:ℝ)) :=
        (mul_sum _ _ _).symm
      _ ≤ g i*(log (edge (i+1)/edge i)+ε):=mul_le_mul_of_nonneg_left hMassBound (hg i hi).1
      _ = _ := by ring
  dsimp only [cut] at hsum
  rw [hzero,hn] at hsum
  change (∑ p ∈ switchingPrimes (x^(u*a)) (x^(u*b)),F p) ≤ _
  rw [hsum]
  calc
    _ ≤ ∑ i ∈ Finset.range n,(g i*log (edge (i+1)/edge i)+ε*g i):=sum_le_sum hcell
    _ = (∑ i ∈ Finset.range n,g i*log (edge (i+1)/edge i))+ε*G:=by
      rw [sum_add_distrib, ← mul_sum]
    _ ≤ _ := by
      have hεG:ε*(2*(G+1)) = e:=div_mul_cancel₀ _ (by positivity)
      nlinarith only [hmesh,hεG,hε.le]
end
end
end H1AWu
end
/- H1AWuAngularKernel -/
section
open Real Set
namespace H1AWu
noncomputable section
def chenAngularKernel (H v:ℝ):ℝ:=log v*log (H/v)/v
theorem continuousOn_chenAngularKernel {H a b:ℝ} (hH:0 < H) (ha:0 < a) :
    ContinuousOn (chenAngularKernel H) (Icc a b):=by
  intro v hv
  have hv₀:=ha.trans_le hv.1
  have h₁:=continuousAt_log hv₀.ne'
  have hdiv:ContinuousAt (fun t:ℝ => H/t) v :=
    continuousAt_const.div continuousAt_id hv₀.ne'
  have h₂:=(continuousAt_log (div_pos hH hv₀).ne').comp hdiv
  exact ((h₁.mul h₂).div continuousAt_id hv₀.ne').continuousWithinAt
theorem chenAngularKernel_nonneg {H v:ℝ} (hv:1 ≤ v) (hvH:v ≤ H) :
    0 ≤ chenAngularKernel H v:=by
  have hv₀:0 < v:=zero_lt_one.trans_le hv
  have h:=log_nonneg ((le_div_iff₀ hv₀).2 (by simpa only [one_mul] using hvH))
  exact div_nonneg (mul_nonneg (log_nonneg hv) h) hv₀.le
theorem chenAngularKernel_div (H v:ℝ) :
    chenAngularKernel H v/v = log v*log (H/v)/v^2:=by
  simp only [chenAngularKernel,div_eq_mul_inv, ← inv_pow]
  ring
theorem chenAngular_row_le {H v ε L R:ℝ} (hv:1 ≤ v) (hvH:v ≤ H) (he:0 ≤ ε)
    (hL:L ≤ log v+ε) (hR:R ≤ log (H/v)+ε) (hR₀:0 ≤ R) :
    L*R/v ≤ chenAngularKernel H v+ε*(log H+ε):=by
  have hv₀:0 < v:=zero_lt_one.trans_le hv
  have hH₀:=hv₀.trans_le hvH
  have hH:1 ≤ H:=hv.trans hvH
  calc
    _ ≤ (log v+ε)*(log (H/v)+ε)/v :=
      div_le_div_of_nonneg_right (mul_le_mul hL hR hR₀ (add_nonneg (log_nonneg hv) he)) hv₀.le
    _ = chenAngularKernel H v+ε*(log H+ε)/v:=by
      simp only [chenAngularKernel,log_div hH₀.ne' hv₀.ne']
      ring
    _ ≤ _ := add_le_add le_rfl (div_le_self (mul_nonneg he (add_nonneg (log_nonneg hH) he)) hv)
end
end H1AWu
end
/- H1AWuAngularRows -/
section
open Finset Filter Real Set H1Transfer
open scoped Interval Topology
namespace H1AWu
noncomputable section
def chenPrimeRow (R:Finset ℕ) (x u:ℝ) (p:ℕ):ℝ :=
  (∑ q ∈ R.filter (· < p),1/(q:ℝ))*
    (∑ q ∈ R.filter (p < ·),1/(q:ℝ))/chenAngle x u p
def chenAngularCell (x u H a b:ℝ):ℝ :=
  ∑ p ∈ switchingPrimes (x^(u*a)) (x^(u*b)),
    1/(p:ℝ)*chenPrimeRow (switchingPrimes (x^u) (x^(u*H))) x u p
theorem switchingPrimes_filter_lt {w z:ℝ} {p:ℕ} (hp:p ∈ switchingPrimes w z) :
    (switchingPrimes w z).filter (· < p) = switchingPrimes w p:=by
  have hpz:=(mem_switchingPrimes.mp hp).2.2.2
  ext q
  simp only [mem_filter,mem_switchingPrimes]
  constructor
  · rintro ⟨⟨hprime,h₂,hw,_⟩,hqp⟩
    exact ⟨hprime,h₂,hw,by exact_mod_cast hqp⟩
  · rintro ⟨hprime,h₂,hw,hqp⟩
    exact ⟨⟨hprime,h₂,hw,hqp.trans hpz⟩,by exact_mod_cast hqp⟩
theorem switchingPrimes_filter_gt_subset {w z:ℝ} {p:ℕ} :
    (switchingPrimes w z).filter (p < ·) ⊆ switchingPrimes p z:=by
  intro q hq
  obtain ⟨hq,hpq⟩:=mem_filter.mp hq
  obtain ⟨hprime,h₂,_,hz⟩:=mem_switchingPrimes.mp hq
  exact mem_switchingPrimes.mpr ⟨hprime,h₂,by exact_mod_cast hpq.le,hz⟩
section
theorem eventually_chenAngularCell_le (hBridge : FixedBridge) {H a b u₀ e:ℝ} (ha:1 ≤ a)
    (hab:a ≤ b) (hbH:b ≤ H) (hu₀:0 < u₀) (he:0 < e) :
    ∀ᶠ x:ℝ in atTop, ∀ u ≥ u₀,chenAngularCell x u H a b ≤
      (∫ v in a..b,log v*log (H/v)/v^2)+e:=by
  have ha₀:0 < a:=zero_lt_one.trans_le ha
  have hb₀:0 < b:=ha₀.trans_le hab
  have hH:1 ≤ H:=ha.trans (hab.trans hbH)
  have hH₀:0 < H:=zero_lt_one.trans_le hH
  let D:=log (b/a)
  have hD:0 ≤ D:=log_nonneg ((le_div_iff₀ ha₀).2 (by simpa only [one_mul] using hab))
  let C:=(log H+1)*(D+1)
  have hlogH:0 ≤ log H:=log_nonneg hH
  have hC:0 < C:=mul_pos (by linarith) (by linarith)
  let ε:=min 1 (e/(2*C))
  have hε:0 < ε:=lt_min one_pos (div_pos he (by positivity))
  have hε₁:ε ≤ 1:=min_le_left _ _
  have hε₂:ε ≤ e/(2*C):=min_le_right _ _
  have hWeighted:=(eventually_switchingPrimes_weighted_upper (hBridge := hBridge)) ha₀ hab hu₀ (half_pos he)
    (continuousOn_chenAngularKernel hH₀ ha₀)
    (fun v hv => chenAngularKernel_nonneg (ha.trans hv.1) (hv.2.trans hbH))
  filter_upwards [eventually_gt_atTop (1:ℝ),hWeighted,
    (eventually_switchingPrimes_reciprocal_rpow (hBridge := hBridge)) hu₀ hε] with x hx hW hM
  intro u hu
  have hu':0 < u:=hu₀.trans_le hu
  let w:=x^u
  let z:=x^(u*H)
  let R:=switchingPrimes w z
  let P:=switchingPrimes (x^(u*a)) (x^(u*b))
  let m := ∑ p ∈ P,1/(p:ℝ)
  have hm₀:0 ≤ m:=sum_nonneg fun _ _ => by positivity
  have hua:u ≤ u*a:=by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ha hu'.le
  have hma:u₀ ≤ u*a:=hu.trans hua
  have hmb:u*a ≤ u*b:=mul_le_mul_of_nonneg_left hab hu'.le
  have hMass:=hM (u*a) (u*b) hma hmb
  have hab':(u*b)/(u*a) = b/a:=by field_simp [hu'.ne',ha₀.ne'] <;> ring
  rw [hab'] at hMass
  change |m-D| ≤ ε at hMass
  have hm:m ≤ D+1:=by linarith only [(abs_le.mp hMass).2,hε₁]
  have hRow (p:ℕ) (hp:p ∈ P) :
      chenPrimeRow R x u p ≤ chenAngularKernel H (chenAngle x u p)+ε*(log H+ε):=by
    let v:=chenAngle x u p
    have hv:=chenAngle_mem_Ico hx hu' hp
    have hv₁:1 ≤ v:=ha.trans hv.1
    have hvH:v ≤ H:=hv.2.le.trans hbH
    have hv₀:0 < v:=zero_lt_one.trans_le hv₁
    obtain ⟨hprime,h₂,hwp,hpz⟩:=mem_switchingPrimes.mp hp
    have hpR:p ∈ R:=mem_switchingPrimes.mpr ⟨hprime,h₂,
      (rpow_le_rpow_of_exponent_le hx.le hua).trans hwp,
      hpz.trans_le (rpow_le_rpow_of_exponent_le hx.le (mul_le_mul_of_nonneg_left hbH hu'.le))⟩
    have hpv:x^(u*v) = (p:ℝ):=rpow_chenAngle hx hu' hprime.pos
    have huv:u ≤ u*v:=by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hv₁ hu'.le
    have hL:(∑ q ∈ R.filter (· < p),1/(q:ℝ)) ≤ log v+ε:=by
      rw [switchingPrimes_filter_lt hpR, ← hpv]
      have h:=hM u (u*v) hu huv
      rw [mul_div_cancel_left₀ v hu'.ne'] at h
      change |(∑ q ∈ switchingPrimes w (x^(u*v)),1/(q:ℝ))-log v| ≤ ε at h
      linarith only [(abs_le.mp h).2]
    have hR:(∑ q ∈ R.filter (p < ·),1/(q:ℝ)) ≤ log (H/v)+ε:=by
      calc
        _ ≤ ∑ q ∈ switchingPrimes p z,1/(q:ℝ) :=
          sum_le_sum_of_subset_of_nonneg switchingPrimes_filter_gt_subset (fun _ _ _ => by positivity)
        _ ≤ _ := by
          rw [← hpv]
          have h:=hM (u*v) (u*H) (hu.trans huv) (mul_le_mul_of_nonneg_left hvH hu'.le)
          have hratio:(u*H)/(u*v) = H/v:=by field_simp [hu'.ne',hv₀.ne'] <;> ring
          rw [hratio] at h
          change |(∑ q ∈ switchingPrimes (x^(u*v)) z,1/(q:ℝ))-log (H/v)| ≤ ε at h
          linarith only [(abs_le.mp h).2]
    exact chenAngular_row_le hv₁ hvH hε.le hL hR (sum_nonneg fun _ _ => by positivity)
  have herror:m*(ε*(log H+ε)) ≤ e/2:=calc
    _ ≤ (D+1)*(ε*(log H+1)):=mul_le_mul hm
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (log H)) hε₁) hε.le)
      (by positivity) (by positivity)
    _ = ε*C:=by dsimp only [C]; ring
    _ ≤ (e/(2*C))*C:=mul_le_mul_of_nonneg_right hε₂ hC.le
    _ = _ := by field_simp [hC.ne']
  have hW':=hW u hu
  simp only [chenAngularKernel_div] at hW'
  change (∑ p ∈ P,1/(p:ℝ)*chenPrimeRow R x u p) ≤ _
  calc
    _ ≤ ∑ p ∈ P,1/(p:ℝ)*(chenAngularKernel H (chenAngle x u p)+ε*(log H+ε)) :=
      sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hRow p hp) (by positivity))
    _ = (∑ p ∈ P,1/(p:ℝ)*chenAngularKernel H (chenAngle x u p))+m*(ε*(log H+ε)):=by
      simp only [mul_add,sum_add_distrib,← sum_mul,m]
    _ ≤ _ := by linarith only [hW',herror]
end
end
end H1AWu
end
/- H1BTypeIIFullLevelWuSwitchedAngularPanels -/
section
noncomputable section
open Finset Filter Real Set H1Transfer H1AWu
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped BigOperators Interval Topology
namespace H1Tail.WuGrid
def angularDensity (α η ρ s H v:ℝ):ℝ :=
  exp (-eulerMascheroniConstant)*jr1965F (α*((ρ*s-1)*H/v-2))+η
def weightedAngularSum (x u H:ℝ) (D:ℝ → ℝ) (a b:ℝ):ℝ :=
  ∑ p ∈ switchingPrimes (x^(u*a)) (x^(u*b)),
    1/(p:ℝ)*D (chenAngle x u p)*chenPrimeRow (switchingPrimes (x^u) (x^(u*H))) x u p
def weightedAngularCharge (H:ℝ) (D:ℝ → ℝ) (n:ℕ) (edge:ℕ → ℝ):ℝ :=
  ∑ i ∈ range n,D (edge (i+1))*(∫ v in edge i..edge (i+1),log v*log (H/v)/v^2)
section
theorem eventually_weightedAngularSum_le (hBridge : FixedBridge) {H u₀ tolerance:ℝ} (D:ℝ → ℝ) {n:ℕ}
    (edge:ℕ → ℝ) (hzero:edge 0 = 1) (hEnd:edge n = H) (hmono:Monotone edge)
    (hD:MonotoneOn D (Ioc 0 H)) (hPos : ∀ v ∈ Ioc 0 H,0 ≤ D v)
    (hu₀:0 < u₀) (hTol:0 < tolerance) :
    ∀ᶠ x:ℝ in atTop, ∀ u ≥ u₀,
      weightedAngularSum x u H D 1 H ≤ weightedAngularCharge H D n edge+tolerance:=by
  let G := ∑ i ∈ range n,D (edge (i+1))
  have h₁ (j:ℕ):1 ≤ edge j:=by rw [← hzero]; exact hmono (Nat.zero_le j)
  have h₂ {j:ℕ} (hj:j ≤ n):edge j ≤ H:=by rw [← hEnd]; exact hmono hj
  have hEdge (i:ℕ) (hi:i ∈ range n):edge (i+1) ∈ Ioc 0 H :=
    ⟨zero_lt_one.trans_le (h₁ _),h₂ (mem_range.mp hi)⟩
  have hG:0 ≤ G:=sum_nonneg fun i hi => hPos _ (hEdge i hi)
  let ε:=tolerance/(G+1)
  have hε:0 < ε:=div_pos hTol (by positivity)
  have hUniform:=(eventually_all_finset (range n)).2 (fun i hi =>
    (eventually_chenAngularCell_le (hBridge := hBridge)) (h₁ i) (hmono (Nat.le_succ i))
      (h₂ (mem_range.mp hi)) hu₀ hε)
  filter_upwards [eventually_gt_atTop (1:ℝ),hUniform] with x hx hAt
  intro u hu
  have hu':=hu₀.trans_le hu
  let cut (i:ℕ):=x^(u*edge i)
  have hcut:Monotone cut:=fun i j hij =>
    rpow_le_rpow_of_exponent_le hx.le (mul_le_mul_of_nonneg_left (hmono hij) hu'.le)
  let f (p:ℕ):ℝ:=1/(p:ℝ)*D (chenAngle x u p)*
    chenPrimeRow (switchingPrimes (x^u) (x^(u*H))) x u p
  have hsplit:=switchingPrimes_sum_mesh f hcut n
  dsimp only [cut] at hsplit
  rw [hzero,hEnd] at hsplit
  change (∑ p ∈ switchingPrimes (x^(u*1)) (x^(u*H)),f p) ≤ _
  rw [hsplit]
  have hCell (i:ℕ) (hi:i ∈ range n) :
      (∑ p ∈ switchingPrimes (x^(u*edge i)) (x^(u*edge (i+1))),f p) ≤
        D (edge (i+1))*((∫ v in edge i..edge (i+1),log v*log (H/v)/v^2)+ε):=by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hAt i hi u hu) (hPos _ (hEdge i hi)))
    unfold chenAngularCell
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hv:=chenAngle_mem_Ico hx hu' hp
    have hv₀:0 < chenAngle x u p:=(zero_lt_one.trans_le (h₁ i)).trans_le hv.1
    have hvH:=hv.2.le.trans (hEdge i hi).2
    have hD':=hD (show chenAngle x u p ∈ Ioc 0 H from ⟨hv₀,hvH⟩) (hEdge i hi) hv.2.le
    have hRow:0 ≤ chenPrimeRow (switchingPrimes (x^u) (x^(u*H))) x u p :=
      div_nonneg (mul_nonneg (sum_nonneg fun q _ => by positivity)
        (sum_nonneg fun q _ => by positivity)) hv₀.le
    calc
      f p ≤ 1/(p:ℝ)*D (edge (i+1))*chenPrimeRow (switchingPrimes (x^u) (x^(u*H))) x u p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD' (by positivity)) hRow
      _ = _ := by ring
  calc
    _ ≤ ∑ i ∈ range n,
        D (edge (i+1))*((∫ v in edge i..edge (i+1),log v*log (H/v)/v^2)+ε) :=
      sum_le_sum hCell
    _ = weightedAngularCharge H D n edge+G*ε:=by
      simp only [weightedAngularCharge,G,mul_add,sum_add_distrib,← sum_mul]
    _ ≤ _ := by
      have h:=div_mul_cancel₀ tolerance (show G+1 ≠ 0 by positivity)
      change ε*(G+1) = tolerance at h
      nlinarith only [h,hε.le]
end
end H1Tail.WuGrid
end
end
/- H1APascadiMove -/
section
namespace H1Head.Pascadi
def SquarePrefixes {α:Type*} (w:α → ℝ):ℝ → List α → Prop
  | _, [] => True
  | D,a :: l => 2*w a ≤ D ∧ SquarePrefixes w (D-w a) l
end H1Head.Pascadi
end
/- H1SquareExceptions -/
section
open Filter Finset Real H1ShellCounts
open scoped Topology Classical
namespace H1Transfer
noncomputable section
private theorem inv_sq_step {b:ℝ} (hb:1 ≤ b) :
    1/(b+1)^2 ≤ 1/b - 1/(b+1):=by
  have hb':0 < b:=by linarith
  have hs:0 < b+1:=by linarith
  rw [show 1/b - 1/(b+1) = 1/(b*(b+1)) by
    field_simp
    ring]
  exact one_div_le_one_div_of_le (mul_pos hb' hs) (by nlinarith)
theorem sum_inv_sq_le {k N:ℕ} (hk:0 < k) :
    (∑ q ∈ Ioc k N,1/(q:ℝ)^2) ≤ 1/(k:ℝ):=by
  by_cases h:k ≤ N
  · have hstrong:(∑ q ∈ Ioc k N,1/(q:ℝ)^2) ≤ 1/(k:ℝ)-1/(N:ℝ):=by
      induction N,h using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        rw [sum_Ioc_succ_top hb]
        push_cast
        have hb':(1:ℝ) ≤ b:=by exact_mod_cast (hk.trans_le hb)
        linarith [inv_sq_step hb']
    exact hstrong.trans (sub_le_self _ (by positivity))
  · have he:Ioc k N = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq =>
      h ((mem_Ioc.mp hq).1.le.trans (mem_Ioc.mp hq).2)
    rw [he,sum_empty]
    positivity
def squareExceptionShell (x z:ℝ):Finset ℕ :=
  (shellPrimes x).filter fun p => ∃ q:ℕ,z < (q:ℝ) ∧ q^2 ∣ p+2
end
end H1Transfer
end
/- H1MarkedSieve -/
section
open Finset ArithmeticFunction H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace H1Transfer
noncomputable section
def primeShiftMultiples (x:ℝ) (k:ℕ):Finset ℕ :=
  (shellPrimes x).filter fun p => k ∣ p+2
def markedSifted (x z:ℝ) (k:ℕ):ℝ :=
  sequenceSifted (primeShiftMultiples x k) (fun p => (p+2)/k) (oddSievePrimes z)
theorem prime_coprime_oddSieveProduct {q:ℕ} {z:ℝ} (hq:q.Prime) (hz:z ≤ q) :
    q.Coprime ((oddSievePrimes z).prod id):=by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨hprime, _, hlt⟩:=mem_oddSievePrimes.mp hp
  have hne:q ≠ p:=fun h => (not_lt_of_ge hz) (by simpa [h] using hlt)
  exact (Nat.coprime_primes hq hprime).mpr hne
end
end H1Transfer
end
/- H1TailRanges -/
section
namespace H1TailRanges
noncomputable section
theorem switching_inequality (j:ℕ) :
    (if j = 0 then (1:ℝ) else 0) ≤
      1-(j:ℝ)/2+max ((j:ℝ)-2) 0/2:=by
  by_cases hzero:j = 0
  · norm_num [hzero]
  rw [if_neg hzero]
  by_cases hsmall:j ≤ 2
  · have h:(j:ℝ) ≤ 2:=by exact_mod_cast hsmall
    rw [max_eq_right (sub_nonpos.mpr h)]
    linarith
  · have hnat:2 ≤ j:=le_of_lt (lt_of_not_ge hsmall)
    have h:(2:ℝ) ≤ j:=by exact_mod_cast hnat
    rw [max_eq_left (sub_nonneg.mpr h)]
    linarith
end
end H1TailRanges
end
/- H1SwitchingShell -/
section
open Finset Real TwinH2 TwinH2.Iwaniec H1ShellCounts
open MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Transfer
noncomputable section
private theorem coprime_oddSieve_iff {n:ℕ} {w:ℝ} :
    n.Coprime ((oddSievePrimes w).prod id) ↔ ∀ r ∈ oddSievePrimes w, ¬ r ∣ n:=by
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h r hr
    exact (mem_oddSievePrimes.mp hr).1.coprime_iff_not_dvd.mp (h r hr).symm
  · intro h r hr
    exact ((mem_oddSievePrimes.mp hr).1.coprime_iff_not_dvd.mpr (h r hr)).symm
private theorem switching_clear_iff {m:ℕ} {w z:ℝ} (hwz:w ≤ z) :
    m.Coprime ((oddSievePrimes z).prod id) ↔
      m.Coprime ((oddSievePrimes w).prod id) ∧ (switchingMarks m w z).card = 0:=by
  rw [coprime_oddSieve_iff,coprime_oddSieve_iff,card_eq_zero]
  constructor
  · intro h
    refine ⟨?_, eq_empty_iff_forall_notMem.mpr ?_⟩
    · intro r hr
      obtain ⟨hp,h₂,hw⟩:=mem_oddSievePrimes.mp hr
      exact h r (mem_oddSievePrimes.mpr ⟨hp,h₂,hw.trans_le hwz⟩)
    · intro r hr
      obtain ⟨hrB,hd⟩:=mem_filter.mp hr
      exact h r (mem_sdiff.mp hrB).1 hd
  · rintro ⟨h,he⟩ r hr hd
    by_cases hrw:r ∈ oddSievePrimes w
    · exact h r hrw hd
    · have hrS:r ∈ switchingMarks m w z :=
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨hr,hrw⟩,hd⟩
      exact notMem_empty r (he ▸ hrS)
theorem primeFactors_ge_of_oddSieve {m:ℕ} {w:ℝ} (hodd : ¬ 2 ∣ m)
    (hs:m.Coprime ((oddSievePrimes w).prod id)) :
    ∀ r ∈ m.primeFactors,w ≤ (r:ℝ):=by
  intro r hr
  obtain ⟨hp,hd, _⟩:=Nat.mem_primeFactors.mp hr
  have hne:r ≠ 2:=fun he => hodd (he ▸ hd)
  have h₂:2 < r:=lt_of_le_of_ne hp.two_le hne.symm
  exact le_of_not_gt (fun hw => coprime_oddSieve_iff.mp hs r
    (mem_oddSievePrimes.mpr ⟨hp,h₂,hw⟩) hd)
def switchingShellPairs (x z:ℝ) (Q:Finset ℕ):Finset (ℕ × ℕ) :=
  (Q ×ˢ shellPrimes x).filter (fun a =>
    a.1 ∣ a.2+2 ∧ ((a.2+2)/a.1).Coprime ((oddSievePrimes z).prod id))
private theorem markedSifted_eq_sum_shell (x z:ℝ) (q:ℕ) :
    markedSifted x z q = ∑ p ∈ shellPrimes x,
      if q ∣ p+2 ∧ ((p+2)/q).Coprime ((oddSievePrimes z).prod id) then (1:ℝ) else 0:=by
  unfold markedSifted sequenceSifted primeShiftMultiples
  rw [sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h:q ∣ p+2 <;> simp [h]
theorem markedSifted_sum_eq_switchingShellPairs_card (x z:ℝ) (Q:Finset ℕ) :
    (∑ q ∈ Q,markedSifted x z q) = ((switchingShellPairs x z Q).card:ℝ):=by
  calc
    _ = ∑ a ∈ Q ×ˢ shellPrimes x,
        if a.1 ∣ a.2+2 ∧ ((a.2+2)/a.1).Coprime ((oddSievePrimes z).prod id)
          then (1:ℝ) else 0:=by rw [sum_product]; simp_rw [markedSifted_eq_sum_shell]
    _ = _ := by rw [← sum_filter]; simp [switchingShellPairs]
private theorem two_marks_iff {m q r:ℕ} {w z:ℝ} (hr:r ∈ switchingPrimes w z) :
    (q*r ∣ m ∧ (m/(q*r)).Coprime ((oddSievePrimes w).prod id)) ↔
      (q ∣ m ∧ (m/q).Coprime ((oddSievePrimes w).prod id)) ∧ r ∣ m/q:=by
  have hr':=mem_switchingPrimes.mp hr
  have hc:=prime_coprime_oddSieveProduct hr'.1 hr'.2.2.1
  constructor
  · rintro ⟨hd,hc'⟩
    have hq:=(dvd_mul_right q r).trans hd
    have hrd:r ∣ m/q:=(Nat.dvd_div_iff_mul_dvd hq).mpr hd
    rw [← Nat.div_div_eq_div_mul] at hc'
    have he:r*(m/q/r) = m/q:=by rw [mul_comm]; exact Nat.div_mul_cancel hrd
    exact ⟨⟨hq,he ▸ hc.mul_left hc'⟩,hrd⟩
  · rintro ⟨⟨hq,hc'⟩,hd⟩
    refine ⟨(Nat.dvd_div_iff_mul_dvd hq).mp hd, ?_⟩
    rw [← Nat.div_div_eq_div_mul]
    exact hc'.of_dvd_left ⟨r,(Nat.div_mul_cancel hd).symm⟩
theorem double_mark_sum_eq_switchingMarks (x w z:ℝ) (Q:Finset ℕ) :
    (∑ q ∈ Q, ∑ r ∈ switchingPrimes w z,markedSifted x w (q*r)) =
      ∑ a ∈ switchingShellPairs x w Q,((switchingMarks ((a.2+2)/a.1) w z).card:ℝ):=by
  let R:=switchingPrimes w z
  calc
    _ = ∑ q ∈ Q, ∑ r ∈ R, ∑ p ∈ shellPrimes x,
        if q ∣ p+2 ∧ ((p+2)/q).Coprime ((oddSievePrimes w).prod id)
          then if r ∣ (p+2)/q then (1:ℝ) else 0 else 0:=by
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro r hr
      rw [markedSifted_eq_sum_shell]
      apply sum_congr rfl
      intro p _
      by_cases h:q ∣ p+2 ∧ ((p+2)/q).Coprime ((oddSievePrimes w).prod id)
      · by_cases hrd:r ∣ (p+2)/q
        · rw [if_pos ((two_marks_iff hr).2 ⟨h,hrd⟩),if_pos h,if_pos hrd]
        · have hqr : ¬ (q*r ∣ p+2 ∧ ((p+2)/(q*r)).Coprime ((oddSievePrimes w).prod id)) :=
            fun hp => hrd ((two_marks_iff hr).1 hp).2
          rw [if_neg hqr,if_pos h,if_neg hrd]
      · have hqr : ¬ (q*r ∣ p+2 ∧ ((p+2)/(q*r)).Coprime ((oddSievePrimes w).prod id)) :=
          fun hp => h ((two_marks_iff hr).1 hp).1
        rw [if_neg hqr,if_neg h]
    _ = ∑ q ∈ Q, ∑ p ∈ shellPrimes x,
        if q ∣ p+2 ∧ ((p+2)/q).Coprime ((oddSievePrimes w).prod id)
          then ((switchingMarks ((p+2)/q) w z).card:ℝ) else 0:=by
      apply sum_congr rfl
      intro q _
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      by_cases h:q ∣ p+2 ∧ ((p+2)/q).Coprime ((oddSievePrimes w).prod id)
      · simp only [if_pos h]
        rw [← sum_filter]
        simp [switchingMarks,R]
      · simp only [if_neg h,sum_const_zero]
    _ = _ := by rw [switchingShellPairs,sum_filter,sum_product]
private theorem sifted_top_eq_switchingShellPairs_clear {x w z:ℝ} (Q:Finset ℕ)
    (hwz:w ≤ z) :
    switchingShellPairs x z Q =
      (switchingShellPairs x w Q).filter
        (fun a => (switchingMarks ((a.2+2)/a.1) w z).card = 0):=by
  ext a
  simp only [switchingShellPairs,mem_filter,switching_clear_iff hwz]
  tauto
theorem marked_sieve_switching_inequality {x w z:ℝ} (Q:Finset ℕ) (hwz:w ≤ z) :
    (∑ q ∈ Q,markedSifted x z q) ≤
      (∑ q ∈ Q,markedSifted x w q) -
        (∑ q ∈ Q, ∑ r ∈ switchingPrimes w z,markedSifted x w (q*r))/2 +
        (∑ a ∈ switchingShellPairs x w Q,
          ((switchThirdPrimes ((a.2+2)/a.1) w z).card:ℝ))/2:=by
  rw [markedSifted_sum_eq_switchingShellPairs_card,markedSifted_sum_eq_switchingShellPairs_card,
    double_mark_sum_eq_switchingMarks,sifted_top_eq_switchingShellPairs_clear Q hwz]
  let A:=switchingShellPairs x w Q
  let J (a:ℕ × ℕ):=(switchingMarks ((a.2+2)/a.1) w z).card
  let T (a:ℕ × ℕ):=(switchThirdPrimes ((a.2+2)/a.1) w z).card
  change ((A.filter (fun a => J a = 0)).card:ℝ) ≤
    (A.card:ℝ) - (∑ a ∈ A,(J a:ℝ))/2 + (∑ a ∈ A,(T a:ℝ))/2
  calc
    _ = ∑ a ∈ A,if J a = 0 then (1:ℝ) else 0:=by rw [← sum_filter]; simp
    _ ≤ ∑ a ∈ A,(1-(J a:ℝ)/2+(T a:ℝ)/2):=by
      apply sum_le_sum
      intro a _
      simpa only [T,J,switchThirdPrimes_card_real] using H1TailRanges.switching_inequality (J a)
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib, ← sum_div, ← sum_div]; simp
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
def switchedShellTuples (x w z:ℝ) (Q:Finset ℕ):Finset SwitchedTuple :=
  switchedShellWith x w z Q (fun p => p ∈ shellPrimes x)
theorem switchedShellTuples_eq_filter (x w z:ℝ) (Q:Finset ℕ) :
    switchedShellTuples x w z Q =
      (switchedShellCandidates x w z Q).filter (fun a => (switchedShift a).Prime):=by
  ext a
  rcases a with ⟨q,r₁,r₂,r₃,n⟩
  simp only [switchedShellTuples,switchedShellCandidates,switchedShellWith,shellPrimes,
    mem_filter]
  tauto
theorem switchedShift_mem_shellInterval {x w z:ℝ} {Q:Finset ℕ} {a:SwitchedTuple}
    (ha:a ∈ switchedShellCandidates x w z Q) :
    switchedShift a ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊ := by
  rcases a with ⟨q,r₁,r₂,r₃,n⟩
  exact (mem_filter.mp ha).2.2.2.2
theorem switchedShift_add_two {x w z:ℝ} {Q:Finset ℕ} {a:SwitchedTuple}
    (ha:a ∈ switchedShellCandidates x w z Q):switchedShift a+2 = switchedProduct a:=by
  have h:=(mem_Ioc.mp (switchedShift_mem_shellInterval ha)).1
  unfold switchedShift at h ⊢
  omega
def switchingSquareError (x w z y:ℝ) (Q:Finset ℕ):ℝ :=
  ∑ a ∈ (switchingShellPairs x w Q).filter (fun a => a.2 ∈ squareExceptionShell x y),
    ((switchThirdPrimes ((a.2+2)/a.1) w z).card:ℝ)
end
end H1Transfer
end
/- H1BTypeIIFullLevelWuSwitchedCofactorArgument -/
section
open Real H1Head.Pascadi
open scoped BigOperators
namespace H1Tail
theorem switched_cofactor_logRatio_ge {x b e s ρ r₁ r₂ r₃ d:ℝ}
    (hx:1 < x) (hs:0 < s)
    (hd:0 < d) (hdb:d ≤ x^b) (h₁:0 < r₁) (h₂:1 < r₂)
    (h₃:0 < r₃) (h₁₂:r₁ ≤ r₂) (hBound:r₃ ≤ x^(e/s))
    (hρ:ρ*e ≤ 1-b) :
    let B:=(2*x+2)/(d*(r₁*r₂*r₃))
    (ρ*s-1)*(e/s)*log x/log r₂ - 2 ≤ log B/log r₂:=by
  intro B
  have hx₀:=zero_lt_one.trans hx
  have hr₂:=zero_lt_one.trans h₂
  have hLogx:=log_pos hx
  have hL₂:=log_pos h₂
  have hD:=log_le_log hd hdb
  have hP:=log_le_log h₃ hBound
  have hA:=log_le_log h₁ h₁₂
  rw [log_rpow hx₀] at hD hP
  have hNum:log x ≤ log (2*x+2):=log_le_log hx₀ (by linarith)
  have hB:log B = log (2*x+2) - (log d + (log r₁ + log r₂ + log r₃)):=by
    have hnum:2*x+2 ≠ 0:=by positivity
    dsimp only [B]
    rw [log_div hnum (by positivity),log_mul hd.ne' (by positivity),
      log_mul (mul_pos h₁ hr₂).ne' h₃.ne',log_mul h₁.ne' hr₂.ne']
  have hExp:(ρ*s-1)*(e/s) = ρ*e-e/s:=by field_simp [hs.ne']
  rw [hExp]
  have hRearrange:(ρ*e-e/s)*log x/log r₂ - 2 =
      ((ρ*e-e/s)*log x-2*log r₂)/log r₂:=by field_simp [hL₂.ne']
  rw [hRearrange]
  apply (div_le_div_iff_of_pos_right hL₂).mpr
  nlinarith only [hB,hD,hP,hA,hNum,mul_le_mul_of_nonneg_right hρ hLogx.le]
end H1Tail
end
/- H1IntegerCofactor -/
section
open ArithmeticFunction Finset
open MathlibNt.SieveTheory.LiLiuPrereqWF MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace H1Transfer
noncomputable section
private theorem floor_div_close {x:ℝ} {d:ℕ} (hx:0 ≤ x) (hd:0 < d) :
    ((⌊x⌋₊/d:ℕ):ℝ) ≤ x/d ∧ x/d < ((⌊x⌋₊/d:ℕ):ℝ)+1:=by
  let q:=⌊x⌋₊/d
  have hd':0 < (d:ℝ):=by exact_mod_cast hd
  have hlow:q*d ≤ ⌊x⌋₊ := Nat.div_mul_le_self _ _
  have hhigh:⌊x⌋₊ < (q+1)*d:=(Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self q)
  refine ⟨(le_div_iff₀ hd').mpr ?_, (div_lt_iff₀ hd').mpr ?_⟩
  · have h:=(Nat.cast_le.mpr hlow:((q*d:ℕ):ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx)
    simpa only [Nat.cast_mul] using h
  · have h:((⌊x⌋₊ : ℝ)+1) ≤ (((q+1)*d:ℕ):ℝ):=by exact_mod_cast (Nat.succ_le_iff.mpr hhigh)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one x).trans_le h
private theorem interval_divisibility_eq {A B:ℝ} (hAB:A ≤ B) (d:ℕ) :
    sequenceDivisibility (Ioc ⌊A⌋₊ ⌊B⌋₊) id d =
      ((⌊B⌋₊/d:ℕ):ℝ) - ((⌊A⌋₊/d:ℕ):ℝ):=by
  let S (n:ℕ):=(Ioc 0 n).filter (fun a => d ∣ a)
  have hsub:S ⌊A⌋₊ ⊆ S ⌊B⌋₊ := by
    intro n hn
    obtain ⟨hi,hd⟩:=mem_filter.mp hn
    obtain ⟨hn₀,hnA⟩:=mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn₀,hnA.trans (Nat.floor_mono hAB)⟩,hd⟩
  have hsplit:(Ioc ⌊A⌋₊ ⌊B⌋₊).filter (fun a => d ∣ a) = S ⌊B⌋₊ \ S ⌊A⌋₊ := by
    ext a
    simp only [S,mem_sdiff,mem_filter,mem_Ioc]
    by_cases h:d ∣ a <;> simp [h] <;> omega
  rw [sequenceDivisibility, ← sum_filter]
  simp only [id]
  rw [hsplit]
  simp only [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset hsub,
    S,Nat.Ioc_filter_dvd_card_eq_div]
  have hcard:=card_le_card hsub
  simp only [S,Nat.Ioc_filter_dvd_card_eq_div] at hcard
  exact Nat.cast_sub hcard
theorem interval_divisibility_remainder_le {A B:ℝ} (hA:0 ≤ A) (hAB:A ≤ B)
    {d:ℕ} (hd:0 < d) :
    |sequenceDivisibility (Ioc ⌊A⌋₊ ⌊B⌋₊) id d - (B-A)/(d:ℝ)| ≤ 1:=by
  have ⟨ha,ha'⟩:=floor_div_close hA hd
  have ⟨hb,hb'⟩:=floor_div_close (hA.trans hAB) hd
  rw [interval_divisibility_eq hAB,sub_div]
  exact abs_le.mpr ⟨by linarith only [ha,hb'],by linarith only [hb,ha']⟩
private def integerOmega:ArithmeticFunction ℝ :=
  ⟨fun d => if d = 0 then 0 else 1,by simp⟩
@[simp]
private theorem integerOmega_apply (d:ℕ) :
    integerOmega d = if d = 0 then 0 else 1:=rfl
private theorem integerOmega_isMultiplicative:integerOmega.IsMultiplicative:=by
  refine ⟨by simp, ?_⟩
  intro a b _
  by_cases ha:a = 0 <;> by_cases hb:b = 0 <;> simp [ha,hb]
private theorem integer_density (d:ℕ):primeDensity integerOmega d = (d:ℝ)⁻¹:=by
  rw [primeDensity_apply,integerOmega_apply]
  by_cases h:d = 0 <;> simp [h,one_div]
private theorem integer_interval_weight_error {A B L:ℝ} (hA:0 ≤ A) (hAB:A ≤ B)
    {f:ArithmeticFunction ℝ} (hf:WellFactorable f L) {M:ℕ} :
    |∑ d ∈ M.divisors,f d * sequenceRemainder (Ioc ⌊A⌋₊ ⌊B⌋₊) id (B-A)
      (primeDensity integerOmega) d| ≤ L:=by
  let r (d:ℕ):=sequenceRemainder (Ioc ⌊A⌋₊ ⌊B⌋₊) id (B-A) (primeDensity integerOmega) d
  let T:=M.divisors.filter (fun d => f d ≠ 0)
  have hT:T ⊆ Icc 1 ⌊L⌋₊ := by
    intro d hd
    obtain ⟨hd,hne⟩:=mem_filter.mp hd
    obtain ⟨hdiv,hM⟩:=Nat.mem_divisors.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hM),
      (Nat.le_floor_iff (by linarith [hf.1])).mpr (hf.2.2.1 d hne)⟩
  change |∑ d ∈ M.divisors,f d * r d| ≤ _
  calc
    _ ≤ ∑ d ∈ M.divisors, |f d*r d| := abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ T, |f d*r d| := by
      simp only [T,sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases h:f d = 0 <;> simp [h]
    _ ≤ ∑ _ ∈ T,(1:ℝ):=by
      apply sum_le_sum
      intro d hd
      have hd₀:0 < d:=(mem_Icc.mp (hT hd)).1
      have hr : |r d| ≤ 1:=by
        simpa only [r,sequenceRemainder,integer_density,div_eq_mul_inv] using
          interval_divisibility_remainder_le hA hAB hd₀
      rw [abs_mul]
      nlinarith only [mul_le_mul (hf.2.1 d) hr (abs_nonneg _) (by norm_num:(0:ℝ) ≤ 1)]
    _ ≤ (⌊L⌋₊ : ℝ):=by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (card_le_card hT).trans (by simp [Nat.card_Icc])
    _ ≤ _ := Nat.floor_le (by linarith [hf.1])
section
end
end
end H1Transfer
end
/- H1EulerDensity -/
section
open Filter Finset Real AnalyticNumberTheory.Mertens
open scoped BigOperators Topology Classical
namespace TwinH2.Iwaniec
noncomputable section
def twinFactor (p:ℕ):ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
private def oddFactor (p:ℕ):ℝ:=1 - 1 / ((p:ℝ)-1)
def twinPartial (n:ℕ):ℝ := ∏ p ∈ range (n+1),twinFactor p
private def oddPartial (n:ℕ):ℝ := ∏ p ∈ (primesUpTo n).erase 2,oddFactor p
private theorem two_lt_of_mem_oddPrimes {n p:ℕ} (hp:p ∈ (primesUpTo n).erase 2) :
    2 < p:=by
  obtain ⟨hne,hprime⟩:=mem_erase.mp hp
  exact lt_of_le_of_ne (mem_primesUpTo.mp hprime).1.two_le (Ne.symm hne)
private theorem oddFactor_bounds {p:ℕ} (hp:2 < p) :
    0 ≤ oddFactor p ∧ oddFactor p ≤ 1:=by
  have h:(2:ℝ) < p:=by exact_mod_cast hp
  have hp1:1 ≤ (p:ℝ)-1:=by linarith
  have hpos:0 < (p:ℝ)-1:=by linarith
  exact ⟨sub_nonneg.mpr ((div_le_one hpos).mpr hp1),
    sub_le_self _ (div_nonneg (by norm_num) hpos.le)⟩
theorem twinFactor_bounds (p:ℕ):0 ≤ twinFactor p ∧ twinFactor p ≤ 1:=by
  unfold twinFactor
  split_ifs with h
  · have hp:(2:ℝ) < p:=by exact_mod_cast h.2
    have hpos:0 < (p:ℝ)-1:=by linarith
    have hden:1 ≤ ((p:ℝ)-1)^2:=by nlinarith [sq_nonneg ((p:ℝ)-2)]
    exact ⟨sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hpos)).mpr hden),
      sub_le_self _ (div_nonneg (by norm_num) (sq_nonneg _))⟩
  · norm_num
theorem tendsto_twinPartial:Tendsto twinPartial atTop (𝓝 twinEulerConstant):=by
  let F:Finset ℕ → ℝ:=fun s => ∏ p ∈ s,twinFactor p
  have hmono:Antitone F:=fun _ _ h =>
    prod_le_prod_of_subset_of_le_one h
      (fun p _ => (twinFactor_bounds p).1) (fun p _ _ => (twinFactor_bounds p).2)
  have hbd:BddBelow (Set.range F):=by
    refine ⟨0, ?_⟩
    rintro _ ⟨s,rfl⟩
    exact prod_nonneg fun p _ => (twinFactor_bounds p).1
  have hp:HasProd twinFactor (⨅ s,F s):=tendsto_atTop_ciInf hmono hbd
  have hr:Tendsto (fun n:ℕ => range (n+1)) atTop atTop:=by
    apply tendsto_atTop.2
    intro s
    filter_upwards [eventually_ge_atTop (s.sup id)] with n hn
    intro p hps
    exact mem_range.mpr (Nat.lt_succ_of_le ((le_sup (f:=id) hps).trans hn))
  change Tendsto twinPartial atTop (𝓝 (∏' p,twinFactor p))
  rw [hp.tprod_eq]
  exact (tendsto_atTop_ciInf hmono hbd).comp hr
theorem twinPartial_eq_prime_product (n:ℕ) :
    twinPartial n = ∏ p ∈ (primesUpTo n).erase 2,(1 - 1 / ((p:ℝ)-1)^2):=by
  have hfilter:(range (n+1)).filter (fun p:ℕ => p.Prime ∧ 2 < p) =
      (primesUpTo n).erase 2:=by
    ext p
    simp only [mem_filter,mem_range,mem_erase,mem_primesUpTo]
    constructor
    · rintro ⟨h₁,hp,h₂⟩
      exact ⟨by omega,hp,by omega⟩
    · rintro ⟨h₂,hp,h₁⟩
      have htwo:=hp.two_le
      exact ⟨by omega,hp,by omega⟩
  unfold twinPartial twinFactor
  rw [← hfilter,prod_filter]
private theorem oddPartial_factorization {n:ℕ} (hn:2 ≤ n) :
    oddPartial n = 2 * primeProduct n * twinPartial n:=by
  let S:=(primesUpTo n).erase 2
  have hS : ∀ p ∈ S,2 < p:=fun _ hp => two_lt_of_mem_oddPrimes hp
  have hbase:(∏ p ∈ S,(1 - 1 / (p:ℝ))) = 2 * primeProduct n:=by
    have h:=prod_erase_mul (primesUpTo n) (fun p:ℕ => 1 - 1 / (p:ℝ))
      (mem_primesUpTo.mpr ⟨Nat.prime_two,hn⟩)
    change (∏ p ∈ S,(1 - 1 / (p:ℝ))) * (1 - 1 / (2:ℝ)) = primeProduct n at h
    linarith
  unfold oddPartial oddFactor
  rw [odd_linear_product_factorization S hS,hbase,twinPartial_eq_prime_product]
theorem tendsto_log_div_log_double :
    Tendsto (fun z:ℝ => log z / log (2*z)) atTop (𝓝 1):=by
  have hzero:Tendsto (fun z:ℝ => log 2 / log z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have h:=(tendsto_const_nhds (x:=(1:ℝ))).div
    ((tendsto_const_nhds (x:=(1:ℝ))).add hzero) (by norm_num)
  change Tendsto (fun z:ℝ => 1 / (1 + log 2 / log z)) atTop (𝓝 (1 / (1+0))) at h
  simp only [add_zero,div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with z hz
  have hlog:=log_pos hz
  have hlogs:0 < log 2 + log z:=add_pos (log_pos (by norm_num)) hlog
  rw [log_mul (by norm_num) (by linarith:z ≠ 0)]
  field_simp
  ring
section
end
section
end
end
end TwinH2.Iwaniec
end
/- H1IntegerCofactorDensity -/
section
open AnalyticNumberTheory.Mertens Filter Finset Real TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
namespace H1Transfer
noncomputable section
def integerSievePrimes (v:ℝ):Finset ℕ :=
  (primesUpTo ⌊v⌋₊).filter (fun p => (p:ℝ) < v)
def integerSieveDensity (v:ℝ):ℝ := ∏ p ∈ integerSievePrimes v,(1-(p:ℝ)⁻¹)
private theorem integer_factor_bounds {p:ℕ} (hp:p.Prime) :
    0 ≤ 1-(p:ℝ)⁻¹ ∧ 1-(p:ℝ)⁻¹ ≤ 1:=by
  have hp':(1:ℝ) < p:=by exact_mod_cast hp.one_lt
  rw [← one_div]
  exact ⟨sub_nonneg.mpr ((div_lt_one (by linarith)).mpr hp').le,
    sub_le_self _ (by positivity)⟩
section
end
section
end
end
end H1Transfer
end
/- H1IntegerCofactorUniform -/
section
open AnalyticNumberTheory.Mertens Finset Filter Real
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
namespace H1Transfer
noncomputable section
def integerCofactorCount (A B y:ℝ):ℝ :=
  sequenceSifted (Ioc ⌊A⌋₊ ⌊B⌋₊) id (integerSievePrimes y)
def integerCofactors (A B y:ℝ):Finset ℕ :=
  (Ioc ⌊A⌋₊ ⌊B⌋₊).filter (fun n => n.Coprime ((integerSievePrimes y).prod id))
theorem integerCofactorCount_eq_card (A B y:ℝ) :
    integerCofactorCount A B y = ((integerCofactors A B y).card:ℝ):=by
  unfold integerCofactorCount sequenceSifted integerCofactors
  rw [← sum_filter]
  simp
theorem mem_integerSievePrimes {p:ℕ} {y:ℝ} :
    p ∈ integerSievePrimes y ↔ p.Prime ∧ (p:ℝ) < y:=by
  constructor
  · intro h
    obtain ⟨hp,hy⟩:=mem_filter.mp h
    exact ⟨(mem_primesUpTo.mp hp).1,hy⟩
  · rintro ⟨hp,hy⟩
    exact mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hp,Nat.le_floor hy.le⟩,hy⟩
theorem coprime_integerSievePrimes_iff {n:ℕ} {y:ℝ} (hn:n ≠ 0) :
    n.Coprime ((integerSievePrimes y).prod id) ↔ ∀ p ∈ n.primeFactors,y ≤ (p:ℝ):=by
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp
    obtain ⟨hpp,hd, _⟩:=Nat.mem_primeFactors.mp hp
    exact le_of_not_gt (fun hpy =>
      (hpp.coprime_iff_not_dvd.mp (h p (mem_integerSievePrimes.mpr ⟨hpp,hpy⟩)).symm) hd)
  · intro h p hp
    obtain ⟨hpp,hpy⟩:=mem_integerSievePrimes.mp hp
    exact ((hpp.coprime_iff_not_dvd).mpr fun hd =>
      hpy.not_ge (h p (Nat.mem_primeFactors.mpr ⟨hpp,hd,hn⟩))).symm
theorem integerCofactorCount_anti_cutoff {A B v y:ℝ} (hvy:v ≤ y) :
    integerCofactorCount A B y ≤ integerCofactorCount A B v:=by
  unfold integerCofactorCount sequenceSifted
  apply sum_le_sum
  intro n _
  by_cases h:(id n).Coprime ((integerSievePrimes y).prod id)
  · have h':=Nat.coprime_prod_right_iff.mp h
    have hv:(id n).Coprime ((integerSievePrimes v).prod id):=by
      refine Nat.coprime_prod_right_iff.mpr fun p hp => h' p ?_
      obtain ⟨hp',hpv⟩:=mem_integerSievePrimes.mp hp
      exact mem_integerSievePrimes.mpr ⟨hp',hpv.trans_le hvy⟩
    simp only [if_pos h,if_pos hv]
    exact le_rfl
  · rw [if_neg h]
    split <;> norm_num
section
end
section
private theorem vol12_step_eq (n:ℕ) :
    Vol12Aux.step n = delayStep jr1965DelayConstant n:=by
  induction n with
  | zero => funext b t; rw [delayStep]; rfl
  | succ n ih =>
    funext b t
    change Vol12Aux.init b + (∫ v in (2:ℝ)..max 2 t,Vol12Aux.step n (!b) (v-1)/max 1 (v-1)) = _
    rw [ih,delayStep]
    rfl

theorem exists_integer_cofactor_upper_uniform (hBridge : FixedBridge) {α η:ℝ}
    (hα:0 < α) (hα₁:α < 1) (hη:0 < η) :
    ∃ M:ℝ,2 ≤ M ∧ ∀ A B y:ℝ,0 ≤ A → B/3 ≤ B-A → M ≤ y → y ≤ B →
      integerCofactorCount A B y ≤ (B-A)/log y *
        (exp (-eulerMascheroniConstant)*jr1965F (α*log B/log y)+η):=by
  obtain ⟨M,hM,upper⟩ := hBridge.cofactor α η hα hα₁ hη
  refine ⟨M,hM,?_⟩
  intro A B y hA hw hMy hyB
  have h:=upper A B y hA hw hMy hyB
  rw [integerCofactorCount_eq_card]
  change ((integerCofactors A B y).card:ℝ) ≤ (B-A)/log y*(Vol12Aux.V false (α*log B/log y)+η) at h
  rw [Vol12Aux.V,vol12_step_eq] at h
  exact h

end
end
end H1Transfer
end
/- H1SwitchedCofactorCount -/
section
open Finset H1ShellCounts Real
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace H1Transfer
noncomputable section
abbrev SwitchingPrimeTuple:=ℕ × ℕ × ℕ × ℕ
def switchingPrimeTuples (w z:ℝ) (Q:Finset ℕ):Finset SwitchingPrimeTuple :=
  let R:=switchingPrimes w z
  (Q ×ˢ (R ×ˢ (R ×ˢ R))).filter fun (_, r₁,r₂,r₃) => r₁ < r₂ ∧ r₂ < r₃
def switchingPrimeProduct:SwitchingPrimeTuple → ℕ
  | (q,r₁,r₂,r₃) => q*(r₁*r₂*r₃)
def switchingCofactorLower (x:ℝ) (a:SwitchingPrimeTuple):ℝ :=
  (x+2)/(switchingPrimeProduct a:ℝ)
def switchingCofactorUpper (x:ℝ) (a:SwitchingPrimeTuple):ℝ :=
  (2*x+2)/(switchingPrimeProduct a:ℝ)
private theorem switchingPrimeProduct_pos {w z:ℝ} {Q:Finset ℕ} {a:SwitchingPrimeTuple}
    (hQ : ∀ q ∈ Q,0 < q) (ha:a ∈ switchingPrimeTuples w z Q) :
    0 < switchingPrimeProduct a:=by
  rcases a with ⟨q,r₁,r₂,r₃⟩
  obtain ⟨hqr, _⟩:=mem_filter.mp ha
  obtain ⟨hq,hr⟩:=mem_product.mp hqr
  obtain ⟨hr₁,hr⟩:=mem_product.mp hr
  obtain ⟨hr₂,hr₃⟩:=mem_product.mp hr
  exact Nat.mul_pos (hQ q hq) (Nat.mul_pos
    (Nat.mul_pos (mem_switchingPrimes.mp hr₁).1.pos (mem_switchingPrimes.mp hr₂).1.pos)
    (mem_switchingPrimes.mp hr₃).1.pos)
private theorem switchedProduct_eq_mul (q r₁ r₂ r₃ n:ℕ) :
    switchedProduct (q,r₁,r₂,r₃,n) = switchingPrimeProduct (q,r₁,r₂,r₃)*n:=by
  simp only [switchedProduct,switchingPrimeProduct,mul_assoc]
theorem switchingCofactor_width_and_location {x:ℝ} {a:SwitchingPrimeTuple}
    (hx:2 ≤ x) (ha:0 < switchingPrimeProduct a) :
    let A:=switchingCofactorLower x a
    let B:=switchingCofactorUpper x a
    B/2 ≤ A ∧ B/3 ≤ B-A ∧ B-A = x/(switchingPrimeProduct a:ℝ):=by
  have ha':0 < (switchingPrimeProduct a:ℝ):=by exact_mod_cast ha
  dsimp only [switchingCofactorLower,switchingCofactorUpper]
  have he:(2*x+2)/(switchingPrimeProduct a:ℝ)-(x+2)/(switchingPrimeProduct a:ℝ) =
      x/(switchingPrimeProduct a:ℝ):=by
    rw [← sub_div]
    congr 1
    ring
  refine ⟨?_, ?_, he⟩
  · rw [div_div,mul_comm (switchingPrimeProduct a:ℝ), ← div_div]
    exact div_le_div_of_nonneg_right (by linarith) ha'.le
  · rw [he,div_div,mul_comm (switchingPrimeProduct a:ℝ), ← div_div]
    exact div_le_div_of_nonneg_right (by linarith) ha'.le
theorem switched_candidate_cofactor_mem {x w z:ℝ} {Q:Finset ℕ} {q r₁ r₂ r₃ n:ℕ}
    (hx:0 ≤ x) (hQ : ∀ q ∈ Q,0 < q)
    (h:(q,r₁,r₂,r₃,n) ∈ switchedShellCandidates x w z Q) :
    (q,r₁,r₂,r₃) ∈ switchingPrimeTuples w z Q ∧ n ∈ integerCofactors
      (switchingCofactorLower x (q,r₁,r₂,r₃)) (switchingCofactorUpper x (q,r₁,r₂,r₃)) r₂:=by
  obtain ⟨hqr,h₁₂,h₂₃,hrough,hI⟩:=mem_filter.mp h
  obtain ⟨hq,hR⟩:=mem_product.mp hqr
  obtain ⟨h₁,hR⟩:=mem_product.mp hR
  obtain ⟨h₂,hR⟩:=mem_product.mp hR
  obtain ⟨h₃,hn⟩:=mem_product.mp hR
  have ha:(q,r₁,r₂,r₃) ∈ switchingPrimeTuples w z Q:=mem_filter.mpr
    ⟨mem_product.mpr ⟨hq,mem_product.mpr ⟨h₁,mem_product.mpr ⟨h₂,h₃⟩⟩⟩,h₁₂,h₂₃⟩
  let P:=switchingPrimeProduct (q,r₁,r₂,r₃)
  have hP:0 < (P:ℝ):=by exact_mod_cast switchingPrimeProduct_pos hQ ha
  have hshift:(switchedShift (q,r₁,r₂,r₃,n):ℝ)+2 = (n:ℝ)*P:=by
    have he:=switchedShift_add_two h
    rw [switchedProduct_eq_mul] at he
    exact_mod_cast he.trans (mul_comm P n)
  have ⟨hlo,hhi⟩:=(mem_shell_interval hx).mp hI
  have hlo':(x+2)/(P:ℝ) < (n:ℝ):=(div_lt_iff₀ hP).mpr (by linarith only [hlo,hshift])
  have hhi':(n:ℝ) ≤ (2*x+2)/(P:ℝ):=(le_div_iff₀ hP).mpr (by linarith only [hhi,hshift])
  have hn₀:n ≠ 0:=Nat.ne_of_gt (show 0 < n from (mem_Icc.mp hn).1)
  refine ⟨ha,mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · exact (Nat.floor_lt (by positivity:0 ≤ (x+2)/(P:ℝ))).mpr hlo'
  · exact Nat.le_floor hhi'
  · exact (coprime_integerSievePrimes_iff hn₀).mpr fun p hp => by exact_mod_cast hrough p hp
theorem switched_candidates_card_le_sum_cofactors {x w z:ℝ} {Q:Finset ℕ}
    (hx:0 ≤ x) (hQ : ∀ q ∈ Q,0 < q) :
    ((switchedShellCandidates x w z Q).card:ℝ) ≤
      ∑ a ∈ switchingPrimeTuples w z Q,
        integerCofactorCount (switchingCofactorLower x a) (switchingCofactorUpper x a) a.2.2.1:=by
  classical
  let S:=switchingPrimeTuples w z Q
  let t (a:SwitchingPrimeTuple):=integerCofactors (switchingCofactorLower x a)
    (switchingCofactorUpper x a) a.2.2.1
  let f:SwitchedTuple → Σ _ : SwitchingPrimeTuple,ℕ :=
    fun (q,r₁,r₂,r₃,n) => ⟨(q,r₁,r₂,r₃),n⟩
  have hf:Function.Injective f:=by
    intro a b h
    have h':=congrArg (fun u:Σ _ : SwitchingPrimeTuple,ℕ =>
      (u.1.1,u.1.2.1,u.1.2.2.1,u.1.2.2.2,u.2)) h
    simpa [f] using h'
  have hcard:(switchedShellCandidates x w z Q).card ≤ (S.sigma t).card:=by
    refine card_le_card_of_injOn f ?_ hf.injOn
    rintro ⟨q,r₁,r₂,r₃,n⟩ h
    exact mem_sigma.mpr (switched_candidate_cofactor_mem hx hQ h)
  rw [card_sigma] at hcard
  simp_rw [integerCofactorCount_eq_card]
  exact_mod_cast hcard
end
end H1Transfer
end
/- H1BTypeIIFullLevelWuSwitchedCofactorCount -/
section
noncomputable section
open Finset Real H1Transfer
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped BigOperators
namespace H1Tail
def switchedCofactorSieveDensity (α η ρ s e x y:ℝ):ℝ :=
  exp (-eulerMascheroniConstant)*
    jr1965F (α*((ρ*s-1)*(e/s)*log x/log y-2))+η
end H1Tail
end
end
/- H1AWuTripleMain -/
section
open Finset
namespace H1AWu
theorem ordered_triple_sum (R:Finset ℕ) (f g:ℕ → ℝ) :
    (∑ a ∈ R, ∑ b ∈ R, ∑ c ∈ R,
      if a < b ∧ b < c then f a*f b*f c*g b else 0) =
    ∑ b ∈ R,f b*g b*(∑ a ∈ R.filter (· < b),f a)*(∑ c ∈ R.filter (b < ·),f c):=by
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  calc
    _ = ∑ a ∈ R.filter (· < b), ∑ c ∈ R.filter (b < ·),f a*f b*f c*g b:=by
      rw [sum_filter]
      apply sum_congr rfl
      intro a _
      by_cases h:a < b
      · simp only [h,true_and,if_true,sum_filter]
      · simp [h]
    _ = ∑ a ∈ R.filter (· < b),(f a*(f b*g b))*(∑ c ∈ R.filter (b < ·),f c):=by
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      exact sum_congr rfl fun c _ => by ring
    _ = _ := by rw [← sum_mul, ← sum_mul]; ring
end H1AWu
end
/- H1AWuBuchstab -/
section
open Finset Filter Real H1Transfer H1ShellCounts
open TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1AWu
noncomputable section
private theorem coprime_sieve_iff {n:ℕ} {u:ℝ} :
    n.Coprime ((oddSievePrimes u).prod id) ↔
      ∀ r ∈ oddSievePrimes u, ¬r ∣ n:=by
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h r hr
    exact (mem_oddSievePrimes.mp hr).1.coprime_iff_not_dvd.mp (h r hr).symm
  · intro h r hr
    exact ((mem_oddSievePrimes.mp hr).1.coprime_iff_not_dvd.mpr (h r hr)).symm
private theorem odd_prime_cutoff_mono {u v:ℝ} (huv:u ≤ v) :
    oddSievePrimes u ⊆ oddSievePrimes v:=by
  intro r hr
  obtain ⟨hp,h₂,hu⟩:=mem_oddSievePrimes.mp hr
  exact mem_oddSievePrimes.mpr ⟨hp,h₂,hu.trans_le huv⟩
private theorem new_mark_iff {m d r:ℕ} (hr:r.Prime) :
    (d*r ∣ m ∧ (m/(d*r)).Coprime ((oddSievePrimes (r:ℝ)).prod id)) ↔
      d ∣ m ∧ r ∣ m/d ∧ (m/d).Coprime ((oddSievePrimes (r:ℝ)).prod id):=by
  have hcop:=prime_coprime_oddSieveProduct hr
    (show (r:ℝ) ≤ (r:ℝ) from le_rfl)
  constructor
  · rintro ⟨hd,hs⟩
    have hd':=(dvd_mul_right d r).trans hd
    have hrd:=(Nat.dvd_div_iff_mul_dvd hd').mpr hd
    rw [← Nat.div_div_eq_div_mul] at hs
    have he:r*(m/d/r) = m/d:=by rw [mul_comm]; exact Nat.div_mul_cancel hrd
    exact ⟨hd',hrd,he ▸ hcop.mul_left hs⟩
  · rintro ⟨hd,hrd,hs⟩
    refine ⟨(Nat.dvd_div_iff_mul_dvd hd).mp hrd, ?_⟩
    rw [← Nat.div_div_eq_div_mul]
    exact hs.of_dvd_left ⟨r,(Nat.div_mul_cancel hrd).symm⟩
private theorem least_sieve_failure_partition (n:ℕ) {w z:ℝ} (hwz:w ≤ z) :
    (if n.Coprime ((oddSievePrimes w).prod id) then (1:ℝ) else 0) =
      (if n.Coprime ((oddSievePrimes z).prod id) then 1 else 0) +
        ∑ r ∈ switchingPrimes w z,
          if r ∣ n ∧ n.Coprime ((oddSievePrimes (r:ℝ)).prod id) then 1 else 0:=by
  classical
  let R:=switchingPrimes w z
  let B:=(oddSievePrimes z).filter (· ∣ n)
  let clear (r:ℕ):=n.Coprime ((oddSievePrimes (r:ℝ)).prod id)
  change _ = _ + ∑ r ∈ R,if r ∣ n ∧ clear r then (1:ℝ) else 0
  by_cases hw:n.Coprime ((oddSievePrimes w).prod id)
  · by_cases hz:n.Coprime ((oddSievePrimes z).prod id)
    · rw [if_pos hw,if_pos hz]
      have hzero:(∑ r ∈ R,if r ∣ n ∧ clear r then (1:ℝ) else 0) = 0:=by
        apply sum_eq_zero
        intro r hr
        exact if_neg (fun h => coprime_sieve_iff.mp hz _ (mem_sdiff.mp hr).1 h.1)
      rw [hzero,add_zero]
    · have hB:B.Nonempty:=by
        by_contra hn
        have he:B = ∅ := not_nonempty_iff_eq_empty.mp hn
        apply hz
        apply coprime_sieve_iff.mpr
        intro r hr hdr
        have hmem:r ∈ B:=mem_filter.mpr ⟨hr,hdr⟩
        rw [he] at hmem
        exact notMem_empty r hmem
      let r₀:=B.min' hB
      have h₀:r₀ ∈ B:=min'_mem B hB
      have h₀z:r₀ ∈ oddSievePrimes z:=(mem_filter.mp h₀).1
      have h₀d:r₀ ∣ n:=(mem_filter.mp h₀).2
      have h₀R:r₀ ∈ R:=mem_sdiff.mpr
        ⟨h₀z,fun h => coprime_sieve_iff.mp hw _ h h₀d⟩
      have h₀clear:clear r₀:=by
        apply coprime_sieve_iff.mpr
        intro p hp hpd
        have h₀lt:=(mem_oddSievePrimes.mp h₀z).2.2
        have hB':p ∈ B:=mem_filter.mpr
          ⟨odd_prime_cutoff_mono h₀lt.le hp,hpd⟩
        exact (not_lt_of_ge (min'_le B p hB'))
          (by exact_mod_cast (mem_oddSievePrimes.mp hp).2.2)
      have hone:(∑ r ∈ R,if r ∣ n ∧ clear r then (1:ℝ) else 0) = 1:=by
        calc
          _ = (if r₀ ∣ n ∧ clear r₀ then (1:ℝ) else 0):=by
            apply sum_eq_single r₀
            · intro r hr hne
              apply if_neg
              intro h
              have hmem:r ∈ B:=mem_filter.mpr ⟨(mem_sdiff.mp hr).1,h.1⟩
              have hlt₀:r₀ < r:=lt_of_le_of_ne (min'_le B r hmem) hne.symm
              obtain ⟨hp,h₂, _⟩:=mem_oddSievePrimes.mp h₀z
              have hmem':r₀ ∈ oddSievePrimes (r:ℝ) :=
                mem_oddSievePrimes.mpr ⟨hp,h₂,by exact_mod_cast hlt₀⟩
              exact coprime_sieve_iff.mp h.2 _ hmem' h₀d
            · exact fun h => (h h₀R).elim
          _ = _ := if_pos ⟨h₀d,h₀clear⟩
      rw [if_pos hw,if_neg hz,hone,zero_add]
  · have hz : ¬n.Coprime ((oddSievePrimes z).prod id):=by
      intro h
      apply hw
      exact coprime_sieve_iff.mpr fun r hr =>
        coprime_sieve_iff.mp h r (odd_prime_cutoff_mono hwz hr)
    have hzero:(∑ r ∈ R,if r ∣ n ∧ clear r then (1:ℝ) else 0) = 0:=by
      apply sum_eq_zero
      intro r hr
      have hwr:=(mem_switchingPrimes.mp hr).2.2.1
      exact if_neg fun h => hw (coprime_sieve_iff.mpr fun p hp =>
        coprime_sieve_iff.mp h.2 p (odd_prime_cutoff_mono hwr hp))
    rw [if_neg hw,if_neg hz,hzero,zero_add]
private theorem marked_indicator_buchstab (m d:ℕ) {w z:ℝ} (hwz:w ≤ z) :
    (if d ∣ m ∧ (m/d).Coprime ((oddSievePrimes w).prod id) then (1:ℝ) else 0) =
      (if d ∣ m ∧ (m/d).Coprime ((oddSievePrimes z).prod id) then 1 else 0) +
        ∑ r ∈ switchingPrimes w z,
          if d*r ∣ m ∧ (m/(d*r)).Coprime ((oddSievePrimes (r:ℝ)).prod id)
          then 1 else 0:=by
  classical
  have hsum :
      (∑ r ∈ switchingPrimes w z,
        if d*r ∣ m ∧ (m/(d*r)).Coprime ((oddSievePrimes (r:ℝ)).prod id)
        then (1:ℝ) else 0) =
      ∑ r ∈ switchingPrimes w z,
        if d ∣ m ∧ r ∣ m/d ∧ (m/d).Coprime ((oddSievePrimes (r:ℝ)).prod id)
        then 1 else 0:=by
    apply sum_congr rfl
    intro r hr
    simp only [new_mark_iff (mem_switchingPrimes.mp hr).1]
  rw [hsum]
  by_cases hd:d ∣ m
  · simpa only [true_and,hd] using least_sieve_failure_partition (m/d) hwz
  · simp [hd]
private theorem markedSifted_eq_indicator (x u:ℝ) (d:ℕ) :
    markedSifted x u d =
      ∑ p ∈ shellPrimes x,
        if d ∣ p+2 ∧ ((p+2)/d).Coprime ((oddSievePrimes u).prod id)
        then (1:ℝ) else 0:=by
  unfold markedSifted sequenceSifted primeShiftMultiples
  rw [sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h:d ∣ p+2 <;> simp [h]
theorem markedSifted_buchstab {x w z:ℝ} (d:ℕ) (hwz:w ≤ z) :
    markedSifted x w d = markedSifted x z d +
      ∑ r ∈ switchingPrimes w z,markedSifted x (r:ℝ) (d*r):=by
  simp_rw [markedSifted_eq_indicator]
  rw [sum_comm (s:=switchingPrimes w z) (t:=shellPrimes x), ← sum_add_distrib]
  exact sum_congr rfl (fun p _ => marked_indicator_buchstab (p+2) d hwz)
end
end H1AWu
end
/- H1AWuMarkState -/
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
def sifted (J:MarkState) (x z:ℝ):ℝ :=
  ∑ d ∈ J.support,J.weight d * markedSifted x z d
def reciprocalMass (J:MarkState):ℝ :=
  ∑ d ∈ J.support,J.weight d * (1/(d:ℝ))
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
theorem reciprocalMass_nonneg (J:MarkState):0 ≤ J.reciprocalMass:=by
  exact sum_nonneg fun d hd => mul_nonneg (J.weight_nonneg d hd) (by positivity)
theorem extend_reciprocalMass (J:MarkState) (R:Finset ℕ) :
    (J.extend R).reciprocalMass = J.reciprocalMass * ∑ r ∈ R,1/(r:ℝ):=by
  rw [reciprocalMass,extend_sum,reciprocalMass,sum_mul]
  apply sum_congr rfl
  intro d _
  simp only [mul_sum]
  apply sum_congr rfl
  intro r _
  simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,one_mul]
  ring
def children (J:MarkState) (x:ℝ) (R:Finset ℕ) (cutoff:ℕ → ℝ):ℝ :=
  ∑ d ∈ J.support,J.weight d * ∑ r ∈ R,markedSifted x (cutoff r) (d*r)
theorem extend_sifted (J:MarkState) (x z:ℝ) (R:Finset ℕ) :
    (J.extend R).sifted x z = J.children x R (fun _ => z):=by
  exact J.extend_sum R (markedSifted x z)
theorem children_split (J:MarkState) (x:ℝ) {R G:Finset ℕ}
    (hG:G ⊆ R) (cutoff:ℕ → ℝ) :
    J.children x R cutoff = J.children x (R \ G) cutoff + J.children x G cutoff:=by
  unfold children
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [← mul_add,sum_sdiff hG]
theorem children_partition (J:MarkState) (x:ℝ) (G:Finset ℕ)
    {ι:Type*} [DecidableEq ι] (I:Finset ι) (label:ℕ → ι)
    (hlabel : ∀ r ∈ G,label r ∈ I) (cutoff:ℕ → ℝ) :
    J.children x G cutoff =
      ∑ j ∈ I,J.children x (G.filter (fun r => label r = j)) cutoff:=by
  calc
    _ = ∑ d ∈ J.support, ∑ j ∈ I,J.weight d *
          ∑ r ∈ G.filter (fun r => label r = j),markedSifted x (cutoff r) (d*r):=by
      unfold children
      apply sum_congr rfl
      intro d _
      rw [← mul_sum]
      congr 1
      exact (sum_fiberwise_of_maps_to hlabel (fun r => markedSifted x (cutoff r) (d*r))).symm
    _ = _ := by unfold children; exact sum_comm
private theorem markedSifted_nonnegative (x z:ℝ) (d:ℕ):0 ≤ markedSifted x z d:=by
  unfold markedSifted sequenceSifted
  apply sum_nonneg
  intro p _
  split <;> norm_num
private theorem markedSifted_subcutoff {x u v:ℝ} (d:ℕ) (huv:u ≤ v) :
    markedSifted x v d ≤ markedSifted x u d:=by
  rw [H1AWu.markedSifted_buchstab d huv]
  exact le_add_of_nonneg_right (sum_nonneg fun r _ => markedSifted_nonnegative x r (d*r))
theorem children_nonneg (J:MarkState) (x:ℝ) (R:Finset ℕ) (cutoff:ℕ → ℝ) :
    0 ≤ J.children x R cutoff:=by
  exact sum_nonneg fun d hd => mul_nonneg (J.weight_nonneg d hd)
    (sum_nonneg fun r _ => markedSifted_nonnegative x (cutoff r) (d*r))
theorem children_antitone (J:MarkState) (x:ℝ) (R:Finset ℕ)
    {u v:ℕ → ℝ} (h : ∀ r ∈ R,u r ≤ v r) :
    J.children x R v ≤ J.children x R u:=by
  exact sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left
    (sum_le_sum fun r hr => markedSifted_subcutoff (d*r) (h r hr))
    (J.weight_nonneg d hd))
end MarkState
end
end H1AWu
end
/- H1AWuCountRecurrence -/
section
open Finset Filter Real H1Transfer H1ShellCounts TwinH2 TwinH2.Iwaniec
open scoped Topology
namespace H1AWu
noncomputable section
structure PrimePanels (R:Finset ℕ) (ι:Type*) where
  kept:Finset ℕ
  kept_subset:kept ⊆ R
  indices:Finset ι
  label:ℕ → ι
  label_mem : ∀ r ∈ kept,label r ∈ indices
def PrimePanels.box {R:Finset ℕ} {ι:Type*} [DecidableEq ι]
    (P:PrimePanels R ι) (i:ι):Finset ℕ :=
  P.kept.filter (fun r => P.label r = i)
namespace MarkState
theorem panels_lower (J:MarkState) (x:ℝ) {R:Finset ℕ} {ι:Type*}
    [DecidableEq ι] (P:PrimePanels R ι) (cutoff:ℕ → ℝ) (upper:ι → ℝ)
    (hUpper : ∀ i ∈ P.indices, ∀ r ∈ P.box i,cutoff r ≤ upper i) :
    (∑ i ∈ P.indices,(J.extend (P.box i)).sifted x (upper i)) ≤ J.children x R cutoff:=by
  have hsum :
      (∑ i ∈ P.indices,(J.extend (P.box i)).sifted x (upper i)) ≤
        J.children x P.kept cutoff:=by
    rw [J.children_partition x P.kept P.indices P.label P.label_mem cutoff]
    apply sum_le_sum
    intro i hi
    rw [J.extend_sifted x (upper i) (P.box i)]
    exact J.children_antitone x (P.box i) (hUpper i hi)
  rw [J.children_split x P.kept_subset cutoff]
  exact hsum.trans (le_add_of_nonneg_left (J.children_nonneg x _ cutoff))
def scaledMass (J:MarkState) (K δ:ℝ):ℝ :=
  (K/δ)*J.reciprocalMass
end MarkState
end
end H1AWu
end
/- H1SwitchingSieve -/
section
open ArithmeticFunction Finset H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace H1Transfer
noncomputable section
theorem switchedShellTuples_card_le_sifted {x w z v:ℝ} (hx:0 ≤ x) (hv:v ≤ x)
    (Q:Finset ℕ) :
    ((switchedShellTuples x w z Q).card:ℝ) ≤
      sequenceSifted (switchedShellCandidates x w z Q) switchedShift (oddSievePrimes v):=by
  let I:=switchedShellCandidates x w z Q
  rw [switchedShellTuples_eq_filter]
  have hc:(((I.filter (fun a => (switchedShift a).Prime)).card:ℕ):ℝ) =
      ∑ a ∈ I,if (switchedShift a).Prime then (1:ℝ) else 0:=by
    rw [← sum_filter]
    simp
  change ((I.filter (fun a => (switchedShift a).Prime)).card:ℝ) ≤ _
  rw [hc,sequenceSifted]
  apply sum_le_sum
  intro a ha
  by_cases hp:(switchedShift a).Prime
  · have hpx:=((mem_shell_interval hx).mp (switchedShift_mem_shellInterval ha)).1
    rw [if_pos hp,if_pos (prime_coprime_oddSieveProduct hp (hv.trans hpx.le))]
  · rw [if_neg hp]
    split <;> norm_num
def switchedCoprimeCount (I:Finset SwitchedTuple) (d:ℕ):ℝ :=
  ((I.filter (fun a => (switchedProduct a).Coprime d)).card:ℝ)
def switchedNoncoprimeCount (I:Finset SwitchedTuple) (d:ℕ):ℝ :=
  ((I.filter (fun a => ¬ (switchedProduct a).Coprime d)).card:ℝ)
def switchedProgressionDiscrepancy (I:Finset SwitchedTuple) (d:ℕ):ℝ :=
  (∑ a ∈ I,if switchedProduct a ≡ 2 [MOD d] then (1:ℝ) else 0) -
    switchedCoprimeCount I d / (d.totient:ℝ)
theorem switchedCoprimeCount_add_noncoprime (I:Finset SwitchedTuple) (d:ℕ) :
    switchedCoprimeCount I d + switchedNoncoprimeCount I d = (I.card:ℝ):=by
  simpa [switchedCoprimeCount,switchedNoncoprimeCount] using
    (sum_filter_add_sum_filter_not (s:=I) (fun a => (switchedProduct a).Coprime d)
      (fun _ => (1:ℝ)))
private theorem switchedShift_dvd_iff {x w z:ℝ} {Q:Finset ℕ} {a:SwitchedTuple}
    (ha:a ∈ switchedShellCandidates x w z Q) (d:ℕ) :
    d ∣ switchedShift a ↔ switchedProduct a ≡ 2 [MOD d]:=by
  rw [← switchedShift_add_two ha, ← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    simpa only [zero_add] using h.add_right 2
  · intro h
    exact Nat.ModEq.add_right_cancel' 2 (by simpa only [zero_add] using h)
theorem switched_source_remainder (x w z:ℝ) (Q:Finset ℕ) (d:ℕ) :
    let I:=switchedShellCandidates x w z Q
    sequenceRemainder I switchedShift (I.card:ℝ) (primeDensity (progressionOmega 1)) d =
      switchedProgressionDiscrepancy I d - switchedNoncoprimeCount I d / (d.totient:ℝ):=by
  let I:=switchedShellCandidates x w z Q
  have hD:sequenceDivisibility I switchedShift d =
      ∑ a ∈ I,if switchedProduct a ≡ 2 [MOD d] then (1:ℝ) else 0:=by
    unfold sequenceDivisibility
    exact sum_congr rfl (fun a ha => by simp only [switchedShift_dvd_iff ha d])
  change sequenceRemainder I switchedShift (I.card:ℝ) _ d =
    switchedProgressionDiscrepancy I d - switchedNoncoprimeCount I d / (d.totient:ℝ)
  rw [sequenceRemainder,primeDensity_progressionOmega_apply,hD,switchedProgressionDiscrepancy,
    ← switchedCoprimeCount_add_noncoprime I d]
  have hden:progressionDensity 1 d = (d.totient:ℝ)⁻¹:=by
    change (if d.Coprime 1 then (d.totient:ℝ)⁻¹ else 0) = _
    simp
  rw [hden]
  simp only [div_eq_mul_inv]
  ring
def switchedSieveTags (L ε v:ℝ):Finset (List ℕ) :=
  externalTags true (oddSievePrimes v) (externalInternalLevel L ε) ε v
def switchedSieveWeight (L ε v:ℝ) (t:List ℕ):ArithmeticFunction ℝ :=
  externalTerm true (oddSievePrimes v) (externalInternalLevel L ε) ε v t
def switchedProgressionError (L ε v:ℝ) (I:Finset SwitchedTuple):ℝ :=
  ∑ t ∈ switchedSieveTags L ε v, ∑ d ∈ ((oddSievePrimes v).prod id).divisors,
    switchedSieveWeight L ε v t d * switchedProgressionDiscrepancy I d
def switchedCoprimeCorrection (L ε v:ℝ) (I:Finset SwitchedTuple):ℝ :=
  ∑ t ∈ switchedSieveTags L ε v, ∑ d ∈ ((oddSievePrimes v).prod id).divisors,
    switchedSieveWeight L ε v t d * (switchedNoncoprimeCount I d / (d.totient:ℝ))
theorem switched_upper_remainder_eq (L ε v x w z:ℝ) (Q:Finset ℕ) :
    let I:=switchedShellCandidates x w z Q
    externalRemainder true (oddSievePrimes v) (externalInternalLevel L ε) ε v I switchedShift
        (I.card:ℝ) (primeDensity (progressionOmega 1)) =
      switchedProgressionError L ε v I - switchedCoprimeCorrection L ε v I:=by
  dsimp only
  unfold externalRemainder switchedProgressionError switchedCoprimeCorrection
    switchedSieveTags switchedSieveWeight
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  rw [switched_source_remainder,mul_sub]
section
end
end
end H1Transfer
end
/- H1AWuSwitchedState -/
section
open Finset Real H1Transfer TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace H1AWu
noncomputable section
namespace MarkState
def switchedCharge (J:MarkState) (x w z y:ℝ):ℝ :=
  ∑ d ∈ J.support,J.weight d *
    (((switchedShellTuples x w z {d}).card:ℝ) + switchingSquareError x w z y {d})
def switchedCandidateCount (J:MarkState) (x w z:ℝ):ℝ :=
  ∑ d ∈ J.support,J.weight d * ((switchedShellCandidates x w z {d}).card:ℝ)
def switchedRemainder (J:MarkState) (L ε v x w z:ℝ):ℝ :=
  ∑ d ∈ J.support,J.weight d * switchedProgressionError L ε v (switchedShellCandidates x w z {d})
def switchedCoprime (J:MarkState) (L ε v x w z:ℝ):ℝ :=
  ∑ d ∈ J.support,J.weight d * switchedCoprimeCorrection L ε v (switchedShellCandidates x w z {d})
def squareCompensation (J:MarkState) (x w z y:ℝ):ℝ :=
  ∑ d ∈ J.support,J.weight d * switchingSquareError x w z y {d}
section
end
end MarkState
end
end H1AWu
end
/- H1AWuSwitchedSieveMain -/
section
open Finset Filter Real H1Transfer TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
namespace H1AWu
noncomputable section
def switchedSieveMainFactor (θ C K ε x:ℝ):ℝ :=
  oddDensity (x^(θ/3))*(jr1965F (log (x^θ)/log (x^(θ/3))) +
    C*(ε + (ε^8)⁻¹*exp (6*K+2)*(log (x^θ))^(-(1/3:ℝ))))
section
end
section
end
section
end
end
end H1AWu
end
/- H1TwinConstant -/
section
open Filter Finset TwinH2 AnalyticNumberTheory.Mertens
open scoped Topology Classical
namespace TwinH2.Iwaniec
noncomputable section
section
theorem fixedEulerLowerBound (hBridge : FixedBridge):(1/2:ℝ) ≤ twinEulerConstant :=
  hBridge.positive
end
end
end TwinH2.Iwaniec
end
/- H1WuAngularRational -/
section
open Finset Filter Real H1AWu H1Tail H1Tail.WuGrid
open scoped BigOperators Interval Topology
namespace H1Tail.WuGrid.Fixed
def theta:ℚ:=44/75-2/1000000
end H1Tail.WuGrid.Fixed
end
/- H1TailEndpoints -/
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
/- H1TailRevisedInterior -/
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
/- H1WuUniformTail -/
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
/- H1WuRootTransfer -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology
namespace H1Tail.Uniform
def box (x a b:ℝ):Finset ℕ :=
  (tailInteriorPrimeBand x).filter fun q => a < markTime x q ∧ markTime x q ≤ b
def scale (x:ℝ):ℝ:=4*twinEulerConstant*countScale x
end H1Tail.Uniform
end
end
/- H1SwitchingTransfer -/
section
open Filter Finset Real H1ShellCounts TwinH2 TwinH2.Iwaniec
open scoped Topology
namespace H1Transfer
noncomputable section
theorem primeFactors_card_le_of_cutoff {n:ℕ} {x η:ℝ}
    (hx:1 < x) (hη:0 < η) (hn:0 < n) (hnx:(n:ℝ) ≤ x^2)
    (h : ∀ r ∈ n.primeFactors,x^η ≤ (r:ℝ)) :
    (n.primeFactors.card:ℝ) ≤ 2/η:=by
  have hxpos:0 ≤ x:=by linarith
  have hp:(x^η)^n.primeFactors.card ≤ x^2:=calc
    _ = ∏ _ ∈ n.primeFactors,x^η:=(prod_const _).symm
    _ ≤ ∏ r ∈ n.primeFactors,(r:ℝ):=prod_le_prod (fun _ _ => rpow_nonneg hxpos _) h
    _ ≤ (n:ℝ):=by
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
    _ ≤ _ := hnx
  have hleft:(x^η)^n.primeFactors.card = x^(η*(n.primeFactors.card:ℝ)):=by
    rw [← rpow_natCast, ← rpow_mul hxpos]
  rw [hleft, ← rpow_two] at hp
  exact (le_div_iff₀ hη).mpr (by
    linarith [(rpow_le_rpow_left_iff hx).mp hp])
end
end H1Transfer
end
/- H1WuCofactorSquares -/
section
noncomputable section
open Finset Filter Real TwinH2 TwinH2.Iwaniec H1ShellCounts H1Transfer H1AWu
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Topology Classical
namespace H1Tail.WuGrid.Fixed
def bad (y:ℝ) (a:ℕ × ℕ):Prop :=
  ∃ r:ℕ,y < (r:ℝ) ∧ r^2 ∣ (a.2+2)/a.1
def residualSquares (x w z y:ℝ) (Q:Finset ℕ):ℝ :=
  ∑ a ∈ (switchingShellPairs x w Q).filter (bad y),
    ((switchThirdPrimes ((a.2+2)/a.1) w z).card:ℝ)
private def squareMultipleUnion_part2 (N k:ℕ):Finset ℕ :=
  (Ioc k N).biUnion (fun q => (Ioc 0 N).filter (fun n => q^2 ∣ n))
private theorem squareMultipleUnion_card_le_part2 {N k:ℕ} (hk:0 < k) :
    ((squareMultipleUnion_part2 N k).card:ℝ) ≤ (N:ℝ)/k:=by
  calc
    _ ≤ ∑ q ∈ Ioc k N,((N / q^2:ℕ):ℝ):=by
      unfold squareMultipleUnion_part2
      have h :
        ((Ioc k N).biUnion (fun q => (Ioc 0 N).filter (fun n => q^2 ∣ n))).card ≤
          ∑ q ∈ Ioc k N,((Ioc 0 N).filter (fun n => q^2 ∣ n)).card:=card_biUnion_le
      simp_rw [Nat.Ioc_filter_dvd_card_eq_div] at h
      exact_mod_cast h
    _ ≤ ∑ q ∈ Ioc k N,(N:ℝ) * (1/(q:ℝ)^2):=by
      apply sum_le_sum
      intro q hq
      have hp:0 < (q:ℝ)^2:=sq_pos_of_pos (by
        exact_mod_cast (hk.trans (mem_Ioc.mp hq).1))
      rw [mul_one_div]
      apply (le_div_iff₀ hp).2
      exact_mod_cast (Nat.div_mul_le_self N (q^2))
    _ ≤ _ := by
      rw [← mul_sum, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left (sum_inv_sq_le hk) (Nat.cast_nonneg _)
private theorem good_switching_excess_le_part2 {x w z y:ℝ}
    (hx:2 ≤ x) (hw:3 ≤ w) (hyw:y < w) (Q:Finset ℕ) :
    (∑ a ∈ (switchingShellPairs x w Q).filter (fun a => ¬ bad y a),
      ((switchThirdPrimes ((a.2+2)/a.1) w z).card:ℝ)) ≤
        ((switchedShellTuples x w z Q).card:ℝ):=by
  classical
  let G:=(switchingShellPairs x w Q).filter (fun a => ¬ bad y a)
  let R:=switchingPrimes w z
  let J (a:ℕ × ℕ):=switchThirdPrimes ((a.2+2)/a.1) w z
  let I:=G.sigma J
  let f (a:(Σ _ : ℕ × ℕ,ℕ)):ℕ × ℕ × ℕ × ℕ × ℕ :=
    let m:=(a.1.2+2)/a.1.1
    let r₁:=switchFirst m w z
    let r₂:=switchSecond m w z
    (a.1.1,r₁,r₂,a.2,m/(r₁*r₂*a.2))
  have data (a:(Σ _ : ℕ × ℕ,ℕ)) (ha:a ∈ I) :
      f a ∈ switchedShellTuples x w z Q ∧ switchedShift (f a) = a.1.2:=by
    obtain ⟨haG,haJ⟩:=mem_sigma.mp ha
    obtain ⟨haW,hgood⟩:=mem_filter.mp haG
    obtain ⟨haP,hdiv,hs⟩:=mem_filter.mp haW
    obtain ⟨hqQ,hpP⟩:=mem_product.mp haP
    let p:=a.1.2
    let q:=a.1.1
    let m:=(p+2)/q
    have hshift:q*m = p+2:=by rw [mul_comm]; exact Nat.div_mul_cancel hdiv
    have hq:0 < q:=Nat.pos_of_dvd_of_pos hdiv (by omega)
    have hm:0 < m:=Nat.div_pos (Nat.le_of_dvd (by omega:0 < p+2) hdiv) hq
    have hmdvd:m ∣ p+2:=⟨q,by rw [mul_comm]; exact hshift.symm⟩
    have hx₀:0 ≤ x:=by linarith
    obtain ⟨⟨hpx, _⟩,hpp⟩:=(mem_shellPrimes hx₀).mp hpP
    have hp₂:2 < p:=by exact_mod_cast (hx.trans_lt hpx)
    have hod : ¬ 2 ∣ m:=fun h => not_two_dvd_shift hpp hp₂ (h.trans hmdvd)
    have hnosq (r:ℕ) (_ : r.Prime) (hrw:w ≤ (r:ℝ)) : ¬ r^2 ∣ m:=by
      intro d
      exact hgood ⟨r,hyw.trans_le hrw,d⟩
    obtain ⟨h₁,h₂,h₃,h₁₂,h₂₃,hn,hnm,hprod,hrough⟩ :=
      switching_factorization hm hw (primeFactors_ge_of_oddSieve hod hs) hnosq haJ
    have he:switchedShift (f a) = p:=by
      change q*(switchFirst m w z*switchSecond m w z*a.2*
        (m/(switchFirst m w z*switchSecond m w z*a.2)))-2 = p
      rw [hprod,hshift]
      omega
    refine ⟨?_, he⟩
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨hqQ,mem_product.mpr ⟨h₁,mem_product.mpr ⟨h₂,
      mem_product.mpr ⟨h₃,mem_Icc.mpr ⟨hn,hnm.trans ?_⟩⟩⟩⟩⟩, ?_⟩
    · exact (Nat.div_le_self _ _).trans
        (Nat.add_le_add_right (mem_Ioc.mp (mem_filter.mp hpP).1).2 _)
    · refine ⟨h₁₂,h₂₃,hrough, ?_⟩
      change switchedShift (f a) ∈ shellPrimes x
      rwa [he]
  have hinj:Set.InjOn f (↑I:Set (Σ _ : ℕ × ℕ,ℕ)):=by
    intro a ha b hb he
    have hq:a.1.1 = b.1.1:=congrArg (fun t:ℕ × ℕ × ℕ × ℕ × ℕ => t.1) he
    have hp:a.1.2 = b.1.2:=(data a (mem_coe.mp ha)).2.symm.trans
      ((congrArg switchedShift he).trans (data b (mem_coe.mp hb)).2)
    have hr:a.2 = b.2:=congrArg (fun t => t.2.2.2.1) he
    rcases a with ⟨⟨qa,pa⟩,ra⟩
    rcases b with ⟨⟨qb,pb⟩,rb⟩
    dsimp only at hq hp hr
    subst qb
    subst pb
    subst rb
    rfl
  have hh:=card_le_card_of_injOn f (fun a ha => (data a (mem_coe.mp ha)).1) hinj
  change I.card ≤ _ at hh
  rw [card_sigma] at hh
  exact_mod_cast hh
theorem switching_cofactor_upper {x w z y:ℝ} (Q:Finset ℕ)
    (hx:2 ≤ x) (hw:3 ≤ w) (hwz:w ≤ z) (hyw:y < w) :
    (∑ q ∈ Q,markedSifted x z q) ≤
      (∑ q ∈ Q,markedSifted x w q) -
        (∑ q ∈ Q, ∑ r ∈ switchingPrimes w z,markedSifted x w (q*r))/2 +
        (((switchedShellTuples x w z Q).card:ℝ) + residualSquares x w z y Q)/2:=by
  have h:=marked_sieve_switching_inequality (x:=x) Q hwz
  have hg:=good_switching_excess_le_part2 (z:=z) hx hw hyw Q
  have he:(∑ a ∈ switchingShellPairs x w Q,
      ((switchThirdPrimes ((a.2+2)/a.1) w z).card:ℝ)) ≤
      ((switchedShellTuples x w z Q).card:ℝ)+residualSquares x w z y Q:=by
    rw [← sum_filter_add_sum_filter_not (s:=switchingShellPairs x w Q)
      (p:=fun a => bad y a),residualSquares,add_comm]
    exact add_le_add_left hg _
  linarith only [h,he]
private theorem bad_card {x w y:ℝ} {d:ℕ} (hy:1 ≤ y) :
    (((switchingShellPairs x w {d}).filter (bad y)).card:ℝ) ≤
      (((⌊2*x⌋₊+2)/d:ℕ):ℝ)/(⌊y⌋₊ : ℝ):=by
  let N:=(⌊2*x⌋₊+2)/d
  let M (a:ℕ × ℕ):=(a.2+2)/a.1
  let B:=(switchingShellPairs x w {d}).filter (bad y)
  have data (a:ℕ × ℕ) (ha:a ∈ B) :
      a.1 = d ∧ M a * d = a.2+2 ∧ 0 < M a ∧ M a ≤ N:=by
    obtain ⟨hA,hd,_⟩:=mem_filter.mp (mem_filter.mp ha).1
    obtain ⟨hd',hp⟩:=mem_product.mp hA
    have he:=mem_singleton.mp hd'
    refine ⟨he,?_,?_,?_⟩
    · rw [← he]
      exact Nat.div_mul_cancel hd
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) (Nat.pos_of_dvd_of_pos hd (by omega))
    · dsimp only [M,N]
      rw [he]
      exact Nat.div_le_div_right (Nat.add_le_add_right (mem_Ioc.mp (mem_filter.mp hp).1).2 _)
  have hmap (a:ℕ × ℕ) (ha:a ∈ B):M a ∈ squareMultipleUnion_part2 N ⌊y⌋₊ := by
    obtain ⟨_,_,hpos,hle⟩:=data a ha
    obtain ⟨r,hr,hdiv⟩:=(mem_filter.mp ha).2
    have hrn:⌊y⌋₊ < r:=(Nat.floor_lt (by linarith:0 ≤ y)).mpr hr
    have hrm:r ≤ M a:=Nat.le_of_dvd hpos (dvd_trans (dvd_pow_self r (by decide:2 ≠ 0)) hdiv)
    exact mem_biUnion.mpr ⟨r,mem_Ioc.mpr ⟨hrn,hrm.trans hle⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos,hle⟩,hdiv⟩⟩
  have hinj:Set.InjOn M (↑B:Set (ℕ × ℕ)):=by
    intro a ha b hb hab
    obtain ⟨ha₁,ha₂,_⟩:=data a ha
    obtain ⟨hb₁,hb₂,_⟩:=data b hb
    exact Prod.ext (ha₁.trans hb₁.symm) (Nat.add_right_cancel
      (ha₂.symm.trans ((congrArg (· * d) hab).trans hb₂)))
  refine (Nat.cast_le.mpr (card_le_card_of_injOn M hmap hinj)).trans ?_
  exact squareMultipleUnion_card_le_part2 (Nat.le_floor (by simpa only [Nat.cast_one] using hy))
private theorem third_card {x w z u:ℝ} (hx:3 ≤ x) (hu:0 < u) (hw:x^u ≤ w)
    {Q:Finset ℕ} {a:ℕ × ℕ} (ha:a ∈ switchingShellPairs x w Q) :
    ((switchThirdPrimes ((a.2+2)/a.1) w z).card:ℝ) ≤ 2/u:=by
  obtain ⟨hA,hd,hs⟩:=mem_filter.mp ha
  obtain ⟨⟨hpx,hp2x⟩,hpp⟩:=(mem_shellPrimes (by linarith:0 ≤ x)).mp (mem_product.mp hA).2
  have hp₂:2 < a.2:=by exact_mod_cast (show (2:ℝ) < a.2 by linarith)
  let m:=(a.2+2)/a.1
  have hm:0 < m:=Nat.div_pos (Nat.le_of_dvd (by omega) hd) (Nat.pos_of_dvd_of_pos hd (by omega))
  have hmd:m ∣ a.2+2:=⟨a.1,(Nat.div_mul_cancel hd).symm⟩
  have hod : ¬ 2 ∣ m:=fun h => not_two_dvd_shift hpp hp₂ (h.trans hmd)
  have hnx:(m:ℝ) ≤ x^2:=by
    refine (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans ?_
    push_cast
    nlinarith only [hp2x,hx,mul_le_mul_of_nonneg_right hx (by linarith:0 ≤ x)]
  have hsub:switchThirdPrimes m w z ⊆ m.primeFactors:=by
    intro r hr
    rw [switchThirdPrimes,mem_erase,mem_erase] at hr
    obtain ⟨hR,hrd⟩:=mem_filter.mp hr.2.2
    exact Nat.mem_primeFactors.mpr ⟨(mem_switchingPrimes.mp hR).1,hrd,hm.ne'⟩
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    (primeFactors_card_le_of_cutoff (by linarith) hu hm hnx
      (fun r hr => hw.trans (primeFactors_ge_of_oddSieve hod hs r hr)))
theorem residualSquares_bound {x w z y u:ℝ} {d:ℕ} (hx:3 ≤ x) (hu:0 < u)
    (hw:x^u ≤ w) (hy:1 ≤ y) (hd:0 < d) :
    residualSquares x w z y {d} ≤ (2/u)*(3*x/(⌊y⌋₊ : ℝ))*(1/(d:ℝ)):=by
  have hd':(0:ℝ) < d:=by exact_mod_cast hd
  have hN:(((⌊2*x⌋₊+2)/d:ℕ):ℝ) ≤ 3*x/(d:ℝ):=by
    apply (le_div_iff₀ hd').mpr
    refine (show (((⌊2*x⌋₊+2)/d:ℕ):ℝ)*d ≤ ((⌊2*x⌋₊+2:ℕ):ℝ)
      by exact_mod_cast Nat.div_mul_le_self (⌊2*x⌋₊+2) d).trans ?_
    push_cast
    linarith [Nat.floor_le (by linarith:0 ≤ 2*x)]
  unfold residualSquares
  refine (sum_le_sum (fun a ha => third_card (z:=z) hx hu hw (mem_filter.mp ha).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ((bad_card hy).trans
    (div_le_div_of_nonneg_right hN (Nat.cast_nonneg _))) (by positivity:0 ≤ 2/u)).trans_eq ?_
  ring
end H1Tail.WuGrid.Fixed
end
end
/- H1WuWeightedSquares -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer H1AWu TwinH2
open scoped Topology
namespace H1Tail.WuGrid.Fixed
def loss (J:MarkState) (x w z y:ℝ):ℝ :=
  ∑ d ∈ J.support,J.weight d * residualSquares x w z y {d}
theorem chen_residual (J:MarkState) {x w z y:ℝ} {ι:Type*} [DecidableEq ι]
    (P:PrimePanels (switchingPrimes w z) ι) (hx:2 ≤ x)
    (hw:3 ≤ w) (hwz:w ≤ z) (hy:y < w) :
    J.sifted x z ≤ J.sifted x w -
      (∑ i ∈ P.indices,(J.extend (P.box i)).sifted x w)/2 +
      (J.switchedCharge x w z y-J.squareCompensation x w z y+loss J x w z y)/2:=by
  have hsum:2*J.sifted x z ≤ 2*J.sifted x w -
      J.children x (switchingPrimes w z) (fun _ => w) +
      (J.switchedCharge x w z y-J.squareCompensation x w z y+loss J x w z y):=by
    unfold MarkState.sifted MarkState.children MarkState.switchedCharge MarkState.squareCompensation loss
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum ?_
    intro d hd
    have h:=switching_cofactor_upper {d} hx hw hwz hy
    simp only [sum_singleton] at h
    linarith only [mul_le_mul_of_nonneg_left h (J.weight_nonneg d hd)]
  have hsub:=J.panels_lower x P (fun _ => w) (fun _ => w) (fun _ _ _ _ => le_rfl)
  linarith only [hsum,hsub]
section
end
theorem residual_uniform {u δ:ℝ} (hu:0 < u) (hδ:0 < δ) :
    ∀ᶠ x:ℝ in atTop, ∀ w z:ℝ,x^u ≤ w → ∀ J:MarkState,
      (∀ d ∈ J.support,0 < d) → loss J x w z (x^(u/2)) ≤ δ*countScale x*J.reciprocalMass:=by
  have hsmall:Tendsto (fun x:ℝ => (12/u)*(log x)^2/x^(u/2)) atTop (𝓝 0):=by
    simpa [Real.rpow_two,mul_div_assoc] using
      ((isLittleO_log_rpow_rpow_atTop 2 (half_pos hu)).tendsto_div_nhds_zero).const_mul (12/u)
  filter_upwards [eventually_ge_atTop (3:ℝ),hsmall.eventually_lt_const hδ,
    (tendsto_rpow_atTop (half_pos hu)).eventually_ge_atTop 2] with x hx hlim hy
  intro w z hw J hpos
  have hx₀:0 < x:=by linarith
  have hlog:0 < log x:=log_pos (by linarith)
  have hf:x^(u/2)/2 ≤ (⌊x^(u/2)⌋₊ : ℝ):=by linarith [Nat.lt_floor_add_one (x^(u/2))]
  have hc:0 < countScale x:=div_pos hx₀ (sq_pos_of_pos hlog)
  have hbase:(2/u)*(3*x/(⌊x^(u/2)⌋₊ : ℝ)) ≤ δ*countScale x:=calc
    _ ≤ (2/u)*(3*x/(x^(u/2)/2)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by linarith) hf) (by positivity)
    _ = ((12/u)*(log x)^2/x^(u/2))*countScale x:=by
      unfold countScale
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hlim.le hc.le
  unfold loss MarkState.reciprocalMass
  rw [mul_sum]
  refine sum_le_sum ?_
  intro d hd
  rw [mul_left_comm (δ*countScale x)]
  exact mul_le_mul_of_nonneg_left
    ((residualSquares_bound hx hu hw (by linarith:1 ≤ x^(u/2)) (hpos d hd)).trans
      (mul_le_mul_of_nonneg_right hbase (by positivity))) (J.weight_nonneg d hd)
end H1Tail.WuGrid.Fixed
end
end
/- H1SwitchingCoprime -/
section
open ArithmeticFunction Filter Finset H1ShellCounts Real TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Topology
namespace H1Transfer
noncomputable section
theorem totient_prime_mul_lower {p:ℕ} (hp:p.Prime) (n:ℕ) :
    p.totient*n.totient ≤ (p*n).totient:=by
  by_cases hd:p ∣ n
  · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
    exact Nat.mul_le_mul_right _ (Nat.totient_le p)
  · rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hd)]
private theorem sum_inv_totient_multiples {p:ℕ} (hp:p.Prime) (M:ℕ) :
    (∑ d ∈ (Icc 1 M).filter (fun d => p ∣ d),1/(d.totient:ℝ)) ≤
      (1+log (M:ℝ))^2/(p.totient:ℝ):=by
  let S:=Icc 1 M
  have hsub:(S.filter fun d => p ∣ d) ⊆ S.image (p*·):=by
    intro d hd
    obtain ⟨hdS,e,he⟩:=mem_filter.mp hd
    obtain ⟨hd₁,hdM⟩:=mem_Icc.mp hdS
    have he₀:0 < e:=by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at he
      omega
    have heM:e ≤ M:=(Nat.le_of_dvd (Nat.succ_le_iff.mp hd₁) ⟨p,by rwa [mul_comm]⟩).trans hdM
    exact mem_image.mpr ⟨e,mem_Icc.mpr ⟨he₀,heM⟩,he.symm⟩
  have hpφ:0 < (p.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr hp.pos
  calc
    _ ≤ ∑ d ∈ S.image (p*·),1/(d.totient:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ e ∈ S,1/((p*e).totient:ℝ):=by
      exact sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)
    _ ≤ ∑ e ∈ S,(1/(e.totient:ℝ))/(p.totient:ℝ):=by
      apply sum_le_sum
      intro e he
      have heφ:0 < (e.totient:ℝ):=by
        exact_mod_cast Nat.totient_pos.mpr (Nat.succ_le_iff.mp (mem_Icc.mp he).1)
      rw [div_div,mul_comm (e.totient:ℝ)]
      exact one_div_le_one_div_of_le (mul_pos hpφ heφ) (by exact_mod_cast totient_prime_mul_lower hp e)
    _ ≤ _ := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (BombieriVinogradov.sum_one_div_totient_le_one_add_log_sq M) hpφ.le
theorem sum_inv_totient_noncoprime {m M:ℕ} (hm:m ≠ 0) {w:ℝ} (hw:1 < w)
    (hr : ∀ r ∈ m.primeFactors,w ≤ (r:ℝ)) :
    (∑ d ∈ Icc 1 M,if ¬m.Coprime d then 1/(d.totient:ℝ) else 0) ≤
      (m.primeFactors.card:ℝ)*((1+log (M:ℝ))^2/(w-1)):=by
  calc
    _ ≤ ∑ d ∈ Icc 1 M, ∑ p ∈ m.primeFactors,if p ∣ d then 1/(d.totient:ℝ) else 0:=by
      apply sum_le_sum
      intro d _
      by_cases hc:m.Coprime d
      · rw [if_neg (not_not_intro hc)]
        exact sum_nonneg fun _ _ => by split_ifs <;> positivity
      · rw [if_pos hc]
        obtain ⟨p,hp,hg⟩:=Nat.exists_prime_and_dvd (show m.gcd d ≠ 1 from hc)
        obtain ⟨hdm,hdd⟩:=Nat.dvd_gcd_iff.mp hg
        have hpm:p ∈ m.primeFactors:=Nat.mem_primeFactors.mpr ⟨hp,hdm,hm⟩
        have h:=single_le_sum (f:=fun p => if p ∣ d then (1:ℝ)/(d.totient:ℝ) else 0)
          (fun p (_ : p ∈ m.primeFactors) => by split_ifs <;> positivity) hpm
        simpa only [if_pos hdd] using h
    _ = ∑ p ∈ m.primeFactors, ∑ d ∈ (Icc 1 M).filter (fun d => p ∣ d),1/(d.totient:ℝ):=by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ _ ∈ m.primeFactors,(1+log (M:ℝ))^2/(w-1):=by
      apply sum_le_sum
      intro p hp
      have hpp:=(Nat.mem_primeFactors.mp hp).1
      refine (sum_inv_totient_multiples hpp M).trans ?_
      rw [Nat.totient_prime hpp,Nat.cast_sub hpp.one_lt.le,Nat.cast_one]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr hw) (sub_le_sub_right (hr p hp) 1)
    _ = _ := by simp [nsmul_eq_mul]
private theorem switchedNoncoprimeCount_div (I:Finset SwitchedTuple) (d:ℕ) :
    switchedNoncoprimeCount I d / (d.totient:ℝ) =
      ∑ a ∈ I,if ¬(switchedProduct a).Coprime d then 1/(d.totient:ℝ) else 0:=by
  rw [← sum_filter]
  simp [switchedNoncoprimeCount,nsmul_eq_mul,div_eq_mul_inv]
private theorem switched_coprime_weight_bound {I:Finset SwitchedTuple} {w B L:ℝ}
    {f:ArithmeticFunction ℝ} (hf:WellFactorable f L) {S:Finset ℕ} (hS : ∀ d ∈ S,0 < d)
    (hw:1 < w) (hI : ∀ a ∈ I,switchedProduct a ≠ 0 ∧
      (∀ p ∈ (switchedProduct a).primeFactors,w ≤ (p:ℝ)) ∧
      ((switchedProduct a).primeFactors.card:ℝ) ≤ B) :
    |∑ d ∈ S,f d * (switchedNoncoprimeCount I d / (d.totient:ℝ))| ≤
      (I.card:ℝ) * (B*((1+log (⌊L⌋₊ : ℝ))^2/(w-1))):=by
  classical
  let T:=Icc 1 ⌊L⌋₊
  let s (d:ℕ):=switchedNoncoprimeCount I d / (d.totient:ℝ)
  have hs (d:ℕ):0 ≤ s d:=div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hfiltered:(∑ d ∈ S, |f d| * s d) = ∑ d ∈ S.filter (· ∈ T), |f d| * s d:=by
    symm
    apply sum_subset (filter_subset _ _)
    intro d hd hn
    have he:f d = 0:=by
      by_contra hne
      have hu:=(Nat.le_floor_iff (by linarith [hf.1]:0 ≤ L)).mpr (hf.2.2.1 d hne)
      exact hn (mem_filter.mpr ⟨hd,mem_Icc.mpr ⟨hS d hd,hu⟩⟩)
    simp [he]
  have hconst:0 ≤ (1+log (⌊L⌋₊ : ℝ))^2/(w-1):=div_nonneg (sq_nonneg _) (sub_nonneg.mpr hw.le)
  calc
    _ ≤ ∑ d ∈ S, |f d*s d| := abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ S, |f d| * s d:=sum_congr rfl (fun d _ => by rw [abs_mul,abs_of_nonneg (hs d)])
    _ = ∑ d ∈ S.filter (· ∈ T), |f d| * s d:=hfiltered
    _ ≤ ∑ d ∈ S.filter (· ∈ T),s d :=
      sum_le_sum (fun d _ => mul_le_of_le_one_left (hs d) (hf.2.1 d))
    _ ≤ ∑ d ∈ T,s d:=sum_le_sum_of_subset_of_nonneg (fun d hd => (mem_filter.mp hd).2)
      (fun d _ _ => hs d)
    _ = ∑ a ∈ I, ∑ d ∈ T,if ¬(switchedProduct a).Coprime d then 1/(d.totient:ℝ) else 0:=by
      simp only [s,switchedNoncoprimeCount_div]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ I,B*((1+log (⌊L⌋₊ : ℝ))^2/(w-1)):=by
      apply sum_le_sum
      intro a ha
      obtain ⟨hpos,hmin,hB⟩:=hI a ha
      exact (sum_inv_totient_noncoprime hpos hw hmin).trans (mul_le_mul_of_nonneg_right hB hconst)
    _ = _ := by simp [nsmul_eq_mul]
theorem switched_coprime_correction_bound {I:Finset SwitchedTuple} {w B L ε v:ℝ}
    (hw:1 < w) (hI : ∀ a ∈ I,switchedProduct a ≠ 0 ∧
      (∀ p ∈ (switchedProduct a).primeFactors,w ≤ (p:ℝ)) ∧
      ((switchedProduct a).primeFactors.card:ℝ) ≤ B)
    (hweights : ∀ t ∈ switchedSieveTags L ε v,WellFactorable (switchedSieveWeight L ε v t) L) :
    |switchedCoprimeCorrection L ε v I| ≤
      ((switchedSieveTags L ε v).card:ℝ) *
        ((I.card:ℝ) * (B*((1+log (⌊L⌋₊ : ℝ))^2/(w-1)))):=by
  unfold switchedCoprimeCorrection
  calc
    _ ≤ _ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht =>
      switched_coprime_weight_bound (hweights t ht)
        (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
          (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)) hw hI)
    _ = _ := by simp [nsmul_eq_mul]
end
end H1Transfer
end
/- H1WuCoprimeReturn -/
section
noncomputable section
open Finset Filter Real TwinH2 TwinH2.Iwaniec H1ShellCounts H1Transfer H1AWu
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Topology
namespace H1Tail.WuGrid.Fixed
private theorem factors_ge_mul_part2 {a b:ℕ} {w:ℝ} (ha:0 < a) (hb:0 < b)
    (hA : ∀ p ∈ a.primeFactors,w ≤ (p:ℝ)) (hB : ∀ p ∈ b.primeFactors,w ≤ (p:ℝ)) :
    ∀ p ∈ (a*b).primeFactors,w ≤ (p:ℝ):=by
  intro p hp
  rw [Nat.primeFactors_mul ha.ne' hb.ne',mem_union] at hp
  exact hp.elim (hA p) (hB p)
private theorem factors_ge_prime_part2 {q:ℕ} (hq:q.Prime) {w:ℝ} (hw:w ≤ (q:ℝ)) :
    ∀ p ∈ q.primeFactors,w ≤ (p:ℝ):=by
  intro p hp
  rw [hq.primeFactors,mem_singleton] at hp
  simpa only [hp] using hw
theorem candidate_factors {x w z η:ℝ} {Q:Finset ℕ} {a:SwitchedTuple}
    (hx:3 ≤ x) (hη:0 < η) (hW:x^η ≤ w)
    (hQ : ∀ q ∈ Q,0 < q ∧ ∀ r ∈ q.primeFactors,x^η ≤ (r:ℝ)) (ha:a ∈ switchedShellCandidates x w z Q) :
    switchedProduct a ≠ 0 ∧ (∀ p ∈ (switchedProduct a).primeFactors,x^η ≤ (p:ℝ)) ∧
      ((switchedProduct a).primeFactors.card:ℝ) ≤ 2/η:=by
  rcases a with ⟨q,r₁,r₂,r₃,n⟩
  obtain ⟨hprod, _, _, hrough, _⟩:=mem_filter.mp ha
  obtain ⟨hq,hprod⟩:=mem_product.mp hprod
  obtain ⟨hr₁,hprod⟩:=mem_product.mp hprod
  obtain ⟨hr₂,hprod⟩:=mem_product.mp hprod
  obtain ⟨hr₃,hn⟩:=mem_product.mp hprod
  obtain ⟨hq,hqw⟩:=hQ q hq
  obtain ⟨h₁, _, h₁w, _⟩:=mem_switchingPrimes.mp hr₁
  obtain ⟨h₂, _, h₂w, _⟩:=mem_switchingPrimes.mp hr₂
  obtain ⟨h₃, _, h₃w, _⟩:=mem_switchingPrimes.mp hr₃
  have hn₀:0 < n:=(mem_Icc.mp hn).1
  have h₁₂:=mul_pos h₁.pos h₂.pos
  have h₁₂₃:=mul_pos h₁₂ h₃.pos
  have hnpos:0 < switchedProduct (q,r₁,r₂,r₃,n):=mul_pos hq (mul_pos h₁₂₃ hn₀)
  have hfac : ∀ p ∈ (switchedProduct (q,r₁,r₂,r₃,n)).primeFactors,x^η ≤ (p:ℝ) :=
    factors_ge_mul_part2 hq (mul_pos h₁₂₃ hn₀) hqw
      (factors_ge_mul_part2 h₁₂₃ hn₀ (factors_ge_mul_part2 h₁₂ h₃.pos
        (factors_ge_mul_part2 h₁.pos h₂.pos (factors_ge_prime_part2 h₁ (hW.trans h₁w)) (factors_ge_prime_part2 h₂ (hW.trans h₂w)))
        (factors_ge_prime_part2 h₃ (hW.trans h₃w))) (fun p hp => (hW.trans h₂w).trans (by exact_mod_cast hrough p hp)))
  have hx₀:0 ≤ x:=by linarith
  have hu:=((mem_shell_interval hx₀).mp (switchedShift_mem_shellInterval ha)).2
  have hN:(switchedProduct (q,r₁,r₂,r₃,n):ℝ) ≤ x^2:=by
    rw [← switchedShift_add_two ha,Nat.cast_add,Nat.cast_ofNat]
    nlinarith only [hx,hu,mul_le_mul_of_nonneg_right hx hx₀]
  exact ⟨hnpos.ne',hfac,primeFactors_card_le_of_cutoff (by linarith) hη hnpos hN
    hfac⟩
section
end
end H1Tail.WuGrid.Fixed
end
end
/- H1WuChenUpdate -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer H1AWu TwinH2
open scoped Topology
namespace H1Tail.WuGrid.Fixed
def Marks (x u b:ℝ) (J:MarkState):Prop :=
  ∀ d ∈ J.support,0 < d ∧ (d:ℝ) ≤ x^b ∧ ∀ p ∈ d.primeFactors,x^u ≤ (p:ℝ)
end H1Tail.WuGrid.Fixed
end
end
/- H1AWuMarkProvenance -/
section
open Finset
open scoped BigOperators Classical
namespace H1AWu
def primeBoxRepresentations:List (Finset ℕ) → Finset (List ℕ)
  | [] => {[]}
  | R :: tail => (R ×ˢ primeBoxRepresentations tail).image (fun a => a.1 :: a.2)
namespace MarkState
noncomputable def appendPrimeBoxes (J:MarkState):List (Finset ℕ) → MarkState
  | [] => J
  | R :: tail => (J.extend R).appendPrimeBoxes tail
end MarkState
end H1AWu
end
/- H1WuRootMarks -/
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
theorem box_marks {x a b u:ℝ} (hx:1 < x) (hb:b ≤ 2/5) (hu:u ≤ a) :
    Marks x u b (MarkState.root (box x a b)):=by
  intro d hd
  change d ∈ box x a b at hd
  rw [box_interval hx hb,mem_filter,mem_Ioc] at hd
  have hx₀:=zero_lt_one.trans hx
  have hbot:0 ≤ bottom x a:=le_max_of_le_left (rpow_nonneg hx₀.le _)
  refine ⟨hd.2.pos,(Nat.le_floor_iff (rpow_nonneg hx₀.le _)).mp hd.1.2,?_⟩
  intro p hp
  rw [hd.2.primeFactors,mem_singleton] at hp
  subst p
  exact (rpow_le_rpow_of_exponent_le hx.le hu).trans
    ((le_max_left _ _).trans ((Nat.floor_lt hbot).mp hd.1.1).le)
end H1Tail.Uniform
end
end
/- H1WuFamilies -/
section
noncomputable section
open Filter Finset Real H1AWu H1ShellCounts H1Transfer TwinH2
open scoped Topology Interval
namespace H1Tail.Flow
structure State where
  marks:ℝ → MarkState
  e:ℝ
  pos:0 < e
namespace State
def mass (P:State) (x:ℝ):=(P.marks x).scaledMass (Uniform.scale x) P.e
def count (P:State) (s x:ℝ):=(P.marks x).sifted x (x^(P.e/s))
def primes (P:State) (l r x:ℝ):=switchingPrimes (x^(P.e*l)) (x^(P.e*r))
def children (P:State) (cut:ℝ → ℕ → ℝ):Amount :=
  fun l r x => (P.marks x).children x (P.primes l r x) (cut x)
def flatCut (P:State) (S x:ℝ) (_ : ℕ):=x^(P.e/S)
end State
end H1Tail.Flow
end
end
/- H1WuPaths -/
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
theorem cost_nonneg (T:Chain):0 ≤ cost T:=by
  apply List.sum_nonneg
  intro b hb
  obtain ⟨I,_,rfl⟩:=List.mem_map.mp hb
  exact (small_pos.le.trans I.lower).trans I.order
namespace Band
def marks (A:Band) (T:Chain) (x:ℝ) :=
  (MarkState.root (Uniform.box x A.a A.b)).appendPrimeBoxes (boxes T x)
def level (A:Band) (T:Chain):=Uniform.level A.a-cost T
def Allowed (A:Band) (T:Chain):Prop :=
  SquarePrefixes id (Uniform.level A.a) (ends T) ∧ reserve T.length ≤ A.level T
theorem empty_level (A:Band):reserve 0 ≤ Uniform.level A.a:=by
  norm_num [reserve,Uniform.level]
  linarith only [A.lt,A.hi]
theorem support (A:Band) (T:Chain) {x:ℝ} (hx:1 < x) :
    Marks x small (A.b+cost T) (A.marks T x):=by
  have hu:small ≤ A.a:=(by norm_num [small]:small ≤ 1/3).trans A.lo
  unfold marks
  generalize hJ:MarkState.root (Uniform.box x A.a A.b) = J
  have h:Marks x small A.b J:=hJ ▸ Uniform.box_marks hx A.hi hu
  clear hJ
  suffices ∀ (b:ℝ) (J:MarkState),Marks x small b J →
      Marks x small (b+cost T) (J.appendPrimeBoxes (boxes T x)) from this _ _ h
  clear h J
  induction T with
  | nil => simp [boxes,cost,ends,MarkState.appendPrimeBoxes]
  | cons I T ih =>
    intro b J h
    have hh:Marks x small (b+I.r) (J.extend (I.box x)):=by
      intro d hd
      obtain ⟨⟨m,p⟩,hmp,rfl⟩:=mem_image.mp hd
      obtain ⟨hm,hp⟩:=mem_product.mp hmp
      obtain ⟨hm₀,hmx,hfm⟩:=h m hm
      obtain ⟨hpr,_,hpl,hpu⟩:=mem_switchingPrimes.mp hp
      refine ⟨Nat.mul_pos hm₀ hpr.pos,?_,?_⟩
      · rw [Nat.cast_mul,rpow_add (zero_lt_one.trans hx)]
        exact mul_le_mul hmx hpu.le (Nat.cast_nonneg _) (by positivity)
      · intro q hq
        rw [Nat.primeFactors_mul hm₀.ne' hpr.ne_zero,hpr.primeFactors,mem_union,mem_singleton] at hq
        rcases hq with hq | rfl
        · exact hfm q hq
        exact (rpow_le_rpow_of_exponent_le hx.le I.lower).trans hpl
    simpa only [cost,ends,boxes,List.map_cons,List.sum_cons,add_assoc,MarkState.appendPrimeBoxes]
      using ih (b+I.r) _ hh
theorem parameters (A:Band) (T:Chain) :
    A.level T ≤ 1 ∧ 3*A.level T ≤ 1-(A.b+cost T):=by
  unfold level Uniform.level
  constructor <;> linarith only [A.lo,A.narrow,cost_nonneg T]
end Band
end H1Tail.Flow
end
end
/- H1WuSwitchInput -/
section
noncomputable section
open Filter Finset Real H1AWu H1Transfer H1ShellCounts TwinH2
open H1Tail.WuGrid H1Tail.WuGrid.Fixed H1Tail.Sparse H1Tail.Sparse.Cost
open scoped Interval Topology
namespace H1Tail.Flow
def fullPanel (R:Finset ℕ):PrimePanels R ℕ :=
  ⟨R,Finset.Subset.refl _,{0},fun _ => 0,fun _ _ => mem_singleton_self _⟩
theorem fullPanel_count (J:MarkState) (x w z:ℝ) :
    (∑ p ∈ (fullPanel (switchingPrimes w z)).indices,
      (J.extend ((fullPanel (switchingPrimes w z)).box p)).sifted x w) =
    J.children x (switchingPrimes w z) (fun _ => w):=by
  simp [fullPanel,PrimePanels.box,MarkState.extend_sifted]
end H1Tail.Flow
end
end
/- H1WuPathMass -/
section
noncomputable section
open Filter Finset Real H1AWu H1Transfer H1ShellCounts
open H1Tail.WuGrid.Fixed
open scoped Topology
namespace H1Tail.Flow
def Substantial (J:ℝ → MarkState):Prop :=
  ∃ c > (0:ℝ), ∀ᶠ x:ℝ in atTop,c ≤ (J x).reciprocalMass
def EmptySupport (J:ℝ → MarkState):Prop := ∀ x,(J x).support = ∅
section
end
section
end
section
end
section
end
section
end
end H1Tail.Flow
end
end
/- H1FrontAngularDone -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.Front.Angles
open H1Head.Pascadi H1ShellCounts TwinH2 H1Tail.WuGrid H1Tail.WuGrid.Fixed
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Interval
theorem guarded_switched_cofactor_parameter_ge {ρ s e x r₂:ℝ}
    (hρ:4 ≤ ρ*s) (hx:1 < x) (hr₂:1 < r₂)
    (h₂:r₂ ≤ x^(e/s)) :
    1 ≤ (ρ*s-1)*(e/s)*log x/log r₂ - 2:=by
  have hArg:=log_le_log (zero_lt_one.trans hr₂) h₂
  rw [log_rpow (zero_lt_one.trans hx)] at hArg
  have hprod:=hρ
  have hpos:0 ≤ ρ*s-1:=by linarith only [hprod]
  have hL:=log_pos hr₂
  have hm:=mul_le_mul_of_nonneg_left hArg hpos
  have hd:(ρ*s-1) ≤ (ρ*s-1)*(e/s)*log x/log r₂:=by
    apply (le_div_iff₀ hL).mpr
    simpa only [mul_assoc] using hm
  linarith only [hd,hprod]
section
theorem guarded_exists_switched_candidates_cofactor_sieve_upper (hBridge : FixedBridge) {α η:ℝ}
    (hα:0 < α) (hα₁:α < 1) (hη:0 < η) :
    ∃ W:ℝ,2 ≤ W ∧ ∀ x w z e s ρ b:ℝ,2 ≤ x → W ≤ w →
      9/4 ≤ s → 4 ≤ ρ*s → z ≤ x^(e/s) → ρ*e ≤ 1-b →
      ∀ Q:Finset ℕ,(∀ d ∈ Q,0 < d ∧ (d:ℝ) ≤ x^b) →
      ((switchedShellCandidates x w z Q).card:ℝ) ≤
        ∑ a ∈ switchingPrimeTuples w z Q,
          x/(switchingPrimeProduct a:ℝ)/log (a.2.2.1:ℝ) *
            switchedCofactorSieveDensity α η ρ s e x a.2.2.1:=by
  obtain ⟨W,hW,hUpper⟩:=(exists_integer_cofactor_upper_uniform (hBridge := hBridge)) hα hα₁ hη
  refine ⟨W,hW,?_⟩
  intro x w z e s ρ b hx hw hs hρ hz hratio Q hQ
  have hx₁:1 < x:=(by norm_num:(1:ℝ) < 2).trans_le hx
  have hx₀:=zero_lt_one.trans hx₁
  have hs₀:0 < s:=(by norm_num:(0:ℝ) < 9/4).trans_le hs
  refine (switched_candidates_card_le_sum_cofactors hx₀.le (fun d hd => (hQ d hd).1)).trans
    (sum_le_sum ?_)
  rintro ⟨d,r₁,r₂,r₃⟩ ha
  let a:SwitchingPrimeTuple:=(d,r₁,r₂,r₃)
  let P:=switchingPrimeProduct a
  let A:=switchingCofactorLower x a
  let B:=switchingCofactorUpper x a
  let y:ℝ:=r₂
  obtain ⟨hp,hOrder₁,hOrder₂⟩:=mem_filter.mp ha
  obtain ⟨hd,hp⟩:=mem_product.mp hp
  obtain ⟨hr₁,hp⟩:=mem_product.mp hp
  obtain ⟨hr₂,hr₃⟩:=mem_product.mp hp
  have h₁:=mem_switchingPrimes.mp hr₁
  have h₂:=mem_switchingPrimes.mp hr₂
  have h₃:=mem_switchingPrimes.mp hr₃
  have hP:0 < P:=Nat.mul_pos (hQ d hd).1 (Nat.mul_pos
    (Nat.mul_pos h₁.1.pos h₂.1.pos) h₃.1.pos)
  obtain ⟨_,hWidth,hLength⟩:=switchingCofactor_width_and_location hx hP
  have hA:0 ≤ A:=by dsimp only [A,switchingCofactorLower]; positivity
  have hB:0 < B:=by dsimp only [B,switchingCofactorUpper]; positivity
  have hY:1 < y:=by dsimp only [y]; exact_mod_cast h₂.1.one_lt
  have hlog:=log_pos hY
  let u:=(ρ*s-1)*(e/s)*log x/log y-2
  have hArg:u ≤ log B/log y:=by
    have h:=switched_cofactor_logRatio_ge hx₁ hs₀ (Nat.cast_pos.mpr (hQ d hd).1)
      (hQ d hd).2 (Nat.cast_pos.mpr h₁.1.pos) hY (Nat.cast_pos.mpr h₃.1.pos)
      (Nat.cast_le.mpr hOrder₁.le) (h₃.2.2.2.le.trans hz) hratio
    simpa only [u,B,P,a,switchingCofactorUpper,switchingPrimeProduct,Nat.cast_mul,mul_assoc] using h
  have hLow:1 ≤ u :=
    guarded_switched_cofactor_parameter_ge hρ hx₁ hY (h₂.2.2.2.le.trans hz)
  have hyB:y ≤ B:=by
    apply (log_le_log_iff (zero_lt_one.trans hY) hB).mp
    have h:=(le_div_iff₀ hlog).mp (hLow.trans hArg)
    linarith only [h,hlog]
  have hCount:=hUpper A B y hA hWidth (hw.trans h₂.2.2.1) hyB
  have hArgPos:0 < α*u:=mul_pos hα ((by norm_num:(0:ℝ) < 1).trans_le hLow)
  have hParam:α*u ≤ α*log B/log y:=by
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hArg hα.le
  have hF:=antitoneOn_jr1965F hArgPos (hArgPos.trans_le hParam) hParam
  rw [hLength] at hCount
  exact hCount.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hF (exp_nonneg _)) le_rfl)
      (div_nonneg (div_nonneg hx₀.le (Nat.cast_nonneg _)) hlog.le))
end
private theorem guarded_angular_parameter_pos {α ρ s H v:ℝ} (hα:0 < α)
    (hρ:4 ≤ ρ*s) (hv:0 < v) (hvH:v ≤ H) :
    0 < α*((ρ*s-1)*H/v-2):=by
  have h:=hρ
  have hcoef:0 ≤ ρ*s-1:=by linarith only [h]
  have hRatio:ρ*s-1 ≤ (ρ*s-1)*H/v:=(le_div_iff₀ hv).mpr
    (mul_le_mul_of_nonneg_left hvH hcoef)
  exact mul_pos hα (by linarith only [h,hRatio])
theorem guarded_angularDensity_nonneg {α η ρ s H:ℝ} (hα:0 < α) (hη:0 ≤ η)
    (hρ:4 ≤ ρ*s) {v:ℝ} (hv:v ∈ Set.Ioc 0 H) :
    0 ≤ WuGrid.angularDensity α η ρ s H v :=
  add_nonneg (mul_nonneg (exp_nonneg _) (jr1965F_pos (guarded_angular_parameter_pos hα hρ hv.1 hv.2)).le) hη
theorem guarded_angularDensity_monoOn {α η ρ s H:ℝ} (hα:0 < α) (hρ:4 ≤ ρ*s)
    : MonotoneOn (WuGrid.angularDensity α η ρ s H) (Set.Ioc 0 H):=by
  intro v hv w hw hvw
  have h:=hρ
  have hcoef:0 ≤ (ρ*s-1)*H:=mul_nonneg (by linarith only [h]) (hv.1.trans_le hv.2).le
  have hLe:=mul_le_mul_of_nonneg_left
    (sub_le_sub_right (div_le_div_of_nonneg_left hcoef hv.1 hvw) 2) hα.le
  exact add_le_add (mul_le_mul_of_nonneg_left (antitoneOn_jr1965F
    (guarded_angular_parameter_pos hα hρ hw.1 hw.2) (guarded_angular_parameter_pos hα hρ hv.1 hv.2) hLe)
      (exp_nonneg _)) le_rfl
end H1Tail.Flow.Front.Angles
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.Front.Angles
open H1Head.Pascadi H1ShellCounts TwinH2 H1Tail.WuGrid H1Tail.WuGrid.Fixed
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Interval
private theorem guarded_switched_cofactor_angle_eq {x e s S ρ α η:ℝ}
    (hx:1 < x) (he:0 < e) (hs:0 < s) (hS:0 < S)
    {p:ℕ} (hp:1 < p) :
    switchedCofactorSieveDensity α η ρ s e x p =
      WuGrid.angularDensity α η ρ s (S/s) (chenAngle x (e/S) p):=by
  have hp':1 < (p:ℝ):=by exact_mod_cast hp
  have hlp:=(log_pos hp').ne'
  have hlx:=(log_pos hx).ne'
  have hI:(ρ*s-1)*(e/s)*log x/log (p:ℝ)-2 =
      (ρ*s-1)*(S/s)/chenAngle x (e/S) p-2:=by
    rw [chenAngle]
    field_simp [hlp,hlx,he.ne',hs.ne',hS.ne']
  unfold switchedCofactorSieveDensity WuGrid.angularDensity
  rw [hI]
private theorem guarded_switching_cofactor_sum_eq_angular {α η ρ x e s S:ℝ}
    (hx:1 < x) (he:0 < e) (hs:0 < s) (hS:0 < S)
    (Q:Finset ℕ) :
    let u:=e/S
    let H:=S/s
    let R:=switchingPrimes (x^u) (x^(u*H))
    (∑ a ∈ switchingPrimeTuples (x^u) (x^(u*H)) Q,
      x/(switchingPrimeProduct a:ℝ)/log (a.2.2.1:ℝ) *
        switchedCofactorSieveDensity α η ρ s e x a.2.2.1) =
      (x/(u*log x))*(∑ d ∈ Q,1/(d:ℝ))*
        weightedAngularSum x u H (WuGrid.angularDensity α η ρ s H) 1 H:=by
  intro u H R
  let f (p:ℕ):ℝ:=1/(p:ℝ)
  let g (p:ℕ):ℝ:=switchedCofactorSieveDensity α η ρ s e x p/log (p:ℝ)
  let W := ∑ p ∈ R,f p*g p*(∑ a ∈ R.filter (· < p),f a)*(∑ c ∈ R.filter (p < ·),f c)
  have hAux :
      (∑ a ∈ switchingPrimeTuples (x^u) (x^(u*H)) Q,
        x/(switchingPrimeProduct a:ℝ)/log (a.2.2.1:ℝ) *
          switchedCofactorSieveDensity α η ρ s e x a.2.2.1) =
        x*(∑ d ∈ Q,1/(d:ℝ))*W:=by
    rw [mul_comm x,sum_mul,sum_mul]
    simp only [switchingPrimeTuples,sum_filter,sum_product]
    apply sum_congr rfl
    intro d _
    rw [show W = ∑ a ∈ R, ∑ b ∈ R, ∑ c ∈ R,
      if a < b ∧ b < c then f a*f b*f c*g b else 0 from (ordered_triple_sum R f g).symm]
    simp only [mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro c _
    split_ifs
    · simp only [switchingPrimeProduct,Nat.cast_mul,f,g,div_eq_mul_inv,mul_inv_rev]
      ring
    · simp
  have hW:W =
      (u*log x)⁻¹*weightedAngularSum x u H (WuGrid.angularDensity α η ρ s H) 1 H:=by
    dsimp only [W,weightedAngularSum]
    have hSet:switchingPrimes (x^(u*1)) (x^(u*H)) = R:=by simp only [mul_one,R]
    rw [hSet,mul_sum]
    apply sum_congr rfl
    intro p hp
    have hp':=(mem_switchingPrimes.mp hp).1.one_lt
    have hu:0 < u:=div_pos he hS
    have hDensity:switchedCofactorSieveDensity α η ρ s e x p =
        WuGrid.angularDensity α η ρ s H (chenAngle x u p) :=
      guarded_switched_cofactor_angle_eq hx he hs hS hp'
    have hAngle:(u*log x)*chenAngle x u p = log (p:ℝ):=by
      rw [chenAngle]
      field_simp [hu.ne',(log_pos hx).ne']
    have hInv:(log (p:ℝ))⁻¹ = (u*log x)⁻¹*(chenAngle x u p)⁻¹:=by
      rw [← mul_inv,hAngle]
    dsimp only [f,g,chenPrimeRow]
    rw [hDensity,div_eq_mul_inv _ (log (p:ℝ)),hInv]
    rw [div_eq_mul_inv _ (chenAngle x u p)]
    ring
  rw [hAux,hW,div_eq_mul_inv]
  ring
section
theorem guarded_eventually_switchedCandidates_le_angularCharge (hBridge : FixedBridge) {α η ρ s S u₀ tolerance:ℝ}
    (hα:0 < α) (hα₁:α < 1) (hη:0 < η)
    (hρ:4 ≤ ρ*s) (hs:9/4 ≤ s) (hsS:s ≤ S) (hu₀:0 < u₀)
    (hTol:0 < tolerance) {n:ℕ} (edge:ℕ → ℝ)
    (hzero:edge 0 = 1) (hEnd:edge n = S/s) (hmono:Monotone edge) :
    ∀ᶠ x:ℝ in atTop, ∀ e b:ℝ,u₀ ≤ e/S → ρ*e ≤ 1-b →
      ∀ Q:Finset ℕ,(∀ d ∈ Q,0 < d ∧ (d:ℝ) ≤ x^b) →
      ((switchedShellCandidates x (x^(e/S)) (x^(e/s)) Q).card:ℝ) ≤
        (x/((e/S)*log x))*(∑ d ∈ Q,1/(d:ℝ))*
          (weightedAngularCharge (S/s) (WuGrid.angularDensity α η ρ s (S/s)) n edge+tolerance):=by
  have hs₀:0 < s:=(by norm_num:(0:ℝ) < 9/4).trans_le hs
  have hS:=hs₀.trans_le hsS
  obtain ⟨W,_,hBound⟩:=(guarded_exists_switched_candidates_cofactor_sieve_upper (hBridge := hBridge)) hα hα₁ hη
  filter_upwards [eventually_ge_atTop (2:ℝ),(tendsto_rpow_atTop hu₀).eventually_ge_atTop W,
    (eventually_weightedAngularSum_le (hBridge := hBridge)) (WuGrid.angularDensity α η ρ s (S/s))
      edge hzero hEnd hmono (guarded_angularDensity_monoOn hα hρ)
      (fun v hv => guarded_angularDensity_nonneg hα hη.le hρ hv) hu₀ hTol] with x hx hW hAt
  intro e b he hRatio Q hQ
  have hx₁:1 < x:=(by norm_num:(1:ℝ) < 2).trans_le hx
  have hu:=hu₀.trans_le he
  have he':0 < e:=(div_pos_iff_of_pos_right hS).mp hu
  have hw:W ≤ x^(e/S):=hW.trans (rpow_le_rpow_of_exponent_le hx₁.le he)
  have hCount:=hBound x (x^(e/S)) (x^(e/s)) e s ρ b hx hw hs hρ le_rfl hRatio Q hQ
  have hIdentity:=guarded_switching_cofactor_sum_eq_angular (α:=α) (η:=η) (ρ:=ρ) hx₁ he' hs₀ hS Q
  have heq:(e/S)*(S/s) = e/s:=by field_simp [hs₀.ne',hS.ne']
  dsimp only at hIdentity
  rw [heq] at hIdentity
  rw [hIdentity] at hCount
  exact hCount.trans (mul_le_mul_of_nonneg_left (hAt (e/S) he)
    (mul_nonneg (div_nonneg (zero_le_one.trans hx₁.le) (mul_nonneg hu.le (log_pos hx₁).le))
      (sum_nonneg fun _ _ => by positivity)))
end
section
end
section
end
section
end
end H1Tail.Flow.Front.Angles
end
end

/- A real-parameter Chen update. The numerical grid is deliberately not
   used here: remove the positive approximation parameter by continuity
   before evaluating the thirty-two exact angular integrals. -/
noncomputable section
open Finset Filter Real H1Transfer H1AWu H1ShellCounts TwinH2
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open H1Tail H1Tail.WuGrid H1Tail.WuGrid.Fixed H1Tail.Flow
open scoped Classical Topology Interval
namespace H1Tail.Flow.Front.Angles


private theorem positive_twin_real (hBridge : FixedBridge):0 < 4*twinEulerConstant :=
  mul_pos (by norm_num)
    ((by norm_num:(0:ℝ) < 1/2).trans_le (TwinH2.Iwaniec.fixedEulerLowerBound (hBridge := hBridge)))

def realEdge (H:ℝ) (i:ℕ):ℝ:=1+(H-1)*i/32

def realAngular (ρ s S t:ℝ):ℝ :=
  weightedAngularCharge (S/s) (WuGrid.angularDensity (9999/10000) t ρ s (S/s)) 32 (realEdge (S/s))

def realFee (θ ρ s S:ℝ):ℝ:=S/(2*θ)*realAngular ρ s S 0

private theorem real_tolerance (hBridge : FixedBridge) (θ ρ s S:ℝ) {δ:ℝ} (hδ:0 < δ) :
    ∃ t:ℝ,0 < t ∧ ((S/θ)*(realAngular ρ s S t+t))*(4*twinEulerConstant+t) ≤
      (2*realFee θ ρ s S+δ)*(4*twinEulerConstant):=by
  let f (t:ℝ):=((S/θ)*(realAngular ρ s S t+t))*(4*twinEulerConstant+t)
  have he:f 0 = 2*realFee θ ρ s S*(4*twinEulerConstant):=by
    dsimp only [f,realFee]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have ht:f 0 < (2*realFee θ ρ s S+δ)*(4*twinEulerConstant):=by
    rw [he]
    exact mul_lt_mul_of_pos_right (lt_add_of_pos_right _ hδ) (positive_twin_real (hBridge := hBridge))
  have hA:Continuous (realAngular ρ s S):=by
    unfold realAngular weightedAngularCharge
    refine continuous_finsetSum _ (fun i hi => ?_)
    unfold WuGrid.angularDensity
    exact (continuous_const.add continuous_id).mul continuous_const
  have hc:Continuous f :=
    (continuous_const.mul (hA.add continuous_id)).mul (continuous_const.add continuous_id)
  have hnear:=(hc.continuousAt (x:=0)).eventually (gt_mem_nhds ht)
  obtain ⟨t,ht₁,ht₂⟩:=((eventually_mem_nhdsWithin :
    ∀ᶠ t:ℝ in 𝓝[>] 0,t ∈ Set.Ioi 0).and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t,ht₁,ht₂.le⟩

end H1Tail.Flow.Front.Angles
end

/- Reconstruct the payment data for an actual panel from the list of its
   marked prime boxes. Products that coincide are counted with multiplicity. -/
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2 H1AWu H1Tail
open H1Tail.Flow H1Tail.WuGrid
open H1Head.Pascadi (SquarePrefixes)
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology BigOperators Classical Interval
namespace H1Tail.Flow.FixedNumerical

abbrev Path:=List (ℝ × ℝ)
def unbox (T:Chain):Path:=T.map (fun I => (I.l,I.r))
def remainderLevel (A:Band) (T:Path):ℝ:=(Uniform.level A.a)-(T.map Prod.snd).sum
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
def rawCount (A:Band) (T:Path) (x z:ℝ) (k:ℕ):ℝ :=
  rawWeight A T x (fun n => markedSifted x z (n*k))
def rawMass (A:Band) (T:Path) (x:ℝ):ℝ :=
  Uniform.scale x/remainderLevel A T * rawWeight A T x (fun n => 1/(n:ℝ))

theorem unbox_level (A:Band) (T:Chain) :
    remainderLevel A (unbox T) = A.level T:=by
  simp only [remainderLevel,unbox,List.map_map,Band.level,cost,ends,Function.comp_def]

theorem square_consume (S R:Path) (p:ℝ × ℝ) {d:ℝ}
    (h:SquarePrefixes id d ((S++(p::R)).map Prod.snd)) :
    2*p.2 ≤ d-(S.map Prod.snd).sum:=by
  induction S generalizing d with
  | nil =>
    simp only [List.nil_append,List.map_cons,SquarePrefixes,id] at h
    simpa only [List.map_nil,List.sum_nil,sub_zero] using h.1
  | cons q S ih =>
    simp only [List.cons_append,List.map_cons,SquarePrefixes,id] at h
    rw [List.map_cons,List.sum_cons,← sub_sub]
    exact ih h.2

theorem good_unbox {A:Band} {T:Chain} (hk:T.length ≤ 160) (h:A.Allowed T) :
    goodPath A (unbox T):=by
  refine ⟨by simpa only [unbox,List.length_map] using hk,?_,?_,?_⟩
  · rw [unbox_level]
    simpa only [reserve,unbox,List.length_map] using h.2
  · intro p hp
    obtain ⟨I,_,rfl⟩:=List.mem_map.mp hp
    exact ⟨I.lower,I.order,I.width⟩
  · intro S p R he
    apply square_consume
    rw [← he]
    simpa only [unbox,List.map_map,Function.comp_def,ends] using h.1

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

theorem mass_eq {A:Band} {T:Chain} {P:State} (hm:P.marks = A.marks T)
    (he:P.e = A.level T) (x:ℝ):rawMass A (unbox T) x = P.mass x:=by
  rw [rawMass,unbox_level,unbox_sum,State.mass,hm,he]
  rfl

theorem count_eq {A:Band} {T:Chain} {P:State} (hm:P.marks = A.marks T)
    (he:P.e = A.level T) (x t:ℝ) :
    rawCount A (unbox T) x (x^(remainderLevel A (unbox T)/t)) 1 = P.count t x:=by
  rw [rawCount,unbox_level,unbox_sum,State.count,hm,he]
  simp only [mul_one,MarkState.sifted]

theorem children_eq {A:Band} {T:Chain} {P:State} (hm:P.marks = A.marks T)
    (he:P.e = A.level T) (x s S:ℝ) :
    (∑ q ∈ switchingPrimes (x^(remainderLevel A (unbox T)/S))
      (x^(remainderLevel A (unbox T)/s)),
      rawCount A (unbox T) x (x^(remainderLevel A (unbox T)/S)) q) =
    P.children (P.flatCut S) (1/S) (1/s) x:=by
  simp only [rawCount,unbox_sum,unbox_level,State.children,State.flatCut,State.primes,
    MarkState.children,hm,he,mul_one_div,mul_sum]
  rw [sum_comm]

def delayRaw (b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant
def delayArray:ℕ → Bool → ℝ → ℝ :=
  Nat.rec (fun b _ => delayRaw b)
    (fun _ f b s => delayRaw b + ∫ t in (2:ℝ)..max 2 s,f (!b) (t-1)/max 1 (t-1))
def sieveArray (b:Bool) (t:ℝ):ℝ :=
  exp (-eulerMascheroniConstant)*(delayArray ⌈t⌉₊ b t/t)

theorem delayArray_eq (n:ℕ) :
    delayArray n = delayStep jr1965DelayConstant n:=by
  induction n with
  | zero => funext b t; rw [delayStep]; rfl
  | succ n ih =>
    funext b t
    change delayRaw b + (∫ v in (2:ℝ)..max 2 t,delayArray n (!b) (v-1)/max 1 (v-1)) = _
    rw [ih,delayStep]
    rfl

theorem upperArray_eq (t:ℝ):sieveArray false t = WuGrid.U t:=by
  unfold sieveArray
  rw [delayArray_eq]
  rfl

/- From arbitrary lists with the public prefix inequalities, recover a
   genuine physical state. In particular no summand can be discarded. -/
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


def physicalPrice (s S:ℝ):ℝ :=
  let H:=S/s
  let G (i:ℕ):=1+(H-1)*i/32
  S/(2*(44/75-2*(1/1000000)))*(∑ i ∈ range 32,
    sieveArray false (9999/10000*((3*s-1)*H/G (i+1)-2))*
      (∫ v in G i..G (i+1),log v*log (H/v)/v^2))




open H1Tail.Flow.Front
private theorem scalar_angle12 {x S u L l θ C W t F e:ℝ}
    (hx:0≤x) (hS:0<S) (hl:0<l) (hL:0<L) (hθ:0<θ) (hu:0≤u)
    (h:((S/θ)*(W+t))*(4*C+t) ≤ (2*F+2*e)*(4*C)) :
    (x/((l/S)*L)*u*(W+t))*((4*C+t)/(θ*L)) ≤
      (2*(F+e))*((4*C)*(x/L^2)/l)*u := by
  have hv:=mul_le_mul_of_nonneg_right h (mul_nonneg
    (div_nonneg (div_nonneg hx (sq_nonneg L)) hl.le) hu)
  calc
    _ = ((S/θ)*(W+t))*(4*C+t)*(((x/L^2)/l)*u) := by
      field_simp [hl.ne',hS.ne',hL.ne',hθ.ne'] <;> ring
    _ ≤ ((2*F+2*e)*(4*C))*(((x/L^2)/l)*u) := hv
    _ = _ := by ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem volume12 (B : FixedBridge) (A : Band) (T : Path) (hT : goodPath A T)
    {s S : ℝ} (hs : 9 / 4 ≤ s) (hss : s ≤ S) (h4 : S ≤ 4) (e:ℝ) (he:0<e) :
    ∃ t>0,∀ᶠ x:ℝ in atTop,
      rawWeight A T x (fun n=>((switchedShellCandidates x (x^(remainderLevel A T/S))
        (x^(remainderLevel A T/s)) {n}).card:ℝ)) *
          ((4*twinEulerConstant+t)/((44/75-2/1000000)*log x)) ≤
        2*((physicalPrice s S+e)*rawMass A T x) := by
  classical
  obtain ⟨R,rfl,hk,hR⟩:=represent hT
  let D:ℝ:=44/75-2/1000000
  have hD:0<D:=by norm_num [D]
  have hD':D=44/75-2*(1/1000000):=by norm_num [D]
  have hfee:physicalPrice s S = Angles.realFee D 3 s S:=by
    simp only [physicalPrice,Angles.realFee,Angles.realAngular,Angles.realEdge,
      WuGrid.weightedAngularCharge,WuGrid.angularDensity,upperArray_eq,WuGrid.U,add_zero,hD']
  obtain ⟨t,ht,scalar⟩:=Angles.real_tolerance B D 3 s S (δ:=2*e) (by positivity)
  rw [←hfee] at scalar
  have hS:0<S:=by linarith only [hs,hss]
  have hH:1≤S/s:=(one_le_div (by linarith only [hs] : 0<s)).mpr hss
  let edge:=Angles.realEdge (S/s)
  have hzero:edge 0=1:=by simp [edge,Angles.realEdge]
  have hend:edge 32=S/s:=by unfold edge Angles.realEdge; push_cast; ring
  have hmono:Monotone edge:=by
    intro i j hij
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (sub_nonneg.mpr hH)) (by norm_num))
  have caps:=Angles.guarded_eventually_switchedCandidates_le_angularCharge B
    (by norm_num:(0:ℝ)<9999/10000) (by norm_num) ht (by linarith only [hs]:4≤3*s)
    hs hss small_pos ht edge hzero hend hmono
  have hsmall:small≤A.level R/S:=by
    rw [le_div_iff₀ hS]
    exact (mul_le_mul_of_nonneg_left (h4.trans (by norm_num:(4:ℝ)≤7))
      small_pos.le).trans ((mul_comm _ _).trans_le ((small_le hk).trans hR.2))
  have hl:0<A.level R:=(by unfold reserve; positivity:0<reserve R.length).trans_le hR.2
  refine ⟨t,ht,?_⟩
  filter_upwards [caps,eventually_gt_atTop (1:ℝ)] with x hcap hx
  let J:=A.marks R x
  let l:=A.level R
  let vals (n:ℕ):ℝ:=((switchedShellCandidates x (x^(l/S)) (x^(l/s)) {n}).card:ℝ)
  let v:ℝ:=(4*twinEulerConstant+t)/(D*log x)
  let k:ℝ:=2*(physicalPrice s S+e)*(Uniform.scale x/l)
  have hlx:0<log x:=Real.log_pos hx
  have hEuler:(1/2:ℝ)≤twinEulerConstant:=B.positive
  have hv:0≤v:=div_nonneg (by linarith only [hEuler,ht]) (mul_nonneg hD.le hlx.le)
  have hpoint (n:ℕ) (hn:n∈J.support): vals n*v≤k*(1/(n:ℝ)) := by
    have hmark:=A.support R hx n hn
    have hall:∀d∈({n}:Finset ℕ),0<d∧(d:ℝ)≤x^(A.b+cost R):=by
      intro d hd
      rcases Finset.mem_singleton.mp hd with rfl
      exact ⟨hmark.1,hmark.2.1⟩
    have hh:=hcap (A.level R) (A.b+cost R) hsmall (A.parameters R).2 {n} hall
    simp only [Finset.sum_singleton] at hh
    change vals n≤x/((l/S)*log x)*(1/(n:ℝ))*(Angles.realAngular 3 s S t+t) at hh
    exact (mul_le_mul_of_nonneg_right hh hv).trans
      (scalar_angle12 (zero_lt_one.trans hx).le hS hl hlx hD (by positivity : 0≤1/(n:ℝ)) scalar)
  simp only [rawMass,unbox_level,unbox_sum]
  change (∑ n∈J.support,J.weight n*vals n)*v ≤
    2*((physicalPrice s S+e)*(Uniform.scale x/l*(∑ n∈J.support,J.weight n*(1/(n:ℝ)))))
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ n∈J.support,J.weight n*(k*(1/(n:ℝ))) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpoint n hn) (J.weight_nonneg n hn)
    _ = k*∑ n∈J.support,J.weight n*(1/(n:ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ = _ := by dsimp only [k]; ring

end H1Tail.Flow.FixedNumerical
end

section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2 H1AWu H1Tail
open H1Tail.Flow H1Tail.WuGrid H1Tail.Flow.FixedNumerical
open scoped Topology BigOperators Classical Interval
set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1.H4 := by
  classical
  dsimp only [OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1.H4]
  intro mr hz cof a b ha hab hb hn T hT s S hs hss h4 e he
  let B : FixedBridge := ⟨mr,hz,cof⟩
  let A : Band := ⟨a,b,ha,hab,by linarith only [hb],hn⟩
  change goodPath A T at hT
  obtain ⟨t,ht,h⟩ := H1Tail.Flow.FixedNumerical.volume12 B A T hT hs hss h4 e he
  have hd:(44/75-2*(1/1000000):ℝ)=44/75-2/1000000:=by ring
  refine ⟨t,ht,?_⟩
  filter_upwards [h] with x hx
  simp only [physicalPrice,hd,sieveArray,delayArray,delayRaw,twinEulerConstant,
    rawMass,rawWeight,foldWeight,literalBox,Uniform.scale,countScale,remainderLevel,Uniform.level,
    switchedShellCandidates,switchedShellWith,switchedShift,switchedProduct,switchingPrimes,
    oddSievePrimes,A,mul_assoc] at hx ⊢
  convert hx using 1 <;> congr!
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
