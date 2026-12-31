import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2_H1_R1
import Mathlib


/-!
Short-product Type III: use a common rough-truncation estimate for both logarithm positions.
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
namespace H1ShellCounts
end H1ShellCounts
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
private def BoundedOne (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n : ℕ, |f n| ≤ 1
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
private def originalTypeIIIHardShell (x Y : ℝ) (n q : ℕ) : Prop :=
  x < (n : ℝ) ∧ (n : ℝ) ≤ Y ∧ q^5 ≤ n^2 ∧ n < q^3
private def hardBandResidueWeight (qr : ℕ × ℕ) (n : ℕ) : ℝ :=
  if (n : ZMod (qr.1*qr.2)) = -2 then 1 else 0
private def hardBandPrincipalWeight (qr : ℕ × ℕ) (n : ℕ) : ℝ :=
  if n.Coprime (qr.1*qr.2) then ((qr.1*qr.2).totient : ℝ)⁻¹ else 0
private def roughShortTupleProduct (v : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  v.1 * v.2.1 * v.2.2.1 * v.2.2.2
theorem hardBandWeights_cast_sub_eq (qr : ℕ × ℕ) (n : ℕ) :
    (hardBandResidueWeight qr n : ℂ)-(hardBandPrincipalWeight qr n : ℂ) =
      ((if (n : ZMod (qr.1*qr.2)) = -2 then (1 : ℂ) else 0) -
        (if n.Coprime (qr.1*qr.2) then ((qr.1*qr.2).totient : ℂ)⁻¹ else 0)) := by
  unfold hardBandResidueWeight hardBandPrincipalWeight
  split_ifs <;> push_cast <;> rfl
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
private def hardOriginalAtomWeight (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ)
    (g₁ g₂ g₃ : ℕ → ℂ) (z : HardOriginalAtom) : ℂ :=
  let w := z.1.1*z.1.2
  let n := hardOriginalProduct z.2.1 z.2.2
  c z.1 * ((g₁ z.2.2.1*g₂ z.2.2.2.1*g₃ z.2.2.2.2) *
    (β z.2.1 * ((if (n : ZMod w) = -2 then 1 else 0) -
      (if n.Coprime w then (w.totient : ℂ)⁻¹ else 0))))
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
private def hardAssemblyOriginalFreeFactors (z : HardOriginalAtom) : Fin 3 → ℕ :=
  ![z.2.1.2.1*z.2.2.1, z.2.1.2.2.1*z.2.2.2.1, z.2.1.2.2.2*z.2.2.2.2]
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
private def HardHBOriginalLogBox.orderSixShorts {order : Fin 4} (y : ℕ)
    (B : HardHBOriginalLogBox Tag (HardHBOrderSixShort order)) :
    HardHBOriginalLogBox Tag (HardHBOrderSixShort order) :=
  { B with
    shortProduct := hardHBOrderSixShortProduct
    shortWeight := hardHBOrderSixShortWeight y }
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
theorem hardHBOriginalCoprimeWeight_mul (P m n₀ n₁ n₂ : ℕ) :
    roughCoprimeWeight P (m*(n₀*n₁*n₂)) =
      roughCoprimeWeight P m * roughCoprimeWeight P n₀ *
        roughCoprimeWeight P n₁ * roughCoprimeWeight P n₂ := by
  classical
  simp only [roughCoprimeWeight, Nat.coprime_mul_iff_left]
  split_ifs <;> simp_all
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
theorem hardHBOrderSixShort_fiber_card_le {order : Fin 4}
    (S : Finset (HardHBOrderSixShort order)) {m : ℕ} (hm : 0 < m) :
    (S.filter (fun t => hardHBOrderSixShortProduct t = m)).card ≤
      m.divisors.card^(order.val+3+order.val) := by
  classical
  let F := S.filter (fun t => hardHBOrderSixShortProduct t = m)
  let W := m.divisors
  let M (t : F) := ∏ i : Fin (order.val+3), t.val.1 i
  let N (t : F) := ∏ i : Fin order.val, t.val.2 i
  have hMN (t : F) : M t*N t = m := (mem_filter.mp t.2).2
  have hM (t : F) (i : Fin (order.val+3)) : t.val.1 i ∈ W := by
    have hd : t.val.1 i ∣ M t := dvd_prod_of_mem t.val.1 (mem_univ i)
    exact Nat.mem_divisors.mpr ⟨hd.trans ⟨N t,(hMN t).symm⟩,hm.ne'⟩
  have hN (t : F) (i : Fin order.val) : t.val.2 i ∈ W := by
    have hd : t.val.2 i ∣ N t := dvd_prod_of_mem t.val.2 (mem_univ i)
    have hdiv : N t ∣ m := ⟨M t,by simpa only [Nat.mul_comm] using (hMN t).symm⟩
    exact Nat.mem_divisors.mpr ⟨hd.trans hdiv,hm.ne'⟩
  let e (t : F) : (Fin (order.val+3) → ↥W) × (Fin order.val → ↥W) :=
    (fun i => ⟨t.val.1 i,hM t i⟩,fun i => ⟨t.val.2 i,hN t i⟩)
  have hInjective : Function.Injective e := by
    intro a b he
    apply Subtype.ext
    apply Prod.ext
    · funext i
      exact congrArg (fun z : (Fin (order.val+3) → ↥W) × (Fin order.val → ↥W) =>
        (z.1 i).val) he
    · funext i
      exact congrArg (fun z : (Fin (order.val+3) → ↥W) × (Fin order.val → ↥W) =>
        (z.2 i).val) he
  rw [pow_add]
  simpa only [F,W,Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective e hInjective
private theorem hardHBOrderSixCoefficient_norm_le (order : Fin 4) :
    ‖hardHBOrderSixCoefficient (order.val+3)‖ ≤ 20 := by
  rw [hardHBOrderSixCoefficient,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    Complex.norm_natCast]
  exact_mod_cast (show Nat.choose 6 (order.val+3) ≤ 20 by
    fin_cases order <;> decide)
private theorem hardHBOrderSixShortWeight_norm_le {order : Fin 4} (y : ℕ)
    (t : HardHBOrderSixShort order) : ‖hardHBOrderSixShortWeight y t‖ ≤ 20 := by
  let f (i : Fin (order.val+3)) : ℂ :=
    if t.1 i ≤ y then (ArithmeticFunction.moebius (t.1 i) : ℂ) else 0
  have hμ (i : Fin (order.val+3)) : ‖f i‖ ≤ 1 := by
    dsimp [f]
    split_ifs with h
    · rcases ArithmeticFunction.moebius_eq_or (t.1 i) with h | h | h <;> simp [h]
    · simp
  have hnonneg : 0 ≤ ∏ i : Fin (order.val+3), ‖f i‖ :=
    prod_nonneg fun _ _ => norm_nonneg _
  have hp : (∏ i : Fin (order.val+3), ‖f i‖) ≤ 1 := by
    simpa using
      (prod_le_prod (s := (univ : Finset (Fin (order.val+3))))
        (f := fun i => ‖f i‖) (g := fun _ => (1 : ℝ))
        (fun _ _ => norm_nonneg _) (fun i _ => hμ i))
  change ‖hardHBOrderSixCoefficient (order.val+3) * ∏ i : Fin (order.val+3), f i‖ ≤ 20
  rw [norm_mul,norm_prod]
  exact (mul_le_mul (hardHBOrderSixCoefficient_norm_le order) hp
    hnonneg (by norm_num)).trans_eq (mul_one (20 : ℝ))
theorem hardHBOrderSixShortCoefficient_norm_le {order : Fin 4}
    (B : HardHBOriginalLogBox Tag (HardHBOrderSixShort order)) (y P : ℕ)
    {m : ℕ} (hm : 0 < m) :
    ‖(B.orderSixShorts y).shortCoefficient P m‖ ≤
      20 * (m.divisors.card : ℝ)^(order.val+3+order.val) := by
  let F := B.shorts.filter (fun t => hardHBOrderSixShortProduct t = m)
  have hCard : (F.card : ℝ) ≤ (m.divisors.card : ℝ)^(order.val+3+order.val) := by
    exact_mod_cast hardHBOrderSixShort_fiber_card_le B.shorts hm
  let g (t : HardHBOrderSixShort order) : ℂ :=
    hardHBOrderSixShortWeight y t * (roughCoprimeWeight P (hardHBOrderSixShortProduct t) : ℂ)
  have hR (n : ℕ) : ‖(roughCoprimeWeight P n : ℂ)‖ ≤ 1 := by
    unfold roughCoprimeWeight
    split_ifs <;> simp
  have hW (t : HardHBOrderSixShort order) : ‖g t‖ ≤ 20 := by
    dsimp only [g]
    rw [norm_mul]
    exact (mul_le_mul (hardHBOrderSixShortWeight_norm_le y t)
      (hR (hardHBOrderSixShortProduct t)) (norm_nonneg _) (by norm_num)).trans_eq
      (mul_one (20 : ℝ))
  change ‖∑ t ∈ F, g t‖ ≤ _
  calc
    _ ≤ ∑ t ∈ F, ‖g t‖ := norm_sum_le _ _
    _ ≤ ∑ _t ∈ F, (20 : ℝ) := sum_le_sum fun t _ => hW t
    _ = 20*(F.card : ℝ) := by simp [nsmul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hCard (by norm_num)
private theorem hardHB_divisors_card_le {m n : ℕ} (hn : n ≠ 0) (hm : m ∣ n) :
    m.divisors.card ≤ n.divisors.card :=
  card_le_card (fun _ ht => Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp ht).1.trans hm,hn⟩)
theorem hardHBOriginalOrderSix_mul_envelope {order : Fin 4}
    (B : HardHBOriginalLogBox Tag (HardHBOrderSixShort order)) (x : ℝ) (y P b : ℕ)
    {C : ℝ} (hC : 0 ≤ C)
    (hMod : ∀ qr ∈ (B.orderSixShorts y).modulusPairs x,
      ‖(B.orderSixShorts y).modulusCoefficient x qr‖ ≤ C*((qr.1*qr.2).divisors.card : ℝ)^b)
    (qr : ℕ × ℕ) (hqr : qr ∈ (B.orderSixShorts y).modulusPairs x)
    {m n : ℕ} (hm : 0 < m) (hn : n ≠ 0) (hdiv : m ∣ n) :
    ‖(B.orderSixShorts y).modulusCoefficient x qr‖ *
      ‖(B.orderSixShorts y).shortCoefficient P m‖ ≤
      (20*C) * (n.divisors.card : ℝ)^(order.val+3+order.val) *
        ((qr.1*qr.2).divisors.card : ℝ)^b := by
  have hD : (m.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast hardHB_divisors_card_le hn hdiv
  have hShort := (hardHBOrderSixShortCoefficient_norm_le B y P hm).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hD _) (by norm_num))
  calc
    _ ≤ (C*((qr.1*qr.2).divisors.card : ℝ)^b) *
        (20*(n.divisors.card : ℝ)^(order.val+3+order.val)) :=
      mul_le_mul (hMod qr hqr) hShort (norm_nonneg _) (by positivity)
    _ = _ := by ring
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
theorem hardHBPrimeShortCut_iff {x κ : ℝ} (hx : 0 ≤ x) {m : ℕ} :
    m ∈ Icc 1 ⌊x^κ⌋₊ ↔ 0 < m ∧ (m : ℝ) ≤ x^κ := by
  constructor
  · intro h
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    exact ⟨hl,(Nat.cast_le.mpr hu).trans (Nat.floor_le (Real.rpow_nonneg hx κ))⟩
  · rintro ⟨hl,hu⟩
    exact mem_Icc.mpr ⟨hl,Nat.le_floor hu⟩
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
theorem hardHBSiftedMarkGate_eq_hardShell {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y)
    (n q : ℕ) :
    n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊ ∧ hardHBSiftedMarkGate n q ↔ originalTypeIIIHardShell x Y n q := by
  rw [hardHBPrime_mem_shell_floor_iff hx hY]
  simp [hardHBSiftedMarkGate,originalTypeIIIHardShell,and_assoc]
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
private def hardHBOrderedFunctions (y : ℕ) (j : Fin 6) : List (ArithmeticFunction ℝ) :=
  List.replicate (j.val+1) (moebiusHead y) ++
    List.replicate j.val (ζ : ArithmeticFunction ℝ) ++ [ArithmeticFunction.log]
private def hardHBOrderedSign (j : Fin 6) : ℝ :=
  (![6,-15,20,-15,6,-1] : Fin 6 → ℝ) j
private def hardHBOrderedCoeff (y : ℕ) (j : Fin 6) (a : List ℕ) : ℝ :=
  hardHBOrderedSign j * hardHBOrderedValue (hardHBOrderedFunctions y j) a
private def hardHBOrderedOrderSupport (n : ℕ) (j : Fin 6) : Finset (List ℕ) :=
  hardHBOrderedFactors (2*(j.val+1)) n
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
private def hardHBTypeIIIHasLongLog (D : HardHBTriageCuts) (l : List ℕ) : Prop :=
  l.length-1 ∈ hardHBLongIndices D l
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
theorem hardHBSiftedPrefixTypeIIISum_split_log {Tag Short : Type*} (x Y a κ : ℝ)
    (B : HardHBOriginalLogBox Tag Short) :
    hardHBSiftedPrefixTypeIIISum x Y a κ B =
      hardHBSiftedPrefixPiece x Y B (fun n j l =>
        hardHBThreeLongTypeIII (hardHBTriageCuts x a κ n) j l ∧
          hardHBTypeIIIHasLongLog (hardHBTriageCuts x a κ n) l) +
      hardHBSiftedPrefixPiece x Y B (fun n j l =>
        hardHBThreeLongTypeIII (hardHBTriageCuts x a κ n) j l ∧
          ¬hardHBTypeIIIHasLongLog (hardHBTriageCuts x a κ n) l) := by
  simp only [hardHBSiftedPrefixTypeIIISum,hardHBSiftedPrefixPiece,← sum_add_distrib,sum_filter]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro l hl
  by_cases h : hardHBThreeLongTypeIII (hardHBTriageCuts x a κ n) j l
  · by_cases hlog : hardHBTypeIIIHasLongLog (hardHBTriageCuts x a κ n) l <;> simp [h,hlog]
  · simp [h]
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
theorem hardHBThreeLongFree_order_ge_three (D : HardHBTriageCuts) {n : ℕ} {j : Fin 6}
    {l : List ℕ} (hl : l ∈ hardHBOrderedOrderSupport n j) (h : hardHBThreeLongFree D j l) :
    3 ≤ j.val+1 := by
  have hlen : l.length = 2*(j.val+1) := (mem_hardHBOrderedFactors_iff.mp hl).2.1
  have hs : hardHBLongIndices D l ⊆ Ico (j.val+1) (2*(j.val+1)) := by
    intro i hi
    refine mem_Ico.mpr ⟨h.2 i hi,?_⟩
    exact hlen ▸ (mem_range.mp (mem_filter.mp hi).1)
  have hle := card_le_card hs
  rw [h.1,Nat.card_Ico] at hle
  omega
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
theorem hardHBOrderedValue_append
    (F G : List (ArithmeticFunction ℝ)) (a b : List ℕ) (h : F.length = a.length) :
    hardHBOrderedValue (F ++ G) (a ++ b) =
      hardHBOrderedValue F a * hardHBOrderedValue G b := by
  induction F generalizing a with
  | nil =>
      cases a with
      | nil => simp [hardHBOrderedValue]
      | cons n a => simp at h
  | cons f F ih =>
      cases a with
      | nil => simp at h
      | cons n a =>
          have hl : F.length = a.length := by simpa using h
          change f n * hardHBOrderedValue (F ++ G) (a ++ b) =
            (f n * hardHBOrderedValue F a) * hardHBOrderedValue G b
          rw [ih a hl,mul_assoc]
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
private def hardHBOrderSixShortLogWeight {o : Fin 4} (y : ℕ) (i : Fin o.val)
    (s : HardHBOrderSixShort o) : ℂ :=
  hardHBOrderSixShortWeight y s * (Real.log (s.2 i : ℝ) : ℂ)
private def HardHBOriginalLogBox.orderSixShortLog {o : Fin 4}
    (B : HardHBOriginalLogBox Tag (HardHBOrderSixShort o)) (y : ℕ) (i : Fin o.val) :
    HardHBOriginalLogBox Tag (HardHBOrderSixShort o) :=
  { B.orderSixShorts y with shortWeight := hardHBOrderSixShortLogWeight y i }
theorem hardHBOrderSixShortLog_dvd {o : Fin 4}
    (s : HardHBOrderSixShort o) (i : Fin o.val) :
    s.2 i ∣ hardHBOrderSixShortProduct s := by
  have h : s.2 i ∣ ∏ j : Fin o.val, s.2 j := dvd_prod_of_mem s.2 (mem_univ i)
  exact h.trans (dvd_mul_left _ _)
theorem hardHBOrderSixShortLog_norm_le {x κ : ℝ} (hx : 1 ≤ x) (hκ : κ ≤ 1)
    {o : Fin 4} (s : HardHBOrderSixShort o) (i : Fin o.val)
    (hm : 0 < hardHBOrderSixShortProduct s) (hmx : (hardHBOrderSixShortProduct s : ℝ) ≤ x^κ) :
    ‖(Real.log (s.2 i : ℝ) : ℂ)‖ ≤ Real.log x := by
  have hi := hardHBOrderSixShortLog_dvd s i
  have hpos : (0 : ℝ) < s.2 i := by exact_mod_cast Nat.pos_of_dvd_of_pos hi hm
  have hone : (1 : ℝ) ≤ s.2 i := by exact_mod_cast Nat.succ_le_iff.mpr (Nat.pos_of_dvd_of_pos hi hm)
  have hix : (s.2 i : ℝ) ≤ x := calc
    _ ≤ (hardHBOrderSixShortProduct s : ℝ) := by exact_mod_cast Nat.le_of_dvd hm hi
    _ ≤ x^κ := hmx
    _ ≤ x^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hκ
    _ = x := Real.rpow_one x
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hone)]
  exact Real.log_le_log hpos hix
private theorem hardHBShortLog_baseWeight_norm_le {o : Fin 4}
    (y : ℕ) (s : HardHBOrderSixShort o) :
    ‖hardHBOrderSixShortWeight y s‖ ≤ 20 := by
  let f (j : Fin (o.val+3)) : ℂ :=
    if s.1 j ≤ y then (ArithmeticFunction.moebius (s.1 j) : ℂ) else 0
  have hμ (j : Fin (o.val+3)) : ‖f j‖ ≤ 1 := by
    dsimp [f]
    split_ifs
    · rcases ArithmeticFunction.moebius_eq_or (s.1 j) with h | h | h <;> simp [h]
    · simp
  have hprod : (∏ j : Fin (o.val+3), ‖f j‖) ≤ 1 := by
    simpa using (prod_le_prod (s := univ) (f := fun j => ‖f j‖) (g := fun _ => (1 : ℝ))
      (fun _ _ => norm_nonneg _) (fun j _ => hμ j))
  have hbin : ‖hardHBOrderSixCoefficient (o.val+3)‖ ≤ 20 := by
    rw [hardHBOrderSixCoefficient,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
      Complex.norm_natCast]
    exact_mod_cast (show Nat.choose 6 (o.val+3) ≤ 20 by fin_cases o <;> decide)
  change ‖hardHBOrderSixCoefficient (o.val+3) * ∏ j : Fin (o.val+3), f j‖ ≤ 20
  rw [norm_mul,norm_prod]
  simpa using (mul_le_mul hbin hprod (prod_nonneg (fun _ _ => norm_nonneg _))
    (show (0 : ℝ) ≤ 20 by norm_num))
theorem hardHBOrderSixShortLogCoefficient_norm_le
    {x κ : ℝ} (hx : 1 ≤ x) (hκ : κ ≤ 1) {o : Fin 4}
    (B : HardHBOriginalLogBox Tag (HardHBOrderSixShort o)) (y P : ℕ) (i : Fin o.val)
    {m : ℕ} (hm : 0 < m) (hmx : (m : ℝ) ≤ x^κ) :
    ‖(B.orderSixShortLog y i).shortCoefficient P m‖ ≤
      (20*Real.log x) * (m.divisors.card : ℝ)^(o.val+3+o.val) := by
  let F := B.shorts.filter (fun s => hardHBOrderSixShortProduct s = m)
  let g (s : HardHBOrderSixShort o) :=
    hardHBOrderSixShortLogWeight y i s * (roughCoprimeWeight P (hardHBOrderSixShortProduct s) : ℂ)
  have hCard : (F.card : ℝ) ≤ (m.divisors.card : ℝ)^(o.val+3+o.val) := by
    exact_mod_cast hardHBOrderSixShort_fiber_card_le B.shorts hm
  have hR (n : ℕ) : ‖(roughCoprimeWeight P n : ℂ)‖ ≤ 1 := by
    unfold roughCoprimeWeight
    split_ifs <;> simp
  have hW (s : HardHBOrderSixShort o) (hs : s ∈ F) : ‖g s‖ ≤ 20*Real.log x := by
    have he : hardHBOrderSixShortProduct s = m := (mem_filter.mp hs).2
    have hsm : 0 < hardHBOrderSixShortProduct s := by rwa [he]
    have hsx : (hardHBOrderSixShortProduct s : ℝ) ≤ x^κ := by rwa [he]
    have hlog := hardHBOrderSixShortLog_norm_le hx hκ s i hsm hsx
    have hw : ‖hardHBOrderSixShortLogWeight y i s‖ ≤ 20*Real.log x := by
      rw [hardHBOrderSixShortLogWeight,norm_mul]
      exact mul_le_mul (hardHBShortLog_baseWeight_norm_le y s) hlog (norm_nonneg _) (by norm_num)
    dsimp only [g]
    rw [norm_mul]
    simpa using mul_le_mul hw (hR _) (norm_nonneg _)
      (mul_nonneg (by norm_num) (Real.log_nonneg hx))
  change ‖∑ s ∈ F, g s‖ ≤ _
  calc
    _ ≤ ∑ s ∈ F, ‖g s‖ := norm_sum_le _ _
    _ ≤ ∑ _s ∈ F, 20*Real.log x := sum_le_sum hW
    _ = (20*Real.log x)*(F.card : ℝ) := by simp [nsmul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hCard (mul_nonneg (by norm_num) (Real.log_nonneg hx))
theorem hardHBOrderSixShortLog_mul_envelope
    {x κ C : ℝ} (hx : 1 ≤ x) (hκ : κ ≤ 1) (hC : 0 ≤ C) {o : Fin 4}
    (B : HardHBOriginalLogBox Tag (HardHBOrderSixShort o)) (y P b : ℕ) (i : Fin o.val)
    (qr : ℕ × ℕ) (hMod : ‖B.modulusCoefficient x qr‖ ≤ C*((qr.1*qr.2).divisors.card : ℝ)^b)
    {m n : ℕ} (hm : 0 < m) (hmx : (m : ℝ) ≤ x^κ) (hn : n ≠ 0) (hmn : m ∣ n) :
    ‖B.modulusCoefficient x qr‖ * ‖(B.orderSixShortLog y i).shortCoefficient P m‖ ≤
      ((20*C)*Real.log x)*(n.divisors.card : ℝ)^(o.val+3+o.val)*
        ((qr.1*qr.2).divisors.card : ℝ)^b := by
  have hNat : m.divisors.card ≤ n.divisors.card :=
    card_le_card (fun _ hu => Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hu).1.trans hmn,hn⟩)
  have hD : (m.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast hNat
  have hα := (hardHBOrderSixShortLogCoefficient_norm_le hx hκ B y P i hm hmx).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hD _)
      (mul_nonneg (by norm_num) (Real.log_nonneg hx)))
  calc
    _ ≤ (C*((qr.1*qr.2).divisors.card : ℝ)^b) *
        ((20*Real.log x)*(n.divisors.card : ℝ)^(o.val+3+o.val)) :=
      mul_le_mul hMod hα (norm_nonneg _) (by positivity)
    _ = _ := by ring
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBPlacedLong -/
section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped Classical BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace H1Tail.TypeIII
private def hardHBPlacedLongOrder (o : Fin 4) : Fin 6 :=
  ⟨o.val+2,by have := o.isLt; omega⟩
theorem hardHBOrderedValue_replicate
    (f : ArithmeticFunction ℝ) (a : List ℕ) :
    hardHBOrderedValue (List.replicate a.length f) a = (a.map (fun n => f n)).prod := by
  induction a with
  | nil => rfl
  | cons n a ih =>
      change f n * hardHBOrderedValue (List.replicate a.length f) a =
        f n * (a.map (fun n => f n)).prod
      rw [ih]
theorem hardHBOrderedValue_zeta (a : List ℕ)
    (h : ∀ n ∈ a, n ≠ 0) :
    hardHBOrderedValue (List.replicate a.length (ζ : ArithmeticFunction ℝ)) a = 1 := by
  rw [hardHBOrderedValue_replicate]
  induction a with
  | nil => rfl
  | cons n a ih =>
      have hn : n ≠ 0 := h n (List.mem_cons_self ..)
      have ha : ∀ v ∈ a, v ≠ 0 := fun v hv => h v (List.mem_cons_of_mem n hv)
      simpa only [List.map_cons,List.prod_cons,ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply_ne hn,Nat.cast_one,one_mul] using ih ha
theorem hardHBPlacedLongSign (o : Fin 4) :
    (hardHBOrderedSign (hardHBPlacedLongOrder o) : ℂ) =
      hardHBOrderSixCoefficient (o.val+3) := by
  fin_cases o <;> norm_num [hardHBOrderedSign,hardHBPlacedLongOrder,hardHBOrderSixCoefficient,Nat.choose]
theorem hardHBOrderedCoeff_eq_shortWeight_mul_log_of_value {y : ℕ} {o : Fin 4}
    (s : HardHBOrderSixShort o) (a : List ℕ) (w : ℕ)
    (ha : hardHBOrderedValue (hardHBOrderedFunctions y (hardHBPlacedLongOrder o)) a =
      (∏ i : Fin (o.val+3), moebiusHead y (s.1 i))*Real.log w) :
    (hardHBOrderedCoeff y (hardHBPlacedLongOrder o) a : ℂ) =
      hardHBOrderSixShortWeight y s * (Real.log (w : ℝ) : ℂ) := by
  have hProd : ((∏ i : Fin (o.val+3), moebiusHead y (s.1 i) : ℝ) : ℂ) =
      ∏ i : Fin (o.val+3), if s.1 i ≤ y then (ArithmeticFunction.moebius (s.1 i) : ℂ) else 0 := by
    calc
      _ = ∏ i : Fin (o.val+3), ((moebiusHead y (s.1 i) : ℝ) : ℂ) :=
        map_prod Complex.ofRealHom _ _
      _ = _ := by
        apply prod_congr rfl
        intro i hi
        rw [moebiusHead,truncateLE_apply]
        by_cases h : s.1 i ≤ y <;> simp [h,ArithmeticFunction.intCoe_apply]
  rw [hardHBOrderedCoeff,ha,Complex.ofReal_mul,hardHBPlacedLongSign,Complex.ofReal_mul,
    hProd,hardHBOrderSixShortWeight,mul_assoc]
end H1Tail.TypeIII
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
private def wuCofactorExponent (σ t : ℝ) : ℝ := (2-4*t)/3-σ
private def wuTailBoxExponent (x : ℝ) (Q : ℕ) : ℝ :=
  min (2/5) (max (1/3) (wuMarkExponent x Q))
theorem wuTailBoxExponent_mem (x : ℝ) (Q : ℕ) :
    1/3 ≤ wuTailBoxExponent x Q ∧ wuTailBoxExponent x Q ≤ 2/5 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
private theorem wu_rpow_log_ratio {x y : ℝ} (hx : 1 < x) (hy : 0 < y) :
    x^(Real.log y/Real.log x) = y := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hx),
    show Real.log x*(Real.log y/Real.log x) = Real.log y by
      field_simp [(Real.log_pos hx).ne'], Real.exp_log hy]
theorem wuTailMark_scale_of_band {x : ℝ} {q : ℕ} (hx : 1 < x)
    (hlo : x ≤ (q : ℝ)^3) (hhi : (q : ℝ)^5 ≤ (2*x)^2) :
    x^(1/3 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*x^(2/5 : ℝ) := by
  have hx₀ : 0 ≤ x := zero_le_one.trans hx.le
  have hq₀ : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  constructor
  · calc
      x^(1/3 : ℝ) ≤ ((q : ℝ)^3)^(1/3 : ℝ) :=
        Real.rpow_le_rpow hx₀ hlo (by norm_num)
      _ = q := by rw [← Real.rpow_natCast_mul hq₀ 3]; norm_num
  · calc
      (q : ℝ) = ((q : ℝ)^5)^(1/5 : ℝ) := by
        rw [← Real.rpow_natCast_mul hq₀ 5]; norm_num
      _ ≤ ((2*x)^2)^(1/5 : ℝ) :=
        Real.rpow_le_rpow (pow_nonneg hq₀ _) hhi (by norm_num)
      _ = (2*x)^(2/5 : ℝ) := by
        rw [← Real.rpow_natCast_mul (mul_nonneg (by norm_num) hx₀) 2]; norm_num
      _ = 2^(2/5 : ℝ)*x^(2/5 : ℝ) := Real.mul_rpow (by norm_num) hx₀
      _ ≤ 2*x^(2/5 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx₀ _)
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (2/5 : ℝ) ≤ 1))
theorem wuTailBoxExponent_mark {x : ℝ} {Q q : ℕ} (hx : 1 < x)
    (hQq : Q < q) (hqQ : q ≤ 2*Q) (hlo : x^(1/3 : ℝ) ≤ (q : ℝ))
    (hhi : (q : ℝ) ≤ 2*x^(2/5 : ℝ)) :
    let t := wuTailBoxExponent x Q
    x^t ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*x^t ∧ t ≤ wuMarkExponent x q ∧
      wuMarkExponent x q ≤ t+Real.log 2/Real.log x := by
  let t := wuTailBoxExponent x Q
  change x^t ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*x^t ∧ t ≤ wuMarkExponent x q ∧
    wuMarkExponent x q ≤ t+Real.log 2/Real.log x
  have hQ : 0 < Q := by omega
  have hq : 0 < q := hQ.trans hQq
  have hXQ : x^(wuMarkExponent x Q) = (Q : ℝ) :=
    wu_rpow_log_ratio hx (Nat.cast_pos.mpr hQ)
  have hXq : x^(wuMarkExponent x q) = (q : ℝ) :=
    wu_rpow_log_ratio hx (Nat.cast_pos.mpr hq)
  have hX2 : x^(Real.log 2/Real.log x) = 2 := wu_rpow_log_ratio hx (by norm_num)
  have hLower : x^t ≤ (q : ℝ) := by
    have h₁ : (1/3 : ℝ) ≤ wuMarkExponent x q := by
      apply (Real.rpow_le_rpow_left_iff hx).mp
      rwa [hXq]
    have h₂ : wuMarkExponent x Q ≤ wuMarkExponent x q := by
      apply (Real.rpow_le_rpow_left_iff hx).mp
      rw [hXQ, hXq]
      exact_mod_cast hQq.le
    rw [← hXq]
    exact Real.rpow_le_rpow_of_exponent_le hx.le
      ((min_le_right _ _).trans (max_le h₁ h₂))
  have hUpper : (q : ℝ) ≤ 2*x^t := by
    by_cases hcap : max (1/3 : ℝ) (wuMarkExponent x Q) ≤ 2/5
    · dsimp only [t, wuTailBoxExponent]
      rw [min_eq_right hcap]
      have hs : (Q : ℝ) ≤ x^(max (1/3 : ℝ) (wuMarkExponent x Q)) := by
        rw [← hXQ]
        exact Real.rpow_le_rpow_of_exponent_le hx.le (le_max_right _ _)
      exact (show (q : ℝ) ≤ 2*(Q : ℝ) by exact_mod_cast hqQ).trans
        (mul_le_mul_of_nonneg_left hs (by norm_num))
    · dsimp only [t, wuTailBoxExponent]
      rwa [min_eq_left (le_of_lt (lt_of_not_ge hcap))]
  refine ⟨hLower, hUpper, ?_, ?_⟩
  · apply (Real.rpow_le_rpow_left_iff hx).mp
    rwa [hXq]
  · apply (Real.rpow_le_rpow_left_iff hx).mp
    rw [hXq, Real.rpow_add (zero_lt_one.trans hx), hX2, mul_comm]
    exact hUpper
theorem wuTailBoxExponent_label {x σ κ : ℝ} {Q q u : ℕ}
    (hx : 1 < x) (hκ : κ ≤ σ) (hQq : Q < q) (hqQ : q ≤ 2*Q)
    (hq₁ : x ≤ (q : ℝ)^3) (hq₂ : (q : ℝ)^5 ≤ (2*x)^2)
    (hu : (u : ℝ) ≤ x^(wuCofactorExponent σ (wuMarkExponent x q))) :
    let t := wuTailBoxExponent x Q
    x^t/2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*x^t ∧
      ((q*u : ℕ) : ℝ) ≤ x^(t+wuCofactorExponent κ t) := by
  let t := wuTailBoxExponent x Q
  let tq := wuMarkExponent x q
  obtain ⟨hlo, hhi⟩ := wuTailMark_scale_of_band hx hq₁ hq₂
  obtain ⟨hmark₁, hmark₂, hmark₃, _⟩ := wuTailBoxExponent_mark hx hQq hqQ hlo hhi
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hXq : x^tq = (q : ℝ) := wu_rpow_log_ratio hx (Nat.cast_pos.mpr (by omega))
  have hmark' : t ≤ tq := hmark₃
  change x^t/2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*x^t ∧
    ((q*u : ℕ) : ℝ) ≤ x^(t+wuCofactorExponent κ t)
  refine ⟨(half_le_self (Real.rpow_nonneg hx₀.le _)).trans hmark₁, hmark₂, ?_⟩
  calc
    ((q*u : ℕ) : ℝ) = (q : ℝ)*(u : ℝ) := Nat.cast_mul _ _
    _ ≤ (q : ℝ)*x^(wuCofactorExponent σ tq) :=
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg q)
    _ = x^(tq+wuCofactorExponent σ tq) := by rw [← hXq, Real.rpow_add hx₀]
    _ ≤ x^(t+wuCofactorExponent κ t) := by
      apply Real.rpow_le_rpow_of_exponent_le hx.le
      unfold wuCofactorExponent
      linarith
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
theorem hardHBMovingAxisGate_iff_typeIII {x a κ : ℝ} {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hx : 1 ≤ x) (hxn : x ≤ (n : ℝ)) (hn : 1 < n)
    (hA : 1/3 ≤ a) (hA' : a ≤ 2/5) (hκ : κ ≤ 1/5)
    (hl : l ∈ hardHBOrderedOrderSupport n j) (z : HardOriginalAtom)
    (hnz : hardAssemblyAtomProduct z = n) (slot : Fin 3 ↪ ℕ)
    (hSlot : ∀ i, slot i ∈ range l.length ∧ j.val+1 ≤ slot i)
    (hAxes : ∀ i, hardHBFactorAt l (slot i) = hardAssemblyOriginalFreeFactors z i)
    (hShort : hardHBIndexedProduct l (range l.length \ (univ.map slot)) = z.2.1.1)
    (hCut : z.2.1.1 ∈ Icc 1 ⌊x^κ⌋₊) :
    hardHBThreeLongTypeIII (hardHBTriageCuts x a κ n) j l ↔ hardHBMovingAxisGate a z := by
  let D := hardHBTriageCuts x a κ n
  let E := (univ : Finset (Fin 3)).map slot
  let L := hardHBLongIndices D l
  let M := z.2.1.1
  have hEC : E.card = 3 := by simp [E]
  have hm := (hardHBPrimeShortCut_iff (zero_le_one.trans hx)).mp hCut
  have hExtra (i : ℕ) (hi : i ∈ range l.length) (hi' : i ∉ E) :
      hardHBFactorAt l i ≤ D.long := by
    have hDvd : hardHBFactorAt l i ∣ M := by
      change hardHBFactorAt l i ∣ z.2.1.1
      rw [← hShort]
      exact dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨hi,hi'⟩)
    apply Nat.le_floor
    calc
      (hardHBFactorAt l i : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hm.1 hDvd)
      _ ≤ x^κ := hm.2
      _ ≤ x^(1-2*a) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _ ≤ _ := Real.rpow_le_rpow (zero_le_one.trans hx) hxn (by linarith)
  have hLE : L ⊆ E := by
    intro i hi
    by_contra he
    obtain ⟨hi₀,hi'⟩ := mem_filter.mp hi
    exact (not_lt_of_ge (hExtra i hi₀ he)) hi'
  have hLow (i : Fin 3) :
      slot i ∈ L ↔ (n : ℝ)^(1-2*a) < (hardAssemblyOriginalFreeFactors z i : ℝ) := by
    simp only [L,hardHBLongIndices,mem_filter]
    rw [hardHBTriage_long_iff x a κ n, hAxes]
    exact and_iff_right (hSlot i).1
  have hUp (he : L = E) : hardHBShortProduct D l = M := by
    unfold hardHBShortProduct
    change hardHBIndexedProduct l (range l.length \ L) = M
    rw [he]
    exact hShort
  have hEnds : hardHBThreeLongTypeIII D j l ↔
      hardHBThreeLongFree D j l ∧ hardHBShortProduct D l ∈ Icc 1 D.short ∧
        ∀ i ∈ hardHBLongIndices D l, ((hardHBShortProduct D l*hardHBFactorAt l i : ℕ) : ℝ) < (n : ℝ)^a :=
    hardHBThreeLongTypeIII_iff_axis_endpoints (x := x) (κ := κ) hn hl hA hA'
  change hardHBThreeLongTypeIII D j l ↔ hardHBMovingAxisGate a z
  rw [hEnds]
  constructor
  · rintro ⟨hThree,_,hUpper⟩ i
    have he : L = E := eq_of_subset_of_card_le hLE (by rw [hThree.1,hEC])
    have hi : slot i ∈ L := by
      rw [he]
      exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
    have hU := hUpper (slot i) hi
    rw [hUp he,hAxes] at hU
    simpa only [hnz] using And.intro ((hLow i).mp hi) hU
  · intro h
    have hEL : E ⊆ L := by
      intro p hp
      obtain ⟨i,_,rfl⟩ := mem_map.mp hp
      exact (hLow i).mpr (by simpa only [hnz] using (h i).1)
    have he : L = E := Subset.antisymm hLE hEL
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · change L.card = 3
      rw [he,hEC]
    · intro p hp
      obtain ⟨i,_,rfl⟩ := mem_map.mp (hLE hp)
      exact (hSlot i).2
    · rw [hUp he]
      exact hCut
    · intro p hp
      obtain ⟨i,_,rfl⟩ := mem_map.mp (hLE hp)
      rw [hUp he,hAxes]
      simpa only [hnz] using (h i).2
private def hardHBMovingAxisLogWeight (c : ℕ × ℕ → ℂ) (β : ℕ × ℕ × ℕ × ℕ → ℂ)
    (g₀ g₁ g₂ : ℕ → ℂ) (i : Fin 3) (z : HardOriginalAtom) : ℂ :=
  hardOriginalAtomWeight c β g₀ g₁ g₂ z *
    (Real.log (hardAssemblyOriginalFreeFactors z i : ℝ) : ℂ)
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
private def hardHBBoxDomain (x : ℝ) (B : HardHBOriginalLogBox Tag Short) : Finset HardOriginalAtom :=
  hardOriginalDomain (B.modulusPairs x) (B.shortProducts.image (fun m => (m,1,1,1)))
    (Ioc (B.lo 0) (B.hi 0)) (Ioc (B.lo 1) (B.hi 1)) (Ioc (B.lo 2) (B.hi 2))
private def hardHBBoxAtom (x : ℝ) (B : HardHBOriginalLogBox Tag Short) (longLog : Bool)
    (z : HardOriginalAtom) : ℂ :=
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let f (n : ℕ) := (roughCoprimeWeight P n : ℂ)
  let c := B.modulusCoefficient x
  let α (v : ℕ × ℕ × ℕ × ℕ) := B.shortCoefficient P v.1
  if longLog then hardHBMovingAxisLogWeight c α f f f B.logAxis z
  else hardOriginalAtomWeight c α f f f z
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBMovingCofactor -/
/- H1BTypeIIIHardHBWuMovingReturn -/
section
noncomputable section
open Finset Filter
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
private def hardHBWuMovingAtom {k : ℕ} {o : Fin 4} (x : ℝ)
    (B : HardHBOriginalLogBox (HardHBOriginalMarkedSieveTag k) (HardHBOrderSixShort o))
    (slot : Option (Fin o.val)) (atom : HardOriginalAtom) : ℂ :=
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  let f (n : ℕ) := (roughCoprimeWeight P n : ℂ)
  match slot with
  | none => hardHBMovingAxisLogWeight (B.modulusCoefficient x) (fun v => B.shortCoefficient P v.1)
              f f f B.logAxis atom
  | some i => hardOriginalAtomWeight (B.modulusCoefficient x)
                (fun v => (B.orderSixShortLog y i).shortCoefficient P v.1) f f f atom
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBWuOriginalGeometry -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
theorem wuOriginalHBPhysicalAxis_mem {x Y a : ℝ} {n u : ℕ}
    (hx : 1 ≤ x) (ha : a ≤ 2/5) (hY : Y ≤ 2*x)
    (hxn : x < (n : ℝ)) (hnY : (n : ℝ) ≤ Y) (hu : u ∣ n)
    (hLong : (n : ℝ)^(1-2*a) < (u : ℝ)) :
    u ∈ Ioc ⌊x^(1-2*a)⌋₊ ⌊2*x⌋₊ := by
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hn : 0 < n := Nat.cast_pos.mp (hx₀.trans_lt hxn)
  have hl : x^(1-2*a) < (u : ℝ) :=
    (Real.rpow_le_rpow hx₀ hxn.le (by linarith : 0 ≤ 1-2*a)).trans_lt hLong
  have hhi : (u : ℝ) ≤ 2*x := ((Nat.cast_le.mpr (Nat.le_of_dvd hn hu)).trans hnY).trans hY
  exact mem_Ioc.mpr ⟨(Nat.floor_lt (Real.rpow_nonneg hx₀ _)).mpr hl, Nat.le_floor hhi⟩
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBLongSlotCover -/
section
noncomputable section
open Finset Filter ArithmeticFunction BombieriVinogradov.VaughanIdentity
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
private def hardHBOrderZetaSlot (o : Fin 4) : Fin (o.val+2) ↪ ℕ where
  toFun i := o.val+3+i.val
  inj' := by
    intro i j h
    apply Fin.ext
    change o.val+3+i.val = o.val+3+j.val at h
    omega
private def hardHBOrderLongZetaPattern (D : HardHBTriageCuts) (o : Fin 4) (a : List ℕ) :
    Finset (Fin (o.val+2)) :=
  univ.filter (fun i => hardHBOrderZetaSlot o i ∈ hardHBLongIndices D a)
private def hardHBOrderZetaPatterns (o : Fin 4) (s : ℕ) : Finset (Finset (Fin (o.val+2))) :=
  ((univ : Finset (Fin (o.val+2))).powerset).filter (fun L => L.card = s)
theorem hardHBOrderZetaPatterns_card_le (o : Fin 4) (s : ℕ) :
    (hardHBOrderZetaPatterns o s).card ≤ 32 := by
  refine (card_le_card (filter_subset _ _)).trans ?_
  rw [card_powerset,card_univ,Fintype.card_fin]
  have h : o.val+2 ≤ 5 := by have := o.isLt; omega
  exact (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) h).trans_eq (by decide)
theorem hardHBPlacedLongOrder_image_iff (j : Fin 6) :
    j ∈ (univ : Finset (Fin 4)).image hardHBPlacedLongOrder ↔ 3 ≤ j.val+1 := by
  constructor
  · intro hj
    obtain ⟨o,_,rfl⟩ := mem_image.mp hj
    simp only [hardHBPlacedLongOrder]
    omega
  · intro hj
    let o : Fin 4 := ⟨j.val-2,by have := j.isLt; omega⟩
    refine mem_image.mpr ⟨o,mem_univ _,Fin.ext ?_⟩
    simp only [hardHBPlacedLongOrder,o]
    omega
theorem hardHBOrderLongIndices_eq_slots (D : HardHBTriageCuts) {o : Fin 4} {n : ℕ} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n (hardHBPlacedLongOrder o))
    (hThree : hardHBThreeLongFree D (hardHBPlacedLongOrder o) l) :
    hardHBLongIndices D l = (hardHBOrderLongZetaPattern D o l).map (hardHBOrderZetaSlot o) ∪
      (if hardHBTypeIIIHasLongLog D l then {l.length-1} else ∅) := by
  let L := hardHBLongIndices D l
  have hLen : l.length = 2*(o.val+3) := by
    simpa only [hardHBPlacedLongOrder] using (mem_hardHBOrderedFactors_iff.mp hl).2.1
  ext j
  constructor
  · intro hj
    by_cases hlast : j = l.length-1
    · have hLog : hardHBTypeIIIHasLongLog D l := by
        unfold hardHBTypeIIIHasLongLog
        rwa [← hlast]
      exact mem_union.mpr (Or.inr (by rw [if_pos hLog,mem_singleton]; exact hlast))
    · have hlo : o.val+3 ≤ j := hThree.2 j hj
      have hhi : j < l.length := mem_range.mp (mem_filter.mp hj).1
      let i : Fin (o.val+2) := ⟨j-(o.val+3),by omega⟩
      have hi : hardHBOrderZetaSlot o i = j := by
        change o.val+3+(j-(o.val+3)) = j
        omega
      exact mem_union.mpr (Or.inl (mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by rwa [hi]⟩,hi⟩))
  · intro hj
    rcases mem_union.mp hj with hj | hj
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
      exact (mem_filter.mp hi).2
    · split_ifs at hj with h
      · rw [mem_singleton.mp hj]
        exact h
      · simp at hj
private theorem hardHBOrderLongZetaPattern_card_add (D : HardHBTriageCuts)
    {o : Fin 4} {n : ℕ} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n (hardHBPlacedLongOrder o))
    (hThree : hardHBThreeLongFree D (hardHBPlacedLongOrder o) l) :
    (hardHBOrderLongZetaPattern D o l).card + (if hardHBTypeIIIHasLongLog D l then 1 else 0) = 3 := by
  let P := (hardHBOrderLongZetaPattern D o l).map (hardHBOrderZetaSlot o)
  let S := if hardHBTypeIIIHasLongLog D l then ({l.length-1} : Finset ℕ) else ∅
  have hLen : l.length = 2*(o.val+3) := by
    simpa only [hardHBPlacedLongOrder] using (mem_hardHBOrderedFactors_iff.mp hl).2.1
  have hDisj : Disjoint P S := by
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    dsimp only [S] at hj'
    split_ifs at hj' with h
    · have he : o.val+3+i.val = l.length-1 := mem_singleton.mp hj'
      have := i.isLt
      omega
    · simp at hj'
  have hS : S.card = (if hardHBTypeIIIHasLongLog D l then 1 else 0) := by
    dsimp only [S]
    split_ifs <;> simp
  have he := congrArg Finset.card (hardHBOrderLongIndices_eq_slots D hl hThree)
  change (hardHBLongIndices D l).card = (P ∪ S).card at he
  rw [card_union_of_disjoint hDisj,hS,card_map,hThree.1] at he
  exact he.symm
theorem hardHBOrderLongZetaPattern_mem_longLog (D : HardHBTriageCuts)
    {o : Fin 4} {n : ℕ} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n (hardHBPlacedLongOrder o))
    (hThree : hardHBThreeLongFree D (hardHBPlacedLongOrder o) l)
    (hLog : hardHBTypeIIIHasLongLog D l) :
    hardHBOrderLongZetaPattern D o l ∈ hardHBOrderZetaPatterns o 2 := by
  have h := hardHBOrderLongZetaPattern_card_add D hl hThree
  rw [if_pos hLog] at h
  exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),by omega⟩
theorem hardHBOrderLongZetaPattern_mem_shortLog (D : HardHBTriageCuts)
    {o : Fin 4} {n : ℕ} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n (hardHBPlacedLongOrder o))
    (hThree : hardHBThreeLongFree D (hardHBPlacedLongOrder o) l)
    (hLog : ¬hardHBTypeIIIHasLongLog D l) :
    hardHBOrderLongZetaPattern D o l ∈ hardHBOrderZetaPatterns o 3 := by
  have h := hardHBOrderLongZetaPattern_card_add D hl hThree
  rw [if_neg hLog] at h
  exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),by omega⟩
theorem hardHBOrder_sum_longZeta_cover {R : Type*} [AddCommMonoid R]
    (D : HardHBTriageCuts) (o : Fin 4) (s : ℕ) (T : Finset (List ℕ)) (F : List ℕ → R)
    (hT : ∀ l ∈ T, hardHBOrderLongZetaPattern D o l ∈ hardHBOrderZetaPatterns o s) :
    (∑ l ∈ T, F l) = ∑ L ∈ hardHBOrderZetaPatterns o s,
      ∑ l ∈ T.filter (fun l => hardHBOrderLongZetaPattern D o l = L), F l :=
  (sum_fiberwise_of_maps_to hT F).symm
private structure HardHBZetaSlotSplit {m : ℕ} (L : Finset (Fin m)) (r s : ℕ) where
  equiv : Fin r ⊕ Fin s ≃ Fin m
  short_mem : ∀ i : Fin r, equiv (Sum.inl i) ∉ L
  long_mem : ∀ i : Fin s, equiv (Sum.inr i) ∈ L
private def hardHBZetaSlotSplit {m r s : ℕ} (L : Finset (Fin m))
    (hL : L.card = s) (hLen : m = r+s) : HardHBZetaSlotSplit L r s := by
  let C := Equiv.sumCompl (fun i : Fin m => i ∈ L)
  have hCardL : Fintype.card {i : Fin m // i ∈ L} = s := by
    simpa only [Fintype.card_coe] using hL
  have hC := Fintype.card_congr C
  rw [Fintype.card_sum,hCardL,Fintype.card_fin] at hC
  have hCardC : Fintype.card {i : Fin m // i ∉ L} = r := by omega
  let eL : Fin s ≃ {i : Fin m // i ∈ L} := (Fintype.equivFinOfCardEq hCardL).symm
  let eC : Fin r ≃ {i : Fin m // i ∉ L} := (Fintype.equivFinOfCardEq hCardC).symm
  refine ⟨(Equiv.sumCongr eC eL).trans ((Equiv.sumComm _ _).trans C),?_,?_⟩
  · intro i
    exact (eC i).2
  · intro i
    exact (eL i).2
private def HardHBZetaSlotSplit.packEquiv {m r s : ℕ} {L : Finset (Fin m)}
    (E : HardHBZetaSlotSplit L r s) : ((Fin r → ℕ) × (Fin s → ℕ)) ≃ (Fin m → ℕ) where
  toFun a i := Sum.elim a.1 a.2 (E.equiv.symm i)
  invFun f := (fun i => f (E.equiv (Sum.inl i)),fun i => f (E.equiv (Sum.inr i)))
  left_inv := by
    intro a
    apply Prod.ext <;> funext i <;> simp
  right_inv := by
    intro f
    funext i
    change Sum.elim (fun u => f (E.equiv (Sum.inl u))) (fun u => f (E.equiv (Sum.inr u)))
      (E.equiv.symm i) = f i
    have hi := E.equiv.apply_symm_apply i
    cases hs : E.equiv.symm i <;> simpa only [hs,Sum.elim_inl,Sum.elim_inr] using congrArg f hi
theorem HardHBZetaSlotSplit.packEquiv_prod {m r s : ℕ} {L : Finset (Fin m)}
    (E : HardHBZetaSlotSplit L r s) (a : (Fin r → ℕ) × (Fin s → ℕ)) :
    (∏ i : Fin m, E.packEquiv a i) = (∏ i : Fin r, a.1 i)*(∏ i : Fin s, a.2 i) := by
  calc
    _ = ∏ i : Fin r ⊕ Fin s, Sum.elim a.1 a.2 i := by
      apply Fintype.prod_equiv E.equiv.symm
      intro i
      rfl
    _ = _ := Fintype.prod_sumElim _ _
private abbrev HardHBOrderedSlotValues (o : Fin 4) :=
  (Fin (o.val+3) → ℕ) × (Fin (o.val+2) → ℕ) × ℕ
private def hardHBOrderedSlotList {o : Fin 4} (a : HardHBOrderedSlotValues o) : List ℕ :=
  List.ofFn a.1 ++ List.ofFn a.2.1 ++ [a.2.2]
theorem hardHBOrderedSlotList_injective (o : Fin 4) :
    Function.Injective (hardHBOrderedSlotList (o := o)) := by
  intro a b h
  change (List.ofFn a.1 ++ List.ofFn a.2.1) ++ [a.2.2] =
    (List.ofFn b.1 ++ List.ofFn b.2.1) ++ [b.2.2] at h
  obtain ⟨hA,hLast⟩ := List.append_inj h (by simp)
  obtain ⟨hM,hZ⟩ := List.append_inj hA (by simp)
  exact Prod.ext (List.ofFn_injective hM)
    (Prod.ext (List.ofFn_injective hZ) (List.cons.inj hLast).1)
private theorem list_eq_ofFn_of_length {r : ℕ} (l : List ℕ) (h : l.length = r) :
    ∃ f : Fin r → ℕ, l = List.ofFn f := by
  have hList := List.ofFn_congr h l.get
  rw [List.ofFn_get] at hList
  exact ⟨_,hList⟩
theorem hardHBOrderedSlotList_exists (o : Fin 4) {n : ℕ} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n (hardHBPlacedLongOrder o)) :
    ∃ a : HardHBOrderedSlotValues o, hardHBOrderedSlotList a = l := by
  let M := l.take (o.val+3)
  let tail := l.drop (o.val+3)
  let Z := tail.take (o.val+2)
  let last := tail.drop (o.val+2)
  have hLen : l.length = 2*(o.val+3) := by
    simpa only [hardHBPlacedLongOrder] using (mem_hardHBOrderedFactors_iff.mp hl).2.1
  have hM : M.length = o.val+3 := by
    simp only [M,List.length_take,hLen]
    exact min_eq_left (by omega)
  have hTail : tail.length = (o.val+2)+1 := by
    simp only [tail,List.length_drop,hLen]
    omega
  have hZ : Z.length = o.val+2 := by
    simp only [Z,List.length_take,hTail]
    exact min_eq_left (by omega)
  have hLast : last.length = 1 := by simp [last,hTail]
  obtain ⟨mobiusValues,hμ⟩ := list_eq_ofFn_of_length M hM
  obtain ⟨zetaValues,hζ⟩ := list_eq_ofFn_of_length Z hZ
  obtain ⟨w,hw⟩ := List.length_eq_one_iff.mp hLast
  refine ⟨(mobiusValues,zetaValues,w),?_⟩
  calc
    hardHBOrderedSlotList (mobiusValues,zetaValues,w) = M ++ (Z ++ last) := by
      simp [hardHBOrderedSlotList,hμ,hζ,hw,List.append_assoc]
    _ = M ++ tail := by rw [List.take_append_drop (o.val+2) tail]
    _ = l := List.take_append_drop _ _
theorem hardHBOrderedSlotList_prod_split {o : Fin 4} {r s : ℕ} {L : Finset (Fin (o.val+2))}
    (E : HardHBZetaSlotSplit L r s) (mobiusValues : Fin (o.val+3) → ℕ)
    (a : (Fin r → ℕ) × (Fin s → ℕ)) (w : ℕ) :
    (hardHBOrderedSlotList (mobiusValues,E.packEquiv a,w)).prod =
      (∏ i, mobiusValues i)*((∏ i, a.1 i)*(∏ i, a.2 i))*w := by
  simp only [hardHBOrderedSlotList,List.prod_append,List.prod_ofFn,List.prod_cons,List.prod_nil,
    HardHBZetaSlotSplit.packEquiv_prod,mul_one]
theorem hardHBOrderedSlotList_coeff_split {o : Fin 4} (y : ℕ)
    (s : HardHBOrderSixShort o) (ζ_ : Fin (o.val+2) → ℕ) (w : ℕ) (hPos : ∀ i, ζ_ i ≠ 0) :
    (hardHBOrderedCoeff y (hardHBPlacedLongOrder o)
      (hardHBOrderedSlotList (s.1,ζ_,w)) : ℂ) =
      hardHBOrderSixShortWeight y s * (Real.log (w : ℝ) : ℂ) := by
  apply hardHBOrderedCoeff_eq_shortWeight_mul_log_of_value
  let M := List.ofFn s.1
  let Z := List.ofFn ζ_
  have hZ (n : ℕ) (hn : n ∈ Z) : n ≠ 0 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hn
    exact hPos i
  have hF : hardHBOrderedFunctions y (hardHBPlacedLongOrder o) =
      List.replicate M.length (moebiusHead y) ++
        (List.replicate Z.length (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ++ [ArithmeticFunction.log]) := by
    simp [hardHBOrderedFunctions,hardHBPlacedLongOrder,M,Z,List.append_assoc]
  have hA : hardHBOrderedSlotList (s.1,ζ_,w) = M ++ (Z ++ [w]) := by
    simp [M,Z,hardHBOrderedSlotList,List.append_assoc]
  have hM : (M.map (fun n => moebiusHead y n)).prod =
      ∏ j : Fin (o.val+3), moebiusHead y (s.1 j) := by
    change ((List.ofFn s.1).map (fun n => moebiusHead y n)).prod = _
    rw [← List.ofFn_comp' s.1 (fun n => moebiusHead y n),List.prod_ofFn]
  have hLog : hardHBOrderedValue [ArithmeticFunction.log] [w] = Real.log w := by
    change ArithmeticFunction.log w*1 = Real.log w
    rw [mul_one,ArithmeticFunction.log_apply]
  rw [hF,hA,hardHBOrderedValue_append _ _ M _ (by simp),
    hardHBOrderedValue_append _ _ Z _ (by simp),hardHBOrderedValue_replicate,
    hardHBOrderedValue_zeta Z hZ,hM,hLog,one_mul]
@[simp]
theorem hardHBOrderedSlotList_length {o : Fin 4} (a : HardHBOrderedSlotValues o) :
    (hardHBOrderedSlotList a).length = 2*(o.val+3) := by
  simp only [hardHBOrderedSlotList,List.length_append,List.length_ofFn,List.length_cons,List.length_nil]
  omega
theorem hardHBOrderedSlotList_zeta_value {o : Fin 4} (a : HardHBOrderedSlotValues o)
    (i : Fin (o.val+2)) :
    hardHBFactorAt (hardHBOrderedSlotList a) (hardHBOrderZetaSlot o i) = a.2.1 i := by
  have h₀ : (List.ofFn a.1).length ≤ hardHBOrderZetaSlot o i := by
    rw [List.length_ofFn]
    change o.val+3 ≤ o.val+3+i.val
    omega
  have h₁ : i.val < (List.ofFn a.2.1).length := by
    rw [List.length_ofFn]
    exact i.isLt
  have hL : hardHBOrderedSlotList a = List.ofFn a.1 ++ (List.ofFn a.2.1 ++ [a.2.2]) := by
    simp [hardHBOrderedSlotList,List.append_assoc]
  rw [hardHBFactorAt,hL,List.getElem!_eq_getElem?_getD,List.getElem?_append_right h₀]
  have hI : hardHBOrderZetaSlot o i - (List.ofFn a.1).length = i.val := by
    rw [List.length_ofFn]
    change o.val+3+i.val-(o.val+3) = i.val
    omega
  rw [hI,List.getElem?_append_left h₁,List.getElem?_ofFn,dif_pos i.isLt] <;> rfl
theorem hardHBOrderedSlotList_log_value {o : Fin 4} (a : HardHBOrderedSlotValues o) :
    hardHBFactorAt (hardHBOrderedSlotList a) ((hardHBOrderedSlotList a).length-1) = a.2.2 := by
  let U := List.ofFn a.1 ++ List.ofFn a.2.1
  have hU : (hardHBOrderedSlotList a).length-1 = U.length := by
    simp only [hardHBOrderedSlotList,U,List.length_append,List.length_cons,List.length_nil] <;> omega
  unfold hardHBFactorAt
  rw [hU,List.getElem!_eq_getElem?_getD]
  change ((U ++ [a.2.2])[U.length]?).getD 0 = a.2.2
  rw [List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl
theorem hardHBOrderedSlot_shortComplement_of_product
    {l : List ℕ} {z : HardOriginalAtom} (slot : Fin 3 ↪ ℕ)
    (hSlot : ∀ i, slot i ∈ range l.length)
    (hRead : ∀ i, hardHBFactorAt l (slot i) = hardAssemblyOriginalFreeFactors z i)
    (hProd : l.prod = hardAssemblyAtomProduct z) (hPos : 0 < hardAssemblyAtomProduct z) :
    hardHBIndexedProduct l (range l.length \ (univ.map slot)) = z.2.1.1 := by
  let E := (univ : Finset (Fin 3)).map slot
  let U := hardAssemblyOriginalFreeFactors z
  have hE : E ⊆ range l.length := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    exact hSlot i
  have hPr : hardHBIndexedProduct l E = U 0*U 1*U 2 := by
    change (∏ i ∈ (univ : Finset (Fin 3)).map slot, hardHBFactorAt l i) = _
    simp only [prod_map,Function.comp_apply,hRead,Fin.prod_univ_three] <;> rfl
  have h := (prod_sdiff (f := hardHBFactorAt l) hE).trans (hardHBIndexedProduct_range l)
  change hardHBIndexedProduct l (range l.length \ E)*hardHBIndexedProduct l E = l.prod at h
  rw [hPr,hProd,hardHBMovingAxis_atomProduct] at h
  have hU : U 0*U 1*U 2 ≠ 0 := by
    intro hz
    apply hPos.ne'
    rw [hardHBMovingAxis_atomProduct,show
      hardAssemblyOriginalFreeFactors z 0*hardAssemblyOriginalFreeFactors z 1*
        hardAssemblyOriginalFreeFactors z 2 = 0 from hz,mul_zero]
  exact mul_right_cancel₀ hU h
private def hardHBLongLogSlotEmbedding {o : Fin 4} {L : Finset (Fin (o.val+2))}
    (E : HardHBZetaSlotSplit L o.val 2) : Fin 3 ↪ ℕ := by
  let d₀ := hardHBOrderZetaSlot o (E.equiv (Sum.inr 0))
  let d₁ := hardHBOrderZetaSlot o (E.equiv (Sum.inr 1))
  let d₂ := 2*(o.val+3)-1
  have h₀₁ : d₀ ≠ d₁ := by
    intro he
    have h := Sum.inr.inj (E.equiv.injective ((hardHBOrderZetaSlot o).injective he))
    norm_num at h
  have h₀₂ : d₀ ≠ d₂ := by
    have h := (E.equiv (Sum.inr (0 : Fin 2))).isLt
    change o.val+3+(E.equiv (Sum.inr (0 : Fin 2))).val ≠ 2*(o.val+3)-1
    omega
  have h₁₂ : d₁ ≠ d₂ := by
    have h := (E.equiv (Sum.inr (1 : Fin 2))).isLt
    change o.val+3+(E.equiv (Sum.inr (1 : Fin 2))).val ≠ 2*(o.val+3)-1
    omega
  refine ⟨![d₀,d₁,d₂],?_⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [h₀₁,h₀₂,h₁₂,Ne.symm h₀₁,Ne.symm h₀₂,Ne.symm h₁₂] at h ⊢
private def hardHBShortLogSlotEmbedding {p : Fin 3} {L : Finset (Fin (p.succ.val+2))}
    (E : HardHBZetaSlotSplit L p.val 3) : Fin 3 ↪ ℕ where
  toFun i := hardHBOrderZetaSlot p.succ (E.equiv (Sum.inr i))
  inj' := by
    intro i j he
    exact Sum.inr.inj (E.equiv.injective ((hardHBOrderZetaSlot p.succ).injective he))
theorem HardHBZetaSlotSplit.mem_iff_exists_long {m r s : ℕ} {L : Finset (Fin m)}
    (E : HardHBZetaSlotSplit L r s) (j : Fin m) :
    j ∈ L ↔ ∃ i : Fin s, E.equiv (Sum.inr i) = j := by
  constructor
  · intro hj
    cases hs : E.equiv.symm j with
    | inl i =>
        have he : E.equiv (Sum.inl i) = j := by rw [← hs,Equiv.apply_symm_apply]
        exact ((E.short_mem i) (he.symm ▸ hj)).elim
    | inr i =>
        exact ⟨i,by rw [← hs,Equiv.apply_symm_apply]⟩
  · rintro ⟨i,rfl⟩
    exact E.long_mem i
@[simp]
theorem HardHBZetaSlotSplit.packEquiv_inr {m r s : ℕ} {L : Finset (Fin m)}
    (E : HardHBZetaSlotSplit L r s) (a : (Fin r → ℕ) × (Fin s → ℕ)) (i : Fin s) :
    E.packEquiv a (E.equiv (Sum.inr i)) = a.2 i := by
  change Sum.elim a.1 a.2 (E.equiv.symm (E.equiv (Sum.inr i))) = a.2 i
  rw [Equiv.symm_apply_apply]
  rfl
private def hardHBLongLogCandidate {o : Fin 4} {L : Finset (Fin (o.val+2))}
    (E : HardHBZetaSlotSplit L o.val 2) (s : HardHBOrderSixShort o) (u : Fin 3 → ℕ) : List ℕ :=
  hardHBOrderedSlotList (s.1,E.packEquiv (s.2,![u 0,u 1]),u 2)
private def hardHBShortLogCandidate {p : Fin 3} {L : Finset (Fin (p.succ.val+2))}
    (E : HardHBZetaSlotSplit L p.val 3) (s : HardHBOrderSixShort p.succ)
    (i : Fin (p.val+1)) (u : Fin 3 → ℕ) : List ℕ :=
  hardHBOrderedSlotList (s.1,E.packEquiv (fun j : Fin p.val => s.2 (i.succAbove j),u),s.2 i)
theorem hardHBLongLogCandidate_prod {o : Fin 4} {L : Finset (Fin (o.val+2))}
    (E : HardHBZetaSlotSplit L o.val 2) (s : HardHBOrderSixShort o) (u : Fin 3 → ℕ) :
    (hardHBLongLogCandidate E s u).prod = hardHBOrderSixShortProduct s*(u 0*u 1*u 2) := by
  unfold hardHBLongLogCandidate hardHBOrderSixShortProduct
  rw [hardHBOrderedSlotList_prod_split,Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  ac_rfl
theorem hardHBShortLogCandidate_prod {p : Fin 3} {L : Finset (Fin (p.succ.val+2))}
    (E : HardHBZetaSlotSplit L p.val 3) (s : HardHBOrderSixShort p.succ)
    (i : Fin (p.val+1)) (u : Fin 3 → ℕ) :
    (hardHBShortLogCandidate E s i u).prod = hardHBOrderSixShortProduct s*(u 0*u 1*u 2) := by
  have hS : (∏ j : Fin (p.val+1), s.2 j) =
      s.2 i * ∏ j : Fin p.val, s.2 (i.succAbove j) :=
    Fin.prod_univ_succAbove (fun j : Fin (p.val+1) => s.2 j) i
  change (hardHBShortLogCandidate E s i u).prod =
    ((∏ j : Fin (p.val+1+3), s.1 j)*(∏ j : Fin (p.val+1), s.2 j))*(u 0*u 1*u 2)
  rw [hS,hardHBShortLogCandidate,hardHBOrderedSlotList_prod_split]
  rw [Fin.prod_univ_three]
  ac_rfl
private theorem hardHBLongLogCandidate_read {o : Fin 4} {L : Finset (Fin (o.val+2))}
    (E : HardHBZetaSlotSplit L o.val 2) (s : HardHBOrderSixShort o) (u : Fin 3 → ℕ)
    (i : Fin 3) :
    hardHBFactorAt (hardHBLongLogCandidate E s u) (hardHBLongLogSlotEmbedding E i) = u i := by
  fin_cases i
  · change hardHBFactorAt (hardHBLongLogCandidate E s u)
      (hardHBOrderZetaSlot o (E.equiv (Sum.inr (0 : Fin 2)))) = u 0
    rw [hardHBLongLogCandidate,hardHBOrderedSlotList_zeta_value]
    change E.packEquiv (s.2,![u 0,u 1]) (E.equiv (Sum.inr 0)) = u 0
    exact HardHBZetaSlotSplit.packEquiv_inr E (s.2,![u 0,u 1]) 0
  · change hardHBFactorAt (hardHBLongLogCandidate E s u)
      (hardHBOrderZetaSlot o (E.equiv (Sum.inr (1 : Fin 2)))) = u 1
    rw [hardHBLongLogCandidate,hardHBOrderedSlotList_zeta_value]
    change E.packEquiv (s.2,![u 0,u 1]) (E.equiv (Sum.inr 1)) = u 1
    exact HardHBZetaSlotSplit.packEquiv_inr E (s.2,![u 0,u 1]) 1
  · change hardHBFactorAt (hardHBLongLogCandidate E s u) (2*(o.val+3)-1) = u 2
    have hl : (hardHBLongLogCandidate E s u).length = 2*(o.val+3) := hardHBOrderedSlotList_length _
    rw [← hl]
    exact hardHBOrderedSlotList_log_value _
private theorem hardHBShortLogCandidate_read {p : Fin 3} {L : Finset (Fin (p.succ.val+2))}
    (E : HardHBZetaSlotSplit L p.val 3) (s : HardHBOrderSixShort p.succ) (i : Fin (p.val+1))
    (u : Fin 3 → ℕ) (j : Fin 3) :
    hardHBFactorAt (hardHBShortLogCandidate E s i u) (hardHBShortLogSlotEmbedding E j) = u j := by
  change hardHBFactorAt (hardHBShortLogCandidate E s i u)
    (hardHBOrderZetaSlot p.succ (E.equiv (Sum.inr j))) = u j
  rw [hardHBShortLogCandidate,hardHBOrderedSlotList_zeta_value]
  change E.packEquiv (fun k : Fin p.val => s.2 (i.succAbove k),u) (E.equiv (Sum.inr j)) = u j
  exact HardHBZetaSlotSplit.packEquiv_inr E _ j
theorem hardHBLongLogCandidate_typeIII_iff {o : Fin 4} {L : Finset (Fin (o.val+2))}
    (E : HardHBZetaSlotSplit L o.val 2) (s : HardHBOrderSixShort o) (z : HardOriginalAtom)
    {x a κ : ℝ} (hx : 1 ≤ x) (hxn : x ≤ (hardAssemblyAtomProduct z : ℝ))
    (hn : 1 < hardAssemblyAtomProduct z) (ha : 1/3 ≤ a) (ha' : a ≤ 2/5) (hκ : κ ≤ 1/5)
    (hm : hardHBOrderSixShortProduct s = z.2.1.1) (hCut : z.2.1.1 ∈ Icc 1 ⌊x^κ⌋₊) :
    let n := hardAssemblyAtomProduct z
    let l := hardHBLongLogCandidate E s (hardAssemblyOriginalFreeFactors z)
    hardHBThreeLongTypeIII (hardHBTriageCuts x a κ n) (hardHBPlacedLongOrder o) l ↔
      hardHBMovingAxisGate a z := by
  let n := hardAssemblyAtomProduct z
  let u := hardAssemblyOriginalFreeFactors z
  let l := hardHBLongLogCandidate E s u
  let slot := hardHBLongLogSlotEmbedding E
  have hLength : l.length = 2*(o.val+3) := hardHBOrderedSlotList_length _
  have hProd : l.prod = n := by
    rw [hardHBLongLogCandidate_prod,hm]
    exact (hardHBMovingAxis_atomProduct z).symm
  have hl : l ∈ hardHBOrderedOrderSupport n (hardHBPlacedLongOrder o) :=
    mem_hardHBOrderedFactors_iff.mpr ⟨(zero_lt_one.trans hn).ne',hLength,hProd⟩
  have hSlot (i : Fin 3) : slot i ∈ range l.length ∧ (hardHBPlacedLongOrder o).val+1 ≤ slot i := by
    fin_cases i
    · have h := (E.equiv (Sum.inr (0 : Fin 2))).isLt
      change o.val+3+(E.equiv (Sum.inr (0 : Fin 2))).val ∈ range l.length ∧
        o.val+3 ≤ o.val+3+(E.equiv (Sum.inr (0 : Fin 2))).val
      rw [mem_range,hLength]
      omega
    · have h := (E.equiv (Sum.inr (1 : Fin 2))).isLt
      change o.val+3+(E.equiv (Sum.inr (1 : Fin 2))).val ∈ range l.length ∧
        o.val+3 ≤ o.val+3+(E.equiv (Sum.inr (1 : Fin 2))).val
      rw [mem_range,hLength]
      omega
    · change 2*(o.val+3)-1 ∈ range l.length ∧ o.val+3 ≤ 2*(o.val+3)-1
      rw [mem_range,hLength]
      omega
  have hRead := hardHBLongLogCandidate_read E s u
  have hS := hardHBOrderedSlot_shortComplement_of_product slot (fun i => (hSlot i).1)
    hRead hProd (zero_lt_one.trans hn)
  exact hardHBMovingAxisGate_iff_typeIII hx hxn hn ha ha' hκ hl z rfl slot hSlot hRead hS hCut
theorem hardHBShortLogCandidate_typeIII_iff {p : Fin 3} {L : Finset (Fin (p.succ.val+2))}
    (E : HardHBZetaSlotSplit L p.val 3) (s : HardHBOrderSixShort p.succ) (i : Fin (p.val+1))
    (z : HardOriginalAtom) {x a κ : ℝ} (hx : 1 ≤ x) (hxn : x ≤ (hardAssemblyAtomProduct z : ℝ))
    (hn : 1 < hardAssemblyAtomProduct z) (ha : 1/3 ≤ a) (ha' : a ≤ 2/5) (hκ : κ ≤ 1/5)
    (hm : hardHBOrderSixShortProduct s = z.2.1.1) (hCut : z.2.1.1 ∈ Icc 1 ⌊x^κ⌋₊) :
    let n := hardAssemblyAtomProduct z
    let l := hardHBShortLogCandidate E s i (hardAssemblyOriginalFreeFactors z)
    hardHBThreeLongTypeIII (hardHBTriageCuts x a κ n) (hardHBPlacedLongOrder p.succ) l ↔
      hardHBMovingAxisGate a z := by
  let n := hardAssemblyAtomProduct z
  let u := hardAssemblyOriginalFreeFactors z
  let l := hardHBShortLogCandidate E s i u
  let slot := hardHBShortLogSlotEmbedding E
  have hLength : l.length = 2*(p.succ.val+3) := hardHBOrderedSlotList_length _
  have hProd : l.prod = n := by
    rw [hardHBShortLogCandidate_prod,hm]
    exact (hardHBMovingAxis_atomProduct z).symm
  have hl : l ∈ hardHBOrderedOrderSupport n (hardHBPlacedLongOrder p.succ) :=
    mem_hardHBOrderedFactors_iff.mpr ⟨(zero_lt_one.trans hn).ne',hLength,hProd⟩
  have hSlot (j : Fin 3) :
      slot j ∈ range l.length ∧ (hardHBPlacedLongOrder p.succ).val+1 ≤ slot j := by
    have h := (E.equiv (Sum.inr j)).isLt
    change p.succ.val+3+(E.equiv (Sum.inr j)).val ∈ range l.length ∧
      p.succ.val+3 ≤ p.succ.val+3+(E.equiv (Sum.inr j)).val
    rw [mem_range,hLength]
    omega
  have hRead := hardHBShortLogCandidate_read E s i u
  have hS := hardHBOrderedSlot_shortComplement_of_product slot (fun j => (hSlot j).1)
    hRead hProd (zero_lt_one.trans hn)
  exact hardHBMovingAxisGate_iff_typeIII hx hxn hn ha ha' hκ hl z rfl slot hSlot hRead hS hCut
theorem hardHBLongLogCandidate_coeff {o : Fin 4} {L : Finset (Fin (o.val+2))}
    (E : HardHBZetaSlotSplit L o.val 2) (y : ℕ) (s : HardHBOrderSixShort o) (u : Fin 3 → ℕ)
    (hs : ∀ i, s.2 i ≠ 0) (hu : ∀ i, u i ≠ 0) :
    (hardHBOrderedCoeff y (hardHBPlacedLongOrder o) (hardHBLongLogCandidate E s u) : ℂ) =
      hardHBOrderSixShortWeight y s * (Real.log (u 2 : ℝ) : ℂ) := by
  apply hardHBOrderedSlotList_coeff_split
  intro j
  change Sum.elim s.2 (![u 0,u 1] : Fin 2 → ℕ) (E.equiv.symm j) ≠ 0
  cases E.equiv.symm j with
  | inl i => exact hs i
  | inr i => fin_cases i <;> simp [hu]
theorem hardHBShortLogCandidate_coeff {p : Fin 3} {L : Finset (Fin (p.succ.val+2))}
    (E : HardHBZetaSlotSplit L p.val 3) (y : ℕ) (s : HardHBOrderSixShort p.succ)
    (i : Fin (p.val+1)) (u : Fin 3 → ℕ) (hs : ∀ j, s.2 j ≠ 0) (hu : ∀ j, u j ≠ 0) :
    (hardHBOrderedCoeff y (hardHBPlacedLongOrder p.succ) (hardHBShortLogCandidate E s i u) : ℂ) =
      hardHBOrderSixShortLogWeight y i s := by
  unfold hardHBOrderSixShortLogWeight
  apply hardHBOrderedSlotList_coeff_split
  intro j
  change Sum.elim (fun l : Fin p.val => s.2 (i.succAbove l)) u (E.equiv.symm j) ≠ 0
  cases E.equiv.symm j with
  | inl l => exact hs (i.succAbove l)
  | inr l => exact hu l
private inductive HardHBOrderLogPattern : Fin 4 → Type
  | long {o : Fin 4} {L : Finset (Fin (o.val+2))} (E : HardHBZetaSlotSplit L o.val 2) :
      HardHBOrderLogPattern o
  | short {p : Fin 3} {L : Finset (Fin (p.succ.val+2))} (E : HardHBZetaSlotSplit L p.val 3)
      (i : Fin (p.val+1)) : HardHBOrderLogPattern p.succ
private def HardHBOrderLogPattern.logShort {o : Fin 4} (a : HardHBOrderLogPattern o) : Option (Fin o.val) :=
  match a with
  | .long _ => none
  | .short _ i => some i
private def HardHBOrderLogPattern.ordered {o : Fin 4} (a : HardHBOrderLogPattern o) :
    HardHBOrderSixShort o → (Fin 3 → ℕ) → List ℕ :=
  match a with
  | .long E => hardHBLongLogCandidate E
  | .short E i => fun s u => hardHBShortLogCandidate E s i u
private def hardHBWuOrderedPatternAtom {k : ℕ} {o : Fin 4} (x : ℝ)
    (B : HardHBOriginalLogBox (HardHBOriginalMarkedSieveTag k) (HardHBOrderSixShort o))
    (pattern : HardHBOrderLogPattern o) (atom : HardOriginalAtom) : ℂ :=
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  let n := hardAssemblyAtomProduct atom
  let f := fun j => (roughCoprimeWeight P j : ℂ)
  let u := hardAssemblyOriginalFreeFactors atom
  let α := ∑ s ∈ B.shorts.filter (fun s => B.shortProduct s = atom.2.1.1),
    (hardHBOrderedCoeff y (hardHBPlacedLongOrder o) (pattern.ordered s u) : ℂ) *
      (roughCoprimeWeight P (B.shortProduct s) : ℂ)
  B.modulusCoefficient x atom.1 *
    ((f atom.2.2.1*f atom.2.2.2.1*f atom.2.2.2.2) *
      (α * ((hardBandResidueWeight atom.1 n : ℂ)-(hardBandPrincipalWeight atom.1 n : ℂ))))
theorem hardHBWuOrderedPatternAtom_eq_moving {k : ℕ} {o : Fin 4} (x : ℝ)
    (B : HardHBOriginalLogBox (HardHBOriginalMarkedSieveTag k) (HardHBOrderSixShort o))
    (hS : B.shortProduct = hardHBOrderSixShortProduct)
    (hW : B.shortWeight = hardHBOrderSixShortWeight ⌊(2*x)^(1/6 : ℝ)⌋₊)
    (hLog : B.logAxis = 2)
    (pattern : HardHBOrderLogPattern o) (atom : HardOriginalAtom)
    (hn : 0 < hardAssemblyAtomProduct atom) :
    hardHBWuOrderedPatternAtom x B pattern atom = hardHBWuMovingAtom x B pattern.logShort atom := by
  let u := hardAssemblyOriginalFreeFactors atom
  let n := hardAssemblyAtomProduct atom
  let m := atom.2.1.1
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let Q := B.shorts.filter (fun s => B.shortProduct s = m)
  have hm : 0 < m := Nat.pos_of_dvd_of_pos ⟨_,hardHBMovingAxis_atomProduct atom⟩ hn
  have hu (i : Fin 3) : u i ≠ 0 := (Nat.pos_of_dvd_of_pos (hardHBMovingAxis_free_dvd atom i) hn).ne'
  have hs (s : HardHBOrderSixShort o) (hs : s ∈ Q) (j : Fin o.val) : s.2 j ≠ 0 := by
    have he : hardHBOrderSixShortProduct s = m := by
      simpa only [hS] using (mem_filter.mp hs).2
    exact (Nat.pos_of_dvd_of_pos (hardHBOrderSixShortLog_dvd s j) (he.symm ▸ hm)).ne'
  cases pattern with
  | long E =>
      have hα :
        (∑ s ∈ Q, (hardHBOrderedCoeff y (hardHBPlacedLongOrder o)
          (hardHBLongLogCandidate E s u) : ℂ)*(roughCoprimeWeight P (B.shortProduct s) : ℂ)) =
          B.shortCoefficient P m*(Real.log (u 2 : ℝ) : ℂ) := by
        unfold HardHBOriginalLogBox.shortCoefficient
        rw [mul_comm _ (Real.log (u 2 : ℝ) : ℂ),mul_sum]
        apply sum_congr rfl
        intro s hsq
        rw [hW,hardHBLongLogCandidate_coeff E y s u (hs s hsq) hu]
        dsimp only [y]
        ac_rfl
      unfold hardHBWuOrderedPatternAtom hardHBWuMovingAtom HardHBOrderLogPattern.logShort
      simp only [HardHBOrderLogPattern.ordered,hardHBMovingAxisLogWeight,hLog,hardOriginalAtomWeight]
      rw [hα,hardBandWeights_cast_sub_eq]
      dsimp only [P,m,u,hardAssemblyAtomProduct]
      ac_rfl
  | @short p L E i =>
      have hα :
        (∑ s ∈ Q, (hardHBOrderedCoeff y (hardHBPlacedLongOrder p.succ)
          (hardHBShortLogCandidate E s i u) : ℂ)*(roughCoprimeWeight P (B.shortProduct s) : ℂ)) =
          (B.orderSixShortLog y i).shortCoefficient P m := by
        unfold HardHBOriginalLogBox.shortCoefficient
        have hQ : Q = (B.orderSixShortLog y i).shorts.filter
            (fun s => (B.orderSixShortLog y i).shortProduct s = m) := by
          ext s
          change s ∈ B.shorts.filter (fun v => B.shortProduct v = m) ↔
            s ∈ B.shorts.filter (fun v => hardHBOrderSixShortProduct v = m)
          simp only [mem_filter,hS]
        apply sum_congr hQ
        intro s hsq
        have hsq' : s ∈ Q := by rw [hQ]; exact hsq
        rw [hardHBShortLogCandidate_coeff E y s i u (hs s hsq') hu]
        simp only [hS,HardHBOriginalLogBox.orderSixShortLog,HardHBOriginalLogBox.orderSixShorts]
      unfold hardHBWuOrderedPatternAtom hardHBWuMovingAtom HardHBOrderLogPattern.logShort
      simp only [HardHBOrderLogPattern.ordered,hardOriginalAtomWeight]
      rw [hα,hardBandWeights_cast_sub_eq]
      dsimp only [y,P,m,hardAssemblyAtomProduct] <;> rfl
private def HardHBOrderLogPattern.coordinatesEquiv {o : Fin 4} (pattern : HardHBOrderLogPattern o) :
    (HardHBOrderSixShort o × (Fin 3 → ℕ)) ≃ HardHBOrderedSlotValues o :=
  match pattern with
  | .long E =>
      { toFun := fun a => (a.1.1,E.packEquiv (a.1.2,![a.2 0,a.2 1]),a.2 2)
        invFun := fun b =>
          let v := E.packEquiv.symm b.2.1
          ((b.1,v.1),![v.2 0,v.2 1,b.2.2])
        left_inv := by
          intro a
          have he := E.packEquiv.symm_apply_apply (a.1.2,(![a.2 0,a.2 1] : Fin 2 → ℕ))
          dsimp only
          rw [he]
          apply Prod.ext
          · rfl
          · funext j
            fin_cases j <;> simp
        right_inv := by
          intro b
          dsimp only
          let v := E.packEquiv.symm b.2.1
          have hV : (![ (E.packEquiv.symm b.2.1).2 0,(E.packEquiv.symm b.2.1).2 1] : Fin 2 → ℕ) =
              (E.packEquiv.symm b.2.1).2 := by
            funext j
            fin_cases j <;> simp
          have hZ : E.packEquiv (v.1,![v.2 0,v.2 1]) = b.2.1 := by
            change E.packEquiv (v.1,![v.2 0,v.2 1]) = _
            have hV' : (![v.2 0,v.2 1] : Fin 2 → ℕ) = v.2 := hV
            rw [hV']
            exact E.packEquiv.apply_symm_apply _
          have hLast : (![v.2 0,v.2 1,b.2.2] : Fin 3 → ℕ) 2 = b.2.2 := by
            rfl
          change (b.1,E.packEquiv (v.1,![v.2 0,v.2 1]),![v.2 0,v.2 1,b.2.2] 2) = b
          rw [hZ,hLast] }
  | .short (p := p) E i =>
      { toFun := fun a => (a.1.1,E.packEquiv (fun j : Fin p.val => a.1.2 (i.succAbove j),a.2),a.1.2 i)
        invFun := fun b =>
          let v := E.packEquiv.symm b.2.1
          ((b.1,Fin.insertNth i b.2.2 v.1),v.2)
        left_inv := by
          intro a
          dsimp only
          rw [Equiv.symm_apply_apply]
          apply Prod.ext
          · apply Prod.ext
            · rfl
            · change Fin.insertNth i (a.1.2 i) (fun j => a.1.2 (i.succAbove j)) = a.1.2
              funext j
              by_cases hj : j = i
              · subst j
                simp
              · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
                simp
          · rfl
        right_inv := by
          intro b
          dsimp only
          simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
          rw [Equiv.apply_symm_apply] }
theorem HardHBOrderLogPattern.ordered_eq_coordinates {o : Fin 4} (pattern : HardHBOrderLogPattern o)
    (a : HardHBOrderSixShort o × (Fin 3 → ℕ)) :
    pattern.ordered a.1 a.2 = hardHBOrderedSlotList (pattern.coordinatesEquiv a) := by
  cases pattern <;> rfl
theorem HardHBOrderLogPattern.existsUnique_ordered {o : Fin 4} (pattern : HardHBOrderLogPattern o)
    {n : ℕ} {l : List ℕ} (hl : l ∈ hardHBOrderedOrderSupport n (hardHBPlacedLongOrder o)) :
    ∃! a : HardHBOrderSixShort o × (Fin 3 → ℕ), pattern.ordered a.1 a.2 = l := by
  obtain ⟨b,hb⟩ := hardHBOrderedSlotList_exists o hl
  let E := pattern.coordinatesEquiv
  have hEq : pattern.ordered (E.symm b).1 (E.symm b).2 = l := by
    rw [pattern.ordered_eq_coordinates]
    exact (congrArg hardHBOrderedSlotList (E.apply_symm_apply b)).trans hb
  refine ⟨E.symm b,hEq,?_⟩
  intro a ha
  apply E.injective
  apply hardHBOrderedSlotList_injective o
  exact (pattern.ordered_eq_coordinates a).symm.trans
    ((ha.trans hEq.symm).trans (pattern.ordered_eq_coordinates (E.symm b)))
private def HardHBOrderLogPattern.embedding {o : Fin 4} (pattern : HardHBOrderLogPattern o) :
    (HardHBOrderSixShort o × (Fin 3 → ℕ)) ↪ List ℕ where
  toFun a := pattern.ordered a.1 a.2
  inj' := by
    intro a b he
    apply pattern.coordinatesEquiv.injective
    apply hardHBOrderedSlotList_injective o
    exact (pattern.ordered_eq_coordinates a).symm.trans
      (he.trans (pattern.ordered_eq_coordinates b))
theorem HardHBOrderLogPattern.sum_embedding {o : Fin 4} {R : Type*} [AddCommMonoid R]
    (pattern : HardHBOrderLogPattern o) (T : Finset (HardHBOrderSixShort o × (Fin 3 → ℕ)))
    (F : List ℕ → R) :
    (∑ l ∈ T.map pattern.embedding, F l) = ∑ a ∈ T, F (pattern.ordered a.1 a.2) := by
  rw [sum_map]
  exact sum_congr rfl (fun _ _ => rfl)
private theorem hardHBOrderZetaSlot_mem_longIndices_iff (D : HardHBTriageCuts)
    {o : Fin 4} (a : HardHBOrderedSlotValues o) (i : Fin (o.val+2)) :
    hardHBOrderZetaSlot o i ∈ hardHBLongIndices D (hardHBOrderedSlotList a) ↔ D.long < a.2.1 i := by
  have hRange : hardHBOrderZetaSlot o i ∈ range (hardHBOrderedSlotList a).length := by
    rw [mem_range,hardHBOrderedSlotList_length]
    have h := i.isLt
    change o.val+3+i.val < 2*(o.val+3)
    omega
  simp only [hardHBLongIndices,mem_filter,hardHBOrderedSlotList_zeta_value,hRange,true_and]
private theorem hardHBOrderSlotLog_mem_longIndices_iff (D : HardHBTriageCuts)
    {o : Fin 4} (a : HardHBOrderedSlotValues o) :
    hardHBTypeIIIHasLongLog D (hardHBOrderedSlotList a) ↔ D.long < a.2.2 := by
  have hRange : (hardHBOrderedSlotList a).length-1 ∈ range (hardHBOrderedSlotList a).length := by
    rw [mem_range,hardHBOrderedSlotList_length]; omega
  simp only [hardHBTypeIIIHasLongLog,hardHBLongIndices,mem_filter,hardHBOrderedSlotList_log_value,
    hRange,true_and]
theorem hardHBOrderLongZetaPattern_eq_of_pack {o : Fin 4} {r s : ℕ}
    {L : Finset (Fin (o.val+2))} (E : HardHBZetaSlotSplit L r s) (D : HardHBTriageCuts)
    (mobiusValues : Fin (o.val+3) → ℕ) (b : (Fin r → ℕ) × (Fin s → ℕ)) (w : ℕ)
    (hS : ∀ i, b.1 i ≤ D.long) (hL : ∀ i, D.long < b.2 i) :
    hardHBOrderLongZetaPattern D o (hardHBOrderedSlotList (mobiusValues,E.packEquiv b,w)) = L := by
  ext j
  simp only [hardHBOrderLongZetaPattern,mem_filter,mem_univ,true_and,
    hardHBOrderZetaSlot_mem_longIndices_iff]
  have hInv := E.equiv.apply_symm_apply j
  change D.long < Sum.elim b.1 b.2 (E.equiv.symm j) ↔ j ∈ L
  cases hs : E.equiv.symm j with
  | inl i =>
      have hI : E.equiv (Sum.inl i) = j := by simpa only [hs] using hInv
      have hn : j ∉ L := hI ▸ E.short_mem i
      exact iff_of_false (not_lt_of_ge (hS i)) hn
  | inr i =>
      have hI : E.equiv (Sum.inr i) = j := by simpa only [hs] using hInv
      have hn : j ∈ L := hI ▸ E.long_mem i
      exact iff_of_true (hL i) hn
private theorem hardHBShortSlot_le_long_floor {x a κ : ℝ} {n m b : ℕ}
    (hx : 1 ≤ x) (hn : x ≤ (n : ℝ)) (ha : a ≤ 2/5) (hκ : κ ≤ 1/5)
    (hm : m ∈ Icc 1 ⌊x^κ⌋₊) (hb : b ∣ m) :
    b ≤ (hardHBTriageCuts x a κ n).long := by
  have hM := (hardHBPrimeShortCut_iff (zero_le_one.trans hx)).mp hm
  apply Nat.le_floor
  calc
    (b : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hM.1 hb)
    _ ≤ x^κ := hM.2
    _ ≤ x^(1-2*a) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ ≤ _ := Real.rpow_le_rpow (zero_le_one.trans hx) hn (by linarith)
theorem hardHBLongLogCandidate_pattern {o : Fin 4} {L : Finset (Fin (o.val+2))}
    (E : HardHBZetaSlotSplit L o.val 2) (s : HardHBOrderSixShort o) (z : HardOriginalAtom)
    {x a κ : ℝ} (hx : 1 ≤ x) (hn : x ≤ (hardAssemblyAtomProduct z : ℝ))
    (ha : a ≤ 2/5) (hκ : κ ≤ 1/5) (hm : hardHBOrderSixShortProduct s = z.2.1.1)
    (hCut : z.2.1.1 ∈ Icc 1 ⌊x^κ⌋₊) (hGate : hardHBMovingAxisGate a z) :
    let D := hardHBTriageCuts x a κ (hardAssemblyAtomProduct z)
    let l := hardHBLongLogCandidate E s (hardAssemblyOriginalFreeFactors z)
    hardHBOrderLongZetaPattern D o l = L ∧ hardHBTypeIIIHasLongLog D l := by
  let D := hardHBTriageCuts x a κ (hardAssemblyAtomProduct z)
  let u := hardAssemblyOriginalFreeFactors z
  have hRead (i : Fin 3) : D.long < u i := (hardHBTriage_long_iff x a κ _ _).mpr (hGate i).1
  have hS (i : Fin o.val) : s.2 i ≤ D.long :=
    hardHBShortSlot_le_long_floor hx hn ha hκ hCut (hm ▸ hardHBOrderSixShortLog_dvd s i)
  refine ⟨hardHBOrderLongZetaPattern_eq_of_pack E D s.1 (s.2,![u 0,u 1]) (u 2) hS ?_,?_⟩
  · intro i
    fin_cases i
    · exact hRead 0
    · exact hRead 1
  · exact (hardHBOrderSlotLog_mem_longIndices_iff D _).mpr (hRead 2)
theorem hardHBShortLogCandidate_pattern {p : Fin 3} {L : Finset (Fin (p.succ.val+2))}
    (E : HardHBZetaSlotSplit L p.val 3) (s : HardHBOrderSixShort p.succ) (i : Fin (p.val+1))
    (z : HardOriginalAtom) {x a κ : ℝ} (hx : 1 ≤ x) (hn : x ≤ (hardAssemblyAtomProduct z : ℝ))
    (ha : a ≤ 2/5) (hκ : κ ≤ 1/5) (hm : hardHBOrderSixShortProduct s = z.2.1.1)
    (hCut : z.2.1.1 ∈ Icc 1 ⌊x^κ⌋₊) (hGate : hardHBMovingAxisGate a z) :
    let D := hardHBTriageCuts x a κ (hardAssemblyAtomProduct z)
    let l := hardHBShortLogCandidate E s i (hardAssemblyOriginalFreeFactors z)
    hardHBOrderLongZetaPattern D p.succ l = L ∧ ¬hardHBTypeIIIHasLongLog D l := by
  let D := hardHBTriageCuts x a κ (hardAssemblyAtomProduct z)
  let u := hardAssemblyOriginalFreeFactors z
  have hRead (j : Fin 3) : D.long < u j := (hardHBTriage_long_iff x a κ _ _).mpr (hGate j).1
  have hS (j : Fin (p.val+1)) : s.2 j ≤ D.long :=
    hardHBShortSlot_le_long_floor hx hn ha hκ hCut (hm ▸ hardHBOrderSixShortLog_dvd s j)
  refine ⟨hardHBOrderLongZetaPattern_eq_of_pack E D s.1
    ((fun j : Fin p.val => s.2 (i.succAbove j)),u) (s.2 i) (fun j => hS (i.succAbove j)) hRead,?_⟩
  exact fun h => (not_lt_of_ge (hS i)) ((hardHBOrderSlotLog_mem_longIndices_iff D _).mp h)
private theorem hardHBLongLogSlotEmbedding_image {o : Fin 4} {L : Finset (Fin (o.val+2))}
    (E : HardHBZetaSlotSplit L o.val 2) :
    (univ : Finset (Fin 3)).map (hardHBLongLogSlotEmbedding E) =
      L.map (hardHBOrderZetaSlot o) ∪ {2*(o.val+3)-1} := by
  ext j
  constructor
  · intro hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    fin_cases i
    · exact mem_union.mpr (Or.inl (mem_map.mpr ⟨_,E.long_mem 0,rfl⟩))
    · exact mem_union.mpr (Or.inl (mem_map.mpr ⟨_,E.long_mem 1,rfl⟩))
    · exact mem_union.mpr (Or.inr (mem_singleton_self _))
  · intro hj
    rcases mem_union.mp hj with hj | hj
    · obtain ⟨q,hq,rfl⟩ := mem_map.mp hj
      obtain ⟨i,rfl⟩ := (E.mem_iff_exists_long q).mp hq
      fin_cases i
      · exact mem_map.mpr ⟨0,mem_univ _,rfl⟩
      · exact mem_map.mpr ⟨1,mem_univ _,rfl⟩
    · obtain rfl := mem_singleton.mp hj
      exact mem_map.mpr ⟨2,mem_univ _,rfl⟩
private theorem hardHBShortLogSlotEmbedding_image {p : Fin 3} {L : Finset (Fin (p.succ.val+2))}
    (E : HardHBZetaSlotSplit L p.val 3) :
    (univ : Finset (Fin 3)).map (hardHBShortLogSlotEmbedding E) =
      L.map (hardHBOrderZetaSlot p.succ) := by
  ext j
  constructor
  · intro hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    exact mem_map.mpr ⟨_,E.long_mem i,rfl⟩
  · intro hj
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hj
    obtain ⟨i,rfl⟩ := (E.mem_iff_exists_long q).mp hq
    exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
private theorem hardHBOriginalPattern_shortCut {x a κ : ℝ} {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) (z : HardOriginalAtom) (hnz : hardAssemblyAtomProduct z = n)
    (hn : 0 < n) (slot : Fin 3 ↪ ℕ)
    (hRead : ∀ i, hardHBFactorAt l (slot i) = hardAssemblyOriginalFreeFactors z i)
    (hType : hardHBThreeLongTypeIII (hardHBTriageCuts x a κ n) j l)
    (hSlots : hardHBLongIndices (hardHBTriageCuts x a κ n) l = (univ : Finset (Fin 3)).map slot) :
    z.2.1.1 ∈ Icc 1 ⌊x^κ⌋₊ := by
  let D := hardHBTriageCuts x a κ n
  have hRange (i : Fin 3) : slot i ∈ range l.length := by
    have hi : slot i ∈ hardHBLongIndices D l := by
      rw [hSlots]
      exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
    exact (mem_filter.mp hi).1
  have hProd : l.prod = hardAssemblyAtomProduct z :=
    (mem_hardHBOrderedFactors_iff.mp hl).2.2.trans hnz.symm
  have hShort := hardHBOrderedSlot_shortComplement_of_product slot hRange hRead hProd (hnz.symm ▸ hn)
  have hs : hardHBShortProduct D l = z.2.1.1 := by
    unfold hardHBShortProduct
    rw [hSlots]
    exact hShort
  have hCut := hType.2.2.2
  change hardHBShortProduct D l ∈ Icc 1 ⌊x^κ⌋₊ at hCut
  rwa [hs] at hCut
theorem hardHBLongLogCandidate_inverse {o : Fin 4} {L : Finset (Fin (o.val+2))}
    (E : HardHBZetaSlotSplit L o.val 2) (s : HardHBOrderSixShort o) (z : HardOriginalAtom)
    {x a κ : ℝ} (hx : 1 ≤ x) (hxn : x ≤ (hardAssemblyAtomProduct z : ℝ))
    (hn : 1 < hardAssemblyAtomProduct z) (ha : 1/3 ≤ a) (ha' : a ≤ 2/5) (hκ : κ ≤ 1/5)
    (hm : hardHBOrderSixShortProduct s = z.2.1.1) :
    let n := hardAssemblyAtomProduct z
    let l := hardHBLongLogCandidate E s (hardAssemblyOriginalFreeFactors z)
    let D := hardHBTriageCuts x a κ n
    hardHBThreeLongTypeIII D (hardHBPlacedLongOrder o) l →
    hardHBOrderLongZetaPattern D o l = L →
    hardHBTypeIIIHasLongLog D l →
      z.2.1.1 ∈ Icc 1 ⌊x^κ⌋₊ ∧ hardHBMovingAxisGate a z := by
  let n := hardAssemblyAtomProduct z
  let l := hardHBLongLogCandidate E s (hardAssemblyOriginalFreeFactors z)
  let D := hardHBTriageCuts x a κ n
  change hardHBThreeLongTypeIII D (hardHBPlacedLongOrder o) l → _ → _ → _
  intro hType hPat hLog
  have hProd : l.prod = n := by
    rw [hardHBLongLogCandidate_prod,hm]
    exact (hardHBMovingAxis_atomProduct z).symm
  have hLen : l.length = 2*(o.val+3) := hardHBOrderedSlotList_length _
  have hl : l ∈ hardHBOrderedOrderSupport n (hardHBPlacedLongOrder o) :=
    mem_hardHBOrderedFactors_iff.mpr ⟨(zero_lt_one.trans hn).ne',hLen,hProd⟩
  have hSlots := hardHBOrderLongIndices_eq_slots D hl hType.2.2.1
  rw [hPat,if_pos hLog,hLen,← hardHBLongLogSlotEmbedding_image E] at hSlots
  have hCut := hardHBOriginalPattern_shortCut hl z rfl (zero_lt_one.trans hn)
    (hardHBLongLogSlotEmbedding E) (hardHBLongLogCandidate_read E s _) hType hSlots
  exact ⟨hCut,(hardHBLongLogCandidate_typeIII_iff E s z hx hxn hn ha ha' hκ hm hCut).mp hType⟩
theorem hardHBShortLogCandidate_inverse {p : Fin 3} {L : Finset (Fin (p.succ.val+2))}
    (E : HardHBZetaSlotSplit L p.val 3) (s : HardHBOrderSixShort p.succ) (i : Fin (p.val+1))
    (z : HardOriginalAtom) {x a κ : ℝ} (hx : 1 ≤ x) (hxn : x ≤ (hardAssemblyAtomProduct z : ℝ))
    (hn : 1 < hardAssemblyAtomProduct z) (ha : 1/3 ≤ a) (ha' : a ≤ 2/5) (hκ : κ ≤ 1/5)
    (hm : hardHBOrderSixShortProduct s = z.2.1.1) :
    let n := hardAssemblyAtomProduct z
    let l := hardHBShortLogCandidate E s i (hardAssemblyOriginalFreeFactors z)
    let D := hardHBTriageCuts x a κ n
    hardHBThreeLongTypeIII D (hardHBPlacedLongOrder p.succ) l →
    hardHBOrderLongZetaPattern D p.succ l = L →
    ¬hardHBTypeIIIHasLongLog D l →
      z.2.1.1 ∈ Icc 1 ⌊x^κ⌋₊ ∧ hardHBMovingAxisGate a z := by
  let n := hardAssemblyAtomProduct z
  let l := hardHBShortLogCandidate E s i (hardAssemblyOriginalFreeFactors z)
  let D := hardHBTriageCuts x a κ n
  change hardHBThreeLongTypeIII D (hardHBPlacedLongOrder p.succ) l → _ → _ → _
  intro hType hPat hLog
  have hProd : l.prod = n := by
    rw [hardHBShortLogCandidate_prod,hm]
    exact (hardHBMovingAxis_atomProduct z).symm
  have hLen : l.length = 2*(p.succ.val+3) := hardHBOrderedSlotList_length _
  have hl : l ∈ hardHBOrderedOrderSupport n (hardHBPlacedLongOrder p.succ) :=
    mem_hardHBOrderedFactors_iff.mpr ⟨(zero_lt_one.trans hn).ne',hLen,hProd⟩
  have hSlots := hardHBOrderLongIndices_eq_slots D hl hType.2.2.1
  rw [hPat,if_neg hLog,union_empty,← hardHBShortLogSlotEmbedding_image E] at hSlots
  have hCut := hardHBOriginalPattern_shortCut hl z rfl (zero_lt_one.trans hn)
    (hardHBShortLogSlotEmbedding E) (hardHBShortLogCandidate_read E s i _) hType hSlots
  exact ⟨hCut,(hardHBShortLogCandidate_typeIII_iff E s i z hx hxn hn ha ha' hκ hm hCut).mp hType⟩
private def HardHBOrderLogPattern.matches {o : Fin 4} (pattern : HardHBOrderLogPattern o)
    (D : HardHBTriageCuts) (l : List ℕ) : Prop :=
  match pattern with
  | .long (L := L) _ => hardHBOrderLongZetaPattern D o l = L ∧ hardHBTypeIIIHasLongLog D l
  | .short (L := L) _ _ => hardHBOrderLongZetaPattern D _ l = L ∧ ¬hardHBTypeIIIHasLongLog D l
private def hardHBOrderRawUnitAtom {o : Fin 4} (qr : ℕ × ℕ)
    (a : HardHBOrderSixShort o × (Fin 3 → ℕ)) : HardOriginalAtom :=
  (qr,((hardHBOrderSixShortProduct a.1,1,1,1),(a.2 0,a.2 1,a.2 2)))
@[simp]
theorem hardHBOrderRawUnitAtom_free {o : Fin 4} (qr : ℕ × ℕ)
    (a : HardHBOrderSixShort o × (Fin 3 → ℕ)) :
    hardAssemblyOriginalFreeFactors (hardHBOrderRawUnitAtom qr a) = a.2 := by
  funext j
  fin_cases j <;> simp [hardHBOrderRawUnitAtom,hardAssemblyOriginalFreeFactors]
theorem HardHBOrderLogPattern.ordered_prod_raw {o : Fin 4} (pattern : HardHBOrderLogPattern o)
    (qr : ℕ × ℕ) (a : HardHBOrderSixShort o × (Fin 3 → ℕ)) :
    (pattern.ordered a.1 a.2).prod = hardAssemblyAtomProduct (hardHBOrderRawUnitAtom qr a) := by
  rw [hardHBMovingAxis_atomProduct,hardHBOrderRawUnitAtom_free]
  cases pattern with
  | long E => exact hardHBLongLogCandidate_prod E a.1 a.2
  | short E i => exact hardHBShortLogCandidate_prod E a.1 i a.2
theorem HardHBOrderLogPattern.raw_selector_iff {o : Fin 4} (pattern : HardHBOrderLogPattern o)
    (qr : ℕ × ℕ) (b : HardHBOrderSixShort o × (Fin 3 → ℕ))
    {x a κ : ℝ} (hx : 1 ≤ x) (ha : 1/3 ≤ a) (ha' : a ≤ 2/5) (hκ : κ ≤ 1/5)
    (hxn : x < (hardAssemblyAtomProduct (hardHBOrderRawUnitAtom qr b) : ℝ)) :
    let z := hardHBOrderRawUnitAtom qr b
    let D := hardHBTriageCuts x a κ (hardAssemblyAtomProduct z)
    let al := pattern.ordered b.1 b.2
    (hardHBThreeLongTypeIII D (hardHBPlacedLongOrder o) al ∧ pattern.matches D al) ↔
      (z.2.1.1 ∈ Icc 1 ⌊x^κ⌋₊ ∧ hardHBMovingAxisGate a z) := by
  let z := hardHBOrderRawUnitAtom qr b
  have hn : 1 < hardAssemblyAtomProduct z := by exact_mod_cast hx.trans_lt hxn
  have hm : hardHBOrderSixShortProduct b.1 = z.2.1.1 := rfl
  have hu : hardAssemblyOriginalFreeFactors z = b.2 := hardHBOrderRawUnitAtom_free qr b
  cases pattern with
  | long E =>
      change (hardHBThreeLongTypeIII _ _ (hardHBLongLogCandidate E b.1 b.2) ∧
        (_ ∧ _)) ↔ (_ ∧ hardHBMovingAxisGate a z)
      rw [← hu]
      constructor
      · rintro ⟨hT,hL,hLog⟩
        exact hardHBLongLogCandidate_inverse E b.1 z hx hxn.le hn ha ha' hκ hm hT hL hLog
      · rintro ⟨hM,hG⟩
        exact ⟨(hardHBLongLogCandidate_typeIII_iff E b.1 z hx hxn.le hn ha ha' hκ hm hM).mpr hG,
          hardHBLongLogCandidate_pattern E b.1 z hx hxn.le ha' hκ hm hM hG⟩
  | short E i =>
      change (hardHBThreeLongTypeIII _ _ (hardHBShortLogCandidate E b.1 i b.2) ∧
        (_ ∧ _)) ↔ (_ ∧ hardHBMovingAxisGate a z)
      rw [← hu]
      constructor
      · rintro ⟨hT,hL,hLog⟩
        exact hardHBShortLogCandidate_inverse E b.1 i z hx hxn.le hn ha ha' hκ hm hT hL hLog
      · rintro ⟨hM,hG⟩
        exact ⟨(hardHBShortLogCandidate_typeIII_iff E b.1 i z hx hxn.le hn ha ha' hκ hm hM).mpr hG,
          hardHBShortLogCandidate_pattern E b.1 i z hx hxn.le ha' hκ hm hM hG⟩
private def hardHBOrderRawCandidates (x a κ : ℝ) (o : Fin 4) :
    Finset (HardHBOrderSixShort o × (Fin 3 → ℕ)) :=
  ((Fintype.piFinset (fun _ : Fin (o.val+3) => Icc 1 ⌊x^κ⌋₊)) ×ˢ
    (Fintype.piFinset (fun _ : Fin o.val => Icc 1 ⌊x^κ⌋₊))) ×ˢ
  (Fintype.piFinset (fun _ : Fin 3 => Ioc ⌊x^(1-2*a)⌋₊ ⌊2*x⌋₊))
private def hardHBOrderRawFiber (x a κ : ℝ) (o : Fin 4) (qr : ℕ × ℕ) (n : ℕ) :
    Finset (HardHBOrderSixShort o × (Fin 3 → ℕ)) :=
  (hardHBOrderRawCandidates x a κ o).filter (fun b =>
    let z := hardHBOrderRawUnitAtom qr b
    hardAssemblyAtomProduct z = n ∧ z.2.1.1 ∈ Icc 1 ⌊x^κ⌋₊ ∧ hardHBMovingAxisGate a z)
private theorem hardHBOrderRawCandidates_mem_of_gate {o : Fin 4} {x a κ : ℝ}
    (hx : 1 ≤ x) (ha : a ≤ 2/5) (qr : ℕ × ℕ) (b : HardHBOrderSixShort o × (Fin 3 → ℕ))
    (hlo : x < (hardAssemblyAtomProduct (hardHBOrderRawUnitAtom qr b) : ℝ))
    (hhi : (hardAssemblyAtomProduct (hardHBOrderRawUnitAtom qr b) : ℝ) ≤ 2*x)
    (hm : hardHBOrderSixShortProduct b.1 ∈ Icc 1 ⌊x^κ⌋₊)
    (hG : hardHBMovingAxisGate a (hardHBOrderRawUnitAtom qr b)) :
    b ∈ hardHBOrderRawCandidates x a κ o := by
  let z := hardHBOrderRawUnitAtom qr b
  let n := hardAssemblyAtomProduct z
  have hm₀ : 0 < hardHBOrderSixShortProduct b.1 := Nat.succ_le_iff.mp (mem_Icc.mp hm).1
  have hM (v : ℕ) (hv : v ∣ hardHBOrderSixShortProduct b.1) : v ∈ Icc 1 ⌊x^κ⌋₊ :=
    mem_Icc.mpr ⟨Nat.succ_le_iff.mpr (Nat.pos_of_dvd_of_pos hv hm₀),
      (Nat.le_of_dvd hm₀ hv).trans (mem_Icc.mp hm).2⟩
  refine mem_product.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_,
    Fintype.mem_piFinset.mpr ?_⟩,Fintype.mem_piFinset.mpr ?_⟩
  · intro i
    exact hM _ ((dvd_prod_of_mem b.1.1 (mem_univ i)).trans (dvd_mul_right _ _))
  · intro i
    exact hM _ (hardHBOrderSixShortLog_dvd b.1 i)
  · intro i
    have hRead : hardAssemblyOriginalFreeFactors z i = b.2 i := congrFun (hardHBOrderRawUnitAtom_free qr b) i
    have hu : b.2 i ∣ n := by simpa only [hRead] using hardHBMovingAxis_free_dvd z i
    have hLower : (n : ℝ)^(1-2*a) < (hardAssemblyOriginalFreeFactors z i : ℝ) := (hG i).1
    rw [hRead] at hLower
    exact wuOriginalHBPhysicalAxis_mem hx ha le_rfl hlo hhi hu hLower
theorem hardHBOrderedSlotCover_fiber_eq {o : Fin 4} (pattern : HardHBOrderLogPattern o)
    {x a κ : ℝ} {n : ℕ} (qr : ℕ × ℕ)
    (hx : 1 ≤ x) (hlo : x < (n : ℝ)) (hhi : (n : ℝ) ≤ 2*x)
    (ha : 1/3 ≤ a) (ha' : a ≤ 2/5) (hκ : κ ≤ 1/5) :
    let D := hardHBTriageCuts x a κ n
    (hardHBOrderedOrderSupport n (hardHBPlacedLongOrder o)).filter
      (fun l => hardHBThreeLongTypeIII D (hardHBPlacedLongOrder o) l ∧ pattern.matches D l) =
      (hardHBOrderRawFiber x a κ o qr n).map pattern.embedding := by
  let D := hardHBTriageCuts x a κ n
  have hn : 0 < n := by exact_mod_cast (zero_le_one.trans hx).trans_lt hlo
  ext l
  constructor
  · intro hl
    obtain ⟨hSupport,hSelect⟩ := mem_filter.mp hl
    obtain ⟨b,hb,_⟩ := pattern.existsUnique_ordered hSupport
    let z := hardHBOrderRawUnitAtom qr b
    have hProd : (pattern.ordered b.1 b.2).prod = n := by
      rw [hb]
      exact (mem_hardHBOrderedFactors_iff.mp hSupport).2.2
    have hz : hardAssemblyAtomProduct z = n := (pattern.ordered_prod_raw qr b).symm.trans hProd
    have hlo' : x < (hardAssemblyAtomProduct z : ℝ) := by simpa only [hz] using hlo
    have hhi' : (hardAssemblyAtomProduct z : ℝ) ≤ 2*x := by simpa only [hz] using hhi
    have hSelect' : hardHBThreeLongTypeIII (hardHBTriageCuts x a κ (hardAssemblyAtomProduct z))
        (hardHBPlacedLongOrder o) (pattern.ordered b.1 b.2) ∧
        pattern.matches (hardHBTriageCuts x a κ (hardAssemblyAtomProduct z)) (pattern.ordered b.1 b.2) := by
      rw [hz,hb]
      exact hSelect
    have hT := (pattern.raw_selector_iff qr b hx ha ha' hκ hlo').mp hSelect'
    refine mem_map.mpr ⟨b,mem_filter.mpr ⟨?_,hz,hT⟩,hb⟩
    exact hardHBOrderRawCandidates_mem_of_gate hx ha' qr b hlo' hhi' hT.1 hT.2
  · intro hl
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hl
    change pattern.ordered b.1 b.2 ∈ _
    obtain ⟨_,hz,hM,hG⟩ := mem_filter.mp hb
    have hlo' : x < (hardAssemblyAtomProduct (hardHBOrderRawUnitAtom qr b) : ℝ) := by
      simpa only [hz] using hlo
    have hT := (pattern.raw_selector_iff qr b hx ha ha' hκ hlo').mpr ⟨hM,hG⟩
    apply mem_filter.mpr
    constructor
    · apply mem_hardHBOrderedFactors_iff.mpr
      refine ⟨hn.ne',?_,(pattern.ordered_prod_raw qr b).trans hz⟩
      rw [pattern.ordered_eq_coordinates,hardHBOrderedSlotList_length] <;> rfl
    · simpa only [hz] using hT
theorem hardHBOrderedSlotCover_sum {o : Fin 4} {R : Type*} [AddCommMonoid R]
    (pattern : HardHBOrderLogPattern o) {x a κ : ℝ} {n : ℕ} (qr : ℕ × ℕ)
    (hx : 1 ≤ x) (hlo : x < (n : ℝ)) (hhi : (n : ℝ) ≤ 2*x)
    (ha : 1/3 ≤ a) (ha' : a ≤ 2/5) (hκ : κ ≤ 1/5) (F : List ℕ → R) :
    let D := hardHBTriageCuts x a κ n
    (∑ l ∈ (hardHBOrderedOrderSupport n (hardHBPlacedLongOrder o)).filter
      (fun a => hardHBThreeLongTypeIII D (hardHBPlacedLongOrder o) a ∧ pattern.matches D a), F l) =
      ∑ b ∈ hardHBOrderRawFiber x a κ o qr n, F (pattern.ordered b.1 b.2) := by
  have hSupport := hardHBOrderedSlotCover_fiber_eq pattern qr hx hlo hhi ha ha' hκ
  dsimp only at hSupport ⊢
  rw [hSupport]
  exact pattern.sum_embedding _ _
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
private abbrev HardHBOrderCoordinates (o : Fin 4) := HardHBOrderSixShort o × (Fin 3 → ℕ)
private def hardHBOrderRawPrefix (x Y a κ : ℝ) (o : Fin 4) (qr : ℕ × ℕ) :
    Finset (HardHBOrderCoordinates o) :=
  (hardHBOrderRawCandidates x a κ o).filter (fun b =>
    let z := hardHBOrderRawUnitAtom qr b
    hardAssemblyAtomProduct z ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊ ∧
      z.2.1.1 ∈ Icc 1 ⌊x^κ⌋₊ ∧ hardHBMovingAxisGate a z)
theorem hardHBOrderedSlotCover_prefix {o : Fin 4} {R : Type*} [AddCommMonoid R]
    (pattern : HardHBOrderLogPattern o) {x Y a κ : ℝ} (qr : ℕ × ℕ)
    (hx : 1 ≤ x) (hxy : x ≤ Y) (hY : Y ≤ 2*x)
    (ha : 1/3 ≤ a) (ha' : a ≤ 2/5) (hκ : κ ≤ 1/5) (F : ℕ → List ℕ → R) :
    (∑ n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊, let D := hardHBTriageCuts x a κ n
      ∑ l ∈ (hardHBOrderedOrderSupport n (hardHBPlacedLongOrder o)).filter
        (fun l => hardHBThreeLongTypeIII D (hardHBPlacedLongOrder o) l ∧ pattern.matches D l), F n l) =
      ∑ b ∈ hardHBOrderRawPrefix x Y a κ o qr,
        F (hardAssemblyAtomProduct (hardHBOrderRawUnitAtom qr b)) (pattern.ordered b.1 b.2) := by
  let N := Ioc ⌊x⌋₊ ⌊Y⌋₊
  let U := hardHBOrderRawPrefix x Y a κ o qr
  let p (b : HardHBOrderCoordinates o) := hardAssemblyAtomProduct (hardHBOrderRawUnitAtom qr b)
  have hx₀ := (zero_le_one : (0 : ℝ) ≤ 1).trans hx
  have hY₀ := hx₀.trans hxy
  have hMap : ∀ b ∈ U, p b ∈ N := fun b hb => (mem_filter.mp hb).2.1
  have hFiber (n : ℕ) (hn : n ∈ N) : U.filter (fun b => p b = n) =
      hardHBOrderRawFiber x a κ o qr n := by
    ext b
    simp only [U,hardHBOrderRawPrefix,hardHBOrderRawFiber,mem_filter]
    change ((_ ∧ p b ∈ N ∧ _) ∧ p b = n) ↔ (_ ∧ p b = n ∧ _)
    constructor
    · rintro ⟨⟨hb,_,hCut,hG⟩,he⟩
      exact ⟨hb,he,hCut,hG⟩
    · rintro ⟨hb,he,hCut,hG⟩
      exact ⟨⟨hb,he.symm ▸ hn,hCut,hG⟩,he⟩
  calc
    _ = ∑ n ∈ N, ∑ b ∈ hardHBOrderRawFiber x a κ o qr n, F n (pattern.ordered b.1 b.2) := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨hlo,hhi⟩ := (hardHBPrime_mem_shell_floor_iff hx₀ hY₀).mp hn
      exact hardHBOrderedSlotCover_sum pattern qr hx hlo (hhi.trans hY) ha ha' hκ (F n)
    _ = ∑ n ∈ N, ∑ b ∈ U.filter (fun b => p b = n), F (p b) (pattern.ordered b.1 b.2) := by
      apply sum_congr rfl
      intro n hn
      rw [hFiber n hn]
      apply sum_congr rfl
      intro b hb
      have he : p b = n := (mem_filter.mp hb).2.1
      rw [he]
    _ = _ := sum_fiberwise_of_maps_to hMap _
private def hardHBOrderedPatternPrefix {Tag Short : Type*} {o : Fin 4} (x Y a κ : ℝ)
    (B : HardHBOriginalLogBox Tag Short) (pattern : HardHBOrderLogPattern o) : ℂ :=
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  let j := hardHBPlacedLongOrder o
  ∑ n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊, let D := hardHBTriageCuts x a κ n
    ∑ l ∈ (hardHBOrderedOrderSupport n j).filter
      (fun l => hardHBThreeLongTypeIII D j l ∧ pattern.matches D l),
      ((hardHBOrderedCoeff y j l * roughCoprimeWeight P n : ℝ) : ℂ) *
        hardHBPrimeKernel (B.modulusPairs x) (B.modulusCoefficient x) hardHBSiftedMarkGate n
private def hardHBOrderRawMarked (x Y a κ : ℝ) (o : Fin 4) (W : Finset (ℕ × ℕ)) :
    Finset ((ℕ × ℕ) × HardHBOrderCoordinates o) :=
  (W ×ˢ hardHBOrderRawCandidates x a κ o).filter (fun b =>
    let z := hardHBOrderRawUnitAtom b.1 b.2
    let n := hardAssemblyAtomProduct z
    n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊ ∧ z.2.1.1 ∈ Icc 1 ⌊x^κ⌋₊ ∧
      hardHBMovingAxisGate a z ∧ hardHBSiftedMarkGate n b.1.1)
private theorem hardHBOrderRawMarked_sum {o : Fin 4} {R : Type*} [AddCommMonoid R]
    (x Y a κ : ℝ) (W : Finset (ℕ × ℕ)) (F : (ℕ × ℕ) × HardHBOrderCoordinates o → R) :
    (∑ b ∈ hardHBOrderRawMarked x Y a κ o W, F b) =
      ∑ qr ∈ W, ∑ b ∈ hardHBOrderRawPrefix x Y a κ o qr,
        if hardHBSiftedMarkGate (hardAssemblyAtomProduct (hardHBOrderRawUnitAtom qr b)) qr.1
          then F (qr,b) else 0 := by
  unfold hardHBOrderRawMarked hardHBOrderRawPrefix
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro qr hqr
  rw [sum_filter]
  apply sum_congr rfl
  intro b hb
  let z := hardHBOrderRawUnitAtom qr b
  let n := hardAssemblyAtomProduct z
  let C := n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊ ∧ z.2.1.1 ∈ Icc 1 ⌊x^κ⌋₊ ∧ hardHBMovingAxisGate a z
  change (if n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊ ∧ z.2.1.1 ∈ Icc 1 ⌊x^κ⌋₊ ∧
    hardHBMovingAxisGate a z ∧ hardHBSiftedMarkGate n qr.1 then F (qr,b) else 0) =
    if C then (if hardHBSiftedMarkGate n qr.1 then F (qr,b) else 0) else 0
  have hEquiv : (n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊ ∧ z.2.1.1 ∈ Icc 1 ⌊x^κ⌋₊ ∧
      hardHBMovingAxisGate a z ∧ hardHBSiftedMarkGate n qr.1) ↔ C ∧ hardHBSiftedMarkGate n qr.1 := by
    dsimp only [C]
    tauto
  by_cases hC : C
  · by_cases hG : hardHBSiftedMarkGate n qr.1
    · rw [if_pos (hEquiv.mpr ⟨hC,hG⟩),if_pos hC,if_pos hG]
    · rw [if_neg (fun h => hG (hEquiv.mp h).2),if_pos hC,if_neg hG]
  · rw [if_neg (fun h => hC (hEquiv.mp h).1),if_neg hC]
theorem hardHBOrderedPatternPrefix_eq_rawMarked {Tag Short : Type*} {o : Fin 4}
    {x Y a κ : ℝ} (B : HardHBOriginalLogBox Tag Short) (pattern : HardHBOrderLogPattern o)
    (hx : 1 ≤ x) (hxy : x ≤ Y) (hY : Y ≤ 2*x)
    (ha : 1/3 ≤ a) (ha' : a ≤ 2/5) (hκ : κ ≤ 1/5) :
    let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
    let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
    let W := B.modulusPairs x
    hardHBOrderedPatternPrefix x Y a κ B pattern =
      ∑ b ∈ hardHBOrderRawMarked x Y a κ o W,
        let n := hardAssemblyAtomProduct (hardHBOrderRawUnitAtom b.1 b.2)
        B.modulusCoefficient x b.1 *
          (((hardHBOrderedCoeff y (hardHBPlacedLongOrder o) (pattern.ordered b.2.1 b.2.2) *
            roughCoprimeWeight P n : ℝ) : ℂ) * (hardHBPrimeDiscrepancy (b.1.1*b.1.2) n : ℂ)) := by
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  let W := B.modulusPairs x
  let N := Ioc ⌊x⌋₊ ⌊Y⌋₊
  let j := hardHBPlacedLongOrder o
  let S (n : ℕ) := (hardHBOrderedOrderSupport n j).filter (fun l =>
    let D := hardHBTriageCuts x a κ n
    hardHBThreeLongTypeIII D j l ∧ pattern.matches D l)
  let C (n : ℕ) (l : List ℕ) : ℂ := ((hardHBOrderedCoeff y j l*roughCoprimeWeight P n : ℝ) : ℂ)
  let K (qr : ℕ × ℕ) (n : ℕ) (l : List ℕ) : ℂ :=
    B.modulusCoefficient x qr * (C n l * (hardHBPrimeDiscrepancy (qr.1*qr.2) n : ℂ))
  let F (qr : ℕ × ℕ) (n : ℕ) (l : List ℕ) : ℂ :=
    if hardHBSiftedMarkGate n qr.1 then K qr n l else 0
  change (∑ n ∈ N, ∑ l ∈ S n, C n l *
    hardHBPrimeKernel W (B.modulusCoefficient x) hardHBSiftedMarkGate n) = _
  simp_rw [hardHBPrimeKernel,mul_sum]
  calc
    _ = ∑ n ∈ N, ∑ qr ∈ W, ∑ l ∈ S n, F qr n l := by
      apply sum_congr rfl
      intro n hn
      rw [sum_comm]
      apply sum_congr rfl
      intro qr hqr
      apply sum_congr rfl
      intro l hl
      by_cases hg : hardHBSiftedMarkGate n qr.1 <;> simp [K,F,hg,mul_left_comm]
    _ = ∑ qr ∈ W, ∑ n ∈ N, ∑ l ∈ S n, F qr n l := sum_comm
    _ = ∑ qr ∈ W, ∑ b ∈ hardHBOrderRawPrefix x Y a κ o qr,
          F qr (hardAssemblyAtomProduct (hardHBOrderRawUnitAtom qr b)) (pattern.ordered b.1 b.2) := by
      apply sum_congr rfl
      intro qr hqr
      exact hardHBOrderedSlotCover_prefix pattern qr hx hxy hY ha ha' hκ (F qr)
    _ = _ := (hardHBOrderRawMarked_sum x Y a κ W (fun b =>
      K b.1 (hardAssemblyAtomProduct (hardHBOrderRawUnitAtom b.1 b.2)) (pattern.ordered b.2.1 b.2.2))).symm
private def hardHBOrderShortCoordinates (x κ : ℝ) (o : Fin 4) : Finset (HardHBOrderSixShort o) :=
  (Fintype.piFinset (fun _ : Fin (o.val+3) => Icc 1 ⌊x^κ⌋₊)) ×ˢ
    (Fintype.piFinset (fun _ : Fin o.val => Icc 1 ⌊x^κ⌋₊))
private def hardHBOrderMovingDomain {Tag Short : Type*} (x Y a : ℝ) (B : HardHBOriginalLogBox Tag Short) :
    Finset HardOriginalAtom :=
  let T := hardOriginalDomain (B.modulusPairs x)
    (B.shortProducts.image (fun m => (m,1,1,1)))
    (Ioc (B.lo 0) (B.hi 0)) (Ioc (B.lo 1) (B.hi 1)) (Ioc (B.lo 2) (B.hi 2))
  (T.filter (hardOriginalGate x Y B.lo B.hi B.weak B.strict)).filter (hardHBMovingAxisGate a)
private theorem hardHBOrderRawUnitAtom_gate {o : Fin 4} {x Y a : ℝ}
    (qr : ℕ × ℕ) (b : HardHBOrderCoordinates o) :
    let atom := hardHBOrderRawUnitAtom qr b
    hardOriginalGate x Y (fun _ => ⌊x^(1-2*a)⌋₊) (fun _ => ⌊2*x⌋₊) ∅ ∅ atom ↔
      originalTypeIIIHardShell x Y (hardAssemblyAtomProduct atom) qr.1 ∧
        ∀ i, b.2 i ∈ Ioc ⌊x^(1-2*a)⌋₊ ⌊2*x⌋₊ := by
  let atom := hardHBOrderRawUnitAtom qr b
  have hfree : hardAssemblyOriginalFreeFactors atom = b.2 := hardHBOrderRawUnitAtom_free qr b
  change (originalTypeIIIHardShell x Y (hardAssemblyAtomProduct atom) qr.1 ∧
    (∀ i, ⌊x^(1-2*a)⌋₊ < hardAssemblyOriginalFreeFactors atom i ∧
      hardAssemblyOriginalFreeFactors atom i ≤ ⌊2*x⌋₊) ∧ _) ↔
    originalTypeIIIHardShell x Y (hardAssemblyAtomProduct atom) qr.1 ∧
      ∀ i, b.2 i ∈ Ioc ⌊x^(1-2*a)⌋₊ ⌊2*x⌋₊
  rw [hfree]
  simp [mem_Ioc]
private def hardHBOrderRawAtomShortEmbedding (o : Fin 4) (atom : HardOriginalAtom) :
    HardHBOrderSixShort o ↪ (ℕ × ℕ) × HardHBOrderCoordinates o where
  toFun s := (atom.1,s,hardAssemblyOriginalFreeFactors atom)
  inj' := fun _ _ he => congrArg (fun b : (ℕ × ℕ) × HardHBOrderCoordinates o => b.2.1) he
private theorem hardHBOrderRawMarked_atom_mem {Tag : Type*} {o : Fin 4} {x Y a κ : ℝ}
    (B : HardHBOriginalLogBox Tag (HardHBOrderSixShort o)) (hx : 0 ≤ x) (hY : 0 ≤ Y)
    (hLo : B.lo = (fun _ => ⌊x^(1-2*a)⌋₊)) (hHi : B.hi = (fun _ => ⌊2*x⌋₊))
    (hWeak : B.weak = ∅) (hStrict : B.strict = ∅)
    (hShorts : B.shorts = (hardHBOrderShortCoordinates x κ o).filter
      (fun s => hardHBOrderSixShortProduct s ∈ Icc 1 ⌊x^κ⌋₊))
    (hProd : B.shortProduct = hardHBOrderSixShortProduct)
    (b : (ℕ × ℕ) × HardHBOrderCoordinates o) :
    b ∈ hardHBOrderRawMarked x Y a κ o (B.modulusPairs x) ↔
      hardHBOrderRawUnitAtom b.1 b.2 ∈ hardHBOrderMovingDomain x Y a B ∧ b.2.1 ∈ B.shorts := by
  let atom := hardHBOrderRawUnitAtom b.1 b.2
  let n := hardAssemblyAtomProduct atom
  let c := hardHBOrderSixShortProduct b.2.1
  let D := Ioc ⌊x^(1-2*a)⌋₊ ⌊2*x⌋₊
  let W := B.modulusPairs x
  have hCoords : b.2 ∈ hardHBOrderRawCandidates x a κ o ↔
      b.2.1 ∈ hardHBOrderShortCoordinates x κ o ∧ ∀ i, b.2.2 i ∈ D := by
    exact mem_product.trans (and_congr Iff.rfl Fintype.mem_piFinset)
  have hAxis (H : b.2.1 ∈ B.shorts) :
      (atom ∈ hardOriginalDomain W (B.shortProducts.image (fun m => (m,1,1,1))) D D D) ↔
        b.1 ∈ W ∧ ∀ i, b.2.2 i ∈ D := by
    have hc : (c,1,1,1) ∈ B.shortProducts.image (fun m => (m,1,1,1)) := by
      exact mem_image_of_mem _ (mem_image.mpr ⟨b.2.1,H,congrFun hProd b.2.1⟩)
    simp only [hardOriginalDomain,mem_product]
    change (b.1 ∈ W ∧ (c,1,1,1) ∈ _ ∧ b.2.2 0 ∈ D ∧ b.2.2 1 ∈ D ∧ b.2.2 2 ∈ D) ↔ _
    simp only [hc,true_and]
    refine and_congr Iff.rfl ⟨?_,fun h => ⟨h 0,h 1,h 2⟩⟩
    intro h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have hCut : b.2.1 ∈ B.shorts ↔
      b.2.1 ∈ hardHBOrderShortCoordinates x κ o ∧ c ∈ Icc 1 ⌊x^κ⌋₊ := by
    rw [hShorts,mem_filter]
  rw [hardHBOrderRawMarked,mem_filter,mem_product,hCoords]
  change ((b.1 ∈ W ∧ b.2.1 ∈ hardHBOrderShortCoordinates x κ o ∧
    (∀ i, b.2.2 i ∈ D)) ∧ n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊ ∧ c ∈ Icc 1 ⌊x^κ⌋₊ ∧
      hardHBMovingAxisGate a atom ∧ hardHBSiftedMarkGate n b.1.1) ↔ _
  have hShell := hardHBSiftedMarkGate_eq_hardShell hx hY n b.1.1
  have hGate : hardOriginalGate x Y (fun _ => ⌊x^(1-2*a)⌋₊) (fun _ => ⌊2*x⌋₊)
      B.weak B.strict atom ↔
      originalTypeIIIHardShell x Y n b.1.1 ∧ ∀ i, b.2.2 i ∈ D := by
    rw [hWeak,hStrict]
    exact hardHBOrderRawUnitAtom_gate b.1 b.2
  unfold hardHBOrderMovingDomain
  simp only [mem_filter,hLo,hHi]
  constructor
  · rintro ⟨⟨hq,hs,hU⟩,hn,hc,hMoving,hMark⟩
    have hS := hCut.mpr ⟨hs,hc⟩
    exact ⟨⟨⟨(hAxis hS).mpr ⟨hq,hU⟩,hGate.mpr ⟨hShell.mp ⟨hn,hMark⟩,hU⟩⟩,hMoving⟩,hS⟩
  · rintro ⟨⟨⟨hA,hHard⟩,hMoving⟩,hS⟩
    obtain ⟨hSh,hU⟩ := hGate.mp hHard
    obtain ⟨hq,_⟩ := (hAxis hS).mp hA
    obtain ⟨hs,hc⟩ := hCut.mp hS
    obtain ⟨hn,hMark⟩ := hShell.mpr hSh
    exact ⟨⟨hq,hs,hU⟩,hn,hc,hMoving,hMark⟩
private theorem hardHBOrderMovingDomain_short_units {Tag Short : Type*} {x Y a : ℝ}
    (B : HardHBOriginalLogBox Tag Short) {atom : HardOriginalAtom}
    (h : atom ∈ hardHBOrderMovingDomain x Y a B) :
    ∃ m ∈ B.shortProducts, atom.2.1 = (m,1,1,1) := by
  unfold hardHBOrderMovingDomain at h
  have hT := (mem_filter.mp (mem_filter.mp h).1).1
  unfold hardOriginalDomain at hT
  have hV := (mem_product.mp (mem_product.mp hT).2).1
  exact (mem_image.mp hV).imp (fun m h => ⟨h.1,h.2.symm⟩)
private theorem hardHBOrderRawAtom_fiber {Tag : Type*} {o : Fin 4} {x Y a κ : ℝ}
    (B : HardHBOriginalLogBox Tag (HardHBOrderSixShort o))
    (hProd : B.shortProduct = hardHBOrderSixShortProduct)
    (hMap : ∀ b : (ℕ × ℕ) × HardHBOrderCoordinates o,
      b ∈ hardHBOrderRawMarked x Y a κ o (B.modulusPairs x) ↔
        hardHBOrderRawUnitAtom b.1 b.2 ∈ hardHBOrderMovingDomain x Y a B ∧ b.2.1 ∈ B.shorts)
    {atom : HardOriginalAtom} (hAtom : atom ∈ hardHBOrderMovingDomain x Y a B) :
    ((hardHBOrderRawMarked x Y a κ o (B.modulusPairs x)).filter
      (fun b => hardHBOrderRawUnitAtom b.1 b.2 = atom)) =
      (B.shorts.filter (fun s => B.shortProduct s = atom.2.1.1)).map
        (hardHBOrderRawAtomShortEmbedding o atom) := by
  ext b
  simp only [mem_filter,Finset.mem_map]
  constructor
  · rintro ⟨hb,rfl⟩
    have hS := ((hMap b).mp hb).2
    refine ⟨b.2.1,⟨hS,congrFun hProd b.2.1⟩,?_⟩
    change (b.1,b.2.1,hardAssemblyOriginalFreeFactors (hardHBOrderRawUnitAtom b.1 b.2)) = b
    rw [hardHBOrderRawUnitAtom_free]
  · rintro ⟨s,⟨hS,he⟩,rfl⟩
    obtain ⟨m,hm,hV⟩ := hardHBOrderMovingDomain_short_units B hAtom
    have he' : hardHBOrderSixShortProduct s = m :=
      (congrFun hProd s).symm.trans (he.trans (congrArg Prod.fst hV))
    have hEq : hardHBOrderRawUnitAtom atom.1 (s,hardAssemblyOriginalFreeFactors atom) = atom := by
      obtain ⟨qr,v,k₀,k₁,k₂⟩ := atom
      change v = (m,1,1,1) at hV
      subst v
      simp [hardHBOrderRawUnitAtom,hardAssemblyOriginalFreeFactors,he']
    exact ⟨(hMap _).mpr ⟨hEq.symm ▸ hAtom,hS⟩,hEq⟩
theorem hardHBOrderedPatternPrefix_eq_movingSum {k : ℕ} {o : Fin 4} {x Y a κ : ℝ}
    (B : HardHBOriginalLogBox (HardHBOriginalMarkedSieveTag k) (HardHBOrderSixShort o))
    (pattern : HardHBOrderLogPattern o)
    (hx : 1 ≤ x) (hxy : x ≤ Y) (hY : Y ≤ 2*x)
    (ha : 1/3 ≤ a) (ha' : a ≤ 2/5) (hκ : κ ≤ 1/5)
    (hLo : B.lo = (fun _ => ⌊x^(1-2*a)⌋₊)) (hHi : B.hi = (fun _ => ⌊2*x⌋₊))
    (hWeak : B.weak = ∅) (hStrict : B.strict = ∅)
    (hShorts : B.shorts = (hardHBOrderShortCoordinates x κ o).filter
      (fun s => hardHBOrderSixShortProduct s ∈ Icc 1 ⌊x^κ⌋₊))
    (hProd : B.shortProduct = hardHBOrderSixShortProduct) :
    hardHBOrderedPatternPrefix x Y a κ B pattern =
      ∑ atom ∈ hardHBOrderMovingDomain x Y a B, hardHBWuOrderedPatternAtom x B pattern atom := by
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  let j := hardHBPlacedLongOrder o
  let W := B.modulusPairs x
  let S := hardHBOrderRawMarked x Y a κ o W
  let T := hardHBOrderMovingDomain x Y a B
  let f (b : (ℕ × ℕ) × HardHBOrderCoordinates o) := hardHBOrderRawUnitAtom b.1 b.2
  let F (b : (ℕ × ℕ) × HardHBOrderCoordinates o) : ℂ :=
    let n := hardAssemblyAtomProduct (f b)
    B.modulusCoefficient x b.1 * (((hardHBOrderedCoeff y j (pattern.ordered b.2.1 b.2.2) *
      roughCoprimeWeight P n : ℝ) : ℂ) * (hardHBPrimeDiscrepancy (b.1.1*b.1.2) n : ℂ))
  have hx₀ := (zero_le_one : (0 : ℝ) ≤ 1).trans hx
  have hMap := hardHBOrderRawMarked_atom_mem B hx₀ (hx₀.trans hxy)
    hLo hHi hWeak hStrict hShorts hProd
  have hMaps : ∀ b ∈ S, f b ∈ T := fun b hb => ((hMap b).mp hb).1
  calc
    _ = ∑ b ∈ S, F b := hardHBOrderedPatternPrefix_eq_rawMarked B pattern hx hxy hY ha ha' hκ
    _ = ∑ atom ∈ T, ∑ b ∈ S.filter (fun b => f b = atom), F b :=
      (sum_fiberwise_of_maps_to hMaps F).symm
    _ = _ := by
      apply sum_congr rfl
      intro atom ht
      rw [hardHBOrderRawAtom_fiber B hProd hMap ht,sum_map]
      let V := B.shorts.filter (fun s => B.shortProduct s = atom.2.1.1)
      let u := hardAssemblyOriginalFreeFactors atom
      let n := hardAssemblyAtomProduct atom
      let c := B.modulusCoefficient x atom.1
      let d := (hardBandResidueWeight atom.1 n : ℂ)-(hardBandPrincipalWeight atom.1 n : ℂ)
      let R (v : ℕ) := roughCoprimeWeight P v
      let A (s : HardHBOrderSixShort o) := (hardHBOrderedCoeff y j (pattern.ordered s u) : ℂ)
      change (∑ s ∈ V, F (atom.1,s,u)) =
        c*((((R atom.2.2.1 : ℂ)*(R atom.2.2.2.1 : ℂ)*(R atom.2.2.2.2 : ℂ))) *
          ((∑ s ∈ V, A s*(R (B.shortProduct s) : ℂ))*d))
      simp_rw [sum_mul,mul_sum]
      apply sum_congr rfl
      intro s hs
      obtain ⟨m,hm,hV⟩ := hardHBOrderMovingDomain_short_units B ht
      have hm' : B.shortProduct s = m := (mem_filter.mp hs).2.trans (congrArg Prod.fst hV)
      have hs' := (congrFun hProd s).symm.trans hm'
      have hEq : f (atom.1,s,u) = atom := by
        obtain ⟨qr,v,k₀,k₁,k₂⟩ := atom
        change v = (m,1,1,1) at hV
        subst v
        simp [f,u,hardHBOrderRawUnitAtom,hardAssemblyOriginalFreeFactors,hs']
      have hN : n = B.shortProduct s * (atom.2.2.1 * atom.2.2.2.1 * atom.2.2.2.2) := by
        obtain ⟨qr,v,k₀,k₁,k₂⟩ := atom
        change v = (m,1,1,1) at hV
        subst v
        simp [n,hardAssemblyAtomProduct,hardOriginalProduct,roughShortTupleProduct,hm'] <;> ac_rfl
      have hR : R n = R (B.shortProduct s)*R atom.2.2.1*R atom.2.2.2.1*R atom.2.2.2.2 := by
        rw [hN]
        exact hardHBOriginalCoprimeWeight_mul P _ _ _ _
      have hd : (hardHBPrimeDiscrepancy (atom.1.1*atom.1.2) n : ℂ) = d := by
        rw [show d = ((hardBandResidueWeight atom.1 n-hardBandPrincipalWeight atom.1 n : ℝ) : ℂ)
          from (Complex.ofReal_sub _ _).symm,hardHBPrimeDiscrepancy_eq_negTwo]
        rfl
      change c*(((hardHBOrderedCoeff y j (pattern.ordered s u) *
        R (hardAssemblyAtomProduct (f (atom.1,s,u))) : ℝ) : ℂ) *
        (hardHBPrimeDiscrepancy (atom.1.1*atom.1.2)
          (hardAssemblyAtomProduct (f (atom.1,s,u))) : ℂ)) = _
      rw [hEq,show hardAssemblyAtomProduct atom = n from rfl,hR,hd]
      dsimp only [A]
      push_cast
      ring
private def hardHBOrderLogSlotSelected (D : HardHBTriageCuts) (longLog : Bool) (l : List ℕ) : Prop :=
  if longLog then hardHBTypeIIIHasLongLog D l else ¬hardHBTypeIIIHasLongLog D l
private def hardHBOrderLogPositionCount (longLog : Bool) : ℕ := if longLog then 2 else 3
private def hardHBOrderLogPositionSets (o : Fin 4) (longLog : Bool) : Finset (Finset (Fin (o.val+2))) :=
  hardHBOrderZetaPatterns o (hardHBOrderLogPositionCount longLog)
private theorem hardHBOrderNoThreeZetaAtOrderThree
    (L : {L // L ∈ hardHBOrderLogPositionSets 0 false}) : False := by
  have hL : L.1.card = 3 := (mem_filter.mp L.2).2
  have hc := card_le_univ L.1
  rw [Fintype.card_fin] at hc
  change L.1.card ≤ 2 at hc
  omega
private def hardHBOrderChoosePosition (o : Fin 4) :
    (longLog : Bool) → {L // L ∈ hardHBOrderLogPositionSets o longLog} →
      HardHBOrderLogPattern o
  | true, L => .long (hardHBZetaSlotSplit L.1 (mem_filter.mp L.2).2 rfl)
  | false, L =>
      Fin.cases (motive := fun q : Fin 4 =>
        {L // L ∈ hardHBOrderLogPositionSets q false} → HardHBOrderLogPattern q)
        (fun L₀ => False.elim (hardHBOrderNoThreeZetaAtOrderThree L₀))
        (fun p L₁ => .short (hardHBZetaSlotSplit L₁.1 (mem_filter.mp L₁.2).2
          (by change p.val+1+2 = p.val+3; omega)) 0) o L
private theorem hardHBOrderChoosePosition_matches (o : Fin 4) (longLog : Bool)
    (L : {L // L ∈ hardHBOrderLogPositionSets o longLog}) (D : HardHBTriageCuts) (l : List ℕ) :
    (hardHBOrderChoosePosition o longLog L).matches D l ↔
      hardHBOrderLogSlotSelected D longLog l ∧ hardHBOrderLongZetaPattern D o l = L.1 := by
  cases longLog
  · induction o using Fin.cases with
    | zero => exact (hardHBOrderNoThreeZetaAtOrderThree L).elim
    | succ p =>
        change (_ ∧ ¬hardHBTypeIIIHasLongLog D l) ↔ (¬hardHBTypeIIIHasLongLog D l ∧ _)
        exact and_comm
  · change (_ ∧ hardHBTypeIIIHasLongLog D l) ↔ (hardHBTypeIIIHasLongLog D l ∧ _)
    exact and_comm
private def hardHBPlacedOrderEmbedding : Fin 4 ↪ Fin 6 where
  toFun := hardHBPlacedLongOrder
  inj' := fun a b h => Fin.ext (by
    have hl := congrArg Fin.val h
    change a.val+2 = b.val+2 at hl
    omega)
private theorem hardHBOrder_sum_threeLong_orders {R : Type*} [AddCommMonoid R]
    (D : HardHBTriageCuts) (n : ℕ) (longLog : Bool) (F : Fin 6 → List ℕ → R) :
    (∑ j : Fin 6, ∑ l ∈ (hardHBOrderedOrderSupport n j).filter (fun l =>
      hardHBThreeLongTypeIII D j l ∧ hardHBOrderLogSlotSelected D longLog l), F j l) =
      ∑ o : Fin 4, let j := hardHBPlacedLongOrder o
        ∑ l ∈ (hardHBOrderedOrderSupport n j).filter (fun l =>
          hardHBThreeLongTypeIII D j l ∧ hardHBOrderLogSlotSelected D longLog l), F j l := by
  let G (j : Fin 6) := ∑ l ∈ (hardHBOrderedOrderSupport n j).filter (fun l =>
    hardHBThreeLongTypeIII D j l ∧ hardHBOrderLogSlotSelected D longLog l), F j l
  let U := (univ : Finset (Fin 4)).map hardHBPlacedOrderEmbedding
  have hOpen (j : Fin 6) (hj : j ∉ U) : G j = 0 := by
    apply sum_eq_zero
    intro l hl
    have hm := mem_filter.mp hl
    have hJ := hardHBThreeLongFree_order_ge_three D hm.1 hm.2.1.2.2.1
    obtain ⟨o,_,he⟩ := mem_image.mp ((hardHBPlacedLongOrder_image_iff j).mpr hJ)
    exact (hj (mem_map.mpr ⟨o,mem_univ _,he⟩)).elim
  change (∑ j : Fin 6, G j) = ∑ o : Fin 4, G (hardHBPlacedLongOrder o)
  calc
    _ = ∑ j ∈ U, G j := (sum_subset (subset_univ U) (fun j _ hj => hOpen j hj)).symm
    _ = _ := by
      change (∑ j ∈ (univ : Finset (Fin 4)).map hardHBPlacedOrderEmbedding, G j) = _
      rw [sum_map]
      exact sum_congr rfl (fun _ _ => rfl)
private theorem hardHBOrder_sum_threeLong_positions {R : Type*} [AddCommMonoid R]
    (D : HardHBTriageCuts) (n : ℕ) (o : Fin 4) (longLog : Bool) (F : List ℕ → R) :
    let j := hardHBPlacedLongOrder o
    (∑ l ∈ (hardHBOrderedOrderSupport n j).filter (fun l =>
      hardHBThreeLongTypeIII D j l ∧ hardHBOrderLogSlotSelected D longLog l), F l) =
      ∑ L ∈ (hardHBOrderLogPositionSets o longLog).attach,
        ∑ l ∈ (hardHBOrderedOrderSupport n j).filter (fun l =>
          hardHBThreeLongTypeIII D j l ∧ (hardHBOrderChoosePosition o longLog L).matches D l), F l := by
  let j := hardHBPlacedLongOrder o
  let T := (hardHBOrderedOrderSupport n j).filter (fun l =>
    hardHBThreeLongTypeIII D j l ∧ hardHBOrderLogSlotSelected D longLog l)
  let U := hardHBOrderLogPositionSets o longLog
  have hT (l : List ℕ) (hl : l ∈ T) : hardHBOrderLongZetaPattern D o l ∈ U := by
    have h := mem_filter.mp hl
    cases longLog
    · exact hardHBOrderLongZetaPattern_mem_shortLog D h.1 h.2.1.2.2.1 h.2.2
    · exact hardHBOrderLongZetaPattern_mem_longLog D h.1 h.2.1.2.2.1 h.2.2
  let G (L : Finset (Fin (o.val+2))) := ∑ l ∈ T.filter (fun l => hardHBOrderLongZetaPattern D o l = L), F l
  change (∑ l ∈ T, F l) = _
  calc
    _ = ∑ L ∈ U, G L := hardHBOrder_sum_longZeta_cover D o _ T F hT
    _ = ∑ L ∈ U.attach, G L.1 := (sum_attach U G).symm
    _ = _ := by
      apply sum_congr rfl
      intro L hL
      apply sum_congr _ (fun _ _ => rfl)
      ext l
      simp only [T,mem_filter,hardHBOrderChoosePosition_matches]
      tauto
theorem hardHBSiftedPrefixPiece_selectedLog_eq_positions {Tag Short : Type*}
    (x Y a κ : ℝ) (B : HardHBOriginalLogBox Tag Short) (longLog : Bool) :
    hardHBSiftedPrefixPiece x Y B (fun n j l => let D := hardHBTriageCuts x a κ n
      hardHBThreeLongTypeIII D j l ∧ hardHBOrderLogSlotSelected D longLog l) =
      ∑ o : Fin 4, ∑ L ∈ (hardHBOrderLogPositionSets o longLog).attach,
        hardHBOrderedPatternPrefix x Y a κ B (hardHBOrderChoosePosition o longLog L) := by
  let N := Ioc ⌊x⌋₊ ⌊Y⌋₊
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let D (n : ℕ) := hardHBTriageCuts x a κ n
  let F (n : ℕ) (j : Fin 6) (l : List ℕ) : ℂ :=
    ((hardHBOrderedCoeff y j l*roughCoprimeWeight P n : ℝ) : ℂ) *
      hardHBPrimeKernel (B.modulusPairs x) (B.modulusCoefficient x) hardHBSiftedMarkGate n
  let J (n : ℕ) (o : Fin 4)
      (L : {L // L ∈ hardHBOrderLogPositionSets o longLog}) : ℂ :=
    let j := hardHBPlacedLongOrder o
    ∑ l ∈ (hardHBOrderedOrderSupport n j).filter (fun l =>
      hardHBThreeLongTypeIII (D n) j l ∧ (hardHBOrderChoosePosition o longLog L).matches (D n) l),
      F n j l
  rw [hardHBSiftedPrefixPiece]
  calc
    _ = ∑ n ∈ N, ∑ o : Fin 4, ∑ L ∈ (hardHBOrderLogPositionSets o longLog).attach, J n o L := by
      apply sum_congr rfl
      intro n hn
      calc
        _ = ∑ j : Fin 6, ∑ l ∈ (hardHBOrderedOrderSupport n j).filter (fun l =>
            hardHBThreeLongTypeIII (D n) j l ∧ hardHBOrderLogSlotSelected (D n) longLog l), F n j l := by
          apply sum_congr rfl
          intro j hj
          apply sum_congr _ (fun _ _ => rfl)
          ext l
          simp only [mem_filter] <;> rfl
        _ = ∑ o : Fin 4, let j := hardHBPlacedLongOrder o
            ∑ l ∈ (hardHBOrderedOrderSupport n j).filter (fun l =>
              hardHBThreeLongTypeIII (D n) j l ∧ hardHBOrderLogSlotSelected (D n) longLog l), F n j l :=
          hardHBOrder_sum_threeLong_orders (D n) n longLog (F n)
        _ = _ := by
          apply sum_congr rfl
          intro o ho
          exact hardHBOrder_sum_threeLong_positions (D n) n o longLog (F n (hardHBPlacedLongOrder o))
    _ = ∑ o : Fin 4, ∑ n ∈ N, ∑ L ∈ (hardHBOrderLogPositionSets o longLog).attach, J n o L := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro o ho
      calc
        _ = ∑ L ∈ (hardHBOrderLogPositionSets o longLog).attach, ∑ n ∈ N, J n o L := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro L hL
          unfold hardHBOrderedPatternPrefix
          apply sum_congr rfl
          intro n hn
          unfold J
          apply sum_congr _ (fun _ _ => rfl)
          ext l
          simp only [mem_filter] <;> rfl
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
theorem label_data (hx : 32 ≤ x) (A : Band) (j : ℕ) (f : ArithmeticFunction ℝ) (o : Fin 4) :
    let t := wuTailBoxExponent x (2^j)
    originalHardTypeIIILabelData x t (wuCofactorExponent κ t) 2
      ((block A x j f o).modulusPairs x) := by
  intro t p hp
  rw [pair_set] at hp
  obtain ⟨hq,hr⟩ := mem_product.mp hp
  obtain ⟨hb,_,hi,_,hqa⟩ := mark_data hq
  obtain ⟨hpr,h₃,h₅⟩ := (mem_filter.mp hb).2
  obtain ⟨hD,hodd⟩ := mem_filter.mp hr
  have hx₁ : 1 < x := by linarith
  have hu : (p.2 : ℝ) ≤ x^(wuCofactorExponent κ (wuMarkExponent x p.1)) := by
    refine ((Nat.le_floor_iff (rpow_nonneg (zero_lt_one.trans hx₁).le _)).mp
      (mem_Icc.mp hD).2).trans (rpow_le_rpow_of_exponent_le hx₁.le ?_)
    unfold wuCofactorExponent κ Uniform.level
    linarith only [hqa,A.narrow]
  have hq₂ : 2 ≠ p.1 := by
    intro he
    rw [← he] at h₃
    norm_num at h₃
    linarith
  have hq' := (Nat.coprime_primes Nat.prime_two hpr).mpr hq₂
  obtain ⟨hlo,hhi,hweight⟩ := wuTailBoxExponent_label hx₁ (le_refl κ)
    (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2 h₃.le h₅ hu
  exact ⟨hpr,(mem_Icc.mp hD).1,Nat.coprime_mul_iff_right.mpr ⟨hq',hodd.symm⟩,
    hlo,hhi,hweight.trans (le_mul_of_one_le_left (rpow_nonneg (zero_lt_one.trans hx₁).le _)
      (by norm_num))⟩
theorem first_range {p : ℕ × ℕ} (hp : p ∈ (block A x j f o).modulusPairs x) :
    p.1 ∈ Ioc (2^j) (2*2^j) := by
  rw [pair_set] at hp
  exact (mark_data (mem_product.mp hp).1).2.2.1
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
theorem short_cap {A : Band} {x : ℝ} {j : ℕ} {f : ArithmeticFunction ℝ} {o : Fin 4}
    (hx : 0 ≤ x) {m : ℕ} (hm : m ∈ (block A x j f o).shortProducts) :
    0 < m ∧ (m : ℝ) ≤ x^κ := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
  exact (hardHBPrimeShortCut_iff hx).mp (mem_filter.mp hs).2
theorem geometry {x : ℝ} (hx : 1 ≤ x) (A : Band) (j : ℕ) (f : ArithmeticFunction ℝ) (o : Fin 4) :
    OriginalHardHBLogGeometry x (cutoff x j) κ 2 (block A x j f o) := by
  have hx₀ := zero_le_one.trans hx
  refine ⟨?_,?_,?_,?_⟩
  · simp [block]
  · intro m hm
    have h := short_cap hx₀ hm
    exact ⟨h.1,h.2.trans (le_mul_of_one_le_left (rpow_nonneg hx₀ _) (by norm_num))⟩
  · intro i
    exact (Nat.floor_le (show 0 ≤ 2*x by positivity)).trans (by linarith only [hx])
  · intro i
    have h := Nat.lt_floor_add_one (x^(1-2*cutoff x j))
    exact (half_le_self (rpow_nonneg hx₀ _)).trans h.le
end H1Tail.Flow.PrimeBox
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


noncomputable section
open Finset Filter Real H1Tail.TypeIII H1Tail.Flow H1Tail.Flow.PrimeBox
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


private theorem rough_coprime_complex (P n : ℕ) :
    (roughCoprimeWeight P n : ℂ) = if n.Coprime P then 1 else 0 := by
  unfold roughCoprimeWeight
  split_ifs <;> norm_num

/- For a single box choose the truncation after fixing its coefficients.
   This does not change the uniform integer C or the exponent b. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5500000 in
private theorem use_moving_at {Tag Short : Type*} (longLog : Bool)
    (x : ℝ) (hx32 : 32 ≤ x) (C b : ℕ)
    (hc : ∀ s:ℕ,Nat.find (ShortMoving127.cost longLog 3 b x s) ≤ C) :
      ∀ (Y t d a₀ a : ℝ) (hx : 1 ≤ x), x ≤ Y → Y ≤ 2*x →
      1/3 ≤ t → t ≤ 2/5 → d ≤ (2-4*t)/3-κ → a₀ ≤ t+κ/25 →
      1/3 ≤ a → a ≤ 2/5 →
      ∀ (B : HardHBOriginalLogBox Tag Short) (Q : ℕ),
      let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
      (∀ w ∈ B.modulusPairs x, w.1 ∈ Ioc Q (2*Q)) →
      originalHardTypeIIILabelData x t d 2 (B.modulusPairs x) →
      OriginalHardHBLogGeometry x a₀ κ 2 B →
      (∀ w ∈ B.modulusPairs x, ∀ m ∈ B.shortProducts, ∀ n : ℕ, n ≠ 0 → m ∣ n →
        ‖B.modulusCoefficient x w‖*‖B.shortCoefficient P m‖ ≤
          (20*(Real.log x)^(if longLog then (0:ℕ) else 1))*(n.divisors.card : ℝ)^b) →
      ‖∑ z ∈ ((hardHBBoxDomain x B).filter (hardOriginalGate x Y B.lo B.hi B.weak B.strict)).filter
        (hardHBMovingAxisGate a), hardHBBoxAtom x B longLog z‖ ≤ (C:ℝ)*x/(Real.log x)^3 := by
  have hout := ShortMoving127.pointwise longLog 3 b (x:=x) (by linarith only [hx32]) C hc
  cases longLog <;> simp only [Bool.false_eq_true,if_false,if_true] at hout ⊢
  all_goals
    intro Y t d a₀ a hx hXY hY ht ht' hd ha₀ ha ha' B Q hW hShape hGeo hCof
    let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
    have hPair (p : ℕ×ℕ) (hp : p ∈ B.modulusPairs x) :=
      And.intro (hW p hp) (hShape p hp)
    have hRange (i : Fin 3) := And.intro (hGeo.upper i) (hGeo.lower i)
    have hWidth : κ/25 = (1/50000000:ℝ) := by norm_num [κ]
    have ha₀' : a₀ ≤ t+1/50000000 := hWidth ▸ ha₀
    have hCap (p : ℕ×ℕ) (hp : p ∈ B.modulusPairs x) (m : ℕ) (hm : m ∈ B.shortProducts) :=
      hCof p hp m hm m (hGeo.short m hm).1.ne' (dvd_refl m)
    have hShortSupport (m : ℕ) (hm : ¬m.Coprime P) : B.shortCoefficient P m = 0 := by
      unfold HardHBOriginalLogBox.shortCoefficient
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [(Finset.mem_filter.mp hs).2,rough_coprime_complex,if_neg hm,mul_zero]
    have hs := hout Y t d a₀ a hx hXY hY ht ht' hd ha₀' ha ha'
      (B.modulusPairs x) B.shortProducts (B.modulusCoefficient x) (B.shortCoefficient P)
      Q B.lo B.hi B.weak B.strict B.logAxis hPair hGeo.order hGeo.short hRange hCap
      (by
        intro m hm
        apply hShortSupport
        intro h
        apply hm
        change m.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x)) at h
        rw [rough_product_eq] at h
        first
        | exact h
        | convert h using 4 <;> congr! <;> exact Subsingleton.elim _ _)
    try dsimp only at hs
    rw [← mul_div_assoc] at hs
    convert hs using 1
    congr 1
    apply Finset.sum_congr
    · ext p
      simp only [hardHBBoxDomain,hardOriginalDomain,Finset.mem_filter]
      rfl
    · intro p _
      simp only [P,hardHBBoxAtom,hardHBMovingAxisLogWeight,hardOriginalAtomWeight,
        hardAssemblyAtomProduct,hardOriginalProduct,roughShortTupleProduct,
        hardAssemblyOriginalFreeFactors,rough_coprime_complex,rough_product_eq,roughSiftingThreshold,
        Bool.false_eq_true,if_false,if_true] <;> congr! <;> exact Subsingleton.elim _ _

end TailShortMoving

namespace H1Tail.Flow.PrimeBox
open TailShortMoving

/- The two coefficient envelopes have the same exponent. The slot
   selects just one of them, so there is no triangle loss between modes. -/
private theorem moving_at (x:ℝ) (hx:32≤x) (C:ℕ)
    (hc:∀ L:Bool,∀ b:Fin 10,∀ s:ℕ,Nat.find (ShortMoving127.cost L 3 b.val x s)≤C) (o:Fin 4) :
      ∀ (A : Band) (j : ℕ) (f : ArithmeticFunction ℝ), BoundedOne f →
      ∀ Y ∈ Set.Icc x (2*x), ∀ slot : Option (Fin o.val),
        let B := block A x j f o
        ‖∑ z ∈ hardHBOrderMovingDomain x Y (cutoff x j) B,
          hardHBWuMovingAtom x B slot z‖ ≤ (C:ℝ)*x/(log x)^3 := by
  let b := o.val+3+o.val
  have hb : b < 10 := by have hi := o.isLt; dsimp only [b]; omega
  have hLx := use_moving_at (Tag := HardHBOriginalMarkedSieveTag 0)
    (Short := HardHBOrderSixShort o) true x hx C b (hc true ⟨b,hb⟩)
  have hSx := use_moving_at (Tag := HardHBOriginalMarkedSieveTag 0)
    (Short := HardHBOrderSixShort o) false x hx C b (hc false ⟨b,hb⟩)
  intro A j f hf Y hY slot B
  let a := cutoff x j
  let t := wuTailBoxExponent x (2^j)
  let d := wuCofactorExponent κ t
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ := zero_le_one.trans hx₁
  have ht := wuTailBoxExponent_mem x (2^j)
  obtain ⟨ha,ha',ha₀⟩ := cut_bounds x j
  have hG := geometry hx₁ A j f o
  have hlabel := label_data hx A j f o
  have hMod (w : ℕ × ℕ) (hw : w ∈ B.modulusPairs x) :
      ‖B.modulusCoefficient x w‖ ≤ 1*((w.1*w.2).divisors.card : ℝ)^0 := by
    rw [pow_zero,one_mul]
    exact coefficient_le_one hf hw
  have hFirst (w : ℕ × ℕ) (hw : w ∈ B.modulusPairs x) :
      w.1 ∈ Ioc (2^j) (2*2^j) := first_range hw
  cases slot with
  | none =>
    refine hLx Y t d a a hx₁ hY.1 hY.2 ht.1 ht.2 le_rfl ha₀ ha ha'
      B (2^j) hFirst hlabel hG ?_
    intro w hw m hm n hn hmn
    have h := hardHBOriginalOrderSix_mul_envelope B x y P 0 zero_le_one hMod w hw
      (short_cap hx₀ hm).1 hn hmn
    change ‖B.modulusCoefficient x w‖*‖B.shortCoefficient P m‖ ≤ _ at h
    change ‖B.modulusCoefficient x w‖*‖B.shortCoefficient P m‖ ≤ _
    simpa only [if_true,pow_zero,mul_one,b] using h
  | some i =>
    let D := B.orderSixShortLog y i
    have hG' : OriginalHardHBLogGeometry x a κ 2 D := ⟨hG.order,hG.short,hG.upper,hG.lower⟩
    refine hSx Y t d a a hx₁ hY.1 hY.2 ht.1 ht.2 le_rfl ha₀ ha ha'
      D (2^j) hFirst hlabel hG' ?_
    intro w hw m hm n hn hmn
    have hm' : m ∈ B.shortProducts := hm
    have h := short_cap hx₀ hm'
    change ‖B.modulusCoefficient x w‖*‖D.shortCoefficient P m‖ ≤ _
    simpa only [Bool.false_eq_true,if_false,pow_one,pow_zero,one_mul,mul_one,b,D]
      using hardHBOrderSixShortLog_mul_envelope hx₁
      (by norm_num [κ] : κ ≤ 1) zero_le_one B y P 0 i w (hMod w hw) h.1 h.2 hn hmn

private theorem positions_at (x:ℝ) (hx:32≤x) (C:ℕ)
    (hc:∀ L:Bool,∀ b:Fin 10,∀ s:ℕ,Nat.find (ShortMoving127.cost L 3 b.val x s)≤C) (o:Fin 4) :
      ∀ (A : Band) (j : ℕ) (f : ArithmeticFunction ℝ), BoundedOne f →
      ∀ Y ∈ Set.Icc x (2*x), ∀ pattern : HardHBOrderLogPattern o,
        ‖hardHBOrderedPatternPrefix x Y (cutoff x j) κ (block A x j f 0) pattern‖ ≤
          (C:ℝ)*x/(log x)^3 := by
  have h := moving_at x hx C hc o
  have hx₁ : 1≤x := by linarith only [hx]
  intro A j f hf Y hY p
  let B := block A x j f o
  obtain ⟨ha,ha',_⟩ := cut_bounds x j
  change ‖hardHBOrderedPatternPrefix x Y (cutoff x j) κ B p‖ ≤ _
  rw [hardHBOrderedPatternPrefix_eq_movingSum B p hx₁ hY.1 hY.2 ha ha'
    (by norm_num [κ] : κ ≤ 1/5) rfl rfl rfl rfl rfl rfl]
  refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖) ?_)) (h A j f hf Y hY p.logShort)
  apply sum_congr rfl
  intro z hz
  have hg := (mem_filter.mp (mem_filter.mp hz).1).2
  have hn : 0 < hardAssemblyAtomProduct z := by
    exact_mod_cast (zero_le_one.trans hx₁).trans_lt hg.1.1
  exact hardHBWuOrderedPatternAtom_eq_moving x B rfl rfl rfl p z hn

end H1Tail.Flow.PrimeBox

noncomputable section
open Filter Finset Real H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox H1Tail.TypeIII
open H1ShellCounts H1Transfer TwinH2 H1AWu
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators

open TailShortMoving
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
theorem fixedShortMode_positions {Tag Short : Type*} (x Y a κ : ℝ)
    (B : HardHBOriginalLogBox Tag Short) (longLog : Bool) (o : Fin 4) :
    let j := hardHBPlacedLongOrder o
    (∑ n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊,
      ∑ l ∈ (hardHBOrderedOrderSupport n j).filter (fun l =>
        hardHBThreeLongTypeIII (hardHBTriageCuts x a κ n) j l ∧
          hardHBOrderLogSlotSelected (hardHBTriageCuts x a κ n) longLog l),
      ((hardHBOrderedCoeff ⌊(2*x)^(1/6:ℝ)⌋₊ j l *
        roughCoprimeWeight (roughSiftingPrimeProduct (roughSiftingThreshold x)) n : ℝ) : ℂ) *
        hardHBPrimeKernel (B.modulusPairs x) (B.modulusCoefficient x) hardHBSiftedMarkGate n) =
      ∑ L ∈ (hardHBOrderLogPositionSets o longLog).attach,
        hardHBOrderedPatternPrefix x Y a κ B (hardHBOrderChoosePosition o longLog L) := by
  classical
  intro j
  let N := Ioc ⌊x⌋₊ ⌊Y⌋₊
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let D (n : ℕ) := hardHBTriageCuts x a κ n
  let F (n : ℕ) (l : List ℕ) : ℂ :=
    ((hardHBOrderedCoeff y j l*roughCoprimeWeight P n : ℝ) : ℂ) *
      hardHBPrimeKernel (B.modulusPairs x) (B.modulusCoefficient x) hardHBSiftedMarkGate n
  let J (n : ℕ) (L : {L // L ∈ hardHBOrderLogPositionSets o longLog}) : ℂ :=
    ∑ l ∈ (hardHBOrderedOrderSupport n j).filter (fun l =>
      hardHBThreeLongTypeIII (D n) j l ∧ (hardHBOrderChoosePosition o longLog L).matches (D n) l),
      F n l
  calc
    _ = ∑ n ∈ N, ∑ L ∈ (hardHBOrderLogPositionSets o longLog).attach, J n L := by
      apply sum_congr rfl
      intro n _
      exact hardHBOrder_sum_threeLong_positions (D n) n o longLog (F n)
    _ = ∑ L ∈ (hardHBOrderLogPositionSets o longLog).attach, ∑ n ∈ N, J n L := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro L _
      unfold hardHBOrderedPatternPrefix
      apply sum_congr rfl
      intro n _
      exact sum_congr rfl (fun _ _ => rfl)

theorem fixedShortMode_zero {Tag Short : Type*} (x Y a κ : ℝ)
    (B : HardHBOriginalLogBox Tag Short) (longLog : Bool) (j : Fin 6)
    (hj : j.val+1<3) :
    (∑ n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊,
      ∑ l ∈ (hardHBOrderedOrderSupport n j).filter (fun l =>
        hardHBThreeLongTypeIII (hardHBTriageCuts x a κ n) j l ∧
          hardHBOrderLogSlotSelected (hardHBTriageCuts x a κ n) longLog l),
      ((hardHBOrderedCoeff ⌊(2*x)^(1/6:ℝ)⌋₊ j l *
        roughCoprimeWeight (roughSiftingPrimeProduct (roughSiftingThreshold x)) n : ℝ) : ℂ) *
        hardHBPrimeKernel (B.modulusPairs x) (B.modulusCoefficient x) hardHBSiftedMarkGate n) = 0 := by
  classical
  apply sum_eq_zero
  intro n _
  apply sum_eq_zero
  intro v hv
  have h := mem_filter.mp hv
  exact (hj.not_ge (hardHBThreeLongFree_order_ge_three
    (hardHBTriageCuts x a κ n) h.1 h.2.1.2.2.1)).elim

-- This is a termwise signed sum identity, not a bound on an unlabelled order aggregate.
/- With the logarithm in a long slot we choose two other positions.
   With the logarithm in a short slot we choose three. -/
private theorem pattern_count (o : Fin 4) (mode : Bool) :
    (hardHBOrderLogPositionSets o mode).card ≤ 10 := by
  classical
  have eq : hardHBOrderLogPositionSets o mode =
      Finset.powersetCard (hardHBOrderLogPositionCount mode)
        (univ : Finset (Fin (o.val+2))) := by
    ext L
    simp only [hardHBOrderLogPositionSets, hardHBOrderZetaPatterns, mem_filter,
      mem_powerset, Finset.mem_powersetCard]
  rw [eq, Finset.card_powersetCard, card_univ, Fintype.card_fin]
  fin_cases o <;> cases mode <;> decide

/- All admissible position sets are subsets of at most five zeta
   slots. Orders one and two have no three-long contribution. -/
private theorem fixed_at (x:ℝ) (hx:32≤x) (C:ℕ)
    (hc:∀ L:Bool,∀ b:Fin 10,∀ s:ℕ,Nat.find (ShortMoving127.cost L 3 b.val x s)≤C) (longLog:Bool) :
    ∀ (A : Band) (j₀ : ℕ) (w : ArithmeticFunction ℝ),
      BoundedOne w → ∀ Y ∈ Set.Icc x (2*x), ∀ j : Fin 6,
      let a := cutoff x j₀
      let B := block A x j₀ w 0
      ‖    (∑ n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊,
      ∑ l ∈ (hardHBOrderedOrderSupport n j).filter (fun l =>
        hardHBThreeLongTypeIII (hardHBTriageCuts x a κ n) j l ∧
          hardHBOrderLogSlotSelected (hardHBTriageCuts x a κ n) longLog l),
      ((hardHBOrderedCoeff ⌊(2*x)^(1/6:ℝ)⌋₊ j l *
        roughCoprimeWeight (roughSiftingPrimeProduct (roughSiftingThreshold x)) n : ℝ) : ℂ) *
        hardHBPrimeKernel (B.modulusPairs x) (B.modulusCoefficient x) hardHBSiftedMarkGate n)‖ ≤ 32*(C:ℝ)*x/(log x)^3 := by
  classical
  have hx32 := hx
  have hx : 1≤x := by linarith only [hx32]
  intro A j₀ w hw Y hY j
  let U := (C:ℝ)*x/(log x)^3
  let a := cutoff x j₀
  let B := block A x j₀ w 0
  have hx₀ := zero_le_one.trans hx
  have hlog := log_nonneg hx
  have hU : 0 ≤ U := by unfold U; positivity
  change ‖    (∑ n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊,
      ∑ l ∈ (hardHBOrderedOrderSupport n j).filter (fun l =>
        hardHBThreeLongTypeIII (hardHBTriageCuts x a κ n) j l ∧
          hardHBOrderLogSlotSelected (hardHBTriageCuts x a κ n) longLog l),
      ((hardHBOrderedCoeff ⌊(2*x)^(1/6:ℝ)⌋₊ j l *
        roughCoprimeWeight (roughSiftingPrimeProduct (roughSiftingThreshold x)) n : ℝ) : ℂ) *
        hardHBPrimeKernel (B.modulusPairs x) (B.modulusCoefficient x) hardHBSiftedMarkGate n)‖ ≤ _
  by_cases hj : j.val+1<3
  · rw [fixedShortMode_zero x Y a κ B longLog j hj,norm_zero]
    positivity
  · have hJ : 3≤j.val+1 := by omega
    obtain ⟨o,_,he⟩ := mem_image.mp ((hardHBPlacedLongOrder_image_iff j).mpr hJ)
    rw [← he, fixedShortMode_positions]
    have hBound (pattern : HardHBOrderLogPattern o) :
        ‖hardHBOrderedPatternPrefix x Y a κ B pattern‖ ≤ U :=
      positions_at x hx32 C hc o A j₀ w hw Y hY pattern
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _L ∈ (hardHBOrderLogPositionSets o longLog).attach,U :=
        sum_le_sum (fun L _ => hBound (hardHBOrderChoosePosition o longLog L))
      _ ≤ 10*U := by
        rw [sum_const,nsmul_eq_mul,card_attach]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast pattern_count o longLog) hU
      _ ≤ 32*U := mul_le_mul_of_nonneg_right (by norm_num) hU
      _ = _ := by unfold U; ring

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
    · simp only [if_pos h]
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

private theorem short_fixed_selector (A : Band) {x Y : ℝ} (hx : 32≤x)
    (hXY : x≤Y) (j : ℕ) (f : ArithmeticFunction ℝ) (o : Fin 6) (longLog:Bool) :
    hardHBSiftedPrefixPiece x Y (block A x j f 0) (fun n k v=>
      k=o∧hardHBThreeLongTypeIII (hardHBTriageCuts x (cutoff x j) κ n) k v∧
        hardHBOrderLogSlotSelected (hardHBTriageCuts x (cutoff x j) κ n) longLog v) =
    hardHBSiftedPrefixPiece x Y (block A x j f 0) (fun n k v=>
      (k=o∧¬balanced x j n v∧¬dominant x j n v∧short x j n v)∧
        (if longLog then ⌊(n:ℝ)^(1-2*cutoff x j)⌋₊<v[v.length-1]!
          else ¬(⌊(n:ℝ)^(1-2*cutoff x j)⌋₊<v[v.length-1]!))) := by
  classical
  apply replace_filter
  intro k hk o' l hl hn
  obtain ⟨ha,ha',_⟩ := cut_bounds x j
  have hx₀ : 0≤x := by linarith only [hx]
  have hk' := (hardHBPrime_mem_shell_floor_iff hx₀ (hx₀.trans hXY)).mp hk
  let D := hardHBTriageCuts x (cutoff x j) κ k
  have hType : hardHBThreeLongTypeIII D o' l ↔
      ¬balanced x j k l∧¬dominant x j k l∧short x j k l := by
    constructor
    · intro h
      exact ⟨h.1,h.2.1,(Finset.mem_Icc.mp h.2.2.2).2⟩
    · rintro ⟨hB,hI,hS⟩
      have hCases := hardHBOrdered_nonzero_trichotomy (κ := κ) hx ha ha' hk'.1 hl hn
      rcases hCases with h | h | h | h
      · exact (hB h).elim
      · exact (hI h).elim
      · exact h
      · exact (not_lt_of_ge hS h.2.2.2).elim
  have hlen : l.length=2*(o'.val+1) := (mem_hardHBOrderedFactors_iff.mp hl).2.1
  have hi : l.length-1∈range l.length := mem_range.mpr (by omega)
  have hlog : hardHBTypeIIIHasLongLog D l ↔ ⌊(k:ℝ)^(1-2*cutoff x j)⌋₊<l[l.length-1]! := by
    simp only [D,hardHBTypeIIIHasLongLog,hardHBLongIndices,mem_filter,hi,true_and,
      hardHBTriageCuts,hardHBFactorAt]
  change (o'=o∧hardHBThreeLongTypeIII D o' l∧hardHBOrderLogSlotSelected D longLog l) ↔ _
  rw [hType]
  cases longLog <;> simp only [hardHBOrderLogSlotSelected,Bool.false_eq_true,if_false,if_true,hlog,and_assoc]


private theorem short_fixed_sector_value (A : Band) {x Y : ℝ} (j : ℕ)
    (f : ArithmeticFunction ℝ) (o : Fin 6) (longLog : Bool) :
    let a := cutoff x j
    let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
    let G : ArithmeticFunction ℝ := BombieriVinogradov.VaughanIdentity.moebiusHead ⌊(2*x)^(1/6:ℝ)⌋₊
    let F := List.replicate (o.val+1) G ++ List.replicate o.val (ζ:ArithmeticFunction ℝ) ++ [ArithmeticFunction.log]
    let S (k:ℕ) (v:List ℕ) :=
      (¬((range v.length).powerset.filter (fun I =>
        ⌈(k:ℝ)^a⌉₊≤I.prod (fun z=>v[z]!)∧I.prod (fun z=>v[z]!)≤⌊(k:ℝ)^(1-a)⌋₊)).Nonempty ∧
        (¬∃ z∈range v.length,⌊(k:ℝ)^(1-a)⌋₊<v[z]!)) ∧
        (((range v.length).filter (fun z=>v[z]!≤⌊(k:ℝ)^(1-2*a)⌋₊)).prod
          (fun z=>v[z]!)≤⌊x^(1/2000000:ℝ)⌋₊)∧(if longLog then ⌊(k:ℝ)^(1-2*a)⌋₊<v[v.length-1]! else ¬(⌊(k:ℝ)^(1-2*a)⌋₊<v[v.length-1]!))
    hardHBSiftedPrefixPiece x Y (block A x j f 0)
      (fun n k v=>(k=o∧¬balanced x j n v∧¬dominant x j n v∧short x j n v)∧(if longLog then ⌊(n:ℝ)^(1-2*cutoff x j)⌋₊<v[v.length-1]! else ¬(⌊(n:ℝ)^(1-2*cutoff x j)⌋₊<v[v.length-1]!))) =
    ((∑ k∈(Ioc ⌊x⌋₊ ⌊Y⌋₊).filter (fun n=>n.Coprime P),
        (∑ L∈(factorTuples (2*(o.val+1)) k).filter (S k),
          hardHBOrderedSign o * (F.zipWith (fun (g:ArithmeticFunction ℝ) n=>g n) L).prod) *
          kernel A x j f k : ℝ) : ℂ) := by
  classical
  dsimp only
  rw [hardHBSiftedPrefixPiece,Complex.ofReal_sum,Finset.sum_filter]
  refine sum_congr rfl fun k hk=>?_
  by_cases h:k.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x))
  · simp only [roughCoprimeWeight,if_pos h,mul_one,kernel_eq]
    rw [Finset.sum_eq_single o]
    · simp only [eq_self,true_and,←Finset.sum_mul,←Complex.ofReal_sum,Complex.ofReal_mul]
      apply congrArg (fun v:ℝ=>(v:ℂ)*(kernel A x j f k:ℂ))
      refine sum_congr ?_ (fun _ _=>rfl)
      ext l
      simp only [mem_filter,hardHBOrderedOrderSupport,tuples_eq,short]
      rw [short_factors]
      simp only [κ,balanced,dominant,and_assoc,hardHBTypeIIBalancedSubsets,hardHBTypeIDominant,
        hardHBTriageCuts,hardHBIndexedProduct,hardHBFactorAt]
      rfl
    · intro k' _ hk'
      simp [hk']
    · simp
  · simp only [roughCoprimeWeight,if_neg h,mul_zero,Complex.ofReal_zero,zero_mul,Finset.sum_const_zero]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
theorem short127_fixed_order :
  ∀ x:ℝ,32≤x→∀ t:Bool,∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→
  ∀ C:ℕ,(∀ L:Bool,∀ b:Fin 10,∀ s:ℕ,Nat.find (ShortMoving127.cost L 3 b.val x s)≤C)→
  let l:ℝ:=(2-4*a)/3-1/1000000
  let Q:=(Icc 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>
    let r:ℝ:=q
    Nat.Prime q∧x<r^3∧r^5≤(2*x)^2∧2*x<r^3∧r^5≤x^2∧a<log r/log x∧log r/log x≤b
  ∀ w:ArithmeticFunction ℝ,(∀ n,|w n|≤1)→(∀ n,w n≠0→n.Coprime 2)→
  let z:=x^(1/log (log x))
  let Z:=((range (⌊z⌋₊+1)).filter fun p:ℕ=>Nat.Prime p∧(p:ℝ)<z).prod id
  let B(j k:ℕ):ℝ:=∑ q∈Q.filter (fun q=>Nat.log 2 (q-1)=j),∑ n∈Icc 1 ⌊x^l⌋₊,w n*
    ((if q*n∣k+2 then 1 else 0)-(if k.Coprime (q*n) then 1/(↑(Nat.totient (q*n)):ℝ) else 0))
  let Y:=⌊(2*x)^(1/6:ℝ)⌋₊
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤Y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
  let E:ℕ→ℕ→Finset (List ℕ):=Nat.rec (fun n=>if n=1 then {[]} else ∅)
    (fun _ f n=>n.divisorsAntidiagonal.biUnion (fun d=>(f d.2).image (List.cons d.1)))
  let F (i:ℕ):List (ArithmeticFunction ℝ):=List.replicate i G++List.replicate (i-1) (ζ : ArithmeticFunction ℝ)++[ArithmeticFunction.log]
  let α (j:ℕ):ℝ:=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50)
  let R (i j k:ℕ):ℝ:=∑ v∈(E (F i).length k).filter (fun v=>
    let S:=range v.length;let u:=⌊(k:ℝ)^(1-α j)⌋₊
    (¬(∃ I⊆S,⌈(k:ℝ)^(α j)⌉₊≤I.prod (fun z=>v[z]!)∧I.prod (fun z=>v[z]!)≤u)∧¬(∃ z∈S,u<v[z]!)∧((S.filter (fun z=>v[z]!≤⌊(k:ℝ)^(1-2*α j)⌋₊)).prod (fun z=>v[z]!))≤⌊x^(1/2000000:ℝ)⌋₊)∧decide (⌊(k:ℝ)^(1-2*α j)⌋₊<v[v.length-1]!)=t
),((F i).zipWith (fun (g:ArithmeticFunction ℝ) n=>g n) v).prod
  ∀ y∈Icc ⌊x⌋₊ ⌊2*x⌋₊,∀ j i:ℕ,i∈Icc 1 6→|∑ k∈Ioc ⌊x⌋₊ y,if k.Coprime Z then R i j k*B j k else 0|≤32*(C:ℝ)*x/(log x)^3 := by
  classical
  intro x hx longLog a b ha hab hbb hn C hc
  let A : Band := ⟨a,b,ha,hab,hbb.trans (by norm_num),hn⟩
  have hBound := fixed_at x hx C hc longLog
  intro l Q₀ w hw hOdd z Z fullKernel Y G E F αAt R y hy j i hi
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ : 0≤x := zero_le_one.trans hx₁
  rcases nat_endpoint_cases hx₀ y hy with hem | hyR
  · rw [hem,Finset.sum_empty,abs_zero]
    exact div_nonneg (mul_nonneg (by positivity) hx₀) (pow_nonneg (Real.log_nonneg hx₁) _)
  let o : Fin 6 := ⟨i-1,by have hi' := Finset.mem_Icc.mp hi; omega⟩
  have ho : o.val=i-1 := rfl
  have hval : o.val+1=i := by
    rw [ho]
    have hi' := (Finset.mem_Icc.mp hi).1
    omega
  have hLen : i+(i-1)+1=2*i := by
    have hi' := (Finset.mem_Icc.mp hi).1
    omega
  have hFlen : (F i).length = 2 * i := by
    simpa only [F,List.length_append,List.length_replicate,List.length_singleton] using hLen
  let Q := Q₀.filter (fun q => Nat.log 2 (q-1)=j)
  let α := αAt j
  let S (k:ℕ) (v:List ℕ) : Prop :=
    (¬((range v.length).powerset.filter (fun I =>
      ⌈(k:ℝ)^α⌉₊≤I.prod (fun z=>v[z]!)∧I.prod (fun z=>v[z]!)≤⌊(k:ℝ)^(1-α)⌋₊)).Nonempty ∧
      (¬∃ z∈range v.length,⌊(k:ℝ)^(1-α)⌋₊<v[z]!)) ∧
      (((range v.length).filter (fun z=>v[z]!≤⌊(k:ℝ)^(1-2*α)⌋₊)).prod
        (fun z=>v[z]!)≤⌊x^(1/2000000:ℝ)⌋₊)∧(if longLog then ⌊(k:ℝ)^(1-2*α)⌋₊<v[v.length-1]! else ¬(⌊(k:ℝ)^(1-2*α)⌋₊<v[v.length-1]!))
  have hQ (q : ℕ) (hq : q∈Q) : (q:ℝ)^5≤x^2 ∧ 2*x<(q:ℝ)^3 := by
    have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    exact ⟨h.2.2.2.2.1,h.2.2.2.1⟩
  have old := hBound A j w (show BoundedOne w from hw) (y:ℝ) hyR o
  have eSel :
      (let B := block A x j w 0
       let a := cutoff x j
       (∑ n∈Ioc ⌊x⌋₊ ⌊(y:ℝ)⌋₊,∑ l∈(hardHBOrderedOrderSupport n o).filter (fun l=>
         hardHBThreeLongTypeIII (hardHBTriageCuts x a κ n) o l∧hardHBOrderLogSlotSelected
           (hardHBTriageCuts x a κ n) longLog l),
         ((hardHBOrderedCoeff ⌊(2*x)^(1/6:ℝ)⌋₊ o l*roughCoprimeWeight
           (roughSiftingPrimeProduct (roughSiftingThreshold x)) n:ℝ):ℂ) *
           hardHBPrimeKernel (B.modulusPairs x) (B.modulusCoefficient x) hardHBSiftedMarkGate n)) =
        hardHBSiftedPrefixPiece x (y:ℝ) (block A x j w 0) (fun n k l=>k=o∧
          hardHBThreeLongTypeIII (hardHBTriageCuts x (cutoff x j) κ n) k l ∧
          hardHBOrderLogSlotSelected (hardHBTriageCuts x (cutoff x j) κ n) longLog l) := by
    rw [hardHBSiftedPrefixPiece]
    apply sum_congr rfl
    intro n _
    symm
    rw [Finset.sum_eq_single o]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  replace old := (congrArg (fun v : ℂ => ‖v‖) eSel).ge.trans old
  have he := short_fixed_sector_value A (x:=x) (Y:=(y:ℝ)) j w o longLog
  dsimp only at he
  rw [short_fixed_selector A hx hyR.1 j w o longLog,he,Complex.norm_real,Real.norm_eq_abs] at old
  rw [compare A x (y:ℝ) j w] at old
  have hb := signed_slot_log_A3 (l:=l) hx₀ hyR.1 hyR.2 Q hQ w hOdd o Z (32*(C:ℝ)) S
    (by simpa only [S,l,Q,Q₀,α,αAt,z,Z,cutoff,wuTailBoxExponent,wuMarkExponent,κ,A,
       factorTuples,hardHBOrderedSign,BombieriVinogradov.VaughanIdentity.moebiusHead,
       BombieriVinogradov.VaughanIdentity.truncateLE,one_div] using old)
  have hpred : i - 1 + 1 = i := by simpa only [ho] using hval
  simp only [R]
  rw [hFlen]
  simp_rw [S,balanced_subset_iff] at hb
  cases longLog <;>
    simpa only [l,Q,Q₀,α,αAt,Z,z,fullKernel,Y,G,E,F,hval,ho,hpred,Nat.floor_natCast,
      and_assoc,Bool.false_eq_true,if_false,if_true,decide_eq_true_eq,decide_eq_false_iff_not] using hb

end TailLambdaReturn
end
end

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2_H1_R1.H2 :=
  TailLambdaReturn.short127_fixed_order
