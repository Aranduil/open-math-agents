import OMAReductions.R_Erdos979_erdos_979_R1
import Mathlib

-- Credit: @Qwert-ly
-- Parent reduction by @sntntHb
-- Adapted from KitaKen1/erdos-979-k3 at 930fcc877fa4a2b4fc7c59614cbbab04a6d834ca
-- Copyright (c) 2026 Kenta Kitamura. All rights reserved.
-- Authors: Kenta Kitamura, OpenAI Codex
-- Includes work by Alex Kontorovich and the PrimeNumberTheoremAnd contributors
-- at 6739793850d3eaa031e3543ed72d7f026f8080f5. Apache License 2.0.
-- Changes include specialization to bounded weights, a shared Abel summation
-- argument, splitting lattice estimates, pruning and shortening declarations.

section

namespace K3Lean.AbelMellinContinuation
open Asymptotics Complex Filter Finset MeasureTheory Set Topology
open scoped Topology
noncomputable section
def parSS (f : Nat -> Complex) (x : Real) : Complex :=
 Set.indicator (Set.Ioi (1 : Real))
   (fun t : Real => ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n) x
def ParSBO (f : Nat -> Complex) (r : Real) : Prop :=
 (fun N : Nat => ∑ n ∈ Finset.Icc 1 N, f n) =O[atTop]
   (fun N : Nat => (N : Real) ^ r)
private theorem unPSSIO
   (f : Nat -> Complex) :
   LocallyIntegrableOn
     (fun t : Real => ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n)
     (Set.Ioi (0 : Real)) := by
 have h : LocallyIntegrableOn
     (fun t : Real => ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n)
     (Set.Ici (0 : Real)) := by
   simpa only [one_mul] using
     (locallyIntegrableOn_mul_sum_Icc f (a := (0 : Real)) (m := 1)
       le_rfl (locallyIntegrableOn_const (1 : Complex)))
 exact h.mono_set Set.Ioi_subset_Ici_self
theorem paSSLIO
   (f : Nat -> Complex) :
   LocallyIntegrableOn (parSS f) (Set.Ioi (0 : Real)) := by
 intro x hx
 rcases unPSSIO f x hx with
   ⟨u, hu, hInt⟩
 exact ⟨u, hu, hInt.indicator measurableSet_Ioi⟩
theorem paSSIAT
   {f : Nat -> Complex} {r : Real}
   (h : ParSBO f r) (hr : 0 <= r) :
   parSS f =O[atTop] (fun x : Real => x ^ r) := by
 have hFloor :
     (fun x : Real => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) =O[atTop]
       (fun x : Real => x ^ r) :=
   (h.comp_tendsto tendsto_nat_floor_atTop).trans
     (isEquivalent_nat_floor.isBigO.rpow hr (eventually_ge_atTop 0))
 have hEq : parSS f =ᶠ[atTop]
     (fun x : Real => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) := by
   filter_upwards [eventually_gt_atTop (1 : Real)] with x hx
   simp [parSS, hx]
 exact hEq.trans_isBigO hFloor
theorem paSSIGZ
   (f : Nat -> Complex) (b : Real) :
   parSS f =O[nhdsWithin (0 : Real) (Set.Ioi 0)]
     (fun x : Real => x ^ (-b)) := by
 have hEq : parSS f =ᶠ[nhdsWithin (0 : Real) (Set.Ioi 0)] 0 := by
   filter_upwards [Ioo_mem_nhdsGT (show (0 : Real) < 1 by norm_num)] with x hx
   have hxNot : x ∉ Set.Ioi (1 : Real) := not_lt.mpr hx.2.le
   simp [parSS, hxNot]
 exact hEq.trans_isBigO
   (isBigO_zero (fun x : Real => x ^ (-b))
     (nhdsWithin (0 : Real) (Set.Ioi 0)))
def abeMC (f : Nat -> Complex) (s : Complex) : Complex :=
 mellin (parSS f) (-s)
theorem abMCEI
   (f : Nat -> Complex) (s : Complex) :
   abeMC f s =
     ∫ t : Real in Set.Ioi (1 : Real),
       (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n) *
         (t : Complex) ^ (-(s + 1)) := by
 rw [abeMC, mellin]
 have hIntegrand :
     ∀ t ∈ Set.Ioi (0 : Real),
       (t : Complex) ^ (-s - 1) • parSS f t =
         Set.indicator (Set.Ioi (1 : Real))
           (fun u : Real =>
             (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n) *
               (u : Complex) ^ (-(s + 1))) t := by
   intro t _ht
   by_cases ht : t ∈ Set.Ioi (1 : Real)
   · simp only [parSS, Set.indicator_of_mem ht, smul_eq_mul]
     rw [mul_comm]
     congr 1
     ring
   · simp [parSS, ht]
 rw [setIntegral_congr_fun measurableSet_Ioi hIntegrand,
   setIntegral_indicator measurableSet_Ioi,
   inter_eq_right.mpr (Set.Ioi_subset_Ioi (by norm_num : (0 : Real) <= 1))]
theorem diAAMC
   {f : Nat -> Complex} {r : Real} (h : ParSBO f r)
   (hr0 : 0 <= r) {s : Complex} (hs : r < s.re) :
   DifferentiableAt Complex (abeMC f) s := by
 let b : Real := (-s).re - 1
 have hMellin : DifferentiableAt Complex (mellin (parSS f)) (-s) :=
   mellin_differentiableAt_of_isBigO_rpow
     (paSSLIO f)
     (a := -r) (b := b)
     (by simpa using paSSIAT h hr0)
     (by simp; linarith)
     (paSSIGZ f b)
     (by simp [b])
 exact hMellin.comp s (hasDerivAt_neg s).differentiableAt
def abeMC2 (f : Nat -> Complex) (s : Complex) : Complex :=
 s * abeMC f s
theorem diOAMC
   {f : Nat -> Complex} {r : Real} (h : ParSBO f r)
   (hr0 : 0 <= r) :
   DifferentiableOn Complex (abeMC2 f)
     {s : Complex | r < s.re} := by
 intro s hs
 exact (differentiableAt_id.mul
   (diAAMC h hr0 hs)).differentiableWithinAt
theorem abMCELS
   {f : Nat -> Complex} {r : Real} (h : ParSBO f r)
   (hr0 : 0 <= r) {s : Complex} (hs : r < s.re)
   (hSummable : LSeriesSummable f s) :
   abeMC2 f s = LSeries f s := by
 rw [abeMC2, abMCEI]
 exact (LSeries_eq_mul_integral f hr0 hs hSummable h).symm
end
end K3Lean.AbelMellinContinuation
end
section

namespace K3Lean.Expanded
def GooCT (n : Nat) (t : Nat × Nat × Nat) : Prop :=
 t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
 Nat.Prime t.1 ∧ Nat.Prime t.2.1 ∧ Nat.Prime t.2.2 ∧
 t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3 = n
instance decGoodCubeTriple (n : Nat) : DecidablePred (GooCT n) := by
 intro t
 unfold GooCT
 infer_instance
def box (n : Nat) : Finset (Nat × Nat × Nat) :=
 (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))
def f₃ (n : Nat) : Nat :=
 ((box n).filter (fun t => GooCT n t)).card
def OrdPCT (n : Nat) (t : Nat × Nat × Nat) : Prop :=
 Nat.Prime t.1 ∧ Nat.Prime t.2.1 ∧ Nat.Prime t.2.2 ∧
 t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3 = n
instance decOrderedPrimeCubeTriple (n : Nat) :
   DecidablePred (OrdPCT n) := by
 intro t
 unfold OrdPCT
 infer_instance
theorem memBOG (n : Nat) (t : Nat × Nat × Nat)
   (ht : GooCT n t) : t ∈ box n := by
 obtain ⟨_h12, _h23, hp1, hp2, hp3, hsum⟩ := ht
 have key : ∀ x : Nat, Nat.Prime x → x ^ 3 ≤ n → x ≤ n := fun x hx hxn =>
   le_trans (le_self_pow hx.one_lt.le (by norm_num)) hxn
 have hb1 : t.1 ^ 3 ≤ n := by omega
 have hb2 : t.2.1 ^ 3 ≤ n := by omega
 have hb3 : t.2.2 ^ 3 ≤ n := by omega
 simp only [box, Finset.mem_product, Finset.mem_range]
 exact ⟨Nat.lt_succ_of_le (key _ hp1 hb1),
        Nat.lt_succ_of_le (key _ hp2 hb2),
        Nat.lt_succ_of_le (key _ hp3 hb3)⟩
theorem carLF (n : Nat) (S : Finset (Nat × Nat × Nat))
   (hS : ∀ t ∈ S, GooCT n t) : S.card ≤ f₃ n := by
 unfold f₃
 apply Finset.card_le_card
 intro t htS
 rw [Finset.mem_filter]
 exact ⟨memBOG n t (hS t htS), hS t htS⟩
end K3Lean.Expanded
end
section

namespace K3Lean.PublishedInputs
open Filter Set
open scoped BigOperators Topology Interval
noncomputable section
abbrev ferACP (p : Nat) :=
 {uv : ZMod p × ZMod p // 1 + uv.1 ^ 3 + uv.2 ^ 3 = 0}
abbrev ferICP (p : Nat) :=
 {v : ZMod p // 1 + v ^ 3 = 0}
def ferPPC (p : Nat) : Nat :=
 Nat.card (ferACP p) +
   Nat.card (ferICP p)
def fermatFrobeniusTrace (p : Nat) : Int :=
 (p : Int) + 1 - (ferPPC p : Int)
end
end K3Lean.PublishedInputs
end
section

namespace K3Lean.CMProof
open K3Lean.Expanded
open K3Lean.PublishedInputs
open scoped BigOperators
abbrev Triple := Nat × Nat × Nat
def cubeSum (t : Triple) : Nat :=
 t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3
def SorPT (t : Triple) : Prop :=
 t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
 Nat.Prime t.1 ∧ Nat.Prime t.2.1 ∧ Nat.Prime t.2.2
instance decSortedPrimeTriple : DecidablePred SorPT := by
 intro t
 unfold SorPT
 infer_instance
theorem gooCTI (n : Nat) (t : Triple) :
   GooCT n t ↔ SorPT t ∧ cubeSum t = n := by
 simp [GooCT, SorPT, cubeSum, and_assoc]
def mulUT (a N : Nat) : Finset Nat :=
 (Finset.range N.succ).filter (fun n => a ∣ n)
theorem meMUTI {a N n : Nat} :
   n ∈ mulUT a N ↔ n ≤ N ∧ a ∣ n := by
 simp [mulUT]
theorem carMUT {a N : Nat} :
   (mulUT a N).card = N / a + 1 := by
 let positiveMultiples : Finset Nat :=
   (Finset.range N.succ).filter (fun n => n ≠ 0 ∧ a ∣ n)
 have hdecomp : mulUT a N = insert 0 positiveMultiples := by
   ext n
   by_cases hn : n = 0
   · subst n
     simp [mulUT, positiveMultiples]
   · simp [mulUT, positiveMultiples, hn]
 have hzero : 0 ∉ positiveMultiples := by
   simp [positiveMultiples]
 rw [hdecomp, Finset.card_insert_of_notMem hzero]
 simp only [positiveMultiples, Nat.card_multiples']
theorem cuSLTMC {X : Nat} {t : Triple}
   (hbound : t.1 ≤ X ∧ t.2.1 ≤ X ∧ t.2.2 ≤ X) :
   cubeSum t ≤ 3 * X ^ 3 := by
 have h1 : t.1 ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left hbound.1 3
 have h2 : t.2.1 ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left hbound.2.1 3
 have h3 : t.2.2 ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left hbound.2.2 3
 unfold cubeSum
 omega
def uniR (a : Nat) : Finset Nat :=
 (Finset.range a).filter (fun r => a.Coprime r)
def locCS (a : Nat) : Finset Triple :=
 ((uniR a) ×ˢ (uniR a) ×ˢ (uniR a)).filter
   (fun t => a ∣ cubeSum t)
def bloPT (a X : Nat) : Finset Triple :=
 (box X).filter (fun t => SorPT t ∧ a ∣ cubeSum t)
theorem meBPTI {a X : Nat} {t : Triple} :
   t ∈ bloPT a X ↔
     SorPT t ∧ a ∣ cubeSum t ∧
     t.1 ≤ X ∧ t.2.1 ≤ X ∧ t.2.2 ≤ X := by
 rw [bloPT, Finset.mem_filter]
 constructor
 · rintro ⟨htbox, hsorted, hmod⟩
   simp only [box, Finset.mem_product, Finset.mem_range] at htbox
   exact ⟨hsorted, hmod,
     Nat.le_of_lt_succ htbox.1,
     Nat.le_of_lt_succ htbox.2.1,
     Nat.le_of_lt_succ htbox.2.2⟩
 · rintro ⟨hsorted, hmod, h1, h2, h3⟩
   refine ⟨?_, hsorted, hmod⟩
   simp only [box, Finset.mem_product, Finset.mem_range]
   exact ⟨Nat.lt_succ_of_le h1, Nat.lt_succ_of_le h2, Nat.lt_succ_of_le h3⟩
structure CMBlockCertificate (B : Nat) where
 modulus : Nat
 cutoff : Nat
 primesPerClass : Nat
 modulus_pos : 0 < modulus
 lifted_count :
   (locCS modulus).card * primesPerClass ^ 3 ≤
     (bloPT modulus cutoff).card
 growth :
   ((3 * cutoff ^ 3) / modulus + 1) * B ≤
     (locCS modulus).card * primesPerClass ^ 3
namespace CMBlockCertificate
def triples {B : Nat} (C : CMBlockCertificate B) : Finset Triple :=
 bloPT C.modulus C.cutoff
def values {B : Nat} (C : CMBlockCertificate B) : Finset Nat :=
 mulUT C.modulus (3 * C.cutoff ^ 3)
theorem valC {B : Nat} (C : CMBlockCertificate B) :
   C.values.card = (3 * C.cutoff ^ 3) / C.modulus + 1 := by
 exact carMUT
theorem cubSMV {B : Nat} (C : CMBlockCertificate B)
   {t : Triple} (ht : t ∈ C.triples) : cubeSum t ∈ C.values := by
 have ht' := meBPTI.mp ht
 rw [values, meMUTI]
 exact ⟨cuSLTMC ⟨ht'.2.2.1, ht'.2.2.2.1, ht'.2.2.2.2⟩,
   ht'.2.1⟩
theorem valN {B : Nat} (C : CMBlockCertificate B) : C.values.Nonempty := by
 refine ⟨0, ?_⟩
 simp [values, mulUT]
theorem enoT {B : Nat} (C : CMBlockCertificate B) :
   C.values.card * B ≤ C.triples.card := by
 rw [C.valC]
 exact C.growth.trans C.lifted_count
theorem exLCSF {B : Nat} (C : CMBlockCertificate B) :
   ∃ n ∈ C.values,
     B ≤ (C.triples.filter (fun t => cubeSum t = n)).card := by
 exact Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
   (fun t ht => C.cubSMV ht)
   C.valN
   C.enoT
theorem exiLF {B : Nat} (C : CMBlockCertificate B) :
   ∃ n : Nat, B ≤ f₃ n := by
 obtain ⟨n, _hn, hfiber⟩ := C.exLCSF
 let S : Finset Triple := C.triples.filter (fun t => cubeSum t = n)
 have hgood : ∀ t ∈ S, GooCT n t := by
   intro t ht
   have ht' : t ∈ C.triples ∧ cubeSum t = n := by
     simpa [S] using ht
   have htblock := meBPTI.mp ht'.1
   rw [gooCTI]
   exact ⟨htblock.1, ht'.2⟩
 refine ⟨n, hfiber.trans ?_⟩
 exact carLF n S hgood
end CMBlockCertificate
def priBUT (X : Nat) : Finset Nat :=
 (Finset.range X.succ).filter Nat.Prime
def priCT (blocks : Finset Nat) (X a : Nat) : Nat :=
 (priBUT X).card / (8 * blocks.card * a.totient)
structure CMHeckeFamily (B : Nat) where
 blocks : Finset Nat
 cutoff : Nat
 blocks_nonempty : blocks.Nonempty
 enough_blocks : 8 ≤ blocks.card
 modulus_gt_one : ∀ a ∈ blocks, 1 < a
 pairwise_coprime :
   ∀ a ∈ blocks, ∀ b ∈ blocks, a ≠ b → a.Coprime b
 cutoff_eq : cutoff = (blocks.prod id) ^ 2
 growth : ∀ a ∈ blocks,
   ((3 * cutoff ^ 3) / a + 1) * B ≤
     (locCS a).card *
       (priCT blocks cutoff a) ^ 3
def CMHeckeFamily.toBlockCertificate {B : Nat}
   (F : CMHeckeFamily B) (a : Nat) (ha : a ∈ F.blocks)
   (h_lift :
     (locCS a).card *
         (priCT F.blocks F.cutoff a) ^ 3 ≤
       (bloPT a F.cutoff).card) :
   CMBlockCertificate B where
 modulus := a
 cutoff := F.cutoff
 primesPerClass := priCT F.blocks F.cutoff a
 modulus_pos := Nat.zero_lt_of_lt (F.modulus_gt_one a ha)
 lifted_count := h_lift
 growth := F.growth a ha
def CMBPI : Prop :=
 ∀ B : Nat, Nonempty (CMBlockCertificate B)
theorem f₃IFCB
   (h_cm_blocks : CMBPI) :
   ∀ B : Nat, ∃ n : Nat, B ≤ f₃ n := by
 intro B
 obtain ⟨C⟩ := h_cm_blocks B
 exact C.exiLF
theorem naLEIOU {g : Nat → Nat}
   (h : ∀ B : Nat, ∃ n : Nat, B ≤ g n) :
   ∀ B N : Nat, ∃ n : Nat, N ≤ n ∧ B ≤ g n := by
 intro B N
 obtain ⟨n, hn⟩ := h (B + (∑ i ∈ Finset.range N, g i) + 1)
 refine ⟨n, ?_, by omega⟩
 by_contra hnN
 have hnlt : n < N := Nat.lt_of_not_ge hnN
 have hterm : g n ≤ ∑ i ∈ Finset.range N, g i :=
   Finset.single_le_sum
     (fun i _hi => Nat.zero_le (g i))
     (Finset.mem_range.mpr hnlt)
 omega
end K3Lean.CMProof
end
section

namespace K3Lean.FiniteLifting
open K3Lean.Expanded
open K3Lean.CMProof
open scoped BigOperators
def priIC (a X r : Nat) : Finset Nat :=
 (Finset.range X.succ).filter (fun p => Nat.Prime p ∧ p % a = r)
def UniPC (a X g : Nat) : Prop :=
 ∀ r ∈ uniR a, g ≤ (priIC a X r).card
theorem locSCM {a : Nat} {r : Triple}
   (hr : r ∈ locCS a) :
   r.1 ∈ uniR a ∧ r.2.1 ∈ uniR a ∧
     r.2.2 ∈ uniR a := by
 simpa only [Finset.mem_product] using (Finset.mem_filter.mp hr).1
def ordBPT (a X : Nat) : Finset Triple :=
 (box X).filter (fun t =>
   Nat.Prime t.1 ∧ Nat.Prime t.2.1 ∧ Nat.Prime t.2.2 ∧
     a ∣ cubeSum t)
def sorT (t : Triple) : Triple :=
 if t.1 ≤ t.2.1 then
   if t.2.1 ≤ t.2.2 then t
   else if t.1 ≤ t.2.2 then (t.1, t.2.2, t.2.1)
   else (t.2.2, t.1, t.2.1)
 else
   if t.1 ≤ t.2.2 then (t.2.1, t.1, t.2.2)
   else if t.2.1 ≤ t.2.2 then (t.2.1, t.2.2, t.1)
   else (t.2.2, t.2.1, t.1)
def triP (t : Triple) : Finset Triple :=
 {t,
  (t.1, t.2.2, t.2.1),
  (t.2.1, t.1, t.2.2),
  (t.2.1, t.2.2, t.1),
  (t.2.2, t.1, t.2.1),
  (t.2.2, t.2.1, t.1)}
theorem carTPL (t : Triple) :
   (triP t).card ≤ 6 := by
 unfold triP
 grind
theorem seMPST (t : Triple) :
   t ∈ triP (sorT t) := by
 unfold sorT
 split_ifs <;> simp [triP]
theorem sorTO (t : Triple) :
   (sorT t).1 ≤ (sorT t).2.1 ∧
     (sorT t).2.1 ≤ (sorT t).2.2 := by
 by_cases h12 : t.1 ≤ t.2.1
 · by_cases h23 : t.2.1 ≤ t.2.2
   · simp [sorT, h12, h23]
   · by_cases h13 : t.1 ≤ t.2.2
     · simp [sorT, h12, h23, h13]
       omega
     · simp [sorT, h12, h23, h13]
       omega
 · by_cases h13 : t.1 ≤ t.2.2
   · simp [sorT, h12, h13]
     omega
   · by_cases h23 : t.2.1 ≤ t.2.2
     · simp [sorT, h12, h13, h23]
       omega
     · simp [sorT, h12, h13, h23]
       omega
theorem cubSST (t : Triple) : cubeSum (sorT t) = cubeSum t := by
 unfold sorT
 split_ifs <;> simp [cubeSum, add_comm, add_left_comm, add_assoc]
theorem sorTPP {t : Triple}
   (ht : Nat.Prime t.1 ∧ Nat.Prime t.2.1 ∧ Nat.Prime t.2.2) :
   Nat.Prime (sorT t).1 ∧ Nat.Prime (sorT t).2.1 ∧
     Nat.Prime (sorT t).2.2 := by
 unfold sorT
 split_ifs <;> rcases ht with ⟨h1, h2, h3⟩ <;> simp_all
theorem sorTPB {X : Nat} {t : Triple}
   (ht : t.1 ≤ X ∧ t.2.1 ≤ X ∧ t.2.2 ≤ X) :
   (sorT t).1 ≤ X ∧ (sorT t).2.1 ≤ X ∧
     (sorT t).2.2 ≤ X := by
 unfold sorT
 split_ifs <;> rcases ht with ⟨h1, h2, h3⟩ <;> simp_all
theorem soMBPT {a X : Nat} {t : Triple}
   (ht : t ∈ ordBPT a X) :
   sorT t ∈ bloPT a X := by
 have ht' := Finset.mem_filter.mp ht
 simp only [box, Finset.mem_product, Finset.mem_range] at ht'
 have hbounds : t.1 ≤ X ∧ t.2.1 ≤ X ∧ t.2.2 ≤ X :=
   ⟨Nat.le_of_lt_succ ht'.1.1,
     Nat.le_of_lt_succ ht'.1.2.1,
     Nat.le_of_lt_succ ht'.1.2.2⟩
 apply meBPTI.mpr
 refine ⟨?_, ?_, sorTPB hbounds⟩
 · exact ⟨(sorTO t).1, (sorTO t).2,
     sorTPP ⟨ht'.2.1, ht'.2.2.1, ht'.2.2.2.1⟩⟩
 · rw [cubSST]
   exact ht'.2.2.2.2
def sorLI (a X : Nat) : Finset Triple :=
 (ordBPT a X).image sorT
theorem soLISPT (a X : Nat) :
   sorLI a X ⊆ bloPT a X := by
 intro t ht
 obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
 exact soMBPT hu
theorem orSPOSI (a X : Nat) :
   ordBPT a X ⊆
     (sorLI a X).biUnion triP := by
 intro t ht
 apply Finset.mem_biUnion.mpr
 exact ⟨sorT t, Finset.mem_image.mpr ⟨t, ht, rfl⟩,
   seMPST t⟩
theorem caOLSMS (a X : Nat) :
   (ordBPT a X).card ≤
     6 * (bloPT a X).card := by
 calc
   (ordBPT a X).card
       ≤ ((sorLI a X).biUnion triP).card :=
     Finset.card_le_card (orSPOSI a X)
   _ ≤ (sorLI a X).card * 6 :=
     Finset.card_biUnion_le_card_mul _ _ _ fun t _ => carTPL t
   _ ≤ (bloPT a X).card * 6 :=
     Nat.mul_le_mul_right 6
       (Finset.card_le_card (soLISPT a X))
   _ = 6 * (bloPT a X).card := Nat.mul_comm _ _
structure AudBC (B : Nat) where
 modulus : Nat
 cutoff : Nat
 primesPerClass : Nat
 modulus_pos : 0 < modulus
 uniform : UniPC modulus cutoff primesPerClass
 growth :
   6 * (((3 * cutoff ^ 3) / modulus + 1) * B) ≤
     (locCS modulus).card * primesPerClass ^ 3
namespace AudBC
end AudBC
theorem ceGOSB
   {B a X g D : Nat}
   (ha : 0 < a)
   (haX3 : a ≤ X ^ 3)
   (hprimeScale : X ≤ D * a.totient * g)
   (hlocalDensity :
     24 * B * D ^ 3 * a.totient ^ 3 ≤
       a * (locCS a).card) :
   6 * (((3 * X ^ 3) / a + 1) * B) ≤
     (locCS a).card * g ^ 3 := by
 let R := (locCS a).card
 let V := (3 * X ^ 3) / a + 1
 have hdiv : a * ((3 * X ^ 3) / a) ≤ 3 * X ^ 3 := by
   simpa [Nat.mul_comm] using Nat.div_mul_le_self (3 * X ^ 3) a
 have hvalue : a * V ≤ 4 * X ^ 3 := by
   dsimp [V]
   calc
     a * ((3 * X ^ 3) / a + 1) =
         a * ((3 * X ^ 3) / a) + a := by ring
     _ ≤ 3 * X ^ 3 + X ^ 3 := Nat.add_le_add hdiv haX3
     _ = 4 * X ^ 3 := by ring
 have hvalueScaled :
     a * (6 * (V * B)) ≤ 24 * B * X ^ 3 := by
   calc
     a * (6 * (V * B)) = 6 * B * (a * V) := by ring
     _ ≤ 6 * B * (4 * X ^ 3) := Nat.mul_le_mul_left (6 * B) hvalue
     _ = 24 * B * X ^ 3 := by ring
 have hscaleCube : X ^ 3 ≤ D ^ 3 * a.totient ^ 3 * g ^ 3 := by
   calc
     X ^ 3 ≤ (D * a.totient * g) ^ 3 := Nat.pow_le_pow_left hprimeScale 3
     _ = D ^ 3 * a.totient ^ 3 * g ^ 3 := by ring
 have hmiddle :
     24 * B * X ^ 3 ≤
       (24 * B * D ^ 3 * a.totient ^ 3) * g ^ 3 := by
   calc
     24 * B * X ^ 3 ≤ 24 * B * (D ^ 3 * a.totient ^ 3 * g ^ 3) :=
       Nat.mul_le_mul_left (24 * B) hscaleCube
     _ = (24 * B * D ^ 3 * a.totient ^ 3) * g ^ 3 := by ring
 have hlocalScaled :
     (24 * B * D ^ 3 * a.totient ^ 3) * g ^ 3 ≤
       a * (R * g ^ 3) := by
   calc
     (24 * B * D ^ 3 * a.totient ^ 3) * g ^ 3
         ≤ (a * R) * g ^ 3 := Nat.mul_le_mul_right (g ^ 3) hlocalDensity
     _ = a * (R * g ^ 3) := by ring
 have hcancel : a * (6 * (V * B)) ≤ a * (R * g ^ 3) :=
   hvalueScaled.trans (hmiddle.trans hlocalScaled)
 exact Nat.le_of_mul_le_mul_left hcancel ha
end K3Lean.FiniteLifting
end
section

namespace K3Lean.LocalMultiplicativity
open K3Lean.CMProof
open K3Lean.FiniteLifting
noncomputable section
abbrev ZTriple (n : Nat) := ZMod n × ZMod n × ZMod n
def IsZLCS (n : Nat) (t : ZTriple n) : Prop :=
 IsUnit t.1 ∧ IsUnit t.2.1 ∧ IsUnit t.2.2 ∧
   t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3 = 0
noncomputable instance (n : Nat) : DecidablePred (IsZLCS n) :=
 Classical.decPred _
abbrev ZLCS (n : Nat) :=
 {t : ZTriple n // IsZLCS n t}
def naLTZM {n : Nat} (hn : 0 < n)
   (t : {t : Triple // t ∈ locCS n}) :
   ZLCS n := by
 letI : NeZero n := ⟨hn.ne'⟩
 refine ⟨((t.1.1 : ZMod n), (t.1.2.1 : ZMod n), (t.1.2.2 : ZMod n)), ?_⟩
 obtain ⟨h1, h2, h3⟩ := locSCM t.2
 have hc1 : t.1.1.Coprime n :=
   (Finset.mem_filter.mp h1).2.symm
 have hc2 : t.1.2.1.Coprime n :=
   (Finset.mem_filter.mp h2).2.symm
 have hc3 : t.1.2.2.Coprime n :=
   (Finset.mem_filter.mp h3).2.symm
 have hdiv : n ∣ cubeSum t.1 := (Finset.mem_filter.mp t.2).2
 refine ⟨(ZMod.isUnit_iff_coprime _ _).2 hc1,
   (ZMod.isUnit_iff_coprime _ _).2 hc2,
   (ZMod.isUnit_iff_coprime _ _).2 hc3, ?_⟩
 have hz := (ZMod.natCast_eq_zero_iff (cubeSum t.1) n).2 hdiv
 simpa [cubeSum] using hz
def zmoLTN {n : Nat} (hn : 0 < n)
   (t : ZLCS n) :
   {t : Triple // t ∈ locCS n} := by
 letI : NeZero n := ⟨hn.ne'⟩
 let r : Triple := (t.1.1.val, t.1.2.1.val, t.1.2.2.val)
 have hlt1 : r.1 < n := by
   exact t.1.1.val_lt
 have hlt2 : r.2.1 < n := by
   exact t.1.2.1.val_lt
 have hlt3 : r.2.2 < n := by
   exact t.1.2.2.val_lt
 have hu1 : IsUnit ((r.1 : Nat) : ZMod n) := by
   change IsUnit ((t.1.1.val : Nat) : ZMod n)
   rw [ZMod.natCast_zmod_val]
   exact t.2.1
 have hu2 : IsUnit ((r.2.1 : Nat) : ZMod n) := by
   change IsUnit ((t.1.2.1.val : Nat) : ZMod n)
   rw [ZMod.natCast_zmod_val]
   exact t.2.2.1
 have hu3 : IsUnit ((r.2.2 : Nat) : ZMod n) := by
   change IsUnit ((t.1.2.2.val : Nat) : ZMod n)
   rw [ZMod.natCast_zmod_val]
   exact t.2.2.2.1
 have hc1 : n.Coprime r.1 :=
   ((ZMod.isUnit_iff_coprime _ _).1 hu1).symm
 have hc2 : n.Coprime r.2.1 :=
   ((ZMod.isUnit_iff_coprime _ _).1 hu2).symm
 have hc3 : n.Coprime r.2.2 :=
   ((ZMod.isUnit_iff_coprime _ _).1 hu3).symm
 have heq : ((cubeSum r : Nat) : ZMod n) = 0 := by
   simpa [r, cubeSum, ZMod.natCast_zmod_val] using t.2.2.2.2
 have hdiv : n ∣ cubeSum r :=
   (ZMod.natCast_eq_zero_iff _ _).1 heq
 have hr1 : r.1 ∈ uniR n := by
   rw [uniR, Finset.mem_filter]
   exact ⟨Finset.mem_range.mpr hlt1, hc1⟩
 have hr2 : r.2.1 ∈ uniR n := by
   rw [uniR, Finset.mem_filter]
   exact ⟨Finset.mem_range.mpr hlt2, hc2⟩
 have hr3 : r.2.2 ∈ uniR n := by
   rw [uniR, Finset.mem_filter]
   exact ⟨Finset.mem_range.mpr hlt3, hc3⟩
 refine ⟨r, ?_⟩
 apply Finset.mem_filter.mpr
 exact ⟨Finset.mem_product.mpr
     ⟨hr1, Finset.mem_product.mpr ⟨hr2, hr3⟩⟩,
   hdiv⟩
def naLZME {n : Nat} (hn : 0 < n) :
   {t : Triple // t ∈ locCS n} ≃ ZLCS n where
 toFun := naLTZM hn
 invFun := zmoLTN hn
 left_inv := by
   intro t
   letI : NeZero n := ⟨hn.ne'⟩
   obtain ⟨h1, h2, h3⟩ := locSCM t.2
   have hlt1 : t.1.1 < n := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
   have hlt2 : t.1.2.1 < n := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
   have hlt3 : t.1.2.2 < n := Finset.mem_range.mp (Finset.mem_filter.mp h3).1
   apply Subtype.ext
   apply Prod.ext
   · exact ZMod.val_natCast_of_lt hlt1
   · apply Prod.ext
     · exact ZMod.val_natCast_of_lt hlt2
     · exact ZMod.val_natCast_of_lt hlt3
 right_inv := by
   intro t
   letI : NeZero n := ⟨hn.ne'⟩
   apply Subtype.ext
   apply Prod.ext
   · exact ZMod.natCast_zmod_val _
   · apply Prod.ext <;> exact ZMod.natCast_zmod_val _
theorem caLCSEF {n : Nat} [NeZero n] (hn : 0 < n) :
   (locCS n).card = Fintype.card (ZLCS n) := by
 rw [← Fintype.card_coe]
 exact Fintype.card_congr (naLZME hn)
def zLocalCRT {a b : Nat} (h : a.Coprime b) :
   ZLCS (a * b) ≃
     ZLCS a × ZLCS b := by
 let e := ZMod.chineseRemainder h
 let forward : ZLCS (a * b) →
     ZLCS a × ZLCS b := fun t =>
   (⟨((e t.1.1).1, (e t.1.2.1).1, (e t.1.2.2).1), by
       refine ⟨?_, ?_, ?_, ?_⟩
       · exact (Prod.isUnit_iff.mp ((MulEquiv.isUnit_map e).mpr t.2.1)).1
       · exact (Prod.isUnit_iff.mp ((MulEquiv.isUnit_map e).mpr t.2.2.1)).1
       · exact (Prod.isUnit_iff.mp ((MulEquiv.isUnit_map e).mpr t.2.2.2.1)).1
       · have hm := congr_arg Prod.fst (congr_arg e t.2.2.2.2)
         simpa [map_add, map_pow] using hm⟩,
    ⟨((e t.1.1).2, (e t.1.2.1).2, (e t.1.2.2).2), by
       refine ⟨?_, ?_, ?_, ?_⟩
       · exact (Prod.isUnit_iff.mp ((MulEquiv.isUnit_map e).mpr t.2.1)).2
       · exact (Prod.isUnit_iff.mp ((MulEquiv.isUnit_map e).mpr t.2.2.1)).2
       · exact (Prod.isUnit_iff.mp ((MulEquiv.isUnit_map e).mpr t.2.2.2.1)).2
       · have hm := congr_arg Prod.snd (congr_arg e t.2.2.2.2)
         simpa [map_add, map_pow] using hm⟩)
 let backward : ZLCS a × ZLCS b →
     ZLCS (a * b) := fun t =>
   ⟨(e.symm (t.1.1.1, t.2.1.1),
     e.symm (t.1.1.2.1, t.2.1.2.1),
     e.symm (t.1.1.2.2, t.2.1.2.2)), by
       refine ⟨?_, ?_, ?_, ?_⟩
       · apply (MulEquiv.isUnit_map e.symm).mpr
         exact Prod.isUnit_iff.mpr ⟨t.1.2.1, t.2.2.1⟩
       · apply (MulEquiv.isUnit_map e.symm).mpr
         exact Prod.isUnit_iff.mpr ⟨t.1.2.2.1, t.2.2.2.1⟩
       · apply (MulEquiv.isUnit_map e.symm).mpr
         exact Prod.isUnit_iff.mpr ⟨t.1.2.2.2.1, t.2.2.2.2.1⟩
       · apply e.injective
         ext
         · simpa [map_add, map_pow] using t.1.2.2.2.2
         · simpa [map_add, map_pow] using t.2.2.2.2.2⟩
 exact {
   toFun := forward
   invFun := backward
   left_inv := by
     intro t
     apply Subtype.ext
     ext <;> simp [forward, backward, e]
   right_inv := by
     intro t
     apply Prod.ext <;> apply Subtype.ext <;> ext <;>
       simp [forward, backward, e] }
theorem loCSCM {a b : Nat}
   (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) :
   (locCS (a * b)).card =
     (locCS a).card * (locCS b).card := by
 letI : NeZero a := ⟨ha.ne'⟩
 letI : NeZero b := ⟨hb.ne'⟩
 letI : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
 rw [caLCSEF (Nat.mul_pos ha hb),
   caLCSEF ha,
   caLCSEF hb,
   ← Fintype.card_prod]
 exact Fintype.card_congr (zLocalCRT h)
theorem loCSCO :
   (locCS 1).card = 1 := by
 decide
theorem priCP {S : Finset Nat} {p : Nat}
   (hp : p.Prime) (hS : ∀ q ∈ S, q.Prime) (hpS : p ∉ S) :
   p.Coprime (S.prod id) := by
 rw [Nat.coprime_prod_right_iff]
 intro q hq
 exact (Nat.coprime_primes hp (hS q hq)).2 (fun hpq => hpS (hpq ▸ hq))
theorem loCSCPP (S : Finset Nat)
   (hS : ∀ p ∈ S, p.Prime) :
   (locCS (S.prod id)).card =
     S.prod (fun p => (locCS p).card) := by
 induction S using Finset.induction_on with
 | empty => simpa using loCSCO
 | @insert p S hpS ih =>
     have hp : p.Prime := hS p (Finset.mem_insert_self p S)
     have hS' : ∀ q ∈ S, q.Prime := by
       intro q hq
       exact hS q (Finset.mem_insert_of_mem hq)
     have hprodpos : 0 < S.prod id :=
       Finset.prod_pos fun q hq => (hS' q hq).pos
     have hcop : p.Coprime (S.prod id) := priCP hp hS' hpS
     have hprod : (insert p S).prod id = p * S.prod id := by
       simpa only [id_eq] using
         (Finset.prod_insert (f := id) hpS)
     have hsolutionProd :
         (insert p S).prod (fun q => (locCS q).card) =
           (locCS p).card *
             S.prod (fun q => (locCS q).card) :=
       Finset.prod_insert hpS
     calc
       (locCS ((insert p S).prod id)).card =
           (locCS (p * S.prod id)).card := by rw [hprod]
       _ = (locCS p).card *
           (locCS (S.prod id)).card :=
             loCSCM hp.pos hprodpos hcop
       _ = (locCS p).card *
           S.prod (fun q => (locCS q).card) := by
             rw [ih hS']
       _ = (insert p S).prod (fun q => (locCS q).card) :=
         hsolutionProd.symm
theorem totPP (S : Finset Nat)
   (hS : ∀ p ∈ S, p.Prime) :
   (S.prod id).totient = S.prod Nat.totient := by
 induction S using Finset.induction_on with
 | empty => simp
 | @insert p S hpS ih =>
     have hp : p.Prime := hS p (Finset.mem_insert_self p S)
     have hS' : ∀ q ∈ S, q.Prime := by
       intro q hq
       exact hS q (Finset.mem_insert_of_mem hq)
     have hcop : p.Coprime (S.prod id) := priCP hp hS' hpS
     have hprod : (insert p S).prod id = p * S.prod id := by
       simpa only [id_eq] using
         (Finset.prod_insert (f := id) hpS)
     have htotientProd :
         (insert p S).prod Nat.totient =
           p.totient * S.prod Nat.totient :=
       Finset.prod_insert hpS
     calc
       ((insert p S).prod id).totient = (p * S.prod id).totient := by rw [hprod]
       _ = p.totient * (S.prod id).totient := Nat.totient_mul hcop
       _ = p.totient * S.prod Nat.totient := by rw [ih hS']
       _ = (insert p S).prod Nat.totient := htotientProd.symm
end
end K3Lean.LocalMultiplicativity
end
section

namespace K3Lean.SourceTheorems
open Filter Set
open K3Lean.CMProof
open K3Lean.FiniteLifting
open K3Lean.LocalMultiplicativity
open K3Lean.PublishedInputs
open scoped BigOperators Topology
noncomputable section
def FeCLTF : Prop :=
 ∀ p : Nat, Nat.Prime p → 3 < p → fermatFrobeniusTrace p ≠ 0 →
   ((locCS p).card : Int) =
     ((p : Int) - 1) * ((p : Int) - 8 - fermatFrobeniusTrace p)
end
end K3Lean.SourceTheorems
end
section

namespace K3Lean.AuditedWienerIkehara
open Complex Filter Set Topology
open scoped BigOperators Topology
noncomputable def nterm (f : Nat → Complex) (sigma : Real) (n : Nat) : Real :=
 if n = 0 then 0 else ‖f n‖ / n ^ sigma
def cumsum {E : Type*} [AddCommMonoid E] (u : Nat → E) (N : Nat) : E :=
 ∑ n ∈ Finset.range N, u n
def PNTPlusWienerIkehara : Prop :=
 ∀ (A : Real) (G : Complex → Complex) (f : Nat → Real),
   (0 ≤ f) →
   (∀ n, f n ≤ 4 * ArithmeticFunction.vonMangoldt n) →
   (∀ sigma : Real, 1 < sigma →
     Summable (nterm (fun n => (f n : Complex)) sigma)) →
   ContinuousOn G {s | 1 ≤ s.re} →
   Set.EqOn G
     (fun s =>
       LSeries (fun n => (f n : Complex)) s - (A : Complex) / (s - 1))
     {s | 1 < s.re} →
   Tendsto (fun N => cumsum f N / (N : Real)) atTop (nhds A)
end K3Lean.AuditedWienerIkehara
end
section

namespace K3Lean.ErdosBrunTitchmarsh
open Filter Set
open K3Lean.CMProof
open K3Lean.Expanded
open K3Lean.FiniteLifting
open K3Lean.LocalMultiplicativity
open K3Lean.PublishedInputs
open scoped BigOperators Nat.Prime Topology
noncomputable section
abbrev UTriple (a : Nat) := (ZMod a)ˣ × (ZMod a)ˣ × (ZMod a)ˣ
def IsULCS (a : Nat) (t : UTriple a) : Prop :=
 ((t.1 : ZMod a) ^ 3 + (t.2.1 : ZMod a) ^ 3 +
   (t.2.2 : ZMod a) ^ 3) = 0
abbrev UniLCS (a : Nat) :=
 {t : UTriple a // IsULCS a t}
abbrev UniLFF (a : Nat) (r : (ZMod a)ˣ) :=
 {yz : (ZMod a)ˣ × (ZMod a)ˣ //
   ((r : ZMod a) ^ 3 + (yz.1 : ZMod a) ^ 3 +
     (yz.2 : ZMod a) ^ 3) = 0}
noncomputable instance (a : Nat) [NeZero a] :
   Fintype (UniLCS a) := Fintype.ofFinite _
noncomputable instance (a : Nat) [NeZero a] (r : (ZMod a)ˣ) :
   Fintype (UniLFF a r) := Fintype.ofFinite _
def zLUE (a : Nat) :
   ZLCS a ≃ UniLCS a where
 toFun t :=
   ⟨(t.2.1.unit, t.2.2.1.unit, t.2.2.2.1.unit), by
     simpa [IsULCS, IsUnit.unit_spec] using t.2.2.2.2⟩
 invFun t :=
   ⟨((t.1.1 : ZMod a), (t.1.2.1 : ZMod a), (t.1.2.2 : ZMod a)),
     ⟨t.1.1.isUnit, t.1.2.1.isUnit, t.1.2.2.isUnit,
       by simpa [IsULCS] using t.2⟩⟩
 left_inv t := by
   apply Subtype.ext
   ext <;> simp
 right_inv t := by
   apply Subtype.ext
   ext <;> simp
def uniLSE (a : Nat) :
   UniLCS a ≃
     Σ r : (ZMod a)ˣ, UniLFF a r where
 toFun t := ⟨t.1.1, ⟨(t.1.2.1, t.1.2.2), t.2⟩⟩
 invFun t := ⟨(t.1, t.2.1.1, t.2.1.2), t.2.2⟩
 left_inv t := by cases t; rfl
 right_inv t := by cases t with | mk r yz => cases yz; rfl
def unLFFEO (a : Nat) [NeZero a]
   (r : (ZMod a)ˣ) :
   UniLFF a r ≃ UniLFF a 1 where
 toFun yz :=
   ⟨(r⁻¹ * yz.1.1, r⁻¹ * yz.1.2), by
     have h := yz.2
     change (1 : ZMod a) ^ 3 +
         ((↑(r⁻¹ * yz.1.1) : ZMod a) ^ 3) +
         ((↑(r⁻¹ * yz.1.2) : ZMod a) ^ 3) = 0
     have hrpow :
         ((r⁻¹ : (ZMod a)ˣ) : ZMod a) ^ 3 * (r : ZMod a) ^ 3 = 1 := by
       rw [← mul_pow]
       simp
     have hscaled :
         (1 : ZMod a) ^ 3 + ((↑(r⁻¹ * yz.1.1) : ZMod a) ^ 3) +
             ((↑(r⁻¹ * yz.1.2) : ZMod a) ^ 3) =
             ((r⁻¹ : (ZMod a)ˣ) : ZMod a) ^ 3 *
               ((r : ZMod a) ^ 3 + (yz.1.1 : ZMod a) ^ 3 +
                 (yz.1.2 : ZMod a) ^ 3) := by
       rw [mul_add, mul_add, hrpow]
       simp [mul_pow]
     rw [hscaled, h, mul_zero]
   ⟩
 invFun yz :=
   ⟨(r * yz.1.1, r * yz.1.2), by
     have h := yz.2
     have h' : (1 : ZMod a) ^ 3 + (yz.1.1 : ZMod a) ^ 3 +
         (yz.1.2 : ZMod a) ^ 3 = 0 := by
       simpa using h
     change (r : ZMod a) ^ 3 +
         ((↑(r * yz.1.1) : ZMod a) ^ 3) +
         ((↑(r * yz.1.2) : ZMod a) ^ 3) = 0
     have hscaled :
         (r : ZMod a) ^ 3 + ((↑(r * yz.1.1) : ZMod a) ^ 3) +
             ((↑(r * yz.1.2) : ZMod a) ^ 3) =
             (r : ZMod a) ^ 3 *
               ((1 : ZMod a) ^ 3 + (yz.1.1 : ZMod a) ^ 3 +
                 (yz.1.2 : ZMod a) ^ 3) := by
       simp [mul_add, mul_pow]
     rw [hscaled, h', mul_zero]
   ⟩
 left_inv yz := by
   apply Subtype.ext
   ext <;> simp
 right_inv yz := by
   apply Subtype.ext
   ext <;> simp
theorem caULFFE (a : Nat) [NeZero a]
   (r s : (ZMod a)ˣ) :
   Fintype.card (UniLFF a r) =
     Fintype.card (UniLFF a s) := by
 exact Fintype.card_congr
   ((unLFFEO a r).trans
     (unLFFEO a s).symm)
theorem caULCSF (a : Nat) [NeZero a] :
   Fintype.card (UniLCS a) =
     ∑ r : (ZMod a)ˣ, Fintype.card (UniLFF a r) := by
 rw [Fintype.card_congr (uniLSE a), Fintype.card_sigma]
abbrev UniLFR (a : Nat) (H : Finset (ZMod a)ˣ) :=
 {t : UniLCS a // t.1.1 ∈ H}
noncomputable instance (a : Nat) [NeZero a] (H : Finset (ZMod a)ˣ) :
   Fintype (UniLFR a H) := Fintype.ofFinite _
def unLFRSE
   (a : Nat) (H : Finset (ZMod a)ˣ) :
   UniLFR a H ≃
     Σ r : {u : (ZMod a)ˣ // u ∈ H}, UniLFF a r.1 where
 toFun t := ⟨⟨t.1.1.1, t.2⟩, ⟨(t.1.1.2.1, t.1.1.2.2), t.1.2⟩⟩
 invFun t := ⟨⟨(t.1.1, t.2.1.1, t.2.1.2), t.2.2⟩, t.1.2⟩
 left_inv t := by cases t with | mk t ht => cases t; rfl
 right_inv t := by cases t with | mk r yz => cases r; cases yz; rfl
theorem caULFR
   (a : Nat) [NeZero a] (H : Finset (ZMod a)ˣ) :
   Fintype.card (UniLFR a H) =
     H.card * Fintype.card (UniLFF a 1) := by
 rw [Fintype.card_congr (unLFRSE a H),
   Fintype.card_sigma]
 simp_rw [caULFFE a _ 1]
 simp
theorem caULCS
   (a : Nat) [NeZero a] :
   Fintype.card (UniLCS a) =
     Fintype.card ((ZMod a)ˣ) *
       Fintype.card (UniLFF a 1) := by
 rw [caULCSF]
 simp_rw [caULFFE a _ 1]
 simp
theorem caULFRB
   (a : Nat) [NeZero a] (H : Finset (ZMod a)ˣ) :
   Fintype.card ((ZMod a)ˣ) *
       Fintype.card (UniLFR a H) =
     H.card * Fintype.card (UniLCS a) := by
 rw [caULFR, caULCS]
 ring
def uniLG (a : Nat) [NeZero a] (H : Finset (ZMod a)ˣ) :
   Finset (UniLCS a) :=
 Finset.univ.filter fun t =>
   t.1.1 ∈ H ∧ t.1.2.1 ∈ H ∧ t.1.2.2 ∈ H
def uniLBF (a : Nat) [NeZero a] (H : Finset (ZMod a)ˣ) :
   Finset (UniLCS a) :=
 Finset.univ.filter fun t => t.1.1 ∉ H
def uniLBS (a : Nat) [NeZero a] (H : Finset (ZMod a)ˣ) :
   Finset (UniLCS a) :=
 Finset.univ.filter fun t => t.1.2.1 ∉ H
def uniLBT (a : Nat) [NeZero a] (H : Finset (ZMod a)ˣ) :
   Finset (UniLCS a) :=
 Finset.univ.filter fun t => t.1.2.2 ∉ H
theorem caULBFB
   (a : Nat) [NeZero a] (H : Finset (ZMod a)ˣ) :
   a.totient * (uniLBF a H).card =
     (a.totient - H.card) * Fintype.card (UniLCS a) := by
 have hbalance := caULFRB a Hᶜ
 rw [ZMod.card_units_eq_totient] at hbalance
 have hrestricted :
     Fintype.card (UniLFR a Hᶜ) =
       (uniLBF a H).card := by
   rw [Fintype.card_subtype]
   simp [uniLBF]
 rw [hrestricted, Finset.card_compl, ZMod.card_units_eq_totient] at hbalance
 exact hbalance
def uniLS (a : Nat) :
   UniLCS a ≃ UniLCS a where
 toFun t := ⟨(t.1.2.1, t.1.1, t.1.2.2), by
   simpa [IsULCS, add_comm, add_left_comm, add_assoc] using t.2⟩
 invFun t := ⟨(t.1.2.1, t.1.1, t.1.2.2), by
   simpa [IsULCS, add_comm, add_left_comm, add_assoc] using t.2⟩
 left_inv t := by cases t; rfl
 right_inv t := by cases t; rfl
def uniLS2 (a : Nat) :
   UniLCS a ≃ UniLCS a where
 toFun t := ⟨(t.1.2.2, t.1.2.1, t.1.1), by
   simpa [IsULCS, add_comm, add_left_comm, add_assoc] using t.2⟩
 invFun t := ⟨(t.1.2.2, t.1.2.1, t.1.1), by
   simpa [IsULCS, add_comm, add_left_comm, add_assoc] using t.2⟩
 left_inv t := by cases t; rfl
 right_inv t := by cases t; rfl
def unLBSBF
   (a : Nat) [NeZero a] (H : Finset (ZMod a)ˣ) :
   {t // t ∈ uniLBS a H} ≃
     {t // t ∈ uniLBF a H} where
 toFun t := ⟨uniLS a t.1, by
   have ht : t.1.1.2.1 ∉ H := (Finset.mem_filter.mp t.2).2
   rw [uniLBF, Finset.mem_filter]
   exact ⟨Finset.mem_univ _, by simpa [uniLS] using ht⟩⟩
 invFun t := ⟨uniLS a t.1, by
   have ht : t.1.1.1 ∉ H := (Finset.mem_filter.mp t.2).2
   rw [uniLBS, Finset.mem_filter]
   exact ⟨Finset.mem_univ _, by simpa [uniLS] using ht⟩⟩
 left_inv t := by cases t; rfl
 right_inv t := by cases t; rfl
def unLBTBF
   (a : Nat) [NeZero a] (H : Finset (ZMod a)ˣ) :
   {t // t ∈ uniLBT a H} ≃
     {t // t ∈ uniLBF a H} where
 toFun t := ⟨uniLS2 a t.1, by
   have ht : t.1.1.2.2 ∉ H := (Finset.mem_filter.mp t.2).2
   rw [uniLBF, Finset.mem_filter]
   exact ⟨Finset.mem_univ _, by simpa [uniLS2] using ht⟩⟩
 invFun t := ⟨uniLS2 a t.1, by
   have ht : t.1.1.1 ∉ H := (Finset.mem_filter.mp t.2).2
   rw [uniLBT, Finset.mem_filter]
   exact ⟨Finset.mem_univ _, by simpa [uniLS2] using ht⟩⟩
 left_inv t := by cases t; rfl
 right_inv t := by cases t; rfl
theorem caULBEF
   (a : Nat) [NeZero a] (H : Finset (ZMod a)ˣ) :
   (uniLBS a H).card = (uniLBF a H).card := by
 rw [← Fintype.card_coe, ← Fintype.card_coe]
 exact Fintype.card_congr (unLBSBF a H)
theorem caULBEF2
   (a : Nat) [NeZero a] (H : Finset (ZMod a)ˣ) :
   (uniLBT a H).card = (uniLBF a H).card := by
 rw [← Fintype.card_coe, ← Fintype.card_coe]
 exact Fintype.card_congr (unLBTBF a H)
theorem teMCUFL
   {a : Nat} [NeZero a] (H : Finset (ZMod a)ˣ)
   (hH : 7 * a.totient ≤ 10 * H.card) :
   10 * (uniLBF a H).card ≤
     3 * Fintype.card (UniLCS a) := by
 have hHle : H.card ≤ a.totient := by
   simpa [ZMod.card_units_eq_totient] using Finset.card_le_univ H
 have hcomplement : 10 * (a.totient - H.card) ≤ 3 * a.totient := by
   omega
 have hscaled := Nat.mul_le_mul_right
   (Fintype.card (UniLCS a)) hcomplement
 have hbalance := caULBFB a H
 have htotientPos : 0 < a.totient := Nat.totient_pos.mpr (NeZero.pos a)
 apply Nat.le_of_mul_le_mul_left
   (by
     calc
       a.totient * (10 * (uniLBF a H).card) =
           10 * ((a.totient - H.card) *
             Fintype.card (UniLCS a)) := by
         rw [← hbalance]
         ring
       _ ≤ 3 * (a.totient *
             Fintype.card (UniLCS a)) := by
         simpa [mul_assoc, mul_left_comm, mul_comm] using hscaled
       _ = a.totient *
             (3 * Fintype.card (UniLCS a)) := by ring)
   htotientPos
theorem locGT
   {a : Nat} [NeZero a] (H : Finset (ZMod a)ˣ)
   (hH : 7 * a.totient ≤ 10 * H.card) :
   Fintype.card (UniLCS a) ≤
     10 * (uniLG a H).card := by
 let R := Fintype.card (UniLCS a)
 let G := (uniLG a H).card
 let B₁ := (uniLBF a H).card
 let B₂ := (uniLBS a H).card
 let B₃ := (uniLBT a H).card
 have hcover : (Finset.univ : Finset (UniLCS a)) ⊆
     uniLG a H ∪ uniLBF a H ∪
       uniLBS a H ∪ uniLBT a H := by
   intro t _ht
   by_cases h1 : t.1.1 ∈ H <;>
     by_cases h2 : t.1.2.1 ∈ H <;>
       by_cases h3 : t.1.2.2 ∈ H <;>
         simp [uniLG, uniLBF, uniLBS,
           uniLBT, h1, h2, h3]
 have hcount : R ≤ G + B₁ + B₂ + B₃ := by
   dsimp [R, G, B₁, B₂, B₃]
   calc
     Fintype.card (UniLCS a) =
         (Finset.univ : Finset (UniLCS a)).card := by simp
     _ ≤ (uniLG a H ∪ uniLBF a H ∪
         uniLBS a H ∪ uniLBT a H).card :=
       Finset.card_le_card hcover
     _ ≤ (uniLG a H).card + (uniLBF a H).card +
         (uniLBS a H).card + (uniLBT a H).card := by
       have h₁ := Finset.card_union_le
         (uniLG a H) (uniLBF a H)
       have h₂ := Finset.card_union_le
         (uniLG a H ∪ uniLBF a H)
         (uniLBS a H)
       have h₃ := Finset.card_union_le
         (uniLG a H ∪ uniLBF a H ∪
           uniLBS a H) (uniLBT a H)
       omega
 have hB₁ : 10 * B₁ ≤ 3 * R := by
   simpa [B₁, R] using teMCUFL H hH
 have hB₂ : 10 * B₂ ≤ 3 * R := by
   simpa [B₂, B₁, R, caULBEF] using hB₁
 have hB₃ : 10 * B₃ ≤ 3 * R := by
   simpa [B₃, B₁, R, caULBEF2] using hB₁
 omega
def heaU (a X g : Nat) [NeZero a] : Finset (ZMod a)ˣ :=
 Finset.univ.filter fun u =>
   4 * g ≤ (priIC a X (u : ZMod a).val).card
def uniRL {a : Nat} [NeZero a] (X : Nat)
   (t : UniLCS a) : Finset Triple :=
 (priIC a X (t.1.1 : ZMod a).val) ×ˢ
   (priIC a X (t.1.2.1 : ZMod a).val) ×ˢ
     (priIC a X (t.1.2.2 : ZMod a).val)
theorem paDURL
   {a X : Nat} [NeZero a]
   (S : Finset (UniLCS a)) :
   ((S : Set (UniLCS a))).PairwiseDisjoint
     (uniRL X) := by
 intro r _hr s _hs hrs
 change Disjoint (uniRL X r) (uniRL X s)
 rw [Finset.disjoint_left]
 intro p hpr hps
 simp only [uniRL, Finset.mem_product] at hpr hps
 have h1val : (r.1.1 : ZMod a).val = (s.1.1 : ZMod a).val := by
   exact (Finset.mem_filter.mp hpr.1).2.2.symm.trans
     (Finset.mem_filter.mp hps.1).2.2
 have h2val : (r.1.2.1 : ZMod a).val = (s.1.2.1 : ZMod a).val := by
   exact (Finset.mem_filter.mp hpr.2.1).2.2.symm.trans
     (Finset.mem_filter.mp hps.2.1).2.2
 have h3val : (r.1.2.2 : ZMod a).val = (s.1.2.2 : ZMod a).val := by
   exact (Finset.mem_filter.mp hpr.2.2).2.2.symm.trans
     (Finset.mem_filter.mp hps.2.2).2.2
 have h1 : r.1.1 = s.1.1 := by
   apply Units.ext
   exact ZMod.val_injective a h1val
 have h2 : r.1.2.1 = s.1.2.1 := by
   apply Units.ext
   exact ZMod.val_injective a h2val
 have h3 : r.1.2.2 = s.1.2.2 := by
   apply Units.ext
   exact ZMod.val_injective a h3val
 apply hrs
 apply Subtype.ext
 exact Prod.ext h1 (Prod.ext h2 h3)
def allHUL (a X g : Nat) [NeZero a] : Finset Triple :=
 (uniLG a (heaU a X g)).biUnion (uniRL X)
theorem caAHUL (a X g : Nat) [NeZero a] :
   (allHUL a X g).card =
     ∑ t ∈ uniLG a (heaU a X g),
       (uniRL X t).card := by
 rw [allHUL,
   Finset.card_biUnion (paDURL _)]
theorem heFMLCC
   {a X g : Nat} [NeZero a] {u : (ZMod a)ˣ}
   (hu : u ∈ heaU a X g) :
   4 * g ≤ (priIC a X (u : ZMod a).val).card := by
 exact (Finset.mem_filter.mp hu).2
theorem heaLCL
   {a X g : Nat} [NeZero a]
   {t : UniLCS a}
   (ht : t ∈ uniLG a (heaU a X g)) :
   (4 * g) ^ 3 ≤ (uniRL X t).card := by
 have ht' := (Finset.mem_filter.mp ht).2
 have h1 := heFMLCC ht'.1
 have h2 := heFMLCC ht'.2.1
 have h3 := heFMLCC ht'.2.2
 simpa [uniRL, Finset.card_product, pow_succ,
   Nat.mul_assoc] using Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
theorem goMCLUL
   (a X g : Nat) [NeZero a] :
   (uniLG a (heaU a X g)).card * (4 * g) ^ 3 ≤
     (allHUL a X g).card := by
 rw [caAHUL]
 calc
   (uniLG a (heaU a X g)).card * (4 * g) ^ 3 =
       ∑ _t ∈ uniLG a (heaU a X g), (4 * g) ^ 3 := by
     simp
   _ ≤ ∑ t ∈ uniLG a (heaU a X g),
       (uniRL X t).card :=
     Finset.sum_le_sum fun t ht => heaLCL ht
theorem alHULPT
   (a X g : Nat) [NeZero a] :
   allHUL a X g ⊆ ordBPT a X := by
 intro p hp
 obtain ⟨t, ht, hpt⟩ := Finset.mem_biUnion.mp hp
 simp only [uniRL, Finset.mem_product] at hpt
 have hp1 := Finset.mem_filter.mp hpt.1
 have hp2 := Finset.mem_filter.mp hpt.2.1
 have hp3 := Finset.mem_filter.mp hpt.2.2
 have hcast1 : ((p.1 : Nat) : ZMod a) = (t.1.1 : ZMod a) := by
   rw [← ZMod.natCast_mod p.1 a, hp1.2.2, ZMod.natCast_zmod_val]
 have hcast2 : ((p.2.1 : Nat) : ZMod a) = (t.1.2.1 : ZMod a) := by
   rw [← ZMod.natCast_mod p.2.1 a, hp2.2.2, ZMod.natCast_zmod_val]
 have hcast3 : ((p.2.2 : Nat) : ZMod a) = (t.1.2.2 : ZMod a) := by
   rw [← ZMod.natCast_mod p.2.2 a, hp3.2.2, ZMod.natCast_zmod_val]
 have hzero : ((cubeSum p : Nat) : ZMod a) = 0 := by
   simpa [cubeSum, hcast1, hcast2, hcast3,
     IsULCS] using t.2
 have hdiv : a ∣ cubeSum p :=
   (ZMod.natCast_eq_zero_iff _ _).mp hzero
 rw [ordBPT, Finset.mem_filter]
 constructor
 · simp only [box, Finset.mem_product, Finset.mem_range]
   exact ⟨Finset.mem_range.mp hp1.1,
     Finset.mem_range.mp hp2.1, Finset.mem_range.mp hp3.1⟩
 · exact ⟨hp1.2.1, hp2.2.1, hp3.2.1, hdiv⟩
theorem caULCCS
   {a : Nat} [NeZero a] (ha : 0 < a) :
   Fintype.card (UniLCS a) =
     (locCS a).card := by
 calc
   Fintype.card (UniLCS a) =
       Fintype.card (ZLCS a) :=
     Fintype.card_congr (zLUE a).symm
   _ = (locCS a).card :=
     (caLCSEF ha).symm
theorem robPL
   {a X g : Nat} [NeZero a]
   (ha : 0 < a)
   (hheavy : 7 * a.totient ≤ 10 * (heaU a X g).card) :
   (locCS a).card * g ^ 3 ≤
     (bloPT a X).card := by
 let R := (locCS a).card
 let G := (uniLG a (heaU a X g)).card
 let L := (allHUL a X g).card
 let P := (bloPT a X).card
 have hRG : R ≤ 10 * G := by
   dsimp [R]
   rw [← caULCCS ha]
   simpa [G] using locGT (heaU a X g) hheavy
 have hGL : G * (4 * g) ^ 3 ≤ L := by
   simpa [G, L] using goMCLUL a X g
 have hLP : L ≤ 6 * P := by
   dsimp [L, P]
   exact (Finset.card_le_card
     (alHULPT a X g)).trans
       (caOLSMS a X)
 have hscaled : 6 * (R * g ^ 3) ≤ G * (4 * g) ^ 3 := by
   calc
     6 * (R * g ^ 3) ≤ 6 * ((10 * G) * g ^ 3) := by
       exact Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right (g ^ 3) hRG)
     _ ≤ G * (4 * g) ^ 3 := by ring_nf; omega
 have : 6 * (R * g ^ 3) ≤ 6 * P := hscaled.trans (hGL.trans hLP)
 exact Nat.le_of_mul_le_mul_left this (by norm_num)
theorem cmHFPP {B : Nat} (F : CMHeckeFamily B) :
   0 < F.blocks.prod id := by
 exact Finset.prod_pos fun a ha =>
   Nat.zero_lt_of_lt (F.modulus_gt_one a ha)
noncomputable instance cmHeckeBlockNeZero
   {B : Nat} (F : CMHeckeFamily B) (a : F.blocks) :
   NeZero (a : Nat) :=
 ⟨(Nat.zero_lt_of_lt (F.modulus_gt_one a a.2)).ne'⟩
def bloRC {B : Nat} (F : CMHeckeFamily B) :
   ZMod (F.blocks.prod id) ≃+*
     ((a : F.blocks) → ZMod (a : Nat)) := by
 let e := ZMod.prodEquivPi (fun a : F.blocks => (a : Nat)) (by
   intro a b hab
   exact F.pairwise_coprime a a.2 b b.2 (fun h => hab (Subtype.ext h)))
 have hprod : (∏ a : F.blocks, (a : Nat)) = F.blocks.prod id := by
   simpa using (Finset.prod_coe_sort (s := F.blocks) (f := id))
 exact (ZMod.ringEquivCongr hprod.symm).trans e
def bloUC {B : Nat} (F : CMHeckeFamily B) :
   (ZMod (F.blocks.prod id))ˣ ≃*
     ((a : F.blocks) → (ZMod (a : Nat))ˣ) :=
 (Units.mapEquiv (bloRC F).toMulEquiv).trans MulEquiv.piUnits
def bloHU {B : Nat} (F : CMHeckeFamily B) (a : F.blocks) :
   Finset (ZMod (a : Nat))ˣ := by
 letI : NeZero (a : Nat) :=
   ⟨(Nat.zero_lt_of_lt (F.modulus_gt_one a a.2)).ne'⟩
 exact heaU (a : Nat) F.cutoff
   (priCT F.blocks F.cutoff (a : Nat))
def gloHU {B : Nat} (F : CMHeckeFamily B)
   [NeZero (F.blocks.prod id)] :
   Finset (ZMod (F.blocks.prod id))ˣ :=
 Finset.univ.filter fun u =>
   ∀ a : F.blocks,
     (bloUC F u) a ∈ bloHU F a
def glHUEP {B : Nat} (F : CMHeckeFamily B)
   [NeZero (F.blocks.prod id)] :
   {u // u ∈ gloHU F} ≃
     ((a : F.blocks) →
       {v : (ZMod (a : Nat))ˣ //
         v ∈ bloHU F a}) where
 toFun u a := ⟨bloUC F u.1 a,
   (Finset.mem_filter.mp u.2).2 a⟩
 invFun u := ⟨(bloUC F).symm (fun a => (u a).1), by
   rw [gloHU, Finset.mem_filter]
   refine ⟨Finset.mem_univ _, ?_⟩
   intro a
   simpa using (u a).2⟩
 left_inv u := by
   apply Subtype.ext
   exact (bloUC F).symm_apply_apply u.1
 right_inv u := by
   funext a
   apply Subtype.ext
   exact congrFun ((bloUC F).apply_symm_apply fun a => (u a).1) a
theorem carGHU {B : Nat} (F : CMHeckeFamily B)
   [NeZero (F.blocks.prod id)] :
   (gloHU F).card =
     ∏ a : F.blocks, (bloHU F a).card := by
 calc
   (gloHU F).card =
       Fintype.card {u // u ∈ gloHU F} :=
     (Fintype.card_coe _).symm
   _ = Fintype.card ((a : F.blocks) →
       {v : (ZMod (a : Nat))ˣ //
         v ∈ bloHU F a}) :=
     Fintype.card_congr (glHUEP F)
   _ = ∏ a : F.blocks,
       Fintype.card {v : (ZMod (a : Nat))ˣ //
         v ∈ bloHU F a} := by
     rw [Fintype.card_pi]
   _ = ∏ a : F.blocks, (bloHU F a).card := by
     simp only [Fintype.card_coe]
theorem totBP {B : Nat} (F : CMHeckeFamily B)
   [NeZero (F.blocks.prod id)] :
   (F.blocks.prod id).totient =
     ∏ a : F.blocks, (a : Nat).totient := by
 have hcard := Fintype.card_congr (bloUC F).toEquiv
 rw [ZMod.card_units_eq_totient, Fintype.card_pi] at hcard
 simpa only [ZMod.card_units_eq_totient] using hcard
theorem exSPHOF
   {B : Nat} (F : CMHeckeFamily B)
   [NeZero (F.blocks.prod id)]
   (C : Nat)
   (hglobal :
     (F.blocks.prod id).totient ≤ C * (gloHU F).card)
   (hpower : C * 7 ^ F.blocks.card ≤ 10 ^ F.blocks.card) :
   ∃ a : F.blocks,
     7 * (a : Nat).totient ≤ 10 * (bloHU F a).card := by
 by_contra hnone
 push Not at hnone
 have hstrict : ∀ a : F.blocks,
     10 * (bloHU F a).card < 7 * (a : Nat).totient := by
   intro a
   exact hnone a
 have htotientPos : 0 < (F.blocks.prod id).totient :=
   Nat.totient_pos.mpr (NeZero.pos (F.blocks.prod id))
 have hglobalHeavyPos : 0 < (gloHU F).card := by
   have hproductPos : 0 < C * (gloHU F).card :=
     htotientPos.trans_le hglobal
   exact Nat.pos_of_mul_pos_left hproductPos
 have hheavyProductNe :
     (∏ a : F.blocks, (bloHU F a).card) ≠ 0 := by
   rw [← carGHU F]
   omega
 have hfactorPos : ∀ a : F.blocks,
     0 < 10 * (bloHU F a).card := by
   intro a
   have haNe : (bloHU F a).card ≠ 0 :=
     (Finset.prod_ne_zero_iff.mp hheavyProductNe) a (Finset.mem_univ a)
   exact Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero haNe)
 have huniv : (Finset.univ : Finset F.blocks).Nonempty := by
   obtain ⟨a, ha⟩ := F.blocks_nonempty
   exact ⟨⟨a, ha⟩, Finset.mem_univ _⟩
 have hprodStrict :
     (∏ a : F.blocks, 10 * (bloHU F a).card) <
       ∏ a : F.blocks, 7 * (a : Nat).totient := by
   exact Finset.prod_lt_prod_of_nonempty
     (fun a _ha => hfactorPos a) (fun a _ha => hstrict a) huniv
 have hprodStrict' :
     10 ^ F.blocks.card *
         (∏ a : F.blocks, (bloHU F a).card) <
       7 ^ F.blocks.card *
         (∏ a : F.blocks, (a : Nat).totient) := by
   simpa [Finset.prod_mul_distrib, Fintype.card_coe] using hprodStrict
 have hglobal' :
     (∏ a : F.blocks, (a : Nat).totient) ≤
       C * (∏ a : F.blocks, (bloHU F a).card) := by
   rw [totBP F, carGHU F] at hglobal
   exact hglobal
 have hreverse :
     7 ^ F.blocks.card *
         (∏ a : F.blocks, (a : Nat).totient) ≤
       10 ^ F.blocks.card *
         (∏ a : F.blocks, (bloHU F a).card) := by
   calc
     7 ^ F.blocks.card *
         (∏ a : F.blocks, (a : Nat).totient) ≤
         7 ^ F.blocks.card *
           (C * ∏ a : F.blocks, (bloHU F a).card) :=
       Nat.mul_le_mul_left _ hglobal'
     _ = (C * 7 ^ F.blocks.card) *
           (∏ a : F.blocks, (bloHU F a).card) := by ring
     _ ≤ 10 ^ F.blocks.card *
           (∏ a : F.blocks, (bloHU F a).card) :=
       Nat.mul_le_mul_right _ hpower
 omega
end
end K3Lean.ErdosBrunTitchmarsh
end
section

namespace K3Lean.BrunTitchmarshReduction
open K3Lean.CMProof
open K3Lean.ErdosBrunTitchmarsh
open K3Lean.FiniteLifting
open K3Lean.PublishedInputs
open scoped BigOperators
noncomputable section
open scoped Nat.Prime
theorem caPBUPC (X : Nat) :
   (priBUT X).card = Nat.primeCounting X := by
 simpa only [priBUT, Nat.primesLE_eq_filter_range] using
   Nat.primesLE_card_eq_primeCounting X
theorem loNLSD3 {A : Nat} (hA : 256 ≤ A) :
   Real.log (A : Real) ≤ 7 * (A : Real) / 320 := by
 have h256mem : (256 : Real) ∈ Set.Ici (Real.exp 1) := by
   exact Real.exp_one_lt_three.le.trans (by norm_num)
 change Real.exp 1 ≤ 256 at h256mem
 have hAmem : (A : Real) ∈ Set.Ici (Real.exp 1) := by
   exact h256mem.trans (by exact_mod_cast hA)
 change Real.exp 1 ≤ (A : Real) at hAmem
 have hratio := Real.log_div_self_antitoneOn h256mem hAmem
   (by exact_mod_cast hA)
 have hlog256 : Real.log (256 : Real) = 8 * Real.log 2 := by
   rw [show (256 : Real) = 2 ^ 8 by norm_num, Real.log_pow]
   norm_num
 have hconst : Real.log (256 : Real) / 256 ≤ (7 : Real) / 320 := by
   rw [hlog256]
   nlinarith [Real.log_two_lt_d9]
 have hratio' : Real.log (A : Real) / (A : Real) ≤ (7 : Real) / 320 :=
   hratio.trans hconst
 have hApos : (0 : Real) < A := by positivity
 rw [div_le_iff₀ hApos] at hratio'
 nlinarith
theorem loSSLD6 {A : Nat} (hA : 256 ≤ A) :
   Real.log (((A : Real) ^ 2) + 1) ≤ (A : Real) ^ 2 / 64 := by
 have hAreal : (256 : Real) ≤ A := by exact_mod_cast hA
 have hApos : (0 : Real) < A := by positivity
 have hXpos : (0 : Real) < (A : Real) ^ 2 := sq_pos_of_pos hApos
 have harg : (A : Real) ^ 2 + 1 ≤ 2 * (A : Real) ^ 2 := by
   nlinarith
 have hlog := Real.log_le_log (by positivity) harg
 have hlogA : Real.log (A : Real) ≤ (A : Real) :=
   Real.log_le_self hApos.le
 have hlogTwo : Real.log 2 ≤ 1 :=
   (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
 rw [Real.log_mul (by norm_num) (ne_of_gt hXpos), Real.log_pow] at hlog
 norm_num at hlog
 nlinarith [sq_nonneg ((A : Real) - 256)]
theorem chPBSL {A : Nat} (hA : 256 ≤ A) :
   (A : Real) ^ 2 ≤
     3 * Real.log (A : Real) *
       ((priBUT (A ^ 2)).card : Real) := by
 have hApos : (0 : Real) < A := by positivity
 have hlogApos : 0 < Real.log (A : Real) :=
   Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 256) hA))
 have hlogX : Real.log ((A ^ 2 : Nat) : Real) =
     2 * Real.log (A : Real) := by
   simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
 have hlogXpos : 0 < Real.log ((A ^ 2 : Nat) : Real) := by
   rw [hlogX]
   positivity
 have hnumLower :
     (2 : Real) * (A : Real) ^ 2 / 3 ≤
       ((A : Real) ^ 2) * Real.log 2 -
         Real.log (((A : Real) ^ 2) + 1) := by
   have hlogTwo : (11 : Real) / 16 ≤ Real.log 2 := by
     nlinarith [Real.log_two_gt_d9]
   have hmul := mul_le_mul_of_nonneg_left hlogTwo
     (sq_nonneg (A : Real))
   have hsucc := loSSLD6 hA
   nlinarith
 have hcheb := Chebyshev.pi_ge (A ^ 2)
 rw [Nat.cast_pow] at hcheb
 have hlogXpos' : 0 < Real.log ((A : Real) ^ 2) := by
   rw [Real.log_pow]
   positivity
 have hnumUpper :
     ((A : Real) ^ 2) * Real.log 2 -
         Real.log (((A : Real) ^ 2) + 1) ≤
       (Nat.primeCounting (A ^ 2) : Real) *
         Real.log ((A : Real) ^ 2) := by
   exact (div_le_iff₀ hlogXpos').mp hcheb
 have hcard := caPBUPC (A ^ 2)
 rw [Real.log_pow, ← hcard] at hnumUpper
 norm_num at hnumUpper
 nlinarith
theorem fiMLPBS {A : Nat} (hA : 256 ≤ A) :
   15 * A ≤ (priBUT (A ^ 2)).card := by
 have hpi := chPBSL hA
 have hlog := loNLSD3 hA
 have hApos : (0 : Real) < A := by positivity
 have hPnonneg : (0 : Real) ≤ (priBUT (A ^ 2)).card := by positivity
 have hscaled : (320 : Real) * A ≤
     21 * (priBUT (A ^ 2)).card := by
   nlinarith
 exact_mod_cast (show (15 : Real) * A ≤
   (priBUT (A ^ 2)).card by nlinarith)
theorem cmHFPG2 {B : Nat}
   (F : CMHeckeFamily B) : 256 ≤ F.blocks.prod id := by
 calc
   256 = 2 ^ 8 := by norm_num
   _ ≤ 2 ^ F.blocks.card :=
     Nat.pow_le_pow_right (by norm_num) F.enough_blocks
   _ ≤ F.blocks.prod id := by
     rw [← Finset.prod_const]
     exact Finset.prod_le_prod' fun a ha =>
       Nat.succ_le_iff.mpr (F.modulus_gt_one a ha)
def ligU (a X g : Nat) [NeZero a] : Finset (ZMod a)ˣ :=
 (heaU a X g)ᶜ
def ligPL (a X g : Nat) [NeZero a] : Finset Nat :=
 (ligU a X g).biUnion fun u =>
   priIC a X (u : ZMod a).val
theorem ligCCL
   {a X g : Nat} [NeZero a] {u : (ZMod a)ˣ}
   (hu : u ∈ ligU a X g) :
   (priIC a X (u : ZMod a).val).card ≤ 4 * g := by
 have hnot : u ∉ heaU a X g := Finset.mem_compl.mp hu
 have hnot' : ¬4 * g ≤
     (priIC a X (u : ZMod a).val).card := by
   simpa [heaU] using hnot
 omega
theorem caLPLL (a X g : Nat) [NeZero a] :
   (ligPL a X g).card ≤ 4 * g * a.totient := by
 have hunion : (ligPL a X g).card ≤
     (ligU a X g).card * (4 * g) := by
   exact Finset.card_biUnion_le_card_mul _ _ _ fun u hu =>
     ligCCL hu
 have hclasses : (ligU a X g).card ≤ a.totient := by
   simpa [ZMod.card_units_eq_totient] using
     Finset.card_le_univ (ligU a X g)
 calc
   (ligPL a X g).card ≤
       (ligU a X g).card * (4 * g) := hunion
   _ ≤ a.totient * (4 * g) := Nat.mul_le_mul_right _ hclasses
   _ = 4 * g * a.totient := by ring
def famLPL {B : Nat} (F : CMHeckeFamily B) :
   Finset Nat :=
 (Finset.univ : Finset F.blocks).biUnion fun a =>
   ligPL (a : Nat) F.cutoff
     (priCT F.blocks F.cutoff (a : Nat))
theorem bloLSL {B : Nat} (F : CMHeckeFamily B)
   (a : F.blocks) :
   2 * F.blocks.card *
       (ligPL (a : Nat) F.cutoff
         (priCT F.blocks F.cutoff (a : Nat))).card ≤
     (priBUT F.cutoff).card := by
 let P := (priBUT F.cutoff).card
 let m := F.blocks.card
 let phi := (a : Nat).totient
 let g := priCT F.blocks F.cutoff (a : Nat)
 have hlight :
     (ligPL (a : Nat) F.cutoff g).card ≤ 4 * g * phi :=
   caLPLL (a : Nat) F.cutoff g
 have hdiv : g * (8 * m * phi) ≤ P := by
   dsimp [g, priCT, P, m, phi]
   exact Nat.div_mul_le_self _ _
 dsimp [P, m, phi, g] at hlight hdiv ⊢
 calc
   2 * F.blocks.card *
       (ligPL (a : Nat) F.cutoff
         (priCT F.blocks F.cutoff (a : Nat))).card ≤
       2 * F.blocks.card *
         (4 * priCT F.blocks F.cutoff (a : Nat) *
           (a : Nat).totient) :=
     Nat.mul_le_mul_left _ hlight
   _ = priCT F.blocks F.cutoff (a : Nat) *
         (8 * F.blocks.card * (a : Nat).totient) := by ring
   _ ≤ (priBUT F.cutoff).card := hdiv
theorem twMFLCL {B : Nat}
   (F : CMHeckeFamily B) :
   2 * (famLPL F).card ≤
     (priBUT F.cutoff).card := by
 let P := (priBUT F.cutoff).card
 let m := F.blocks.card
 have hm : 0 < m := by
   dsimp [m]
   exact lt_of_lt_of_le (by norm_num) F.enough_blocks
 have hsumScaled :
     2 * m *
         (∑ a : F.blocks,
           (ligPL (a : Nat) F.cutoff
             (priCT F.blocks F.cutoff (a : Nat))).card) ≤
       m * P := by
   calc
     2 * m *
         (∑ a : F.blocks,
           (ligPL (a : Nat) F.cutoff
             (priCT F.blocks F.cutoff (a : Nat))).card) =
         ∑ a : F.blocks,
           2 * m *
             (ligPL (a : Nat) F.cutoff
               (priCT F.blocks F.cutoff (a : Nat))).card := by
       rw [Finset.mul_sum]
     _ ≤ ∑ _a : F.blocks, P := by
       exact Finset.sum_le_sum fun a _ha => by
         simpa [m, P] using bloLSL F a
     _ = m * P := by simp [m]
 have hsum :
     2 * (∑ a : F.blocks,
       (ligPL (a : Nat) F.cutoff
         (priCT F.blocks F.cutoff (a : Nat))).card) ≤ P := by
   apply Nat.le_of_mul_le_mul_left
   · simpa [mul_assoc, mul_left_comm, mul_comm] using hsumScaled
   · exact hm
 have hunion : (famLPL F).card ≤
     ∑ a : F.blocks,
       (ligPL (a : Nat) F.cutoff
         (priCT F.blocks F.cutoff (a : Nat))).card := by
   exact Finset.card_biUnion_le
 dsimp [P] at hsum ⊢
 exact (Nat.mul_le_mul_left 2 hunion).trans hsum
def nonPB {B : Nat} (F : CMHeckeFamily B) :
   Finset Nat :=
 (priBUT F.cutoff).filter fun p =>
   ¬p.Coprime (F.blocks.prod id)
theorem caNPBL {B : Nat}
   (F : CMHeckeFamily B) :
   (nonPB F).card ≤ F.blocks.prod id := by
 let A := F.blocks.prod id
 have hApos : 0 < A := cmHFPP F
 have hsub : nonPB F ⊆ Finset.Icc 1 A := by
   intro p hp
   have hp' := Finset.mem_filter.mp hp
   have hpPrime : p.Prime := (Finset.mem_filter.mp hp'.1).2
   have hpDiv : p ∣ A := by
     by_contra hnot
     exact hp'.2 ((hpPrime.coprime_iff_not_dvd).mpr hnot)
   exact Finset.mem_Icc.mpr
     ⟨hpPrime.one_le, Nat.le_of_dvd hApos hpDiv⟩
 calc
   (nonPB F).card ≤ (Finset.Icc 1 A).card :=
     Finset.card_le_card hsub
   _ = A := by simp
   _ = F.blocks.prod id := rfl
def gloHPL {B : Nat} (F : CMHeckeFamily B)
   [NeZero (F.blocks.prod id)] : Finset Nat :=
 (gloHU F).biUnion fun u =>
   priIC (F.blocks.prod id) F.cutoff
     (u : ZMod (F.blocks.prod id)).val
theorem blUCUCA
   {B : Nat} (F : CMHeckeFamily B)
   [NeZero (F.blocks.prod id)]
   (p : Nat) (hpA : p.Coprime (F.blocks.prod id))
   (a : F.blocks) :
   (((bloUC F (ZMod.unitOfCoprime p hpA)) a :
       (ZMod (a : Nat))ˣ) : ZMod (a : Nat)) = p := by
 change (bloRC F (p : ZMod (F.blocks.prod id))) a =
   (p : ZMod (a : Nat))
 exact congrFun (map_natCast (bloRC F) p) a
theorem priBC {B : Nat} (F : CMHeckeFamily B)
   [NeZero (F.blocks.prod id)] :
   priBUT F.cutoff ⊆
     (gloHPL F ∪
       famLPL F) ∪
         nonPB F := by
 intro p hp
 have hp' := Finset.mem_filter.mp hp
 have hpRange : p ∈ Finset.range F.cutoff.succ := hp'.1
 have hpPrime : p.Prime := hp'.2
 let A := F.blocks.prod id
 by_cases hpA : p.Coprime A
 · let u : (ZMod A)ˣ := ZMod.unitOfCoprime p hpA
   by_cases hu : u ∈ gloHU F
   · rw [Finset.mem_union]
     left
     rw [Finset.mem_union]
     left
     rw [gloHPL]
     refine Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩
     rw [priIC, Finset.mem_filter]
     refine ⟨hpRange, hpPrime, ?_⟩
     simpa [u, A, ZMod.val_natCast]
   · rw [Finset.mem_union]
     left
     rw [Finset.mem_union]
     right
     have hnotAll : ¬∀ a : F.blocks,
         (bloUC F u) a ∈ bloHU F a := by
       intro hall
       apply hu
       rw [gloHU, Finset.mem_filter]
       exact ⟨Finset.mem_univ _, hall⟩
     push Not at hnotAll
     obtain ⟨a, ha⟩ := hnotAll
     let v : (ZMod (a : Nat))ˣ := (bloUC F u) a
     have hvLight : v ∈ ligU (a : Nat) F.cutoff
         (priCT F.blocks F.cutoff (a : Nat)) := by
       rw [ligU, Finset.mem_compl]
       simpa [v, bloHU] using ha
     rw [famLPL]
     refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ?_⟩
     rw [ligPL]
     refine Finset.mem_biUnion.mpr ⟨v, hvLight, ?_⟩
     rw [priIC, Finset.mem_filter]
     refine ⟨hpRange, hpPrime, ?_⟩
     have hvEq := blUCUCA F p hpA a
     have hval := congrArg ZMod.val hvEq
     simpa [v, u, A, ZMod.val_natCast] using hval.symm
 · rw [Finset.mem_union]
   right
   rw [nonPB, Finset.mem_filter]
   exact ⟨hp, hpA⟩
theorem thMPBGH
   {B : Nat} (F : CMHeckeFamily B)
   [NeZero (F.blocks.prod id)] :
   13 * (priBUT F.cutoff).card ≤
     30 * (gloHPL F).card := by
 let G := (gloHPL F).card
 let L := (famLPL F).card
 let D := (nonPB F).card
 let P := (priBUT F.cutoff).card
 have hcover := Finset.card_le_card (priBC F)
 have hfirst := Finset.card_union_le
   (gloHPL F) (famLPL F)
 have hsecond := Finset.card_union_le
   (gloHPL F ∪ famLPL F)
   (nonPB F)
 have hPcover : P ≤ G + L + D := by
   dsimp [P, G, L, D]
   omega
 have hlight : 2 * L ≤ P := by
   simpa [L, P] using twMFLCL F
 have hdividing : D ≤ F.blocks.prod id := by
   simpa [D] using caNPBL F
 have hA256 := cmHFPG2 F
 have hfifteen : 15 * (F.blocks.prod id) ≤ P := by
   dsimp [P]
   rw [F.cutoff_eq]
   exact fiMLPBS hA256
 have hnonunit : 15 * D ≤ P :=
   (Nat.mul_le_mul_left 15 hdividing).trans hfifteen
 omega
end
end K3Lean.BrunTitchmarshReduction
end
section

namespace K3Lean.LocalTraceFormula
open K3Lean.CMProof
open K3Lean.LocalMultiplicativity
open K3Lean.PublishedInputs
open K3Lean.SourceTheorems
noncomputable section
abbrev ferANP (p : Nat) :=
 {uv : ZMod p × ZMod p //
   IsUnit uv.1 ∧ IsUnit uv.2 ∧ 1 + uv.1 ^ 3 + uv.2 ^ 3 = 0}
abbrev uniCR (p : Nat) :=
 {u : (ZMod p)ˣ // u ^ 3 = 1}
def inPUCRE (p : Nat) [Fact p.Prime] :
   ferICP p ≃ uniCR p where
 toFun v := by
   have hv : v.1 ≠ 0 := by
     intro hv
     have h := v.2
     rw [hv] at h
     simp at h
   refine ⟨Units.mk0 (-v.1) (neg_ne_zero.mpr hv), ?_⟩
   apply Units.ext
   change (-v.1) ^ 3 = (1 : ZMod p)
   have hpow : v.1 ^ 3 = -(1 : ZMod p) := by
     linear_combination v.2
   rw [neg_pow, hpow]
   norm_num
 invFun u := by
   refine ⟨-(u.1 : ZMod p), ?_⟩
   have hpow : ((u.1 : (ZMod p)ˣ) ^ 3 : ZMod p) = 1 := by
     have h := congr_arg ((↑) : (ZMod p)ˣ → ZMod p) u.2
     simpa using h
   rw [neg_pow, hpow]
   norm_num
 left_inv v := by
   apply Subtype.ext
   simp
 right_inv u := by
   apply Subtype.ext
   apply Units.ext
   simp
theorem caFICP (p : Nat) (hp : p.Prime) :
   Nat.card (ferICP p) = (p - 1).gcd 3 := by
 letI : NeZero p := ⟨hp.ne_zero⟩
 letI : Fact p.Prime := ⟨hp⟩
 letI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
 calc
   Nat.card (ferICP p) =
       Nat.card (uniCR p) :=
     Nat.card_congr (inPUCRE p)
   _ = Nat.card
         (MonoidHom.ker (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ)) := by
     congr 1
   _ = (Nat.card (ZMod p)ˣ).gcd 3 :=
     IsCyclic.card_powMonoidHom_ker ((ZMod p)ˣ) 3
   _ = (p - 1).gcd 3 := by
     congr 1
     rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
def ferAPE (p : Nat) [Fact p.Prime] :
   ferACP p ≃
     ferANP p ⊕
       (ferICP p ⊕ ferICP p) where
 toFun P :=
   if hu : P.1.1 = 0 then
     Sum.inr (Sum.inl ⟨P.1.2, by simpa [hu] using P.2⟩)
   else if hv : P.1.2 = 0 then
     Sum.inr (Sum.inr ⟨P.1.1, by simpa [hv] using P.2⟩)
   else
     Sum.inl ⟨P.1, (isUnit_iff_ne_zero.mpr hu),
       (isUnit_iff_ne_zero.mpr hv), P.2⟩
 invFun P :=
   match P with
   | Sum.inl uv => ⟨uv.1, uv.2.2.2⟩
   | Sum.inr (Sum.inl v) => ⟨(0, v.1), by simpa using v.2⟩
   | Sum.inr (Sum.inr u) => ⟨(u.1, 0), by simpa using u.2⟩
 left_inv P := by
   by_cases hu : P.1.1 = 0
   · apply Subtype.ext
     apply Prod.ext <;> simp [hu]
   · by_cases hv : P.1.2 = 0
     · apply Subtype.ext
       apply Prod.ext <;> simp [hu, hv]
     · apply Subtype.ext
       apply Prod.ext <;> simp [hu, hv]
 right_inv P := by
   rcases P with uv | P
   · have hu : uv.1.1 ≠ 0 := isUnit_iff_ne_zero.mp uv.2.1
     have hv : uv.1.2 ≠ 0 := isUnit_iff_ne_zero.mp uv.2.2.1
     simp [hu, hv]
   · rcases P with v | u
     · simp
     · have hu : u.1 ≠ 0 := by
         intro hu
         have h := u.2
         rw [hu] at h
         simp at h
       simp [hu]
theorem caFACP (p : Nat) (hp : p.Prime) :
   Nat.card (ferACP p) =
     Nat.card (ferANP p) +
       2 * Nat.card (ferICP p) := by
 letI : NeZero p := ⟨hp.ne_zero⟩
 letI : Fact p.Prime := ⟨hp⟩
 rw [Nat.card_congr (ferAPE p)]
 simp only [Nat.card_sum]
 omega
theorem caFICEO
   (p : Nat) (hp : p.Prime) (hmod : p % 3 = 1) :
   Nat.card (ferICP p) = 3 := by
 rw [caFICP p hp]
 apply Nat.gcd_eq_right
 refine ⟨p / 3, ?_⟩
 have hdivision := Nat.mod_add_div p 3
 omega
theorem cuBOMET
   (p : Nat) (hp : p.Prime) (hmod : p % 3 = 2) :
   Function.Bijective (fun x : ZMod p => x ^ 3) := by
 letI : NeZero p := ⟨hp.ne_zero⟩
 letI : Fact p.Prime := ⟨hp⟩
 have hdecomp : p - 1 = 1 + 3 * (p / 3) := by
   have hdivision := Nat.mod_add_div p 3
   omega
 have hcop : (p - 1).Coprime 3 := by
   rw [hdecomp, Nat.coprime_add_mul_left_left]
   simp
 have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
   calc
     Nat.card (ZMod p)ˣ = Fintype.card (ZMod p)ˣ := Nat.card_eq_fintype_card
     _ = Fintype.card (ZMod p) - 1 := Fintype.card_units (ZMod p)
     _ = p - 1 := by rw [ZMod.card]
 have hunit : Function.Bijective (fun u : (ZMod p)ˣ => u ^ 3) := by
   apply Nat.Coprime.pow_left_bijective
   rw [hcard]
   exact hcop
 constructor
 · intro x y hxy
   change x ^ 3 = y ^ 3 at hxy
   by_cases hx : x = 0
   · subst x
     have hy3 : y ^ 3 = 0 := by simpa using hxy.symm
     have hy : y = 0 := (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp hy3
     exact hy.symm
   · by_cases hy : y = 0
     · subst y
       have hx3 : x ^ 3 = 0 := by simpa using hxy
       exact (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp hx3
     · let ux : (ZMod p)ˣ := Units.mk0 x hx
       let uy : (ZMod p)ˣ := Units.mk0 y hy
       have huxy : ux ^ 3 = uy ^ 3 := by
         apply Units.ext
         exact hxy
       have huv : ux = uy := hunit.1 huxy
       exact congr_arg ((↑) : (ZMod p)ˣ → ZMod p) huv
 · intro y
   by_cases hy : y = 0
   · exact ⟨0, by simp [hy]⟩
   · let uy : (ZMod p)ˣ := Units.mk0 y hy
     obtain ⟨ux, hux⟩ := hunit.2 uy
     refine ⟨(ux : ZMod p), ?_⟩
     have h := congr_arg ((↑) : (ZMod p)ˣ → ZMod p) hux
     exact h
def feAEOCB
   (p : Nat) [NeZero p]
   (hcube : Function.Bijective (fun x : ZMod p => x ^ 3)) :
   ZMod p ≃ ferACP p := by
 let e : ZMod p ≃ ZMod p :=
   Equiv.ofBijective (fun x : ZMod p => x ^ 3) hcube
 refine
   { toFun := fun u =>
       ⟨(u, e.symm (-1 - u ^ 3)), by
         have hroot := e.apply_symm_apply (-1 - u ^ 3)
         change (e.symm (-1 - u ^ 3)) ^ 3 = -1 - u ^ 3 at hroot
         change 1 + u ^ 3 + (e.symm (-1 - u ^ 3)) ^ 3 = 0
         rw [hroot]
         ring⟩
     invFun := fun P => P.1.1
     left_inv := fun _ => rfl
     right_inv := ?_ }
 intro P
 apply Subtype.ext
 apply Prod.ext
 · rfl
 · apply hcube.1
   have hroot := e.apply_symm_apply (-1 - P.1.1 ^ 3)
   change (e.symm (-1 - P.1.1 ^ 3)) ^ 3 = -1 - P.1.1 ^ 3 at hroot
   change (e.symm (-1 - P.1.1 ^ 3)) ^ 3 = P.1.2 ^ 3
   calc
     (e.symm (-1 - P.1.1 ^ 3)) ^ 3 = -1 - P.1.1 ^ 3 := hroot
     _ = P.1.2 ^ 3 := by
       have hsum : 1 + P.1.1 ^ 3 = -(P.1.2 ^ 3) :=
         eq_neg_of_add_eq_zero_left P.2
       calc
         -1 - P.1.1 ^ 3 = -(1 + P.1.1 ^ 3) := by ring
         _ = -(-(P.1.2 ^ 3)) := congr_arg Neg.neg hsum
         _ = P.1.2 ^ 3 := neg_neg _
theorem feFTEET
   (p : Nat) (hp : p.Prime) (hmod : p % 3 = 2) :
   fermatFrobeniusTrace p = 0 := by
 letI : NeZero p := ⟨hp.ne_zero⟩
 have hcube := cuBOMET p hp hmod
 have haffine : Nat.card (ferACP p) = p := by
   calc
     Nat.card (ferACP p) = Nat.card (ZMod p) :=
       Nat.card_congr (feAEOCB p hcube).symm
     _ = p := by
       rw [Nat.card_eq_fintype_card, ZMod.card]
 have hdecomp : p - 1 = 1 + 3 * (p / 3) := by
   have hdivision := Nat.mod_add_div p 3
   omega
 have hcop : (p - 1).Coprime 3 := by
   rw [hdecomp, Nat.coprime_add_mul_left_left]
   simp
 have hinfinity : Nat.card (ferICP p) = 1 := by
   rw [caFICP p hp]
   exact Nat.coprime_iff_gcd_eq_one.mp hcop
 have hcount : ferPPC p = p + 1 := by
   rw [ferPPC, haffine, hinfinity]
 rw [fermatFrobeniusTrace, hcount]
 omega
theorem moTEONZ
   (p : Nat) (hp : p.Prime) (hthree : 3 < p)
   (htrace : fermatFrobeniusTrace p ≠ 0) :
   p % 3 = 1 := by
 have hlt : p % 3 < 3 := Nat.mod_lt p (by norm_num)
 have hnezero : p % 3 ≠ 0 := by
   intro hzero
   have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hzero
   have heq : 3 = p :=
     (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdvd
   omega
 have hone_or_two : p % 3 = 1 ∨ p % 3 = 2 := by omega
 rcases hone_or_two with hone | htwo
 · exact hone
 · exact (htrace (feFTEET p hp htwo)).elim
def zLFSE (p : Nat) [Fact p.Prime] :
   ZLCS p ≃ (ZMod p)ˣ × ferANP p := by
 refine
   { toFun := fun t => by
       let a : (ZMod p)ˣ := Units.mk0 t.1.1 (isUnit_iff_ne_zero.mp t.2.1)
       let ai : ZMod p := t.1.1⁻¹
       refine ⟨a, ⟨(t.1.2.1 * ai, t.1.2.2 * ai), ?_, ?_, ?_⟩⟩
       · exact t.2.2.1.mul t.2.1.inv
       · exact t.2.2.2.1.mul t.2.1.inv
       · have hai : t.1.1 * ai = 1 := by
           exact ZMod.mul_inv_of_unit t.1.1 t.2.1
         calc
           1 + (t.1.2.1 * ai) ^ 3 + (t.1.2.2 * ai) ^ 3 =
               t.1.1 ^ 3 * ai ^ 3 +
                 t.1.2.1 ^ 3 * ai ^ 3 + t.1.2.2 ^ 3 * ai ^ 3 := by
             rw [← mul_pow, hai]
             simp [mul_pow]
           _ = (t.1.1 ^ 3 + t.1.2.1 ^ 3 + t.1.2.2 ^ 3) * ai ^ 3 := by
             ring
           _ = 0 := by rw [t.2.2.2.2, zero_mul]
     invFun := fun P =>
       ⟨((P.1 : ZMod p),
           (P.1 : ZMod p) * P.2.1.1,
           (P.1 : ZMod p) * P.2.1.2), by
         refine ⟨P.1.isUnit, P.1.isUnit.mul P.2.2.1,
           P.1.isUnit.mul P.2.2.2.1, ?_⟩
         calc
           (P.1 : ZMod p) ^ 3 +
                 ((P.1 : ZMod p) * P.2.1.1) ^ 3 +
                 ((P.1 : ZMod p) * P.2.1.2) ^ 3 =
               (P.1 : ZMod p) ^ 3 *
                 (1 + P.2.1.1 ^ 3 + P.2.1.2 ^ 3) := by
             ring
           _ = 0 := by rw [P.2.2.2.2, mul_zero]⟩
     left_inv := ?_
     right_inv := ?_ }
 · intro t
   apply Subtype.ext
   apply Prod.ext
   · rfl
   · apply Prod.ext
     · calc
         t.1.1 * (t.1.2.1 * t.1.1⁻¹) =
             t.1.2.1 * (t.1.1 * t.1.1⁻¹) := by ring
         _ = t.1.2.1 := by rw [ZMod.mul_inv_of_unit t.1.1 t.2.1, mul_one]
     · calc
         t.1.1 * (t.1.2.2 * t.1.1⁻¹) =
             t.1.2.2 * (t.1.1 * t.1.1⁻¹) := by ring
         _ = t.1.2.2 := by rw [ZMod.mul_inv_of_unit t.1.1 t.2.1, mul_one]
 · intro P
   apply Prod.ext
   · apply Units.ext
     rfl
   · apply Subtype.ext
     apply Prod.ext
     · calc
         (P.1 : ZMod p) * P.2.1.1 * (P.1 : ZMod p)⁻¹ =
             P.2.1.1 * ((P.1 : ZMod p) * (P.1 : ZMod p)⁻¹) := by ring
         _ = P.2.1.1 := by
           rw [ZMod.mul_inv_of_unit (P.1 : ZMod p) P.1.isUnit, mul_one]
     · calc
         (P.1 : ZMod p) * P.2.1.2 * (P.1 : ZMod p)⁻¹ =
             P.2.1.2 * ((P.1 : ZMod p) * (P.1 : ZMod p)⁻¹) := by ring
         _ = P.2.1.2 := by
           rw [ZMod.mul_inv_of_unit (P.1 : ZMod p) P.1.isUnit, mul_one]
theorem caZLCSM
   (p : Nat) (hp : p.Prime) :
   Nat.card (ZLCS p) =
     (p - 1) * Nat.card (ferANP p) := by
 letI : NeZero p := ⟨hp.ne_zero⟩
 letI : Fact p.Prime := ⟨hp⟩
 calc
   Nat.card (ZLCS p) =
       Nat.card ((ZMod p)ˣ × ferANP p) :=
     Nat.card_congr (zLFSE p)
   _ = Nat.card (ZMod p)ˣ * Nat.card (ferANP p) :=
     Nat.card_prod _ _
   _ = (p - 1) * Nat.card (ferANP p) := by
     congr 1
     calc
       Nat.card (ZMod p)ˣ = Fintype.card (ZMod p)ˣ := Nat.card_eq_fintype_card
       _ = Fintype.card (ZMod p) - 1 := Fintype.card_units (ZMod p)
       _ = p - 1 := by rw [ZMod.card]
theorem caLCSSM
   (p : Nat) (hp : p.Prime) :
   (locCS p).card =
     (p - 1) * Nat.card (ferANP p) := by
 letI : NeZero p := ⟨hp.ne_zero⟩
 calc
   (locCS p).card = Fintype.card (ZLCS p) :=
     caLCSEF hp.pos
   _ = Nat.card (ZLCS p) := Nat.card_eq_fintype_card.symm
   _ = (p - 1) * Nat.card (ferANP p) :=
     caZLCSM p hp
theorem fePPCAN
   (p : Nat) (hp : p.Prime) (hmod : p % 3 = 1) :
   ferPPC p =
     Nat.card (ferANP p) + 9 := by
 rw [ferPPC,
   caFACP p hp,
   caFICEO p hp hmod]
theorem feCLTF :
   K3Lean.SourceTheorems.FeCLTF := by
 intro p hp hthree htrace
 let A := Nat.card (ferANP p)
 have hmod : p % 3 = 1 :=
   moTEONZ p hp hthree htrace
 have hlocal : (locCS p).card = (p - 1) * A := by
   simpa [A] using caLCSSM p hp
 have hpoint : ferPPC p = A + 9 := by
   simpa [A] using
     fePPCAN p hp hmod
 have hfactor :
     (p : Int) - 8 - fermatFrobeniusTrace p = (A : Int) := by
   rw [fermatFrobeniusTrace, hpoint]
   push_cast
   ring
 rw [hfactor]
 have hpone : 1 ≤ p := hp.one_le
 calc
   ((locCS p).card : Int) = (((p - 1) * A : Nat) : Int) := by
     exact_mod_cast hlocal
   _ = ((p : Int) - 1) * (A : Int) := by
     rw [Nat.cast_mul, Nat.cast_sub hpone, Nat.cast_one]
end
end K3Lean.LocalTraceFormula
end
section

namespace K3Lean.StandardCorollaries
open K3Lean.CMProof
open K3Lean.FiniteLifting
open scoped BigOperators
def logLoss (Q : Nat) : Nat := 4 * (Nat.log 2 Q + 1) ^ 4
end K3Lean.StandardCorollaries
end
section

namespace K3Lean.SourceToPNT
open Filter Set
open K3Lean.CMProof
open K3Lean.FiniteLifting
open K3Lean.PublishedInputs
open K3Lean.SourceTheorems
open K3Lean.StandardCorollaries
open scoped BigOperators Topology
noncomputable section
theorem reLNLLT (n : Nat) :
   Real.log n ≤ (Nat.log 2 n + 1 : Nat) := by
 by_cases hn : n = 0
 · subst n
   simp
 have hnpos : (0 : Real) < n := by positivity
 have hpowNat : n < 2 ^ (Nat.log 2 n + 1) :=
   Nat.lt_pow_succ_log_self Nat.one_lt_two n
 have hpowReal : (n : Real) ≤ ((2 ^ (Nat.log 2 n + 1) : Nat) : Real) := by
   exact_mod_cast hpowNat.le
 have hlog := Real.log_le_log hnpos hpowReal
 rw [Nat.cast_pow, Real.log_pow] at hlog
 have hlogtwo : Real.log 2 ≤ 1 := by
   have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 2)
   norm_num at h ⊢
   exact h
 calc
   Real.log n ≤ (Nat.log 2 n + 1 : Real) * Real.log 2 := by
     simpa using hlog
   _ ≤ (((Nat.log 2 n + 1 : Nat) : Real)) := by
     have hnonneg : (0 : Real) ≤ Nat.log 2 n + 1 := by positivity
     have hmul := mul_le_mul_of_nonneg_left hlogtwo hnonneg
     simpa only [Nat.cast_add, Nat.cast_one, mul_one] using hmul
end
end K3Lean.SourceToPNT
end
section

namespace K3Lean.SourceToCM
open Filter Set
open K3Lean.CMProof
open K3Lean.FiniteLifting
open K3Lean.LocalMultiplicativity
open K3Lean.LocalTraceFormula
open K3Lean.PublishedInputs
open K3Lean.SourceTheorems
open K3Lean.SourceToPNT
open K3Lean.StandardCorollaries
open scoped BigOperators Topology
noncomputable section
def cmGD (T : Nat) : Nat := 32 * T ^ 4
def cmGE (B T : Nat) : Nat := 128 * T + B + 128
def cmBS (B T : Nat) : Nat :=
 cmGD T * cmGE B T
theorem twMPLSP {K : Nat} (hK : 0 < K) :
   2 * K ^ K ≤ (K + 1) ^ K := by
 have h := pow_add_mul_le_add_pow (R := Nat) (a := K) (b := 1)
   (by omega) (by omega) K
 obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
 simpa [pow_succ', Nat.mul_comm, two_mul] using h
theorem groLG {K E : Nat} (hK : 0 < K) :
   2 ^ E * K ^ (K * E) ≤ (K + 1) ^ (K * E) := by
 have hpow := Nat.pow_le_pow_left (twMPLSP hK) E
 simpa [mul_pow, pow_mul, Nat.mul_assoc] using hpow
theorem prFPGO {S : Finset Nat}
   (hne : S.Nonempty) (hprime : ∀ p ∈ S, Nat.Prime p) :
   1 < S.prod id := by
 obtain ⟨p, hp⟩ := hne
 have hpProd : p ≤ S.prod id :=
   Finset.single_le_prod' (f := id) (fun q hq => (hprime q hq).one_le) hp
 exact (hprime p hp).one_lt.trans_le hpProd
theorem copPFP {S₁ S₂ : Finset Nat}
   (hdisjoint : Disjoint S₁ S₂)
   (hprime₁ : ∀ p ∈ S₁, Nat.Prime p)
   (hprime₂ : ∀ p ∈ S₂, Nat.Prime p) :
   (S₁.prod id).Coprime (S₂.prod id) := by
 rw [Nat.coprime_prod_left_iff]
 intro p hp
 rw [Nat.coprime_prod_right_iff]
 intro q hq
 exact (Nat.coprime_primes (hprime₁ p hp) (hprime₂ q hq)).2 fun hpq => by
   subst q
   exact (Finset.disjoint_left.mp hdisjoint hp hq)
theorem neOCOOL {a b : Nat}
   (ha : 1 < a) (hab : a.Coprime b) : a ≠ b := by
 intro h
 subst b
 have haone : a = 1 := by
   have hgcd := hab.gcd_eq_one
   simpa using hgcd
 omega
end
end K3Lean.SourceToCM
end
section

namespace K3Lean.CMHeckeReduction
open Filter Set
open K3Lean.BrunTitchmarshReduction
open K3Lean.CMProof
open K3Lean.ErdosBrunTitchmarsh
open K3Lean.FiniteLifting
open K3Lean.LocalMultiplicativity
open K3Lean.LocalTraceFormula
open K3Lean.SourceTheorems
open K3Lean.SourceToCM
open K3Lean.SourceToPNT
open K3Lean.StandardCorollaries
open scoped BigOperators Topology
noncomputable section
theorem exDFCB
   {S : Finset Nat} {m n : Nat}
   (hcard : n * m ≤ S.card) :
   ∃ F : Fin n → Finset Nat,
     (∀ i, F i ⊆ S) ∧
     (∀ i, (F i).card = m) ∧
     Pairwise fun i j => Disjoint (F i) (F j) := by
 induction n generalizing S with
 | zero =>
     refine ⟨Fin.elim0, ?_, ?_, ?_⟩
     · intro i
       exact Fin.elim0 i
     · intro i
       exact Fin.elim0 i
     · intro i
       exact Fin.elim0 i
 | succ n ih =>
     have hmS : m ≤ S.card := by
       calc
         m = 1 * m := by simp
         _ ≤ (n + 1) * m :=
           Nat.mul_le_mul_right m (Nat.succ_le_succ (Nat.zero_le n))
         _ ≤ S.card := hcard
     obtain ⟨S₀, hS₀, hcard₀⟩ := Finset.exists_subset_card_eq hmS
     have hrestCard : n * m ≤ (S \ S₀).card := by
       rw [Finset.card_sdiff_of_subset hS₀, hcard₀]
       apply Nat.le_sub_of_add_le
       calc
         n * m + m = (n + 1) * m := by ring
         _ ≤ S.card := hcard
     obtain ⟨F, hFsub, hFcard, hFpair⟩ := ih hrestCard
     let G : Fin (n + 1) → Finset Nat := Fin.cases S₀ F
     have hS₀disjoint : ∀ i : Fin n, Disjoint S₀ (F i) := by
       intro i
       rw [Finset.disjoint_left]
       intro x hx₀ hxF
       have hxDiff := hFsub i hxF
       exact (Finset.mem_sdiff.mp hxDiff).2 hx₀
     refine ⟨G, ?_, ?_, ?_⟩
     · intro i
       refine Fin.cases hS₀ (fun j => ?_) i
       exact (hFsub j).trans Finset.sdiff_subset
     · intro i
       refine Fin.cases hcard₀ (fun j => hFcard j) i
     · intro i j hij
       refine Fin.cases ?_ (fun i' => ?_) i j hij
       · intro j hj
         refine Fin.cases (fun h => (h rfl).elim) (fun j' _ => ?_) j hj
         exact hS₀disjoint j'
       · intro j hj
         refine Fin.cases (fun _ => (hS₀disjoint i').symm)
           (fun j' hne => ?_) j hj
         exact hFpair (fun h => hne (congrArg Fin.succ h))
end
end K3Lean.CMHeckeReduction
end
section

namespace K3Lean.PrimePowerRemoval
open ArithmeticFunction Asymptotics Filter
open scoped BigOperators Topology
noncomputable section
def twiP (c : Nat → Real) (x : Real) : Real :=
 ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, c n * vonMangoldt n
def twiT (c : Nat → Real) (x : Real) : Real :=
 ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
   if Nat.Prime n then c n * Real.log n else 0
def twiPPR (c : Nat → Real) (x : Real) : Real :=
 ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Prime n),
   c n * vonMangoldt n
theorem twPESFS (c : Nat → Real) (x : Real) :
   twiP c x =
     ∑ n ∈ Finset.range (⌊x⌋₊ + 1), c n * vonMangoldt n := by
 rw [twiP, Nat.range_succ_eq_Icc_zero,
   Finset.Icc_eq_cons_Ioc (Nat.zero_le ⌊x⌋₊), Finset.sum_cons]
 simp
theorem twPNTSR
   (c : Nat → Real)
   (hDiscrete : Tendsto
     (fun N : Nat =>
       (∑ n ∈ Finset.range N, c n * vonMangoldt n) / (N : Real))
     atTop (nhds 0)) :
   Tendsto (fun x : Real => twiP c x / x) atTop (nhds 0) := by
 have hIndex : Tendsto (fun x : Real => ⌊x⌋₊ + 1) atTop atTop := by
   rw [tendsto_atTop]
   intro N
   filter_upwards
     [tendsto_nat_floor_atTop.eventually (eventually_ge_atTop N)] with x hx
   omega
 have hComposed := hDiscrete.comp hIndex
 have hInv : Tendsto (fun x : Real => 1 / x) atTop (nhds 0) := by
   simpa only [one_div] using (tendsto_inv_atTop_zero :
     Tendsto (fun x : Real => x⁻¹) atTop (nhds 0))
 have hRatio : Tendsto
     (fun x : Real => ((⌊x⌋₊ + 1 : Nat) : Real) / x)
     atTop (nhds 1) := by
   convert (tendsto_nat_floor_div_atTop (R := Real)).add hInv using 1
   · funext x
     push_cast
     ring
   · norm_num
 have hProduct := hComposed.mul hRatio
 refine Tendsto.congr' ?_ (by simpa using hProduct)
 filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
 rw [twPESFS]
 have hIndexNe : (((⌊x⌋₊ + 1 : Nat) : Real)) ≠ 0 := by positivity
 field_simp [hx.ne', hIndexNe]
theorem twPSTT
   (c : Nat → Real) (x : Real) :
   twiP c x - twiT c x =
     twiPPR c x := by
 rw [twiP, twiT, twiPPR,
   Finset.sum_filter, ← Finset.sum_sub_distrib]
 refine Finset.sum_congr rfl fun n hn => ?_
 by_cases hp : Nat.Prime n
 · simp [hp, vonMangoldt_apply_prime hp]
 · simp [hp]
theorem abTPSTL
   (c : Nat → Real) (C : Real) (_hC : 0 ≤ C)
   (hc : ∀ n, |c n| ≤ C) (x : Real) :
   |twiP c x - twiT c x| ≤
     C * (Chebyshev.psi x - Chebyshev.theta x) := by
 rw [twPSTT, twiPPR]
 calc
   |∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Prime n),
       c n * vonMangoldt n| ≤
       ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Prime n),
         |c n * vonMangoldt n| := Finset.abs_sum_le_sum_abs _ _
   _ ≤ ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Prime n),
         C * vonMangoldt n := by
     refine Finset.sum_le_sum fun n hn => ?_
     rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
     exact mul_le_mul_of_nonneg_right (hc n) vonMangoldt_nonneg
   _ = C * (Chebyshev.psi x - Chebyshev.theta x) := by
     rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.mul_sum]
theorem sqMLILO :
   (fun x : Real => Real.sqrt x * Real.log x) =o[atTop]
     (fun x : Real => x) := by
 have h := (isBigO_refl Real.sqrt atTop).mul_isLittleO
   (isLittleO_log_rpow_atTop (r := (1 / 2 : Real)) (by norm_num))
 refine h.congr' EventuallyEq.rfl ?_
 filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
 rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
 norm_num
theorem twPSTBO
   (c : Nat → Real) (C : Real) (hC : 0 ≤ C)
   (hc : ∀ n, |c n| ≤ C) :
   (fun x => twiP c x - twiT c x) =O[atTop]
     (fun x : Real => Real.sqrt x * Real.log x) := by
 refine IsBigO.of_bound (2 * C) ?_
 filter_upwards [eventually_ge_atTop (1 : Real)] with x hx
 have hPrimePower := abTPSTL c C hC hc x
 have hChebyshev := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx
 have hDiff : Chebyshev.psi x - Chebyshev.theta x ≤
     2 * Real.sqrt x * Real.log x :=
   (le_abs_self _).trans hChebyshev
 have hSqrtLog : 0 ≤ Real.sqrt x * Real.log x :=
   mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hx)
 simp only [Real.norm_eq_abs, abs_of_nonneg hSqrtLog]
 calc
   |twiP c x - twiT c x| ≤
       C * (Chebyshev.psi x - Chebyshev.theta x) := hPrimePower
   _ ≤ C * (2 * Real.sqrt x * Real.log x) :=
     mul_le_mul_of_nonneg_left hDiff hC
   _ = (2 * C) * (Real.sqrt x * Real.log x) := by ring
theorem twPSTLO
   (c : Nat → Real) (C : Real) (hC : 0 ≤ C)
   (hc : ∀ n, |c n| ≤ C) :
   (fun x => twiP c x - twiT c x) =o[atTop]
     (fun x : Real => x) :=
 (twPSTBO c C hC hc).trans_isLittleO
   sqMLILO
theorem twTNTZ
   (c : Nat → Real) (C : Real) (hC : 0 ≤ C)
   (hc : ∀ n, |c n| ≤ C)
   (hPsi : Tendsto (fun x => twiP c x / x) atTop (nhds 0)) :
   Tendsto (fun x => twiT c x / x) atTop (nhds 0) := by
 have hRemainder :=
   (twPSTLO c C hC hc).tendsto_div_nhds_zero
 have hDifference := hPsi.sub hRemainder
 convert hDifference using 1
 · funext x
   ring
 · norm_num
end
end K3Lean.PrimePowerRemoval
end
section

namespace K3Lean.LogWeightRemoval
open Asymptotics Filter MeasureTheory Set
open K3Lean.PrimePowerRemoval
open scoped BigOperators Topology
noncomputable section
def weiPS (c : Nat → Real) (x : Real) : Real :=
 ∑ p ∈ Finset.Icc 0 ⌊x⌋₊,
   if Nat.Prime p then c p * Real.log p else 0
def unwPS (c : Nat → Real) (x : Real) : Real :=
 ∑ p ∈ Finset.Icc 0 ⌊x⌋₊,
   if Nat.Prime p then c p else 0
theorem wePSETT (c : Nat → Real) (x : Real) :
   weiPS c x = twiT c x := by
 rw [weiPS, twiT]
 rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le ⌊x⌋₊), Finset.sum_cons]
 norm_num
theorem inOWPLS
   (c : Nat → Real) (x : Real) :
   IntegrableOn
     (fun t => weiPS c t / (t * Real.log t ^ 2))
     (Set.Icc 2 x) volume := by
 conv =>
   arg 1
   ext t
   rw [weiPS, div_eq_mul_one_div, mul_comm]
 refine integrableOn_mul_sum_Icc _ (by norm_num) <|
   ContinuousOn.integrableOn_Icc fun t ht => ContinuousAt.continuousWithinAt ?_
 have ht0 : t ≠ 0 := by linarith [ht.1]
 have hden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 <| by
   simp
   grind
 fun_prop
theorem unPSEAI
   (c : Nat → Real) {x : Real} (hx : 2 ≤ x) :
   unwPS c x =
     weiPS c x / Real.log x +
       ∫ t in 2..x, weiPS c t / (t * Real.log t ^ 2) := by
 rw [unwPS]
 let a : Nat → Real :=
   Set.indicator {n | Nat.Prime n} (fun n => c n * Real.log n)
 trans ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log n)⁻¹ * a n
 · refine Finset.sum_congr rfl fun n hn => ?_
   split_ifs with h
   · have hlog : Real.log n ≠ 0 :=
       Real.log_ne_zero_of_pos_of_ne_one (by exact_mod_cast h.pos)
         (by exact_mod_cast h.ne_one)
     simp [a, h, field]
   · simp [a, h]
 rw [sum_mul_eq_sub_integral_mul₁ a
     (f := fun n => (Real.log n)⁻¹) (by simp [a]) (by simp [a]),
   ← intervalIntegral.integral_of_le hx]
 · have int_deriv (f : Real → Real) :
       ∫ u in 2..x, deriv (fun y => (Real.log y)⁻¹) u * f u =
         ∫ u in 2..x, f u * -(u * Real.log u ^ 2)⁻¹ :=
     intervalIntegral.integral_congr fun u _ => by
       rw [congrFun Real.deriv_inv_log u, div_eq_mul_inv, mul_inv]
       ring
   rw [int_deriv]
   have hW : ∀ t : Real, weiPS c t = ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, a n := by
     intro t
     rw [weiPS]
     exact Finset.sum_congr rfl fun n _ => by simp [a, Set.indicator_apply]
   have hneg : ∀ u : Real, (∑ n ∈ Finset.Icc 0 ⌊u⌋₊, a n) * -(u * Real.log u ^ 2)⁻¹
       = -((∑ n ∈ Finset.Icc 0 ⌊u⌋₊, a n) / (u * Real.log u ^ 2)) := by
     intro u
     rw [div_eq_mul_inv]
     ring
   simp only [hneg, intervalIntegral.integral_neg, sub_neg_eq_add]
   congr 1
   · rw [hW, div_eq_mul_inv, mul_comm]
   · exact intervalIntegral.integral_congr fun t _ => by
       rw [hW t, div_eq_mul_inv]
 · intro z hz
   have hz0 : z ≠ 0 := by linarith [hz.1]
   have hlog : Real.log z ≠ 0 := by
     apply Real.log_ne_zero_of_pos_of_ne_one <;> linarith [hz.1]
   fun_prop
 · refine ContinuousOn.integrableOn_Icc fun z hz => ContinuousWithinAt.congr ?_
     (fun u _ => congrFun Real.deriv_inv_log u) (congrFun Real.deriv_inv_log z)
   have hz0 : z ≠ 0 := by linarith [hz.1]
   have hlog : Real.log z ^ 2 ≠ 0 := by
     refine pow_ne_zero 2 <| Real.log_ne_zero_of_pos_of_ne_one ?_ ?_ <;>
       linarith [hz.1]
   exact ContinuousAt.continuousWithinAt <| by fun_prop
theorem abWPSL
   (c : Nat → Real) (C : Real) (_hC : 0 ≤ C)
   (hc : ∀ n, |c n| ≤ C) (x : Real) :
   |weiPS c x| ≤ C * Chebyshev.theta x := by
 rw [weiPS, Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
 calc
   |∑ p ∈ Finset.Icc 0 ⌊x⌋₊,
       if Nat.Prime p then c p * Real.log p else 0| ≤
     ∑ p ∈ Finset.Icc 0 ⌊x⌋₊,
       |if Nat.Prime p then c p * Real.log p else 0| :=
     Finset.abs_sum_le_sum_abs _ _
   _ ≤ ∑ p ∈ Finset.Icc 0 ⌊x⌋₊,
       C * (if Nat.Prime p then Real.log p else 0) := by
     refine Finset.sum_le_sum fun p hp => ?_
     by_cases hprime : Nat.Prime p
     · simp only [hprime, if_pos, abs_mul]
       rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_le))]
       exact mul_le_mul_of_nonneg_right (hc p)
         (Real.log_nonneg (by exact_mod_cast hprime.one_le))
     · simp [hprime]
   _ = C * ∑ p ∈ Finset.Icc 0 ⌊x⌋₊,
       if Nat.Prime p then Real.log p else 0 := by
     rw [Finset.mul_sum]
theorem inWPSBO
   (c : Nat → Real) (C : Real) (hC : 0 ≤ C)
   (hc : ∀ n, |c n| ≤ C) :
   (fun x => ∫ t in 2..x,
     weiPS c t / (t * Real.log t ^ 2)) =O[atTop]
     (fun x => ∫ t in 2..x,
       Chebyshev.theta t / (t * Real.log t ^ 2)) := by
 refine IsBigO.of_bound C ?_
 filter_upwards [eventually_ge_atTop (2 : Real)] with x hx
 simp_rw [Real.norm_eq_abs]
 calc
   |∫ t in 2..x, weiPS c t / (t * Real.log t ^ 2)| ≤
       ∫ t in 2..x, |weiPS c t / (t * Real.log t ^ 2)| :=
     intervalIntegral.abs_integral_le_integral_abs (by linarith)
   _ ≤ ∫ t in 2..x,
       C * (Chebyshev.theta t / (t * Real.log t ^ 2)) :=
     intervalIntegral.integral_mono_on (by linarith) ?hf ?hg fun t ht => ?hh
   _ = C * |∫ t in 2..x,
       Chebyshev.theta t / (t * Real.log t ^ 2)| := by
     rw [intervalIntegral.integral_const_mul, abs_of_nonneg]
     exact intervalIntegral.integral_nonneg (by linarith) fun u hu => by
       have hupos : 0 < u := by linarith [hu.1]
       exact div_nonneg (Chebyshev.theta_nonneg u)
         (mul_nonneg hupos.le (sq_nonneg _))
 case hf =>
   refine (intervalIntegrable_iff.mpr ?_).abs
   rw [Set.uIoc_of_le (by linarith), ← integrableOn_Icc_iff_integrableOn_Ioc]
   exact inOWPLS c x
 case hg =>
   refine (intervalIntegrable_iff.mpr ?_).const_mul _
   rw [Set.uIoc_of_le (by linarith), ← integrableOn_Icc_iff_integrableOn_Ioc]
   exact Chebyshev.integrableOn_theta_div_id_mul_log_sq x
 case hh =>
   have htpos : 0 < t := by linarith [ht.1]
   have hlogpos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
   have hdenpos : 0 < t * Real.log t ^ 2 :=
     mul_pos htpos (sq_pos_of_pos hlogpos)
   rw [abs_div, abs_of_pos hdenpos]
   simpa only [mul_div_assoc] using
     div_le_div_of_nonneg_right
       (abWPSL c C hC hc t) hdenpos.le
theorem inWPSLO
   (c : Nat → Real) (C : Real) (hC : 0 ≤ C)
   (hc : ∀ n, |c n| ≤ C) :
   (fun x => ∫ t in 2..x,
     weiPS c t / (t * Real.log t ^ 2)) =o[atTop]
     (fun x => x / Real.log x) :=
 (inWPSBO c C hC hc).trans_isLittleO
   Chebyshev.integral_theta_div_log_sq_isLittleO
theorem unweightedPrimeSum_normalized_tendsto_zero
   (c : Nat → Real) (C : Real) (hC : 0 ≤ C)
   (hc : ∀ n, |c n| ≤ C)
   {L : ℝ} (hWeighted :
     Tendsto (fun x => weiPS c x / x) atTop (nhds L)) :
   Tendsto
     (fun x => unwPS c x / (x / Real.log x))
     atTop (nhds L) := by
 have hMain : Tendsto
     (fun x => (weiPS c x / Real.log x) /
       (x / Real.log x)) atTop (nhds L) := by
   refine Tendsto.congr' ?_ hWeighted
   filter_upwards [eventually_gt_atTop (1 : Real)] with x hx
   have hx0 : x ≠ 0 := by linarith
   have hlog0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
   field_simp
 have hRemainder :=
   (inWPSLO c C hC hc).tendsto_div_nhds_zero
 have hSum := hMain.add hRemainder
 refine Tendsto.congr' ?_ (by simpa using hSum)
 filter_upwards [eventually_ge_atTop (2 : Real)] with x hx
 rw [unPSEAI c hx]
 ring
end
end K3Lean.LogWeightRemoval
end
section

namespace K3Lean.WikipediaHeckePositivity
open K3Lean.PublishedInputs
open Complex Filter
open scoped BigOperators Topology
noncomputable def norPS (f : Nat → Real) (N : Nat) : Real :=
 (∑ n ∈ Finset.range N, f n) / (N : Real)
theorem deLVPDI (z : Complex) :
   3 + 4 * z.re + (z ^ 2).re =
     2 * (1 + z.re) ^ 2 + (1 - Complex.normSq z) := by
 have hpow : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
   simp [pow_two]
 rw [hpow, Complex.normSq_apply]
 ring
theorem deLVPDN
   (z : Complex) (hz : Complex.normSq z <= 1) :
   0 <= 3 + 4 * z.re + (z ^ 2).re := by
 rw [deLVPDI]
 positivity
theorem noSPLO
   (z : Complex) (hz : Complex.normSq z <= 1) (n : Nat) :
   Complex.normSq (z ^ n) <= 1 := by
 induction n with
 | zero => simp
 | succ n ih =>
     rw [pow_succ, Complex.normSq_mul]
     nlinarith [Complex.normSq_nonneg (z ^ n), Complex.normSq_nonneg z]
theorem reNLDN
   {a : Real} (ha0 : 0 <= a) (ha1 : a < 1)
   {z : Complex} (hz : Complex.normSq z <= 1) :
   0 <= 3 * (-Complex.log (1 - a)).re +
     4 * (-Complex.log (1 - a * z)).re +
     (-Complex.log (1 - a * z ^ 2)).re := by
 have hzNorm : ‖z‖ <= 1 := by
   nlinarith [Complex.sq_norm z, norm_nonneg z]
 have hac0 : ‖(a : Complex)‖ < 1 := by
   simpa only [Complex.norm_of_nonneg ha0] using ha1
 have hac1 : ‖(a : Complex) * z‖ < 1 := by
   rw [norm_mul, Complex.norm_of_nonneg ha0]
   exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hzNorm ha0) (by simpa using ha1)
 have hzNormSq : ‖z‖ ^ 2 <= 1 := by
   rwa [Complex.sq_norm]
 have hac2 : ‖(a : Complex) * z ^ 2‖ < 1 := by
   rw [norm_mul, norm_pow, Complex.norm_of_nonneg ha0]
   exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hzNormSq ha0) (by simpa using ha1)
 rw [← ((hasSum_re <| hasSum_taylorSeries_neg_log hac0).mul_left 3).add
   ((hasSum_re <| hasSum_taylorSeries_neg_log hac1).mul_left 4) |>.add
   (hasSum_re <| hasSum_taylorSeries_neg_log hac2) |>.tsum_eq]
 refine tsum_nonneg fun n => ?_
 simp only [← ofReal_pow, Complex.div_natCast_re, ofReal_re, mul_pow,
   mul_re, ofReal_im, zero_mul, sub_zero]
 rcases n.eq_zero_or_pos with rfl | hn
 · simp
 · simp only [← mul_div_assoc, ← add_div]
   refine div_nonneg ?_ n.cast_nonneg
   have hLocal := deLVPDN
     (z ^ n) (noSPLO z hz n)
   have haPow : 0 <= a ^ n := pow_nonneg ha0 n
   have hScaled := mul_nonneg haPow hLocal
   convert hScaled using 1
   rw [← pow_mul, pow_mul']
   ring
theorem noETDGO
   {P : Type*} (a : P → Real) (z : P → Complex)
   (ha0 : ∀ p, 0 <= a p) (ha1 : ∀ p, a p < 1)
   (hz : ∀ p, Complex.normSq (z p) <= 1)
   (h0 : Summable (fun p => -Complex.log (1 - (a p : Complex))))
   (h1 : Summable (fun p => -Complex.log (1 - (a p : Complex) * z p)))
   (h2 : Summable (fun p => -Complex.log (1 - (a p : Complex) * (z p) ^ 2))) :
   1 <= ‖Complex.exp (∑' p, -Complex.log (1 - (a p : Complex))) ^ 3 *
     Complex.exp (∑' p, -Complex.log (1 - (a p : Complex) * z p)) ^ 4 *
     Complex.exp (∑' p, -Complex.log (1 - (a p : Complex) * (z p) ^ 2))‖ := by
 have hs0 := (hasSum_re h0.hasSum).summable.mul_left 3
 have hs1 := (hasSum_re h1.hasSum).summable.mul_left 4
 have hs2 := (hasSum_re h2.hasSum).summable
 simp only [← exp_nat_mul, Nat.cast_ofNat, ← exp_add, norm_exp, add_re,
   mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, Real.one_le_exp_iff]
 rw [re_tsum h0, re_tsum h1, re_tsum h2, ← tsum_mul_left,
   ← tsum_mul_left, ← hs0.tsum_add hs1, ← (hs0.add hs1).tsum_add hs2]
 exact tsum_nonneg fun p => reNLDN (ha0 p) (ha1 p) (hz p)
theorem reCCOWI
   (base twist positive : Nat → Real)
   (hCoeff : ∀ n, positive n = 2 * base n + 2 * twist n)
   (hPositive :
     Tendsto (norPS positive) atTop (nhds 2))
   (hBase :
     Tendsto (norPS base) atTop (nhds 1)) :
   Tendsto (norPS twist) atTop (nhds 0) := by
 have hDifference :
     Tendsto
       (fun N => norPS positive N -
         2 * norPS base N)
       atTop (nhds 0) := by
   convert hPositive.sub (hBase.const_mul 2) using 1
   all_goals norm_num
 have hIdentity :
     (fun N => (norPS positive N -
         2 * norPS base N) / 2) =
       norPS twist := by
   funext N
   simp only [norPS]
   rw [Finset.sum_congr rfl (fun n hn => hCoeff n)]
   rw [Finset.sum_add_distrib]
   rw [← Finset.mul_sum, ← Finset.mul_sum]
   ring
 rw [← hIdentity]
 convert hDifference.div_const 2 using 1
 all_goals norm_num
end K3Lean.WikipediaHeckePositivity
end
section

namespace K3Lean.WikipediaHeckeTauberian
open Complex Filter Set Topology
open K3Lean.AuditedWienerIkehara
open K3Lean.WikipediaHeckePositivity
open scoped BigOperators Topology
theorem reCCFPP
   (hWI : PNTPlusWienerIkehara)
   (base twist positive : Nat → Real)
   (hCoeff : ∀ n, positive n = 2 * base n + 2 * twist n)
   (bp : ∀ n, positive n ≤ 4 * ArithmeticFunction.vonMangoldt n)
   (bb : ∀ n, base n ≤ 4 * ArithmeticFunction.vonMangoldt n)
   (hPositiveNonneg : 0 ≤ positive)
   (hPositiveSummable : ∀ sigma : Real, 1 < sigma →
     Summable (nterm (fun n => (positive n : Complex)) sigma))
   (GPositive : Complex → Complex)
   (hPositiveContinuous : ContinuousOn GPositive {s | 1 ≤ s.re})
   (hPositiveEq : Set.EqOn GPositive
     (fun s => LSeries (fun n => (positive n : Complex)) s -
       (2 : Complex) / (s - 1))
     {s | 1 < s.re})
   (hBaseNonneg : 0 ≤ base)
   (hBaseSummable : ∀ sigma : Real, 1 < sigma →
     Summable (nterm (fun n => (base n : Complex)) sigma))
   (GBase : Complex → Complex)
   (hBaseContinuous : ContinuousOn GBase {s | 1 ≤ s.re})
   (hBaseEq : Set.EqOn GBase
     (fun s => LSeries (fun n => (base n : Complex)) s -
       (1 : Complex) / (s - 1))
     {s | 1 < s.re}) :
   Tendsto (norPS twist) atTop (nhds 0) := by
 have hPositive := hWI 2 GPositive positive hPositiveNonneg bp
   hPositiveSummable hPositiveContinuous hPositiveEq
 have hBase := hWI 1 GBase base hBaseNonneg bb
   hBaseSummable hBaseContinuous hBaseEq
 apply reCCOWI
   base twist positive hCoeff
 · change Tendsto
     (fun N => (∑ n ∈ Finset.range N, positive n) / (N : Real))
     atTop (nhds 2)
   simpa [K3Lean.AuditedWienerIkehara.cumsum] using hPositive
 · change Tendsto
     (fun N => (∑ n ∈ Finset.range N, base n) / (N : Real))
     atTop (nhds 1)
   simpa [K3Lean.AuditedWienerIkehara.cumsum] using hBase
end K3Lean.WikipediaHeckeTauberian
end
section

namespace K3Lean.HeckeMomentAdapters
open ArithmeticFunction Complex Filter Set Topology
open K3Lean.AuditedWienerIkehara
open K3Lean.LogWeightRemoval
open K3Lean.PrimePowerRemoval
open K3Lean.WikipediaHeckePositivity
open K3Lean.WikipediaHeckeTauberian
open scoped BigOperators Topology
noncomputable section
theorem unPSODC
   (c : Nat → Real) (C : Real) (hC : 0 ≤ C)
   (hc : ∀ n, |c n| ≤ C)
   (hDiscrete : Tendsto
     (norPS (fun n => c n * vonMangoldt n))
     atTop (nhds 0)) :
   Tendsto
     (fun x => unwPS c x / (x / Real.log x))
     atTop (nhds 0) := by
 have hRange : Tendsto
     (fun N : Nat =>
       (∑ n ∈ Finset.range N, c n * vonMangoldt n) / (N : Real))
     atTop (nhds 0) := by
   change Tendsto
     (fun N : Nat =>
       (∑ n ∈ Finset.range N, c n * vonMangoldt n) / (N : Real))
     atTop (nhds 0) at hDiscrete
   exact hDiscrete
 have hPsi := twPNTSR c hRange
 have hTheta := twTNTZ c C hC hc hPsi
 have hWeighted : Tendsto
     (fun x => weiPS c x / x) atTop (nhds 0) := by
   simpa only [wePSETT] using hTheta
 exact unweightedPrimeSum_normalized_tendsto_zero c C hC hc hWeighted
theorem unPSFPP
   (hWI : PNTPlusWienerIkehara)
   (c : Nat → Real) (C : Real) (hC : 0 ≤ C)
   (hc : ∀ n, |c n| ≤ C)
   (base positive : Nat → Real)
   (hCoeff : ∀ n,
     positive n = 2 * base n + 2 * (c n * vonMangoldt n))
   (bp : ∀ n, positive n ≤ 4 * ArithmeticFunction.vonMangoldt n)
   (bb : ∀ n, base n ≤ 4 * ArithmeticFunction.vonMangoldt n)
   (hPositiveNonneg : 0 ≤ positive)
   (hPositiveSummable : ∀ sigma : Real, 1 < sigma →
     Summable (nterm (fun n => (positive n : Complex)) sigma))
   (GPositive : Complex → Complex)
   (hPositiveContinuous : ContinuousOn GPositive {s | 1 ≤ s.re})
   (hPositiveEq : Set.EqOn GPositive
     (fun s => LSeries (fun n => (positive n : Complex)) s -
       (2 : Complex) / (s - 1))
     {s | 1 < s.re})
   (hBaseNonneg : 0 ≤ base)
   (hBaseSummable : ∀ sigma : Real, 1 < sigma →
     Summable (nterm (fun n => (base n : Complex)) sigma))
   (GBase : Complex → Complex)
   (hBaseContinuous : ContinuousOn GBase {s | 1 ≤ s.re})
   (hBaseEq : Set.EqOn GBase
     (fun s => LSeries (fun n => (base n : Complex)) s -
       (1 : Complex) / (s - 1))
     {s | 1 < s.re}) :
   Tendsto
     (fun x => unwPS c x / (x / Real.log x))
     atTop (nhds 0) := by
 have hDiscrete := reCCFPP
   hWI base (fun n => c n * vonMangoldt n) positive hCoeff bp bb
     hPositiveNonneg hPositiveSummable GPositive
     hPositiveContinuous hPositiveEq
     hBaseNonneg hBaseSummable GBase hBaseContinuous hBaseEq
 exact unPSODC c C hC hc hDiscrete
end
end K3Lean.HeckeMomentAdapters
end
section

namespace K3Lean.HeckeBoundaryToMoment
open ArithmeticFunction Complex Filter Set Topology
open K3Lean.AuditedWienerIkehara
open K3Lean.HeckeMomentAdapters
open scoped BigOperators Topology
noncomputable section
def hecCD : Set Complex :=
 {s : Complex | (1 / 2 : Real) < s.re}
theorem isOHCD : IsOpen hecCD := by
 exact isOpen_lt continuous_const continuous_re
theorem clUHPCD :
   {s : Complex | 1 <= s.re} ⊆ hecCD := by
 intro s hs
 change 1 <= s.re at hs
 change (1 / 2 : Real) < s.re
 exact lt_of_lt_of_le (by norm_num) hs
def regRZ (s : Complex) : Complex :=
 Function.update (fun z : Complex => (z - 1) * riemannZeta z) 1 1 s
@[simp]
theorem regRZO : regRZ 1 = 1 := by
 simp [regRZ]
theorem reRZONO
   {s : Complex} (hs : s ≠ 1) :
   regRZ s = (s - 1) * riemannZeta s := by
 simp [regRZ, hs]
theorem diARRNO
   {s : Complex} (hs : s ≠ 1) :
   DifferentiableAt Complex regRZ s := by
 apply DifferentiableAt.congr_of_eventuallyEq
   ((differentiableAt_id.sub (differentiableAt_const (c := (1 : Complex)))).mul
     (differentiableAt_riemannZeta hs))
 filter_upwards [eventually_ne_nhds hs] with z hz
 exact reRZONO hz
theorem difRRZ :
   Differentiable Complex regRZ := by
 intro s
 rcases eq_or_ne s 1 with rfl | hs
 · refine
     (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
   · filter_upwards [self_mem_nhdsWithin] with z hz
     have hz' : z ≠ 1 := by simpa using hz
     exact diARRNO hz'
   · change ContinuousAt
       (Function.update
         (fun z : Complex => (z - 1) * riemannZeta z) 1 1) 1
     rw [continuousAt_update_same]
     exact riemannZeta_residue_one
 · exact diARRNO hs
theorem reRZNZ
   {s : Complex} (hs : 1 <= s.re) :
   regRZ s ≠ 0 := by
 rcases eq_or_ne s 1 with rfl | hsOne
 · simp
 · rw [reRZONO hsOne]
   exact mul_ne_zero (sub_ne_zero.mpr hsOne)
     (riemannZeta_ne_zero_of_one_le_re hs)
def zetLDC (s : Complex) : Complex :=
 -deriv regRZ s / regRZ s
theorem coOZLDC :
   ContinuousOn zetLDC {s : Complex | 1 <= s.re} := by
 have hDeriv : Differentiable Complex (deriv regRZ) :=
   differentiableOn_univ.mp
     (difRRZ.differentiableOn.deriv isOpen_univ)
 exact hDeriv.continuous.continuousOn.neg.div
   difRRZ.continuous.continuousOn
   (fun s hs => reRZNZ hs)
theorem zeLDCE
   {s : Complex} (hs : 1 < s.re) :
   zetLDC s =
     LSeries (fun n => (vonMangoldt n : Complex)) s - 1 / (s - 1) := by
 have hsOne : s ≠ 1 := by
   intro h
   subst s
   norm_num at hs
 have hDerivEq :
     deriv regRZ s =
       riemannZeta s + (s - 1) * deriv riemannZeta s := by
   have hLocal : regRZ =ᶠ[nhds s]
       (fun z : Complex => (z - 1) * riemannZeta z) := by
     filter_upwards [eventually_ne_nhds hsOne] with z hz
     exact reRZONO hz
   rw [hLocal.deriv_eq]
   have hProduct :=
     ((hasDerivAt_id s).sub_const (1 : Complex)).mul
       (differentiableAt_riemannZeta hsOne).hasDerivAt
   change deriv ((fun z : Complex => z - 1) * riemannZeta) s =
     riemannZeta s + (s - 1) * deriv riemannZeta s
   simpa using hProduct.deriv
 rw [zetLDC, reRZONO hsOne,
   hDerivEq, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
 have hSub : s - 1 ≠ 0 := sub_ne_zero.mpr hsOne
 have hZeta : riemannZeta s ≠ 0 :=
   riemannZeta_ne_zero_of_one_lt_re hs
 field_simp [hSub, hZeta]
 <;> ring
def HecLDD (c : Nat -> Real) : Prop :=
 exists L : Complex -> Complex,
   DifferentiableOn Complex L hecCD /\
   (forall s : Complex, 1 <= s.re -> L s ≠ 0) /\
   forall s : Complex, 1 < s.re ->
     LSeries (fun n => ((c n * vonMangoldt n : Real) : Complex)) s =
       -deriv L s / (2 * L s)
theorem heLDCO
   {L : Complex -> Complex}
   (hDiff : DifferentiableOn Complex L hecCD)
   (hNonzero : forall s : Complex, 1 <= s.re -> L s ≠ 0) :
   ContinuousOn (fun s => -deriv L s / (2 * L s))
     {s : Complex | 1 <= s.re} := by
 have hDeriv : ContinuousOn (deriv L) {s : Complex | 1 <= s.re} :=
   (hDiff.deriv isOHCD).continuousOn.mono
     clUHPCD
 have hL : ContinuousOn L {s : Complex | 1 <= s.re} :=
   hDiff.continuousOn.mono clUHPCD
 exact hDeriv.neg.div
   (continuousOn_const.mul hL)
   (fun s hs => mul_ne_zero (by norm_num) (hNonzero s hs))
def positiveHeckeCoefficient (c : Nat -> Real) (n : Nat) : Real :=
 2 * vonMangoldt n + 2 * (c n * vonMangoldt n)
theorem posHCI (c : Nat -> Real) (n : Nat) :
   positiveHeckeCoefficient c n =
     2 * vonMangoldt n + 2 * (c n * vonMangoldt n) := rfl
theorem posHCN
   (c : Nat -> Real) (hc : forall n, |c n| <= 1) :
   0 <= positiveHeckeCoefficient c := by
 intro n
 have hcLower : -1 <= c n := (abs_le.mp (hc n)).1
 have hLambda : 0 <= vonMangoldt n := vonMangoldt_nonneg (n := n)
 rw [positiveHeckeCoefficient]
 have hOnePlus : 0 <= 1 + c n := by linarith
 calc
   0 <= 2 * ((1 + c n) * vonMangoldt n) :=
     mul_nonneg (by norm_num) (mul_nonneg hOnePlus hLambda)
   _ = 2 * vonMangoldt n + 2 * (c n * vonMangoldt n) := by ring
theorem LSSRVM
   (c : Nat -> Real) (hc : forall n, |c n| <= 1)
   {s : Complex} (hs : 1 < s.re) :
   LSeriesSummable
     (fun n => ((c n * vonMangoldt n : Real) : Complex)) s := by
 have hBase := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
 rw [LSeriesSummable] at hBase ⊢
 apply Summable.of_norm
 refine hBase.norm.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
 apply LSeries.norm_term_le
 calc
   ‖((c n * vonMangoldt n : Real) : Complex)‖ =
       |c n| * |vonMangoldt n| := by
     rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
   _ <= 1 * |vonMangoldt n| :=
     mul_le_mul_of_nonneg_right (hc n) (abs_nonneg _)
   _ = ‖((vonMangoldt n : Real) : Complex)‖ := by
     rw [one_mul, Complex.norm_real, Real.norm_eq_abs]
theorem nteVMS
   {sigma : Real} (hsigma : 1 < sigma) :
   Summable (nterm (fun n => ((vonMangoldt n : Real) : Complex)) sigma) := by
 have h := ArithmeticFunction.LSeriesSummable_vonMangoldt
   (s := (sigma : Complex)) (by simpa using hsigma)
 rw [LSeriesSummable] at h
 convert h.norm using 1
 funext n
 rw [LSeries.norm_term_eq]
 simp only [nterm, ofReal_re, norm_real,
   abs_of_nonneg (vonMangoldt_nonneg (n := n))]
theorem ntPHCS
   (c : Nat -> Real) (hc : forall n, |c n| <= 1)
   {sigma : Real} (hsigma : 1 < sigma) :
   Summable
     (nterm (fun n => ((positiveHeckeCoefficient c n : Real) : Complex)) sigma) := by
 have hBase := nteVMS hsigma
 refine (hBase.mul_left 4).of_nonneg_of_le (fun n => ?_) (fun n => ?_)
 · rw [nterm]
   split_ifs <;> positivity
 by_cases hn : n = 0
 · subst n
   simp [nterm]
 have hLambda : 0 <= vonMangoldt n := vonMangoldt_nonneg (n := n)
 have hPos : 0 <= positiveHeckeCoefficient c n :=
   posHCN c hc n
 have hCoeff : positiveHeckeCoefficient c n <= 4 * vonMangoldt n := by
   rw [positiveHeckeCoefficient]
   have := (abs_le.mp (hc n)).2
   nlinarith [mul_le_mul_of_nonneg_right this hLambda]
 have hnPos : (0 : Real) < n := by
   exact_mod_cast Nat.pos_of_ne_zero hn
 simp only [nterm, if_neg hn]
 simp only [norm_real, Real.norm_eq_abs, abs_of_nonneg hPos,
   abs_of_nonneg hLambda]
 calc
   positiveHeckeCoefficient c n / (n : Real) ^ sigma <=
       (4 * vonMangoldt n) / (n : Real) ^ sigma :=
     (div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hnPos _)).2 hCoeff
   _ = 4 * (vonMangoldt n / (n : Real) ^ sigma) := by ring
theorem unPSODD
   (hWI : PNTPlusWienerIkehara)
   (c : Nat -> Real)
   (hc : forall n, |c n| <= 1)
   (hHecke : HecLDD c) :
   Tendsto
     (fun x => K3Lean.LogWeightRemoval.unwPS c x /
       (x / Real.log x))
     atTop (nhds 0) := by
 rcases hHecke with ⟨L, hLDiff, hLNonzero, hLogDerivative⟩
 let GHecke : Complex -> Complex := fun s => -deriv L s / (2 * L s)
 let GPositive : Complex -> Complex := fun s =>
   2 * zetLDC s + 2 * GHecke s
 have hGHecke : ContinuousOn GHecke {s : Complex | 1 <= s.re} := by
   simpa [GHecke] using heLDCO hLDiff hLNonzero
 have hGPositive : ContinuousOn GPositive {s : Complex | 1 <= s.re} := by
   exact (continuousOn_const.mul coOZLDC).add
     (continuousOn_const.mul hGHecke)
 refine unPSFPP
     (hWI := hWI) (c := c) (C := 1) (hC := by norm_num) (hc := hc)
     (base := vonMangoldt) (positive := positiveHeckeCoefficient c)
     (hCoeff := posHCI c)
     (bp := by
       intro n
       rw [positiveHeckeCoefficient]
       linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (hc n)).2
         (vonMangoldt_nonneg (n := n))])
     (bb := by
       intro n
       linarith only [vonMangoldt_nonneg (n := n)])
     (hPositiveNonneg := posHCN c hc)
     (hPositiveSummable := fun sigma hsigma =>
       ntPHCS c hc hsigma)
     (GPositive := GPositive) (hPositiveContinuous := hGPositive)
     (hBaseNonneg := fun n => vonMangoldt_nonneg (n := n))
     (hBaseSummable := fun sigma hsigma => nteVMS hsigma)
     (GBase := zetLDC)
     (hBaseContinuous := coOZLDC)
     (hBaseEq := fun s hs => zeLDCE hs) ?_
 · intro s hs
   change 1 < s.re at hs
   change GPositive s =
     LSeries (fun n => ((positiveHeckeCoefficient c n : Real) : Complex)) s -
       (2 : Complex) / (s - 1)
   rw [show GPositive s =
       2 * zetLDC s + 2 * GHecke s by rfl]
   rw [zeLDCE hs, show GHecke s =
       LSeries (fun n => ((c n * vonMangoldt n : Real) : Complex)) s by
         simpa [GHecke] using (hLogDerivative s hs).symm]
   let base : Nat -> Complex := fun n => (vonMangoldt n : Complex)
   let twist : Nat -> Complex := fun n => ((c n * vonMangoldt n : Real) : Complex)
   have hBase : LSeriesSummable base s := by
     simpa [base] using ArithmeticFunction.LSeriesSummable_vonMangoldt hs
   have hTwist : LSeriesSummable twist s := by
     simpa [twist] using LSSRVM c hc hs
   have hCoeff :
       (fun n => ((positiveHeckeCoefficient c n : Real) : Complex)) =
         (2 : Complex) • base + (2 : Complex) • twist := by
     funext n
     simp [base, twist, positiveHeckeCoefficient]
   rw [hCoeff, LSeries_add (hBase.smul 2) (hTwist.smul 2),
     LSeries_smul, LSeries_smul]
   ring
end
end K3Lean.HeckeBoundaryToMoment
end
section

namespace K3Lean.HeckeDeuringReduction
open Filter Set
open K3Lean.LocalTraceFormula
open K3Lean.PublishedInputs
open K3Lean.SourceTheorems
open scoped Topology
noncomputable section
def splitPrimesUpTo (X : Nat) : Finset Nat :=
 (Finset.range (X + 1)).filter (fun p => Nat.Prime p /\ p % 3 = 1)
def PrNTMTO : Prop :=
 Tendsto
   (fun X : Nat =>
     ((splitPrimesUpTo X).card : Real) * Real.log X / (X : Real))
   atTop (nhds ((1 : Real) / 2))
end
end K3Lean.HeckeDeuringReduction
end
section

namespace K3Lean.HeckeCharacterCriterion
open Filter Set
open K3Lean.HeckeDeuringReduction
open K3Lean.PublishedInputs
open scoped BigOperators Topology
noncomputable section
def cosM
   (A : Nat -> Finset Nat) (theta : Nat -> Real) (m X : Nat) : Real :=
 (∑ p ∈ A X, Real.cos ((m : Real) * theta p)) / ((A X).card : Real)
theorem spPUTEN :
   ∀ᶠ X : Nat in atTop, (splitPrimesUpTo X).Nonempty := by
 filter_upwards [eventually_ge_atTop (7 : Nat)] with X hX
 refine ⟨7, ?_⟩
 simp only [splitPrimesUpTo, Finset.mem_filter, Finset.mem_range]
 norm_num
 omega
end
end K3Lean.HeckeCharacterCriterion
end
section

namespace K3Lean.FermatHasseAngle
open Set
open K3Lean.PublishedInputs
noncomputable section
def FerCHB : Prop :=
 ∀ p : Nat, Nat.Prime p → p ≠ 3 →
   |(fermatFrobeniusTrace p : Real)| ≤ 2 * Real.sqrt p
def fermatTraceAngle (p : Nat) : Real :=
 Real.arccos
   ((fermatFrobeniusTrace p : Real) / (2 * Real.sqrt p))
theorem noFTMI
   (hHasse : FerCHB)
   {p : Nat} (hp : Nat.Prime p) (hp3 : p ≠ 3) :
   (fermatFrobeniusTrace p : Real) / (2 * Real.sqrt p) ∈
     Set.Icc (-(1 : Real)) 1 := by
 have hpPos : (0 : Real) < p := by
   exact_mod_cast hp.pos
 have hDen : 0 < 2 * Real.sqrt p := by positivity
 have hAbs := hHasse p hp hp3
 have hBounds := abs_le.mp hAbs
 constructor
 · apply (le_div_iff₀ hDen).2
   nlinarith
 · apply (div_le_iff₀ hDen).2
   nlinarith
theorem ferTAD
   (hHasse : FerCHB)
   {p : Nat} (hp : Nat.Prime p) (hp3 : p ≠ 3) :
   fermatTraceAngle p ∈ Set.Icc (0 : Real) Real.pi ∧
     (fermatFrobeniusTrace p : Real) =
       2 * Real.sqrt p * Real.cos (fermatTraceAngle p) := by
 have hpPos : (0 : Real) < p := by
   exact_mod_cast hp.pos
 have hDen : 0 < 2 * Real.sqrt p := by positivity
 have hNorm := noFTMI hHasse hp hp3
 constructor
 · exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
 · rw [fermatTraceAngle, Real.cos_arccos hNorm.1 hNorm.2]
   field_simp [hDen.ne']
theorem spFTAD
   (hHasse : FerCHB) :
   ∀ p : Nat, Nat.Prime p → p % 3 = 1 →
     fermatTraceAngle p ∈ Set.Icc (0 : Real) Real.pi ∧
       (fermatFrobeniusTrace p : Real) =
         2 * Real.sqrt p * Real.cos (fermatTraceAngle p) := by
 intro p hp hsplit
 apply ferTAD hHasse hp
 intro hp3
 subst p
 norm_num at hsplit
end
end K3Lean.FermatHasseAngle
end
section

namespace K3Lean.HeckeCosineCancellation
open Filter
open K3Lean.HeckeCharacterCriterion
open K3Lean.HeckeDeuringReduction
open K3Lean.LogWeightRemoval
open scoped BigOperators Topology
noncomputable section
def splCC (theta : Nat → Real) (m n : Nat) : Real :=
 if Nat.Prime n ∧ n % 3 = 1 then Real.cos ((m : Real) * theta n) else 0
theorem unPSSCC
   (theta : Nat → Real) (m X : Nat) :
   unwPS (splCC theta m) (X : Real) =
     ∑ p ∈ splitPrimesUpTo X, Real.cos ((m : Real) * theta p) := by
 rw [unwPS, splitPrimesUpTo, Nat.range_succ_eq_Icc_zero,
   Finset.sum_filter]
 simp only [Nat.floor_natCast, splCC]
 refine Finset.sum_congr rfl fun p hp => ?_
 by_cases hprime : Nat.Prime p <;> by_cases hmod : p % 3 = 1 <;>
   simp [hprime, hmod]
theorem coMTOU
   (theta : Nat → Real) (m : Nat)
   (hNumerator : Tendsto
     (fun x : Real =>
       unwPS (splCC theta m) x /
         (x / Real.log x))
     atTop (nhds 0))
   (hAP : PrNTMTO) :
   Tendsto (fun X : Nat => cosM splitPrimesUpTo theta m X)
     atTop (nhds 0) := by
 have hNumNat := hNumerator.comp
   (tendsto_natCast_atTop_atTop (R := Real))
 have hRatio := hNumNat.div hAP (by norm_num : ((1 : Real) / 2) ≠ 0)
 refine Tendsto.congr' ?_ (by simpa using hRatio)
 filter_upwards [eventually_ge_atTop (7 : Nat)] with X hX
 have hSeven : 7 ∈ splitPrimesUpTo X := by
   simp only [splitPrimesUpTo, Finset.mem_filter, Finset.mem_range]
   norm_num
   omega
 have hCard : ((splitPrimesUpTo X).card : Real) ≠ 0 := by
   exact_mod_cast (Finset.card_ne_zero.mpr ⟨7, hSeven⟩)
 have hXpos : (0 : Real) < X := by exact_mod_cast (by omega : 0 < X)
 have hXne : (X : Real) ≠ 0 := hXpos.ne'
 have hXone : (X : Real) ≠ 1 := by exact_mod_cast (by omega : X ≠ 1)
 have hLog : Real.log (X : Real) ≠ 0 :=
   Real.log_ne_zero_of_pos_of_ne_one hXpos hXone
 rw [cosM, ← unPSSCC]
 simp only [Function.comp_apply, Pi.div_apply]
 field_simp [hCard, hXne, hLog]
end
end K3Lean.HeckeCosineCancellation
end
section

namespace K3Lean.TwoMomentHecke
open Filter Set
open K3Lean.FermatHasseAngle
open K3Lean.HeckeCharacterCriterion
open K3Lean.HeckeDeuringReduction
open K3Lean.PublishedInputs
open scoped BigOperators Topology
noncomputable section
def FirTHM (theta : Nat -> Real) : Prop :=
 Tendsto
     (fun X : Nat => cosM splitPrimesUpTo theta 1 X)
     atTop (nhds 0) /\
   Tendsto
     (fun X : Nat => cosM splitPrimesUpTo theta 2 X)
     atTop (nhds 0)
def negTP (x : Real) : Real :=
 (x + (1 : Real) / 4) * (x - 1)
def negTS (theta : Nat -> Real) (X : Nat) : Real :=
 ∑ p ∈ splitPrimesUpTo X, negTP (Real.cos (theta p))
def splPID (X : Nat) : Finset Nat :=
 (Finset.Ioc X (2 * X)).filter (fun p => Nat.Prime p /\ p % 3 = 1)
def weaNAP
   (theta : Nat -> Real) (X : Nat) : Finset Nat :=
 (splPID X).filter (fun p =>
   Real.cos (theta p) <= -(1 : Real) / 4)
def dyaNTS (theta : Nat -> Real) (X : Nat) : Real :=
 ∑ p ∈ splPID X,
   negTP (Real.cos (theta p))
theorem neTPNQL
   {x : Real} (hx : -(1 : Real) / 4 < x) (hxOne : x <= 1) :
   negTP x <= 0 := by
 rw [negTP]
 exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
theorem neTPLTH
   {x : Real} (hx : -1 <= x) (hxOne : x <= 1) :
   negTP x <= (3 : Real) / 2 := by
 rw [negTP]
 nlinarith
theorem spPUTTM (X : Nat) :
   splitPrimesUpTo (2 * X) =
     splitPrimesUpTo X ∪ splPID X := by
 ext p
 simp only [splitPrimesUpTo, splPID,
   Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
 constructor
 · rintro ⟨hpBound, hpPrime, hpMod⟩
   by_cases hpX : p <= X
   · exact Or.inl ⟨by omega, hpPrime, hpMod⟩
   · exact Or.inr ⟨⟨by omega, by omega⟩, hpPrime, hpMod⟩
 · rintro (⟨hpBound, hpPrime, hpMod⟩ | ⟨⟨hpLower, hpUpper⟩, hpPrime, hpMod⟩)
   · exact ⟨by omega, hpPrime, hpMod⟩
   · exact ⟨by omega, hpPrime, hpMod⟩
theorem spPUTDD (X : Nat) :
   Disjoint (splitPrimesUpTo X) (splPID X) := by
 rw [Finset.disjoint_left]
 intro p hpUp hpDyadic
 have hpUpper : p <= X := by
   have := Finset.mem_range.mp (Finset.mem_filter.mp hpUp).1
   omega
 have hpLower : X < p :=
   (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpDyadic).1).1
 omega
theorem dyNTSES (theta : Nat -> Real) (X : Nat) :
   dyaNTS theta X =
     negTS theta (2 * X) - negTS theta X := by
 rw [negTS, negTS, dyaNTS,
   spPUTTM,
   Finset.sum_union (spPUTDD X)]
 ring
theorem dyNTSLC (theta : Nat -> Real) (X : Nat) :
   dyaNTS theta X <=
     (3 : Real) / 2 * (weaNAP theta X).card := by
 rw [dyaNTS]
 calc
   (∑ p ∈ splPID X,
       negTP (Real.cos (theta p))) <=
       ∑ p ∈ splPID X,
         if Real.cos (theta p) <= -(1 : Real) / 4
         then (3 : Real) / 2 else 0 := by
     apply Finset.sum_le_sum
     intro p hp
     split_ifs with hNegative
     · exact neTPLTH
         (Real.neg_one_le_cos _) (Real.cos_le_one _)
     · exact neTPNQL
         (lt_of_not_ge hNegative) (Real.cos_le_one _)
   _ = (3 : Real) / 2 * (weaNAP theta X).card := by
     rw [weaNAP]
     calc
       (∑ p ∈ splPID X,
           if Real.cos (theta p) <= -(1 : Real) / 4
           then (3 : Real) / 2 else 0) =
           (3 : Real) / 2 *
             ∑ p ∈ splPID X,
               if Real.cos (theta p) <= -(1 : Real) / 4
               then (1 : Real) else 0 := by
         rw [Finset.mul_sum]
         apply Finset.sum_congr rfl
         intro p hp
         split_ifs <;> norm_num
       _ = (3 : Real) / 2 *
           (((splPID X).filter (fun p =>
             Real.cos (theta p) <= -(1 : Real) / 4)).card : Real) := by
         rw [Finset.sum_boole]
theorem negTSI (theta : Nat -> Real) (X : Nat) :
   negTS theta X =
     ((splitPrimesUpTo X).card : Real) / 4 +
       (1 : Real) / 2 *
         (∑ p ∈ splitPrimesUpTo X, Real.cos ((2 : Real) * theta p)) -
       (3 : Real) / 4 *
         (∑ p ∈ splitPrimesUpTo X, Real.cos (theta p)) := by
 rw [negTS]
 calc
   (∑ p ∈ splitPrimesUpTo X,
       negTP (Real.cos (theta p))) =
       ∑ p ∈ splitPrimesUpTo X,
         ((1 : Real) / 4 +
           (1 : Real) / 2 * Real.cos ((2 : Real) * theta p) -
           (3 : Real) / 4 * Real.cos (theta p)) := by
     apply Finset.sum_congr rfl
     intro p hp
     rw [negTP, Real.cos_two_mul]
     ring
   _ = ((splitPrimesUpTo X).card : Real) / 4 +
         (1 : Real) / 2 *
           (∑ p ∈ splitPrimesUpTo X, Real.cos ((2 : Real) * theta p)) -
         (3 : Real) / 4 *
           (∑ p ∈ splitPrimesUpTo X, Real.cos (theta p)) := by
     simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
     simp only [Finset.sum_const, nsmul_eq_mul]
     rw [← Finset.mul_sum, ← Finset.mul_sum]
     ring
theorem noNTST
   (theta : Nat -> Real)
   (hMoments : FirTHM theta) :
   Tendsto
     (fun X : Nat =>
       negTS theta X / ((splitPrimesUpTo X).card : Real))
     atTop (nhds ((1 : Real) / 4)) := by
 have hFormula :
     (fun X : Nat =>
       negTS theta X / ((splitPrimesUpTo X).card : Real)) =ᶠ[atTop]
     (fun X : Nat =>
       (1 : Real) / 4 +
         (1 : Real) / 2 * cosM splitPrimesUpTo theta 2 X -
         (3 : Real) / 4 * cosM splitPrimesUpTo theta 1 X) := by
   filter_upwards [spPUTEN] with X hX
   have hCard : ((splitPrimesUpTo X).card : Real) ≠ 0 := by
     exact_mod_cast (Finset.card_ne_zero.mpr hX)
   rw [negTSI]
   simp only [cosM, Nat.cast_ofNat, one_mul]
   field_simp [hCard]
   ring
 have hLimit :
     Tendsto
       (fun X : Nat =>
         (1 : Real) / 4 +
           (1 : Real) / 2 * cosM splitPrimesUpTo theta 2 X -
           (3 : Real) / 4 * cosM splitPrimesUpTo theta 1 X)
       atTop (nhds ((1 : Real) / 4)) := by
   convert
     (tendsto_const_nhds.add
       ((hMoments.2.const_mul ((1 : Real) / 2)))).sub
         (hMoments.1.const_mul ((3 : Real) / 4)) using 1 <;> norm_num
 exact hLimit.congr' hFormula.symm
theorem negTSP
   (theta : Nat -> Real)
   (hMoments : FirTHM theta)
   (hAP : PrNTMTO) :
   Tendsto
     (fun X : Nat => negTS theta X * Real.log X / (X : Real))
     atTop (nhds ((1 : Real) / 8)) := by
 have hProduct := (noNTST theta hMoments).mul hAP
 have hFormula :
     (fun X : Nat =>
       (negTS theta X / ((splitPrimesUpTo X).card : Real)) *
         (((splitPrimesUpTo X).card : Real) * Real.log X / (X : Real))) =ᶠ[atTop]
     (fun X : Nat => negTS theta X * Real.log X / (X : Real)) := by
   filter_upwards [spPUTEN,
     eventually_ge_atTop (1 : Nat)] with X hSplit hX
   have hCard : ((splitPrimesUpTo X).card : Real) ≠ 0 := by
     exact_mod_cast (Finset.card_ne_zero.mpr hSplit)
   have hXne : (X : Real) ≠ 0 := by positivity
   field_simp [hCard, hXne]
 convert hProduct.congr' hFormula using 1 <;> norm_num
theorem eiLTLLN {X : Nat} (hX : 256 <= X) :
   8 * Real.log 2 <= Real.log X := by
 have hcast : (256 : Real) <= (X : Real) := by exact_mod_cast hX
 have hmono : Real.log (256 : Real) <= Real.log (X : Real) :=
   Real.strictMonoOn_log.monotoneOn
     (Set.mem_Ioi.mpr (by norm_num))
     (Set.mem_Ioi.mpr (by exact_mod_cast (by omega : 0 < X))) hcast
 calc
   8 * Real.log 2 = Real.log ((2 : Real) ^ 8) := by
     simpa using (Real.log_pow (2 : Real) 8).symm
   _ = Real.log (256 : Real) := by norm_num
   _ <= Real.log (X : Real) := hmono
theorem eiLTMNL {X : Nat} (hX : 256 <= X) :
   8 * Real.log (2 * X : Nat) <= 9 * Real.log X := by
 have hXpos : (0 : Real) < X := by exact_mod_cast (by omega : 0 < X)
 have hlogMul : Real.log ((2 * X : Nat) : Real) =
     Real.log 2 + Real.log (X : Real) := by
   push_cast
   rw [Real.log_mul (by norm_num) hXpos.ne']
 rw [hlogMul]
 nlinarith [eiLTLLN hX]
theorem dyNTSEL
   (theta : Nat -> Real)
   (hMoments : FirTHM theta)
   (hAP : PrNTMTO) :
   ∀ᶠ X : Nat in atTop,
     (X : Real) / (12 * Real.log X) < dyaNTS theta X := by
 have hNeighborhood :
     Set.Ioo ((3 : Real) / 25) ((13 : Real) / 100) ∈
       nhds ((1 : Real) / 8) :=
   Ioo_mem_nhds (by norm_num) (by norm_num)
 obtain ⟨X0, hAfter⟩ := eventually_atTop.1
   ((negTSP theta hMoments hAP).eventually hNeighborhood)
 refine eventually_atTop.2 ⟨max X0 256, ?_⟩
 intro X hX
 have hX0 : X0 <= X := (le_max_left X0 256).trans hX
 have h256 : 256 <= X := (le_max_right X0 256).trans hX
 have hTwoX0 : X0 <= 2 * X :=
   hX0.trans (Nat.le_mul_of_pos_left X (by norm_num))
 have hAtX := hAfter X hX0
 have hAtTwoX := hAfter (2 * X) hTwoX0
 let S1 := negTS theta X
 let S2 := negTS theta (2 * X)
 let x : Real := X
 let l1 := Real.log (X : Real)
 let l2 := Real.log ((2 * X : Nat) : Real)
 have hx : 0 < x := by
   dsimp [x]
   positivity
 have hl1 : 0 < l1 := by
   dsimp [l1]
   exact Real.log_pos (by exact_mod_cast (by omega : 1 < X))
 have hl2 : 0 < l2 := by
   dsimp [l2]
   exact Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * X))
 have hLowerTwo : (6 : Real) / 25 * x < S2 * l2 := by
   have hDen : (0 : Real) < (2 * X : Nat) := by positivity
   have h := (lt_div_iff₀ hDen).mp hAtTwoX.1
   dsimp [S2, l2, x]
   norm_num [Nat.cast_mul] at h ⊢
   nlinarith
 have hUpperOne : S1 * l1 < (13 : Real) / 100 * x := by
   have hDen : (0 : Real) < X := by positivity
   have h := (div_lt_iff₀ hDen).mp hAtX.2
   simpa [S1, l1, x] using h
 have hLogCompare : 8 * l2 <= 9 * l1 := by
   simpa [l1, l2] using eiLTMNL h256
 have hS2pos : 0 < S2 := by
   by_contra hNot
   have hNonpos : S2 <= 0 := le_of_not_gt hNot
   have hProductNonpos : S2 * l2 <= 0 :=
     mul_nonpos_of_nonpos_of_nonneg hNonpos hl2.le
   have hLeftPos : 0 < (6 : Real) / 25 * x := by positivity
   linarith
 have hScaledLog : S2 * (8 * l2) <= S2 * (9 * l1) :=
   mul_le_mul_of_nonneg_left hLogCompare hS2pos.le
 have hLowerTwo' : (16 : Real) / 75 * x < S2 * l1 := by
   nlinarith [hLowerTwo, hScaledLog]
 rw [dyNTSES]
 have hDen : 0 < 12 * Real.log (X : Real) := by
   simpa [l1] using mul_pos (by norm_num : (0 : Real) < 12) hl1
 apply (div_lt_iff₀ hDen).2
 dsimp [S1, S2, x, l1] at hLowerTwo' hUpperOne ⊢
 nlinarith
theorem weNAPEL
   (theta : Nat -> Real)
   (hMoments : FirTHM theta)
   (hAP : PrNTMTO) :
   ∀ᶠ X : Nat in atTop,
     (X : Real) / (18 * Real.log X) <
       ((weaNAP theta X).card : Real) := by
 filter_upwards [dyNTSEL theta hMoments hAP,
   eventually_ge_atTop (256 : Nat)] with X hTest hX
 have hLog : Real.log (X : Real) ≠ 0 := by
   exact (Real.log_pos (by exact_mod_cast (by omega : 1 < X))).ne'
 have hScale :
     (X : Real) / (18 * Real.log X) =
       (2 : Real) / 3 * ((X : Real) / (12 * Real.log X)) := by
   field_simp [hLog]
   ring
 rw [hScale]
 have hCard := dyNTSLC theta X
 nlinarith
def WeaNAA (theta : Nat -> Real) : Prop :=
 ∀ᶠ T : Nat in atTop,
   T ^ 6 <= (weaNAP theta (T ^ 8)).card
theorem weNAATM
   (theta : Nat -> Real)
   (hMoments : FirTHM theta)
   (hAP : PrNTMTO) :
   WeaNAA theta := by
 obtain ⟨X0, hAfter⟩ := eventually_atTop.1
   (weNAPEL theta hMoments hAP)
 refine eventually_atTop.2 ⟨max X0 144, ?_⟩
 intro T hT
 have hX0T : X0 <= T := (le_max_left X0 144).trans hT
 have h144T : 144 <= T := (le_max_right X0 144).trans hT
 have hTone : 1 <= T := by omega
 have hX0Pow : X0 <= T ^ 8 :=
   hX0T.trans (le_self_pow hTone (by norm_num))
 have hCount := hAfter (T ^ 8) hX0Pow
 have hTpos : (0 : Real) < T := by positivity
 have hLogT : Real.log (T : Real) <= (T : Real) :=
   Real.log_le_self hTpos.le
 have hLogPow : Real.log ((T ^ 8 : Nat) : Real) =
     8 * Real.log (T : Real) := by
   simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
 have hLogPowPos : 0 < Real.log ((T ^ 8 : Nat) : Real) := by
   exact Real.log_pos (by exact_mod_cast (by
     have hTwo : 2 <= T := by omega
     have := Nat.pow_le_pow_left hTwo 8
     norm_num at this ⊢
     omega : 1 < T ^ 8))
 have hDenCompare :
     18 * Real.log ((T ^ 8 : Nat) : Real) <= 144 * (T : Real) := by
   rw [hLogPow]
   nlinarith
 have hNumeratorNonneg : (0 : Real) <= (T ^ 8 : Nat) := by positivity
 have hFractionCompare :
     ((T ^ 8 : Nat) : Real) / (144 * (T : Real)) <=
       ((T ^ 8 : Nat) : Real) /
         (18 * Real.log ((T ^ 8 : Nat) : Real)) := by
   exact div_le_div_of_nonneg_left hNumeratorNonneg
     (mul_pos (by norm_num) hLogPowPos) hDenCompare
 have hPowerNat : 144 * T ^ 7 <= T ^ 8 := by
   calc
     144 * T ^ 7 <= T * T ^ 7 := Nat.mul_le_mul_right (T ^ 7) h144T
     _ = T ^ 8 := by ring
 have hBase : ((T ^ 6 : Nat) : Real) <=
     ((T ^ 8 : Nat) : Real) / (144 * (T : Real)) := by
   apply (le_div_iff₀ (mul_pos (by norm_num) hTpos)).2
   have hPowerReal : ((144 * T ^ 7 : Nat) : Real) <=
       ((T ^ 8 : Nat) : Real) := by exact_mod_cast hPowerNat
   push_cast at hPowerReal ⊢
   nlinarith
 have hReal : ((T ^ 6 : Nat) : Real) <
     ((weaNAP theta (T ^ 8)).card : Real) :=
   hBase.trans_lt (hFractionCompare.trans_lt hCount)
 exact (by exact_mod_cast hReal : T ^ 6 <
   (weaNAP theta (T ^ 8)).card).le
end
end K3Lean.TwoMomentHecke
end
section

namespace K3Lean.HeckeTwoMomentBoundary
open Filter
open K3Lean.AuditedWienerIkehara
open K3Lean.HeckeBoundaryToMoment
open K3Lean.HeckeCharacterCriterion
open K3Lean.HeckeCosineCancellation
open K3Lean.HeckeDeuringReduction
open K3Lean.LogWeightRemoval
open K3Lean.TwoMomentHecke
open scoped Topology
noncomputable section
def HasSPC
   (theta : Nat -> Real) (m : Nat) (c : Nat -> Real) : Prop :=
 forall p : Nat, Nat.Prime p ->
   c p = splCC theta m p
def FiTHLBD (theta : Nat -> Real) : Prop :=
 exists c1 c2 : Nat -> Real,
   (forall n, |c1 n| <= 1) /\
   (forall n, |c2 n| <= 1) /\
   HasSPC theta 1 c1 /\
   HasSPC theta 2 c2 /\
   HecLDD c1 /\
   HecLDD c2
theorem unPSEPC
   (theta : Nat -> Real) (m : Nat) (c : Nat -> Real)
   (hPrime : HasSPC theta m c)
   (x : Real) :
   unwPS c x =
     unwPS (splCC theta m) x := by
 rw [unwPS, unwPS]
 apply Finset.sum_congr rfl
 intro p hp
 by_cases h : Nat.Prime p
 · simp only [h, if_true]
   exact hPrime p h
 · simp [h]
theorem splPUC
   (hWI : PNTPlusWienerIkehara)
   (theta : Nat -> Real) (m : Nat) (c : Nat -> Real)
   (hc : forall n, |c n| <= 1)
   (hPrime : HasSPC theta m c)
   (hData : HecLDD c) :
   Tendsto
     (fun x : Real =>
       unwPS (splCC theta m) x /
         (x / Real.log x))
     atTop (nhds 0) := by
 have h := unPSODD hWI c hc hData
 simpa only [unPSEPC theta m c hPrime] using h
theorem fiTHMBD
   (hWI : PNTPlusWienerIkehara)
   (theta : Nat -> Real)
   (hHecke : FiTHLBD theta)
   (hAP : PrNTMTO) :
   FirTHM theta := by
 rcases hHecke with
   ⟨c1, c2, hc1, hc2, hPrime1, hPrime2, hData1, hData2⟩
 constructor
 · exact coMTOU theta 1
     (splPUC
       hWI theta 1 c1 hc1 hPrime1 hData1) hAP
 · exact coMTOU theta 2
     (splPUC
       hWI theta 2 c2 hc2 hPrime2 hData2) hAP
end
end K3Lean.HeckeTwoMomentBoundary
end
section

namespace K3Lean.WikipediaHeckeBoundary
open Complex Asymptotics Topology Filter
open scoped ComplexOrder Topology
theorem diAZHBO
   {F : Complex → Complex} {s : Complex}
   (hF : DifferentiableAt Complex F s) (hzero : F s = 0) :
   (fun x : Real => F (x + s)) =O[𝓝[>] 0]
     (fun x : Real => (x : Complex)) := by
 have hDeriv := hF.hasDerivAt
 rw [← zero_add s] at hDeriv
 simpa only [zero_add, hzero, sub_zero] using
   (Complex.isBigO_comp_ofReal_nhds
     (hDeriv.comp_add_const 0 s).differentiableAt.isBigO_sub).mono
       nhdsWithin_le_nhds
theorem diAHIOO
   {F : Complex → Complex} {s : Complex}
   (hF : DifferentiableAt Complex F s) :
   (fun x : Real => F (x + s)) =O[𝓝[>] 0]
     (fun _ : Real => (1 : Complex)) := by
 have hContinuous := hF.continuousAt
 rw [← zero_add s] at hContinuous
 exact (hContinuous.comp (f := fun x : Real => x + s) (x := 0) (by fun_prop))
   |>.tendsto.isBigO_one Complex |>.mono nhdsWithin_le_nhds
theorem boNZODP
   (Z L M : Complex → Complex) (t : Real)
   (hPole :
     (fun x : Real => Z (1 + x)) =O[𝓝[>] 0]
       (fun x : Real => (1 : Complex) / x))
   (hL : DifferentiableAt Complex L (1 + Complex.I * t))
   (hM : DifferentiableAt Complex M (1 + 2 * Complex.I * t))
   (hProduct : ∀ x : Real, 0 < x →
     1 <= ‖Z (1 + x) ^ 3 * L (1 + x + Complex.I * t) ^ 4 *
       M (1 + x + 2 * Complex.I * t)‖) :
   L (1 + Complex.I * t) ≠ 0 := by
 intro hzero
 have hLZero :
     (fun x : Real => L (1 + x + Complex.I * t)) =O[𝓝[>] 0]
       (fun x : Real => (x : Complex)) := by
   simpa only [ofReal_add, ofReal_one, add_assoc, add_left_comm, add_comm] using
     diAZHBO hL hzero
 have hMBounded :
     (fun x : Real => M (1 + x + 2 * Complex.I * t)) =O[𝓝[>] 0]
       (fun _ : Real => (1 : Complex)) := by
   simpa only [ofReal_add, ofReal_one, add_assoc, add_left_comm, add_comm] using
     diAHIOO hM
 have hOne :
     (fun _ : Real => (1 : Real)) =O[𝓝[>] 0]
       (fun x : Real =>
         Z (1 + x) ^ 3 * L (1 + x + Complex.I * t) ^ 4 *
           M (1 + x + 2 * Complex.I * t)) :=
   IsBigO.of_bound' <| eventually_nhdsWithin_of_forall fun x hx => by
     simpa using hProduct x hx
 have hOrder := hPole.pow 3 |>.mul <| hLZero.pow 4 |>.mul hMBounded
 have hPower (x : Real) :
     (((1 : Complex) / x) ^ 3 * (x : Complex) ^ 4 * 1) = x := by
   rcases eq_or_ne x 0 with rfl | hx
   · rw [ofReal_zero, zero_pow (by omega), mul_zero, mul_one]
   · rw [one_div, inv_pow, pow_succ _ 3, ← mul_assoc,
       inv_mul_cancel₀ (pow_ne_zero 3 (ofReal_ne_zero.mpr hx)), one_mul, mul_one]
 have hOrder' :
     (fun x : Real =>
       Z (1 + x) ^ 3 * L (1 + x + Complex.I * t) ^ 4 *
         M (1 + x + 2 * Complex.I * t)) =O[𝓝[>] 0]
       (fun x : Real => (x : Complex)) := by
   exact hOrder.congr
     (fun _ => by ring)
     (fun x => by
       calc
         ((1 : Complex) / x) ^ 3 * ((x : Complex) ^ 4 * 1) =
             ((1 : Complex) / x) ^ 3 * (x : Complex) ^ 4 * (1 : Complex) := by ring
         _ = (x : Complex) := hPower x)
 replace hOrder' := (hOne.trans hOrder').norm_right
 simp only [norm_real] at hOrder'
 exact isLittleO_irrefl (.of_forall (fun _ => one_ne_zero)) <|
   hOrder'.of_norm_right.trans_isLittleO <|
     isLittleO_id_one.mono nhdsWithin_le_nhds
theorem boNZOEL
   {P : Type*}
   (Z L M : Complex → Complex) (t : Real)
   (a : Real → P → Real) (z : P → Complex)
   (hPole :
     (fun x : Real => Z (1 + x)) =O[𝓝[>] 0]
       (fun x : Real => (1 : Complex) / x))
   (hL : DifferentiableAt Complex L (1 + Complex.I * t))
   (hM : DifferentiableAt Complex M (1 + 2 * Complex.I * t))
   (ha0 : ∀ x : Real, 0 < x → ∀ p, 0 <= a x p)
   (ha1 : ∀ x : Real, 0 < x → ∀ p, a x p < 1)
   (hz : ∀ p, Complex.normSq (z p) <= 1)
   (hSum0 : ∀ x : Real, 0 < x →
     Summable (fun p => -Complex.log (1 - (a x p : Complex))))
   (hSum1 : ∀ x : Real, 0 < x →
     Summable (fun p => -Complex.log (1 - (a x p : Complex) * z p)))
   (hSum2 : ∀ x : Real, 0 < x →
     Summable (fun p => -Complex.log (1 - (a x p : Complex) * (z p) ^ 2)))
   (hZ : ∀ x : Real, 0 < x →
     Z (1 + x) =
       Complex.exp (∑' p, -Complex.log (1 - (a x p : Complex))))
   (hLSeries : ∀ x : Real, 0 < x →
     L (1 + x + Complex.I * t) =
       Complex.exp
         (∑' p, -Complex.log (1 - (a x p : Complex) * z p)))
   (hMSeries : ∀ x : Real, 0 < x →
     M (1 + x + 2 * Complex.I * t) =
       Complex.exp
         (∑' p, -Complex.log (1 - (a x p : Complex) * (z p) ^ 2))) :
   L (1 + Complex.I * t) ≠ 0 := by
 apply boNZODP Z L M t hPole hL hM
 intro x hx
 rw [hZ x hx, hLSeries x hx, hMSeries x hx]
 exact K3Lean.WikipediaHeckePositivity.noETDGO
   (a x) z (ha0 x hx) (ha1 x hx) hz
     (hSum0 x hx) (hSum1 x hx) (hSum2 x hx)
end K3Lean.WikipediaHeckeBoundary
end
section

namespace K3Lean.HeckeEulerNonvanishing
open Asymptotics Complex Filter Set Topology
open K3Lean.HeckeBoundaryToMoment
open K3Lean.HeckeTwoMomentBoundary
open K3Lean.WikipediaHeckeBoundary
open scoped Topology
noncomputable section
def ReqHP (m : Nat) : Prop :=
 m = 1 ∨ m = 2 ∨ m = 4
def MomHP (m : Nat) : Prop :=
 m = 1 ∨ m = 2
theorem reHPOM
   {m : Nat} (hm : MomHP m) : ReqHP m := by
 rcases hm with rfl | rfl
 · exact Or.inl rfl
 · exact Or.inr (Or.inl rfl)
theorem reHPTOM
   {m : Nat} (hm : MomHP m) : ReqHP (2 * m) := by
 rcases hm with rfl | rfl
 · exact Or.inr (Or.inl rfl)
 · exact Or.inr (Or.inr rfl)
structure UniHEF where
 PrimeIndex : Type
 radius : Real -> PrimeIndex -> Real
 localValue : Nat -> Real -> PrimeIndex -> Complex
 baseL : Complex -> Complex
 powerL : Nat -> Complex -> Complex
 radius_nonneg : forall x : Real, 0 < x -> forall q, 0 <= radius x q
 radius_lt_one : forall x : Real, 0 < x -> forall q, radius x q < 1
 local_normSq_le_one : forall m t q, Complex.normSq (localValue m t q) <= 1
 local_sq : forall m t q,
   localValue (2 * m) (2 * t) q = (localValue m t q) ^ 2
 summable_base : forall x : Real, 0 < x ->
   Summable (fun q => -Complex.log (1 - (radius x q : Complex)))
 summable_power : forall m (t x : Real), 0 < x ->
   Summable
     (fun q => -Complex.log (1 - (radius x q : Complex) * localValue m t q))
 base_euler : forall x : Real, 0 < x ->
   baseL (1 + x) =
     Complex.exp
       (∑' q, -Complex.log (1 - (radius x q : Complex)))
 power_euler : forall m (t x : Real), 0 < x ->
   powerL m (1 + x + Complex.I * t) =
     Complex.exp
       (∑' q,
         -Complex.log (1 - (radius x q : Complex) * localValue m t q))
 base_simple_pole :
   (fun x : Real => baseL (1 + x)) =O[nhdsWithin 0 (Set.Ioi 0)]
     (fun x : Real => (1 : Complex) / x)
 power_holomorphic : forall m : Nat, ReqHP m ->
   DifferentiableOn Complex (powerL m) hecCD
namespace UniHEF
theorem poLNZOB
   (F : UniHEF) (m : Nat) (hm : MomHP m) (t : Real) :
   F.powerL m (1 + Complex.I * t) ≠ 0 := by
 apply boNZOEL
     F.baseL (F.powerL m) (F.powerL (2 * m)) t
     F.radius (F.localValue m t)
 · exact F.base_simple_pole
 · exact ((F.power_holomorphic m (reHPOM hm)) _
     (by norm_num [hecCD])).differentiableAt
     (isOHCD.mem_nhds
       (by norm_num [hecCD]))
 · exact ((F.power_holomorphic (2 * m)
     (reHPTOM hm)) _
     (by norm_num [hecCD])).differentiableAt
     (isOHCD.mem_nhds
       (by norm_num [hecCD]))
 · exact F.radius_nonneg
 · exact F.radius_lt_one
 · exact F.local_normSq_le_one m t
 · exact F.summable_base
 · exact F.summable_power m t
 · intro x hx
   simpa only [F.local_sq m t] using F.summable_power (2 * m) (2 * t) x hx
 · exact F.base_euler
 · exact F.power_euler m t
 · intro x hx
   have hPoint :
       (1 + (x : Complex) + Complex.I * ((2 * t : Real) : Complex)) =
         1 + (x : Complex) + 2 * Complex.I * (t : Complex) := by
     push_cast
     ring
   rw [← hPoint]
   simpa only [F.local_sq m t] using F.power_euler (2 * m) (2 * t) x hx
theorem poLNZHP
   (F : UniHEF) (m : Nat) (hm : MomHP m)
   (s : Complex) (hs : 1 <= s.re) :
   F.powerL m s ≠ 0 := by
 by_cases hInterior : 1 < s.re
 · let x : Real := s.re - 1
   have hx : 0 < x := sub_pos.mpr hInterior
   have hsForm : (1 + x + Complex.I * s.im : Complex) = s := by
     apply Complex.ext
     · simp [x]
     · simp
   rw [← hsForm, F.power_euler m s.im x hx]
   exact Complex.exp_ne_zero _
 · have hRe : s.re = 1 := le_antisymm (le_of_not_gt hInterior) hs
   have hsForm : (1 + Complex.I * s.im : Complex) = s := by
     apply Complex.ext
     · simpa using hRe.symm
     · simp
   rw [← hsForm]
   exact F.poLNZOB m hm s.im
end UniHEF
def FiTHHD (theta : Nat -> Real) : Prop :=
 exists F : UniHEF,
 exists c1 c2 : Nat -> Real,
   (forall n, |c1 n| <= 1) /\
   (forall n, |c2 n| <= 1) /\
   HasSPC theta 1 c1 /\
   HasSPC theta 2 c2 /\
   (forall s : Complex, 1 < s.re ->
     LSeries (fun n => ((c1 n * ArithmeticFunction.vonMangoldt n : Real) : Complex)) s =
       -deriv (F.powerL 1) s / (2 * F.powerL 1 s)) /\
   (forall s : Complex, 1 < s.re ->
     LSeries (fun n => ((c2 n * ArithmeticFunction.vonMangoldt n : Real) : Complex)) s =
       -deriv (F.powerL 2) s / (2 * F.powerL 2 s))
theorem fiTBDHD
   (theta : Nat -> Real)
   (h : FiTHHD theta) :
   FiTHLBD theta := by
 rcases h with
   ⟨F, c1, c2, hc1, hc2, hPrime1, hPrime2, hLog1, hLog2⟩
 refine ⟨c1, c2, hc1, hc2, hPrime1, hPrime2, ?_, ?_⟩
 · exact ⟨F.powerL 1, F.power_holomorphic 1 (Or.inl rfl),
     F.poLNZHP 1 (Or.inl rfl), hLog1⟩
 · exact ⟨F.powerL 2, F.power_holomorphic 2 (Or.inr (Or.inl rfl)),
     F.poLNZHP 2 (Or.inr rfl), hLog2⟩
end
end K3Lean.HeckeEulerNonvanishing
end
section

namespace K3Lean.ExplicitFermatHecke
open Complex Filter
open K3Lean.HeckeBoundaryToMoment
open K3Lean.HeckeCosineCancellation
open K3Lean.HeckeEulerNonvanishing
open K3Lean.HeckeTwoMomentBoundary
open scoped Topology
noncomputable section
def priPE (n : Nat) : Nat :=
 n.factorization n.minFac
def ferHC
   (theta : Nat -> Real) (m n : Nat) : Real :=
 if h : IsPrimePow n then
   let p := n.minFac
   let k := priPE n
   if p % 3 = 1 then
     Real.cos (((m * k : Nat) : Real) * theta p)
   else if p % 3 = 2 ∧ Even k then
     (-1 : Real) ^ (m * (k / 2))
   else
     0
 else
   0
def feHELC
   (theta : Nat -> Real) (m n : Nat) : Complex :=
 if h : IsPrimePow n then
   (((2 : Real) / priPE n) *
     ferHC theta m n : Real)
 else
   0
theorem priPEP {n : Nat} (hn : IsPrimePow n) :
   0 < priPE n := by
 exact Nat.pos_of_ne_zero (Nat.factorization_minFac_ne_zero hn.one_lt)
theorem abFHCLO
   (theta : Nat -> Real) (m n : Nat) :
   |ferHC theta m n| <= 1 := by
 by_cases hn : IsPrimePow n
 · rw [ferHC, dif_pos hn]
   dsimp only
   by_cases hSplit : n.minFac % 3 = 1
   · rw [if_pos hSplit]
     exact Real.abs_cos_le_one _
   · rw [if_neg hSplit]
     by_cases hInert : n.minFac % 3 = 2 ∧ Even (priPE n)
     · simp [hInert]
     · simp [hInert]
 · simp [ferHC, hn]
theorem ferHCP
   (theta : Nat -> Real) (m p : Nat) (hp : Nat.Prime p) :
   ferHC theta m p =
     splCC theta m p := by
 rw [ferHC, splCC]
 simp only [hp, true_and, hp.prime.isPrimePow, dite_true,
   hp.minFac_eq, priPE, hp.factorization_self,
   mul_one, Nat.cast_one]
 by_cases hSplit : p % 3 = 1
 · simp [hSplit]
 · have hNotInertContribution :
       ¬(p % 3 = 2 && Even (1 : Nat)) := by simp
   simp [hSplit, hNotInertContribution]
theorem haSPCF
   (theta : Nat -> Real) (m : Nat) :
   HasSPC theta m
     (ferHC theta m) := by
 intro p hp
 exact ferHCP theta m p hp
theorem noFHELT
   (theta : Nat -> Real) (m n : Nat) :
   ‖feHELC theta m n‖ <= 2 := by
 rw [feHELC]
 split_ifs with hn
 · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
   have hk : (1 : Real) <= priPE n := by
     exact_mod_cast (priPEP hn)
   have hdiv : |(2 : Real) / priPE n| <= 2 := by
     rw [abs_of_nonneg (div_nonneg (by norm_num) (by positivity))]
     exact (div_le_iff₀ (by positivity : (0 : Real) < priPE n)).2
       (by nlinarith)
   calc
     |(2 : Real) / priPE n| *
         |ferHC theta m n| <=
         2 * 1 :=
       mul_le_mul hdiv (abFHCLO theta m n)
         (abs_nonneg _) (by norm_num)
     _ = 2 := by norm_num
 · norm_num
theorem feHELLO
   (theta : Nat -> Real) (m : Nat) :
   LSeries.abscissaOfAbsConv
       (feHELC theta m) <= 1 := by
 apply LSeries.abscissaOfAbsConv_le_of_le_const
 exact ⟨2, fun n _hn =>
   noFHELT theta m n⟩
theorem loMFHLC
   (theta : Nat -> Real) (m n : Nat) :
   LSeries.logMul (feHELC theta m) n =
     (2 : Complex) *
       (((ferHC theta m n *
         ArithmeticFunction.vonMangoldt n : Real) : Complex)) := by
 by_cases hn : IsPrimePow n
 · let p := n.minFac
   let k := priPE n
   have hkNat : 0 < k := priPEP hn
   have hkReal : (k : Real) ≠ 0 := by exact_mod_cast hkNat.ne'
   have hkComplex : (k : Complex) ≠ 0 := by exact_mod_cast hkNat.ne'
   have hnPow : p ^ k = n := by
     exact hn.minFac_pow_factorization_eq
   have hLogReal : Real.log n = (k : Real) * Real.log p := by
     rw [← hnPow, Nat.cast_pow, Real.log_pow]
   have hLogComplex : Complex.log n =
       ((k : Real) * Real.log p : Real) := by
     rw [← Complex.natCast_log, hLogReal]
   rw [LSeries.logMul, feHELC,
     dif_pos hn, ArithmeticFunction.vonMangoldt_apply, if_pos hn]
   change Complex.log n *
       ((((2 : Real) / k) * ferHC theta m n : Real) : Complex) =
     (2 : Complex) *
       ((ferHC theta m n * Real.log p : Real) : Complex)
   rw [hLogComplex]
   push_cast
   field_simp [hkReal, hkComplex]
 · rw [LSeries.logMul, feHELC,
     dif_neg hn, ferHC, dif_neg hn,
     ArithmeticFunction.vonMangoldt_apply, if_neg hn]
   simp
abbrev FerES := Nat × Fin 2
def ferER (x : Real) (q : FerES) : Real :=
 if hp : Nat.Prime q.1 then
   if hSplit : q.1 % 3 = 1 then
     Real.exp (-(1 + x) * Real.log q.1)
   else if hInert : q.1 % 3 = 2 ∧ q.2 = 0 then
     Real.exp (-2 * (1 + x) * Real.log q.1)
   else
     0
 else
   0
def ferELV
   (theta : Nat -> Real) (m : Nat) (t : Real)
   (q : FerES) : Complex :=
 if hp : Nat.Prime q.1 then
   if hSplit : q.1 % 3 = 1 then
     let characterPhase : Real :=
       if q.2 = 0 then (m : Real) * theta q.1
       else -(m : Real) * theta q.1
     Complex.exp
       ((characterPhase - t * Real.log q.1 : Real) * Complex.I)
   else if hInert : q.1 % 3 = 2 ∧ q.2 = 0 then
     (-1 : Complex) ^ m *
       Complex.exp ((-2 * t * Real.log q.1 : Real) * Complex.I)
   else
     0
 else
   0
theorem ferERN
   (x : Real) (hx : 0 < x) (q : FerES) :
   0 <= ferER x q := by
 simp only [ferER]
 split_ifs <;> positivity
theorem feERLO
   (x : Real) (hx : 0 < x) (q : FerES) :
   ferER x q < 1 := by
 rw [ferER]
 split_ifs with hp hSplit hInert
 · rw [Real.exp_lt_one_iff]
   have hlog : 0 < Real.log q.1 :=
     Real.log_pos (by exact_mod_cast hp.one_lt)
   nlinarith
 · rw [Real.exp_lt_one_iff]
   have hlog : 0 < Real.log q.1 :=
     Real.log_pos (by exact_mod_cast hp.one_lt)
   nlinarith
 · norm_num
 · norm_num
theorem feELVLO
   (theta : Nat -> Real) (m : Nat) (t : Real)
   (q : FerES) :
   Complex.normSq (ferELV theta m t q) <= 1 := by
 rw [ferELV]
 split_ifs with hp hSplit hSlot hInert
 · rw [Complex.normSq_eq_norm_sq,
     Complex.norm_exp_ofReal_mul_I]
   norm_num
 · rw [Complex.normSq_eq_norm_sq,
     Complex.norm_exp_ofReal_mul_I]
   norm_num
 · have hExp :
       ‖Complex.exp (((-2 * t * Real.log q.1 : Real) : Complex) * Complex.I)‖ = 1 :=
     Complex.norm_exp_ofReal_mul_I _
   rw [Complex.normSq_eq_norm_sq, norm_mul, norm_pow,
     norm_neg, norm_one, one_pow, one_mul, hExp]
   norm_num
 · norm_num
 · norm_num
theorem feELVS
   (theta : Nat -> Real) (m : Nat) (t : Real)
   (q : FerES) :
   ferELV theta (2 * m) (2 * t) q =
     (ferELV theta m t q) ^ 2 := by
 rw [ferELV, ferELV]
 split_ifs with hp hSplit hSlot hInert
 · rw [← Complex.exp_nat_mul]
   congr 1
   push_cast
   ring
 · rw [← Complex.exp_nat_mul]
   congr 1
   push_cast
   ring
 · rw [mul_pow, ← pow_mul, ← Complex.exp_nat_mul]
   congr 1
   · rw [Nat.mul_comm]
   · congr 1
     push_cast
     ring
 · norm_num
 · norm_num
theorem sumFER
   (x : Real) (hx : 0 < x) :
   Summable (ferER x) := by
 let majorant : FerES -> Real := fun q =>
   (q.1 : Real) ^ (-(1 + x) : Real)
 have hNat : Summable (fun n : Nat =>
     (n : Real) ^ (-(1 + x) : Real)) := by
   exact Real.summable_nat_rpow.mpr (by linarith)
 have hMajorant : Summable majorant := by
   rw [summable_prod_of_nonneg (f := majorant)
     (by intro q; exact Real.rpow_nonneg (Nat.cast_nonneg q.1) _)]
   constructor
   · intro n
     exact (hasSum_fintype _).summable
   · simpa [majorant, tsum_fintype] using hNat.mul_left 2
 refine hMajorant.of_nonneg_of_le
   (fun q => ferERN x hx q) (fun q => ?_)
 rw [ferER]
 split_ifs with hp hSplit hInert
 · change Real.exp (-(1 + x) * Real.log q.1) <=
     (q.1 : Real) ^ (-(1 + x) : Real)
   rw [Real.rpow_def_of_pos (by exact_mod_cast hp.pos)]
   ring_nf
   exact le_rfl
 · change Real.exp (-2 * (1 + x) * Real.log q.1) <=
     (q.1 : Real) ^ (-(1 + x) : Real)
   rw [Real.rpow_def_of_pos (by exact_mod_cast hp.pos)]
   apply Real.exp_le_exp.mpr
   have hlog : 0 < Real.log q.1 :=
     Real.log_pos (by exact_mod_cast hp.one_lt)
   nlinarith
 · exact Real.rpow_nonneg (Nat.cast_nonneg q.1) _
 · exact Real.rpow_nonneg (Nat.cast_nonneg q.1) _
theorem feELVLO2
   (theta : Nat -> Real) (m : Nat) (t : Real)
   (q : FerES) :
   ‖ferELV theta m t q‖ <= 1 := by
 have h := feELVLO theta m t q
 rw [Complex.normSq_eq_norm_sq] at h
 nlinarith [norm_nonneg (ferELV theta m t q)]
theorem suFEBL
   (x : Real) (hx : 0 < x) :
   Summable
     (fun q : FerES =>
       -Complex.log (1 - (ferER x q : Complex))) := by
 apply Summable.neg
 apply Summable.clog_one_sub
 apply Summable.of_norm
 simpa [Complex.norm_real,
   abs_of_nonneg (ferERN x hx _)] using
     sumFER x hx
theorem suFEPL
   (theta : Nat -> Real) (m : Nat) (t x : Real) (hx : 0 < x) :
   Summable
     (fun q : FerES =>
       -Complex.log
         (1 - (ferER x q : Complex) *
           ferELV theta m t q)) := by
 apply Summable.neg
 apply Summable.clog_one_sub
 apply Summable.of_norm
 refine (sumFER x hx).of_nonneg_of_le
   (fun _ => norm_nonneg _) (fun q => ?_)
 rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
   abs_of_nonneg (ferERN x hx q)]
 exact mul_le_of_le_one_right
   (ferERN x hx q)
   (feELVLO2 theta m t q)
structure FerHSD (theta : Nat -> Real) where
 baseL : Complex -> Complex
 powerL : Nat -> Complex -> Complex
 base_euler : forall x : Real, 0 < x ->
   baseL (1 + x) =
     Complex.exp
       (∑' q : FerES,
         -Complex.log (1 - (ferER x q : Complex)))
 power_euler : forall m : Nat, forall t x : Real, 0 < x ->
   powerL m (1 + x + Complex.I * t) =
     Complex.exp
       (∑' q : FerES,
         -Complex.log
           (1 - (ferER x q : Complex) *
             ferELV theta m t q))
 base_simple_pole :
   (fun x : Real => baseL (1 + x)) =O[nhdsWithin 0 (Set.Ioi 0)]
     (fun x : Real => (1 : Complex) / x)
 power_holomorphic : forall m : Nat, ReqHP m ->
   DifferentiableOn Complex (powerL m) hecCD
 powEL : forall m : Nat, forall s : Complex, 1 < s.re ->
   powerL m s =
     Complex.exp
       (LSeries (feHELC theta m) s)
structure ExpFHD (theta : Nat -> Real) where
 eulerFamily : UniHEF
 powEL : forall m : Nat, forall s : Complex, 1 < s.re ->
   eulerFamily.powerL m s =
     Complex.exp
       (LSeries (feHELC theta m) s)
def FerHSD.toEFHD
   {theta : Nat -> Real} (D : FerHSD theta) :
   ExpFHD theta :=
 { eulerFamily :=
     { PrimeIndex := FerES
       radius := ferER
       localValue := ferELV theta
       baseL := D.baseL
       powerL := D.powerL
       radius_nonneg := ferERN
       radius_lt_one := feERLO
       local_normSq_le_one :=
         feELVLO theta
       local_sq := feELVS theta
       summable_base := suFEBL
       summable_power := suFEPL theta
       base_euler := D.base_euler
       power_euler := D.power_euler
       base_simple_pole := D.base_simple_pole
       power_holomorphic := D.power_holomorphic }
   powEL := D.powEL }
namespace ExpFHD
theorem logDerivative
   {theta : Nat -> Real} (D : ExpFHD theta)
   (m : Nat) (s : Complex) (hs : 1 < s.re) :
   LSeries
       (fun n => (((ferHC theta m n *
         ArithmeticFunction.vonMangoldt n : Real) : Complex))) s =
     -deriv (D.eulerFamily.powerL m) s /
       (2 * D.eulerFamily.powerL m s) := by
 let ell : Nat -> Complex := feHELC theta m
 let coeff : Nat -> Complex := fun n =>
   ((ferHC theta m n *
     ArithmeticFunction.vonMangoldt n : Real) : Complex)
 have hAbs : LSeries.abscissaOfAbsConv ell < s.re :=
   (feHELLO theta m).trans_lt
     (by exact_mod_cast hs)
 have hDerivLog :
     HasDerivAt (LSeries ell)
       (-LSeries (LSeries.logMul ell) s) s :=
   LSeries_hasDerivAt hAbs
 have hDerivExp :
     deriv (fun z => Complex.exp (LSeries ell z)) s =
       Complex.exp (LSeries ell s) *
         (-LSeries (LSeries.logMul ell) s) :=
   hDerivLog.cexp.deriv
 have hOpen : {z : Complex | 1 < z.re} ∈ nhds s :=
   (isOpen_lt continuous_const continuous_re).mem_nhds hs
 have hEventually :
     D.eulerFamily.powerL m =ᶠ[nhds s]
       (fun z => Complex.exp (LSeries ell z)) := by
   filter_upwards [hOpen] with z hz
   exact D.powEL m z hz
 have hDerivL :
     deriv (D.eulerFamily.powerL m) s =
       Complex.exp (LSeries ell s) *
         (-LSeries (LSeries.logMul ell) s) := by
   rw [hEventually.deriv_eq, hDerivExp]
 have hValue : D.eulerFamily.powerL m s =
     Complex.exp (LSeries ell s) := D.powEL m s hs
 have hNonzero : D.eulerFamily.powerL m s ≠ 0 := by
   rw [hValue]
   exact Complex.exp_ne_zero _
 have hLogMul : LSeries (LSeries.logMul ell) s =
     (2 : Complex) * LSeries coeff s := by
   rw [show LSeries.logMul ell = (2 : Complex) • coeff by
     funext n
     simpa [ell, coeff, Pi.smul_apply] using
       loMFHLC theta m n]
   rw [LSeries_smul]
 change LSeries coeff s = _
 rw [hDerivL, hValue, hLogMul]
 field_simp [Complex.exp_ne_zero (LSeries ell s)]
theorem toFTHHD
   {theta : Nat -> Real} (D : ExpFHD theta) :
   FiTHHD theta := by
 refine ⟨D.eulerFamily,
   ferHC theta 1,
   ferHC theta 2,
   abFHCLO theta 1,
   abFHCLO theta 2,
   haSPCF theta 1,
   haSPCF theta 2, ?_, ?_⟩
 · intro s hs
   exact D.logDerivative 1 s hs
 · intro s hs
   exact D.logDerivative 2 s hs
end ExpFHD
end
end K3Lean.ExplicitFermatHecke
end
section

namespace K3Lean.ExplicitFermatHecke
open Complex Filter
open scoped Topology
noncomputable section
def ferETT
   (theta : Nat -> Real) (m : Nat) (t x : Real)
   (qk : FerES × Nat) : Complex :=
 (((ferER x qk.1 : Real) : Complex) *
     ferELV theta m t qk.1) ^ (qk.2 + 1) /
   ((qk.2 + 1 : Nat) : Complex)
theorem feETTHS
   (theta : Nat -> Real) (m : Nat) (t x : Real) (hx : 0 < x)
   (q : FerES) :
   HasSum
     (fun k : Nat => ferETT theta m t x (q, k))
     (-Complex.log
       (1 - (ferER x q : Complex) *
         ferELV theta m t q)) := by
 let z : Complex :=
   (ferER x q : Complex) *
     ferELV theta m t q
 have hz : ‖z‖ < 1 := by
   calc
     ‖z‖ <= ferER x q := by
       simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs,
         abs_of_nonneg (ferERN x hx q)]
       exact mul_le_of_le_one_right
         (ferERN x hx q)
         (feELVLO2 theta m t q)
     _ < 1 := feERLO x hx q
 have h := Complex.hasSum_taylorSeries_neg_log hz
 rw [← hasSum_nat_add_iff' 1] at h
 simpa [ferETT, z] using h
def ferPF (p : Nat) (x t : Real) : Complex :=
 (p : Complex) ^ (-(1 + (x : Complex) + Complex.I * (t : Complex)))
theorem ferPFE
   (p : Nat) (hp : Nat.Prime p) (x t : Real) :
   ferPF p x t =
     (Real.exp (-(1 + x) * Real.log p) : Complex) *
       Complex.exp ((-t * Real.log p : Real) * Complex.I) := by
 rw [ferPF, Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne_zero)]
 rw [← Complex.natCast_log, Complex.ofReal_exp, ← Complex.exp_add]
 congr 1
 push_cast
 ring
theorem feESSZ
   (theta : Nat -> Real) (m p : Nat) (t x : Real)
   (hp : Nat.Prime p) (hSplit : p % 3 = 1) :
   (ferER x (p, (0 : Fin 2)) : Complex) *
       ferELV theta m t (p, (0 : Fin 2)) =
     ferPF p x t *
       Complex.exp (((m : Real) * theta p) * Complex.I) := by
 rw [ferPFE p hp]
 simp only [ferER, ferELV, hp, hSplit,
   dite_true, if_pos, Fin.isValue]
 rw [mul_assoc, ← Complex.exp_add]
 congr 1
 apply congrArg Complex.exp
 push_cast
 ring
theorem feESSO
   (theta : Nat -> Real) (m p : Nat) (t x : Real)
   (hp : Nat.Prime p) (hSplit : p % 3 = 1) :
   (ferER x (p, (1 : Fin 2)) : Complex) *
       ferELV theta m t (p, (1 : Fin 2)) =
     ferPF p x t *
       Complex.exp ((-(m : Real) * theta p) * Complex.I) := by
 rw [ferPFE p hp]
 simp only [ferER, ferELV, hp, hSplit,
   dite_true, if_pos, Fin.isValue, one_ne_zero, if_false]
 rw [mul_assoc, ← Complex.exp_add]
 congr 1
 apply congrArg Complex.exp
 push_cast
 ring
theorem feEISZ
   (theta : Nat -> Real) (m p : Nat) (t x : Real)
   (hp : Nat.Prime p) (hNotSplit : p % 3 ≠ 1)
   (hInert : p % 3 = 2) :
   (ferER x (p, (0 : Fin 2)) : Complex) *
       ferELV theta m t (p, (0 : Fin 2)) =
     (-1 : Complex) ^ m * (ferPF p x t) ^ 2 := by
 rw [ferPFE p hp]
 simp [ferER, ferELV, hp, hInert]
 rw [mul_left_comm, ← Complex.exp_add]
 congr 1
 rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
   ← Complex.exp_add]
 congr 1
 ring
theorem feEISO
   (theta : Nat -> Real) (m p : Nat) (t x : Real)
   (hp : Nat.Prime p) (hNotSplit : p % 3 ≠ 1) :
   (ferER x (p, (1 : Fin 2)) : Complex) *
       ferELV theta m t (p, (1 : Fin 2)) = 0 := by
 simp [ferER, ferELV, hp, hNotSplit]
theorem prPEPP
   (p r : Nat) (hp : Nat.Prime p) (hr : 0 < r) :
   priPE (p ^ r) = r := by
 simp [priPE, hp.pow_minFac hr.ne', Nat.factorization_pow, hp]
theorem feHCPP
   (theta : Nat -> Real) (m p r : Nat)
   (hp : Nat.Prime p) (hr : 0 < r) :
   ferHC theta m (p ^ r) =
     if p % 3 = 1 then
       Real.cos (((m * r : Nat) : Real) * theta p)
     else if p % 3 = 2 ∧ Even r then
       (-1 : Real) ^ (m * (r / 2)) else 0 := by
 have hpp : IsPrimePow (p ^ r) :=
   ⟨p, r, Nat.prime_iff.mp hp, hr, rfl⟩
 rw [ferHC, dif_pos hpp]
 simp only [hp.pow_minFac hr.ne', prPEPP p r hp hr]
theorem feHELPP
   (theta : Nat -> Real) (m p r : Nat)
   (hp : Nat.Prime p) (hr : 0 < r) :
   feHELC theta m (p ^ r) =
     (((2 : Real) / r) *
       (if p % 3 = 1 then
         Real.cos (((m * r : Nat) : Real) * theta p)
       else if p % 3 = 2 ∧ Even r then
         (-1 : Real) ^ (m * (r / 2)) else 0) : Real) := by
 have hpp : IsPrimePow (p ^ r) :=
   ⟨p, r, Nat.prime_iff.mp hp, hr, rfl⟩
 rw [feHELC, dif_pos hpp,
   prPEPP p r hp hr,
   feHCPP theta m p r hp hr]
theorem feELLPP
   (theta : Nat -> Real) (m p r : Nat) (x t : Real)
   (hp : Nat.Prime p) (hr : 0 < r) :
   LSeries.term (feHELC theta m)
       (1 + (x : Complex) + Complex.I * (t : Complex)) (p ^ r) =
     feHELC theta m (p ^ r) *
       (ferPF p x t) ^ r := by
 rw [LSeries.term_of_ne_zero (pow_ne_zero r hp.ne_zero)]
 rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
 rw [div_eq_mul_inv, ← Complex.cpow_neg, ferPF,
   ← Complex.cpow_mul_nat]
 congr 2
 ring
theorem feESTST
   (theta : Nat -> Real) (m p k : Nat) (x t : Real)
   (hp : Nat.Prime p) (hSplit : p % 3 = 1) :
   ferETT theta m t x ((p, (0 : Fin 2)), k) +
       ferETT theta m t x ((p, (1 : Fin 2)), k) =
     LSeries.term (feHELC theta m)
       (1 + (x : Complex) + Complex.I * (t : Complex)) (p ^ (k + 1)) := by
 let r : Nat := k + 1
 let a : Real := ((m * r : Nat) : Real) * theta p
 let w : Complex := ferPF p x t
 have hr : 0 < r := by simp [r]
 have hrC : (r : Complex) ≠ 0 := by exact_mod_cast hr.ne'
 have hExp0 :
     Complex.exp (((m : Real) * theta p) * Complex.I) ^ r =
       Complex.exp ((a : Complex) * Complex.I) := by
   rw [← Complex.exp_nat_mul]
   congr 1
   simp only [a]
   push_cast
   ring
 have hExp1 :
     Complex.exp ((-(m : Real) * theta p) * Complex.I) ^ r =
       Complex.exp (-(a : Complex) * Complex.I) := by
   rw [← Complex.exp_nat_mul]
   congr 1
   simp only [a]
   push_cast
   ring
 have hEuler :
     Complex.exp ((a : Complex) * Complex.I) +
         Complex.exp (-(a : Complex) * Complex.I) =
       (2 : Complex) * (Real.cos a : Complex) := by
   rw [Complex.ofReal_cos]
   exact (Complex.two_cos (a : Complex)).symm
 simp only [ferETT]
 rw [feESSZ theta m p t x hp hSplit,
   feESSO theta m p t x hp hSplit,
   feELLPP theta m p r x t hp hr,
   feHELPP theta m p r hp hr,
   if_pos hSplit]
 change (w * Complex.exp (((m : Real) * theta p) * Complex.I)) ^ r / r +
     (w * Complex.exp ((-(m : Real) * theta p) * Complex.I)) ^ r / r =
   ((((2 : Real) / r) * Real.cos a : Real) : Complex) * w ^ r
 rw [mul_pow, mul_pow, hExp0, hExp1]
 rw [← add_div, ← mul_add, hEuler]
 push_cast
 field_simp [hrC]
def ferLEL
   (theta : Nat -> Real) (m : Nat) (t x : Real)
   (q : FerES) : Complex :=
 -Complex.log
   (1 - (ferER x q : Complex) *
     ferELV theta m t q)
def ferPEL
   (theta : Nat -> Real) (m : Nat) (t x : Real) (p : Nat) : Complex :=
 ferLEL theta m t x (p, (0 : Fin 2)) +
   ferLEL theta m t x (p, (1 : Fin 2))
theorem feSPELE
   (theta : Nat -> Real) (m p : Nat) (t x : Real)
   (hx : 0 < x) (hp : Nat.Prime p) (hSplit : p % 3 = 1) :
   ferPEL theta m t x p =
     ∑' k : Nat,
       LSeries.term (feHELC theta m)
         (1 + (x : Complex) + Complex.I * (t : Complex)) (p ^ (k + 1)) := by
 have h0 := feETTHS theta m t x hx
   (p, (0 : Fin 2))
 have h1 := feETTHS theta m t x hx
   (p, (1 : Fin 2))
 have hsum :
     HasSum
       (fun k : Nat =>
         ferETT theta m t x ((p, (0 : Fin 2)), k) +
           ferETT theta m t x ((p, (1 : Fin 2)), k))
       (ferPEL theta m t x p) := by
   simpa [ferPEL, ferLEL] using h0.add h1
 have hseries :
     HasSum
       (fun k : Nat =>
         LSeries.term (feHELC theta m)
           (1 + (x : Complex) + Complex.I * (t : Complex)) (p ^ (k + 1)))
       (ferPEL theta m t x p) :=
   hsum.congr_fun (fun k =>
     (feESTST theta m p k x t hp hSplit).symm)
 exact hseries.tsum_eq.symm
theorem feITEST
   (theta : Nat -> Real) (m p l : Nat) (x t : Real)
   (hp : Nat.Prime p) (hNotSplit : p % 3 ≠ 1) (hInert : p % 3 = 2) :
   ferETT theta m t x ((p, (0 : Fin 2)), l) =
     LSeries.term (feHELC theta m)
       (1 + (x : Complex) + Complex.I * (t : Complex))
       (p ^ ((2 * l + 1) + 1)) := by
 let r0 : Nat := l + 1
 let r : Nat := 2 * r0
 let w : Complex := ferPF p x t
 have hr0 : 0 < r0 := by simp [r0]
 have hr : 0 < r := by simp [r, hr0]
 have hr0C : (r0 : Complex) ≠ 0 := by exact_mod_cast hr0.ne'
 have hr0R : (r0 : Real) ≠ 0 := by exact_mod_cast hr0.ne'
 have hEven : Even r := by simp [r]
 have hRatio : (2 : Real) / r = 1 / r0 := by
   simp only [r]
   push_cast
   field_simp [hr0R]
 simp only [ferETT]
 rw [feEISZ theta m p t x hp hNotSplit hInert,
   show (2 * l + 1) + 1 = r by simp [r, r0]; omega,
   feELLPP theta m p r x t hp hr,
   feHELPP theta m p r hp hr,
   if_neg hNotSplit, if_pos ⟨hInert, hEven⟩]
 change (((-1 : Complex) ^ m * w ^ 2) ^ r0 / r0) =
   (((((2 : Real) / r) * (-1 : Real) ^ (m * (r / 2)) : Real) : Complex) *
     w ^ r)
 rw [mul_pow, ← pow_mul, show r / 2 = r0 by simp [r], hRatio]
 push_cast
 have hw : (w ^ 2) ^ r0 = w ^ r := by
   rw [← pow_mul]
 rw [hw]
 field_simp [hr0C]
def ferIEE (l : Nat) : Nat :=
 2 * l + 1
theorem feIEEI :
   Function.Injective ferIEE := by
 intro a b h
 simp only [ferIEE] at h
 omega
theorem feNESER
   (k : Nat) (hk : k ∉ Set.range ferIEE) :
   ¬ Even (k + 1) := by
 intro hEven
 rcases hEven with ⟨d, hd⟩
 have hdPos : 0 < d := by omega
 apply hk
 refine ⟨d - 1, ?_⟩
 simp only [ferIEE]
 omega
theorem feILSOE
   (theta : Nat -> Real) (m p k : Nat) (x t : Real)
   (hp : Nat.Prime p) (hNotSplit : p % 3 ≠ 1) (hInert : p % 3 = 2)
   (hk : k ∉ Set.range ferIEE) :
   LSeries.term (feHELC theta m)
       (1 + (x : Complex) + Complex.I * (t : Complex)) (p ^ (k + 1)) = 0 := by
 have hr : 0 < k + 1 := Nat.zero_lt_succ k
 have hNotEven := feNESER k hk
 rw [feELLPP theta m p (k + 1) x t hp hr,
   feHELPP theta m p (k + 1) hp hr,
   if_neg hNotSplit, if_neg (not_and_or.mpr (Or.inr hNotEven))]
 norm_num
theorem feIPELE
   (theta : Nat -> Real) (m p : Nat) (t x : Real)
   (hx : 0 < x) (hp : Nat.Prime p)
   (hNotSplit : p % 3 ≠ 1) (hInert : p % 3 = 2) :
   ferPEL theta m t x p =
     ∑' k : Nat,
       LSeries.term (feHELC theta m)
         (1 + (x : Complex) + Complex.I * (t : Complex)) (p ^ (k + 1)) := by
 let F : Nat -> Complex := fun k =>
   LSeries.term (feHELC theta m)
     (1 + (x : Complex) + Complex.I * (t : Complex)) (p ^ (k + 1))
 have h0 := feETTHS theta m t x hx
   (p, (0 : Fin 2))
 have hComp :
     HasSum (F ∘ ferIEE)
       (ferLEL theta m t x (p, (0 : Fin 2))) := by
   apply h0.congr_fun
   intro l
   exact (feITEST
     theta m p l x t hp hNotSplit hInert).symm
 have hF :
     HasSum F (ferLEL theta m t x (p, (0 : Fin 2))) :=
   (feIEEI.hasSum_iff
     (fun k hk => feILSOE
       theta m p k x t hp hNotSplit hInert hk)).mp hComp
 have hOne :
     ferLEL theta m t x (p, (1 : Fin 2)) = 0 := by
   rw [ferLEL,
     feEISO theta m p t x hp hNotSplit]
   simp
 rw [ferPEL, hOne, add_zero]
 exact hF.tsum_eq.symm
theorem feIPELE2
   (theta : Nat -> Real) (m p : Nat) (t x : Real)
   (hp : Nat.Prime p) (hNotSplit : p % 3 ≠ 1) (hNotInert : p % 3 ≠ 2) :
   ferPEL theta m t x p =
     ∑' k : Nat,
       LSeries.term (feHELC theta m)
         (1 + (x : Complex) + Complex.I * (t : Complex)) (p ^ (k + 1)) := by
 have hPrimeLog : ferPEL theta m t x p = 0 := by
   simp [ferPEL, ferLEL,
     ferER, ferELV, hp, hNotSplit, hNotInert]
 have hTerm : ∀ k : Nat,
     LSeries.term (feHELC theta m)
         (1 + (x : Complex) + Complex.I * (t : Complex))
         (p ^ (k + 1)) = 0 := by
   intro k
   have hr : 0 < k + 1 := Nat.zero_lt_succ k
   rw [feELLPP theta m p (k + 1) x t hp hr,
     feHELPP theta m p (k + 1) hp hr,
     if_neg hNotSplit, if_neg (not_and_or.mpr (Or.inl hNotInert))]
   norm_num
 rw [hPrimeLog]
 simp only [hTerm, tsum_zero]
theorem fePELE
   (theta : Nat -> Real) (m p : Nat) (t x : Real)
   (hx : 0 < x) (hp : Nat.Prime p) :
   ferPEL theta m t x p =
     ∑' k : Nat,
       LSeries.term (feHELC theta m)
         (1 + (x : Complex) + Complex.I * (t : Complex)) (p ^ (k + 1)) := by
 by_cases hSplit : p % 3 = 1
 · exact feSPELE theta m p t x hx hp hSplit
 by_cases hInert : p % 3 = 2
 · exact feIPELE theta m p t x hx hp hSplit hInert
 · exact feIPELE2 theta m p t x hp hSplit hInert
theorem feELELS
   (theta : Nat -> Real) (m : Nat) (t x : Real) (hx : 0 < x) :
   (∑' q : FerES,
     -Complex.log
       (1 - (ferER x q : Complex) *
         ferELV theta m t q)) =
     LSeries (feHELC theta m)
       (1 + (x : Complex) + Complex.I * (t : Complex)) := by
 let s : Complex := 1 + (x : Complex) + Complex.I * (t : Complex)
 let ell : Nat -> Complex := feHELC theta m
 have hEulerSummable := suFEPL theta m t x hx
 have hProd :
     (∑' q : FerES, ferLEL theta m t x q) =
       ∑' p : Nat, ferPEL theta m t x p := by
   calc
     (∑' q : FerES, ferLEL theta m t x q) =
         ∑' p : Nat, ∑' j : Fin 2,
           ferLEL theta m t x (p, j) := by
       simpa [ferLEL] using hEulerSummable.tsum_prod
     _ = ∑' p : Nat, ferPEL theta m t x p := by
       apply tsum_congr
       intro p
       rw [tsum_fintype, Fin.sum_univ_two]
       rfl
 have hPrimeSupport :
     Function.support (ferPEL theta m t x) ⊆
       {p : Nat | Nat.Prime p} := by
   intro p hpSupport
   change ferPEL theta m t x p ≠ 0 at hpSupport
   by_contra hp
   have hp' : ¬ Nat.Prime p := by simpa using hp
   apply hpSupport
   simp [ferPEL, ferLEL,
     ferER, ferELV, hp']
 have hSubtype :
     (∑' p : Nat.Primes, ferPEL theta m t x p) =
       ∑' p : Nat, ferPEL theta m t x p := by
   exact tsum_subtype_eq_of_support_subset hPrimeSupport
 have hPrimeRewrite :
     (∑' p : Nat.Primes, ferPEL theta m t x p) =
       ∑' p : Nat.Primes, ∑' k : Nat,
         LSeries.term ell s (p ^ (k + 1)) := by
   apply tsum_congr
   intro p
   simpa [ell, s] using
     fePELE theta m p t x hx p.prop
 have hsRe : 1 < s.re := by simp [s, hx]
 have hLSummable : LSeriesSummable ell s :=
   LSeriesSummable_of_abscissaOfAbsConv_lt_re
     ((feHELLO theta m).trans_lt
       (by exact_mod_cast hsRe))
 have hTermSupport :
     Function.support (LSeries.term ell s) ⊆ {n : Nat | IsPrimePow n} := by
   intro n hn
   change LSeries.term ell s n ≠ 0 at hn
   by_contra hPrimePow
   have hPrimePow' : ¬ IsPrimePow n := by simpa using hPrimePow
   apply hn
   by_cases hn0 : n = 0
   · subst n
     simp
   · simp only [ell]
     rw [LSeries.term_of_ne_zero hn0,
       feHELC, dif_neg hPrimePow']
     simp
 have hReindex :
     LSeries ell s =
       ∑' p : Nat.Primes, ∑' k : Nat,
         LSeries.term ell s (p ^ (k + 1)) := by
   simpa [LSeries] using
     tsum_eq_tsum_primes_of_support_subset_prime_powers
       hLSummable hTermSupport
 change (∑' q : FerES,
     ferLEL theta m t x q) = LSeries ell s
 calc
   (∑' q : FerES, ferLEL theta m t x q) =
       ∑' p : Nat, ferPEL theta m t x p := hProd
   _ = ∑' p : Nat.Primes, ferPEL theta m t x p := hSubtype.symm
   _ = ∑' p : Nat.Primes, ∑' k : Nat,
       LSeries.term ell s (p ^ (k + 1)) := hPrimeRewrite
   _ = LSeries ell s := hReindex.symm
end
end K3Lean.ExplicitFermatHecke
end
section

namespace K3Lean.FermatBaseEuler
open Complex Filter
open DirichletCharacter
open K3Lean.ExplicitFermatHecke
open scoped Topology
noncomputable section
def modTQC : DirichletCharacter Complex 3 :=
 (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom Complex)
@[simp] theorem moTQCZ :
   modTQC (0 : ZMod 3) = 0 := by
 norm_num [modTQC, quadraticChar, quadraticCharFun]
@[simp] theorem moTQCO :
   modTQC (1 : ZMod 3) = 1 := by
 norm_num [modTQC, quadraticChar, quadraticCharFun]
@[simp] theorem moTQCT :
   modTQC (2 : ZMod 3) = -1 := by
 have hns : ¬ IsSquare (2 : ZMod 3) := by decide
 have h20 : (2 : ZMod 3) ≠ 0 := by decide
 norm_num [modTQC, quadraticChar, quadraticCharFun, hns, h20]
theorem moTQCNO :
   modTQC ≠ 1 := by
 have hns : ¬ IsSquare (2 : ZMod 3) := by decide
 have h20 : (2 : ZMod 3) ≠ 0 := by decide
 have hu : IsUnit (2 : ZMod 3) := isUnit_iff_ne_zero.mpr h20
 intro h
 have h2 := congrArg
   (fun chi : DirichletCharacter Complex 3 => chi (2 : ZMod 3)) h
 norm_num [modTQC, quadraticChar, quadraticCharFun,
   hns, h20, MulChar.one_apply hu] at h2
theorem moTQCAN (n : Nat) :
   modTQC n =
     if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1 := by
 rw [← ZMod.natCast_mod n 3]
 have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
 interval_cases h : n % 3
 · norm_num [modTQC, quadraticChar, quadraticCharFun]
 · norm_num [modTQC, quadraticChar, quadraticCharFun]
 · have hns : ¬ IsSquare (2 : ZMod 3) := by decide
   have h20 : (2 : ZMod 3) ≠ 0 := by decide
   norm_num [modTQC, quadraticChar, quadraticCharFun, hns, h20]
def ferBL (s : Complex) : Complex :=
 LFunctionTrivChar 3 s * LFunction modTQC s
theorem feBLSP :
   (fun x : Real => ferBL (1 + x)) =O[nhdsWithin 0 (Set.Ioi 0)]
     (fun x : Real => (1 : Complex) / x) := by
 have hTriv := LFunctionTrivChar_isBigO_near_one_horizontal (N := 3)
 have hChi := modTQC.LFunction_isBigO_horizontal
   (y := 0) (Or.inr moTQCNO)
 simpa [ferBL] using hTriv.mul hChi
theorem trMTAN (n : Nat) :
   (1 : DirichletCharacter Complex 3) n =
     if n % 3 = 0 then 0 else 1 := by
 rw [← ZMod.natCast_mod n 3]
 have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
 interval_cases h : n % 3
 · exact MulChar.map_zero _
 · norm_num [MulChar.one_apply]
 · have h20 : (2 : ZMod 3) ≠ 0 := by decide
   exact MulChar.one_apply (isUnit_iff_ne_zero.mpr h20)
theorem neLOSOA
   (a : Real) (ha0 : 0 <= a) (ha1 : a < 1) :
   -Complex.log (1 - (a : Complex)) +
       -Complex.log (1 + (a : Complex)) =
     -Complex.log (1 - ((a ^ 2 : Real) : Complex)) := by
 have hm0 : 0 <= 1 - a := by linarith
 have hp0 : 0 <= 1 + a := by linarith
 have hs0 : 0 <= 1 - a ^ 2 := by nlinarith
 have hmCast : (1 : Complex) - (a : Complex) = ((1 - a : Real) : Complex) := by
   push_cast
   rfl
 have hpCast : (1 : Complex) + (a : Complex) = ((1 + a : Real) : Complex) := by
   push_cast
   rfl
 have hsCast : (1 : Complex) - ((a ^ 2 : Real) : Complex) =
     ((1 - a ^ 2 : Real) : Complex) := by
   push_cast
   rfl
 rw [hmCast, hpCast, hsCast]
 rw [← Complex.ofReal_log hm0, ← Complex.ofReal_log hp0,
   ← Complex.ofReal_log hs0]
 norm_cast
 have hlog := Real.log_mul (by linarith : 1 - a ≠ 0)
   (by linarith : 1 + a ≠ 0)
 have hprod : (1 - a) * (1 + a) = 1 - a ^ 2 := by ring
 rw [hprod] at hlog
 linarith
theorem prCEFR
   (p : Nat) (hp : Nat.Prime p) (x : Real) :
   (p : Complex) ^ (-(1 + (x : Complex))) =
     (Real.exp (-(1 + x) * Real.log p) : Complex) := by
 simpa [K3Lean.ExplicitFermatHecke.ferPF] using
   (K3Lean.ExplicitFermatHecke.ferPFE p hp x 0)
def dirBPL (x : Real) (p : Nat) : Complex :=
 -Complex.log
     (1 - (1 : DirichletCharacter Complex 3) p *
       (p : Complex) ^ (-(1 + (x : Complex)))) +
   -Complex.log
     (1 - modTQC p *
       (p : Complex) ^ (-(1 + (x : Complex))))
def expBPL (x : Real) (p : Nat) : Complex :=
 -Complex.log (1 - (ferER x (p, (0 : Fin 2)) : Complex)) +
   -Complex.log (1 - (ferER x (p, (1 : Fin 2)) : Complex))
theorem diBPLEE
   (x : Real) (hx : 0 < x) (p : Nat) (hp : Nat.Prime p) :
   dirBPL x p = expBPL x p := by
 let a : Real := Real.exp (-(1 + x) * Real.log p)
 have ha0 : 0 <= a := Real.exp_pos _ |>.le
 have ha1 : a < 1 := by
   change Real.exp (-(1 + x) * Real.log p) < 1
   rw [Real.exp_lt_one_iff]
   have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
   nlinarith
 have hpow : Real.exp (-2 * (1 + x) * Real.log p) = a ^ 2 := by
   change Real.exp (-2 * (1 + x) * Real.log p) =
     Real.exp (-(1 + x) * Real.log p) ^ 2
   rw [← Real.exp_nat_mul]
   congr 1
   ring
 have ha : Real.exp (-(1 + x) * Real.log p) = a := rfl
 have haC :
     Complex.exp ((-(x : Complex) + -1) * Complex.log (p : Complex)) =
       (a : Complex) := by
   change Complex.exp ((-(x : Complex) + -1) * Complex.log (p : Complex)) =
     (Real.exp (-(1 + x) * Real.log p) : Complex)
   rw [Complex.ofReal_exp, ← Complex.natCast_log]
   congr 1
   push_cast
   ring
 have hpowC :
     Complex.exp
         (-(2 * (1 + (x : Complex)) * Complex.log (p : Complex))) =
       ((a ^ 2 : Real) : Complex) := by
   calc
     Complex.exp
         (-(2 * (1 + (x : Complex)) * Complex.log (p : Complex))) =
         (Real.exp (-2 * (1 + x) * Real.log p) : Complex) := by
       rw [Complex.ofReal_exp, ← Complex.natCast_log]
       congr 1
       push_cast
       ring
     _ = ((a ^ 2 : Real) : Complex) := by rw [hpow]
 rw [dirBPL, expBPL,
   trMTAN, moTQCAN,
   prCEFR p hp x]
 have hlt : p % 3 < 3 := Nat.mod_lt p (by norm_num)
 interval_cases h : p % 3
 · simp [ferER, hp, h]
 · simp only [ferER, hp, h, dite_true, if_pos, Fin.isValue,
     one_mul]
   norm_num
 · simp only [ferER, hp, h, dite_true, Fin.isValue]
   norm_num
   rw [haC, hpowC]
   exact neLOSOA a ha0 ha1
theorem diBELEE
   (x : Real) (hx : 0 < x) :
   (∑' p : Nat.Primes, dirBPL x p) =
     ∑' q : FerES,
       -Complex.log (1 - (ferER x q : Complex)) := by
 have hBaseSummable := suFEBL x hx
 have hProd :
     (∑' q : FerES,
       -Complex.log (1 - (ferER x q : Complex))) =
       ∑' p : Nat, expBPL x p := by
   calc
     (∑' q : FerES,
         -Complex.log (1 - (ferER x q : Complex))) =
         ∑' p : Nat, ∑' j : Fin 2,
           -Complex.log
             (1 - (ferER x (p, j) : Complex)) := by
       simpa using hBaseSummable.tsum_prod
     _ = ∑' p : Nat, expBPL x p := by
       apply tsum_congr
       intro p
       rw [tsum_fintype, Fin.sum_univ_two]
       rfl
 have hSupport :
     Function.support (expBPL x) ⊆
       {p : Nat | Nat.Prime p} := by
   intro p hpSupport
   change expBPL x p ≠ 0 at hpSupport
   by_contra hp
   have hp' : ¬ Nat.Prime p := by simpa using hp
   apply hpSupport
   simp [expBPL, ferER, hp']
 have hSubtype :
     (∑' p : Nat.Primes, expBPL x p) =
       ∑' p : Nat, expBPL x p :=
   tsum_subtype_eq_of_support_subset hSupport
 calc
   (∑' p : Nat.Primes, dirBPL x p) =
       ∑' p : Nat.Primes, expBPL x p := by
     apply tsum_congr
     intro p
     exact diBPLEE x hx p p.prop
   _ = ∑' p : Nat, expBPL x p := hSubtype
   _ = ∑' q : FerES,
       -Complex.log (1 - (ferER x q : Complex)) := hProd.symm
theorem ferBLE
   (x : Real) (hx : 0 < x) :
   ferBL (1 + x) =
     Complex.exp
       (∑' q : FerES,
         -Complex.log (1 - (ferER x q : Complex))) := by
 let s : Complex := 1 + (x : Complex)
 have hs : 1 < s.re := by simp [s, hx]
 have hTrivSum :=
   DirichletCharacter.summable_neg_log_one_sub_mul_prime_cpow
     (1 : DirichletCharacter Complex 3) hs
 have hChiSum :=
   DirichletCharacter.summable_neg_log_one_sub_mul_prime_cpow
     modTQC hs
 have hTrivEuler :=
   DirichletCharacter.LSeries_eulerProduct_exp_log
     (1 : DirichletCharacter Complex 3) hs
 have hChiEuler :=
   DirichletCharacter.LSeries_eulerProduct_exp_log
     modTQC hs
 change LFunction (1 : DirichletCharacter Complex 3) s *
     LFunction modTQC s = _
 rw [DirichletCharacter.LFunction_eq_LSeries
     (1 : DirichletCharacter Complex 3) hs,
   DirichletCharacter.LFunction_eq_LSeries modTQC hs,
   ← hTrivEuler, ← hChiEuler, ← Complex.exp_add,
   ← hTrivSum.tsum_add hChiSum]
 congr 1
 calc
   (∑' p : Nat.Primes, (
       -Complex.log
           (1 - (1 : DirichletCharacter Complex 3) p * p ^ (-s)) +
         -Complex.log
           (1 - modTQC p * p ^ (-s)))) =
       ∑' p : Nat.Primes, dirBPL x p := by
     apply tsum_congr
     intro p
     simp [dirBPL, s]
   _ = ∑' q : FerES,
       -Complex.log (1 - (ferER x q : Complex)) :=
     diBELEE x hx
end
end K3Lean.FermatBaseEuler
end
section

namespace K3Lean.WikipediaFermatHecke
open Asymptotics Complex Filter Set Topology
open K3Lean.ExplicitFermatHecke
open K3Lean.FermatBaseEuler
open K3Lean.HeckeBoundaryToMoment
open K3Lean.HeckeEulerNonvanishing
open scoped Topology
noncomputable section
structure FerHEI (theta : Nat -> Real) where
 powerL : Nat -> Complex -> Complex
 power_euler : forall m : Nat, forall t x : Real, 0 < x ->
   powerL m (1 + x + Complex.I * t) =
     Complex.exp
       (∑' q : FerES,
         -Complex.log
           (1 - (ferER x q : Complex) *
             ferELV theta m t q))
def FerHAC
   {theta : Nat -> Real} (D : FerHEI theta) : Prop :=
 forall m : Nat, ReqHP m ->
   DifferentiableOn Complex (D.powerL m) hecCD
structure FerHT (theta : Nat -> Real)
   extends FerHEI theta where
 power_holomorphic : forall m : Nat, ReqHP m ->
   DifferentiableOn Complex (powerL m) hecCD
namespace FerHEI
def witAC
   {theta : Nat -> Real} (D : FerHEI theta)
   (h : FerHAC D) : FerHT theta :=
 { toFerHEI := D
   power_holomorphic := h }
end FerHEI
namespace FerHT
theorem powEL
   {theta : Nat -> Real} (D : FerHT theta)
   (m : Nat) (s : Complex) (hs : 1 < s.re) :
   D.powerL m s =
     Complex.exp
       (LSeries (feHELC theta m) s) := by
 let x : Real := s.re - 1
 let t : Real := s.im
 have hx : 0 < x := sub_pos.mpr hs
 have hsForm : (1 + (x : Complex) + Complex.I * (t : Complex)) = s := by
   apply Complex.ext
   · simp [x]
   · simp [t]
 rw [← hsForm, D.power_euler m t x hx]
 rw [feELELS theta m t x hx]
def toFHSD
   {theta : Nat -> Real} (D : FerHT theta) :
   FerHSD theta :=
   { baseL := ferBL
     powerL := D.powerL
     base_euler := ferBLE
     power_euler := D.power_euler
     base_simple_pole := feBLSP
     power_holomorphic := D.power_holomorphic
     powEL := D.powEL }
def toEFHD
   {theta : Nat -> Real} (D : FerHT theta) :
   ExpFHD theta :=
 D.toFHSD.toEFHD
theorem toFTHHD
   {theta : Nat -> Real} (D : FerHT theta) :
   FiTHHD theta :=
 D.toEFHD.toFTHHD
end FerHT
end
end K3Lean.WikipediaFermatHecke
end
section

namespace K3Lean.CanonicalFermatEuler
open Complex
open K3Lean.ExplicitFermatHecke
open K3Lean.FermatHasseAngle
open K3Lean.HeckeBoundaryToMoment
open K3Lean.HeckeEulerNonvanishing
open K3Lean.WikipediaFermatHecke
noncomputable section
def expFPL
   (theta : Nat -> Real) (m : Nat) (s : Complex) : Complex :=
 Complex.exp
   (∑' q : FerES,
     -Complex.log
       (1 - (ferER (s.re - 1) q : Complex) *
         ferELV theta m s.im q))
def FerPEC (theta : Nat -> Real) : Prop :=
 forall m : Nat, ReqHP m ->
   exists F : Complex -> Complex,
     DifferentiableOn Complex F hecCD /\
       forall s : Complex, 1 < s.re ->
         F s = expFPL theta m s
private noncomputable def conPL
   {theta : Nat -> Real} (h : FerPEC theta)
   (m : Nat) : Complex -> Complex := by
 classical
 exact if hm : ReqHP m then Classical.choose (h m hm)
   else expFPL theta m
private theorem coPLEE
   {theta : Nat -> Real} (h : FerPEC theta)
   (m : Nat) (s : Complex) (hs : 1 < s.re) :
   conPL h m s = expFPL theta m s := by
 by_cases hm : ReqHP m
 · rw [conPL, dif_pos hm]
   exact (Classical.choose_spec (h m hm)).2 s hs
 · rw [conPL, dif_neg hm]
private theorem conPLD
   {theta : Nat -> Real} (h : FerPEC theta)
   (m : Nat) (hm : ReqHP m) :
   DifferentiableOn Complex (conPL h m) hecCD := by
 rw [conPL, dif_pos hm]
 exact (Classical.choose_spec (h m hm)).1
noncomputable def ideOC
   {theta : Nat -> Real} (h : FerPEC theta) :
   FerHEI theta where
 powerL := conPL h
 power_euler := by
   intro m t x hx
   have hs : 1 < (1 + (x : Complex) + Complex.I * (t : Complex)).re := by
     simpa using hx
   rw [coPLEE h m _ hs]
   simp [expFPL]
theorem anaCOC
   {theta : Nat -> Real} (h : FerPEC theta) :
   FerHAC (ideOC h) := by
 intro m hm
 exact conPLD h m hm
end
end K3Lean.CanonicalFermatEuler
end
section

namespace K3Lean.Eisenstein
open Complex
structure Eis where
 re : ℤ
 im : ℤ
deriving DecidableEq
namespace Eis
lemma ext {α β : Eis} (h1 : α.re = β.re) (h2 : α.im = β.im) : α = β := by
  cases α; cases β; cases h1; cases h2; rfl
instance : Zero Eis := ⟨⟨0, 0⟩⟩
instance : One Eis := ⟨⟨1, 0⟩⟩
instance : Add Eis := ⟨fun α β => ⟨α.re + β.re, α.im + β.im⟩⟩
instance : Neg Eis := ⟨fun α => ⟨-α.re, -α.im⟩⟩
instance : Mul Eis :=
 ⟨fun α β => ⟨α.re * β.re - α.im * β.im,
   α.re * β.im + α.im * β.re - α.im * β.im⟩⟩
@[simp] lemma zero_re : (0 : Eis).re = 0 := rfl
@[simp] lemma zero_im : (0 : Eis).im = 0 := rfl
@[simp] lemma one_re : (1 : Eis).re = 1 := rfl
@[simp] lemma one_im : (1 : Eis).im = 0 := rfl
@[simp] lemma add_re (α β : Eis) : (α + β).re = α.re + β.re := rfl
@[simp] lemma add_im (α β : Eis) : (α + β).im = α.im + β.im := rfl
@[simp] lemma neg_re (α : Eis) : (-α).re = -α.re := rfl
@[simp] lemma neg_im (α : Eis) : (-α).im = -α.im := rfl
@[simp] lemma mul_re (α β : Eis) :
   (α * β).re = α.re * β.re - α.im * β.im := rfl
@[simp] lemma mul_im (α β : Eis) :
   (α * β).im = α.re * β.im + α.im * β.re - α.im * β.im := rfl
instance : CommRing Eis where
 add_assoc := by intros; apply Eis.ext <;> simp <;> ring
 zero_add := by intros; apply Eis.ext <;> simp
 add_zero := by intros; apply Eis.ext <;> simp
 add_comm := by intros; apply Eis.ext <;> simp <;> ring
 neg_add_cancel := by intros; apply Eis.ext <;> simp
 mul_assoc := by intros; apply Eis.ext <;> simp <;> ring
 one_mul := by intros; apply Eis.ext <;> simp
 mul_one := by intros; apply Eis.ext <;> simp
 left_distrib := by intros; apply Eis.ext <;> simp <;> ring
 right_distrib := by intros; apply Eis.ext <;> simp <;> ring
 mul_comm := by intros; apply Eis.ext <;> simp <;> ring
 zero_mul := by intros; apply Eis.ext <;> simp
 mul_zero := by intros; apply Eis.ext <;> simp
 nsmul := nsmulRec
 zsmul := zsmulRec
@[simp] lemma sub_re (α β : Eis) : (α - β).re = α.re - β.re := by
 rw [sub_eq_add_neg, add_re, neg_re]; ring
@[simp] lemma sub_im (α β : Eis) : (α - β).im = α.im - β.im := by
 rw [sub_eq_add_neg, add_im, neg_im]; ring
@[simp] lemma natCR (n : ℕ) : (n : Eis).re = n := by
 induction n with
 | zero => rfl
 | succ n ih => rw [Nat.cast_succ, add_re, ih]; simp
@[simp] lemma natCI (n : ℕ) : (n : Eis).im = 0 := by
 induction n with
 | zero => rfl
 | succ n ih => rw [Nat.cast_succ, add_im, ih]; simp
@[simp] lemma intCast_re (n : ℤ) : (n : Eis).re = n := by
 cases n with
 | ofNat m =>
     simpa using natCR m
 | negSucc m =>
     rw [Int.cast_negSucc, neg_re, natCR, Int.negSucc_eq]
     push_cast
     ring
@[simp] lemma intCI (n : ℤ) : (n : Eis).im = 0 := by
 cases n with
 | ofNat m =>
     simpa using natCI m
 | negSucc m =>
     rw [Int.cast_negSucc, neg_im, natCI]
     simp
lemma three_eis : (3 : Eis) = ⟨3, 0⟩ := by
 have h : (3 : Eis) = ((3 : ℕ) : Eis) := by norm_cast
 rw [h]
 apply Eis.ext
 · rw [natCR]; rfl
 · rw [natCI]
@[simp] lemma three_re : (3 : Eis).re = 3 := by rw [three_eis]
@[simp] lemma three_im : (3 : Eis).im = 0 := by rw [three_eis]
def omega : Eis := ⟨0, 1⟩
@[simp] lemma omega_re : omega.re = 0 := rfl
@[simp] lemma omega_im : omega.im = 1 := rfl
def conj : Eis →+* Eis where
 toFun α := ⟨α.re - α.im, -α.im⟩
 map_one' := by apply Eis.ext <;> simp
 map_mul' α β := by apply Eis.ext <;> simp <;> ring
 map_zero' := by apply Eis.ext <;> simp
 map_add' α β := by apply Eis.ext <;> simp <;> ring
@[simp] lemma conj_re (α : Eis) : (conj α).re = α.re - α.im := rfl
@[simp] lemma conj_im (α : Eis) : (conj α).im = -α.im := rfl
@[simp] lemma conj_conj (α : Eis) : conj (conj α) = α := by apply Eis.ext <;> simp
def norm (α : Eis) : ℤ := α.re * α.re - α.re * α.im + α.im * α.im
lemma norm_def (α : Eis) : norm α = α.re * α.re - α.re * α.im + α.im * α.im := rfl
@[simp] lemma norm_zero : norm 0 = 0 := by simp [norm]
@[simp] lemma norm_one : norm 1 = 1 := by simp [norm]
@[simp] lemma norm_neg (α : Eis) : norm (-α) = norm α := by
 simp only [norm, neg_re, neg_im]; ring
@[simp] lemma norm_conj (α : Eis) : norm (conj α) = norm α := by
 simp only [norm, conj_re, conj_im]; ring
lemma mul_conj (α : Eis) : α * conj α = (norm α : Eis) := by
 apply Eis.ext
 · simp only [mul_re, conj_re, conj_im, intCast_re, norm]; ring
 · simp only [mul_im, conj_re, conj_im, intCI, norm]; ring
lemma norm_mul (α β : Eis) : norm (α * β) = norm α * norm β := by
 simp only [norm, mul_re, mul_im]; ring
lemma fouMN (α : Eis) :
   4 * norm α = (2 * α.re - α.im) ^ 2 + 3 * α.im ^ 2 := by
 simp only [norm]; ring
lemma norm_nonneg (α : Eis) : 0 ≤ norm α := by
 nlinarith [fouMN α, sq_nonneg (2 * α.re - α.im), sq_nonneg α.im]
lemma norm_eq_zero_iff {α : Eis} : norm α = 0 ↔ α = 0 := by
 constructor
 · intro h
   have h4 : (2 * α.re - α.im) ^ 2 + 3 * α.im ^ 2 = 0 := by
     have h' := fouMN α
     omega
   have him : α.im = 0 := by nlinarith [sq_nonneg (2 * α.re - α.im), sq_nonneg α.im]
   have hre : α.re = 0 := by nlinarith [sq_nonneg α.im]
   apply Eis.ext <;> simp [hre, him]
 · rintro rfl; simp
def natNorm (α : Eis) : ℕ := (norm α).toNat
lemma natNC (α : Eis) : (natNorm α : ℤ) = norm α :=
 Int.toNat_of_nonneg (norm_nonneg α)
lemma natNM (α β : Eis) : natNorm (α * β) = natNorm α * natNorm β := by
 have h : (natNorm (α * β) : ℤ) = ((natNorm α * natNorm β : ℕ) : ℤ) := by
   rw [natNC, norm_mul]
   push_cast
   rw [natNC, natNC]
 exact_mod_cast h
@[simp] lemma natNZ : natNorm 0 = 0 := rfl
@[simp] lemma natNO : natNorm 1 = 1 := rfl
@[simp] lemma natNN (α : Eis) : natNorm (-α) = natNorm α := by
 unfold natNorm; rw [norm_neg]
@[simp] lemma natNC2 (α : Eis) : natNorm (conj α) = natNorm α := by
 unfold natNorm; rw [norm_conj]
lemma naNEZI {α : Eis} : natNorm α = 0 ↔ α = 0 := by
 unfold natNorm
 rw [← norm_eq_zero_iff]
 have := norm_nonneg α
 omega
lemma naNPONZ {α : Eis} (h : α ≠ 0) : 0 < natNorm α := by
 rcases Nat.eq_zero_or_pos (natNorm α) with h0 | h1
 · exact absurd (naNEZI.mp h0) h
 · exact h1
noncomputable def omegaC : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
lemma omegaC_re : omegaC.re = -1 / 2 := rfl
lemma omegaC_im : omegaC.im = Real.sqrt 3 / 2 := rfl
lemma sqST : Real.sqrt 3 * Real.sqrt 3 = 3 :=
 Real.mul_self_sqrt (by norm_num)
lemma omegaC_sq : omegaC * omegaC = -1 - omegaC := by
 have h3 := sqST
 apply Complex.ext
 · simp only [Complex.mul_re, omegaC_re, omegaC_im, Complex.sub_re, Complex.neg_re,
     Complex.one_re]
   nlinarith
 · simp only [Complex.mul_im, omegaC_re, omegaC_im, Complex.sub_im, Complex.neg_im,
     Complex.one_im]
   ring
lemma omeCMR (x y u v : ℂ) :
   (x + y * omegaC) * (u + v * omegaC) =
     (x * u - y * v) + (x * v + y * u - y * v) * omegaC := by
 have h := omegaC_sq
 calc (x + y * omegaC) * (u + v * omegaC)
     = x * u + (x * v + y * u) * omegaC + y * v * (omegaC * omegaC) := by ring
   _ = x * u + (x * v + y * u) * omegaC + y * v * (-1 - omegaC) := by rw [h]
   _ = (x * u - y * v) + (x * v + y * u - y * v) * omegaC := by ring
noncomputable def toC : Eis →+* ℂ where
 toFun α := (α.re : ℂ) + (α.im : ℂ) * omegaC
 map_one' := by simp
 map_mul' α β := by
   simp only [mul_re, mul_im]
   push_cast
   rw [omeCMR]
 map_zero' := by simp
 map_add' α β := by
   simp only [add_re, add_im]
   push_cast
   ring
lemma toC_def (α : Eis) : toC α = (α.re : ℂ) + (α.im : ℂ) * omegaC := rfl
@[simp] lemma toC_omega : toC omega = omegaC := by
 simp [toC_def, omega]
lemma toC_re (α : Eis) : (toC α).re = (α.re : ℝ) - (α.im : ℝ) / 2 := by
 simp [toC_def, omegaC_re, omegaC_im]
 ring
lemma toC_im (α : Eis) : (toC α).im = (α.im : ℝ) * (Real.sqrt 3 / 2) := by
 simp [toC_def, omegaC_re, omegaC_im]
lemma sqrTP : (0 : ℝ) < Real.sqrt 3 := by
 have : (0:ℝ) < 3 := by norm_num
 exact Real.sqrt_pos.mpr this
lemma toCI : Function.Injective toC := by
 intro α β h
 have him : (α.im : ℝ) = (β.im : ℝ) := by
   have h1 := congrArg Complex.im h
   rw [toC_im, toC_im] at h1
   have h2 : Real.sqrt 3 / 2 ≠ 0 := by positivity
   exact mul_right_cancel₀ h2 h1
 have hre : (α.re : ℝ) = (β.re : ℝ) := by
   have h1 := congrArg Complex.re h
   rw [toC_re, toC_re, him] at h1
   linarith
 apply Eis.ext
 · exact_mod_cast hre
 · exact_mod_cast him
lemma norSTC (α : Eis) : Complex.normSq (toC α) = (norm α : ℝ) := by
 rw [Complex.normSq_apply, toC_re, toC_im]
 have h3 := sqST
 simp only [norm]
 push_cast
 nlinarith [h3]
lemma norTCS (α : Eis) : ‖toC α‖ ^ 2 = (norm α : ℝ) := by
 rw [← Complex.normSq_eq_norm_sq, norSTC]
lemma norm_toC (α : Eis) : ‖toC α‖ = Real.sqrt (norm α : ℝ) := by
 rw [← norTCS, Real.sqrt_sq (_root_.norm_nonneg (toC α))]
lemma toC_conj (α : Eis) : toC (conj α) = (starRingEnd ℂ) (toC α) := by
 apply Complex.ext
 · rw [Complex.conj_re, toC_re, toC_re]
   simp only [conj_re, conj_im]
   push_cast
   ring
 · rw [Complex.conj_im, toC_im, toC_im]
   simp only [conj_im]
   push_cast
   ring
instance : IsDomain Eis :=
 Function.Injective.isDomain toC toCI
def ediv (α β : Eis) : Eis :=
 let d := norm β
 let x := α * conj β
 ⟨round ((x.re : ℚ) / d), round ((x.im : ℚ) / d)⟩
def emod (α β : Eis) : Eis := α - β * ediv α β
lemma emoNL (α β : Eis) (hβ : β ≠ 0) : natNorm (emod α β) < natNorm β := by
 have hd0 : 0 < norm β := by
   have h1 := naNPONZ hβ
   have h2 := natNC β
   omega
 set d : ℤ := norm β with hd_def
 set x : Eis := α * conj β with hx_def
 set q : Eis := ediv α β with hq_def
 have hq_re : q.re = round ((x.re : ℚ) / (d : ℚ)) := rfl
 have hq_im : q.im = round ((x.im : ℚ) / (d : ℚ)) := rfl
 have hkey : emod α β * conj β = x - q * ((d : ℤ) : Eis) := by
   have hmc : β * conj β = ((d : ℤ) : Eis) := mul_conj β
   calc emod α β * conj β
       = α * conj β - q * (β * conj β) := by rw [emod, hq_def]; ring
     _ = x - q * ((d : ℤ) : Eis) := by rw [hmc, hx_def]
 have hsub_re : (x - q * ((d : ℤ) : Eis)).re = x.re - q.re * d := by
   simp [sub_re, mul_re]
 have hsub_im : (x - q * ((d : ℤ) : Eis)).im = x.im - q.im * d := by
   simp [sub_im, mul_im]
 have hnorm_mul : norm (emod α β) * d = norm (x - q * ((d : ℤ) : Eis)) := by
   have h := norm_mul (emod α β) (conj β)
   rw [hkey, norm_conj] at h
   exact h.symm
 set e1 : ℚ := (x.re : ℚ) / (d : ℚ) - round ((x.re : ℚ) / (d : ℚ)) with he1_def
 set e2 : ℚ := (x.im : ℚ) / (d : ℚ) - round ((x.im : ℚ) / (d : ℚ)) with he2_def
 have habs1 := abs_le.mp (abs_sub_round ((x.re : ℚ) / (d : ℚ)))
 have habs2 := abs_le.mp (abs_sub_round ((x.im : ℚ) / (d : ℚ)))
 have hd0Q : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd0
 have hdne : (d : ℚ) ≠ 0 := hd0Q.ne'
 have hre_q : ((x.re : ℚ) - (q.re : ℚ) * (d : ℚ)) = (d : ℚ) * e1 := by
   rw [he1_def, hq_re]
   field_simp
 have him_q : ((x.im : ℚ) - (q.im : ℚ) * (d : ℚ)) = (d : ℚ) * e2 := by
   rw [he2_def, hq_im]
   field_simp
 have hnorm_sub : ((norm (x - q * ((d : ℤ) : Eis)) : ℤ) : ℚ)
     = (d : ℚ) ^ 2 * (e1 ^ 2 - e1 * e2 + e2 ^ 2) := by
   rw [norm_def, hsub_re, hsub_im]
   push_cast
   rw [hre_q, him_q]
   ring
 have hE : e1 ^ 2 - e1 * e2 + e2 ^ 2 ≤ 3 / 4 := by
   nlinarith [habs1.1, habs1.2, habs2.1, habs2.2]
 have hA : ((norm (x - q * ((d : ℤ) : Eis)) : ℤ) : ℚ) ≤ 3 / 4 * (d : ℚ) ^ 2 := by
   rw [hnorm_sub]
   nlinarith [mul_le_mul_of_nonneg_left hE (sq_nonneg (d : ℚ))]
 have hlt : norm (emod α β) < d := by
   by_contra hge
   rw [not_lt] at hge
   have hgeQ : (d : ℚ) ≤ ((norm (emod α β) : ℤ) : ℚ) := by exact_mod_cast hge
   have hmulQ : ((norm (emod α β) : ℤ) : ℚ) * (d : ℚ)
       = ((norm (x - q * ((d : ℤ) : Eis)) : ℤ) : ℚ) := by exact_mod_cast hnorm_mul
   nlinarith [hgeQ, hd0Q, hmulQ, hA]
 have hc1 := natNC (emod α β)
 have hc2 := natNC β
 omega
instance : EuclideanDomain Eis where
 quotient := ediv
 remainder := emod
 quotient_zero := fun a => by
   apply Eis.ext <;> simp [ediv]
 quotient_mul_add_remainder_eq := fun a b => by
   simp [emod]
 r a b := natNorm a < natNorm b
 r_wellFounded := InvImage.wf natNorm Nat.lt_wfRel.wf
 remainder_lt := fun a b hb => emoNL a b hb
 mul_left_not_lt := by
   intro a b hb
   simp only [not_lt]
   rw [natNM]
   exact Nat.le_mul_of_pos_right _ (naNPONZ hb)
lemma isUINEO {α : Eis} : IsUnit α ↔ natNorm α = 1 := by
 constructor
 · rintro ⟨u, rfl⟩
   have h : natNorm (u : Eis) * natNorm ((u⁻¹ : Eisˣ) : Eis) = 1 := by
     rw [← natNM]
     simp
   exact Nat.dvd_one.mp ⟨natNorm ((u⁻¹ : Eisˣ) : Eis), h.symm⟩
 · intro h
   have hmc : α * conj α = 1 := by
     have hm := mul_conj α
     have hn : norm α = 1 := by
       have hc := natNC α
       omega
     rw [hn] at hm
     simpa using hm
   exact IsUnit.of_mul_eq_one (conj α) hmc
lemma eqOIU {α : Eis} (h : IsUnit α) :
   α = 1 ∨ α = -1 ∨ α = omega ∨ α = -omega ∨
     α = ⟨-1, -1⟩ ∨ α = ⟨1, 1⟩ := by
 have h1 : natNorm α = 1 := isUINEO.mp h
 have hn : norm α = 1 := by
   have hc := natNC α
   omega
 have h4 : (2 * α.re - α.im) ^ 2 + 3 * α.im ^ 2 = 4 := by
   have h44 := fouMN α
   omega
 obtain ⟨a, b⟩ := α
 simp only at h4 ⊢
 have hb : b = -1 ∨ b = 0 ∨ b = 1 := by
   have hb2 : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a - b)]
   have hb3 : -1 ≤ b := by nlinarith
   have hb4 : b ≤ 1 := by nlinarith
   omega
 rcases hb with rfl | rfl | rfl
 ·
   have hsq : (2 * a - (-1)) ^ 2 = 1 := by linarith
   have hz : (2 * a - (-1) - 1) * (2 * a - (-1) + 1) = 0 := by linear_combination hsq
   have ha : a = 0 ∨ a = -1 := by
     rcases mul_eq_zero.mp hz with h' | h'
     · left; omega
     · right; omega
   rcases ha with rfl | rfl
   · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
     decide
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
 ·
   have hsq : (2 * a - 0) ^ 2 = 4 := by linarith
   have hz : (2 * a - 0 - 2) * (2 * a - 0 + 2) = 0 := by linear_combination hsq
   have ha : a = 1 ∨ a = -1 := by
     rcases mul_eq_zero.mp hz with h' | h'
     · left; omega
     · right; omega
   rcases ha with rfl | rfl
   · exact Or.inl (by decide)
   · exact Or.inr (Or.inl (by decide))
 ·
   have hsq : (2 * a - 1) ^ 2 = 1 := by linarith
   have hz : (2 * a - 1 - 1) * (2 * a - 1 + 1) = 0 := by linear_combination hsq
   have ha : a = 1 ∨ a = 0 := by
     rcases mul_eq_zero.mp hz with h' | h'
     · left; omega
     · right; omega
   rcases ha with rfl | rfl
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))
   · exact Or.inr (Or.inr (Or.inl (by decide)))
def Primary (α : Eis) : Prop := (3 : ℤ) ∣ α.re - 1 ∧ (3 : ℤ) ∣ α.im
instance (α : Eis) : Decidable (Primary α) := by unfold Primary; infer_instance
lemma priI (α : Eis) : Primary α ↔ ∃ β : Eis, α = 1 + 3 * β := by
 constructor
 · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
   refine ⟨⟨x, y⟩, ?_⟩
   apply Eis.ext
   · simp only [add_re, one_re, mul_re, three_re, three_im]
     omega
   · simp only [add_im, one_im, mul_im, three_re, three_im]
     omega
 · rintro ⟨β, rfl⟩
   constructor
   · refine ⟨β.re, ?_⟩
     simp only [add_re, one_re, mul_re, three_re, three_im]
     ring
   · refine ⟨β.im, ?_⟩
     simp only [add_im, one_im, mul_im, three_re, three_im]
     ring
lemma Primary.mul {α β : Eis} (hα : Primary α) (hβ : Primary β) :
   Primary (α * β) := by
 rw [priI] at hα hβ ⊢
 obtain ⟨a, rfl⟩ := hα
 obtain ⟨b, rfl⟩ := hβ
 exact ⟨a + b + 3 * (a * b), by ring⟩
lemma Primary.conj {α : Eis} (hα : Primary α) : Primary (Eis.conj α) := by
 obtain ⟨h1, h2⟩ := hα
 constructor
 · simp only [conj_re]
   omega
 · simp only [conj_im]
   omega
@[simp] lemma priO : Primary 1 := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
lemma Primary.pow {α : Eis} (hα : Primary α) (k : ℕ) : Primary (α ^ k) := by
 induction k with
 | zero => simpa using priO
 | succ k ih => rw [pow_succ]; exact ih.mul hα
lemma Primary.ne_zero {α : Eis} (hα : Primary α) : α ≠ 0 := by
 rintro rfl
 obtain ⟨h1, _⟩ := hα
 rw [zero_re] at h1
 omega
lemma Primary.norm_mod_three {α : Eis} (hα : Primary α) :
   (natNorm α) % 3 = 1 := by
 obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hα
 have hre : α.re = 3 * x + 1 := by omega
 have him : α.im = 3 * y := hy
 have : norm α = 3 * (3 * x * x + 2 * x - 3 * x * y - y + 3 * y * y) + 1 := by
   simp only [norm, hre, him]
   ring
 have hc := natNC α
 omega
lemma thDNOBR {α : Eis}
   (h : (α.re % 3 = 0 ∧ α.im % 3 = 0) ∨ (α.re % 3 = 1 ∧ α.im % 3 = 2) ∨
     (α.re % 3 = 2 ∧ α.im % 3 = 1)) : (3 : ℤ) ∣ norm α := by
 rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
 · obtain ⟨x, hx⟩ : ∃ x, α.re = 3 * x := ⟨α.re / 3, by omega⟩
   obtain ⟨y, hy⟩ : ∃ y, α.im = 3 * y := ⟨α.im / 3, by omega⟩
   exact ⟨3 * (x * x - x * y + y * y), by rw [norm_def, hx, hy]; ring⟩
 · obtain ⟨x, hx⟩ : ∃ x, α.re = 3 * x + 1 := ⟨α.re / 3, by omega⟩
   obtain ⟨y, hy⟩ : ∃ y, α.im = 3 * y + 2 := ⟨α.im / 3, by omega⟩
   exact ⟨3 * x * x - 3 * x * y + 3 * y * y + 3 * y + 1,
     by rw [norm_def, hx, hy]; ring⟩
 · obtain ⟨x, hx⟩ : ∃ x, α.re = 3 * x + 2 := ⟨α.re / 3, by omega⟩
   obtain ⟨y, hy⟩ : ∃ y, α.im = 3 * y + 1 := ⟨α.im / 3, by omega⟩
   exact ⟨3 * x * x + 3 * x - 3 * x * y + 3 * y * y + 1,
     by rw [norm_def, hx, hy]; ring⟩
lemma isUO : IsUnit omega :=
 IsUnit.of_mul_eq_one ⟨-1, -1⟩ (by decide)
lemma isUNO : IsUnit (-omega) :=
 IsUnit.of_mul_eq_one ⟨1, 1⟩ (by decide)
lemma isUOS : IsUnit (⟨-1, -1⟩ : Eis) :=
 IsUnit.of_mul_eq_one omega (by decide)
lemma isUNOS : IsUnit (⟨1, 1⟩ : Eis) :=
 IsUnit.of_mul_eq_one (-omega) (by decide)
theorem Primary.eq_of_associated {α β : Eis} (hα : Primary α) (hβ : Primary β)
   (h : Associated α β) : α = β := by
 obtain ⟨u, hu⟩ := h
 have hun := eqOIU u.isUnit
 obtain ⟨ha1, ha2⟩ := hα
 rcases hun with h5 | h5 | h5 | h5 | h5 | h5 <;> rw [h5] at hu <;> subst hu
 · exact (mul_one α).symm
 · exfalso
   obtain ⟨hb1, hb2⟩ := hβ
   simp at hb1 hb2
   omega
 · exfalso
   obtain ⟨hb1, hb2⟩ := hβ
   simp [omega] at hb1 hb2
   omega
 · exfalso
   obtain ⟨hb1, hb2⟩ := hβ
   simp [omega] at hb1 hb2
   omega
 · exfalso
   obtain ⟨hb1, hb2⟩ := hβ
   simp at hb1 hb2
   omega
 · exfalso
   obtain ⟨hb1, hb2⟩ := hβ
   simp at hb1 hb2
   omega
theorem exiUPA {α : Eis} (h : ¬ (3 ∣ natNorm α)) :
   ∃! β : Eis, Associated α β ∧ Primary β := by
 have hZ : ¬ ((3 : ℤ) ∣ norm α) := by
   intro hd
   apply h
   have hc := natNC α
   have : (3 : ℤ) ∣ (natNorm α : ℤ) := by rw [hc]; exact hd
   exact_mod_cast this
 have build : ∀ u : Eis, IsUnit u → Primary (α * u) →
     ∃! β : Eis, Associated α β ∧ Primary β := by
   intro u hu hp
   refine ⟨α * u, ⟨⟨hu.unit, by rw [IsUnit.unit_spec]⟩, hp⟩, ?_⟩
   rintro γ ⟨hg1, hg2⟩
   exact hg2.eq_of_associated hp
     (hg1.symm.trans ⟨hu.unit, by rw [IsUnit.unit_spec]⟩)
 have hre : α.re % 3 = 0 ∨ α.re % 3 = 1 ∨ α.re % 3 = 2 := by omega
 have him : α.im % 3 = 0 ∨ α.im % 3 = 1 ∨ α.im % 3 = 2 := by omega
 rcases hre with h1 | h1 | h1 <;> rcases him with h2 | h2 | h2
 · exact absurd (thDNOBR (Or.inl ⟨h1, h2⟩)) hZ
 ·
   refine build ⟨-1, -1⟩ isUOS ⟨?_, ?_⟩ <;> simp <;> omega
 ·
   refine build ⟨1, 1⟩ isUNOS ⟨?_, ?_⟩ <;> simp <;> omega
 ·
   refine build 1 isUnit_one ⟨?_, ?_⟩ <;> simp <;> omega
 ·
   refine build (-omega) isUNO ⟨?_, ?_⟩ <;> simp [omega] <;> omega
 · exact absurd (thDNOBR (Or.inr (Or.inl ⟨h1, h2⟩))) hZ
 ·
   refine build (-1) isUnit_one.neg ⟨?_, ?_⟩ <;> simp <;> omega
 · exact absurd (thDNOBR (Or.inr (Or.inr ⟨h1, h2⟩))) hZ
 ·
   refine build omega isUO ⟨?_, ?_⟩ <;> simp [omega] <;> omega
lemma prONNP {α : Eis} (h : (natNorm α).Prime) : Prime α := by
 rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
 constructor
 · intro hu
   rw [isUINEO] at hu
   rw [hu] at h
   exact Nat.not_prime_one h
 · intro b c hbc
   have hn : natNorm b * natNorm c = natNorm α := by rw [hbc, natNM]
   rcases h.eq_one_or_self_of_dvd (natNorm b) ⟨natNorm c, hn.symm⟩ with h1 | h1
   · left
     exact isUINEO.mpr h1
   · right
     apply isUINEO.mpr
     have hb0 : 0 < natNorm b := by
       rcases Nat.eq_zero_or_pos (natNorm b) with h0 | h0
       · rw [h0, zero_mul] at hn
         rw [← hn] at h
         exact absurd h Nat.not_prime_zero
       · exact h0
     have : natNorm b * natNorm c = natNorm b * 1 := by
       rw [hn, h1, mul_one]
     exact Nat.eq_of_mul_eq_mul_left hb0 this
lemma sqMT (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
 obtain ⟨q, r, hr, rfl⟩ : ∃ q r, (r = 0 ∨ r = 1 ∨ r = 2) ∧ n = 3 * q + r :=
   ⟨n / 3, n % 3, by omega, by omega⟩
 rcases hr with rfl | rfl | rfl
 · left
   have h : ((3*q+0:ℤ))^2 = 3 * (3*q*q) + 0 := by ring
   omega
 · right
   have h : ((3*q+1:ℤ))^2 = 3 * (3*q*q+2*q) + 1 := by ring
   omega
 · right
   have h : ((3*q+2:ℤ))^2 = 3 * (3*q*q+4*q+1) + 1 := by ring
   omega
lemma naNMTNT (α : Eis) : natNorm α % 3 ≠ 2 := by
 have h4 := fouMN α
 have hc := natNC α
 have h1 := sqMT (2 * α.re - α.im)
 have h2 := sqMT α.im
 omega
lemma natNNC (n : ℕ) : natNorm (n : Eis) = n * n := by
 have h : norm (n : Eis) = (n : ℤ) * (n : ℤ) := by
   have hre : ((n : ℕ) : Eis).re = (n : ℤ) := by
     have := intCast_re (n : ℤ)
     exact_mod_cast this
   have him : ((n : ℕ) : Eis).im = 0 := by
     have := intCI (n : ℤ)
     exact_mod_cast this
   rw [norm_def, hre, him]
   ring
 unfold natNorm
 rw [h]
 exact_mod_cast Int.toNat_natCast (n * n)
lemma prICOMT {q : ℕ} (hq : q.Prime) (hq2 : q % 3 = 2) :
   Prime (q : Eis) := by
 rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
 constructor
 · rw [isUINEO, natNNC]
   have := hq.two_le
   nlinarith
 · intro b c hbc
   have hn : natNorm b * natNorm c = q * q := by
     rw [← natNNC, hbc, natNM]
   have hdvd : natNorm b ∣ q ^ 2 := by
     rw [pow_two]
     exact ⟨natNorm c, hn.symm⟩
   obtain ⟨i, hi, hbi⟩ := (Nat.dvd_prime_pow hq).mp hdvd
   interval_cases i
   · left
     exact isUINEO.mpr (by simpa using hbi)
   · exfalso
     have hne := naNMTNT b
     rw [hbi, pow_one] at hne
     omega
   · right
     apply isUINEO.mpr
     have hq0 : 0 < q * q := by
       have := hq.two_le
       positivity
     have heq : q * q * natNorm c = q * q * 1 := by
       rw [mul_one]
       have h2 : natNorm b * natNorm c = q * q := hn
       rw [hbi] at h2
       calc q * q * natNorm c = q ^ 2 * natNorm c := by ring
         _ = q * q := h2
     exact Nat.eq_of_mul_eq_mul_left hq0 heq
noncomputable def priON (n : ℕ) : Finset Eis :=
 ((Finset.Icc (-(2 * (n : ℤ))) (2 * n)) ×ˢ (Finset.Icc (-(2 * (n : ℤ))) (2 * n))).image
     (fun ab => (⟨ab.1, ab.2⟩ : Eis))
   |>.filter (fun α => natNorm α = n ∧ Primary α)
lemma coBONNL {α : Eis} {n : ℕ} (h : natNorm α ≤ n) :
   α.re ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * n) ∧
     α.im ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * n) := by
 have h4 := fouMN α
 have hc := natNC α
 have hre : (2 * α.re - α.im) ^ 2 ≤ 4 * n := by
   nlinarith [sq_nonneg α.im, norm_nonneg α]
 have him : 3 * α.im ^ 2 ≤ 4 * n := by
   nlinarith [sq_nonneg (2 * α.re - α.im), norm_nonneg α]
 constructor <;> simp only [Finset.mem_Icc] <;> constructor <;> nlinarith [sq_nonneg α.re,
   sq_nonneg α.im, sq_nonneg (α.re + α.im), sq_nonneg (α.re - α.im),
   sq_nonneg (2 * α.re - α.im), sq_nonneg (α.re - 2 * n), sq_nonneg (α.re + 2 * n),
   sq_nonneg (α.im - 2 * n), sq_nonneg (α.im + 2 * n)]
lemma memPON {n : ℕ} {α : Eis} :
   α ∈ priON n ↔ natNorm α = n ∧ Primary α := by
 unfold priON
 rw [Finset.mem_filter]
 constructor
 · rintro ⟨-, h⟩; exact h
 · rintro ⟨hn, hp⟩
   refine ⟨?_, hn, hp⟩
   rw [Finset.mem_image]
   obtain ⟨h1, h2⟩ := coBONNL hn.le
   exact ⟨(α.re, α.im), Finset.mem_product.mpr ⟨h1, h2⟩, by apply Eis.ext <;> rfl⟩
@[simp] lemma priONZ : priON 0 = ∅ := by
 ext α
 simp only [memPON, Finset.notMem_empty, iff_false, not_and]
 intro h
 exact fun hp => hp.ne_zero (naNEZI.mp h)
@[simp] lemma priONO : priON 1 = {1} := by
 ext α
 simp only [memPON, Finset.mem_singleton]
 constructor
 · rintro ⟨hn, hp⟩
   have hu := eqOIU (isUINEO.mpr hn)
   obtain ⟨hp1, hp2⟩ := hp
   rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
   · rfl
   all_goals (simp at hp1 hp2 ⊢) <;> omega
 · rintro rfl
   exact ⟨natNO, priO⟩
lemma prONTP {k : ℕ} (hk : k ≠ 0) :
   priON (3 ^ k) = ∅ := by
 ext α
 simp only [memPON, Finset.notMem_empty, iff_false, not_and]
 intro hn hp
 have h1 := hp.norm_mod_three
 rw [hn] at h1
 have : 3 ^ k % 3 = 0 := by
   have : (3:ℕ) ∣ 3 ^ k := dvd_pow_self 3 hk
   omega
 omega
lemma natNP (α : Eis) (n : ℕ) : natNorm (α ^ n) = natNorm α ^ n := by
 induction n with
 | zero => simp
 | succ n ih => rw [pow_succ, natNM, ih, pow_succ]
lemma naNEOA {α β : Eis} (h : Associated α β) :
   natNorm α = natNorm β := by
 obtain ⟨u, hu⟩ := h
 have hu1 : natNorm (u : Eis) = 1 := isUINEO.mp u.isUnit
 rw [← hu, natNM, hu1, mul_one]
lemma natND {α β : Eis} (h : α ∣ β) : natNorm α ∣ natNorm β := by
 obtain ⟨γ, rfl⟩ := h
 exact ⟨natNorm γ, natNM α γ⟩
lemma Primary.eq_one_of_isUnit {α : Eis} (hα : Primary α) (h : IsUnit α) :
   α = 1 := by
 have hu := eqOIU h
 obtain ⟨hp1, hp2⟩ := hα
 rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
 · rfl
 all_goals (exfalso; simp at hp1 hp2; try omega)
lemma conj_natCast (n : ℕ) : conj (n : Eis) = (n : Eis) := by
 apply Eis.ext <;> simp
lemma mulCNC {π : Eis} : π * conj π = ((natNorm π : ℕ) : Eis) := by
 have h := mul_conj π
 have h2 : ((natNorm π : ℤ) : Eis) = ((natNorm π : ℕ) : Eis) := by push_cast; rfl
 rw [← natNC π] at h
 rw [h, h2]
private lemma priSR {p : ℕ} (hp : p.Prime) {π : Eis}
   (hπ : Primary π) (hnorm : natNorm π = p) :
   ∀ k α, Primary α → natNorm α = p ^ k →
     ∃ j ≤ k, α = π ^ j * conj π ^ (k - j) := by
 have hp3 : p % 3 = 1 := by
   have h := hπ.norm_mod_three
   rwa [hnorm] at h
 intro k
 induction k with
 | zero =>
   intro α hα hn
   refine ⟨0, le_refl 0, ?_⟩
   have h1 : α = 1 :=
     hα.eq_one_of_isUnit (isUINEO.mpr (by simpa using hn))
   simp [h1]
 | succ k ih =>
   intro α hα hn
   have hπprime : Prime π := prONNP (by rw [hnorm]; exact hp)
   have hdvd : π ∣ α ∨ conj π ∣ α := by
     have h1 : π * conj π = ((p : ℕ) : Eis) := by
       rw [mulCNC, hnorm]
     have h2 : α * conj α = ((p : ℕ) : Eis) ^ (k + 1) := by
       rw [mulCNC, hn]
       push_cast
       rfl
     have h3 : π ∣ α * conj α := by
       rw [h2, ← h1]
       exact dvd_pow (dvd_mul_right π (conj π)) (Nat.succ_ne_zero k)
     rcases hπprime.dvd_or_dvd h3 with h | h
     · exact Or.inl h
     · right
       obtain ⟨δ, hδ⟩ := h
       exact ⟨conj δ, by rw [← conj_conj α, hδ, map_mul]⟩
   have step : ∀ lam : Eis, Primary lam → natNorm lam = p → lam ∣ α →
       ∃ β, Primary β ∧ natNorm β = p ^ k ∧ α = lam * β := by
     intro lam hlamP hlamN hlamD
     obtain ⟨γ, hγ⟩ := hlamD
     have h1 : natNorm lam * natNorm γ = p ^ (k + 1) := by
       rw [← natNM, ← hγ, hn]
     rw [hlamN] at h1
     have hγnorm : natNorm γ = p ^ k := by
       have hp0 : 0 < p := hp.pos
       have h2 : p * natNorm γ = p * p ^ k := by
         rw [h1, pow_succ']
       exact Nat.eq_of_mul_eq_mul_left hp0 h2
     have h3γ : ¬ (3 ∣ natNorm γ) := by
       rw [hγnorm]
       have hmod : p ^ k % 3 = 1 := by
         rw [Nat.pow_mod, hp3, one_pow]
         decide
       omega
     obtain ⟨β, ⟨hassoc, hβP⟩, -⟩ := exiUPA h3γ
     refine ⟨β, hβP, by rw [← naNEOA hassoc, hγnorm], ?_⟩
     have h5 : Associated α (lam * β) := by
       rw [hγ]
       exact Associated.mul_left lam hassoc
     exact hα.eq_of_associated (hlamP.mul hβP) h5
   rcases hdvd with h | h
   · obtain ⟨β, hβP, hβn, rfl⟩ := step π hπ hnorm h
     obtain ⟨j, hj, rfl⟩ := ih β hβP hβn
     refine ⟨j + 1, by omega, ?_⟩
     rw [show k + 1 - (j + 1) = k - j from by omega, pow_succ]
     ring
   · obtain ⟨β, hβP, hβn, rfl⟩ := step (conj π) hπ.conj (by rw [natNC2, hnorm]) h
     obtain ⟨j, hj, rfl⟩ := ih β hβP hβn
     refine ⟨j, by omega, ?_⟩
     rw [show k + 1 - j = (k - j) + 1 from by omega, pow_succ]
     ring
theorem prONPPS {p : ℕ} (hp : p.Prime) {π : Eis}
   (hπ : Primary π) (hnorm : natNorm π = p)
   (hns : ¬ Associated π (conj π)) (k : ℕ) :
   priON (p ^ k) =
     (Finset.range (k + 1)).image (fun j => π ^ j * conj π ^ (k - j)) := by
 ext α
 simp only [memPON, Finset.mem_image, Finset.mem_range]
 constructor
 · rintro ⟨hn, hα⟩
   obtain ⟨j, hj, rfl⟩ := priSR hp hπ hnorm k α hα hn
   exact ⟨j, by omega, rfl⟩
 · rintro ⟨j, hj, rfl⟩
   constructor
   · rw [natNM, natNP, natNP, natNC2, hnorm, ← pow_add]
     congr 1
     omega
   · exact (hπ.pow j).mul (hπ.conj.pow (k - j))
theorem priPSI {p : ℕ} (hp : p.Prime) {π : Eis}
   (hπ : Primary π) (hnorm : natNorm π = p)
   (hns : ¬ Associated π (conj π)) (k : ℕ) :
   ∀ j₁ ∈ Finset.range (k + 1), ∀ j₂ ∈ Finset.range (k + 1),
     π ^ j₁ * conj π ^ (k - j₁) = π ^ j₂ * conj π ^ (k - j₂) → j₁ = j₂ := by
 have hπprime : Prime π := prONNP (by rw [hnorm]; exact hp)
 have hcprime : Prime (conj π) :=
   prONNP (by rw [natNC2, hnorm]; exact hp)
 have key : ∀ j₁ j₂, j₁ < j₂ → j₂ ≤ k →
     π ^ j₁ * conj π ^ (k - j₁) = π ^ j₂ * conj π ^ (k - j₂) → False := by
   intro j₁ j₂ hlt hle heq
   set m := j₂ - j₁ with hm
   have hπ0 : π ^ j₁ ≠ 0 := pow_ne_zero _ hπ.ne_zero
   have hc0 : conj π ^ (k - j₂) ≠ 0 := pow_ne_zero _ hπ.conj.ne_zero
   have h1 : π ^ j₁ * (conj π ^ m * conj π ^ (k - j₂)) =
       π ^ j₁ * (π ^ m * conj π ^ (k - j₂)) := by
     calc π ^ j₁ * (conj π ^ m * conj π ^ (k - j₂))
         = π ^ j₁ * conj π ^ (k - j₁) := by
           rw [← pow_add, show m + (k - j₂) = k - j₁ from by omega]
       _ = π ^ j₂ * conj π ^ (k - j₂) := heq
       _ = π ^ j₁ * (π ^ m * conj π ^ (k - j₂)) := by
           rw [← mul_assoc, ← pow_add, show j₁ + m = j₂ from by omega]
   have h2 : conj π ^ m * conj π ^ (k - j₂) = π ^ m * conj π ^ (k - j₂) :=
     mul_left_cancel₀ hπ0 h1
   have h3 : conj π ^ m = π ^ m := mul_right_cancel₀ hc0 h2
   have h4 : π ∣ conj π ^ m := by
     rw [h3]
     exact dvd_pow_self π (by omega)
   have h5 : π ∣ conj π := hπprime.dvd_of_dvd_pow h4
   exact hns (hπprime.associated_of_dvd hcprime h5)
 intro j₁ hj₁ j₂ hj₂ heq
 simp only [Finset.mem_range] at hj₁ hj₂
 rcases lt_trichotomy j₁ j₂ with h | h | h
 · exact absurd (key j₁ j₂ h (by omega) heq) not_false
 · exact h
 · exact absurd (key j₂ j₁ h (by omega) heq.symm) not_false
lemma thDPSOP {q : ℤ} (hq : q % 3 = 2) (j : ℕ) :
   (3 : ℤ) ∣ q ^ j - (-1) ^ j := by
 induction j with
 | zero => simp
 | succ j ih =>
   obtain ⟨c, hc⟩ := ih
   obtain ⟨t, ht⟩ : ∃ t, q = 3 * t + 2 := ⟨q / 3, by omega⟩
   refine ⟨q * c + t * (-1) ^ j + (-1) ^ j, ?_⟩
   rw [pow_succ, pow_succ]
   linear_combination q * hc + (-1 : ℤ) ^ j * ht
private lemma priIR {q : ℕ} (hq : q.Prime) (hq2 : q % 3 = 2) :
   ∀ e, ∀ α, Primary α → natNorm α = q ^ e →
     2 ∣ e ∧ α = (-1) ^ (e / 2) * (q : Eis) ^ (e / 2) := by
 intro e
 induction e using Nat.strong_induction_on with
 | _ e ih =>
   intro α hα hn
   match e with
   | 0 =>
     refine ⟨⟨0, rfl⟩, ?_⟩
     have h1 : α = 1 :=
       hα.eq_one_of_isUnit (isUINEO.mpr (by simpa using hn))
     simp [h1]
   | 1 =>
     exfalso
     have hne := naNMTNT α
     rw [hn, pow_one] at hne
     omega
   | (e + 2) =>
     have hqprime : Prime ((q : ℕ) : Eis) := prICOMT hq hq2
     have hqdvd : ((q : ℕ) : Eis) ∣ α := by
       have h2 : α * conj α = ((q : ℕ) : Eis) ^ (e + 2) := by
         rw [mulCNC, hn]
         push_cast
         rfl
       have h3 : ((q : ℕ) : Eis) ∣ α * conj α := by
         rw [h2]
         exact dvd_pow_self _ (by omega)
       rcases hqprime.dvd_or_dvd h3 with h | h
       · exact h
       · obtain ⟨δ, hδ⟩ := h
         exact ⟨conj δ, by rw [← conj_conj α, hδ, map_mul, conj_natCast]⟩
     obtain ⟨γ, hγ⟩ := hqdvd
     have hγnorm : natNorm γ = q ^ e := by
       have h1 : (q * q) * natNorm γ = q ^ (e + 2) := by
         rw [← natNNC, ← natNM, ← hγ, hn]
       have hq0 : 0 < q * q := by
         have := hq.two_le
         positivity
       have h2 : (q * q) * natNorm γ = (q * q) * q ^ e := by
         rw [h1]
         ring
       exact Nat.eq_of_mul_eq_mul_left hq0 h2
     have hq2' : (q : ℤ) % 3 = 2 := by exact_mod_cast hq2
     obtain ⟨t, ht⟩ : ∃ t, (q : ℤ) = 3 * t + 2 := ⟨(q : ℤ) / 3, by omega⟩
     have hre : α.re = (q : ℤ) * γ.re := by
       rw [hγ]
       simp
     have him : α.im = (q : ℤ) * γ.im := by
       rw [hγ]
       simp
     obtain ⟨hα1, hα2⟩ := hα
     have hγP : Primary (-γ) := by
       constructor
       · obtain ⟨c1, hc1⟩ := hα1
         rw [hre, ht] at hc1
         refine ⟨-(t * γ.re + γ.re - c1), ?_⟩
         simp only [neg_re]
         linear_combination hc1
       · obtain ⟨c2, hc2⟩ := hα2
         rw [him, ht] at hc2
         refine ⟨-(t * γ.im + γ.im - c2), ?_⟩
         simp only [neg_im]
         linear_combination hc2
     have hγn : natNorm (-γ) = q ^ e := by rw [natNN, hγnorm]
     obtain ⟨⟨j, hj⟩, hrep⟩ := ih e (by omega) (-γ) hγP hγn
     refine ⟨⟨j + 1, by omega⟩, ?_⟩
     have hediv : (e + 2) / 2 = j + 1 := by omega
     have hediv' : e / 2 = j := by omega
     rw [hediv]
     rw [hediv'] at hrep
     have hγeq : γ = -((-1) ^ j * (q : Eis) ^ j) := by
       rw [← hrep]
       ring
     rw [hγ, hγeq]
     ring
theorem prONPPI {q : ℕ} (hq : q.Prime) (hq2 : q % 3 = 2)
   (e : ℕ) :
   priON (q ^ e) =
     if 2 ∣ e then {((-1) ^ (e / 2) * (q : Eis) ^ (e / 2))} else ∅ := by
 have hq2' : (q : ℤ) % 3 = 2 := by exact_mod_cast hq2
 ext α
 split_ifs with h2
 · obtain ⟨j, rfl⟩ := h2
   have hjdiv : 2 * j / 2 = j := by omega
   simp only [memPON, Finset.mem_singleton]
   constructor
   · rintro ⟨hn, hα⟩
     have h := (priIR hq hq2 (2 * j) α hα hn).2
     rw [hjdiv] at h
     rw [hjdiv]
     exact h
   · rintro rfl
     rw [hjdiv]
     constructor
     · rw [natNM, natNP, natNP, natNNC]
       have h1 : natNorm (-1 : Eis) = 1 := by
         rw [natNN, natNO]
       rw [h1, one_pow, one_mul, show q * q = q ^ 2 from by ring, ← pow_mul]
     · have hcast : ((-1 : Eis) ^ j * (q : Eis) ^ j) =
           ((((-1) ^ j * (q : ℤ) ^ j) : ℤ) : Eis) := by
         push_cast
         rfl
       rw [hcast]
       constructor
       · simp only [intCast_re]
         obtain ⟨c, hc⟩ := thDPSOP hq2' j
         refine ⟨(-1) ^ j * c, ?_⟩
         have hsq : ((-1 : ℤ)) ^ j * (-1 : ℤ) ^ j = 1 := by
           rw [← pow_add]
           exact Even.neg_one_pow ⟨j, by ring⟩
         linear_combination ((-1 : ℤ) ^ j) * hc + hsq
       · simp only [intCI]
         exact dvd_zero 3
 · simp only [memPON, Finset.notMem_empty, iff_false, not_and]
   intro hn hα
   exact absurd (priIR hq hq2 e α hα hn).1 h2
private lemma priDRR {q : ℕ} {α γ : Eis}
   (hγ : α = (q : Eis) * γ) (hα : Primary α) (r : ℤ) (hr : (q : ℤ) % 3 = r) :
   ((3 : ℤ) ∣ r * γ.re - 1) ∧ ((3 : ℤ) ∣ r * γ.im) := by
 obtain ⟨ha1, ha2⟩ := hα
 have hre : α.re = (q : ℤ) * γ.re := by rw [hγ]; simp
 have him : α.im = (q : ℤ) * γ.im := by rw [hγ]; simp
 obtain ⟨t, ht⟩ : ∃ t, (q : ℤ) = 3 * t + r := ⟨(q : ℤ) / 3, by omega⟩
 constructor
 · obtain ⟨c, hc⟩ := ha1
   rw [hre, ht] at hc
   refine ⟨c - t * γ.re, ?_⟩
   linear_combination hc
 · obtain ⟨c, hc⟩ := ha2
   rw [him, ht] at hc
   refine ⟨c - t * γ.im, ?_⟩
   linear_combination hc
private lemma primary_coprime_split :
   ∀ m : ℕ, ∀ {n : ℕ}, Nat.Coprime m n → ∀ α, Primary α → natNorm α = m * n →
     ∃ β γ, Primary β ∧ natNorm β = m ∧ Primary γ ∧ natNorm γ = n ∧ α = β * γ := by
 intro m
 induction m using Nat.strong_induction_on with
 | _ m ih =>
   intro n hmn α hα hN
   rcases eq_or_ne m 1 with rfl | hm1
   · exact ⟨1, α, priO, natNO, hα, by simpa using hN, (one_mul α).symm⟩
   have hm0 : m ≠ 0 := by
     rintro rfl
     rw [zero_mul] at hN
     exact hα.ne_zero (naNEZI.mp hN)
   obtain ⟨q, hq_def⟩ : ∃ q, m.minFac = q := ⟨m.minFac, rfl⟩
   have hqprime : q.Prime := hq_def ▸ Nat.minFac_prime hm1
   have hqm : q ∣ m := hq_def ▸ Nat.minFac_dvd m
   have hq2 : 2 ≤ q := hqprime.two_le
   have h3N : natNorm α % 3 = 1 := hα.norm_mod_three
   have hq3 : q ≠ 3 := by
     rintro rfl
     obtain ⟨m', hm'⟩ := hqm
     have h3 : (3 : ℕ) ∣ natNorm α := by
       rw [hN, hm']
       exact ⟨m' * n, by ring⟩
     omega
   have hqmod : q % 3 = 1 ∨ q % 3 = 2 := by
     have h0 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
     rcases h0 with h0 | h0 | h0
     · exfalso
       have hdvd : (3 : ℕ) ∣ q := by omega
       rcases hqprime.eq_one_or_self_of_dvd 3 hdvd with h' | h'
       · norm_num at h'
       · exact hq3 h'.symm
     · exact Or.inl h0
     · exact Or.inr h0
   have hcqn : Nat.Coprime q n := Nat.Coprime.coprime_dvd_left hqm hmn
   have main : (∃ lam : Eis, Primary lam ∧ natNorm lam = q ∧ lam ∣ α) ∨
       (((q : ℕ) : Eis) ∣ α) := by
     have hqdvdN : q ∣ natNorm α := by
       rw [hN]
       exact Dvd.dvd.mul_right hqm n
     have hqEdvd : ((q : ℕ) : Eis) ∣ α * conj α := by
       rw [mulCNC]
       obtain ⟨c, hc⟩ := hqdvdN
       exact ⟨(c : Eis), by rw [hc]; push_cast; ring⟩
     set g := EuclideanDomain.gcd α ((q : ℕ) : Eis) with hg_def
     have hgα : g ∣ α := EuclideanDomain.gcd_dvd_left _ _
     have hgq : g ∣ ((q : ℕ) : Eis) := EuclideanDomain.gcd_dvd_right _ _
     have hgunit : ¬ IsUnit g := by
       intro hu
       have hcop : IsCoprime α ((q : ℕ) : Eis) :=
         EuclideanDomain.gcd_isUnit_iff.mp hu
       have h1 : ((q : ℕ) : Eis) ∣ conj α :=
         hcop.symm.dvd_of_dvd_mul_left hqEdvd
       have h2 : ((q : ℕ) : Eis) ∣ α := by
         obtain ⟨δ, hδ⟩ := h1
         exact ⟨conj δ, by rw [← conj_conj α, hδ, map_mul, conj_natCast]⟩
       have h3 : ((q : ℕ) : Eis) ∣ g := EuclideanDomain.dvd_gcd h2 dvd_rfl
       have h4 : IsUnit ((q : ℕ) : Eis) := isUnit_of_dvd_unit h3 hu
       rw [isUINEO, natNNC] at h4
       nlinarith
     have hgN : natNorm g ∣ q ^ 2 := by
       have hh := natND hgq
       rwa [natNNC, ← pow_two] at hh
     obtain ⟨i, hi2, hgNi⟩ := (Nat.dvd_prime_pow hqprime).mp hgN
     interval_cases i
     · exact absurd (isUINEO.mpr (by simpa using hgNi)) hgunit
     · left
       have h3g : ¬ (3 ∣ natNorm g) := by
         rw [hgNi, pow_one]
         omega
       obtain ⟨lam, ⟨hassoc, hlamP⟩, -⟩ := exiUPA h3g
       exact ⟨lam, hlamP, by rw [← naNEOA hassoc, hgNi, pow_one],
         (hassoc.symm.dvd).trans hgα⟩
     · right
       obtain ⟨h', hh'⟩ := hgq
       have hh'unit : IsUnit h' := by
         rw [isUINEO]
         have h1 : natNorm ((q : ℕ) : Eis) = natNorm g * natNorm h' := by
           rw [hh', natNM]
         rw [natNNC, hgNi] at h1
         have hq0 : 0 < q ^ 2 := by positivity
         have h2 : q ^ 2 * natNorm h' = q ^ 2 * 1 := by
           rw [mul_one, ← h1, pow_two]
         exact Nat.eq_of_mul_eq_mul_left hq0 h2
       obtain ⟨δ, hδ⟩ := hgα
       obtain ⟨u, hu⟩ := hh'unit
       refine ⟨(u⁻¹ : Eisˣ) * δ, ?_⟩
       rw [hδ, hh', ← hu, mul_assoc, ← mul_assoc (u : Eis), Units.mul_inv, one_mul]
   rcases main with ⟨lam, hlamP, hlamN, hlamD⟩ | hqα
   · obtain ⟨γ₀, hγ₀⟩ := hlamD
     have hγ₀N : q * natNorm γ₀ = m * n := by
       have h1 : natNorm lam * natNorm γ₀ = m * n := by
         rw [← natNM, ← hγ₀, hN]
       rwa [hlamN] at h1
     have h3γ₀ : ¬ (3 ∣ natNorm γ₀) := by
       intro h3
       obtain ⟨c, hc⟩ := h3
       have hh : (3 : ℕ) ∣ natNorm α := by
         rw [hN, ← hγ₀N, hc]
         exact ⟨q * c, by ring⟩
       omega
     obtain ⟨γ₁, ⟨hassoc, hγ₁P⟩, -⟩ := exiUPA h3γ₀
     have hαeq : α = lam * γ₁ := by
       have h5 : Associated α (lam * γ₁) := by
         rw [hγ₀]
         exact Associated.mul_left lam hassoc
       exact hα.eq_of_associated (hlamP.mul hγ₁P) h5
     have hγ₁N : natNorm γ₁ = (m / q) * n := by
       have h1 : q * natNorm γ₁ = m * n := by
         rw [← naNEOA hassoc]
         exact hγ₀N
       have h2 : q * natNorm γ₁ = q * ((m / q) * n) := by
         rw [h1, ← mul_assoc, Nat.mul_div_cancel' hqm]
       exact Nat.eq_of_mul_eq_mul_left (by omega) h2
     have hm'lt : m / q < m := Nat.div_lt_self (by omega) hq2
     have hm'cop : Nat.Coprime (m / q) n :=
       Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hqm) hmn
     obtain ⟨β, γ, hβP, hβN, hγP, hγN, hfac⟩ :=
       ih (m / q) hm'lt hm'cop γ₁ hγ₁P hγ₁N
     refine ⟨lam * β, γ, hlamP.mul hβP, ?_, hγP, hγN, ?_⟩
     · rw [natNM, hlamN, hβN, Nat.mul_div_cancel' hqm]
     · rw [hαeq, hfac, mul_assoc]
   · obtain ⟨γ₀, hγ₀⟩ := hqα
     have hγ₀N : (q * q) * natNorm γ₀ = m * n := by
       rw [← natNNC, ← natNM, ← hγ₀, hN]
     have hq2dvd : q * q ∣ m := by
       have h1 : q * q ∣ m * n := ⟨natNorm γ₀, hγ₀N.symm⟩
       have h2 : Nat.Coprime (q * q) n := by
         rw [← pow_two]
         exact Nat.Coprime.pow_left 2 hcqn
       exact h2.dvd_of_dvd_mul_right h1
     have hγ₀N' : natNorm γ₀ = (m / (q * q)) * n := by
       have h2 : (q * q) * natNorm γ₀ = (q * q) * ((m / (q * q)) * n) := by
         rw [hγ₀N, ← mul_assoc, Nat.mul_div_cancel' hq2dvd]
       exact Nat.eq_of_mul_eq_mul_left (by positivity) h2
     have hm'lt : m / (q * q) < m :=
       Nat.div_lt_self (by omega) (by nlinarith)
     have hm'cop : Nat.Coprime (m / (q * q)) n :=
       Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hq2dvd) hmn
     rcases hqmod with hq1 | hq1
     · have hq1' : (q : ℤ) % 3 = 1 := by exact_mod_cast hq1
       have hres := priDRR hγ₀ hα 1 hq1'
       have hγ₀P : Primary γ₀ := by
         obtain ⟨hr1, hr2⟩ := hres
         exact ⟨by omega, by omega⟩
       obtain ⟨β, γ, hβP, hβN, hγP, hγN, hfac⟩ :=
         ih (m / (q * q)) hm'lt hm'cop γ₀ hγ₀P hγ₀N'
       have hqP : Primary ((q : ℕ) : Eis) := by
         constructor
         · rw [show ((q : ℕ) : Eis).re = (q : ℤ) from by simp]
           omega
         · rw [show ((q : ℕ) : Eis).im = 0 from by simp]
           omega
       refine ⟨((q : ℕ) : Eis) * β, γ, hqP.mul hβP, ?_, hγP, hγN, ?_⟩
       · rw [natNM, natNNC, hβN, Nat.mul_div_cancel' hq2dvd]
       · rw [hγ₀, hfac, mul_assoc]
     · have hq1' : (q : ℤ) % 3 = 2 := by exact_mod_cast hq1
       have hres := priDRR hγ₀ hα 2 hq1'
       have hγ₀P : Primary (-γ₀) := by
         obtain ⟨hr1, hr2⟩ := hres
         constructor
         · rw [neg_re]
           omega
         · rw [neg_im]
           omega
       have hγ₀N'' : natNorm (-γ₀) = (m / (q * q)) * n := by
         rw [natNN, hγ₀N']
       obtain ⟨β, γ, hβP, hβN, hγP, hγN, hfac⟩ :=
         ih (m / (q * q)) hm'lt hm'cop (-γ₀) hγ₀P hγ₀N''
       have hqP : Primary (-((q : ℕ) : Eis)) := by
         constructor
         · rw [neg_re, show ((q : ℕ) : Eis).re = (q : ℤ) from by simp]
           omega
         · rw [neg_im, show ((q : ℕ) : Eis).im = 0 from by simp]
           omega
       refine ⟨(-((q : ℕ) : Eis)) * β, γ, hqP.mul hβP, ?_, hγP, hγN, ?_⟩
       · rw [natNM, natNN, natNNC, hβN, Nat.mul_div_cancel' hq2dvd]
       · have hγ₀eq : γ₀ = -(-γ₀) := by ring
         rw [hγ₀, hγ₀eq, hfac]
         ring
theorem prONMC {m n : ℕ} (h : Nat.Coprime m n) :
   priON (m * n) =
     ((priON m) ×ˢ (priON n)).image (fun x => x.1 * x.2) := by
 ext α
 simp only [memPON, Finset.mem_image, Finset.mem_product, Prod.exists]
 constructor
 · rintro ⟨hn', hα⟩
   obtain ⟨β, γ, hβP, hβN, hγP, hγN, rfl⟩ := primary_coprime_split m h α hα hn'
   exact ⟨β, γ, ⟨⟨hβN, hβP⟩, ⟨hγN, hγP⟩⟩, rfl⟩
 · rintro ⟨β, γ, ⟨⟨hβN, hβP⟩, ⟨hγN, hγP⟩⟩, rfl⟩
   exact ⟨by rw [natNM, hβN, hγN], hβP.mul hγP⟩
theorem prONMCI {m n : ℕ} (h : Nat.Coprime m n) :
   Set.InjOn (fun x : Eis × Eis => x.1 * x.2)
     ((priON m) ×ˢ (priON n) : Finset (Eis × Eis)) := by
 rintro ⟨β₁, γ₁⟩ h₁ ⟨β₂, γ₂⟩ h₂ heq
 simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe,
   memPON] at h₁ h₂
 obtain ⟨⟨hβ₁N, hβ₁P⟩, ⟨hγ₁N, hγ₁P⟩⟩ := h₁
 obtain ⟨⟨hβ₂N, hβ₂P⟩, ⟨hγ₂N, hγ₂P⟩⟩ := h₂
 simp only at heq
 have hcop : ∀ {β γ : Eis}, natNorm β = m → natNorm γ = n → IsCoprime β γ := by
   intro β γ hβ hγ
   rw [← EuclideanDomain.gcd_isUnit_iff, isUINEO]
   have h1 : natNorm (EuclideanDomain.gcd β γ) ∣ m := by
     rw [← hβ]
     exact natND (EuclideanDomain.gcd_dvd_left _ _)
   have h2 : natNorm (EuclideanDomain.gcd β γ) ∣ n := by
     rw [← hγ]
     exact natND (EuclideanDomain.gcd_dvd_right _ _)
   exact Nat.dvd_one.mp (h ▸ Nat.dvd_gcd h1 h2)
 have hβdvd : β₁ ∣ β₂ := by
   have h1 : β₁ ∣ β₂ * γ₂ := ⟨γ₁, heq.symm⟩
   exact (hcop hβ₁N hγ₂N).dvd_of_dvd_mul_right h1
 have hβdvd' : β₂ ∣ β₁ := by
   have h1 : β₂ ∣ β₁ * γ₁ := ⟨γ₂, heq⟩
   exact (hcop hβ₂N hγ₁N).dvd_of_dvd_mul_right h1
 have hβeq : β₁ = β₂ :=
   hβ₁P.eq_of_associated hβ₂P (associated_of_dvd_dvd hβdvd hβdvd')
 subst hβeq
 have hγeq : γ₁ = γ₂ := mul_left_cancel₀ hβ₁P.ne_zero heq
 rw [hγeq]
end Eis
end K3Lean.Eisenstein
end
section

namespace K3Lean.CubicJacobi
open Complex Finset
open K3Lean.Eisenstein K3Lean.Eisenstein.Eis
open K3Lean.PublishedInputs
noncomputable section
theorem exiCC (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
   ∃ χ : MulChar (ZMod p) ℂ, χ ^ 3 = 1 ∧ χ ≠ 1 := by
 have hpp : p.Prime := Fact.out
 have hdvd : (3 : ℕ) ∣ Fintype.card (ZMod p) - 1 := by
   have hc : Fintype.card (ZMod p) = p := ZMod.card p
   rw [hc]
   omega
 have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 :=
   Complex.isPrimitiveRoot_exp 3 (by norm_num)
 obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p) hdvd hζ
 refine ⟨χ, ?_, ?_⟩
 · rw [← hχ]
   exact pow_orderOf_eq_one χ
 · intro hcon
   rw [hcon, orderOf_one] at hχ
   norm_num at hχ
def cubicChar (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) : MulChar (ZMod p) ℂ :=
 Classical.choose (exiCC p hp)
lemma cubCPT (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
   cubicChar p hp ^ 3 = 1 :=
 (Classical.choose_spec (exiCC p hp)).1
lemma cubCNO (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
   cubicChar p hp ≠ 1 :=
 (Classical.choose_spec (exiCC p hp)).2
def jacobiJ (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) : ℂ :=
 jacobiSum (cubicChar p hp) (cubicChar p hp)
lemma cubCC (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
   (cubicChar p hp).ringHomComp (starRingEnd ℂ) = (cubicChar p hp)⁻¹ := by
 have hχ3 := cubCPT p hp
 apply MulChar.ext
 intro a
 have hu : IsUnit ((a : ZMod p)) := a.isUnit
 have h3 : (cubicChar p hp (a : ZMod p)) ^ 3 = 1 := by
   rw [← MulChar.pow_apply' _ (by norm_num : (3 : ℕ) ≠ 0), hχ3,
     MulChar.one_apply hu]
 have hmc : cubicChar p hp (a : ZMod p) *
     (starRingEnd ℂ) (cubicChar p hp (a : ZMod p)) = 1 := by
   rw [Complex.mul_conj]
   have hnorm : ‖cubicChar p hp (a : ZMod p)‖ = 1 := by
     have hcube := congrArg (fun z : ℂ => ‖z‖) h3
     rw [norm_pow, show ‖(1 : ℂ)‖ = 1 from by simp] at hcube
     have hfact : (‖cubicChar p hp (a : ZMod p)‖ - 1) *
         (‖cubicChar p hp (a : ZMod p)‖ ^ 2 + ‖cubicChar p hp (a : ZMod p)‖ + 1)
         = 0 := by
       linear_combination hcube
     rcases mul_eq_zero.mp hfact with h | h
     · linarith
     · have hpos : (0 : ℝ) < ‖cubicChar p hp (a : ZMod p)‖ ^ 2
           + ‖cubicChar p hp (a : ZMod p)‖ + 1 := by positivity
       linarith
   have h2 : Complex.normSq (cubicChar p hp (a : ZMod p)) = 1 := by
     rw [Complex.normSq_eq_norm_sq, hnorm]
     norm_num
   rw [h2]
   norm_num
 have hinv : (starRingEnd ℂ) (cubicChar p hp (a : ZMod p))
     = (cubicChar p hp (a : ZMod p))⁻¹ :=
   eq_inv_of_mul_eq_one_right hmc
 rw [MulChar.ringHomComp_apply, hinv]
 rw [MulChar.inv_apply_eq_inv]
 rw [Ring.inverse_eq_inv]
theorem jacJMC (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
   jacobiJ p hp * (starRingEnd ℂ) (jacobiJ p hp) = p := by
 have hpp : p.Prime := Fact.out
 have hχ3 := cubCPT p hp
 have hχ1 := cubCNO p hp
 have hχχ : cubicChar p hp * cubicChar p hp ≠ 1 := by
   intro hcon
   have h2 : (cubicChar p hp) ^ 2 = 1 := by
     rw [pow_two]
     exact hcon
   have hd2 : orderOf (cubicChar p hp) ∣ 2 := orderOf_dvd_of_pow_eq_one h2
   have hd3 : orderOf (cubicChar p hp) ∣ 3 := orderOf_dvd_of_pow_eq_one hχ3
   have h1 : orderOf (cubicChar p hp) = 1 :=
     Nat.dvd_one.mp (by simpa using Nat.dvd_gcd hd2 hd3)
   exact hχ1 (orderOf_eq_one_iff.mp h1)
 have hconj := cubCC p hp
 have hJconj : (starRingEnd ℂ) (jacobiJ p hp)
     = jacobiSum (cubicChar p hp)⁻¹ (cubicChar p hp)⁻¹ := by
   rw [jacobiJ, ← jacobiSum_ringHomComp, hconj]
 rw [hJconj, jacobiJ]
 have hrc : ringChar ℂ ≠ ringChar (ZMod p) := by
   rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
   exact fun hc => hpp.ne_zero hc.symm
 have h := jacobiSum_mul_jacobiSum_inv hrc hχ1 hχ1 hχχ
 rw [h, ZMod.card]
theorem absJJ (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
   ‖jacobiJ p hp‖ = Real.sqrt p := by
 have h := jacJMC p hp
 rw [Complex.mul_conj] at h
 have h2 : Complex.normSq (jacobiJ p hp) = p := by exact_mod_cast h
 rw [Complex.norm_def, h2]
lemma isPROC : IsPrimitiveRoot omegaC 3 := by
 have hcube : omegaC ^ 3 = 1 := by
   have h := omegaC_sq
   calc omegaC ^ 3 = omegaC * (omegaC * omegaC) := by ring
     _ = omegaC * (-1 - omegaC) := by rw [h]
     _ = -(omegaC * omegaC) - omegaC := by ring
     _ = -(-1 - omegaC) - omegaC := by rw [h]
     _ = 1 := by ring
 have him : omegaC.im ≠ 0 := by
   rw [omegaC_im]
   have h3 := sqrTP
   positivity
 constructor
 · exact hcube
 · intro l hl
   obtain ⟨q, r, hr, hlqr⟩ : ∃ q r, r < 3 ∧ l = 3 * q + r :=
     ⟨l / 3, l % 3, Nat.mod_lt _ (by norm_num), by omega⟩
   subst hlqr
   rw [pow_add, pow_mul, hcube, one_pow, one_mul] at hl
   interval_cases r
   · omega
   · exfalso
     rw [pow_one] at hl
     have h := congrArg Complex.im hl
     rw [omegaC_im, Complex.one_im] at h
     have h3 := sqrTP
     linarith
   · exfalso
     rw [sq, omegaC_sq] at hl
     have h := congrArg Complex.im hl
     simp only [Complex.sub_im, Complex.neg_im, Complex.one_im, omegaC_im,
       Complex.one_im] at h
     have h3 := sqrTP
     linarith
lemma exEOMA {w : ℂ} (hw : w ∈ Algebra.adjoin ℤ {omegaC}) :
   ∃ β : Eis, toC β = w := by
 induction hw using Algebra.adjoin_induction with
 | mem x hx =>
   rw [Set.mem_singleton_iff] at hx
   exact ⟨omega, by rw [toC_omega, hx]⟩
 | algebraMap r =>
   refine ⟨(r : Eis), ?_⟩
   rw [map_intCast]
   simp
 | add x y hx hy ihx ihy =>
   obtain ⟨βx, hβx⟩ := ihx
   obtain ⟨βy, hβy⟩ := ihy
   exact ⟨βx + βy, by rw [map_add, hβx, hβy]⟩
 | mul x y hx hy ihx ihy =>
   obtain ⟨βx, hβx⟩ := ihx
   obtain ⟨βy, hβy⟩ := ihy
   exact ⟨βx * βy, by rw [map_mul, hβx, hβy]⟩
theorem exPNJJ (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
   ∃ π : Eis, Primary π ∧ toC π = -(jacobiJ p hp) := by
 have hpp : p.Prime := Fact.out
 have hdvd : (3 : ℕ) ∣ Fintype.card (ZMod p) - 1 := by
   have hc : Fintype.card (ZMod p) = p := ZMod.card p
   rw [hc]
   omega
 have hχ3 := cubCPT p hp
 obtain ⟨z, hz, hJ⟩ := exists_jacobiSum_eq_neg_one_add (by norm_num : 2 < 3)
   hχ3 hχ3 hdvd isPROC
 obtain ⟨βz, hβz⟩ := exEOMA hz
 have hsq : (omegaC - 1) ^ 2 = -3 * omegaC := by
   have h := omegaC_sq
   calc (omegaC - 1) ^ 2 = omegaC * omegaC - 2 * omegaC + 1 := by ring
     _ = (-1 - omegaC) - 2 * omegaC + 1 := by rw [h]
     _ = -3 * omegaC := by ring
 refine ⟨1 + 3 * (omega * βz), ?_, ?_⟩
 · rw [priI]
   exact ⟨omega * βz, rfl⟩
 · rw [map_add, map_one, map_mul, map_mul, toC_omega, hβz]
   have h3 : toC (3 : Eis) = 3 := by
     have : ((3 : ℕ) : Eis) = (3 : Eis) := by norm_cast
     rw [← this, map_natCast]
     norm_num
   have hJ' : jacobiJ p hp = -1 + z * (omegaC - 1) ^ 2 := hJ
   rw [h3, hJ', hsq]
   ring
lemma cubCNO2 (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
   cubicChar p hp (-1) = 1 := by
 have h2 : cubicChar p hp (-1) * cubicChar p hp (-1) = 1 := by
   rw [← map_mul, neg_mul_neg, one_mul, map_one]
 have h3 : cubicChar p hp (-1) ^ 3 = 1 := by
   rw [← MulChar.pow_apply' _ (by norm_num : (3 : ℕ) ≠ 0), cubCPT p hp,
     MulChar.one_apply (IsUnit.neg isUnit_one)]
 calc cubicChar p hp (-1)
     = cubicChar p hp (-1) * (cubicChar p hp (-1) * cubicChar p hp (-1)) := by
       rw [h2, mul_one]
   _ = cubicChar p hp (-1) ^ 3 := by ring
   _ = 1 := h3
lemma cuCSNO (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
   cubicChar p hp ^ 2 ≠ 1 := by
 intro hcon
 have hd2 : orderOf (cubicChar p hp) ∣ 2 := orderOf_dvd_of_pow_eq_one hcon
 have hd3 : orderOf (cubicChar p hp) ∣ 3 :=
   orderOf_dvd_of_pow_eq_one (cubCPT p hp)
 have h1 : orderOf (cubicChar p hp) = 1 :=
   Nat.dvd_one.mp (by simpa using Nat.dvd_gcd hd2 hd3)
 exact cubCNO p hp (orderOf_eq_one_iff.mp h1)
lemma cuCSEI (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
   cubicChar p hp ^ 2 = (cubicChar p hp)⁻¹ := by
 have h3 : cubicChar p hp ^ (2 + 1) = 1 := by
   rw [show (2 + 1 : ℕ) = 3 by norm_num]
   exact cubCPT p hp
 rw [pow_succ] at h3
 exact eq_inv_of_mul_eq_one_left h3
lemma cuCPNO (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (j : ℕ) :
   (cubicChar p hp ^ j) (-1) = 1 := by
 rcases Nat.eq_zero_or_pos j with rfl | hj
 · rw [pow_zero, MulChar.one_apply (IsUnit.neg isUnit_one)]
 · rw [MulChar.pow_apply' _ hj.ne', cubCNO2 p hp, one_pow]
lemma exiCD (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
   ∃ ζ : ZMod p, IsPrimitiveRoot ζ 3 := by
 have hpp : p.Prime := Fact.out
 obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
 have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
   rw [ZMod.card_units_eq_totient, Nat.totient_prime hpp]
 have horderg : orderOf g = p - 1 := by
   rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
 obtain ⟨m, hm⟩ : ∃ m : ℕ, p - 1 = 3 * m := by
   refine ⟨(p - 1) / 3, ?_⟩
   have h2 := hpp.two_le
   omega
 have hm0 : 0 < m := by
   have h2 := hpp.two_le
   omega
 have horder : orderOf (g ^ m) = 3 := by
   rw [orderOf_pow, horderg, hm]
   have hgcd : Nat.gcd (3 * m) m = m := by
     rw [Nat.gcd_comm]
     exact Nat.gcd_eq_left ⟨3, by ring⟩
   rw [hgcd]
   rw [Nat.mul_div_assoc 3 dvd_rfl, Nat.div_self hm0, mul_one]
 refine ⟨((g ^ m : (ZMod p)ˣ) : ZMod p), ?_⟩
 rw [IsPrimitiveRoot.coe_units_iff]
 constructor
 · rw [← horder]
   exact pow_orderOf_eq_one _
 · intro l hl
   rw [← horder]
   exact orderOf_dvd_of_pow_eq_one hl
lemma cuCEOI (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {a : ZMod p}
   (ha : a ≠ 0) :
   cubicChar p hp a = 1 ↔ ∃ b : ZMod p, b ^ 3 = a := by
 constructor
 · intro h1
   obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
   have hau : IsUnit a := isUnit_iff_ne_zero.mpr ha
   obtain ⟨au, hau'⟩ := hau
   obtain ⟨t, ht⟩ := (Submonoid.mem_powers_iff au g).mp
     ((isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (hg au))
   have hχg1 : cubicChar p hp (g : ZMod p) ≠ 1 := by
     intro hcon
     apply cubCNO p hp
     apply MulChar.ext
     intro u
     obtain ⟨s, hs⟩ := (Submonoid.mem_powers_iff u g).mp
       ((isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (hg u))
     rw [MulChar.one_apply u.isUnit, ← hs, Units.val_pow_eq_pow_val, map_pow,
       hcon, one_pow]
   have hχg3 : cubicChar p hp (g : ZMod p) ^ 3 = 1 := by
     rw [← MulChar.pow_apply' _ (by norm_num : (3 : ℕ) ≠ 0), cubCPT p hp,
       MulChar.one_apply g.isUnit]
   have hordχg : orderOf (cubicChar p hp (g : ZMod p)) = 3 := by
     have hdvd : orderOf (cubicChar p hp (g : ZMod p)) ∣ 3 :=
       orderOf_dvd_of_pow_eq_one hχg3
     rcases Nat.Prime.eq_one_or_self_of_dvd (by norm_num) _ hdvd with h | h
     · exact absurd (orderOf_eq_one_iff.mp h) hχg1
     · exact h
   have hχa : cubicChar p hp a = cubicChar p hp (g : ZMod p) ^ t := by
     rw [← hau', ← ht, Units.val_pow_eq_pow_val, map_pow]
   rw [hχa] at h1
   obtain ⟨s, hs⟩ : (3 : ℕ) ∣ t := by
     rw [← hordχg]
     exact orderOf_dvd_of_pow_eq_one h1
   refine ⟨(g : ZMod p) ^ s, ?_⟩
   rw [← pow_mul, mul_comm s 3, ← hs, ← Units.val_pow_eq_pow_val, ht, hau']
 · rintro ⟨b, rfl⟩
   have hb : b ≠ 0 := by
     rintro rfl
     exact ha (by norm_num)
   have hbu : IsUnit b := isUnit_iff_ne_zero.mpr hb
   rw [map_pow, ← MulChar.pow_apply' _ (by norm_num : (3 : ℕ) ≠ 0),
     cubCPT p hp, MulChar.one_apply hbu]
open scoped Classical in
lemma cubFCN (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {a : ZMod p}
   (ha : a ≠ 0) :
   (Finset.univ.filter fun x : ZMod p => x ^ 3 = a).card
     = if ∃ b : ZMod p, b ^ 3 = a then 3 else 0 := by
 obtain ⟨ζ, hζ⟩ := exiCD p hp
 have hfilter : (Finset.univ.filter fun x : ZMod p => x ^ 3 = a)
     = (Polynomial.nthRoots 3 a).toFinset := by
   ext x
   rw [Finset.mem_filter, Multiset.mem_toFinset,
     Polynomial.mem_nthRoots (by norm_num : (0 : ℕ) < 3)]
   exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ x, h⟩⟩
 rw [hfilter, Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup ha),
   hζ.card_nthRoots]
 split_ifs with h <;> rfl
lemma cubFCC (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (a : ZMod p) :
   ((Finset.univ.filter fun x : ZMod p => x ^ 3 = a).card : ℂ)
     = (if a = 0 then 1 else 0)
       + ∑ j ∈ Finset.range 3, (cubicChar p hp ^ j) a := by
 by_cases ha : a = 0
 · subst ha
   rw [if_pos rfl]
   have hfilter : (Finset.univ.filter fun x : ZMod p => x ^ 3 = (0 : ZMod p)) = {0} := by
     ext x
     rw [Finset.mem_filter, Finset.mem_singleton]
     constructor
     · rintro ⟨-, h⟩
       exact (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp h
     · rintro rfl
       exact ⟨Finset.mem_univ _, by norm_num⟩
   have hS : ∑ j ∈ Finset.range 3, (cubicChar p hp ^ j) (0 : ZMod p) = 0 :=
     Finset.sum_eq_zero fun j _ => MulChar.map_nonunit _ not_isUnit_zero
   rw [hfilter, hS, Finset.card_singleton]
   norm_num
 · rw [if_neg ha, zero_add, cubFCN p hp ha]
   have hau : IsUnit a := isUnit_iff_ne_zero.mpr ha
   by_cases hcube : ∃ b : ZMod p, b ^ 3 = a
   · have hχ1 : cubicChar p hp a = 1 := (cuCEOI p hp ha).mpr hcube
     rw [if_pos hcube, Finset.sum_range_succ, Finset.sum_range_succ,
       Finset.sum_range_one, pow_zero, MulChar.one_apply hau, pow_one, hχ1,
       MulChar.pow_apply' _ (by norm_num : (2 : ℕ) ≠ 0), hχ1]
     norm_num
   · have hχ1 : cubicChar p hp a ≠ 1 := fun hcon =>
       hcube ((cuCEOI p hp ha).mp hcon)
     have hw3 : cubicChar p hp a ^ 3 = 1 := by
       rw [← MulChar.pow_apply' _ (by norm_num : (3 : ℕ) ≠ 0),
         cubCPT p hp, MulChar.one_apply hau]
     rw [if_neg hcube, Finset.sum_range_succ, Finset.sum_range_succ,
       Finset.sum_range_one, pow_zero, MulChar.one_apply hau, pow_one,
       MulChar.pow_apply' _ (by norm_num : (2 : ℕ) ≠ 0)]
     have hfact : (cubicChar p hp a - 1)
         * (1 + cubicChar p hp a + cubicChar p hp a ^ 2) = 0 := by
       linear_combination hw3
     rcases mul_eq_zero.mp hfact with h | h
     · exact absurd (by linear_combination h) hχ1
     · push_cast
       linear_combination -h
lemma sumCR (p : ℕ) [Fact p.Prime] (f : ZMod p → ℂ) :
   ∑ x : ZMod p, f (x ^ 3)
     = ∑ b : ZMod p,
         ((Finset.univ.filter fun x : ZMod p => x ^ 3 = b).card : ℂ) * f b := by
 rw [← Finset.sum_fiberwise_of_maps_to' (g := fun x : ZMod p => x ^ 3)
     (fun i _ => Finset.mem_univ _) f]
 refine Finset.sum_congr rfl fun b _ => ?_
 rw [Finset.sum_const, nsmul_eq_mul]
lemma suSEJS (p : ℕ) [Fact p.Prime] (χ₁ χ₂ : MulChar (ZMod p) ℂ)
   (h₁ : χ₁ (-1) = 1) (h₂ : χ₂ (-1) = 1) :
   ∑ a : ZMod p, χ₁ a * χ₂ (-1 - a) = jacobiSum χ₁ χ₂ := by
 have hneg : ∀ (χ : MulChar (ZMod p) ℂ), χ (-1) = 1 → ∀ y : ZMod p, χ (-y) = χ y := by
   intro χ hχ y
   calc χ (-y) = χ ((-1) * y) := by rw [neg_one_mul]
     _ = χ (-1) * χ y := map_mul χ _ _
     _ = χ y := by rw [hχ, one_mul]
 have h := Fintype.sum_equiv (Equiv.neg (ZMod p))
   (fun a : ZMod p => χ₁ a * χ₂ (-1 - a)) (fun x : ZMod p => χ₁ x * χ₂ (1 - x)) ?_
 · rw [show jacobiSum χ₁ χ₂ = ∑ x : ZMod p, χ₁ x * χ₂ (1 - x) from rfl]
   exact h
 · intro x
   simp only [Equiv.neg_apply]
   rw [hneg χ₁ h₁ x]
   rw [show (1 - -x : ZMod p) = -(-1 - x) by ring, hneg χ₂ h₂]
theorem chart_count_split (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
   (ferPPC p : ℂ) =
     (p : ℂ) + 1 + (jacobiJ p hp + (starRingEnd ℂ) (jacobiJ p hp)) := by
 have hv00 : jacobiSum (1 : MulChar (ZMod p) ℂ) 1 = (Fintype.card (ZMod p) : ℂ) - 2 :=
   jacobiSum_one_one
 have hv01 : jacobiSum (1 : MulChar (ZMod p) ℂ) (cubicChar p hp) = -1 :=
   jacobiSum_one_nontrivial (cubCNO p hp)
 have hv02 : jacobiSum (1 : MulChar (ZMod p) ℂ) (cubicChar p hp ^ 2) = -1 :=
   jacobiSum_one_nontrivial (cuCSNO p hp)
 have hv10 : jacobiSum (cubicChar p hp) (1 : MulChar (ZMod p) ℂ) = -1 := by
   rw [jacobiSum_comm]; exact hv01
 have hv20 : jacobiSum (cubicChar p hp ^ 2) (1 : MulChar (ZMod p) ℂ) = -1 := by
   rw [jacobiSum_comm]; exact hv02
 have hv11 : jacobiSum (cubicChar p hp) (cubicChar p hp) = jacobiJ p hp := rfl
 have hv12 : jacobiSum (cubicChar p hp) (cubicChar p hp ^ 2) = -1 := by
   rw [cuCSEI p hp, jacobiSum_nontrivial_inv (cubCNO p hp),
     cubCNO2 p hp]
 have hv21 : jacobiSum (cubicChar p hp ^ 2) (cubicChar p hp) = -1 := by
   rw [jacobiSum_comm]; exact hv12
 have hv22 : jacobiSum (cubicChar p hp ^ 2) (cubicChar p hp ^ 2)
     = (starRingEnd ℂ) (jacobiJ p hp) := by
   rw [cuCSEI p hp, ← cubCC p hp, jacobiSum_ringHomComp]
   rw [hv11]
 have hJK : ∀ j k : ℕ,
     ∑ b : ZMod p, (cubicChar p hp ^ j) b * (cubicChar p hp ^ k) (-1 - b)
       = jacobiSum (cubicChar p hp ^ j) (cubicChar p hp ^ k) := fun j k =>
   suSEJS p _ _ (cuCPNO p hp j)
     (cuCPNO p hp k)
 have hT4 : ∑ b : ZMod p, (∑ j ∈ Finset.range 3, (cubicChar p hp ^ j) b)
     * (∑ k ∈ Finset.range 3, (cubicChar p hp ^ k) (-1 - b))
     = (Fintype.card (ZMod p) : ℂ) - 8
       + (jacobiJ p hp + (starRingEnd ℂ) (jacobiJ p hp)) := by
   rw [Finset.sum_congr rfl fun b _ =>
     Finset.sum_mul_sum (Finset.range 3) (Finset.range 3) _ _]
   rw [Finset.sum_comm]
   rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm]
   rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hJK j k]
   simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
   rw [pow_zero, pow_one]
   rw [hv00, hv01, hv02, hv10, hv11, hv12, hv20, hv21, hv22]
   ring
 have hT1 : ∑ b : ZMod p,
     (if b = 0 then (1 : ℂ) else 0) * (if -1 - b = 0 then (1 : ℂ) else 0) = 0 := by
   refine Finset.sum_eq_zero fun b _ => ?_
   rcases eq_or_ne b 0 with rfl | hb
   · have hne : ¬(-1 - (0 : ZMod p) = 0) := by
       intro h
       have h1 : (-1 : ZMod p) = 0 := by linear_combination h
       exact one_ne_zero (α := ZMod p) (neg_eq_zero.mp h1)
     rw [if_neg hne, mul_zero]
   · rw [if_neg hb, zero_mul]
 have hSneg1 : ∑ j ∈ Finset.range 3, (cubicChar p hp ^ j) (-1 : ZMod p) = 3 := by
   rw [Finset.sum_congr rfl fun j _ => cuCPNO p hp j,
     Finset.sum_const, Finset.card_range]
   norm_num
 have hT2 : ∑ b : ZMod p, (if b = 0 then (1 : ℂ) else 0)
     * (∑ k ∈ Finset.range 3, (cubicChar p hp ^ k) (-1 - b)) = 3 := by
   have hpt : ∀ b : ZMod p, (if b = 0 then (1 : ℂ) else 0)
       * (∑ k ∈ Finset.range 3, (cubicChar p hp ^ k) (-1 - b))
       = (if b = 0 then ∑ k ∈ Finset.range 3, (cubicChar p hp ^ k) (-1 - b) else 0) := by
     intro b
     rw [ite_mul, one_mul, zero_mul]
   rw [Finset.sum_congr rfl fun b _ => hpt b]
   rw [Fintype.sum_ite_eq' (0 : ZMod p)
     (fun b => ∑ k ∈ Finset.range 3, (cubicChar p hp ^ k) (-1 - b))]
   rw [show (-1 - (0 : ZMod p)) = -1 by ring]
   exact hSneg1
 have hT3 : ∑ b : ZMod p, (∑ j ∈ Finset.range 3, (cubicChar p hp ^ j) b)
     * (if -1 - b = 0 then (1 : ℂ) else 0) = 3 := by
   have hpt : ∀ b : ZMod p, (∑ j ∈ Finset.range 3, (cubicChar p hp ^ j) b)
       * (if -1 - b = 0 then (1 : ℂ) else 0)
       = (if b = -1 then ∑ j ∈ Finset.range 3, (cubicChar p hp ^ j) b else 0) := by
     intro b
     rw [mul_ite, mul_one, mul_zero]
     refine if_congr ?_ rfl rfl
     constructor
     · intro h
       linear_combination -h
     · intro h
       linear_combination -h
   rw [Finset.sum_congr rfl fun b _ => hpt b]
   rw [Fintype.sum_ite_eq' (-1 : ZMod p)
     (fun b => ∑ j ∈ Finset.range 3, (cubicChar p hp ^ j) b)]
   exact hSneg1
 have haffC : ((Finset.univ.filter
       fun uv : ZMod p × ZMod p => 1 + uv.1 ^ 3 + uv.2 ^ 3 = 0).card : ℂ)
     = (Fintype.card (ZMod p) : ℂ) - 2
       + (jacobiJ p hp + (starRingEnd ℂ) (jacobiJ p hp)) := by
   have h2 : ((Finset.univ.filter
         fun uv : ZMod p × ZMod p => 1 + uv.1 ^ 3 + uv.2 ^ 3 = 0).card : ℂ)
       = ∑ u : ZMod p,
           ((Finset.univ.filter fun x : ZMod p => x ^ 3 = -1 - u ^ 3).card : ℂ) := by
     rw [Finset.card_filter]
     push_cast
     rw [Fintype.sum_prod_type]
     refine Finset.sum_congr rfl fun u _ => ?_
     rw [Finset.card_filter]
     push_cast
     refine Finset.sum_congr rfl fun v _ => ?_
     refine if_congr ?_ rfl rfl
     constructor
     · intro h
       linear_combination h
     · intro h
       linear_combination h
   rw [h2]
   rw [sumCR p (fun t : ZMod p =>
     ((Finset.univ.filter fun x : ZMod p => x ^ 3 = -1 - t).card : ℂ))]
   rw [Finset.sum_congr rfl fun b _ => by
     rw [cubFCC p hp b, cubFCC p hp (-1 - b)]]
   simp only [add_mul, mul_add]
   rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
   rw [hT1, hT2, hT3, hT4]
   ring
 have hinfC : ((Finset.univ.filter
       fun v : ZMod p => v ^ 3 = (-1 : ZMod p)).card : ℂ) = 3 := by
   have hne : (-1 : ZMod p) ≠ 0 := by
     intro h
     exact one_ne_zero (α := ZMod p) (neg_eq_zero.mp h)
   rw [cubFCN p hp hne, if_pos ⟨-1, by ring⟩]
   norm_num
 have haffN : Nat.card (ferACP p)
     = (Finset.univ.filter
         fun uv : ZMod p × ZMod p => 1 + uv.1 ^ 3 + uv.2 ^ 3 = 0).card := by
   rw [Nat.card_eq_fintype_card]
   exact Fintype.card_subtype _
 have hinfN : Nat.card (ferICP p)
     = (Finset.univ.filter fun v : ZMod p => v ^ 3 = (-1 : ZMod p)).card := by
   rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
   congr 1
   apply Finset.filter_congr
   intro v _
   constructor
   · intro h
     linear_combination h
   · intro h
     linear_combination h
 unfold ferPPC
 rw [haffN, hinfN]
 push_cast
 rw [haffC, hinfC, ZMod.card]
 ring
lemma cubB (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) :
   Function.Bijective (fun x : ZMod p => x ^ 3) := by
 have hpp : p.Prime := Fact.out
 have hcop : (Nat.card (ZMod p)ˣ).Coprime 3 := by
   have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
     rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hpp]
   rw [hcard]
   have h3 : ¬ ((3 : ℕ) ∣ (p - 1)) := by
     have h2 := hpp.two_le
     omega
   exact ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h3).symm
 constructor
 · intro x y hxy
   simp only at hxy
   rcases eq_or_ne x 0 with rfl | hx
   · rcases eq_or_ne y 0 with rfl | hy
     · rfl
     · exfalso
       rw [zero_pow (by norm_num : (3 : ℕ) ≠ 0)] at hxy
       exact hy ((pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp hxy.symm)
   · rcases eq_or_ne y 0 with rfl | hy
     · exfalso
       rw [zero_pow (by norm_num : (3 : ℕ) ≠ 0)] at hxy
       exact hx ((pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp hxy)
     · have hux : (Units.mk0 x hx) ^ 3 = (Units.mk0 y hy) ^ 3 := by
         ext
         push_cast
         exact hxy
       have h := (powCoprime hcop).injective (a₁ := Units.mk0 x hx)
         (a₂ := Units.mk0 y hy) hux
       have := congrArg Units.val h
       simpa using this
 · intro y
   rcases eq_or_ne y 0 with rfl | hy
   · exact ⟨0, by simp⟩
   · obtain ⟨ux, hux⟩ := (powCoprime hcop).surjective (Units.mk0 y hy)
     refine ⟨ux.val, ?_⟩
     have := congrArg Units.val hux
     simpa using this
theorem chaCI (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) :
   ferPPC p = p + 1 := by
 have hbij := cubB p hp
 set e := Equiv.ofBijective _ hbij with he_def
 have hspec : ∀ z : ZMod p, (e.symm z) ^ 3 = z := by
   intro z
   exact e.apply_symm_apply z
 have haff : Nat.card (ferACP p) = p := by
   have heq : ferACP p ≃ ZMod p :=
     { toFun := fun s => s.1.1
       invFun := fun u => ⟨(u, e.symm (-1 - u ^ 3)), by
         show (1 : ZMod p) + u ^ 3 + (e.symm (-1 - u ^ 3)) ^ 3 = 0
         rw [hspec]
         ring⟩
       left_inv := fun s => by
         obtain ⟨⟨u, v⟩, hs⟩ := s
         simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and]
         apply hbij.1
         beta_reduce
         rw [hspec]
         have hv : v ^ 3 = -1 - u ^ 3 := by linear_combination hs
         exact hv.symm
       right_inv := fun u => rfl }
   rw [Nat.card_congr heq]
   exact Nat.card_zmod p
 have hinf : Nat.card (ferICP p) = 1 := by
   rw [Nat.card_eq_one_iff_unique]
   constructor
   · constructor
     intro a b
     obtain ⟨va, hva⟩ := a
     obtain ⟨vb, hvb⟩ := b
     have h : va = vb := by
       apply hbij.1
       beta_reduce
       have h1 : va ^ 3 = -1 := by linear_combination hva
       have h2 : vb ^ 3 = -1 := by linear_combination hvb
       rw [h1, h2]
     exact Subtype.ext h
   · exact ⟨⟨e.symm (-1), by
       show (1 : ZMod p) + (e.symm (-1)) ^ 3 = 0
       rw [hspec]
       ring⟩⟩
 unfold ferPPC
 rw [haff, hinf]
theorem traEZI (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) :
   fermatFrobeniusTrace p = 0 := by
 have h := chaCI p hp
 unfold fermatFrobeniusTrace
 rw [h]
 push_cast
 ring
theorem exiPF (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
   ∃ π : Eis, Primary π ∧ natNorm π = p ∧ ¬ Associated π (conj π) ∧
     (fermatFrobeniusTrace p : ℂ) = toC π + toC (conj π) := by
 have hpp : p.Prime := Fact.out
 obtain ⟨π, hπ, hπC⟩ := exPNJJ p hp
 have hnormR : ((natNorm π : ℤ) : ℝ) = (p : ℝ) := by
   have h1 := norSTC π
   rw [hπC, Complex.normSq_neg] at h1
   have h2 := jacJMC p hp
   rw [Complex.mul_conj] at h2
   have h3 : Complex.normSq (jacobiJ p hp) = (p : ℝ) := by exact_mod_cast h2
   rw [h3] at h1
   rw [natNC]
   exact h1.symm
 have hnorm : natNorm π = p := by exact_mod_cast hnormR
 have hconjP : Primary (conj π) := by
   obtain ⟨h1, h2⟩ := hπ
   refine ⟨?_, ?_⟩
   · rw [Eis.conj_re]
     have h3 : π.re - π.im - 1 = (π.re - 1) - π.im := by ring
     rw [h3]
     exact dvd_sub h1 h2
   · rw [Eis.conj_im]
     exact dvd_neg.mpr h2
 refine ⟨π, hπ, hnorm, ?_, ?_⟩
 · intro hass
   have heq : π = conj π := Primary.eq_of_associated hπ hconjP hass
   have him : π.im = 0 := by
     have h := congrArg Eis.im heq
     rw [Eis.conj_im] at h
     omega
   have hre : (p : ℤ) = π.re * π.re := by
     have h := natNC π
     rw [hnorm] at h
     have h4 : Eis.norm π = π.re * π.re - π.re * π.im + π.im * π.im := rfl
     rw [h4, him] at h
     linear_combination h
   have hre' : p = π.re.natAbs * π.re.natAbs := by
     have h5 := Int.natAbs_mul_self' π.re
     have h6 : (p : ℤ) = ((π.re.natAbs * π.re.natAbs : ℕ) : ℤ) := by
       rw [Nat.cast_mul, h5]
       exact hre
     exact_mod_cast h6
   rcases hpp.eq_one_or_self_of_dvd π.re.natAbs ⟨π.re.natAbs, hre'⟩ with h | h
   · rw [h] at hre'
     have h2 := hpp.two_le
     omega
   · rw [h] at hre'
     have h2 := hpp.two_le
     nlinarith
 · have hcount := chart_count_split p hp
   unfold fermatFrobeniusTrace
   push_cast
   rw [hcount, hπC, toC_conj, hπC, map_neg]
   ring
theorem fermat_hasse_bound : K3Lean.FermatHasseAngle.FerCHB := by
 intro p hpp hp3
 haveI : Fact p.Prime := ⟨hpp⟩
 have h3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
 rcases h3 with h | h | h
 · exfalso
   have hdvd : (3 : ℕ) ∣ p := Nat.dvd_of_mod_eq_zero h
   rcases Nat.Prime.eq_one_or_self_of_dvd hpp 3 hdvd with h1 | h1
   · omega
   · exact hp3 h1.symm
 · have hC : (fermatFrobeniusTrace p : ℂ)
       = -(jacobiJ p h + (starRingEnd ℂ) (jacobiJ p h)) := by
     have hcount := chart_count_split p h
     unfold fermatFrobeniusTrace
     push_cast
     rw [hcount]
     ring
   have htr : (fermatFrobeniusTrace p : ℝ) = -(2 * (jacobiJ p h).re) := by
     have hC2 : ((fermatFrobeniusTrace p : ℝ) : ℂ)
         = ((-(2 * (jacobiJ p h).re) : ℝ) : ℂ) := by
       push_cast
       rw [hC, Complex.add_conj]
       push_cast
       ring
     exact_mod_cast hC2
   rw [htr, abs_neg, abs_mul, abs_two]
   have hre := Complex.abs_re_le_norm (jacobiJ p h)
   have hJ := absJJ p h
   calc 2 * |(jacobiJ p h).re| ≤ 2 * ‖jacobiJ p h‖ := by linarith
     _ = 2 * Real.sqrt p := by rw [hJ]
 · rw [traEZI p h]
   simp
end
end K3Lean.CubicJacobi
end
section

namespace K3Lean.ElementaryPrimeLifting
open K3Lean.BrunTitchmarshReduction
open K3Lean.CMProof
open K3Lean.ErdosBrunTitchmarsh
open K3Lean.FiniteLifting
open K3Lean.SourceToPNT
open scoped BigOperators
noncomputable section
theorem caPICAO
   {a X r : Nat} (ha : 0 < a) (hr : r < a) :
   (priIC a X r).card ≤ (X + 1) / a + 1 := by
 let residueNumbers :=
   (Finset.range (X + 1)).filter (fun n => n ≡ r [MOD a])
 have hsub : priIC a X r ⊆ residueNumbers := by
   intro p hp
   have hpParts := Finset.mem_filter.mp hp
   change p ∈ (Finset.range (X + 1)).filter (fun n => n ≡ r [MOD a])
   rw [Finset.mem_filter]
   refine ⟨by simpa using hpParts.1, ?_⟩
   change p % a = r % a
   rw [hpParts.2.2, Nat.mod_eq_of_lt hr]
 calc
   (priIC a X r).card ≤ residueNumbers.card :=
     Finset.card_le_card hsub
   _ = (X + 1).count (fun n => n ≡ r [MOD a]) := by
     simp [residueNumbers, Nat.count_eq_card_filter_range]
   _ = (X + 1) / a + if r % a < (X + 1) % a then 1 else 0 :=
     Nat.count_modEq_card (X + 1) ha r
   _ ≤ (X + 1) / a + 1 := by split_ifs <;> omega
theorem caPICSL
   {A r : Nat} (hA : 1 < A) (hr : r < A) :
   (priIC A (A ^ 2) r).card ≤ A + 1 := by
 have h := caPICAO (X := A ^ 2) hA.pos hr
 have hdiv : (A ^ 2 + 1) / A = A := by
   rw [show A ^ 2 + 1 = A * A + 1 by ring,
     Nat.mul_add_div hA.pos, Nat.div_eq_of_lt hA]
   simp
 simpa [hdiv] using h
theorem glHPLLE
   {B : Nat} (F : CMHeckeFamily B)
   [NeZero (F.blocks.prod id)] :
   (gloHPL F).card ≤
     (F.blocks.prod id + 1) * (gloHU F).card := by
 let A := F.blocks.prod id
 have hA256 := cmHFPG2 F
 have hAone : 1 < A := lt_of_lt_of_le (by norm_num) hA256
 have hunion : (gloHPL F).card ≤
     ∑ u ∈ gloHU F,
       (priIC A F.cutoff (u : ZMod A).val).card :=
   Finset.card_biUnion_le
 calc
   (gloHPL F).card ≤
       ∑ u ∈ gloHU F,
         (priIC A F.cutoff (u : ZMod A).val).card := hunion
   _ = ∑ u ∈ gloHU F,
         (priIC A (A ^ 2) (u : ZMod A).val).card := by
     rw [F.cutoff_eq]
   _ ≤ ∑ _u ∈ gloHU F, (A + 1) := by
     refine Finset.sum_le_sum fun u _hu => ?_
     exact caPICSL hAone (ZMod.val_lt _)
   _ = (A + 1) * (gloHU F).card := by
     simp [Nat.mul_comm]
   _ = (F.blocks.prod id + 1) * (gloHU F).card := rfl
theorem sqLTBPB
   {A : Nat} (hA : 256 ≤ A) :
   A ^ 2 ≤
     3 * (Nat.log 2 A + 1) * (priBUT (A ^ 2)).card := by
 have hcheb := chPBSL hA
 have hlog := reLNLLT A
 have hPnonneg : (0 : Real) ≤ (priBUT (A ^ 2)).card := by
   positivity
 have hreal : (A : Real) ^ 2 ≤
     3 * ((Nat.log 2 A + 1 : Nat) : Real) *
       ((priBUT (A ^ 2)).card : Real) := by
   calc
     (A : Real) ^ 2 ≤
         3 * Real.log (A : Real) *
           ((priBUT (A ^ 2)).card : Real) := hcheb
     _ ≤ 3 * ((Nat.log 2 A + 1 : Nat) : Real) *
           ((priBUT (A ^ 2)).card : Real) := by
       exact mul_le_mul_of_nonneg_right
         (mul_le_mul_of_nonneg_left hlog (by norm_num)) hPnonneg
 exact_mod_cast hreal
theorem glHUDE
   {B : Nat} (F : CMHeckeFamily B)
   [NeZero (F.blocks.prod id)] :
   (F.blocks.prod id).totient ≤
     (14 * (Nat.log 2 (F.blocks.prod id) + 1)) *
       (gloHU F).card := by
 let A := F.blocks.prod id
 let P := (priBUT F.cutoff).card
 let G := (gloHPL F).card
 let H := (gloHU F).card
 let L := Nat.log 2 A + 1
 have hA256 := cmHFPG2 F
 have hApos : 0 < A := lt_of_lt_of_le (by norm_num) hA256
 have hcheb : A ^ 2 ≤ 3 * L * P := by
   dsimp [P, L, A]
   rw [F.cutoff_eq]
   exact sqLTBPB hA256
 have hprimeHeavy : 13 * P ≤ 30 * G := by
   simpa [P, G] using
     thMPBGH F
 have hclass : G ≤ (A + 1) * H := by
   simpa [A, G, H] using glHPLLE F
 have hAp1 : A + 1 ≤ 2 * A := by omega
 have hfirst : 13 * A ^ 2 ≤ 39 * L * P := by
   calc
     13 * A ^ 2 ≤ 13 * (3 * L * P) := Nat.mul_le_mul_left 13 hcheb
     _ = 39 * L * P := by ring
 have hsecond : 39 * L * P ≤ 90 * L * G := by
   calc
     39 * L * P = 3 * L * (13 * P) := by ring
     _ ≤ 3 * L * (30 * G) := Nat.mul_le_mul_left _ hprimeHeavy
     _ = 90 * L * G := by ring
 have hthird : 90 * L * G ≤ 180 * L * A * H := by
   calc
     90 * L * G ≤ 90 * L * ((A + 1) * H) :=
       Nat.mul_le_mul_left _ hclass
     _ ≤ 90 * L * ((2 * A) * H) :=
       Nat.mul_le_mul_left _ (Nat.mul_le_mul_right H hAp1)
     _ = 180 * L * A * H := by ring
 have hbig : 13 * A ^ 2 ≤ 180 * L * A * H :=
   hfirst.trans (hsecond.trans hthird)
 have hcancelForm : A * (13 * A) ≤ A * (180 * L * H) := by
   calc
     A * (13 * A) = 13 * A ^ 2 := by ring
     _ ≤ 180 * L * A * H := hbig
     _ = A * (180 * L * H) := by ring
 have hthirteen : 13 * A ≤ 180 * L * H :=
   Nat.le_of_mul_le_mul_left hcancelForm hApos
 have hscaled : 13 * A ≤ 13 * (14 * L * H) := by
   calc
     13 * A ≤ 180 * L * H := hthirteen
     _ ≤ 182 * L * H := by
       simpa only [Nat.mul_assoc] using
         (Nat.mul_le_mul_right (L * H) (show 180 ≤ 182 by norm_num))
     _ = 13 * (14 * L * H) := by ring
 have hA : A ≤ 14 * L * H :=
   Nat.le_of_mul_le_mul_left hscaled (by norm_num)
 exact (Nat.totient_le A).trans (by simpa [A, L, H] using hA)
theorem elPLOSP
   {B : Nat} (F : CMHeckeFamily B)
   (hpower :
     (14 * (Nat.log 2 (F.blocks.prod id) + 1)) *
         7 ^ F.blocks.card ≤ 10 ^ F.blocks.card) :
   ∃ a ∈ F.blocks,
     (locCS a).card *
         (priCT F.blocks F.cutoff a) ^ 3 ≤
       (bloPT a F.cutoff).card := by
 letI : NeZero (F.blocks.prod id) :=
   ⟨(cmHFPP F).ne'⟩
 have hdensity := glHUDE F
 obtain ⟨a, haHeavy⟩ :=
   exSPHOF F
     (14 * (Nat.log 2 (F.blocks.prod id) + 1)) hdensity hpower
 refine ⟨(a : Nat), a.2, ?_⟩
 have haPos : 0 < (a : Nat) :=
   Nat.zero_lt_of_lt (F.modulus_gt_one (a : Nat) a.2)
 exact robPL
   (a := (a : Nat)) (X := F.cutoff)
   (g := priCT F.blocks F.cutoff (a : Nat))
   haPos (by simpa [bloHU] using haHeavy)
end
end K3Lean.ElementaryPrimeLifting
end
section

namespace K3Lean.FermatDirichletCriterion
open Complex Filter Finset
open K3Lean.AbelMellinContinuation
open K3Lean.CanonicalFermatEuler
open K3Lean.HeckeBoundaryToMoment
open K3Lean.HeckeEulerNonvanishing
noncomputable section
structure FerPDM (theta : Nat -> Real) (m : Nat) where
 coeff : Nat -> Complex
 partial_sum_sqrt : ParSBO coeff (1 / 2 : Real)
 summable_gt_one : forall s : Complex, 1 < s.re -> LSeriesSummable coeff s
 euler_eq : forall s : Complex, 1 < s.re ->
   LSeries coeff s = expFPL theta m s
def FerRDM (theta : Nat -> Real) : Prop :=
 forall m : Nat, ReqHP m ->
   Nonempty (FerPDM theta m)
theorem fePECDM
   {theta : Nat -> Real} (h : FerRDM theta) :
   FerPEC theta := by
 intro m hm
 let D := Classical.choice (h m hm)
 refine ⟨abeMC2 D.coeff, ?_, ?_⟩
 · simpa [hecCD] using
     diOAMC D.partial_sum_sqrt
       (by norm_num : (0 : Real) <= 1 / 2)
 · intro s hs
   calc
     abeMC2 D.coeff s = LSeries D.coeff s :=
       abMCELS D.partial_sum_sqrt
         (by norm_num) (by linarith) (D.summable_gt_one s hs)
     _ = expFPL theta m s := D.euler_eq s hs
end
end K3Lean.FermatDirichletCriterion
end
section

namespace K3Lean.ManyBlockCM
open Filter Set
open K3Lean.BrunTitchmarshReduction
open K3Lean.CMHeckeReduction
open K3Lean.CMProof
open K3Lean.ElementaryPrimeLifting
open K3Lean.ErdosBrunTitchmarsh
open K3Lean.Expanded
open K3Lean.FiniteLifting
open K3Lean.LocalMultiplicativity
open K3Lean.LocalTraceFormula
open K3Lean.PublishedInputs
open K3Lean.SourceTheorems
open K3Lean.SourceToCM
open K3Lean.SourceToPNT
open K3Lean.StandardCorollaries
open scoped BigOperators Topology
noncomputable section
theorem taLGEM
   {B T n A : Nat}
   (hT : 20000 ≤ T) (hBT : B ≤ T) (hnT : n ≤ T)
   (hA : A ≤ 2 ^ (16 * n * T * cmBS B T)) :
   24 * B * (logLoss A) ^ 3 ≤ 2 ^ cmGE B T := by
 let m := cmBS B T
 let E := cmGE B T
 have hTone : 1 ≤ T := by omega
 have hE : E ≤ 130 * T := by
   dsimp [E, cmGE]
   omega
 have hlog : Nat.log 2 A ≤ 16 * n * T * m := by
   calc
     Nat.log 2 A ≤ Nat.log 2 (2 ^ (16 * n * T * m)) :=
       Nat.log_monotone hA
     _ = 16 * n * T * m := Nat.log_pow Nat.one_lt_two _
 have hm : m = 32 * T ^ 4 * E := by
   simp [m, E, cmBS, cmGD]
 have hlogCoarse : Nat.log 2 A + 1 ≤ 66561 * T ^ 7 := by
   calc
     Nat.log 2 A + 1 ≤ 16 * n * T * m + 1 :=
       Nat.add_le_add_right hlog 1
     _ ≤ 16 * T * T * m + 1 := by
       simpa only [Nat.mul_assoc] using Nat.add_le_add_right
         (Nat.mul_le_mul_right (T * m) (Nat.mul_le_mul_left 16 hnT)) 1
     _ = 512 * T ^ 6 * E + 1 := by rw [hm]; ring
     _ ≤ 512 * T ^ 6 * (130 * T) + 1 := by
       exact Nat.add_le_add_right
         (Nat.mul_le_mul_left (512 * T ^ 6) hE) 1
     _ = 66560 * T ^ 7 + 1 := by ring
     _ ≤ 66561 * T ^ 7 := by
       have hT7 : 1 ≤ T ^ 7 := Nat.one_le_pow 7 T hTone
       nlinarith
 have hloss : logLoss A ≤ 4 * (66561 * T ^ 7) ^ 4 := by
   simp only [logLoss]
   exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hlogCoarse 4)
 have hconstant :
     1536 * 66561 ^ 12 ≤ 2 ^ 128 * 20000 ^ 6 := by
   norm_num
 have hconstantT :
     1536 * 66561 ^ 12 ≤ 2 ^ 128 * T ^ 6 := by
   exact hconstant.trans
     (Nat.mul_le_mul_left (2 ^ 128) (Nat.pow_le_pow_left hT 6))
 have hBpow : B ≤ 2 ^ B := (Nat.lt_two_pow_self).le
 have hTpow : T ^ 90 ≤ 2 ^ (128 * T) := by
   calc
     T ^ 90 ≤ T ^ 128 := pow_le_pow_right' hTone (by norm_num)
     _ ≤ (2 ^ T) ^ 128 :=
       Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) 128
     _ = 2 ^ (128 * T) := by
       rw [← Nat.pow_mul]
       congr 1 <;> ring
 calc
   24 * B * (logLoss A) ^ 3
       ≤ 24 * B * (4 * (66561 * T ^ 7) ^ 4) ^ 3 :=
     Nat.mul_le_mul_left (24 * B) (Nat.pow_le_pow_left hloss 3)
   _ = (1536 * 66561 ^ 12) * B * T ^ 84 := by ring
   _ ≤ (2 ^ 128 * T ^ 6) * B * T ^ 84 := by
     simpa only [Nat.mul_assoc] using
       Nat.mul_le_mul_right (B * T ^ 84) hconstantT
   _ = 2 ^ 128 * B * T ^ 90 := by ring
   _ ≤ 2 ^ 128 * 2 ^ B * 2 ^ (128 * T) :=
     Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 128) hBpow) hTpow
   _ = 2 ^ E := by
     dsimp [E, cmGE]
     conv_rhs =>
       rw [show 128 * T + B + 128 = (128 + B) + 128 * T by ring]
     simp only [Nat.pow_add]
theorem eiMBMBS
   {A n : Nat} (hA : 2048 ≤ A)
   (hsize : 24 * n * (Nat.log 2 A + 1) ≤ A) :
   8 * n * A ≤ (priBUT (A ^ 2)).card := by
 let L := Nat.log 2 A + 1
 let P := (priBUT (A ^ 2)).card
 have hcheb := sqLTBPB
   (hA.trans' (by norm_num : 256 ≤ 2048))
 have hLpos : 0 < 3 * L := by simp [L]
 have hscaled : (3 * L) * (8 * n * A) ≤ (3 * L) * P := by
   calc
     (3 * L) * (8 * n * A) = (24 * n * L) * A := by ring
     _ ≤ A * A := Nat.mul_le_mul_right A (by simpa [L] using hsize)
     _ = A ^ 2 := by ring
     _ ≤ 3 * L * P := by simpa [L, P] using hcheb
     _ = (3 * L) * P := by ring
 exact Nat.le_of_mul_le_mul_left hscaled hLpos
theorem sqLLLTM
   {A a n : Nat}
   (hA : 2048 ≤ A) (haPos : 0 < a) (haA : a ≤ A)
   (hnPos : 0 < n)
   (hprime : 8 * n * A ≤ (priBUT (A ^ 2)).card)
   (hlogCube : 12 * n ≤ (Nat.log 2 A + 1) ^ 3) :
   A ^ 2 ≤ logLoss A * a.totient *
     ((priBUT (A ^ 2)).card / (8 * n * a.totient)) := by
 let P := (priBUT (A ^ 2)).card
 let phi := a.totient
 let d := 8 * n * phi
 let g := P / d
 let L := Nat.log 2 A + 1
 have hphiPos : 0 < phi := Nat.totient_pos.mpr haPos
 have hdPos : 0 < d := by
   dsimp [d]
   exact Nat.mul_pos (Nat.mul_pos (by norm_num) hnPos) hphiPos
 have hdP : d ≤ P := by
   dsimp [d, phi, P]
   exact (Nat.mul_le_mul_left (8 * n) ((Nat.totient_le a).trans haA)).trans
     hprime
 have hgPos : 0 < g := Nat.div_pos hdP hdPos
 have hP_lt : P < d * (g + 1) := by
   have hquot : P / d < P / d + 1 := Nat.lt_succ_self _
   have h := (Nat.div_lt_iff_lt_mul hdPos).mp hquot
   simpa [g, Nat.mul_comm] using h
 have hlogReal := reLNLLT A
 have hchebReal := chPBSL
   (hA.trans' (by norm_num : 256 ≤ 2048))
 have hPnonneg : (0 : Real) ≤ P := by positivity
 have hchebNat : A ^ 2 ≤ 3 * L * P := by
   have hreal : ((A ^ 2 : Nat) : Real) ≤ 3 * L * P := by
     rw [Nat.cast_pow]
     calc
       (A : Real) ^ 2 ≤ 3 * Real.log (A : Real) * (P : Real) := by
         simpa [P] using hchebReal
       _ ≤ 3 * (L : Real) * (P : Real) := by
         exact mul_le_mul_of_nonneg_right
           (mul_le_mul_of_nonneg_left hlogReal (by norm_num)) hPnonneg
   exact_mod_cast hreal
 have hlossFactor : 48 * n * L ≤ logLoss A := by
   have hmul := Nat.mul_le_mul_left (4 * L) hlogCube
   dsimp [L] at hmul ⊢
   simp only [logLoss]
   nlinarith
 have hpre : A ^ 2 ≤ 48 * n * L * phi * g := by
   calc
     A ^ 2 ≤ 3 * L * P := hchebNat
     _ ≤ 3 * L * (d * (g + 1)) :=
       Nat.mul_le_mul_left _ hP_lt.le
     _ = 24 * n * L * phi * (g + 1) := by simp [d]; ring
     _ ≤ 48 * n * L * phi * g := by
       have hgg : g + 1 ≤ 2 * g := by omega
       calc
         24 * n * L * phi * (g + 1) ≤
             24 * n * L * phi * (2 * g) :=
           Nat.mul_le_mul_left _ hgg
         _ = 48 * n * L * phi * g := by ring
 dsimp [P, phi, d, g, L] at hpre ⊢
 calc
   A ^ 2 ≤ 48 * n * (Nat.log 2 A + 1) * a.totient *
       ((priBUT (A ^ 2)).card / (8 * n * a.totient)) := hpre
   _ ≤ logLoss A * a.totient *
       ((priBUT (A ^ 2)).card / (8 * n * a.totient)) := by
     have h := Nat.mul_le_mul_right
       (a.totient *
         ((priBUT (A ^ 2)).card / (8 * n * a.totient)))
       hlossFactor
     simpa only [Nat.mul_assoc] using h
theorem liSLTP {k : Nat} (hk : 32 ≤ k) :
   99840 * (k + 1) ≤ 2 ^ k := by
 obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
 clear hk
 induction d with
 | zero => norm_num
 | succ d ih =>
     calc
       99840 * (32 + (d + 1) + 1) ≤
           2 * (99840 * (32 + d + 1)) := by omega
       _ ≤ 2 * 2 ^ (32 + d) := Nat.mul_le_mul_left 2 ih
       _ = 2 ^ (32 + (d + 1)) := by
         rw [show 32 + (d + 1) = (32 + d) + 1 by omega, pow_succ]
         exact Nat.mul_comm _ _
theorem biLSLSP
   {k T n m A : Nat}
   (hT : T = 2 ^ k)
   (hn : n = 24 * (k + 1))
   (hm : m ≤ 4160 * T ^ 5)
   (hlinear : 99840 * (k + 1) ≤ T)
   (hA : A ≤ 2 ^ (16 * n * T * m)) :
   Nat.log 2 A + 1 ≤ 17 * T ^ 7 := by
 have hlog : Nat.log 2 A ≤ 16 * n * T * m := by
   calc
     Nat.log 2 A ≤ Nat.log 2 (2 ^ (16 * n * T * m)) :=
       Nat.log_monotone hA
     _ = 16 * n * T * m := Nat.log_pow Nat.one_lt_two _
 have hTone : 1 ≤ T := by
   simp [hT]
   exact Nat.one_le_pow k 2 (by norm_num)
 calc
   Nat.log 2 A + 1 ≤ 16 * n * T * m + 1 :=
     Nat.add_le_add_right hlog 1
   _ ≤ 16 * n * T * (4160 * T ^ 5) + 1 :=
     Nat.add_le_add_right (Nat.mul_le_mul_left (16 * n * T) hm) 1
   _ = 16 * (99840 * (k + 1)) * T ^ 6 + 1 := by
     rw [hn]
     ring
   _ ≤ 16 * T * T ^ 6 + 1 :=
     Nat.add_le_add_right (Nat.mul_le_mul_right (T ^ 6)
       (Nat.mul_le_mul_left 16 hlinear)) 1
   _ = 16 * T ^ 7 + 1 := by ring
   _ ≤ 17 * T ^ 7 := by
     have hT7 : 1 ≤ T ^ 7 := Nat.one_le_pow 7 T hTone
     omega
theorem seFLSP
   {k T A : Nat}
   (hT : T = 2 ^ k)
   (hlog : Nat.log 2 A + 1 ≤ 17 * T ^ 7) :
   14 * (Nat.log 2 A + 1) ≤ 2 ^ (8 * (k + 1)) := by
 have hTone : 1 ≤ T := by
   simp [hT]
   exact Nat.one_le_pow k 2 (by norm_num)
 calc
   14 * (Nat.log 2 A + 1) ≤ 14 * (17 * T ^ 7) :=
     Nat.mul_le_mul_left 14 hlog
   _ = 238 * T ^ 7 := by ring
   _ ≤ 256 * T ^ 8 := by
     calc
       238 * T ^ 7 ≤ 256 * T * T ^ 7 := by
         exact Nat.mul_le_mul_right (T ^ 7) (by omega)
       _ = 256 * T ^ 8 := by ring
   _ = 2 ^ 8 * (2 ^ k) ^ 8 := by rw [hT]; norm_num
   _ = 2 ^ 8 * 2 ^ (k * 8) := by rw [← Nat.pow_mul]
   _ = 2 ^ (8 + k * 8) := (Nat.pow_add 2 8 (k * 8)).symm
   _ = 2 ^ (8 * (k + 1)) := by
     congr 1
     ring
theorem selPOS
   {k n C : Nat}
   (hn : n = 24 * (k + 1))
   (hC : C ≤ 2 ^ (8 * (k + 1))) :
   C * 7 ^ n ≤ 10 ^ n := by
 have hbase : 2 ^ 8 * 7 ^ 24 ≤ 10 ^ 24 := by norm_num
 calc
   C * 7 ^ n ≤ 2 ^ (8 * (k + 1)) * 7 ^ n :=
     Nat.mul_le_mul_right (7 ^ n) hC
   _ = 2 ^ (8 * (k + 1)) * 7 ^ (24 * (k + 1)) := by rw [hn]
   _ = (2 ^ 8 * 7 ^ 24) ^ (k + 1) := by
     rw [mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
   _ ≤ (10 ^ 24) ^ (k + 1) := Nat.pow_le_pow_left hbase (k + 1)
   _ = 10 ^ n := by
     rw [hn, ← Nat.pow_mul]
theorem maBPSC
   {T n A : Nat}
   (hT2048 : 2048 ≤ T)
   (hnFour : 4 ≤ n)
   (hnT : n ≤ T)
   (hlog : Nat.log 2 A + 1 ≤ 17 * T ^ 7)
   (hAlower : T ^ (8 * n) ≤ A) :
   2048 ≤ A ∧
     24 * n * (Nat.log 2 A + 1) ≤ A ∧
     12 * n ≤ (Nat.log 2 A + 1) ^ 3 := by
 have hTone : 1 ≤ T := hT2048.trans' (by norm_num)
 have hTtwo : 2 ≤ T := hT2048.trans' (by norm_num)
 have hTA : T ≤ A := by
   exact (le_self_pow hTone (by omega : 8 * n ≠ 0)).trans hAlower
 have hA2048 : 2048 ≤ A := hT2048.trans hTA
 have h408T : 408 ≤ T := hT2048.trans' (by norm_num)
 have hsize : 24 * n * (Nat.log 2 A + 1) ≤ A := by
   calc
     24 * n * (Nat.log 2 A + 1) ≤ 24 * n * (17 * T ^ 7) :=
       Nat.mul_le_mul_left (24 * n) hlog
     _ = 408 * n * T ^ 7 := by ring
     _ ≤ T * T * T ^ 7 := by
       exact Nat.mul_le_mul_right (T ^ 7) (Nat.mul_le_mul h408T hnT)
     _ = T ^ 9 := by ring
     _ ≤ T ^ (8 * n) := pow_le_pow_right' hTone (by omega)
     _ ≤ A := hAlower
 have htwoPowA : 2 ^ n ≤ A := by
   calc
     2 ^ n ≤ T ^ n := Nat.pow_le_pow_left hTtwo n
     _ ≤ T ^ (8 * n) := pow_le_pow_right' hTone (by omega)
     _ ≤ A := hAlower
 have hnLog : n ≤ Nat.log 2 A :=
   Nat.le_log_of_pow_le Nat.one_lt_two htwoPowA
 have hnL : n ≤ Nat.log 2 A + 1 := hnLog.trans (Nat.le_add_right _ _)
 have hnSquare : 16 ≤ n ^ 2 := by
   calc
     16 = 4 ^ 2 := by norm_num
     _ ≤ n ^ 2 := Nat.pow_le_pow_left hnFour 2
 have hcube : 12 * n ≤ (Nat.log 2 A + 1) ^ 3 := by
   calc
     12 * n ≤ 16 * n := Nat.mul_le_mul_right n (by norm_num)
     _ ≤ n ^ 2 * n := Nat.mul_le_mul_right n hnSquare
     _ = n ^ 3 := by ring
     _ ≤ (Nat.log 2 A + 1) ^ 3 := Nat.pow_le_pow_left hnL 3
 exact ⟨hA2048, hsize, hcube⟩
end
end K3Lean.ManyBlockCM
end
section

namespace K3Lean.FormalConjecturesTarget
open Filter
open K3Lean.Expanded
abbrev Triple := Nat × Nat × Nat
def tripleMultiset (t : Triple) : Multiset Nat :=
 {t.1, t.2.1, t.2.2}
private theorem sorT2 {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
   Multiset.sort ({a, b, c} : Multiset Nat) (· ≤ ·) = [a, b, c] := by
 change Multiset.sort (a ::ₘ b ::ₘ ({c} : Multiset Nat)) (· ≤ ·) = [a, b, c]
 rw [Multiset.sort_cons]
 · rw [Multiset.sort_cons]
   · simp
   · simp [hbc]
 · simp [hab, hab.trans hbc]
private theorem triMIO (n : Nat) :
   Set.InjOn tripleMultiset
     (↑((box n).filter (fun t => GooCT n t)) : Set Triple) := by
 rintro ⟨a, b, c⟩ habc ⟨x, y, z⟩ hxyz hmultiset
 simp only [Finset.mem_coe, Finset.mem_filter] at habc hxyz
 have hlist : [a, b, c] = [x, y, z] := by
   rw [← sorT2 habc.2.1 habc.2.2.1,
     ← sorT2 hxyz.2.1 hxyz.2.2.1]
   exact congrArg (fun P : Multiset Nat => Multiset.sort P (· ≤ ·)) hmultiset
 simpa using hlist
private theorem triMMT (n : Nat) :
   Set.MapsTo tripleMultiset
     (↑((box n).filter (fun t => GooCT n t)) : Set Triple)
     (Erdos979.solutionSet n 3) := by
 rintro ⟨a, b, c⟩ habc
 simp only [Finset.mem_coe, Finset.mem_filter] at habc
 rcases habc.2 with ⟨_hab, _hbc, ha, hb, hc, hsum⟩
 simp only [Erdos979.solutionSet, Set.mem_setOf_eq]
 refine ⟨by simp [tripleMultiset], ?_, ?_⟩
 · simpa [tripleMultiset, ha, hb, hc]
 · simpa [tripleMultiset, add_assoc] using hsum.symm
theorem f₃_le_solutionSet_encard (n : Nat) :
   (f₃ n : ℕ∞) ≤ (Erdos979.solutionSet n 3).encard := by
 rw [f₃]
 calc
   (((box n).filter (fun t => GooCT n t)).card : ℕ∞) =
       (↑((box n).filter (fun t => GooCT n t)) : Set Triple).encard := by
         exact (Set.encard_coe_eq_coe_finsetCard _).symm
   _ ≤ (Erdos979.solutionSet n 3).encard :=
     Set.encard_le_encard_of_injOn
       (triMMT n) (triMIO n)
theorem formal_conjectures_limsup_of_f₃_tail_unbounded
   (h : ∀ B N : Nat, ∃ n : Nat, N ≤ n ∧ B ≤ f₃ n) :
   Filter.limsup (fun n => (Erdos979.solutionSet n 3).encard)
     Filter.atTop = ⊤ := by
 apply ENat.eq_top_iff_forall_ge.mpr
 intro B
 apply Filter.le_limsup_of_frequently_le'
 rw [Filter.frequently_atTop]
 intro N
 obtain ⟨n, hn, hB⟩ := h B N
 exact ⟨n, hn, (Nat.cast_le.mpr hB).trans (f₃_le_solutionSet_encard n)⟩
end K3Lean.FormalConjecturesTarget
end
section

namespace K3Lean.WeakNegativeLocalGain
open K3Lean.FermatHasseAngle
open K3Lean.CMProof
open K3Lean.LocalMultiplicativity
open K3Lean.LocalTraceFormula
open K3Lean.PublishedInputs
open K3Lean.SourceTheorems
open K3Lean.SourceToCM
open K3Lean.TwoMomentHecke
noncomputable section
theorem weSTLHS
   (hHasse : FerCHB)
   {T p : Nat} (hT : 1 <= T)
   (hp : p ∈ weaNAP fermatTraceAngle (T ^ 8)) :
   (fermatFrobeniusTrace p : Real) <=
     -(((T ^ 4) / 2 : Nat) : Real) := by
 have hpShell := Finset.mem_filter.mp hp
 have hpParts := Finset.mem_filter.mp hpShell.1
 have hpPrime : Nat.Prime p := hpParts.2.1
 have hpSplit : p % 3 = 1 := hpParts.2.2
 have hpLower : T ^ 8 < p := (Finset.mem_Ioc.mp hpParts.1).1
 have hCos : Real.cos (fermatTraceAngle p) <= -(1 : Real) / 4 := hpShell.2
 have hData := spFTAD hHasse p hpPrime hpSplit
 have hpRealPos : (0 : Real) < p := by exact_mod_cast hpPrime.pos
 have hSqrtPos : 0 < Real.sqrt (p : Real) := Real.sqrt_pos.2 hpRealPos
 have hTraceSqrt :
     (fermatFrobeniusTrace p : Real) <= -Real.sqrt (p : Real) / 2 := by
   rw [hData.2]
   nlinarith
 have hScaleSqrt : ((T ^ 4 : Nat) : Real) < Real.sqrt (p : Real) := by
   apply Real.lt_sqrt_of_sq_lt
   have hcast : ((T ^ 8 : Nat) : Real) < (p : Real) := by exact_mod_cast hpLower
   push_cast at hcast ⊢
   nlinarith
 have hCastDiv : (((T ^ 4) / 2 : Nat) : Real) <=
     ((T ^ 4 : Nat) : Real) / 2 := by
   exact Nat.cast_div_le
 exact hTraceSqrt.trans (by nlinarith)
theorem weSTNZ
   (hHasse : FerCHB)
   {T p : Nat} (hT : 2 <= T)
   (hp : p ∈ weaNAP fermatTraceAngle (T ^ 8)) :
   fermatFrobeniusTrace p ≠ 0 := by
 have hTrace := weSTLHS hHasse (by omega : 1 <= T) hp
 have hDivPos : 0 < T ^ 4 / 2 := by
   apply Nat.div_pos
   · have := Nat.pow_le_pow_left hT 4
     norm_num at this ⊢
     omega
   · norm_num
 intro hZero
 rw [hZero] at hTrace
 have hDivPosReal : (0 : Real) < ((T ^ 4 / 2 : Nat) : Real) := by
   exact_mod_cast hDivPos
 nlinarith
theorem weSLCL
   (hHasse : FerCHB)
   {T p : Nat} (hT : 2 <= T)
   (hp : p ∈ weaNAP fermatTraceAngle (T ^ 8)) :
   (p - 1) * (p - 8 + T ^ 4 / 2) <=
     (locCS p).card := by
 have hpShell := Finset.mem_filter.mp hp
 have hpParts := Finset.mem_filter.mp hpShell.1
 have hpPrime : Nat.Prime p := hpParts.2.1
 have hpLower : T ^ 8 < p := (Finset.mem_Ioc.mp hpParts.1).1
 have hpThree : 3 < p := by
   have hPow : 2 ^ 8 <= T ^ 8 := Nat.pow_le_pow_left hT 8
   omega
 have hpEight : 8 <= p := by
   have : 2 ^ 8 <= T ^ 8 := Nat.pow_le_pow_left hT 8
   omega
 have hTraceReal := weSTLHS hHasse (by omega : 1 <= T) hp
 have hTraceInt : fermatFrobeniusTrace p <= -((T ^ 4 / 2 : Nat) : Int) := by
   exact_mod_cast hTraceReal
 have hFormula := feCLTF p hpPrime hpThree
   (weSTNZ hHasse hT hp)
 have hInt :
     (((p - 1) * (p - 8 + T ^ 4 / 2) : Nat) : Int) <=
       ((locCS p).card : Int) := by
   have hFactor :
       (p : Int) - 8 + (T ^ 4 / 2 : Nat) <=
         (p : Int) - 8 - fermatFrobeniusTrace p := by
     have hNeg : ((T ^ 4 / 2 : Nat) : Int) <=
         -fermatFrobeniusTrace p := by linarith
     linarith
   have hpOneInt : (1 : Int) <= p := by exact_mod_cast hpPrime.one_le
   have hLeftNonneg : (0 : Int) <= (p : Int) - 1 := by linarith
   have hMul := mul_le_mul_of_nonneg_left hFactor hLeftNonneg
   rw [hFormula]
   push_cast [Nat.cast_sub (by omega : 1 <= p), Nat.cast_sub hpEight] at ⊢
   simpa [Nat.cast_pow] using hMul
 exact_mod_cast hInt
theorem wePLGA
   {T p R : Nat}
   (hT : 2 <= T) (hpLower : T ^ 8 < p) (hpUpper : p <= 2 * T ^ 8)
   (hpEight : 8 <= p)
   (hR : (p - 1) * (p - 8 + T ^ 4 / 2) <= R) :
   cmGD T * (p * R) >=
     (cmGD T + 1) * (p - 1) ^ 3 := by
 let u := T ^ 4
 let v := u / 2
 have hu16 : 16 <= u := by
   dsimp [u]
   have := Nat.pow_le_pow_left hT 4
   norm_num at this ⊢
   exact this
 have hpLower' : u ^ 2 < p := by
   dsimp [u]
   convert hpLower using 1 <;> ring
 have hpUpper' : p <= 2 * u ^ 2 := by
   dsimp [u]
   convert hpUpper using 1 <;> ring
 have huv : u <= 2 * v + 1 := by
   have hDivision := Nat.mod_add_div u 2
   have hMod : u % 2 < 2 := Nat.mod_lt u (by norm_num)
   dsimp [v]
   omega
 have hBaseInt :
     ((32 : Int) * u + 1) * ((p : Int) - 1) ^ 3 <=
       32 * u *
         ((p : Int) * (((p : Int) - 1) * ((p : Int) - 8 + v))) := by
   have hu0 : (0 : Int) <= u := by positivity
   have hp0 : (0 : Int) <= p := by positivity
   have hpTwo : (2 : Int) <= p := by exact_mod_cast (by omega : 2 <= p)
   have hUV : (u : Int) <= 2 * (v : Int) + 1 := by exact_mod_cast huv
   have hUpper : (p : Int) <= 2 * (u : Int) ^ 2 := by exact_mod_cast hpUpper'
   have hU16 : (16 : Int) <= u := by exact_mod_cast hu16
   have hA : 0 <=
       (2 * (v : Int) + 1 - u) * (16 * (u : Int) * p) := by positivity
   have hB : 0 <=
       (p : Int) * (2 * (u : Int) ^ 2 - p) := by positivity
   have hC : 0 <=
       ((u : Int) - 16) * (u : Int) * p := by positivity
   have hD : 0 <= 16 * (u : Int) * ((p : Int) - 2) := by positivity
   have hE : 0 <= 2 * (p : Int) - 1 := by linarith
   nlinarith
 have hBase :
     (32 * u + 1) * (p - 1) ^ 3 <=
       32 * u * (p * ((p - 1) * (p - 8 + v))) := by
   have hpOne : 1 <= p := by omega
   have hCastInt :
       ((((32 * u + 1) * (p - 1) ^ 3 : Nat) : Int)) <=
         (((32 * u * (p * ((p - 1) * (p - 8 + v))) : Nat) : Int)) := by
     simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
       Nat.cast_pow]
     rw [Nat.cast_sub hpOne, Nat.cast_sub hpEight]
     exact hBaseInt
   exact_mod_cast hCastInt
 calc
   (cmGD T + 1) * (p - 1) ^ 3 <=
       cmGD T *
         (p * ((p - 1) * (p - 8 + T ^ 4 / 2))) := by
     simpa [cmGD, u, v, Nat.mul_assoc] using hBase
   _ <= cmGD T * (p * R) := by
     exact Nat.mul_le_mul_left (cmGD T)
       (Nat.mul_le_mul_left p hR)
theorem weSPLG
   (hHasse : FerCHB)
   {T p : Nat} (hT : 2 <= T)
   (hp : p ∈ weaNAP fermatTraceAngle (T ^ 8)) :
   cmGD T * (p * (locCS p).card) >=
     (cmGD T + 1) * p.totient ^ 3 := by
 have hpShell := Finset.mem_filter.mp hp
 have hpParts := Finset.mem_filter.mp hpShell.1
 have hpPrime : Nat.Prime p := hpParts.2.1
 have hpLower : T ^ 8 < p := (Finset.mem_Ioc.mp hpParts.1).1
 have hpUpper : p <= 2 * T ^ 8 := (Finset.mem_Ioc.mp hpParts.1).2
 have hpEight : 8 <= p := by
   have : 2 ^ 8 <= T ^ 8 := Nat.pow_le_pow_left hT 8
   omega
 rw [Nat.totient_prime hpPrime]
 exact wePLGA hT hpLower hpUpper hpEight
   (weSLCL hHasse hT hp)
theorem weaPLG
   (hHasse : FerCHB)
   {T : Nat} (hT : 2 <= T) (S : Finset Nat)
   (hS : S ⊆ weaNAP fermatTraceAngle (T ^ 8)) :
   (cmGD T + 1) ^ S.card *
       (S.prod id).totient ^ 3 <=
     cmGD T ^ S.card *
       ((S.prod id) * (locCS (S.prod id)).card) := by
 have hPrime : ∀ p ∈ S, Nat.Prime p := by
   intro p hp
   exact (Finset.mem_filter.mp
     (Finset.mem_filter.mp (hS hp)).1).2.1
 have hPointwise :
     ∏ p ∈ S,
         ((cmGD T + 1) * p.totient ^ 3) <=
       ∏ p ∈ S,
         (cmGD T * (p * (locCS p).card)) := by
   exact Finset.prod_le_prod' fun p hp =>
     weSPLG hHasse hT (hS hp)
 rw [loCSCPP S hPrime,
   totPP S hPrime]
 simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow,
   id_eq, mul_assoc] using hPointwise
theorem weaEBD
   (hHasse : FerCHB)
   {B T : Nat} (hT : 2 <= T) (S : Finset Nat)
   (hS : S ⊆ weaNAP fermatTraceAngle (T ^ 8))
   (hCard : S.card = cmBS B T) :
   2 ^ cmGE B T * (S.prod id).totient ^ 3 <=
     (S.prod id) * (locCS (S.prod id)).card := by
 let K := cmGD T
 let E := cmGE B T
 have hK : 0 < K := by simp [K, cmGD]; positivity
 have hCardKE : S.card = K * E := by
   simpa [K, E, cmBS] using hCard
 have hProduct := weaPLG hHasse hT S hS
 rw [hCardKE] at hProduct
 have hGroup := groLG (K := K) (E := E) hK
 have hScaled :
     (2 ^ E * K ^ (K * E)) * (S.prod id).totient ^ 3 <=
       K ^ (K * E) *
         ((S.prod id) * (locCS (S.prod id)).card) := by
   calc
     (2 ^ E * K ^ (K * E)) * (S.prod id).totient ^ 3 <=
         (K + 1) ^ (K * E) * (S.prod id).totient ^ 3 :=
       Nat.mul_le_mul_right _ hGroup
     _ <= K ^ (K * E) *
         ((S.prod id) * (locCS (S.prod id)).card) := by
       simpa [K] using hProduct
 have hCancel :
     K ^ (K * E) * (2 ^ E * (S.prod id).totient ^ 3) <=
       K ^ (K * E) *
         ((S.prod id) * (locCS (S.prod id)).card) := by
   simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hScaled
 have hKPow : 0 < K ^ (K * E) := pow_pos hK _
 have hResult := Nat.le_of_mul_le_mul_left hCancel hKPow
 simpa [E] using hResult
theorem weSPLTP
   {T p : Nat} (hT : 1 <= T)
   (hp : p ∈ weaNAP fermatTraceAngle (T ^ 8)) :
   p < 2 ^ (16 * T) := by
 have hpShell := Finset.mem_filter.mp hp
 have hpParts := Finset.mem_filter.mp hpShell.1
 have hpUpper : p <= 2 * T ^ 8 := (Finset.mem_Ioc.mp hpParts.1).2
 have hTlt : T < 2 ^ T := Nat.lt_two_pow_self
 have hTpow : T ^ 8 < (2 ^ T) ^ 8 :=
   Nat.pow_lt_pow_left hTlt (by norm_num)
 calc
   p <= 2 * T ^ 8 := hpUpper
   _ < 2 * (2 ^ T) ^ 8 := by omega
   _ = 2 ^ 1 * 2 ^ (T * 8) := by rw [Nat.pow_mul]; norm_num
   _ = 2 ^ (1 + T * 8) := (Nat.pow_add 2 1 (T * 8)).symm
   _ <= 2 ^ (16 * T) := by
     apply pow_le_pow_right'
     · norm_num
     · omega
theorem weSSPL
   {B T : Nat} (hT : 1 <= T)
   (S : Finset Nat)
   (hS : S ⊆ weaNAP fermatTraceAngle (T ^ 8))
   (hCard : S.card = cmBS B T) :
   S.prod id <= 2 ^ (16 * T * cmBS B T) := by
 calc
   S.prod id <= S.prod (fun _p => 2 ^ (16 * T)) := by
     exact Finset.prod_le_prod' fun p hp =>
       (weSPLTP hT (hS hp)).le
   _ = (2 ^ (16 * T)) ^ S.card := by simp
   _ = 2 ^ (16 * T * cmBS B T) := by
     rw [hCard, ← Nat.pow_mul]
end
end K3Lean.WeakNegativeLocalGain
end
section

namespace K3Lean.TwoMomentFinal
open Filter Set
open K3Lean.CMHeckeReduction
open K3Lean.CMProof
open K3Lean.ElementaryPrimeLifting
open K3Lean.Expanded
open K3Lean.FermatHasseAngle
open K3Lean.FiniteLifting
open K3Lean.FormalConjecturesTarget
open K3Lean.HeckeDeuringReduction
open K3Lean.LocalMultiplicativity
open K3Lean.ManyBlockCM
open K3Lean.SourceToCM
open K3Lean.SourceToPNT
open K3Lean.StandardCorollaries
open K3Lean.TwoMomentHecke
open K3Lean.WeakNegativeLocalGain
open scoped BigOperators Topology
noncomputable section
theorem exSWMWA
   (H : WeaNAA fermatTraceAngle) (B : Nat) :
   ∃ k T n : Nat,
     32 <= k /\ T = 2 ^ k /\ B <= T /\
     n = 24 * (k + 1) /\ n <= T /\
     n * cmBS B T <=
       (weaNAP fermatTraceAngle (T ^ 8)).card := by
 obtain ⟨T0, hAfter⟩ := eventually_atTop.1 H
 let k := max T0 (max B 32)
 let T := 2 ^ k
 let n := 24 * (k + 1)
 have hT0k : T0 <= k := le_max_left _ _
 have hBk : B <= k :=
   (le_max_left B 32).trans (le_max_right T0 _)
 have h32k : 32 <= k :=
   (le_max_right B 32).trans (le_max_right T0 _)
 have hkT : k <= T := by
   dsimp [T]
   exact Nat.lt_two_pow_self.le
 have hBT : B <= T := hBk.trans hkT
 have hT0T : T0 <= T := hT0k.trans hkT
 have hLinear : 99840 * (k + 1) <= T := by
   simpa [T] using liSLTP h32k
 have hnT : n <= T := by
   dsimp [n]
   exact (Nat.mul_le_mul_right (k + 1) (by norm_num : 24 <= 99840)).trans
     hLinear
 have hE : cmGE B T <= 130 * T := by
   simp [cmGE]
   omega
 have hm : cmBS B T <= 4160 * T ^ 5 := by
   calc
     cmBS B T = 32 * T ^ 4 * cmGE B T := by
       simp [cmBS, cmGD]
     _ <= 32 * T ^ 4 * (130 * T) :=
       Nat.mul_le_mul_left (32 * T ^ 4) hE
     _ = 4160 * T ^ 5 := by ring
 have hSize : n * cmBS B T <= T ^ 6 := by
   calc
     n * cmBS B T <= n * (4160 * T ^ 5) :=
       Nat.mul_le_mul_left n hm
     _ = 99840 * (k + 1) * T ^ 5 := by simp [n]; ring
     _ <= T * T ^ 5 := Nat.mul_le_mul_right (T ^ 5) hLinear
     _ = T ^ 6 := by ring
 have hSector := hAfter T hT0T
 exact ⟨k, T, n, h32k, rfl, hBT, rfl, hnT, hSize.trans hSector⟩
theorem exists_many_block_family_of_weak_abundance
   (hHasse : FerCHB)
   (H : WeaNAA fermatTraceAngle) (B : Nat) :
   ∃ F : CMHeckeFamily B,
     (14 * (Nat.log 2 (F.blocks.prod id) + 1)) *
         7 ^ F.blocks.card <= 10 ^ F.blocks.card := by
 obtain ⟨k, T, n, hk, hT, hBT, hn, hnT, hSectorCard⟩ :=
   exSWMWA H B
 let sector := weaNAP fermatTraceAngle (T ^ 8)
 let m := cmBS B T
 obtain ⟨S, hSsub, hScard, hSpair⟩ :=
   exDFCB
     (S := sector) (m := m) (n := n) hSectorCard
 let a : Fin n -> Nat := fun i => (S i).prod id
 let blocks : Finset Nat := Finset.univ.image a
 let A := blocks.prod id
 let X := A ^ 2
 have hLinear : 99840 * (k + 1) <= T := by
   rw [hT]
   exact liSLTP hk
 have hT2048 : 2048 <= T := by omega
 have hTlarge : 20000 <= T := by omega
 have hTone : 1 <= T := by omega
 have hTtwo : 2 <= T := by omega
 have hnFour : 4 <= n := by rw [hn]; omega
 have hnPos : 0 < n := by omega
 have hmPos : 0 < m := by
   simp [m, cmBS, cmGD, cmGE]
   positivity
 have hSnonempty : ∀ i, (S i).Nonempty := by
   intro i
   apply Finset.card_pos.mp
   rw [hScard i]
   exact hmPos
 have hSprime : ∀ i p, p ∈ S i -> p.Prime := by
   intro i p hp
   have hpSector := hSsub i hp
   exact (Finset.mem_filter.mp
     (Finset.mem_filter.mp hpSector).1).2.1
 have haOne : ∀ i, 1 < a i := by
   intro i
   exact prFPGO (hSnonempty i) (hSprime i)
 have haCoprime : ∀ ⦃i j : Fin n⦄, i ≠ j -> (a i).Coprime (a j) := by
   intro i j hij
   exact copPFP (hSpair hij) (hSprime i) (hSprime j)
 have haInjective : Function.Injective a := by
   intro i j hij
   by_contra hne
   exact (neOCOOL (haOne i) (haCoprime hne)) hij
 have hBlocksCard : blocks.card = n := by
   dsimp [blocks]
   rw [Finset.card_image_of_injective _ haInjective, Finset.card_univ,
     Fintype.card_fin]
 have hBlocksNonempty : blocks.Nonempty := by
   apply Finset.card_pos.mp
   rw [hBlocksCard]
   exact hnPos
 have hBlocksOne : ∀ q ∈ blocks, 1 < q := by
   intro q hq
   obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hq
   exact haOne i
 have hBlocksCoprime :
     ∀ q ∈ blocks, ∀ r ∈ blocks, q ≠ r -> q.Coprime r := by
   intro q hq r hr hqr
   obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hq
   obtain ⟨j, _hj, rfl⟩ := Finset.mem_image.mp hr
   exact haCoprime (fun hij => hqr (congrArg a hij))
 have hAproduct : A = ∏ i : Fin n, a i := by
   dsimp [A, blocks]
   rw [Finset.prod_image haInjective.injOn]
   simp
 have haBound : ∀ i, a i <= 2 ^ (16 * T * m) := by
   intro i
   apply weSSPL hTone (S i)
   · simpa [sector] using hSsub i
   · simpa [m] using hScard i
 have hAbound : A <= 2 ^ (16 * n * T * m) := by
   rw [hAproduct]
   calc
     (∏ i : Fin n, a i) <= ∏ _i : Fin n, 2 ^ (16 * T * m) :=
       Finset.prod_le_prod' fun i _hi => haBound i
     _ = (2 ^ (16 * T * m)) ^ n := by simp
     _ = 2 ^ (16 * T * m * n) :=
       (Nat.pow_mul 2 (16 * T * m) n).symm
     _ = 2 ^ (16 * n * T * m) := by
       congr 1
       ring
 have haLower : ∀ i, T ^ 8 <= a i := by
   intro i
   obtain ⟨p, hp⟩ := hSnonempty i
   have hpSector := Finset.mem_filter.mp (hSsub i hp)
   have hpSplitShell := Finset.mem_filter.mp hpSector.1
   have hpLower : T ^ 8 < p := (Finset.mem_Ioc.mp hpSplitShell.1).1
   have hpProduct : p <= a i :=
     Finset.single_le_prod' (f := id)
       (fun q hq => (hSprime i q hq).one_le) hp
   exact hpLower.le.trans hpProduct
 have hAlower : T ^ (8 * n) <= A := by
   rw [hAproduct, Nat.pow_mul]
   calc
     (T ^ 8) ^ n = ∏ _i : Fin n, T ^ 8 := by simp
     _ <= ∏ i : Fin n, a i :=
       Finset.prod_le_prod' fun i _hi => haLower i
 have hE : cmGE B T <= 130 * T := by
   simp [cmGE]
   omega
 have hmBound : m <= 4160 * T ^ 5 := by
   calc
     m = 32 * T ^ 4 * cmGE B T := by
       simp [m, cmBS, cmGD]
     _ <= 32 * T ^ 4 * (130 * T) :=
       Nat.mul_le_mul_left (32 * T ^ 4) hE
     _ = 4160 * T ^ 5 := by ring
 have hLog : Nat.log 2 A + 1 <= 17 * T ^ 7 :=
   biLSLSP hT hn hmBound hLinear hAbound
 obtain ⟨hA2048, hSize, hLogCube⟩ :=
   maBPSC hT2048 hnFour hnT hLog hAlower
 have hPrime : 8 * n * A <= (priBUT (A ^ 2)).card :=
   eiMBMBS hA2048 hSize
 have hTarget : 24 * B * (logLoss A) ^ 3 <=
     2 ^ cmGE B T :=
   taLGEM hTlarge hBT hnT
     (by simpa [m] using hAbound)
 have hFactor : 14 * (Nat.log 2 A + 1) <= 2 ^ (8 * (k + 1)) :=
   seFLSP hT hLog
 have hSelectorN :
     (14 * (Nat.log 2 A + 1)) * 7 ^ n <= 10 ^ n :=
   selPOS hn hFactor
 have hFamilyGrowth : ∀ q ∈ blocks,
     ((3 * X ^ 3) / q + 1) * B <=
       (locCS q).card *
         (priCT blocks X q) ^ 3 := by
   intro q hq
   obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hq
   have haiA : a i <= A := by
     dsimp [A]
     exact Finset.single_le_prod'
       (fun r hr => (hBlocksOne r hr).le)
       (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
   have haiPos : 0 < a i := Nat.zero_lt_of_lt (haOne i)
   have hScale : X <= logLoss A * (a i).totient *
       priCT blocks X (a i) := by
     have hSquare := sqLLLTM
       hA2048 haiPos haiA hnPos hPrime hLogCube
     dsimp [X, priCT]
     rw [hBlocksCard]
     simpa [A] using hSquare
   have haiX3 : a i <= X ^ 3 := by
     calc
       a i <= A := haiA
       _ <= A ^ 6 := le_self_pow (by omega) (by norm_num)
       _ = X ^ 3 := by simp [X]; ring
   have hDensity := weaEBD hHasse
     hTtwo (S i) (by simpa [sector] using hSsub i)
       (by simpa [m] using hScard i)
   have hLocal : 24 * B * (logLoss A) ^ 3 * (a i).totient ^ 3 <=
       a i * (locCS (a i)).card := by
     exact (Nat.mul_le_mul_right ((a i).totient ^ 3) hTarget).trans hDensity
   have hCert := ceGOSB
     (B := B) (a := a i) (X := X)
     (g := priCT blocks X (a i)) (D := logLoss A)
     haiPos haiX3 hScale hLocal
   exact (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 6)).trans hCert
 let F : CMHeckeFamily B :=
   { blocks := blocks
     cutoff := X
     blocks_nonempty := hBlocksNonempty
     enough_blocks := by rw [hBlocksCard, hn]; omega
     modulus_gt_one := hBlocksOne
     pairwise_coprime := hBlocksCoprime
     cutoff_eq := rfl
     growth := hFamilyGrowth }
 refine ⟨F, ?_⟩
 simpa [F, A, hBlocksCard] using hSelectorN
theorem cmBPIWA
   (hHasse : FerCHB)
   (H : WeaNAA fermatTraceAngle) :
   CMBPI := by
 intro B
 obtain ⟨F, hSelector⟩ :=
   exists_many_block_family_of_weak_abundance hHasse H B
 obtain ⟨a, ha, hLift⟩ := elPLOSP F hSelector
 exact ⟨F.toBlockCertificate a ha hLift⟩
theorem er9KFHM
   (hHasse : FerCHB)
   (hMoments : FirTHM fermatTraceAngle)
   (hAP : PrNTMTO) :
   Filter.limsup (fun n => (Erdos979.solutionSet n 3).encard)
     Filter.atTop = ⊤ := by
 have hAbundance : WeaNAA fermatTraceAngle :=
   weNAATM fermatTraceAngle hMoments hAP
 have hUnbounded : ∀ B : Nat, ∃ n : Nat, B <= f₃ n :=
   f₃IFCB
     (cmBPIWA hHasse hAbundance)
 exact formal_conjectures_limsup_of_f₃_tail_unbounded
   (naLEIOU hUnbounded)
end
end K3Lean.TwoMomentFinal
end
section

namespace K3Lean.HeckeBoundaryFinal
open Filter
open K3Lean.AuditedWienerIkehara
open K3Lean.CanonicalFermatEuler
open K3Lean.ExplicitFermatHecke
open K3Lean.FermatHasseAngle
open K3Lean.FormalConjecturesTarget
open K3Lean.FermatDirichletCriterion
open K3Lean.HeckeDeuringReduction
open K3Lean.HeckeEulerNonvanishing
open K3Lean.HeckeTwoMomentBoundary
open K3Lean.TwoMomentFinal
open K3Lean.WikipediaFermatHecke
noncomputable section
theorem er9KFLB
   (hHasse : FerCHB)
   (hWI : PNTPlusWienerIkehara)
   (hHecke : FiTHLBD fermatTraceAngle)
   (hAP : PrNTMTO) :
   Filter.limsup (fun n => (Erdos979.solutionSet n 3).encard)
     Filter.atTop = ⊤ := by
 apply er9KFHM hHasse
 · exact fiTHMBD
     hWI fermatTraceAngle hHecke hAP
 · exact hAP
theorem er9KFHH
   (hHasse : FerCHB)
   (hWI : PNTPlusWienerIkehara)
   (hHecke : FiTHHD fermatTraceAngle)
   (hAP : PrNTMTO) :
   Filter.limsup (fun n => (Erdos979.solutionSet n 3).encard)
     Filter.atTop = ⊤ := by
 exact er9KFLB hHasse hWI
   (fiTBDHD fermatTraceAngle hHecke) hAP
theorem er9KFHT
   (hHasse : FerCHB)
   (hWI : PNTPlusWienerIkehara)
   (hHecke : FerHT fermatTraceAngle)
   (hAP : PrNTMTO) :
   Filter.limsup (fun n => (Erdos979.solutionSet n 3).encard)
     Filter.atTop = ⊤ := by
 exact er9KFHH hHasse hWI
   hHecke.toFTHHD hAP
theorem er9KFHC
   (hHasse : FerCHB)
   (hWI : PNTPlusWienerIkehara)
   (hEuler : FerHEI fermatTraceAngle)
   (hAnalytic : FerHAC hEuler)
   (hAP : PrNTMTO) :
   Filter.limsup (fun n => (Erdos979.solutionSet n 3).encard)
     Filter.atTop = ⊤ := by
 exact er9KFHT hHasse hWI
   (hEuler.witAC hAnalytic) hAP
theorem er9KFEC
   (hHasse : FerCHB)
   (hWI : PNTPlusWienerIkehara)
   (hContinuation : FerPEC fermatTraceAngle)
   (hAP : PrNTMTO) :
   Filter.limsup (fun n => (Erdos979.solutionSet n 3).encard)
     Filter.atTop = ⊤ := by
 let hEuler := ideOC hContinuation
 exact er9KFHC hHasse hWI hEuler
   (anaCOC hContinuation) hAP
theorem erdos_979_k3_from_fermat_dirichlet_models
   (hHasse : FerCHB)
   (hWI : PNTPlusWienerIkehara)
   (hModels : FerRDM fermatTraceAngle)
   (hAP : PrNTMTO) :
   Filter.limsup (fun n => (Erdos979.solutionSet n 3).encard)
     Filter.atTop = ⊤ := by
 exact er9KFEC hHasse hWI
   (fePECDM hModels) hAP
end
end K3Lean.HeckeBoundaryFinal
end
section

namespace K3Lean.PrimaryDiskBound
open Complex Finset Asymptotics Filter
open K3Lean.Eisenstein K3Lean.Eisenstein.Eis
noncomputable section
def u (z : ℂ) : ℂ := z / (‖z‖ : ℝ)
@[simp] lemma u_zero : u 0 = 0 := by simp [u]
lemma abs_u {z : ℂ} (hz : z ≠ 0) : ‖u z‖ = 1 := by
 simp [u, norm_ne_zero_iff.mpr hz]
lemma norm_u_le (z : ℂ) : ‖u z‖ ≤ 1 := by
 by_cases hz : z = 0
 · simp [hz]
 · rw [abs_u hz]
lemma u_mul (z w : ℂ) : u (z * w) = u z * u w := by
 unfold u
 rw [_root_.norm_mul]
 push_cast
 rw [div_mul_div_comm]
lemma uSP {t : ℝ} (ht : 0 < t) (z : ℂ) : u (t * z) = u z := by
 unfold u
 rw [_root_.norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
 push_cast
 exact mul_div_mul_left z ((‖z‖ : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr ht.ne')
lemma poSPNL {a b : ℂ} (ha : ‖a‖ = 1)
   (hb : ‖b‖ = 1) (m : ℕ) :
   ‖a ^ m - b ^ m‖ ≤ m * ‖a - b‖ := by
 induction m with
 | zero => simp
 | succ m ih =>
   have key : a ^ (m + 1) - b ^ (m + 1) =
       a * (a ^ m - b ^ m) + (a - b) * b ^ m := by
     ring
   calc ‖a ^ (m + 1) - b ^ (m + 1)‖
       ≤ ‖a * (a ^ m - b ^ m)‖ + ‖(a - b) * b ^ m‖ := by
         rw [key]
         exact norm_add_le _ _
     _ = ‖a ^ m - b ^ m‖ + ‖a - b‖ := by
         rw [_root_.norm_mul, _root_.norm_mul, ha, norm_pow, hb, one_mul,
           one_pow, mul_one]
     _ ≤ m * ‖a - b‖ + ‖a - b‖ := by
         have := norm_nonneg (a - b)
         nlinarith [ih]
     _ = (m + 1 : ℕ) * ‖a - b‖ := by
         push_cast
         ring
lemma uSUNL {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
   ‖u z - u w‖ ≤ 2 * ‖z - w‖ / ‖z‖ := by
 have hz0 : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
 have hw0 : (0 : ℝ) < ‖w‖ := norm_pos_iff.mpr hw
 have hzC : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by
   exact_mod_cast hz0.ne'
 have hwC : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by
   exact_mod_cast hw0.ne'
 have key : u z - u w =
     (z - w) / (‖z‖ : ℂ) + (w / ‖w‖) * (((‖w‖ - ‖z‖ : ℝ) : ℂ) / (‖z‖ : ℂ)) := by
   unfold u
   push_cast
   field_simp
   ring
 rw [key]
 have h1 : ‖(z - w) / (‖z‖ : ℂ)‖ = ‖z - w‖ / ‖z‖ := by
   rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz0.le]
 have h2 : ‖(w / ‖w‖) * (((‖w‖ - ‖z‖ : ℝ) : ℂ) / (‖z‖ : ℂ))‖ =
     |‖w‖ - ‖z‖| / ‖z‖ := by
   rw [_root_.norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
     Complex.norm_real, Real.norm_of_nonneg hz0.le, Real.norm_of_nonneg hw0.le,
     Real.norm_eq_abs, div_self hw0.ne', one_mul]
 have h3 : |‖w‖ - ‖z‖| ≤ ‖z - w‖ := by
   rw [abs_sub_comm]
   exact abs_norm_sub_norm_le z w
 calc ‖(z - w) / (‖z‖ : ℂ) + (w / ‖w‖) * (((‖w‖ - ‖z‖ : ℝ) : ℂ) / (‖z‖ : ℂ))‖
     ≤ ‖(z - w) / (‖z‖ : ℂ)‖ + ‖(w / ‖w‖) * (((‖w‖ - ‖z‖ : ℝ) : ℂ) / (‖z‖ : ℂ))‖ :=
       norm_add_le _ _
   _ = ‖z - w‖ / ‖z‖ + |‖w‖ - ‖z‖| / ‖z‖ := by rw [h1, h2]
   _ ≤ ‖z - w‖ / ‖z‖ + ‖z - w‖ / ‖z‖ := by
       gcongr
   _ = 2 * ‖z - w‖ / ‖z‖ := by ring
def normLe (N : ℕ) : Finset Eis :=
 ((Finset.Icc (-(2 * (N : ℤ))) (2 * N)) ×ˢ (Finset.Icc (-(2 * (N : ℤ))) (2 * N))).image
     (fun ab => (⟨ab.1, ab.2⟩ : Eis))
   |>.filter (fun α => α ≠ 0 ∧ natNorm α ≤ N)
lemma memNL {N : ℕ} {α : Eis} :
   α ∈ normLe N ↔ α ≠ 0 ∧ natNorm α ≤ N := by
 unfold normLe
 rw [Finset.mem_filter]
 constructor
 · rintro ⟨-, h⟩
   exact h
 · rintro ⟨h0, hn⟩
   refine ⟨?_, h0, hn⟩
   rw [Finset.mem_image]
   obtain ⟨h1, h2⟩ := coBONNL hn
   exact ⟨(α.re, α.im), Finset.mem_product.mpr ⟨h1, h2⟩, by apply Eis.ext <;> rfl⟩
theorem carNLL (N : ℕ) : (normLe N).card ≤ 50 * (N + 1) := by
 classical
 set s := Nat.sqrt N with hs_def
 set t : ℤ := 2 * (s : ℤ) + 2 with ht_def
 have hsqN : (N : ℤ) < ((s : ℤ) + 1) ^ 2 := by
   have := Nat.lt_succ_sqrt N
   push_cast
   nlinarith [this]
 have h4N : 4 * (N : ℤ) < t ^ 2 := by
   rw [ht_def]
   nlinarith
 have key : normLe N ⊆
     ((Finset.Icc (-t) t) ×ˢ (Finset.Icc (-t) t)).image
       (fun ab => (⟨ab.1, ab.2⟩ : Eis)) := by
   intro α hα
   rw [memNL] at hα
   obtain ⟨h0, hn⟩ := hα
   rw [Finset.mem_image]
   refine ⟨(α.re, α.im), ?_, by apply Eis.ext <;> rfl⟩
   rw [Finset.mem_product]
   have h4 := fouMN α
   have hc := natNC α
   have hnZ : norm α ≤ (N : ℤ) := by omega
   have hb2 : α.im ^ 2 ≤ 4 * (N : ℤ) := by
     nlinarith [sq_nonneg (2 * α.re - α.im)]
   have hab2 : (2 * α.re - α.im) ^ 2 ≤ 4 * (N : ℤ) := by
     nlinarith [sq_nonneg α.im]
   have hb : -t ≤ α.im ∧ α.im ≤ t := by
     constructor <;> nlinarith [sq_nonneg (α.im + t), sq_nonneg (α.im - t)]
   have hab : -t ≤ 2 * α.re - α.im ∧ 2 * α.re - α.im ≤ t := by
     constructor <;>
       nlinarith [sq_nonneg (2 * α.re - α.im + t), sq_nonneg (2 * α.re - α.im - t)]
   constructor
   · rw [Finset.mem_Icc]
     constructor <;> omega
   · rw [Finset.mem_Icc]
     exact hb
 calc (normLe N).card
     ≤ (((Finset.Icc (-t) t) ×ˢ (Finset.Icc (-t) t)).image
         (fun ab => (⟨ab.1, ab.2⟩ : Eis))).card := Finset.card_le_card key
   _ ≤ ((Finset.Icc (-t) t) ×ˢ (Finset.Icc (-t) t)).card :=
       Finset.card_image_le
   _ = (Finset.Icc (-t) t).card * (Finset.Icc (-t) t).card :=
       Finset.card_product _ _
   _ ≤ 50 * (N + 1) := by
       rw [Int.card_Icc]
       have hcard : (t + 1 - -t).toNat = 4 * s + 5 := by
         rw [ht_def]
         omega
       rw [hcard]
       have hsN : s * s ≤ N := by
         have h := Nat.sqrt_le' N
         rwa [pow_two] at h
       nlinarith [hsN]
lemma sum_one_div_sqrt_le (n : ℕ) :
   ∑ i ∈ Finset.range n, (1 : ℝ) / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt n := by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [Finset.sum_range_succ]
   have h1 : Real.sqrt ((n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
   have h2 : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
   have h3 : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
   have h4 : (0 : ℝ) ≤ Real.sqrt ((n : ℝ)) := Real.sqrt_nonneg _
   have hkey : (1 : ℝ) / Real.sqrt ((n : ℝ) + 1)
       ≤ 2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt ((n : ℝ))) := by
     rw [div_le_iff₀ h3]
     nlinarith [h1, h2, h3, h4,
       sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt ((n : ℝ)))]
   have hc1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
     push_cast
     ring
   calc (∑ i ∈ Finset.range n, (1 : ℝ) / Real.sqrt ((i : ℝ) + 1))
         + 1 / Real.sqrt ((n : ℝ) + 1)
       ≤ 2 * Real.sqrt ((n : ℝ))
         + 2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt ((n : ℝ))) :=
         add_le_add ih hkey
     _ = 2 * Real.sqrt ((n : ℝ) + 1) := by ring
     _ = 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by rw [hc1]
private lemma radialEstimate (M A : ℕ) (hM : 1 ≤ M)
   (hA_def : A = Nat.sqrt ((4 * M - 1) / 3))
   (g : ℕ → ℝ) (hg_def : g = fun (k : ℕ) => 2 / Real.sqrt (1 + 3 * (A : ℝ) * (k : ℝ))) :
   ∀ a ∈ Finset.Icc (-(M : ℤ)) M,
     (if 3 * a ^ 2 < 4 * M then (1 : ℝ) / Real.sqrt ((M : ℝ) - 3 / 4 * (a : ℝ) ^ 2) else 0)
       ≤ (if a.natAbs ≤ A then g (A - a.natAbs) else 0) := by
 have hA1 : 3 * (A * A) ≤ 4 * M - 1 := by
   have h : A * A ≤ (4 * M - 1) / 3 := by
     rw [hA_def]
     have hs := Nat.sqrt_le' ((4 * M - 1) / 3)
     rwa [pow_two] at hs
   have h3 := Nat.div_mul_le_self (4 * M - 1) 3
   omega
 have hAmax : ∀ n : ℕ, A < n → ¬ (3 * n ^ 2 < 4 * M) := by
   intro n hn hcon
   have h1 : (4 * M - 1) / 3 < n * n := by
     have hs := Nat.lt_succ_sqrt' ((4 * M - 1) / 3)
     rw [← hA_def] at hs
     have hs' : (4 * M - 1) / 3 < (A + 1) * (A + 1) := by
       simpa [Nat.succ_eq_add_one, pow_two] using hs
     have hnn : (A + 1) * (A + 1) ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
     omega
   rw [pow_two] at hcon
   omega
 have hg_nonneg : ∀ k, 0 ≤ g k := by
   intro k
   rw [hg_def]
   positivity
 have hcore : ∀ n : ℕ, n ≤ A → (1 + 3 * A * (A - n)) + 3 * n ^ 2 ≤ 4 * M := by
   intro n hn
   obtain ⟨d, hd⟩ : ∃ d, A = n + d := ⟨A - n, by omega⟩
   have hAn : A - n = d := by omega
   rw [hAn, hd]
   have hA1' : 3 * ((n + d) * (n + d)) ≤ 4 * M - 1 := by
     rw [← hd]
     exact hA1
   have h4 : 1 + 3 * ((n + d) * (n + d)) ≤ 4 * M := by omega
   nlinarith [h4, Nat.zero_le (n * d), Nat.zero_le (n * n)]
 intro a _
 have hZsq : ((a.natAbs : ℤ)) * ((a.natAbs : ℤ)) = a * a := Int.natAbs_mul_self
 split_ifs with hlt hle
 · set n := a.natAbs with hn_def
   have h3n : 3 * n ^ 2 < 4 * M := by
     have hZ : (3 : ℤ) * ((n : ℤ) * (n : ℤ)) < 4 * M := by
       rw [hn_def, hZsq]
       rw [pow_two] at hlt
       exact_mod_cast hlt
     have : (3 : ℤ) * (n : ℤ) ^ 2 < 4 * M := by
       rw [pow_two]
       exact hZ
     exact_mod_cast this
   have hden : (M : ℝ) - 3 / 4 * (a : ℝ) ^ 2
       = ((4 * M - 3 * n ^ 2 : ℕ) : ℝ) / 4 := by
     have hRsq : ((a : ℝ)) ^ 2 = ((n : ℝ)) ^ 2 := by
       have hc := congrArg (fun z : ℤ => (z : ℝ)) hZsq
       push_cast at hc
       rw [pow_two, pow_two, hn_def]
       linarith [hc]
     rw [hRsq]
     have hle3 : (3 * n ^ 2 : ℕ) ≤ 4 * M := by omega
     rw [Nat.cast_sub hle3]
     push_cast
     ring
   rw [hden]
   have hsqrt4 : Real.sqrt (((4 * M - 3 * n ^ 2 : ℕ) : ℝ) / 4)
       = Real.sqrt (((4 * M - 3 * n ^ 2 : ℕ) : ℝ)) / 2 := by
     rw [Real.sqrt_div (by positivity)]
     congr 1
     rw [show (4 : ℝ) = 2 ^ 2 from by norm_num,
       Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
   rw [hsqrt4, one_div_div]
   have hmono : Real.sqrt (((1 + 3 * A * (A - n) : ℕ) : ℝ))
       ≤ Real.sqrt (((4 * M - 3 * n ^ 2 : ℕ) : ℝ)) := by
     apply Real.sqrt_le_sqrt
     have hnat : (1 + 3 * A * (A - n) : ℕ) ≤ 4 * M - 3 * n ^ 2 := by
       have := hcore n hle
       omega
     exact_mod_cast hnat
   have hpos1 : (0 : ℝ) < Real.sqrt (((1 + 3 * A * (A - n) : ℕ) : ℝ)) := by
     apply Real.sqrt_pos.mpr
     push_cast
     positivity
   calc (2 : ℝ) / Real.sqrt (((4 * M - 3 * n ^ 2 : ℕ) : ℝ))
       ≤ 2 / Real.sqrt (((1 + 3 * A * (A - n) : ℕ) : ℝ)) := by
         apply div_le_div_of_nonneg_left (by norm_num) hpos1 hmono
     _ = g (A - n) := by
         rw [hg_def]
         push_cast
         rfl
 · exfalso
   have h3n : 3 * a.natAbs ^ 2 < 4 * M := by
     have hZ : (3 : ℤ) * ((a.natAbs : ℤ) * (a.natAbs : ℤ)) < 4 * M := by
       rw [hZsq]
       rw [pow_two] at hlt
       exact_mod_cast hlt
     have h2 : (3 : ℤ) * (a.natAbs : ℤ) ^ 2 < 4 * M := by
       rw [pow_two]
       exact hZ
     exact_mod_cast h2
   exact hAmax a.natAbs (by omega) h3n
 · exact hg_nonneg _
 · exact le_refl 0
theorem sum_inv_sqrt_bound (M : ℕ) (hM : 1 ≤ M) :
   ∑ a ∈ Finset.Icc (-(M : ℤ)) M,
     (if 3 * a ^ 2 < 4 * M then (1 : ℝ) / Real.sqrt ((M : ℝ) - 3 / 4 * (a : ℝ) ^ 2) else 0)
     ≤ 50 := by
 obtain ⟨A, hA_def⟩ : ∃ A, A = Nat.sqrt ((4 * M - 1) / 3) :=
   ⟨Nat.sqrt ((4 * M - 1) / 3), rfl⟩
 set g : ℕ → ℝ := fun (k : ℕ) => 2 / Real.sqrt (1 + 3 * (A : ℝ) * (k : ℝ)) with hg_def
 have hg_nonneg : ∀ k, 0 ≤ g k := by
   intro k
   rw [hg_def]
   positivity
 have hterm := radialEstimate M A hM hA_def g hg_def
 calc ∑ a ∈ Finset.Icc (-(M : ℤ)) M,
       (if 3 * a ^ 2 < 4 * M then (1 : ℝ) / Real.sqrt ((M : ℝ) - 3 / 4 * (a : ℝ) ^ 2) else 0)
     ≤ ∑ a ∈ Finset.Icc (-(M : ℤ)) M,
         (if a.natAbs ≤ A then g (A - a.natAbs) else 0) :=
       Finset.sum_le_sum hterm
   _ = ∑ a ∈ (Finset.Icc (-(M : ℤ)) M).filter (fun a => a.natAbs ≤ A),
         g (A - a.natAbs) := by
       rw [Finset.sum_filter]
   _ = (∑ a ∈ ((Finset.Icc (-(M : ℤ)) M).filter (fun a => a.natAbs ≤ A)).filter
         (fun a => 0 ≤ a), g (A - a.natAbs))
       + ∑ a ∈ ((Finset.Icc (-(M : ℤ)) M).filter (fun a => a.natAbs ≤ A)).filter
           (fun a => ¬ 0 ≤ a), g (A - a.natAbs) :=
       (Finset.sum_filter_add_sum_filter_not _ _ _).symm
   _ ≤ (∑ b ∈ Finset.range (A + 1), g b) + ∑ b ∈ Finset.range (A + 1), g b := by
       have hbound : ∀ s : Finset ℤ,
           (∀ x ∈ s, ∀ y ∈ s, x.natAbs = y.natAbs → x = y) →
           (∀ x ∈ s, x.natAbs ≤ A) →
           ∑ a ∈ s, g (A - a.natAbs) ≤ ∑ b ∈ Finset.range (A + 1), g b := by
         intro s hinj hle
         have hfinj : ∀ x ∈ s, ∀ y ∈ s, A - x.natAbs = A - y.natAbs → x = y := by
           intro x hx y hy hf
           apply hinj x hx y hy
           have h1 := hle x hx
           have h2 := hle y hy
           omega
         rw [← Finset.sum_image hfinj]
         apply Finset.sum_le_sum_of_subset_of_nonneg
         · intro b hb
           simp only [Finset.mem_image] at hb
           obtain ⟨a, ha, rfl⟩ := hb
           rw [Finset.mem_range]
           omega
         · intro b _ _
           exact hg_nonneg b
       apply add_le_add
       · apply hbound
         · intro x hx y hy hxy
           simp only [Finset.mem_filter] at hx hy
           omega
         · intro x hx
           simp only [Finset.mem_filter] at hx
           exact hx.1.2
       · apply hbound
         · intro x hx y hy hxy
           simp only [Finset.mem_filter] at hx hy
           omega
         · intro x hx
           simp only [Finset.mem_filter] at hx
           exact hx.1.2
   _ = ∑ b ∈ Finset.range (A + 1), 2 * g b := by
       rw [← Finset.sum_add_distrib]
       refine Finset.sum_congr rfl fun b _ => ?_
       ring
   _ ≤ 50 := by
       rw [Finset.sum_range_succ' (fun b => 2 * g b) A]
       have hg0 : g 0 = 2 := by
         rw [hg_def]
         norm_num
       have htail : ∑ i ∈ Finset.range A, 2 * g (i + 1) ≤ 8 := by
         rcases Nat.eq_zero_or_pos A with rfl | hA0
         · simp
         have hsA' : (0 : ℝ) < Real.sqrt A := by
           apply Real.sqrt_pos.mpr
           push_cast
           positivity
         have hs3 : (1 : ℝ) ≤ Real.sqrt 3 := by
           rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
           exact Real.sqrt_le_sqrt (by norm_num)
         have hs3' : (0 : ℝ) < Real.sqrt 3 := by linarith
         have hstep : ∀ i ∈ Finset.range A,
             2 * g (i + 1) ≤ (4 / (Real.sqrt 3 * Real.sqrt A)) *
               (1 / Real.sqrt ((i : ℝ) + 1)) := by
           intro i _
           rw [hg_def]
           simp only [Nat.cast_add, Nat.cast_one]
           have hprod : Real.sqrt 3 * Real.sqrt A * Real.sqrt ((i : ℝ) + 1)
               = Real.sqrt (3 * (A : ℝ) * ((i : ℝ) + 1)) := by
             rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),
               ← Real.sqrt_mul (by positivity)]
           have h1 : Real.sqrt (3 * (A : ℝ) * ((i : ℝ) + 1))
               ≤ Real.sqrt (1 + 3 * A * (i + 1)) := by
             apply Real.sqrt_le_sqrt
             push_cast
             linarith
           have h3 : (0 : ℝ) < Real.sqrt (3 * (A : ℝ) * ((i : ℝ) + 1)) := by
             apply Real.sqrt_pos.mpr
             positivity
           calc 2 * (2 / Real.sqrt (1 + 3 * A * (i + 1)))
               ≤ 2 * (2 / Real.sqrt (3 * (A : ℝ) * ((i : ℝ) + 1))) := by
                 apply mul_le_mul_of_nonneg_left _ (by norm_num)
                 exact div_le_div_of_nonneg_left (by norm_num) h3 h1
             _ = (4 / (Real.sqrt 3 * Real.sqrt A)) * (1 / Real.sqrt ((i : ℝ) + 1)) := by
                 rw [← hprod]
                 have hi1 : (0 : ℝ) < Real.sqrt ((i : ℝ) + 1) := by
                   apply Real.sqrt_pos.mpr
                   positivity
                 field_simp
                 ring
         calc ∑ i ∈ Finset.range A, 2 * g (i + 1)
             ≤ ∑ i ∈ Finset.range A, (4 / (Real.sqrt 3 * Real.sqrt A)) *
                 (1 / Real.sqrt ((i : ℝ) + 1)) :=
               Finset.sum_le_sum hstep
           _ = (4 / (Real.sqrt 3 * Real.sqrt A)) *
                 ∑ i ∈ Finset.range A, (1 : ℝ) / Real.sqrt ((i : ℝ) + 1) := by
               rw [Finset.mul_sum]
           _ ≤ (4 / (Real.sqrt 3 * Real.sqrt A)) * (2 * Real.sqrt A) := by
               apply mul_le_mul_of_nonneg_left (sum_one_div_sqrt_le A) (by positivity)
           _ = 8 / Real.sqrt 3 := by
               field_simp
               ring
           _ ≤ 8 := by
               rw [div_le_iff₀ hs3']
               nlinarith [hs3]
       have hfinal : (∑ i ∈ Finset.range A, 2 * g (i + 1)) + 2 * g 0 ≤ 8 + 4 := by
         rw [hg0]
         linarith [htail]
       linarith [hfinal]
lemma meISOSL {Q : ℕ} {x : ℤ} (hx : x ^ 2 ≤ (Q : ℤ)) :
   x ∈ Finset.Icc (-(Nat.sqrt Q : ℤ)) (Nat.sqrt Q) := by
 rw [Finset.mem_Icc]
 have h2 : x.natAbs * x.natAbs ≤ Q := by
   have h3 : (x.natAbs : ℤ) * x.natAbs ≤ (Q : ℤ) := by
     rw [Int.natAbs_mul_self', ← pow_two]
     exact hx
   exact_mod_cast h3
 have h4 : x.natAbs ≤ Nat.sqrt Q := Nat.le_sqrt.mpr h2
 omega
lemma sqLOMIS {Q : ℕ} {x : ℤ}
   (hx : x ∈ Finset.Icc (-(Nat.sqrt Q : ℤ)) (Nat.sqrt Q)) : x ^ 2 ≤ (Q : ℤ) := by
 rw [Finset.mem_Icc] at hx
 have h1 : x.natAbs ≤ Nat.sqrt Q := by omega
 have h2 : x.natAbs * x.natAbs ≤ Q := by
   calc x.natAbs * x.natAbs ≤ Nat.sqrt Q * Nat.sqrt Q :=
         Nat.mul_le_mul h1 h1
     _ ≤ Q := by
         have hs := Nat.sqrt_le' Q
         rwa [pow_two] at hs
 rw [pow_two, ← Int.natAbs_mul_self']
 exact_mod_cast h2
lemma carSBL (s : Finset ℤ) {P Q : ℕ} (hPQ : P ≤ Q)
   (hmem : ∀ x ∈ s, (P : ℤ) < x ^ 2 ∧ x ^ 2 ≤ (Q : ℤ)) :
   s.card ≤ 2 * (Nat.sqrt Q - Nat.sqrt P) := by
 have hsub : s ⊆ Finset.Icc (-(Nat.sqrt Q : ℤ)) (Nat.sqrt Q) \
     Finset.Icc (-(Nat.sqrt P : ℤ)) (Nat.sqrt P) := by
   intro x hx
   obtain ⟨hP, hQ⟩ := hmem x hx
   rw [Finset.mem_sdiff]
   refine ⟨meISOSL hQ, fun hmem2 => ?_⟩
   have h5 := sqLOMIS hmem2
   omega
 have hsq : (Nat.sqrt P : ℤ) ≤ Nat.sqrt Q := by
   exact_mod_cast Nat.sqrt_le_sqrt hPQ
 have hIccSub : Finset.Icc (-(Nat.sqrt P : ℤ)) (Nat.sqrt P) ⊆
     Finset.Icc (-(Nat.sqrt Q : ℤ)) (Nat.sqrt Q) := by
   intro x hx
   rw [Finset.mem_Icc] at *
   omega
 calc s.card
     ≤ (Finset.Icc (-(Nat.sqrt Q : ℤ)) (Nat.sqrt Q) \
         Finset.Icc (-(Nat.sqrt P : ℤ)) (Nat.sqrt P)).card :=
       Finset.card_le_card hsub
   _ ≤ 2 * (Nat.sqrt Q - Nat.sqrt P) := by
       rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIccSub,
         Int.card_Icc, Int.card_Icc]
       omega
lemma natSSL {P Q : ℕ} (hPQ : P ≤ Q) (hP : 1 ≤ P) :
   Nat.sqrt Q - Nat.sqrt P ≤ (Q - P) / (2 * Nat.sqrt P) + 1 := by
 obtain ⟨a, ha⟩ : ∃ a, a = Nat.sqrt P := ⟨_, rfl⟩
 obtain ⟨b, hb⟩ : ∃ b, b = Nat.sqrt Q := ⟨_, rfl⟩
 rw [← ha, ← hb]
 have ha1 : 1 ≤ a := by
   rw [ha]
   calc 1 = Nat.sqrt 1 := Nat.sqrt_one.symm
     _ ≤ Nat.sqrt P := Nat.sqrt_le_sqrt hP
 have hab : a ≤ b := by
   rw [ha, hb]
   exact Nat.sqrt_le_sqrt hPQ
 have hbQ : b * b ≤ Q := by
   rw [hb]
   have hs := Nat.sqrt_le' Q
   rwa [pow_two] at hs
 have haP : P ≤ a * a + 2 * a := by
   rw [ha]
   have hs' : P < (Nat.sqrt P + 1) * (Nat.sqrt P + 1) := by
     simpa [Nat.succ_eq_add_one, pow_two] using Nat.lt_succ_sqrt' P
   have hexp : (Nat.sqrt P + 1) * (Nat.sqrt P + 1)
       = Nat.sqrt P * Nat.sqrt P + 2 * Nat.sqrt P + 1 := by
     ring
   omega
 have hkey : (b - a) * (2 * a) ≤ (Q - P) + 2 * a := by
   have h1 : (b - a) * (2 * a) ≤ (b - a) * (b + a) := by
     apply Nat.mul_le_mul_left
     omega
   have h2 : (b - a) * (b + a) = b * b - a * a := by
     obtain ⟨d, hd⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
     subst hd
     have : (a + d) * (a + d) = a * a + (2 * a * d + d * d) := by ring
     rw [this]
     have h3 : (a + d - a) * ((a + d) + a) = 2 * a * d + d * d := by
       have h4 : a + d - a = d := by omega
       rw [h4]
       ring
     omega
   omega
 have hdiv : b - a ≤ ((Q - P) + 2 * a) / (2 * a) :=
   (Nat.le_div_iff_mul_le (by omega : 0 < 2 * a)).mpr hkey
 have heq : ((Q - P) + 2 * a) / (2 * a) = (Q - P) / (2 * a) + 1 :=
   Nat.add_div_right _ (by omega)
 omega
private lemma annRows (U V sV : ℕ) (hUV : U ≤ V) (hU : 1 ≤ U) (hsV : sV = Nat.sqrt V) : ∀ y : ℤ, ((Finset.Icc (-(8 * (V : ℤ))) (8 * V)).filter
     (fun x => (4 * U : ℤ) - 3 * y ^ 2 < x ^ 2 ∧
       x ^ 2 ≤ (4 * V : ℤ) - 3 * y ^ 2)).card ≤
     (if 3 * y ^ 2 < (4 * U : ℤ) then
       2 * (Nat.sqrt (4 * V - 3 * y.natAbs ^ 2) - Nat.sqrt (4 * U - 3 * y.natAbs ^ 2))
     else if 3 * y ^ 2 ≤ (4 * V : ℤ) then 4 * sV + 3 else 0) := by
   intro y
   have hysq : (y ^ 2 : ℤ) = ((y.natAbs ^ 2 : ℕ) : ℤ) := by
     have h := Int.natAbs_mul_self' (a := y)
     calc (y ^ 2 : ℤ) = y * y := by ring
       _ = (y.natAbs : ℤ) * y.natAbs := h.symm
       _ = ((y.natAbs ^ 2 : ℕ) : ℤ) := by
           push_cast
           ring
   split_ifs with h1 h2
   ·
     have hyy : y * y = ((y.natAbs * y.natAbs : ℕ) : ℤ) := by
       rw [← Int.natAbs_mul_self']
       push_cast
       ring
     rw [pow_two] at h1
     apply carSBL _
       (Nat.sub_le_sub_right (by omega : 4 * U ≤ 4 * V) _)
     intro x hx
     rw [Finset.mem_filter] at hx
     obtain ⟨-, hxa, hxb⟩ := hx
     have hcastU : ((4 * U - 3 * y.natAbs ^ 2 : ℕ) : ℤ) = 4 * U - 3 * y ^ 2 := by
       rw [pow_two, pow_two]
       omega
     have hcastV : ((4 * V - 3 * y.natAbs ^ 2 : ℕ) : ℤ) = 4 * V - 3 * y ^ 2 := by
       rw [pow_two, pow_two]
       omega
     exact ⟨by rw [hcastU]; exact hxa, by rw [hcastV]; exact hxb⟩
   ·
     calc ((Finset.Icc (-(8 * (V : ℤ))) (8 * V)).filter
           (fun x => (4 * U : ℤ) - 3 * y ^ 2 < x ^ 2 ∧
             x ^ 2 ≤ (4 * V : ℤ) - 3 * y ^ 2)).card
         ≤ (Finset.Icc (-(Nat.sqrt (4 * V) : ℤ)) (Nat.sqrt (4 * V))).card := by
           apply Finset.card_le_card
           intro x hx
           rw [Finset.mem_filter] at hx
           apply meISOSL
           have := hx.2.2
           push_cast
           nlinarith [sq_nonneg y]
       _ ≤ 4 * sV + 3 := by
           rw [Int.card_Icc]
           have hs4 : Nat.sqrt (4 * V) ≤ 2 * sV + 1 := by
             rw [hsV]
             have h1 : 4 * V < (2 * (Nat.sqrt V + 1)) ^ 2 := by
               have := Nat.lt_succ_sqrt' V
               nlinarith [this]
             by_contra hcon
             push_neg at hcon
             have h2 : (2 * (Nat.sqrt V + 1)) ^ 2 ≤ Nat.sqrt (4 * V) ^ 2 := by
               have : 2 * (Nat.sqrt V + 1) ≤ Nat.sqrt (4 * V) := by omega
               exact Nat.pow_le_pow_left this 2
             have h3 := Nat.sqrt_le' (4 * V)
             omega
           omega
   ·
     rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
     intro x _
     rintro ⟨-, h2⟩
     nlinarith [sq_nonneg x, sq_nonneg y]
private lemma annCard (U V sV : ℕ) (hUV : U ≤ V) (hU : 1 ≤ U) (hsV : sV = Nat.sqrt V)
   (Rb : ℤ → ℕ) (hRb : Rb = fun y =>
     (if 3 * y ^ 2 < (4 * U : ℤ) then
       2 * (Nat.sqrt (4 * V - 3 * y.natAbs ^ 2) - Nat.sqrt (4 * U - 3 * y.natAbs ^ 2))
     else if 3 * y ^ 2 ≤ (4 * V : ℤ) then 4 * sV + 3 else 0)) (ann : Finset Eis)
   (hann : ann = (normLe V).filter (fun α => U < natNorm α)) :
   ann.card ≤ ∑ y ∈ Finset.Icc (-(2 * (V : ℤ))) (2 * V), Rb y := by
 classical
 have hfib : ann.card = ∑ y ∈ Finset.Icc (-(2 * (V : ℤ))) (2 * V),
     (ann.filter (fun α => α.im = y)).card := by
   apply Finset.card_eq_sum_card_fiberwise
   intro α hα
   rw [Finset.mem_coe, hann, Finset.mem_filter, memNL] at hα
   exact (coBONNL hα.1.2).2
 have hmem_ann : ∀ α ∈ ann, (4 * U : ℤ) < (2 * α.re - α.im) ^ 2 + 3 * α.im ^ 2 ∧
     (2 * α.re - α.im) ^ 2 + 3 * α.im ^ 2 ≤ (4 * V : ℤ) := by
   intro α hα
   rw [hann, Finset.mem_filter, memNL] at hα
   obtain ⟨⟨_, hV⟩, hUα⟩ := hα
   have h4 := fouMN α
   have hc := natNC α
   constructor
   · have : (U : ℤ) < natNorm α := by exact_mod_cast hUα
     omega
   · have : (natNorm α : ℤ) ≤ V := by exact_mod_cast hV
     omega
 have hrow : ∀ y : ℤ, (ann.filter (fun α => α.im = y)).card ≤
     ((Finset.Icc (-(8 * (V : ℤ))) (8 * V)).filter
       (fun x => (4 * U : ℤ) - 3 * y ^ 2 < x ^ 2 ∧
         x ^ 2 ≤ (4 * V : ℤ) - 3 * y ^ 2)).card := by
   intro y
   apply Finset.card_le_card_of_injOn (fun α => 2 * α.re - α.im)
   · intro α hα
     simp only [Finset.mem_coe, Finset.mem_filter] at hα
     obtain ⟨hα1, hα2⟩ := hα
     have hf := hmem_ann α hα1
     simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
     have hbound : α.re ∈ Finset.Icc (-(2 * (V : ℤ))) (2 * V) ∧
         α.im ∈ Finset.Icc (-(2 * (V : ℤ))) (2 * V) := by
       rw [hann, Finset.mem_filter, memNL] at hα1
       exact coBONNL hα1.1.2
     obtain ⟨hre, him⟩ := hbound
     rw [Finset.mem_Icc] at hre him
     refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
     · rw [← hα2]
       linarith [hf.1]
     · rw [← hα2]
       linarith [hf.2]
   · intro α hα β hβ hf
     rw [Finset.mem_coe, Finset.mem_filter] at hα hβ
     have hf' : 2 * α.re - α.im = 2 * β.re - β.im := hf
     apply Eis.ext
     · omega
     · omega
 have hrowc := annRows U V sV hUV hU hsV
 have hcard1 : ann.card ≤ ∑ y ∈ Finset.Icc (-(2 * (V : ℤ))) (2 * V), Rb y := by
   rw [hfib]
   refine Finset.sum_le_sum fun y _ => ?_
   rw [hRb]
   exact (hrow y).trans (hrowc y)
 exact hcard1
private lemma annEdge (U V s₁ s₂ : ℕ) (hUV : U ≤ V) (hU : 1 ≤ U)
   (hs₁ : s₁ = Nat.sqrt ((4 * V) / 3)) (hs₂ : s₂ = Nat.sqrt ((4 * U - 1) / 3)) :
   ((Finset.Icc (-(2 * (V : ℤ))) (2 * V)).filter
     (fun y => ¬ (3 * y ^ 2 < (4 * U : ℤ)) ∧ 3 * y ^ 2 ≤ (4 * V : ℤ))).card
     ≤ 2 * (s₁ - s₂) := by
   have hsub : (Finset.Icc (-(2 * (V : ℤ))) (2 * V)).filter
       (fun y => ¬ (3 * y ^ 2 < (4 * U : ℤ)) ∧ 3 * y ^ 2 ≤ (4 * V : ℤ))
       ⊆ Finset.Icc (-(s₁ : ℤ)) s₁ \ Finset.Icc (-(s₂ : ℤ)) s₂ := by
     intro y hy
     rw [Finset.mem_filter] at hy
     obtain ⟨-, hyU, hyV⟩ := hy
     have hyy : y * y = ((y.natAbs * y.natAbs : ℕ) : ℤ) := by
       rw [← Int.natAbs_mul_self']
       push_cast
       ring
     rw [pow_two] at hyU hyV
     have hnV : 3 * (y.natAbs * y.natAbs) ≤ 4 * V := by omega
     have hnU : 4 * U ≤ 3 * (y.natAbs * y.natAbs) := by omega
     rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc]
     constructor
     · have h1 : y.natAbs * y.natAbs ≤ (4 * V) / 3 :=
         (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
       have h2 : y.natAbs ≤ s₁ := by
         rw [hs₁]
         exact Nat.le_sqrt.mpr h1
       omega
     · intro hcon
       have h3 : y.natAbs ≤ s₂ := by omega
       have h4 : y.natAbs * y.natAbs ≤ s₂ * s₂ := Nat.mul_le_mul h3 h3
       have h5 : s₂ * s₂ ≤ (4 * U - 1) / 3 := by
         rw [hs₂]
         have h := Nat.sqrt_le' ((4 * U - 1) / 3)
         rwa [pow_two] at h
       have h6 := Nat.div_mul_le_self (4 * U - 1) 3
       omega
   have hIccSub : Finset.Icc (-(s₂ : ℤ)) s₂ ⊆ Finset.Icc (-(s₁ : ℤ)) s₁ := by
     intro x hx
     rw [Finset.mem_Icc] at *
     have : (s₂ : ℤ) ≤ s₁ := by
       have h5 : s₂ * s₂ ≤ (4 * U - 1) / 3 := by
         rw [hs₂]
         have h := Nat.sqrt_le' ((4 * U - 1) / 3)
         rwa [pow_two] at h
       have h7 : s₂ * s₂ ≤ (4 * V) / 3 :=
         le_trans h5 (Nat.div_le_div_right (by omega))
       have h8 : s₂ ≤ s₁ := by
         rw [hs₁]
         exact Nat.le_sqrt.mpr h7
       exact_mod_cast h8
     omega
   calc ((Finset.Icc (-(2 * (V : ℤ))) (2 * V)).filter
         (fun y => ¬ (3 * y ^ 2 < (4 * U : ℤ)) ∧ 3 * y ^ 2 ≤ (4 * V : ℤ))).card
       ≤ (Finset.Icc (-(s₁ : ℤ)) s₁ \ Finset.Icc (-(s₂ : ℤ)) s₂).card :=
         Finset.card_le_card hsub
     _ ≤ 2 * (s₁ - s₂) := by
         rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIccSub,
           Int.card_Icc, Int.card_Icc]
         omega
private lemma annPoint (U V sV : ℕ) (hUV : U ≤ V) (hU : 1 ≤ U) (hsV : sV = Nat.sqrt V)
   (Rb : ℤ → ℕ) (hRb : Rb = fun y =>
     (if 3 * y ^ 2 < (4 * U : ℤ) then
       2 * (Nat.sqrt (4 * V - 3 * y.natAbs ^ 2) - Nat.sqrt (4 * U - 3 * y.natAbs ^ 2))
     else if 3 * y ^ 2 ≤ (4 * V : ℤ) then 4 * sV + 3 else 0)) :
   ∀ y : ℤ, 3 * y ^ 2 < (4 * U : ℤ) → (Rb y : ℝ) ≤
     4 * ((V : ℝ) - U) *
       (if 3 * y ^ 2 < 4 * (U : ℤ) then
         (1 : ℝ) / Real.sqrt ((U : ℝ) - 3 / 4 * (y : ℝ) ^ 2) else 0) + 2 := by
   intro y hy
   rw [hRb]
   simp only [if_pos hy]
   have hyy : y * y = ((y.natAbs * y.natAbs : ℕ) : ℤ) := by
     rw [← Int.natAbs_mul_self']
     push_cast
     ring
   have hy' := hy
   rw [pow_two] at hy'
   have hA1 : 1 ≤ 4 * U - 3 * y.natAbs ^ 2 := by
     rw [pow_two]
     omega
   have hPQ : 4 * U - 3 * y.natAbs ^ 2 ≤ 4 * V - 3 * y.natAbs ^ 2 :=
     Nat.sub_le_sub_right (by omega) _
   have hgap : (4 * V - 3 * y.natAbs ^ 2) - (4 * U - 3 * y.natAbs ^ 2)
       = 4 * (V - U) := by
     rw [pow_two]
     omega
   have hnat := natSSL hPQ hA1
   rw [hgap] at hnat
   have hcastb : ((2 * (Nat.sqrt (4 * V - 3 * y.natAbs ^ 2)
       - Nat.sqrt (4 * U - 3 * y.natAbs ^ 2)) : ℕ) : ℝ)
       ≤ 2 * (((4 * (V - U)) / (2 * Nat.sqrt (4 * U - 3 * y.natAbs ^ 2)) : ℕ) : ℝ)
         + 2 := by
     push_cast
     have : ((Nat.sqrt (4 * V - 3 * y.natAbs ^ 2)
         - Nat.sqrt (4 * U - 3 * y.natAbs ^ 2) : ℕ) : ℝ)
         ≤ (((4 * (V - U)) / (2 * Nat.sqrt (4 * U - 3 * y.natAbs ^ 2)) + 1 : ℕ) : ℝ) := by
       exact_mod_cast hnat
     push_cast at this
     linarith
   have hsA1 : 1 ≤ Nat.sqrt (4 * U - 3 * y.natAbs ^ 2) := by
     calc 1 = Nat.sqrt 1 := Nat.sqrt_one.symm
       _ ≤ Nat.sqrt (4 * U - 3 * y.natAbs ^ 2) := Nat.sqrt_le_sqrt hA1
   have hdivle : (((4 * (V - U)) / (2 * Nat.sqrt (4 * U - 3 * y.natAbs ^ 2)) : ℕ) : ℝ)
       ≤ (4 * ((V : ℝ) - U)) / (2 * (Nat.sqrt (4 * U - 3 * y.natAbs ^ 2) : ℝ)) := by
     have h1 := Nat.cast_div_le (α := ℝ)
       (m := 4 * (V - U)) (n := 2 * Nat.sqrt (4 * U - 3 * y.natAbs ^ 2))
     calc (((4 * (V - U)) / (2 * Nat.sqrt (4 * U - 3 * y.natAbs ^ 2)) : ℕ) : ℝ)
         ≤ ((4 * (V - U) : ℕ) : ℝ) /
             ((2 * Nat.sqrt (4 * U - 3 * y.natAbs ^ 2) : ℕ) : ℝ) := h1
       _ = (4 * ((V : ℝ) - U)) / (2 * (Nat.sqrt (4 * U - 3 * y.natAbs ^ 2) : ℝ)) := by
           have hVU : (U : ℕ) ≤ V := hUV
           rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hVU]
           push_cast
           ring
   have hAcast : ((4 * U - 3 * y.natAbs ^ 2 : ℕ) : ℝ) = 4 * U - 3 * (y : ℝ) ^ 2 := by
     have h1 : ((4 * U - 3 * y.natAbs ^ 2 : ℕ) : ℤ) = 4 * U - 3 * y ^ 2 := by
       rw [pow_two, pow_two]
       omega
     have h2 := congrArg (fun z : ℤ => (z : ℝ)) h1
     push_cast at h2
     convert h2 using 2 <;> push_cast <;> ring
   have hsqrt_lb : Real.sqrt ((4 * U : ℝ) - 3 * (y : ℝ) ^ 2)
       ≤ 2 * (Nat.sqrt (4 * U - 3 * y.natAbs ^ 2) : ℝ) := by
     have hs := Nat.lt_succ_sqrt' (4 * U - 3 * y.natAbs ^ 2)
     have hs' : (4 * U - 3 * y.natAbs ^ 2 : ℕ)
         < (Nat.sqrt (4 * U - 3 * y.natAbs ^ 2) + 1) *
           (Nat.sqrt (4 * U - 3 * y.natAbs ^ 2) + 1) := by
       simpa [Nat.succ_eq_add_one, pow_two] using hs
     have h4s : (4 * U - 3 * y.natAbs ^ 2 : ℕ)
         ≤ 4 * (Nat.sqrt (4 * U - 3 * y.natAbs ^ 2)
           * Nat.sqrt (4 * U - 3 * y.natAbs ^ 2)) := by
       nlinarith [hsA1]
     have h5 : ((4 * U - 3 * y.natAbs ^ 2 : ℕ) : ℝ)
         ≤ (2 * (Nat.sqrt (4 * U - 3 * y.natAbs ^ 2) : ℝ)) ^ 2 := by
       have h6 : ((4 * U - 3 * y.natAbs ^ 2 : ℕ) : ℝ)
           ≤ ((4 * (Nat.sqrt (4 * U - 3 * y.natAbs ^ 2)
             * Nat.sqrt (4 * U - 3 * y.natAbs ^ 2)) : ℕ) : ℝ) := by
         exact_mod_cast h4s
       calc ((4 * U - 3 * y.natAbs ^ 2 : ℕ) : ℝ) ≤ _ := h6
         _ = (2 * (Nat.sqrt (4 * U - 3 * y.natAbs ^ 2) : ℝ)) ^ 2 := by
             push_cast
             ring
     rw [← hAcast]
     calc Real.sqrt ((4 * U - 3 * y.natAbs ^ 2 : ℕ) : ℝ)
         ≤ Real.sqrt ((2 * (Nat.sqrt (4 * U - 3 * y.natAbs ^ 2) : ℝ)) ^ 2) :=
           Real.sqrt_le_sqrt h5
       _ = 2 * (Nat.sqrt (4 * U - 3 * y.natAbs ^ 2) : ℝ) := by
           rw [Real.sqrt_sq (by positivity)]
   have hUterm : (U : ℝ) - 3 / 4 * (y : ℝ) ^ 2 = ((4 * U : ℝ) - 3 * (y : ℝ) ^ 2) / 4 := by
     ring
   have hApos : (0 : ℝ) < (4 * U : ℝ) - 3 * (y : ℝ) ^ 2 := by
     rw [← hAcast]
     have : (1 : ℝ) ≤ ((4 * U - 3 * y.natAbs ^ 2 : ℕ) : ℝ) := by
       exact_mod_cast hA1
     linarith
   have hterm_eq : (1 : ℝ) / Real.sqrt ((U : ℝ) - 3 / 4 * (y : ℝ) ^ 2)
       = 2 / Real.sqrt ((4 * U : ℝ) - 3 * (y : ℝ) ^ 2) := by
     rw [hUterm, Real.sqrt_div (by positivity),
       show (4 : ℝ) = 2 ^ 2 from by norm_num,
       Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), one_div_div]
   rw [hterm_eq]
   have hsqrtApos : (0 : ℝ) < Real.sqrt ((4 * U : ℝ) - 3 * (y : ℝ) ^ 2) :=
     Real.sqrt_pos.mpr hApos
   have hsApos : (0 : ℝ) < (Nat.sqrt (4 * U - 3 * y.natAbs ^ 2) : ℝ) := by
     exact_mod_cast hsA1
   calc ((2 * (Nat.sqrt (4 * V - 3 * y.natAbs ^ 2)
         - Nat.sqrt (4 * U - 3 * y.natAbs ^ 2)) : ℕ) : ℝ)
       ≤ 2 * (((4 * (V - U)) / (2 * Nat.sqrt (4 * U - 3 * y.natAbs ^ 2)) : ℕ) : ℝ)
         + 2 := hcastb
     _ ≤ 2 * ((4 * ((V : ℝ) - U)) /
           (2 * (Nat.sqrt (4 * U - 3 * y.natAbs ^ 2) : ℝ))) + 2 := by
         have := hdivle
         linarith
     _ = 4 * ((V : ℝ) - U) *
           (1 / (Nat.sqrt (4 * U - 3 * y.natAbs ^ 2) : ℝ)) + 2 := by
         field_simp
         try ring
     _ ≤ 4 * ((V : ℝ) - U) *
           (2 / Real.sqrt ((4 * U : ℝ) - 3 * (y : ℝ) ^ 2)) + 2 := by
         have hVU' : (0 : ℝ) ≤ (V : ℝ) - U := by
           have h := (Nat.cast_le (α := ℝ)).mpr hUV
           linarith
         have h1div : (1 : ℝ) / (Nat.sqrt (4 * U - 3 * y.natAbs ^ 2) : ℝ)
             ≤ 2 / Real.sqrt ((4 * U : ℝ) - 3 * (y : ℝ) ^ 2) := by
           rw [div_le_div_iff₀ hsApos hsqrtApos]
           linarith [hsqrt_lb]
         have h2 := mul_le_mul_of_nonneg_left h1div
           (by linarith : (0 : ℝ) ≤ 4 * ((V : ℝ) - U))
         linarith
private lemma annInner (U V sV : ℕ) (hUV : U ≤ V) (hU : 1 ≤ U) (hsV : sV = Nat.sqrt V)
   (Rb : ℤ → ℕ) (hRb : Rb = fun y =>
     (if 3 * y ^ 2 < (4 * U : ℤ) then
       2 * (Nat.sqrt (4 * V - 3 * y.natAbs ^ 2) - Nat.sqrt (4 * U - 3 * y.natAbs ^ 2))
     else if 3 * y ^ 2 ≤ (4 * V : ℤ) then 4 * sV + 3 else 0))
   (A : Finset ℤ) (hA_set : A = (Finset.Icc (-(2 * (V : ℤ))) (2 * V)).filter
     (fun y => 3 * y ^ 2 < (4 * U : ℤ))) (hAcard : A.card ≤ 4 * sV + 3) :
   (∑ y ∈ A, (Rb y : ℝ)) ≤
     4 * ((V : ℝ) - U) * 50 + 2 * (4 * sV + 3) := by
 have hint_ptwise := annPoint U V sV hUV hU hsV Rb hRb
 have hAsub : ∀ y : ℤ, 3 * y ^ 2 < (4 * U : ℤ) → -(U : ℤ) ≤ y ∧ y ≤ (U : ℤ) := by
   intro y hy
   have hU1 : (1 : ℤ) ≤ (U : ℤ) := by exact_mod_cast hU
   rw [pow_two] at hy
   constructor
   · by_contra hcon
     push_neg at hcon
     have h1 : y ≤ -(U : ℤ) - 1 := by omega
     have h2 : ((U : ℤ) + 1) * ((U : ℤ) + 1) ≤ y * y := by
       nlinarith [h1, hU1]
     nlinarith [h2, hy, hU1]
   · by_contra hcon
     push_neg at hcon
     have h1 : (U : ℤ) + 1 ≤ y := by omega
     have h2 : ((U : ℤ) + 1) * ((U : ℤ) + 1) ≤ y * y :=
       mul_le_mul h1 h1 (by linarith) (by linarith)
     nlinarith [h2, hy, hU1]
 have hptwise : ∀ y ∈ A, (Rb y : ℝ) ≤
     4 * ((V : ℝ) - U) *
       (if 3 * y ^ 2 < (4 * U : ℤ) then
         (1 : ℝ) / Real.sqrt ((U : ℝ) - 3 / 4 * (y : ℝ) ^ 2) else 0) + 2 := by
   intro y hy
   rw [hA_set, Finset.mem_filter] at hy
   exact hint_ptwise y hy.2
 calc (∑ y ∈ A, (Rb y : ℝ))
     ≤ ∑ y ∈ A, (4 * ((V : ℝ) - U) *
         (if 3 * y ^ 2 < (4 * U : ℤ) then
           (1 : ℝ) / Real.sqrt ((U : ℝ) - 3 / 4 * (y : ℝ) ^ 2) else 0) + 2) :=
       Finset.sum_le_sum hptwise
   _ = 4 * ((V : ℝ) - U) * (∑ y ∈ A,
         (if 3 * y ^ 2 < (4 * U : ℤ) then
           (1 : ℝ) / Real.sqrt ((U : ℝ) - 3 / 4 * (y : ℝ) ^ 2) else 0))
       + 2 * A.card := by
       rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
         nsmul_eq_mul, mul_comm ((A.card : ℝ)) 2]
   _ ≤ 4 * ((V : ℝ) - U) * 50 + 2 * (4 * sV + 3) := by
       have hVU0 : (0 : ℝ) ≤ (V : ℝ) - U := by
         have h := (Nat.cast_le (α := ℝ)).mpr hUV
         linarith
       have hsum50 : (∑ y ∈ A,
           (if 3 * y ^ 2 < (4 * U : ℤ) then
             (1 : ℝ) / Real.sqrt ((U : ℝ) - 3 / 4 * (y : ℝ) ^ 2) else 0)) ≤ 50 := by
         calc (∑ y ∈ A,
             (if 3 * y ^ 2 < (4 * U : ℤ) then
               (1 : ℝ) / Real.sqrt ((U : ℝ) - 3 / 4 * (y : ℝ) ^ 2) else 0))
             ≤ ∑ y ∈ Finset.Icc (-(U : ℤ)) U,
                 (if 3 * y ^ 2 < (4 * U : ℤ) then
                   (1 : ℝ) / Real.sqrt ((U : ℝ) - 3 / 4 * (y : ℝ) ^ 2) else 0) := by
               apply Finset.sum_le_sum_of_subset_of_nonneg
               · intro y hy
                 rw [hA_set, Finset.mem_filter] at hy
                 rw [Finset.mem_Icc]
                 exact hAsub y hy.2
               · intro y _ _
                 split_ifs with h
                 · positivity
                 · exact le_refl 0
           _ ≤ 50 := sum_inv_sqrt_bound U hU
       have h1 := mul_le_mul_of_nonneg_left hsum50
         (by linarith : (0 : ℝ) ≤ 4 * ((V : ℝ) - U))
       have h2 : (A.card : ℝ) ≤ ((4 * sV + 3 : ℕ) : ℝ) := by
         exact_mod_cast hAcard
       push_cast at h2 ⊢
       linarith
theorem card_annulus_le (U V : ℕ) (hUV : U ≤ V) (hU : 1 ≤ U)
   (hthin : V ≤ U + 5 * Nat.sqrt V + 5) :
   ((normLe V).filter (fun α => U < natNorm α)).card ≤
     3000 * (Nat.sqrt V + 1) := by
 classical
 obtain ⟨sV, hsV⟩ : ∃ s, s = Nat.sqrt V := ⟨_, rfl⟩
 set ann := (normLe V).filter (fun α => U < natNorm α) with hann
 obtain ⟨Rb, hRb⟩ : ∃ f : ℤ → ℕ, f = fun y =>
     (if 3 * y ^ 2 < (4 * U : ℤ) then
       2 * (Nat.sqrt (4 * V - 3 * y.natAbs ^ 2) - Nat.sqrt (4 * U - 3 * y.natAbs ^ 2))
     else if 3 * y ^ 2 ≤ (4 * V : ℤ) then 4 * sV + 3 else 0) :=
   ⟨_, rfl⟩
 have hcard1 := annCard U V sV hUV hU hsV Rb hRb ann hann
 obtain ⟨s₁, hs₁⟩ : ∃ s, s = Nat.sqrt ((4 * V) / 3) := ⟨_, rfl⟩
 obtain ⟨s₂, hs₂⟩ : ∃ s, s = Nat.sqrt ((4 * U - 1) / 3) := ⟨_, rfl⟩
 have hs₁sq : 3 * (s₁ * s₁) ≤ 4 * V := by
   have h := Nat.sqrt_le' ((4 * V) / 3)
   rw [pow_two] at h
   rw [← hs₁] at h
   have h2 := Nat.div_mul_le_self (4 * V) 3
   omega
 have hs₂sq : 4 * U ≤ 3 * ((s₂ + 1) * (s₂ + 1)) + 3 := by
   have h := Nat.lt_succ_sqrt' ((4 * U - 1) / 3)
   have h' : (4 * U - 1) / 3 < (s₂ + 1) * (s₂ + 1) := by
     rw [hs₂]
     simpa [Nat.succ_eq_add_one, pow_two] using h
   have h3 : 3 * ((4 * U - 1) / 3) + 2 ≥ 4 * U - 1 := by omega
   omega
 have hsV2 : sV * sV ≤ V := by
   rw [hsV]
   have h := Nat.sqrt_le' V
   rwa [pow_two] at h
 have hs12 : s₁ ≤ s₂ + 13 := by
   by_contra hcon
   push_neg at hcon
   have h14 : s₂ + 14 ≤ s₁ := by omega
   have hA : (s₂ + 14) * (s₂ + 14) ≤ s₁ * s₁ := Nat.mul_le_mul h14 h14
   have hZ1 : (3 : ℤ) * ((s₂ + 14) * (s₂ + 14)) ≤ 4 * V := by
     have := le_trans (Nat.mul_le_mul_left 3 hA) hs₁sq
     exact_mod_cast this
   have hZ2 : (4 : ℤ) * U ≤ 3 * ((s₂ + 1) * (s₂ + 1)) + 3 := by
     exact_mod_cast hs₂sq
   have hZ3 : (V : ℤ) ≤ U + 5 * sV + 5 := by
     have h := hthin
     rw [← hsV] at h
     exact_mod_cast h
   have hZ4 : (sV : ℤ) * sV ≤ V := by exact_mod_cast hsV2
   have hE1 : (78 : ℤ) * s₂ + 562 ≤ 20 * sV := by nlinarith [hZ1, hZ2, hZ3]
   have hE2 : (4 : ℤ) * (sV * sV) ≤ 3 * ((s₂ + 1) * (s₂ + 1)) + 23 + 20 * sV := by
     nlinarith [hZ4, hZ3, hZ2]
   have hxy : (0 : ℤ) ≤ 20 * sV - (78 * s₂ + 562) := by linarith
   have hsum : (0 : ℤ) ≤ 20 * sV + (78 * s₂ + 562) - 100 := by linarith
   have hprod := mul_nonneg hxy hsum
   nlinarith [hprod, hE2, hE1, sq_nonneg ((s₂ : ℤ)), Int.natCast_nonneg s₂]
 have hbdry_count := annEdge U V s₁ s₂ hUV hU hs₁ hs₂
 have hsV1 : 1 ≤ sV := by
   rw [hsV]
   calc 1 = Nat.sqrt 1 := Nat.sqrt_one.symm
     _ ≤ Nat.sqrt V := Nat.sqrt_le_sqrt (le_trans hU hUV)
 have hVlt : V < (sV + 1) * (sV + 1) := by
   rw [hsV]
   simpa [Nat.succ_eq_add_one, pow_two] using Nat.lt_succ_sqrt' V
 have hsplit := (Finset.sum_filter_add_sum_filter_not
   (Finset.Icc (-(2 * (V : ℤ))) (2 * V)) (fun y => 3 * y ^ 2 < (4 * U : ℤ)) Rb).symm
 set A := (Finset.Icc (-(2 * (V : ℤ))) (2 * V)).filter
   (fun y => 3 * y ^ 2 < (4 * U : ℤ)) with hA_set
 set B := (Finset.Icc (-(2 * (V : ℤ))) (2 * V)).filter
   (fun y => ¬ 3 * y ^ 2 < (4 * U : ℤ)) with hB_set
 have hBsum : ∑ y ∈ B, Rb y ≤ 26 * (4 * sV + 3) := by
   have hBval : ∑ y ∈ B, Rb y
       = ∑ y ∈ B.filter (fun y => 3 * y ^ 2 ≤ (4 * V : ℤ)), (4 * sV + 3) := by
     have hstep : ∀ y ∈ B, Rb y = if 3 * y ^ 2 ≤ (4 * V : ℤ) then 4 * sV + 3 else 0 := by
       intro y hy
       rw [hB_set, Finset.mem_filter] at hy
       rw [hRb]
       simp only [if_neg hy.2]
     rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
   rw [hBval, Finset.sum_const, smul_eq_mul]
   have hcount : (B.filter (fun y => 3 * y ^ 2 ≤ (4 * V : ℤ))).card ≤ 2 * (s₁ - s₂) := by
     have heq : B.filter (fun y => 3 * y ^ 2 ≤ (4 * V : ℤ))
         = (Finset.Icc (-(2 * (V : ℤ))) (2 * V)).filter
             (fun y => ¬ (3 * y ^ 2 < (4 * U : ℤ)) ∧ 3 * y ^ 2 ≤ (4 * V : ℤ)) := by
       rw [hB_set, Finset.filter_filter]
     rw [heq]
     exact hbdry_count
   calc (B.filter (fun y => 3 * y ^ 2 ≤ (4 * V : ℤ))).card * (4 * sV + 3)
       ≤ (2 * (s₁ - s₂)) * (4 * sV + 3) :=
         Nat.mul_le_mul_right _ hcount
     _ ≤ 26 * (4 * sV + 3) := by
         have := hs12
         have hmul : 2 * (s₁ - s₂) ≤ 26 := by omega
         exact Nat.mul_le_mul_right _ hmul
 have hAcard : A.card ≤ 4 * sV + 3 := by
   have hs1b : s₁ ≤ 2 * sV + 1 := by
     nlinarith [hs₁sq, hVlt, hsV1]
   have hsubA : A ⊆ Finset.Icc (-(2 * (sV : ℤ) + 1)) (2 * sV + 1) := by
     intro y hy
     rw [hA_set, Finset.mem_filter] at hy
     obtain ⟨-, hy2⟩ := hy
     have hyy : y * y = ((y.natAbs * y.natAbs : ℕ) : ℤ) := by
       rw [← Int.natAbs_mul_self']
       push_cast
       ring
     rw [pow_two] at hy2
     have hnat : 3 * (y.natAbs * y.natAbs) < 4 * U := by omega
     have hdiv : y.natAbs * y.natAbs ≤ (4 * V) / 3 :=
       (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
     have hle1 : y.natAbs ≤ s₁ := by
       rw [hs₁]
       exact Nat.le_sqrt.mpr hdiv
     rw [Finset.mem_Icc]
     omega
   calc A.card ≤ (Finset.Icc (-(2 * (sV : ℤ) + 1)) (2 * sV + 1)).card :=
         Finset.card_le_card hsubA
     _ ≤ 4 * sV + 3 := by
         rw [Int.card_Icc]
         omega
 have hAsum := annInner U V sV hUV hU hsV Rb hRb A hA_set hAcard
 have hcast_main : (ann.card : ℝ) ≤
     (4 * ((V : ℝ) - U) * 50 + 2 * (4 * sV + 3)) + 26 * (4 * sV + 3) := by
   have hc1 : (ann.card : ℝ) ≤ ∑ y ∈ Finset.Icc (-(2 * (V : ℤ))) (2 * V), (Rb y : ℝ) := by
     have := hcard1
     calc (ann.card : ℝ)
         ≤ ((∑ y ∈ Finset.Icc (-(2 * (V : ℤ))) (2 * V), Rb y : ℕ) : ℝ) := by
           exact_mod_cast this
       _ = ∑ y ∈ Finset.Icc (-(2 * (V : ℤ))) (2 * V), (Rb y : ℝ) := by
           push_cast
           rfl
   have hsplitR : ∑ y ∈ Finset.Icc (-(2 * (V : ℤ))) (2 * V), (Rb y : ℝ)
       = (∑ y ∈ A, (Rb y : ℝ)) + ∑ y ∈ B, (Rb y : ℝ) := by
     rw [hA_set, hB_set]
     exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
   have hBsumR : (∑ y ∈ B, (Rb y : ℝ)) ≤ 26 * (4 * sV + 3) := by
     calc (∑ y ∈ B, (Rb y : ℝ)) = ((∑ y ∈ B, Rb y : ℕ) : ℝ) := by
           push_cast
           rfl
       _ ≤ ((26 * (4 * sV + 3) : ℕ) : ℝ) := by exact_mod_cast hBsum
       _ = 26 * (4 * sV + 3) := by push_cast; ring
   calc (ann.card : ℝ) ≤ ∑ y ∈ Finset.Icc (-(2 * (V : ℤ))) (2 * V), (Rb y : ℝ) := hc1
     _ = (∑ y ∈ A, (Rb y : ℝ)) + ∑ y ∈ B, (Rb y : ℝ) := hsplitR
     _ ≤ (4 * ((V : ℝ) - U) * 50 + 2 * (4 * sV + 3)) + 26 * (4 * sV + 3) := by
         have := hAsum
         have := hBsumR
         linarith
 have hthinR : (V : ℝ) - U ≤ 5 * (sV : ℝ) + 5 := by
   have h := (Nat.cast_le (α := ℝ)).mpr hthin
   push_cast at h
   rw [← hsV] at h
   linarith
 have hfinal : (ann.card : ℝ) ≤ 3000 * ((sV : ℝ) + 1) := by
   have h1 := hcast_main
   have h2 : (0 : ℝ) ≤ (sV : ℝ) := Nat.cast_nonneg sV
   nlinarith [hthinR, h2]
 rw [hsV] at hfinal
 exact_mod_cast hfinal
theorem sumIAL (N : ℕ) :
   ∑ α ∈ normLe N, (1 : ℝ) / ‖toC α‖ ≤ 500 * Real.sqrt (N + 1) := by
 induction N using Nat.strong_induction_on with
 | _ N ih =>
   rcases Nat.eq_zero_or_pos N with rfl | hN
   · have h0 : normLe 0 = ∅ := by
       ext α
       simp only [memNL, Finset.notMem_empty, iff_false, not_and, Nat.le_zero]
       intro h0 hn
       exact h0 (naNEZI.mp hn)
     rw [h0, Finset.sum_empty]
     positivity
   have hsplit : ∑ α ∈ normLe N, (1 : ℝ) / ‖toC α‖
       = (∑ α ∈ (normLe N).filter (fun α => natNorm α ≤ N / 2),
           (1 : ℝ) / ‖toC α‖)
         + ∑ α ∈ (normLe N).filter (fun α => ¬ natNorm α ≤ N / 2),
             (1 : ℝ) / ‖toC α‖ :=
     (Finset.sum_filter_add_sum_filter_not _ _ _).symm
   have hinner : (normLe N).filter (fun α => natNorm α ≤ N / 2) = normLe (N / 2) := by
     ext α
     simp only [Finset.mem_filter, memNL]
     constructor
     · rintro ⟨⟨h0, _⟩, h2⟩
       exact ⟨h0, h2⟩
     · rintro ⟨h0, h2⟩
       exact ⟨⟨h0, le_trans h2 (Nat.div_le_self N 2)⟩, h2⟩
   have hterm : ∀ α ∈ (normLe N).filter (fun α => ¬ natNorm α ≤ N / 2),
       (1 : ℝ) / ‖toC α‖ ≤ 1 / Real.sqrt (((N / 2 : ℕ) : ℝ) + 1) := by
     intro α hα
     simp only [Finset.mem_filter, memNL, not_le] at hα
     obtain ⟨⟨h0, _⟩, h2⟩ := hα
     rw [norm_toC]
     apply one_div_le_one_div_of_le
     · positivity
     · apply Real.sqrt_le_sqrt
       have hc := natNC α
       have h3 : ((N / 2 + 1 : ℕ) : ℤ) ≤ norm α := by
         rw [← hc]
         exact_mod_cast h2
       calc ((N / 2 : ℕ) : ℝ) + 1 = ((N / 2 + 1 : ℕ) : ℝ) := by
             push_cast
             ring
         _ ≤ ((norm α : ℤ) : ℝ) := by
             have h4 : (((N / 2 + 1 : ℕ) : ℤ) : ℝ) ≤ ((norm α : ℤ) : ℝ) := by
               exact_mod_cast h3
             rw [Int.cast_natCast] at h4
             exact h4
   have hboundary : ∑ α ∈ (normLe N).filter (fun α => ¬ natNorm α ≤ N / 2),
       (1 : ℝ) / ‖toC α‖
       ≤ (50 * ((N : ℝ) + 1)) / Real.sqrt (((N / 2 : ℕ) : ℝ) + 1) := by
     calc ∑ α ∈ (normLe N).filter (fun α => ¬ natNorm α ≤ N / 2),
           (1 : ℝ) / ‖toC α‖
         ≤ ((normLe N).filter (fun α => ¬ natNorm α ≤ N / 2)).card •
             (1 / Real.sqrt (((N / 2 : ℕ) : ℝ) + 1)) :=
           Finset.sum_le_card_nsmul _ _ _ hterm
       _ = (((normLe N).filter (fun α => ¬ natNorm α ≤ N / 2)).card : ℝ) *
             (1 / Real.sqrt (((N / 2 : ℕ) : ℝ) + 1)) := by
           rw [nsmul_eq_mul]
       _ ≤ (50 * ((N : ℝ) + 1)) * (1 / Real.sqrt (((N / 2 : ℕ) : ℝ) + 1)) := by
           apply mul_le_mul_of_nonneg_right _ (by positivity)
           have hfil : ((normLe N).filter (fun α => ¬ natNorm α ≤ N / 2)).card
               ≤ (normLe N).card := Finset.card_filter_le _ _
           calc (((normLe N).filter (fun α => ¬ natNorm α ≤ N / 2)).card : ℝ)
               ≤ ((normLe N).card : ℝ) := by exact_mod_cast hfil
             _ ≤ 50 * ((N : ℝ) + 1) := by exact_mod_cast carNLL N
       _ = (50 * ((N : ℝ) + 1)) / Real.sqrt (((N / 2 : ℕ) : ℝ) + 1) := by
           rw [mul_one_div]
   rw [hsplit, hinner]
   have hih := ih (N / 2) (Nat.div_lt_self hN (by norm_num))
   set a : ℝ := Real.sqrt (((N / 2 : ℕ) : ℝ) + 1) with ha_def
   set b : ℝ := Real.sqrt ((N : ℝ) + 1) with hb_def
   have ha0 : (0 : ℝ) < a := by
     rw [ha_def]
     positivity
   have hb0 : (0 : ℝ) < b := by
     rw [hb_def]
     positivity
   have ha2 : a ^ 2 = (N / 2 : ℕ) + 1 := by
     rw [ha_def, Real.sq_sqrt (by positivity)]
   have hb2 : b ^ 2 = (N : ℝ) + 1 := by
     rw [hb_def, Real.sq_sqrt (by positivity)]
   have hfact1 : (N : ℝ) + 1 ≤ 2 * ((N / 2 : ℕ) : ℝ) + 2 := by
     have : N + 1 ≤ 2 * (N / 2) + 2 := by omega
     exact_mod_cast this
   have hfact2 : 36 * (((N / 2 : ℕ) : ℝ) + 1) ≤ 25 * ((N : ℝ) + 1) := by
     have : 36 * (N / 2 + 1) ≤ 25 * (N + 1) := by omega
     exact_mod_cast this
   calc (∑ α ∈ normLe (N / 2), (1 : ℝ) / ‖toC α‖)
         + ∑ α ∈ (normLe N).filter (fun α => ¬ natNorm α ≤ N / 2),
             (1 : ℝ) / ‖toC α‖
       ≤ 500 * a + (50 * (N + 1) : ℝ) / a := by
         apply add_le_add hih hboundary
     _ ≤ 500 * b := by
         have h2ab : b ^ 2 ≤ 2 * a ^ 2 := by
           rw [ha2, hb2]
           linarith
         have h36 : 36 * a ^ 2 ≤ 25 * b ^ 2 := by
           rw [ha2, hb2]
           linarith
         have hsum : (0 : ℝ) < 5 * b + 6 * a := by linarith
         have h5b6a : 6 * a ≤ 5 * b := by nlinarith [h36, hsum]
         rw [← sub_nonneg]
         have key : 500 * b - (500 * a + 50 * ((N : ℝ) + 1) / a)
             = (500 * a * b - 500 * a ^ 2 - 50 * b ^ 2) / a := by
           rw [← hb2]
           field_simp
           ring
         rw [key]
         apply div_nonneg _ ha0.le
         nlinarith [mul_nonneg ha0.le (sub_nonneg.mpr h5b6a), h2ab]
lemma norm_omegaC : ‖omegaC‖ = 1 := by
 have h : ‖toC omega‖ = Real.sqrt ((norm omega : ℤ) : ℝ) := norm_toC omega
 rw [toC_omega] at h
 rw [h, show ((norm omega : ℤ) : ℝ) = 1 by norm_num [Eis.norm_def, omega],
   Real.sqrt_one]
lemma u_omegaC : u omegaC = omegaC := by
 unfold u
 rw [norm_omegaC]
 push_cast
 simp
lemma omeCPT : omegaC ^ 3 = 1 := by
 calc omegaC ^ 3 = omegaC * omegaC * omegaC := by ring
   _ = (-1 - omegaC) * omegaC := by rw [omegaC_sq]
   _ = -omegaC - omegaC * omegaC := by ring
   _ = -omegaC - (-1 - omegaC) := by rw [omegaC_sq]
   _ = 1 := by ring
lemma omeCNO : omegaC ≠ 1 := by
 intro h
 have him := congrArg Complex.im h
 rw [omegaC_im] at him
 simp only [Complex.one_im] at him
 nlinarith [sqrTP]
lemma omCPNO {m : ℕ} (hm : ¬ (3 ∣ m)) : omegaC ^ m ≠ 1 := by
 intro h
 have hdecomp : omegaC ^ m = (omegaC ^ 3) ^ (m / 3) * omegaC ^ (m % 3) := by
   rw [← pow_mul, ← pow_add, Nat.div_add_mod]
 rw [hdecomp, omeCPT, one_pow, one_mul] at h
 have hr : m % 3 = 1 ∨ m % 3 = 2 := by omega
 rcases hr with hr | hr
 · rw [hr, pow_one] at h
   exact omeCNO h
 · rw [hr, sq, omegaC_sq] at h
   have him := congrArg Complex.im h
   simp only [Complex.sub_im, Complex.neg_im, Complex.one_im, omegaC_im] at him
   nlinarith [sqrTP]
lemma natNO2 : natNorm omega = 1 := rfl
lemma omeMOS : omega * (⟨-1, -1⟩ : Eis) = 1 := by decide
lemma natNOS : natNorm (⟨-1, -1⟩ : Eis) = 1 := rfl
theorem suUPNL (m : ℕ) (hm : ¬ (3 ∣ m)) (N : ℕ) :
   ∑ α ∈ normLe N, u (toC α) ^ m = 0 := by
 have homega0 : (omega : Eis) ≠ 0 := by decide
 have himg : Finset.image (fun α => omega * α) (normLe N) = normLe N := by
   ext β
   simp only [Finset.mem_image]
   constructor
   · rintro ⟨α, hα, rfl⟩
     rw [memNL] at hα ⊢
     obtain ⟨h0, hn⟩ := hα
     refine ⟨mul_ne_zero homega0 h0, ?_⟩
     rw [natNM, natNO2, one_mul]
     exact hn
   · intro hβ
     rw [memNL] at hβ
     obtain ⟨h0, hn⟩ := hβ
     refine ⟨(⟨-1, -1⟩ : Eis) * β, ?_, ?_⟩
     · rw [memNL]
       refine ⟨mul_ne_zero (by decide) h0, ?_⟩
       rw [natNM, natNOS, one_mul]
       exact hn
     · rw [← mul_assoc, omeMOS, one_mul]
 have hinj : ∀ x ∈ normLe N, ∀ y ∈ normLe N,
     omega * x = omega * y → x = y := fun x _ y _ h =>
   mul_left_cancel₀ homega0 h
 have hrot : ∑ α ∈ normLe N, u (toC α) ^ m =
     omegaC ^ m * ∑ α ∈ normLe N, u (toC α) ^ m := by
   calc ∑ α ∈ normLe N, u (toC α) ^ m
       = ∑ β ∈ Finset.image (fun α => omega * α) (normLe N), u (toC β) ^ m := by
         rw [himg]
     _ = ∑ α ∈ normLe N, u (toC (omega * α)) ^ m := Finset.sum_image hinj
     _ = ∑ α ∈ normLe N, omegaC ^ m * u (toC α) ^ m := by
         refine Finset.sum_congr rfl fun α _ => ?_
         rw [map_mul, toC_omega, u_mul, u_omegaC, mul_pow]
     _ = omegaC ^ m * ∑ α ∈ normLe N, u (toC α) ^ m := by
         rw [Finset.mul_sum]
 have hzero : (1 - omegaC ^ m) * (∑ α ∈ normLe N, u (toC α) ^ m) = 0 := by
   rw [sub_mul, one_mul, ← hrot, sub_self]
 rcases mul_eq_zero.mp hzero with h | h
 · exact absurd (sub_eq_zero.mp h).symm (omCPNO hm)
 · exact h
lemma natNT : natNorm (3 : Eis) = 9 := by decide
lemma thrNZ : (3 : Eis) ≠ 0 := by decide
lemma toC_three : toC (3 : Eis) = ((3 : ℝ) : ℂ) := by
 rw [show (3 : Eis) = ((3 : ℕ) : Eis) from by norm_cast]
 rw [map_natCast]
 norm_num
theorem suUPTM (m : ℕ) (hm : ¬ (3 ∣ m)) (N : ℕ) :
   ∑ α ∈ (normLe N).filter (fun α => (3:ℤ) ∣ α.re ∧ (3:ℤ) ∣ α.im),
     u (toC α) ^ m = 0 := by
 have himg : Finset.image (fun γ => (3 : Eis) * γ) (normLe (N / 9)) =
     (normLe N).filter (fun α => (3:ℤ) ∣ α.re ∧ (3:ℤ) ∣ α.im) := by
   ext β
   simp only [Finset.mem_image, Finset.mem_filter]
   constructor
   · rintro ⟨γ, hγ, rfl⟩
     rw [memNL] at hγ
     obtain ⟨h0, hn⟩ := hγ
     refine ⟨?_, ?_, ?_⟩
     · rw [memNL]
       refine ⟨mul_ne_zero thrNZ h0, ?_⟩
       rw [natNM, natNT]
       have hle := Nat.div_mul_le_self N 9
       omega
     · rw [Eis.mul_re, three_re, three_im]
       exact ⟨γ.re, by ring⟩
     · rw [Eis.mul_im, three_re, three_im]
       exact ⟨γ.im, by ring⟩
   · rintro ⟨hβ, h1, h2⟩
     rw [memNL] at hβ
     obtain ⟨h0, hn⟩ := hβ
     obtain ⟨x, hx⟩ := h1
     obtain ⟨y, hy⟩ := h2
     have hβeq : β = (3 : Eis) * (⟨x, y⟩ : Eis) := by
       apply Eis.ext
       · rw [Eis.mul_re, three_re, three_im]
         simpa using hx
       · rw [Eis.mul_im, three_re, three_im]
         simpa using hy
     refine ⟨⟨x, y⟩, ?_, hβeq.symm⟩
     rw [memNL]
     constructor
     · intro hxy0
       apply h0
       rw [hβeq, hxy0, mul_zero]
     · rw [hβeq, natNM, natNT] at hn
       rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 9)]
       omega
 have hinj : ∀ x ∈ normLe (N / 9), ∀ y ∈ normLe (N / 9),
     (3 : Eis) * x = (3 : Eis) * y → x = y := fun x _ y _ h =>
   mul_left_cancel₀ thrNZ h
 rw [← himg, Finset.sum_image hinj]
 have hcongr : ∀ γ, u (toC ((3 : Eis) * γ)) = u (toC γ) := by
   intro γ
   rw [map_mul, toC_three]
   exact uSP (by norm_num) (toC γ)
 calc ∑ γ ∈ normLe (N / 9), u (toC ((3 : Eis) * γ)) ^ m
     = ∑ γ ∈ normLe (N / 9), u (toC γ) ^ m :=
       Finset.sum_congr rfl fun γ _ => by rw [hcongr]
   _ = 0 := suUPNL m hm (N / 9)
private lemma sumDisk (m N : ℕ) :
   ∑ n ∈ Finset.Icc 1 N, ∑ α ∈ priON n, u (toC α) ^ m
     = ∑ α ∈ (normLe N).filter (fun α => Primary α), u (toC α) ^ m := by
   rw [← Finset.sum_biUnion]
   · congr 1
     ext α
     simp only [Finset.mem_biUnion, Finset.mem_filter, memNL, Finset.mem_Icc]
     constructor
     · rintro ⟨n, ⟨hn1, hn2⟩, hα⟩
       rw [memPON] at hα
       obtain ⟨hnorm, hprim⟩ := hα
       exact ⟨⟨hprim.ne_zero, hnorm ▸ hn2⟩, hprim⟩
     · rintro ⟨⟨h0, hle⟩, hprim⟩
       refine ⟨natNorm α, ⟨?_, hle⟩, ?_⟩
       · exact Nat.one_le_iff_ne_zero.mpr fun hc => h0 (naNEZI.mp hc)
       · rw [memPON]
         exact ⟨rfl, hprim⟩
   · intro x hx y hy hxy
     simp only [Function.onFun]
     rw [Finset.disjoint_left]
     intro α hαx hαy
     rw [memPON] at hαx hαy
     exact hxy (by rw [← hαx.1, hαy.1])
private lemma sumShift (m N N' : ℕ) (Q0 : Finset Eis)
   (hQ0mem : ∀ β ∈ Q0, β ≠ 0 ∧ (3 : ℤ) ∣ β.re ∧ (3 : ℤ) ∣ β.im ∧
     natNorm (1 + β) ≤ N ∧ (1 + β) ≠ 0)
   (hQ0sub : ∀ β ∈ Q0, β ∈ (normLe N').filter
     (fun β => (3 : ℤ) ∣ β.re ∧ (3 : ℤ) ∣ β.im)) :
   ‖∑ β ∈ Q0, (u (toC (1 + β)) ^ m - u (toC β) ^ m)‖
     ≤ 2 * m * (500 * Real.sqrt (N' + 1)) := by
   calc ‖∑ β ∈ Q0, (u (toC (1 + β)) ^ m - u (toC β) ^ m)‖
       ≤ ∑ β ∈ Q0, ‖u (toC (1 + β)) ^ m - u (toC β) ^ m‖ := norm_sum_le _ _
     _ ≤ ∑ β ∈ Q0, 2 * m * (1 / ‖toC β‖) := by
         refine Finset.sum_le_sum fun β hβ => ?_
         obtain ⟨hβ0, -, -, -, hne⟩ := hQ0mem β hβ
         have htβ : toC β ≠ 0 := fun hc => hβ0 (toCI (by simpa using hc))
         have htβ1 : toC (1 + β) ≠ 0 := fun hc => hne (toCI (by simpa using hc))
         have hu1' : ‖u (toC (1 + β))‖ = 1 := abs_u htβ1
         have hu2' : ‖u (toC β)‖ = 1 := abs_u htβ
         calc ‖u (toC (1 + β)) ^ m - u (toC β) ^ m‖
             ≤ m * ‖u (toC (1 + β)) - u (toC β)‖ :=
               poSPNL hu1' hu2' m
           _ ≤ m * (2 * ‖toC β - toC (1 + β)‖ / ‖toC β‖) := by
               apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
               rw [norm_sub_rev]
               exact uSUNL htβ htβ1
           _ = 2 * m * (1 / ‖toC β‖) := by
               have hdiff : toC β - toC (1 + β) = -1 := by
                 rw [map_add, map_one]
                 ring
               have hn1 : ‖(-1 : ℂ)‖ = 1 := by simp
               rw [hdiff, hn1]
               ring
     _ = 2 * m * ∑ β ∈ Q0, (1 / ‖toC β‖) := by
         rw [Finset.mul_sum]
     _ ≤ 2 * m * (500 * Real.sqrt (N' + 1)) := by
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         calc ∑ β ∈ Q0, (1 : ℝ) / ‖toC β‖
             ≤ ∑ β ∈ normLe N', (1 : ℝ) / ‖toC β‖ := by
               apply Finset.sum_le_sum_of_subset_of_nonneg
               · intro β hβ
                 have := hQ0sub β hβ
                 rw [Finset.mem_filter] at this
                 exact this.1
               · intro β _ _
                 positivity
           _ ≤ 500 * Real.sqrt (N' + 1) := sumIAL N'
private lemma sumRim (m N sN N' N'' : ℕ) (Q0 : Finset Eis)
   (hm : ¬ (3 ∣ m)) (hsN : sN = Nat.sqrt N) (hsN4 : 4 ≤ sN)
   (hsNsq : sN * sN ≤ N) (hN' : N' = N + 2 * sN + 3)
   (hN'' : N'' = N - (2 * sN + 3)) (hN''1 : 1 ≤ N'') (hN''N : N'' ≤ N)
   (hQ0sub : ∀ β ∈ Q0, β ∈ (normLe N').filter
     (fun β => (3 : ℤ) ∣ β.re ∧ (3 : ℤ) ∣ β.im))
   (hSsub : ∀ β ∈ (normLe N'').filter
     (fun β => (3 : ℤ) ∣ β.re ∧ (3 : ℤ) ∣ β.im), β ∈ Q0) :
   ‖∑ β ∈ Q0, u (toC β) ^ m‖ ≤ 3000 * (Nat.sqrt N' + 1) := by
   set S'' := (normLe N'').filter (fun β => (3 : ℤ) ∣ β.re ∧ (3 : ℤ) ∣ β.im) with hS''
   have hsubQ : S'' ⊆ Q0 := fun β hβ => hSsub β hβ
   have hzero := suUPTM m hm N''
   rw [← hS''] at hzero
   have hsplit2 : ∑ β ∈ Q0, u (toC β) ^ m
       = (∑ β ∈ Q0 \ S'', u (toC β) ^ m) + ∑ β ∈ S'', u (toC β) ^ m :=
     (Finset.sum_sdiff hsubQ).symm
   rw [hsplit2, hzero, add_zero]
   calc ‖∑ β ∈ Q0 \ S'', u (toC β) ^ m‖
       ≤ ∑ β ∈ Q0 \ S'', ‖u (toC β) ^ m‖ := norm_sum_le _ _
     _ ≤ ∑ _β ∈ Q0 \ S'', 1 := by
         refine Finset.sum_le_sum fun β _ => ?_
         rw [norm_pow]
         exact pow_le_one₀ (norm_nonneg _) (norm_u_le _)
     _ = ((Q0 \ S'').card : ℝ) := by
         rw [Finset.sum_const, nsmul_eq_mul, mul_one]
     _ ≤ 3000 * (Nat.sqrt N' + 1) := by
         have hsubAnn : Q0 \ S'' ⊆ (normLe N').filter (fun α => N'' < natNorm α) := by
           intro β hβ
           rw [Finset.mem_sdiff] at hβ
           obtain ⟨hβQ, hβS⟩ := hβ
           have h1 := hQ0sub β hβQ
           rw [Finset.mem_filter] at h1
           rw [Finset.mem_filter]
           refine ⟨h1.1, ?_⟩
           by_contra hcon
           push_neg at hcon
           apply hβS
           rw [hS'', Finset.mem_filter, memNL]
           rw [memNL] at h1
           exact ⟨⟨h1.1.1, hcon⟩, h1.2⟩
         have hUV' : N'' ≤ N' := le_trans hN''N (by rw [hN']; omega)
         have hthin' : N' ≤ N'' + 5 * Nat.sqrt N' + 5 := by
           have h1 : sN ≤ Nat.sqrt N' := by
             rw [hsN]
             exact Nat.sqrt_le_sqrt (by rw [hN']; omega)
           have h2 : 2 * sN + 3 ≤ N := by nlinarith [hsNsq, hsN4]
           have h3 : N' = N + 2 * sN + 3 := hN'
           have h4 : N'' = N - (2 * sN + 3) := hN''
           omega
         have hann := card_annulus_le N'' N' hUV' hN''1 hthin'
         calc ((Q0 \ S'').card : ℝ)
             ≤ (((normLe N').filter (fun α => N'' < natNorm α)).card : ℝ) := by
               exact_mod_cast Finset.card_le_card hsubAnn
           _ ≤ 3000 * (Nat.sqrt N' + 1) := by
               exact_mod_cast hann
theorem primary_sum_bound (m : ℕ) (hm : ¬ (3 ∣ m)) :
   ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
     ‖∑ n ∈ Finset.Icc 1 N, ∑ α ∈ priON n, u (toC α) ^ m‖
       ≤ C * (m + 1) * Real.sqrt (N + 1) := by
 refine ⟨16000, by norm_num, fun N => ?_⟩
 have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
   have := Nat.cast_nonneg (α := ℝ) m
   linarith
 have hsq1 : (1 : ℝ) ≤ Real.sqrt (N + 1) := by
   have h0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
   calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
     _ ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
 have hflat := sumDisk m N
 rw [hflat]
 have hcrude : ‖∑ α ∈ (normLe N).filter (fun α => Primary α), u (toC α) ^ m‖
     ≤ (((normLe N).filter (fun α => Primary α)).card : ℝ) := by
   calc ‖∑ α ∈ (normLe N).filter (fun α => Primary α), u (toC α) ^ m‖
       ≤ ∑ α ∈ (normLe N).filter (fun α => Primary α), ‖u (toC α) ^ m‖ :=
         norm_sum_le _ _
     _ ≤ ∑ _α ∈ (normLe N).filter (fun α => Primary α), 1 := by
         refine Finset.sum_le_sum fun α _ => ?_
         rw [norm_pow]
         exact pow_le_one₀ (norm_nonneg _) (norm_u_le _)
     _ = _ := by
         rw [Finset.sum_const, nsmul_eq_mul, mul_one]
 rcases le_total N 20 with hN20 | hN20
 ·
   have hcard : (((normLe N).filter (fun α => Primary α)).card : ℝ) ≤ 1050 := by
     have h1 : ((normLe N).filter (fun α => Primary α)).card ≤ (normLe N).card :=
       Finset.card_filter_le _ _
     have h2 := carNLL N
     have h3 : ((normLe N).filter (fun α => Primary α)).card ≤ 50 * (N + 1) :=
       le_trans h1 h2
     have h4 : 50 * (N + 1) ≤ 1050 := by omega
     exact_mod_cast le_trans h3 h4
   calc ‖∑ α ∈ (normLe N).filter (fun α => Primary α), u (toC α) ^ m‖
       ≤ 1050 := le_trans hcrude hcard
     _ ≤ 16000 * ((m : ℝ) + 1) * Real.sqrt (N + 1) := by
         nlinarith [hm1, hsq1]
 obtain ⟨sN, hsN⟩ : ∃ s, s = Nat.sqrt N := ⟨_, rfl⟩
 have hsN1 : 1 ≤ sN := by
   rw [hsN]
   calc 1 = Nat.sqrt 1 := Nat.sqrt_one.symm
     _ ≤ Nat.sqrt N := Nat.sqrt_le_sqrt (by omega)
 have hsN4 : 4 ≤ sN := by
   rw [hsN]
   calc 4 = Nat.sqrt 16 := by rw [show (16 : ℕ) = 4 ^ 2 from by norm_num, Nat.sqrt_eq']
     _ ≤ Nat.sqrt N := Nat.sqrt_le_sqrt (by omega)
 have hsNsq : sN * sN ≤ N := by
   rw [hsN]
   have h := Nat.sqrt_le' N
   rwa [pow_two] at h
 have hsNsq' : N < (sN + 1) * (sN + 1) := by
   rw [hsN]
   simpa [Nat.succ_eq_add_one, pow_two] using Nat.lt_succ_sqrt' N
 set N' := N + 2 * sN + 3 with hN'
 set N'' := N - (2 * sN + 3) with hN''
 have hN''1 : 1 ≤ N'' := by
   rw [hN'']
   have h1 : 2 * sN + 4 ≤ N := by nlinarith [hsNsq, hsN4]
   omega
 have hN''N : N'' ≤ N := by
   rw [hN'']
   omega
 have htrace : ∀ α : Eis, natNorm α ≤ N → (2 * α.re - α.im) ^ 2 ≤ 4 * (N : ℤ) := by
   intro α hα
   have h4 := fouMN α
   have hc := natNC α
   have h1 : (natNorm α : ℤ) ≤ N := by exact_mod_cast hα
   nlinarith [sq_nonneg α.im]
 have htrace_abs : ∀ α : Eis, natNorm α ≤ N →
     -(2 * (sN : ℤ) + 2) ≤ 2 * α.re - α.im ∧ 2 * α.re - α.im ≤ 2 * (sN : ℤ) + 2 := by
   intro α hα
   have h1 := htrace α hα
   have h2 : 4 * (N : ℤ) < (2 * (sN : ℤ) + 2) ^ 2 := by
     have := hsNsq'
     push_cast
     nlinarith [this]
   constructor <;> nlinarith [sq_nonneg (2 * α.re - α.im + (2 * (sN : ℤ) + 2)),
     sq_nonneg (2 * α.re - α.im - (2 * (sN : ℤ) + 2))]
 have hshift : ∀ α : Eis, norm (α - 1) = norm α - (2 * α.re - α.im) + 1 := by
   intro α
   rw [Eis.norm_def, Eis.norm_def]
   simp only [Eis.sub_re, Eis.sub_im, Eis.one_re, Eis.one_im]
   ring
 have hshift' : ∀ β : Eis, norm (1 + β) = norm β + (2 * β.re - β.im) + 1 := by
   intro β
   rw [Eis.norm_def, Eis.norm_def]
   simp only [Eis.add_re, Eis.add_im, Eis.one_re, Eis.one_im]
   ring
 set P := (normLe N).filter (fun α => Primary α) with hP
 set Q := P.image (fun α => α - 1) with hQ
 have hQmem : ∀ β : Eis, β ∈ Q ↔ (1 + β) ∈ P := by
   intro β
   rw [hQ, Finset.mem_image]
   constructor
   · rintro ⟨α, hα, rfl⟩
     have : 1 + (α - 1) = α := by ring
     rw [this]
     exact hα
   · intro h
     exact ⟨1 + β, h, by ring⟩
 have hsum_translate : ∑ α ∈ P, u (toC α) ^ m = ∑ β ∈ Q, u (toC (1 + β)) ^ m := by
   rw [hQ, Finset.sum_image]
   · refine Finset.sum_congr rfl fun α _ => ?_
     congr 2
     ring
   · intro α _ α' _ h
     have h' : α - 1 = α' - 1 := h
     have h2 : α - 1 + 1 = α' - 1 + 1 := by rw [h']
     simpa using h2
 have h0Q : (0 : Eis) ∈ Q := by
   rw [hQmem]
   rw [hP, Finset.mem_filter, memNL]
   refine ⟨⟨?_, ?_⟩, ?_⟩
   · simp
   · simpa using (by omega : 1 ≤ N)
   · simpa using priO
 have hu1 : u (toC (1 + 0)) ^ m = 1 := by
   have h1 : toC (1 + 0) = 1 := by
     rw [add_zero, map_one]
   rw [h1]
   have h2 : u 1 = 1 := by
     unfold u
     simp
   rw [h2, one_pow]
 set Q0 := Q.erase 0 with hQ0
 have hQsplit : ∑ β ∈ Q, u (toC (1 + β)) ^ m
     = 1 + ∑ β ∈ Q0, u (toC (1 + β)) ^ m := by
   rw [hQ0, ← Finset.add_sum_erase _ _ h0Q, hu1]
 have hQ0mem : ∀ β ∈ Q0, β ≠ 0 ∧ (3 : ℤ) ∣ β.re ∧ (3 : ℤ) ∣ β.im ∧
     natNorm (1 + β) ≤ N ∧ (1 + β) ≠ 0 := by
   intro β hβ
   rw [hQ0, Finset.mem_erase] at hβ
   obtain ⟨hβ0, hβQ⟩ := hβ
   rw [hQmem, hP, Finset.mem_filter, memNL] at hβQ
   obtain ⟨⟨h1, h2⟩, h3⟩ := hβQ
   obtain ⟨hp1, hp2⟩ := h3
   refine ⟨hβ0, ?_, ?_, h2, h1⟩
   · have : (1 + β).re - 1 = β.re := by
       simp only [Eis.add_re, Eis.one_re]
       ring
     rwa [this] at hp1
   · have : (1 + β).im = β.im := by
       simp only [Eis.add_im, Eis.one_im]
       ring
     rwa [this] at hp2
 have hQ0sub : ∀ β ∈ Q0, β ∈ (normLe N').filter
     (fun β => (3 : ℤ) ∣ β.re ∧ (3 : ℤ) ∣ β.im) := by
   intro β hβ
   obtain ⟨hβ0, hd1, hd2, hle, hne⟩ := hQ0mem β hβ
   rw [Finset.mem_filter, memNL]
   refine ⟨⟨hβ0, ?_⟩, hd1, hd2⟩
   have hα := hshift (1 + β)
   have : (1 + β) - 1 = β := by ring
   rw [this] at hα
   have htr := htrace_abs (1 + β) hle
   have hc1 := natNC β
   have hc2 := natNC (1 + β)
   have h1 : (natNorm (1 + β) : ℤ) ≤ N := by exact_mod_cast hle
   have h2 : (natNorm β : ℤ) ≤ N + 2 * sN + 3 := by
     rw [hc1, hα]
     omega
   have h3 : ((N' : ℕ) : ℤ) = (N : ℤ) + 2 * sN + 3 := by
     rw [hN']
     push_cast
     ring
   have h4 : (natNorm β : ℤ) ≤ ((N' : ℕ) : ℤ) := by
     rw [h3]
     exact h2
   exact_mod_cast h4
 have hSsub : ∀ β ∈ (normLe N'').filter
     (fun β => (3 : ℤ) ∣ β.re ∧ (3 : ℤ) ∣ β.im), β ∈ Q0 := by
   intro β hβ
   rw [Finset.mem_filter, memNL] at hβ
   obtain ⟨⟨hβ0, hle⟩, hd1, hd2⟩ := hβ
   rw [hQ0, Finset.mem_erase]
   refine ⟨hβ0, ?_⟩
   rw [hQmem, hP, Finset.mem_filter, memNL]
   have hne : (1 : Eis) + β ≠ 0 := by
     intro hc
     have h1 : β.re = -1 := by
       have := congrArg Eis.re hc
       simp only [Eis.add_re, Eis.one_re, Eis.zero_re] at this
       omega
     rw [h1] at hd1
     omega
   refine ⟨⟨hne, ?_⟩, ?_, ?_⟩
   ·
     have hβN : natNorm β ≤ N := le_trans hle hN''N
     have htr := htrace_abs β hβN
     have hα := hshift' β
     have hc1 := natNC β
     have hc2 := natNC (1 + β)
     have h1 : (natNorm β : ℤ) ≤ N'' := by exact_mod_cast hle
     have h2 : ((N'' : ℕ) : ℤ) = (N : ℤ) - (2 * sN + 3) := by
       rw [hN'']
       have : 2 * sN + 3 ≤ N := by nlinarith [hsNsq, hsN4]
       push_cast [Nat.cast_sub this]
       ring
     have h3 : (natNorm (1 + β) : ℤ) ≤ N := by
       rw [hc2, hα]
       omega
     exact_mod_cast h3
   · simp only [Eis.add_re, Eis.one_re]
     have : (1 : ℤ) + β.re - 1 = β.re := by ring
     rw [this]
     exact hd1
   · simp only [Eis.add_im, Eis.one_im]
     have : (0 : ℤ) + β.im = β.im := by ring
     rw [this]
     exact hd2
 have hLip := sumShift m N N' Q0 hQ0mem hQ0sub
 have hmain := sumRim m N sN N' N'' Q0 hm hsN hsN4 hsNsq hN' hN'' hN''1 hN''N hQ0sub hSsub
 have hdecomp : ∑ β ∈ Q0, u (toC (1 + β)) ^ m
     = (∑ β ∈ Q0, (u (toC (1 + β)) ^ m - u (toC β) ^ m))
       + ∑ β ∈ Q0, u (toC β) ^ m := by
   rw [← Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun β _ => ?_
   ring
 have hsqrtN' : Real.sqrt ((N' : ℝ) + 1) ≤ 3 * Real.sqrt (N + 1) := by
   have h1 : ((N' : ℝ)) + 1 ≤ 9 * ((N : ℝ) + 1) := by
     rw [hN']
     push_cast
     have h2 : (sN : ℝ) ≤ N := by
       have h3 : sN ≤ N := by
         calc sN = sN * 1 := (mul_one sN).symm
           _ ≤ sN * sN := Nat.mul_le_mul_left sN hsN1
           _ ≤ N := hsNsq
       exact_mod_cast h3
     linarith
   calc Real.sqrt ((N' : ℝ) + 1) ≤ Real.sqrt (9 * ((N : ℝ) + 1)) :=
         Real.sqrt_le_sqrt h1
     _ = 3 * Real.sqrt (N + 1) := by
         rw [show (9 : ℝ) * ((N : ℝ) + 1) = 3 ^ 2 * ((N : ℝ) + 1) from by ring,
           Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
 have hsqrtN'nat : ((Nat.sqrt N' : ℝ)) + 1 ≤ 3 * Real.sqrt (N + 1) + 1 := by
   have h1 : ((Nat.sqrt N' : ℝ)) ≤ Real.sqrt N' := by
     have h := Nat.sqrt_le' N'
     have h2 : ((Nat.sqrt N' : ℝ)) ^ 2 ≤ ((N' : ℕ) : ℝ) := by
       rw [pow_two] at h ⊢
       exact_mod_cast h
     calc ((Nat.sqrt N' : ℝ)) = Real.sqrt (((Nat.sqrt N' : ℝ)) ^ 2) :=
           (Real.sqrt_sq (Nat.cast_nonneg _)).symm
       _ ≤ Real.sqrt N' := Real.sqrt_le_sqrt h2
   have h2 : Real.sqrt ((N' : ℝ)) ≤ Real.sqrt ((N' : ℝ) + 1) :=
     Real.sqrt_le_sqrt (by linarith)
   linarith [hsqrtN']
 calc ‖∑ α ∈ P, u (toC α) ^ m‖
     = ‖(1 : ℂ) + ((∑ β ∈ Q0, (u (toC (1 + β)) ^ m - u (toC β) ^ m))
         + ∑ β ∈ Q0, u (toC β) ^ m)‖ := by
       rw [hsum_translate, hQsplit, hdecomp]
   _ ≤ 1 + (‖∑ β ∈ Q0, (u (toC (1 + β)) ^ m - u (toC β) ^ m)‖
         + ‖∑ β ∈ Q0, u (toC β) ^ m‖) := by
       have ht1 := norm_add_le (1 : ℂ)
         ((∑ β ∈ Q0, (u (toC (1 + β)) ^ m - u (toC β) ^ m))
           + ∑ β ∈ Q0, u (toC β) ^ m)
       have ht2 := norm_add_le (∑ β ∈ Q0, (u (toC (1 + β)) ^ m - u (toC β) ^ m))
         (∑ β ∈ Q0, u (toC β) ^ m)
       have hn1 : ‖(1 : ℂ)‖ = 1 := by simp
       linarith [ht1, ht2]
   _ ≤ 1 + (2 * m * (500 * Real.sqrt (N' + 1)) + 3000 * (Nat.sqrt N' + 1)) := by
       have h := add_le_add hLip hmain
       linarith [h]
   _ ≤ 16000 * ((m : ℝ) + 1) * Real.sqrt (N + 1) := by
       have h1 : Real.sqrt ((N' : ℝ) + 1) ≤ 3 * Real.sqrt (N + 1) := hsqrtN'
       have h2 : ((Nat.sqrt N' : ℝ)) + 1 ≤ 3 * Real.sqrt (N + 1) + 1 := hsqrtN'nat
       have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
       nlinarith [hm1, hsq1, h1, h2, hm0,
         mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) * 500)]
theorem prSIBO (m : ℕ) (hm : ¬ (3 ∣ m)) :
   (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, ∑ α ∈ priON n, u (toC α) ^ m)
     =O[atTop] (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2)) := by
 obtain ⟨C, hC, hbound⟩ := primary_sum_bound m hm
 rw [Asymptotics.isBigO_iff]
 refine ⟨C * (m + 1) * 2, ?_⟩
 filter_upwards [Filter.eventually_ge_atTop 1] with N hN
 have h := hbound N
 have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
 have hsqrt : Real.sqrt (N + 1) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
   rw [← Real.sqrt_eq_rpow]
   calc Real.sqrt ((N : ℝ) + 1) ≤ Real.sqrt (4 * N) := by
         apply Real.sqrt_le_sqrt
         linarith
     _ = 2 * Real.sqrt N := by
         rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
         congr 1
         rw [show (4 : ℝ) = 2 ^ 2 from by norm_num,
           Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
 calc ‖∑ n ∈ Finset.Icc 1 N, ∑ α ∈ priON n, u (toC α) ^ m‖
     ≤ C * (m + 1) * Real.sqrt (N + 1) := h
   _ ≤ C * (m + 1) * (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) := by
       apply mul_le_mul_of_nonneg_left hsqrt
       positivity
   _ = C * (m + 1) * 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by ring
   _ ≤ C * (m + 1) * 2 * ‖(N : ℝ) ^ ((1 : ℝ) / 2)‖ := by
       rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
end
end K3Lean.PrimaryDiskBound
end
section

namespace K3Lean.HeckeModels
open Complex Finset Asymptotics Filter
open K3Lean.Eisenstein K3Lean.Eisenstein.Eis
open K3Lean.PrimaryDiskBound
open K3Lean.FermatHasseAngle
open K3Lean.FermatDirichletCriterion
open K3Lean.CanonicalFermatEuler
open K3Lean.HeckeEulerNonvanishing
open K3Lean.ExplicitFermatHecke
open K3Lean.PublishedInputs
noncomputable section
def hecC (m : ℕ) (n : ℕ) : ℂ :=
 ∑ α ∈ priON n, u (toC α) ^ m
@[simp] lemma hecCZ (m : ℕ) : hecC m 0 = 0 := by
 simp [hecC]
@[simp] lemma hecCO (m : ℕ) : hecC m 1 = 1 := by
 simp [hecC, priONO, u, map_one]
def extendCM (v : ℕ → ℂ) (n : ℕ) : ℂ :=
 if n = 0 then 0 else n.factorization.prod fun p k => v p ^ k
@[simp] lemma extCZ (v : ℕ → ℂ) : extendCM v 0 = 0 := rfl
@[simp] lemma extCO (v : ℕ → ℂ) : extendCM v 1 = 1 := by
 simp [extendCM]
lemma extCM (v : ℕ → ℂ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
   extendCM v (a * b) = extendCM v a * extendCM v b := by
 unfold extendCM
 rw [if_neg (Nat.mul_ne_zero ha hb), if_neg ha, if_neg hb,
   Nat.factorization_mul ha hb]
 exact Finsupp.prod_add_index' (fun p => pow_zero (v p)) (fun p k l => pow_add (v p) k l)
lemma extCPP (v : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
   extendCM v (p ^ k) = v p ^ k := by
 unfold extendCM
 rw [if_neg (pow_ne_zero k hp.ne_zero), hp.factorization_pow]
 rcases Nat.eq_zero_or_pos k with rfl | hk
 · simp
 · exact Finsupp.prod_single_index (pow_zero (v p))
lemma extCP (v : ℕ → ℂ) {p : ℕ} (hp : p.Prime) :
   extendCM v p = v p := by
 simpa using extCPP v hp 1
lemma noECLO (v : ℕ → ℂ) (hv : ∀ p, p.Prime → ‖v p‖ ≤ 1) (n : ℕ) :
   ‖extendCM v n‖ ≤ 1 := by
 unfold extendCM
 split_ifs with h
 · simp
 · calc ‖n.factorization.prod fun p k => v p ^ k‖
       = ∏ p ∈ n.factorization.support, ‖v p ^ (n.factorization p)‖ := by
         rw [Finsupp.prod, norm_prod]
     _ ≤ ∏ p ∈ n.factorization.support, 1 := by
         refine Finset.prod_le_prod (fun p _ => norm_nonneg _) fun p hp => ?_
         rw [norm_pow]
         exact pow_le_one₀ (norm_nonneg _)
           (hv p (Nat.prime_of_mem_primeFactors
             (by rwa [Nat.support_factorization] at hp)))
     _ = 1 := Finset.prod_const_one
def gPrime (m : ℕ) (p : ℕ) : ℂ :=
 if p % 3 = 1 then Complex.exp ((((m : ℝ) * fermatTraceAngle p : ℝ)) * Complex.I)
 else if p % 3 = 2 then Complex.I ^ m
 else 0
def hPrime (m : ℕ) (p : ℕ) : ℂ :=
 if p % 3 = 1 then Complex.exp ((-((m : ℝ) * fermatTraceAngle p) : ℝ) * Complex.I)
 else if p % 3 = 2 then -(Complex.I ^ m)
 else 0
lemma noERMI (r : ℝ) : ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 := by
 rw [Complex.norm_exp]
 simp
lemma norGPL (m p : ℕ) : ‖gPrime m p‖ ≤ 1 := by
 unfold gPrime
 split_ifs
 · exact le_of_eq (noERMI _)
 · rw [norm_pow, Complex.norm_I, one_pow]
 · simp
lemma norHPL (m p : ℕ) : ‖hPrime m p‖ ≤ 1 := by
 unfold hPrime
 split_ifs
 · exact le_of_eq (noERMI _)
 · rw [_root_.norm_neg, norm_pow, Complex.norm_I, one_pow]
 · simp
def g (m : ℕ) : ℕ → ℂ := extendCM (gPrime m)
def h (m : ℕ) : ℕ → ℂ := extendCM (hPrime m)
lemma norGLO (m n : ℕ) : ‖g m n‖ ≤ 1 :=
 noECLO _ (fun p _ => norGPL m p) n
lemma norHLO (m n : ℕ) : ‖h m n‖ ≤ 1 :=
 noECLO _ (fun p _ => norHPL m p) n
lemma gLSS (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
   LSeriesSummable (g m) s :=
 LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => norGLO m n) hs
lemma hLSS (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
   LSeriesSummable (h m) s :=
 LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => norHLO m n) hs
def cmTerm (v : ℕ → ℂ) (s : ℂ) : ℕ →*₀ ℂ where
 toFun := LSeries.term (extendCM v) s
 map_zero' := LSeries.term_zero _ _
 map_one' := by
   rw [LSeries.term_of_ne_zero one_ne_zero]
   simp
 map_mul' a b := by
   rcases eq_or_ne a 0 with rfl | ha
   · simp [LSeries.term_zero]
   rcases eq_or_ne b 0 with rfl | hb
   · simp [LSeries.term_zero]
   have hcast : ((a : ℂ) * (b : ℂ)) ^ s = (a : ℂ) ^ s * (b : ℂ) ^ s := by
     rw [(Complex.ofReal_natCast a).symm, (Complex.ofReal_natCast b).symm,
       mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
   rw [LSeries.term_of_ne_zero (Nat.mul_ne_zero ha hb),
     LSeries.term_of_ne_zero ha, LSeries.term_of_ne_zero hb,
     extCM v ha hb, Nat.cast_mul, hcast, div_mul_div_comm]
lemma cmTA (v : ℕ → ℂ) (s : ℂ) (n : ℕ) :
   cmTerm v s n = LSeries.term (extendCM v) s n := rfl
lemma sumNCT (v : ℕ → ℂ) (hv : ∀ p, p.Prime → ‖v p‖ ≤ 1)
   {s : ℂ} (hs : 1 < s.re) :
   Summable (fun n => ‖cmTerm v s n‖) := by
 have h1 : LSeriesSummable (extendCM v) s :=
   LSeriesSummable_of_bounded_of_one_lt_re
     (fun n _ => noECLO v hv n) hs
 simpa [cmTA] using h1.norm
lemma u_conj (z : ℂ) : u ((starRingEnd ℂ) z) = (starRingEnd ℂ) (u z) := by
 unfold u
 rw [map_div₀, RCLike.norm_conj]
 congr 1
 exact (Complex.conj_ofReal _).symm
lemma uTCPP {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1) {π : Eis}
   (hπnorm : natNorm π = p)
   (htrace : (fermatFrobeniusTrace p : ℂ) = toC π + toC (Eis.conj π)) :
   (u (toC π) = Complex.exp (((fermatTraceAngle p : ℝ)) * Complex.I) ∧
     u (toC (Eis.conj π)) = Complex.exp ((-(fermatTraceAngle p) : ℝ) * Complex.I)) ∨
   (u (toC π) = Complex.exp ((-(fermatTraceAngle p) : ℝ) * Complex.I) ∧
     u (toC (Eis.conj π)) = Complex.exp (((fermatTraceAngle p : ℝ)) * Complex.I)) := by
 have hpp : p.Prime := Fact.out
 have hz_conj : toC (Eis.conj π) = (starRingEnd ℂ) (toC π) := toC_conj π
 set z := toC π with hz_def
 have hnormz : ‖z‖ = Real.sqrt p := by
   rw [hz_def, norm_toC]
   congr 1
   have hc := natNC π
   rw [← hc, hπnorm]
   push_cast
   rfl
 have hsp : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hpp.pos)
 have hz0 : z ≠ 0 := by
   intro h0
   rw [h0, _root_.norm_zero] at hnormz
   exact hsp.ne hnormz
 have hretrace : (fermatFrobeniusTrace p : ℝ) = 2 * z.re := by
   have h := congrArg Complex.re htrace
   rw [hz_conj] at h
   simp only [Complex.add_re, Complex.conj_re, Complex.intCast_re] at h
   rw [h]
   ring
 have hcos : Real.cos z.arg = (fermatFrobeniusTrace p : ℝ) / (2 * Real.sqrt p) := by
   rw [Complex.cos_arg hz0, hnormz, hretrace]
   field_simp
 have hangle_def : fermatTraceAngle p = Real.arccos (Real.cos z.arg) := by
   unfold fermatTraceAngle
   rw [hcos]
 have hu : u z = Complex.exp (z.arg * Complex.I) := by
   have hmod := Complex.norm_mul_exp_arg_mul_I z
   have hne : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by
     exact_mod_cast (norm_pos_iff.mpr hz0).ne'
   unfold u
   rw [div_eq_iff hne, mul_comm]
   exact hmod.symm
 have huc : u ((starRingEnd ℂ) z) = Complex.exp (-(z.arg) * Complex.I) := by
   rw [u_conj, hu, ← Complex.exp_conj]
   congr 1
   rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
   push_cast
   ring
 rcases le_total 0 z.arg with h | h
 · left
   have hangle : fermatTraceAngle p = z.arg := by
     rw [hangle_def]
     exact Real.arccos_cos h (Complex.arg_le_pi z)
   constructor
   · rw [hu, hangle]
   · rw [hz_conj, huc, hangle]
     congr 1
     push_cast
     ring
 · right
   have hangle : fermatTraceAngle p = -z.arg := by
     rw [hangle_def, ← Real.cos_neg]
     exact Real.arccos_cos (by linarith) (by linarith [Complex.neg_pi_lt_arg z])
   constructor
   · rw [hu, hangle]
     congr 1
     push_cast
     ring
   · rw [hz_conj, huc, hangle]
     congr 1
     push_cast
     ring
lemma u_pow (z : ℂ) (n : ℕ) : u (z ^ n) = u z ^ n := by
 induction n with
 | zero =>
   simp [u]
 | succ n ih =>
   rw [pow_succ, u_mul, ih, pow_succ]
theorem heCPPS (m : ℕ) {p : ℕ} [Fact p.Prime]
   (hp : p % 3 = 1) (k : ℕ) :
   hecC m (p ^ k) =
     ∑ j ∈ Finset.range (k + 1), gPrime m p ^ j * hPrime m p ^ (k - j) := by
 have hpp : p.Prime := Fact.out
 obtain ⟨π, hπP, hπN, hns, htrace⟩ := K3Lean.CubicJacobi.exiPF p hp
 have hg : gPrime m p
     = Complex.exp ((((m : ℝ) * fermatTraceAngle p : ℝ)) * Complex.I) := by
   unfold gPrime
   rw [if_pos hp]
 have hh : hPrime m p
     = Complex.exp ((-((m : ℝ) * fermatTraceAngle p) : ℝ) * Complex.I) := by
   unfold hPrime
   rw [if_pos hp]
 unfold hecC
 rw [prONPPS hpp hπP hπN hns k,
   Finset.sum_image (priPSI hpp hπP hπN hns k)]
 rcases uTCPP hp hπN htrace with ⟨h1, h2⟩ | ⟨h1, h2⟩
 · refine Finset.sum_congr rfl fun j hj => ?_
   rw [Finset.mem_range] at hj
   show u (toC (π ^ j * Eis.conj π ^ (k - j))) ^ m = _
   rw [map_mul, map_pow, map_pow, u_mul, u_pow, u_pow, h1, h2, hg, hh]
   simp only [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_add]
   congr 1
   push_cast
   ring
 · have hreflect := Finset.sum_range_reflect
     (fun j => gPrime m p ^ j * hPrime m p ^ (k - j)) (k + 1)
   simp only [Nat.add_sub_cancel] at hreflect
   rw [← hreflect]
   refine Finset.sum_congr rfl fun j hj => ?_
   rw [Finset.mem_range] at hj
   show u (toC (π ^ j * Eis.conj π ^ (k - j))) ^ m = _
   rw [show k - (k - j) = j from by omega]
   rw [map_mul, map_pow, map_pow, u_mul, u_pow, u_pow, h1, h2, hg, hh]
   simp only [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_add]
   congr 1
   push_cast
   ring
theorem heCPPI (m : ℕ) {q : ℕ} [Fact q.Prime]
   (hq : q % 3 = 2) (k : ℕ) :
   hecC m (q ^ k) =
     ∑ j ∈ Finset.range (k + 1), gPrime m q ^ j * hPrime m q ^ (k - j) := by
 have hqp : q.Prime := Fact.out
 have hg : gPrime m q = Complex.I ^ m := by
   unfold gPrime
   rw [if_neg (by omega), if_pos hq]
 have hh : hPrime m q = -(Complex.I ^ m) := by
   unfold hPrime
   rw [if_neg (by omega), if_pos hq]
 have hRHS : ∑ j ∈ Finset.range (k + 1), gPrime m q ^ j * hPrime m q ^ (k - j)
     = (Complex.I ^ m) ^ k * ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) := by
   rw [Finset.mul_sum]
   refine Finset.sum_congr rfl fun j hj => ?_
   rw [Finset.mem_range] at hj
   rw [hg, hh, neg_pow]
   calc (Complex.I ^ m) ^ j * ((-1 : ℂ) ^ (k - j) * (Complex.I ^ m) ^ (k - j))
       = ((Complex.I ^ m) ^ j * (Complex.I ^ m) ^ (k - j)) * (-1 : ℂ) ^ (k - j) := by
         ring
     _ = (Complex.I ^ m) ^ k * (-1 : ℂ) ^ (k - j) := by
         rw [← pow_add, show j + (k - j) = k from by omega]
 have hALT : ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j)
     = if Even (k + 1) then 0 else 1 := by
   have h := Finset.sum_range_reflect (fun j => (-1 : ℂ) ^ j) (k + 1)
   simp only [Nat.add_sub_cancel] at h
   rw [h, neg_one_geom_sum]
 unfold hecC
 rw [prONPPI hqp hq k, hRHS, hALT]
 rcases Nat.even_or_odd k with hk | hk
 · obtain ⟨j, hj⟩ := hk
   have hk2 : 2 ∣ k := ⟨j, by omega⟩
   have hnot : ¬ Even (k + 1) := by
     rw [Nat.even_add_one]
     exact not_not_intro ⟨j, hj⟩
   have hdiv : k / 2 = j := by omega
   rw [if_pos hk2, if_neg hnot, mul_one, Finset.sum_singleton, hdiv]
   have htoC : toC ((-1) ^ j * (q : Eis) ^ j)
       = (-1 : ℂ) ^ j * (((q : ℝ) ^ j : ℝ) : ℂ) := by
     rw [map_mul, map_pow, map_pow, map_neg, map_one, map_natCast]
     push_cast
     ring
   rw [htoC, u_mul]
   have hu1 : u ((-1 : ℂ) ^ j) = (-1 : ℂ) ^ j := by
     unfold u
     have h1 : ‖(-1 : ℂ) ^ j‖ = 1 := by
       rw [norm_pow]
       simp
     rw [h1]
     push_cast
     rw [div_one]
   have hq0 : (0 : ℝ) < (q : ℝ) ^ j := by
     have := hqp.pos
     positivity
   have hone : u (1 : ℂ) = 1 := by
     unfold u
     simp
   have hu2 : u (((q : ℝ) ^ j : ℝ) : ℂ) = 1 := by
     have h1 : (((q : ℝ) ^ j : ℝ) : ℂ) = ((q : ℝ) ^ j : ℝ) * (1 : ℂ) := by
       ring
     rw [h1, uSP hq0, hone]
   rw [hu1, hu2, mul_one, ← pow_mul, ← pow_mul,
     show m * k = 2 * (j * m) from by rw [hj]; ring,
     pow_mul Complex.I 2 (j * m), Complex.I_sq]
 · have hk2 : ¬ (2 ∣ k) := by
     obtain ⟨b, hb⟩ := hk
     omega
   have heven : Even (k + 1) := by
     rw [Nat.even_add_one]
     intro hE
     obtain ⟨r, hr⟩ := hE
     obtain ⟨b, hb⟩ := hk
     omega
   rw [if_neg hk2, if_pos heven, Finset.sum_empty, mul_zero]
theorem heCPPT (m : ℕ) (k : ℕ) (hk : k ≠ 0) :
   hecC m (3 ^ k) = 0 := by
 have h := prONTP hk
 simp [hecC, h]
theorem hecCMC (m : ℕ) {a b : ℕ} (hab : Nat.Coprime a b) :
   hecC m (a * b) = hecC m a * hecC m b := by
 unfold hecC
 rw [prONMC hab,
   Finset.sum_image (fun x hx y hy hxy =>
     prONMCI hab (by exact_mod_cast hx) (by exact_mod_cast hy) hxy),
   Finset.sum_product, Finset.sum_mul_sum]
 refine Finset.sum_congr rfl fun β _ => ?_
 refine Finset.sum_congr rfl fun γ _ => ?_
 show u (toC (β * γ)) ^ m = u (toC β) ^ m * u (toC γ) ^ m
 rw [map_mul, u_mul, mul_pow]
lemma toAA (f : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
   toArithmeticFunction f n = f n := by
 simp [toArithmeticFunction, hn]
lemma toAECIM (v : ℕ → ℂ) :
   (toArithmeticFunction (extendCM v)).IsMultiplicative := by
 constructor
 · rw [toAA _ one_ne_zero]
   exact extCO v
 · intro a b hab
   rcases eq_or_ne a 0 with rfl | ha
   · rw [Nat.coprime_zero_left] at hab
     subst hab
     simp
   rcases eq_or_ne b 0 with rfl | hb
   · rw [Nat.coprime_zero_right] at hab
     subst hab
     simp
   rw [toAA _ (Nat.mul_ne_zero ha hb), toAA _ ha, toAA _ hb]
   exact extCM v ha hb
theorem hecCEC (m : ℕ) (n : ℕ) :
   hecC m n = (LSeries.convolution (g m) (h m)) n := by
 induction n using Nat.recOnPosPrimePosCoprime with
 | zero =>
   rw [hecCZ, LSeries.convolution_map_zero]
 | one =>
   rw [hecCO]
   simp only [LSeries.convolution_def, Nat.divisorsAntidiagonal_one,
     Finset.sum_singleton]
   rw [show (g m) 1 = 1 from extCO _,
     show (h m) 1 = 1 from extCO _, mul_one]
 | prime_pow p k hp hk =>
   have hpp : p.Prime := hp
   have hRHS : (LSeries.convolution (g m) (h m)) (p ^ k)
       = ∑ j ∈ Finset.range (k + 1), gPrime m p ^ j * hPrime m p ^ (k - j) := by
     rw [LSeries.convolution_def]
     show ∑ i ∈ (p ^ k).divisorsAntidiagonal, (g m) i.1 * (h m) i.2 = _
     rw [Nat.sum_divisorsAntidiagonal (fun x y => (g m) x * (h m) y),
       Nat.sum_divisors_prime_pow hpp]
     refine Finset.sum_congr rfl fun j hj => ?_
     rw [Finset.mem_range] at hj
     have hdiv : p ^ k / p ^ j = p ^ (k - j) := by
       rw [Nat.pow_div (by omega) hpp.pos]
     rw [hdiv]
     show extendCM (gPrime m) (p ^ j) * extendCM (hPrime m) (p ^ (k - j)) = _
     rw [extCPP _ hpp, extCPP _ hpp]
   rw [hRHS]
   have h3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
   rcases h3 with h3 | h3 | h3
   · have hp3 : p = 3 := by
       have hdvd : (3 : ℕ) ∣ p := by omega
       rcases hpp.eq_one_or_self_of_dvd 3 hdvd with h' | h'
       · norm_num at h'
       · omega
     subst hp3
     rw [heCPPT m k (by omega)]
     symm
     refine Finset.sum_eq_zero fun j hj => ?_
     have hg3 : gPrime m 3 = 0 := by
       unfold gPrime
       norm_num
     have hh3 : hPrime m 3 = 0 := by
       unfold hPrime
       norm_num
     rw [hg3, hh3]
     rcases Nat.eq_zero_or_pos j with rfl | hj0
     · rw [pow_zero, one_mul, zero_pow (by omega : k - 0 ≠ 0)]
     · rw [zero_pow (by omega : j ≠ 0), zero_mul]
   · have : Fact p.Prime := ⟨hpp⟩
     exact heCPPS m h3 k
   · have : Fact p.Prime := ⟨hpp⟩
     exact heCPPI m h3 k
 | coprime a b ha hb hab iha ihb =>
   rw [hecCMC m hab, iha, ihb]
   show (LSeries.convolution (g m) (h m)) a * (LSeries.convolution (g m) (h m)) b
     = (⇑(toArithmeticFunction (extendCM (gPrime m))
         * toArithmeticFunction (extendCM (hPrime m))) : ℕ → ℂ) (a * b)
   rw [((toAECIM (gPrime m)).mul
     (toAECIM (hPrime m))).map_mul_of_coprime hab]
   rfl
theorem heckeCoeff_LSeriesSummable (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
   LSeriesSummable (hecC m) s := by
 have hconv := (gLSS m hs).convolution (hLSS m hs)
 unfold LSeriesSummable at hconv ⊢
 refine hconv.congr fun n => ?_
 unfold LSeries.term
 split_ifs with h
 · rfl
 · rw [hecCEC]
theorem heCPSS (m : ℕ) (hm : ¬ (3 ∣ m)) :
   K3Lean.AbelMellinContinuation.ParSBO (hecC m) (1 / 2 : ℝ) := by
 unfold K3Lean.AbelMellinContinuation.ParSBO
 have h := prSIBO m hm
 refine h.congr_left fun N => ?_
 unfold hecC
 rfl
lemma cmTP (v : ℕ → ℂ) (s : ℂ) {p : ℕ} (hp : p.Prime) :
   cmTerm v s p = v p / (p : ℂ) ^ s := by
 show LSeries.term (extendCM v) s p = _
 rw [LSeries.term_of_ne_zero hp.pos.ne', extCP v hp]
lemma naCCEE {p : ℕ} (hp : p.Prime) (s : ℂ) :
   (p : ℂ) ^ s = Complex.exp (s * (Real.log p : ℂ)) := by
 rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.pos.ne'), ← Complex.natCast_log,
   mul_comm]
lemma noELORN {w : ℂ} (hw : w.re < 0) : ‖Complex.exp w‖ < 1 := by
 rw [Complex.norm_exp]
 exact Real.exp_lt_one_iff.mpr hw
lemma neLOSOA {X : ℂ} (hX : ‖X‖ < 1) :
   -Complex.log (1 - X) + -Complex.log (1 + X) = -Complex.log (1 - X ^ 2) := by
 have hre1 : 0 < (1 - X).re := by
   have := Complex.abs_re_le_norm X
   simp only [Complex.sub_re, Complex.one_re]
   have h1 : |X.re| ≤ ‖X‖ := Complex.abs_re_le_norm X
   have h2 : X.re ≤ ‖X‖ := le_trans (le_abs_self _) h1
   linarith
 have hre2 : 0 < (1 + X).re := by
   simp only [Complex.add_re, Complex.one_re]
   have h1 : |X.re| ≤ ‖X‖ := Complex.abs_re_le_norm X
   have h2 : -X.re ≤ ‖X‖ := le_trans (neg_le_abs _) h1
   linarith
 have h10 : (1 - X) ≠ 0 := by
   intro h0
   rw [sub_eq_zero] at h0
   rw [← h0] at hX
   simp at hX
 have h20 : (1 + X) ≠ 0 := by
   intro h0
   have : X = -1 := by linear_combination h0
   rw [this] at hX
   simp at hX
 have harg1 : |Complex.arg (1 - X)| < Real.pi / 2 :=
   Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre1)
 have harg2 : |Complex.arg (1 + X)| < Real.pi / 2 :=
   Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre2)
 have hmul : Complex.log ((1 - X) * (1 + X))
     = Complex.log (1 - X) + Complex.log (1 + X) := by
   apply Complex.log_mul h10 h20
   constructor
   · have := abs_lt.mp harg1
     have := abs_lt.mp harg2
     linarith
   · have := abs_lt.mp harg1
     have := abs_lt.mp harg2
     have hpi : 0 < Real.pi := Real.pi_pos
     linarith
 have hfactor : (1 - X) * (1 + X) = 1 - X ^ 2 := by ring
 rw [← neg_add, ← hmul, hfactor]
theorem heckeCoeff_LSeries_eq (m : ℕ) (hm : ¬ (3 ∣ m)) {s : ℂ} (hs : 1 < s.re) :
   LSeries (hecC m) s = expFPL fermatTraceAngle m s := by
 have hx : 0 < s.re - 1 := by linarith
 have h1 : LSeries (hecC m) s = LSeries (g m) s * LSeries (h m) s := by
   have he : LSeries (hecC m) = LSeries (LSeries.convolution (g m) (h m)) :=
     congrArg _ (funext (hecCEC m))
   rw [he, LSeries_convolution' (gLSS m hs) (hLSS m hs)]
 have hgsum := sumNCT (gPrime m) (fun p _ => norGPL m p) hs
 have hhsum := sumNCT (hPrime m) (fun p _ => norHPL m p) hs
 have hg2 : LSeries (g m) s
     = Complex.exp (∑' p : Nat.Primes,
         -Complex.log (1 - cmTerm (gPrime m) s p)) :=
   (EulerProduct.exp_tsum_primes_log_eq_tsum hgsum).symm
 have hh2 : LSeries (h m) s
     = Complex.exp (∑' p : Nat.Primes,
         -Complex.log (1 - cmTerm (hPrime m) s p)) :=
   (EulerProduct.exp_tsum_primes_log_eq_tsum hhsum).symm
 rw [h1, hg2, hh2, ← Complex.exp_add]
 unfold expFPL
 congr 1
 set F : FerES → ℂ := fun q =>
   -Complex.log
     (1 - (ferER (s.re - 1) q : ℂ) *
       ferELV fermatTraceAngle m s.im q) with hF_def
 have hFsum : Summable F :=
   suFEPL fermatTraceAngle m s.im (s.re - 1) hx
 have hF_nonprime : ∀ q : FerES, ¬ q.1.Prime → F q = 0 := by
   intro q hq
   rw [hF_def]
   simp only [ferER, dif_neg hq, Complex.ofReal_zero, zero_mul,
     sub_zero, Complex.log_one, neg_zero]
 set e : Nat.Primes × Fin 2 → FerES := fun pi => ((pi.1 : ℕ), pi.2)
   with he_def
 have he_inj : Function.Injective e := by
   rintro ⟨⟨p₁, hp₁⟩, i₁⟩ ⟨⟨p₂, hp₂⟩, i₂⟩ hpe
   simp only [he_def, Prod.mk.injEq] at hpe
   obtain ⟨h1', h2'⟩ := hpe
   exact Prod.ext (Subtype.ext h1') h2'
 have he_supp : Function.support F ⊆ Set.range e := by
   intro q hq
   rcases q with ⟨n, i⟩
   by_cases hn : n.Prime
   · exact ⟨(⟨n, hn⟩, i), rfl⟩
   · exact absurd (hF_nonprime (n, i) hn) hq
 have hslot : ∑' q : FerES, F q = ∑' pi : Nat.Primes × Fin 2, F (e pi) :=
   (he_inj.tsum_eq he_supp).symm
 have hFe : Summable (F ∘ e) := hFsum.comp_injective he_inj
 have hprod : ∑' pi : Nat.Primes × Fin 2, F (e pi)
     = ∑' p : Nat.Primes, (F ((p : ℕ), 0) + F ((p : ℕ), 1)) := by
   rw [show (fun pi : Nat.Primes × Fin 2 => F (e pi)) = F ∘ e from rfl]
   rw [hFe.tsum_prod' (fun b => Summable.of_finite)]
   refine tsum_congr fun p => ?_
   rw [tsum_fintype, Fin.sum_univ_two]
   rfl
 rw [hslot, hprod]
 have hAsum : Summable (fun p : Nat.Primes =>
     -Complex.log (1 - cmTerm (gPrime m) s p)) :=
   (hgsum.of_norm.clog_one_sub.neg).comp_injective Subtype.coe_injective
 have hBsum : Summable (fun p : Nat.Primes =>
     -Complex.log (1 - cmTerm (hPrime m) s p)) :=
   (hhsum.of_norm.clog_one_sub.neg).comp_injective Subtype.coe_injective
 rw [← hAsum.tsum_add hBsum]
 refine tsum_congr fun p => ?_
 obtain ⟨P, hP⟩ := p
 simp only
 have hlogP : 0 < Real.log P := Real.log_pos (by exact_mod_cast hP.one_lt)
 have h3 : P % 3 = 0 ∨ P % 3 = 1 ∨ P % 3 = 2 := by omega
 rcases h3 with h3 | h3 | h3
 ·
   have hg0 : gPrime m P = 0 := by
     unfold gPrime
     rw [if_neg (by omega), if_neg (by omega)]
   have hh0 : hPrime m P = 0 := by
     unfold hPrime
     rw [if_neg (by omega), if_neg (by omega)]
   have hrad : ∀ i : Fin 2, ferER (s.re - 1) (P, i) = 0 := by
     intro i
     unfold ferER
     rw [dif_pos hP, dif_neg (by omega : ¬ P % 3 = 1),
       dif_neg (fun hcon => by omega : ¬ (P % 3 = 2 ∧ i = 0))]
   have hFP : ∀ i : Fin 2, F (P, i) = 0 := by
     intro i
     rw [hF_def]
     simp only [hrad i, Complex.ofReal_zero, zero_mul, sub_zero,
       Complex.log_one, neg_zero]
   rw [cmTP _ _ hP, cmTP _ _ hP, hg0, hh0, zero_div]
   rw [hFP 0, hFP 1]
   simp [Complex.log_one]
 ·
   have hgP : gPrime m P
       = Complex.exp ((((m : ℝ) * fermatTraceAngle P : ℝ)) * Complex.I) := by
     unfold gPrime
     rw [if_pos h3]
   have hhP : hPrime m P
       = Complex.exp ((-((m : ℝ) * fermatTraceAngle P) : ℝ) * Complex.I) := by
     unfold hPrime
     rw [if_pos h3]
   have hXg : cmTerm (gPrime m) s P
       = (ferER (s.re - 1) (P, 0) : ℂ) *
           ferELV fermatTraceAngle m s.im (P, 0) := by
     rw [cmTP _ _ hP, hgP, naCCEE hP, ← Complex.exp_sub]
     unfold ferER ferELV
     rw [dif_pos hP, dif_pos h3, dif_pos hP, dif_pos h3, if_pos rfl,
       Complex.ofReal_exp, ← Complex.exp_add]
     congr 1
     apply Complex.ext <;>
       simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
         Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
         Complex.ofReal_re, Complex.ofReal_im] <;> ring
   have hXh : cmTerm (hPrime m) s P
       = (ferER (s.re - 1) (P, 1) : ℂ) *
           ferELV fermatTraceAngle m s.im (P, 1) := by
     rw [cmTP _ _ hP, hhP, naCCEE hP, ← Complex.exp_sub]
     unfold ferER ferELV
     rw [dif_pos hP, dif_pos h3, dif_pos hP, dif_pos h3,
       if_neg (by decide : ¬ ((1 : Fin 2) = 0)),
       Complex.ofReal_exp, ← Complex.exp_add]
     congr 1
     apply Complex.ext <;>
       simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
         Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
         Complex.ofReal_re, Complex.ofReal_im] <;> ring
   rw [hF_def]
   simp only
   rw [← hXg, ← hXh]
 ·
   set X : ℂ := Complex.I ^ m * Complex.exp (-(s * (Real.log P : ℂ))) with hX_def
   have hXnorm : ‖X‖ < 1 := by
     rw [hX_def, _root_.norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
     apply noELORN
     rw [show -(s * (Real.log P : ℂ)) = (-s) * (Real.log P : ℂ) from by ring]
     rw [Complex.mul_re]
     simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
       mul_zero, sub_zero]
     nlinarith
   have hgP : gPrime m P = Complex.I ^ m := by
     unfold gPrime
     rw [if_neg (by omega), if_pos h3]
   have hhP : hPrime m P = -(Complex.I ^ m) := by
     unfold hPrime
     rw [if_neg (by omega), if_pos h3]
   have hXg : cmTerm (gPrime m) s P = X := by
     rw [cmTP _ _ hP, hgP, naCCEE hP, hX_def,
       div_eq_mul_inv, ← Complex.exp_neg]
   have hXh : cmTerm (hPrime m) s P = -X := by
     rw [cmTP _ _ hP, hhP, naCCEE hP, hX_def, neg_div,
       div_eq_mul_inv, ← Complex.exp_neg]
   have hrad0 : ferER (s.re - 1) (P, 0)
       = Real.exp (-2 * (1 + (s.re - 1)) * Real.log P) := by
     unfold ferER
     rw [dif_pos hP, dif_neg (by omega : ¬ P % 3 = 1),
       dif_pos (⟨h3, rfl⟩ : P % 3 = 2 ∧ (0 : Fin 2) = 0)]
   have hloc0 : ferELV fermatTraceAngle m s.im (P, 0)
       = (-1 : ℂ) ^ m * Complex.exp ((-2 * s.im * Real.log P : ℝ) * Complex.I) := by
     unfold ferELV
     rw [dif_pos hP, dif_neg (by omega : ¬ P % 3 = 1),
       dif_pos (⟨h3, rfl⟩ : P % 3 = 2 ∧ (0 : Fin 2) = 0)]
   have hval0 : ((ferER (s.re - 1) (P, 0) : ℝ) : ℂ) *
       ferELV fermatTraceAngle m s.im (P, 0) = X ^ 2 := by
     rw [hrad0, hloc0, hX_def, Complex.ofReal_exp, mul_pow, ← pow_mul,
       show m * 2 = 2 * m from by ring, pow_mul, Complex.I_sq,
       mul_left_comm, pow_two, ← Complex.exp_add, ← Complex.exp_add]
     congr 2
     apply Complex.ext <;>
       simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
         Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
         Complex.neg_re, Complex.neg_im] <;> ring
   have hF0 : F (P, 0) = -Complex.log (1 - X ^ 2) := by
     rw [hF_def]
     simp only
     rw [hval0]
   have hF1 : F (P, 1) = 0 := by
     have hrad1 : ferER (s.re - 1) (P, 1) = 0 := by
       unfold ferER
       rw [dif_pos hP, dif_neg (by omega : ¬ P % 3 = 1),
         dif_neg (fun hcon => absurd hcon.2 (by decide : ¬ ((1 : Fin 2) = 0)))]
     rw [hF_def]
     simp only [hrad1, Complex.ofReal_zero, zero_mul, sub_zero,
       Complex.log_one, neg_zero]
   rw [hXg, hXh, hF0, hF1, add_zero, sub_neg_eq_add]
   exact neLOSOA hXnorm
theorem fermatRequiredDirichletModels :
   FerRDM fermatTraceAngle := by
 intro m hm
 have hm3 : ¬ (3 ∣ m) := by
   rcases hm with rfl | rfl | rfl <;> decide
 exact ⟨{ coeff := hecC m
          partial_sum_sqrt := heCPSS m hm3
          summable_gt_one := fun s hs => heckeCoeff_LSeriesSummable m hs
          euler_eq := fun s hs => heckeCoeff_LSeries_eq m hm3 hs }⟩
end
end K3Lean.HeckeModels
end
section
open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
 toFun : ℝ → E
 h1 : ContDiff ℝ n toFun
 h2 : HasCompactSupport toFun
structure trunc extends (CS 2 ℝ) where
 h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
 h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1
structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
 toFun : ℝ → E
 smooth : ContDiff ℝ n toFun
 integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)
abbrev W21 := W1 2 ℂ
section lemmas
noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)
lemma conDOR : ContDiff ℝ ∞ ofReal := by
 have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
 have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
 refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
 simpa [key'] using contDiff_const
omit [NormedSpace ℝ E] in
lemma tenF {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
   Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
 hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)
end lemmas
namespace CS
lemma ext {f g : CS n E} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; simp only [CS.mk.injEq]; exact funext h
variable {f : CS n E} {R x v : ℝ}
instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun
instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
 conDOR.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩
def neg (f : CS n E) : CS n E where
 toFun := -f
 h1 := f.h1.neg
 h2 := by simpa [HasCompactSupport, tsupport] using f.h2
instance : Neg (CS n E) where neg := neg
@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl
def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩
instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul
@[simp] lemma smul_apply : (R • f) x = R • f x := rfl
lemma continuous (f : CS n E) : Continuous f := f.h1.continuous
noncomputable def deriv (f : CS (n + 1) E) : CS n E where
 toFun := _root_.deriv f
 h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
 h2 := f.h2.deriv
lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
 (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt
lemma derS {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
 apply CS.ext; intro x ; exact (f.hasDerivAt x |>.const_smul R).deriv
noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
 by_cases h : R = 0
 · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
 · refine ⟨fun x => funscale g R x, ?_, ?_⟩
   · exact g.h1.comp (contDiff_const_smul R⁻¹)
   · exact g.h2.comp_smul (inv_ne_zero h)
lemma derS2 {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
 apply CS.ext; intro v ; by_cases hR : R = 0
 · simp [hR, scale, deriv]
 · simp only [scale, hR, ↓reduceDIte, smul_apply]
   exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
     (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv
lemma derS3 {f : CS (n + 1) E} :
   (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
 rw [derS2, smul_apply]
 by_cases hR : R = 0 <;> simp [hR, scale, funscale]
lemma hasDAS (f : CS (n + 1) E) (R x : ℝ) :
   HasDerivAt (f.scale R) (R⁻¹ • _root_.deriv f (R⁻¹ • x)) x := by
 convert hasDerivAt (f.scale R) x ; rw [derS3] ; rfl
lemma tenS (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
 apply (tenF f.continuous.continuousAt x).congr'
 filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]
lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
 obtain ⟨x, hx⟩ :=
   (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
 exact ⟨_, hx⟩
end CS
namespace trunc
instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun
instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS
lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)
lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
 (g.h4 x).trans <| Set.indicator_le_self' (by simp) x
lemma zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
 have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
 exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))
@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds
end trunc
namespace W1
instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun
lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous
lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
 f.smooth.differentiable (by simp)
lemma iteDS {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
   iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
 induction n generalizing f g with
 | zero => rfl
 | succ n ih =>
   have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
   have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
   have hfg : deriv (f - g) = deriv f - deriv g := by
     ext x ; apply deriv_sub
     · exact (hf.differentiable (by simp)).differentiableAt
     · exact (hg.differentiable (by simp)).differentiableAt
   simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]
noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
 toFun := _root_.deriv f
 smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
 integrable k hk := by
   simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)
lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
 f.differentiable.differentiableAt.hasDerivAt
def sub (f g : W1 n E) : W1 n E where
 toFun := f - g
 smooth := f.smooth.sub g.smooth
 integrable k hk := by
   have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
   have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
   simpa [iteDS hf hg] using (f.integrable hk).sub (g.integrable hk)
instance : Sub (W1 n E) where sub := sub
lemma intIDS {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
 induction n generalizing f with
 | zero => exact f.integrable
 | succ n ih => simpa [iteratedDeriv_succ'] using! ih (f := SchwartzMap.derivCLM ℝ ℂ f)
noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
 toFun := f
 smooth := f.smooth n
 integrable _ _ := intIDS
end W1
namespace W21
variable {f : W21}
noncomputable def norm (f : ℝ → ℂ) : ℝ :=
   (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)
lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
 add_nonneg (integral_nonneg (fun t => by simp))
   (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))
noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun
noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz
def ofCS2 (f : CS 2 ℂ) : W21 := by
 refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
 | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
 | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
 | 2 => simpa [iteratedDeriv_succ] using
   (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv
instance : Coe (CS 2 ℂ) W21 where coe := ofCS2
instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
 hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩
instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f
lemma hf (f : W21) : Integrable f := f.integrable zero_le_two
lemma hf' (f : W21) : Integrable (deriv f) := by
 simpa [iteratedDeriv_succ] using f.integrable one_le_two
lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
 simpa [iteratedDeriv_succ] using f.integrable le_rfl
end W21
theorem W21_approximation (f : W21) (g : trunc) :
   Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by
 let f' := f.deriv
 let f'' := f'.deriv
 let g' := (g : CS 2 ℝ).deriv
 let g'' := g'.deriv
 let h R v := 1 - g.scale R v
 let h' R := - (g.scale R).deriv
 let h'' R := - (g.scale R).deriv.deriv
 have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
   continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
 have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
 have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
 have dh R v : HasDerivAt (h R) (h' R v) v := by
   convert! CS.hasDAS (g : CS 2 ℝ) R v |>.const_sub 1 using 1
   simp [h', CS.derS3, show g.deriv.toFun = deriv g.toFun from rfl]
 have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
 have hh1 R v : |h R v| ≤ 1 := by
   by_cases hR : R = 0 <;>
     simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
       abs_one, le_refl, h]
   rw [abs_le] ; constructor <;>
   linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
 have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
   simpa using tendsto_inv_atTop_zero.const_mul v
 convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
 · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
 rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
 refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)
 · let F R v := ‖h R v * f v‖
   have eh v : ∀ᶠ R in atTop, h R v = 0 := by
     filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
     simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
   have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
     apply Eventually.of_forall ; intro R
     exact (ch.mul f.continuous).norm.aestronglyMeasurable
   have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
     apply Eventually.of_forall ; intro R
     apply Eventually.of_forall ; intro v
     simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
   have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
     apply Eventually.of_forall ; intro v
     apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
   simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4
 · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
   convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
   · have this R v :
       deriv (deriv (fun v => h R v * f v)) v =
         h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
       have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
       have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
       have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
         (dh R v).ofReal_comp.mul (df v)
       have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
         (dh' R v).ofReal_comp.mul (df v)
       have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
         (dh R v).ofReal_comp.mul (df' v)
       have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
         funext (fun v => (l3 v).deriv)
       rw [d1] ; convert! (l5.add l7).deriv using 1 ; ring
     simp_rw [this, F]
   obtain ⟨c1, mg'⟩ := g'.bounded
   obtain ⟨c2, mg''⟩ := g''.bounded
   let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
   have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
     apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
     exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
       (ch.mul f.deriv.deriv.continuous)
   have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
     have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
       filter_upwards [eventually_ge_atTop 1] with R hR v
       have hR' : R ≠ 0 := by linarith
       have : 0 ≤ R := by linarith
       simp only [CS.derS2, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
         abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
       simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
       convert_to _ ≤ c1 * 1
       · simp
       · rw [mul_comm]
         apply mul_le_mul (mg' _)
           (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
         exact (abs_nonneg _).trans (mg' 0)
     have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
       filter_upwards [eventually_ge_atTop 1] with R hR v
       have e1 : 0 ≤ R := by linarith
       have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
       have e3 : R ≠ 0 := by linarith
       simp only [CS.derS2, CS.derS, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
         abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
       convert_to _ ≤ 1 * (1 * c2)
       · simp
       apply mul_le_mul e2 ?_ (by positivity) zero_le_one
       apply mul_le_mul e2 ?_ (by positivity) zero_le_one
       simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
     filter_upwards [hc1, hc2] with R hc1 hc2
     apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
     simp only [F, bound, norm_norm]
     refine (norm_add_le _ _).trans ?_ ; apply add_le_add
     · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
       Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
     · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
   have e3 : Integrable bound volume :=
     (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
   have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
     apply Eventually.of_forall ; intro v
     have evg' : g' =ᶠ[𝓝 0] 0 := by convert! ← g.zero.deriv ; exact deriv_const' _
     have evg'' : g'' =ᶠ[𝓝 0] 0 := by convert! ← evg'.deriv ; exact deriv_const' _
     refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
     · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
         filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
         simp only [CS.derS2, CS.derS, CS.neg_apply, CS.smul_apply, smul_eq_mul,
           neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
         simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
         exact hR
       apply tendsto_nhds_of_eventually_eq
       filter_upwards [eh'' v] with R hR ; simp [hR]
     · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
         filter_upwards [(vR v).eventually evg'] with R hR
         simp [g'] at hR
         simp [h', CS.derS3, mul_comm R⁻¹, hR]
       apply tendsto_nhds_of_eventually_eq
       filter_upwards [eh' v] with R hR ; simp [hR]
     · simpa [h] using! ((g.tenS v).const_sub 1).ofReal.mul tendsto_const_nhds
   simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4
end
section
open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
 SchwartzMap VectorFourier BigOperators
local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩
section lemmas
@[simp]
theorem nnEOMC (z : Circle) : ‖z.val‖₊ = 1 :=
 NNReal.coe_eq_one.mp (by simpa using Circle.norm_coe z)
@[simp]
theorem nnnCS (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
 simp [show z • s = z.val * s from rfl]
noncomputable def e (u : ℝ) : ℝ →ᵇ ℂ where
 toFun v := 𝐞 (-v * u)
 map_bounded' :=
   ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by
     simp only [Circle.norm_coe]
     norm_num)⟩
@[simp] lemma e_apply (u : ℝ) (v : ℝ) : e u v = 𝐞 (-v * u) := rfl
@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
 simp [fourier_eq, integral_neg]
@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
   𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
 have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
 have := fourierIntegral_add continuous_fourierChar this hf hg
 exact congr_fun this x
@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
   𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
 simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x
@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
   𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
 exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u
end lemmas
theorem foISADD (f : W21) (u : ℝ) :
   (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
     𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
 have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
   apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
 have l4 : Differentiable ℝ f := f.differentiable
 have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
 simp [f.hf, l1, add_mul, Real.fourier_deriv f.hf' l5 f.hf'', Real.fourier_deriv f.hf l4 f.hf']
 field_simp [pi_ne_zero] ; ring_nf ; simp
@[simp] lemma derOR : deriv ofReal = fun _ => 1 := by
 ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv
end
section
open Filter Topology
namespace Asymptotics
variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
 {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
 {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}
variable [Norm E] [Norm F] [Norm G]
variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
 [NormedAddCommGroup E''] [NormedAddCommGroup F''] [NormedAddCommGroup G''] [SeminormedRing R]
 [SeminormedRing R']
theorem _root_.Filter.Eventually.natCast {f : ℝ → Prop} (hf : ∀ᶠ x in atTop, f x) :
   ∀ᶠ n : ℕ in atTop, f n :=
 tendsto_natCast_atTop_atTop.eventually hf
theorem IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
   (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
 h.comp_tendsto tendsto_natCast_atTop_atTop
end Asymptotics
end
section
open MeasureTheory Set Real
open scoped ContDiff
lemma smoUSI {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
   ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
   Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
   (Function.support Ψ = Set.Ioo a d) := by
 have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
   (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
   (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
   (by
     simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
       Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
       and_imp, imp_false, not_le, Set.mem_Ici]
     constructor <;> intros <;> linarith)
 obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
 simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
 use Ψ
 simp only [range_subset_iff, mem_Icc] at hΨrange
 refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
 · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
   simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
   bound
 · apply Set.indicator_le'
   · intro x hx
     rw [hΨ1 x |>.mp, Pi.one_apply]
     simpa using hx
   · exact fun x _ ↦ (hΨrange x).1
 · intro x
   apply Set.le_indicator_apply
   · exact fun _ ↦ (hΨrange x).2
   · intro hx
     rw [← hΨ0 x |>.mp]
     simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
 · ext x
   simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]
end
section
open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
 Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate
variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
 [RCLike 𝕜]
noncomputable def nterm (f : ℕ → ℂ) (σ' : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else ‖f n‖ / n ^ σ'
lemma nteENT {f : ℕ → ℂ} : nterm f σ' n = ‖term f σ' n‖ := by
 by_cases h : n = 0 <;> simp [nterm, term, h]
theorem noTENR (s : ℂ) :
   ‖term f s n‖ = nterm f (s.re) n := by
 simp only [nterm, term, apply_ite (‖·‖), norm_zero, norm_div]
 apply ite_congr rfl (fun _ ↦ rfl)
 intro h
 congr
 refine norm_natCast_cpow_of_pos (by omega) s
lemma hf_coe1 (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hσ : 1 < σ') :
   ∑' i, (‖term f σ' i‖₊ : ENNReal) ≠ ⊤ := by
 simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, ← norm_toNNReal]
 norm_cast
 apply Summable.toNNReal
 convert hf σ' hσ with i
 simp [nteENT]
instance instMeasurableSpace : MeasurableSpace Circle :=
 inferInstanceAs <| MeasurableSpace <| Subtype _
instance instBorelSpace : BorelSpace Circle :=
 inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)
lemma firFA (hψ : AEMeasurable ψ) {x : ℝ} (n : ℕ) : AEMeasurable fun (u : ℝ) ↦
   (‖fourierChar (-(u * ((1 : ℝ) / ((2 : ℝ) * π) * (n / x).log))) • ψ u‖ₑ : ENNReal) := by
 exact ((Real.continuous_fourierChar.comp (by fun_prop)).measurable.aemeasurable.smul hψ).enorm
lemma firFA2 :
   (2 : ℂ) * π * -(y * (1 / (2 * π) * Real.log ((n) / x))) = -(y * ((n) / x).log) := by
 calc
   _ = -(y * (((2 : ℂ) * π) / (2 * π) * Real.log ((n) / x))) := by ring
   _ = _ := by rw [div_self (by norm_num), one_mul]
lemma firFA3 (hx : 0 < x) (n : ℕ) :
   term f σ' n * 𝐞 (-(y * (1 / (2 * π) * Real.log (n / x)))) • ψ y =
   term f (σ' + y * I) n • (ψ y * x ^ (y * I)) := by
 by_cases hn : n = 0
 · simp [term, hn]
 simp only [term, hn, ↓reduceIte]
 calc
   _ = (f n * (cexp ((2 * π * -(y * (1 / (2 * π) * Real.log (n / x)))) * I) /
       ↑((n : ℝ) ^ σ'))) • ψ y := by
     rw [Circle.smul_def, fourierChar_apply, ofReal_cpow (by norm_num)]
     simp only [one_div, mul_inv_rev, mul_neg, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_inv,
       neg_mul, smul_eq_mul, ofReal_natCast]
     ring
   _ = (f n * (x ^ (y * I) / n ^ (σ' + y * I))) • ψ y := by
     congr 2
     have l1 : 0 < (n : ℝ) := by simpa using Nat.pos_iff_ne_zero.mpr hn
     have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
     have l3 : (n : ℂ) ≠ 0 := by simp [hn]
     rw [Real.rpow_def_of_pos l1, Complex.cpow_def_of_ne_zero l2, Complex.cpow_def_of_ne_zero l3]
     push_cast
     simp_rw [← Complex.exp_sub]
     congr 1
     rw [firFA2, Real.log_div l1.ne.symm hx.ne.symm]
     push_cast
     rw [Complex.ofReal_log hx.le]
     ring
   _ = _ := by simp ; group
lemma first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
   (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
   ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
   ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by
 calc
   _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
       ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
     simp only [Real.fourier_eq]
     simp only [one_div, mul_inv_rev, RCLike.inner_apply', conj_trivial]
   _ = ∑' n, ∫ (v : ℝ), term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
       ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
     simp [integral_const_mul]
   _ = ∫ (v : ℝ), ∑' n, term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
       ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
     refine (integral_tsum ?_ ?_).symm
     · refine fun _ ↦ AEMeasurable.aestronglyMeasurable ?_
       exact aemeasurable_const.mul ((Real.continuous_fourierChar.comp (by fun_prop)).measurable.aemeasurable.smul hsupp.aemeasurable)
     · simp only [enorm_mul]
       simp_rw [lintegral_const_mul'' _ (firFA hsupp.aemeasurable _)]
       calc
         _ = (∑' (i : ℕ), ‖term f σ' i‖ₑ) * ∫⁻ (a : ℝ), ‖ψ a‖ₑ ∂volume := by
           simp [ENNReal.tsum_mul_right, enorm_eq_nnnorm]
         _ ≠ ⊤ := ENNReal.mul_ne_top (hf_coe1 hf hσ)
           (ne_top_of_lt hsupp.2)
   _ = _ := by
     congr 1; ext y
     simp_rw [mul_assoc (LSeries _ _), ← smul_eq_mul (a := (LSeries _ _)), LSeries]
     rw [← Summable.tsum_smul_const]
     · simp_rw [firFA3 hx]
     · apply Summable.of_norm
       convert hf σ' hσ with n
       rw [noTENR]
       simp
lemma conMOA : Continuous (⇑Multiplicative.ofAdd : ℝ → ℝ) := ⟨fun _ ↦ id⟩
lemma secFIA (hσ : 1 < σ') :
   IntegrableOn (fun (x : ℝ) ↦ cexp (-((x : ℂ) * ((σ' : ℂ) - 1)))) (Ici (-Real.log x)) := by
 norm_cast
 suffices IntegrableOn (fun (x : ℝ) ↦ (rexp (-(x * (σ' - 1))))) (Ici (-x.log)) _ from this.ofReal
 simp_rw [fun (a x : ℝ) ↦ (by ring : -(x * a) = -a * x)]
 rw [integrableOn_Ici_iff_integrableOn_Ioi]
 apply exp_neg_integrableOn_Ioi
 linarith
lemma secFIA2 (hcont : Measurable ψ) (hsupp : Integrable ψ) (hσ : 1 < σ') :
   let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici (-Real.log x))).prod volume
   Integrable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
   (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
 intro ν
 constructor
 · apply Measurable.aestronglyMeasurable
   have hcont1 : Continuous fun p : ℝ × ℝ =>
       ((rexp (-p.1 * (σ' - 1))) : ℂ) *
         ((𝐞 (Multiplicative.ofAdd (-(p.2 * (p.1 / (2 * π))))) : Circle) : ℂ) := by
     apply Continuous.mul
     · fun_prop
     · refine Continuous.comp ?_ (Real.continuous_fourierChar.comp (by fun_prop))
       first
         | exact continuous_subtype_val
         | exact continuous_induced_dom
   have heq : (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
       (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a)
       = fun p : ℝ × ℝ =>
         ((((rexp (-p.1 * (σ' - 1))) : ℂ) *
           ((𝐞 (Multiplicative.ofAdd (-(p.2 * (p.1 / (2 * π))))) : Circle) : ℂ)) * ψ p.2) := by
     funext p
     simp [Function.uncurry, smul_eq_mul, mul_assoc]
   rw [heq]
   exact hcont1.measurable.mul (hcont.comp measurable_snd)
 · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
   let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
   suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
     simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, Function.uncurry]
   refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
   exact ENNReal.mul_lt_top (secFIA hσ).2 hsupp.2
lemma secFIA3 (hσ : 1 < σ') :
   IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-Real.log x)) := by
 refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
 suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [Complex.norm_exp]
 apply exp_neg_integrableOn_Ioi
 linarith
lemma secFA (hx : 0 < x) :
   -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(Real.log x))) / (1 - ↑σ' - ↑t * I)) =
   ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
 calc
   _ = cexp (↑(Real.log x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
     rw [← div_neg]; ring_nf
   _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
     rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)), Complex.ofReal_log hx.le]
   _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
     rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
   _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring
lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
   {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
   ∫ u in Ici (-log x), Real.exp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
   (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by
 conv in ↑(rexp _) * _ => { rw [Real.fourier_real_eq, ← smul_eq_mul, ← integral_smul] }
 rw [MeasureTheory.integral_integral_swap]
 swap
 · exact secFIA2 hcont hsupp hσ
 rw [← integral_const_mul]
 congr 1; ext t
 have hkey : ∀ u : ℝ,
     (rexp (-u * (σ' - 1)) : ℂ) • (𝐞 (-(t * (u / (2 * π)))) • ψ t) =
       cexp ((1 - ↑σ' - ↑t * I) * ↑u) * ψ t := by
   intro u
   simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Complex.ofReal_exp]
   rw [← mul_assoc, ← Complex.exp_add]
   congr 2
   push_cast
   field_simp
   ring
 simp_rw [hkey]
 rw [integral_mul_const]
 let c : ℂ := (1 - ↑σ' - ↑t * I)
 have : c ≠ 0 := by simp [Complex.ext_iff, c, sub_ne_zero.mpr hσ.ne]
 let f' (u : ℝ) := cexp (c * u)
 let f := fun (u : ℝ) ↦ (f' u) / c
 have hderiv : ∀ u ∈ Ici (-Real.log x), HasDerivAt f (f' u) u := by
   intro u _
   rw [show f' u = cexp (c * u) * (c * 1) / c by simp only [f']; field_simp]
   exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
 have hf : Tendsto f atTop (𝓝 0) := by
   apply tendsto_zero_iff_norm_tendsto_zero.mpr
   suffices Tendsto (fun (x : ℝ) ↦ ‖cexp (c * ↑x)‖ / ‖c‖) atTop (𝓝 (0 / ‖c‖)) by
     simpa [f, f'] using this
   apply Filter.Tendsto.div_const
   suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [Complex.norm_exp, mul_comm (1 - σ'), c]
   exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
 rw [integral_Ici_eq_integral_Ioi,
   integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (secFIA3 hσ) hf]
 simp only [f, f']
 change (0 - cexp (c * ↑(-Real.log x)) / c) * ψ t = _
 have harg : c * ↑(-Real.log x) = -((1 - ↑σ' - ↑t * I) * ↑(Real.log x)) := by
   simp only [c]; push_cast; ring
 have hc : c = 1 - ↑σ' - ↑t * I := rfl
 rw [harg, hc, zero_sub]
 rw [secFA hx]
 ring
lemma oneASP (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)
lemma decBK (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
 have l1 : 0 < 1 + u ^ 2 := oneASP _
 have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
   norm_cast ; simp only [Real.norm_eq_abs, abs_eq_self.2 l1.le]
 have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
 have key := foISADD f u
 simp only [Function.iterate_succ _ 1, Function.iterate_one, Function.comp_apply] at key
 rw [F_sub f.hf (f.hf''.const_mul (1 / (4 * ↑π ^ 2)))] at key
 rw [← div_eq_mul_inv, le_div_iff₀ l1, mul_comm, l2, ← norm_mul, key, sub_eq_add_neg]
 apply norm_add_le _ _ |>.trans
 change _ ≤ W21.norm _
 rw [norm_neg, F_mul, norm_mul, W21.norm]
 gcongr <;> apply VectorFourier.norm_fourierIntegral_le_integral_norm
lemma decBC (ψ : W21) :
   ∃ C : ℝ, ∀ u, ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
 simpa only [div_eq_mul_inv] using ⟨_, decBK ψ⟩
lemma conFI (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
 VectorFourier.fourierIntegral_continuous continuous_fourierChar
   (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
   ψ.hf
lemma W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) :
   Integrable fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c) := by
 have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
   simpa using! (integrable_inv_one_add_sq.comp_div hc).const_mul C
 have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume := by
   exact ((conFI ψ).comp (continuous_id.div_const c)).aestronglyMeasurable
 obtain ⟨C, h⟩ := decBC ψ
 apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C / (1 + (u / c) ^ 2)) (l1 C) l2 ?_
 apply Eventually.of_forall (fun x => h _)
lemma conLSA (hf : Summable (nterm f σ')) :
   Continuous fun x : ℝ => LSeries f (σ' + x * I) := by
 have l1 i : Continuous fun x : ℝ ↦ term f (σ' + x * I) i := by
   by_cases h : i = 0
   · simpa [h] using continuous_const
   · simpa [h] using! continuous_const.div (continuous_const.cpow (by fun_prop) (by simp [h]))
       (fun x => by simp [h])
 have l2 n (x : ℝ) : ‖term f (σ' + x * I) n‖ = nterm f σ' n := by
   by_cases h : n = 0
   · simp [h, nterm]
   · simp [h, nterm, cpow_add _ _ (Nat.cast_ne_zero.mpr h),
       Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
 exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))
lemma limiting_fourier_aux (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
   (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) (σ' : ℝ)
   (hσ' : 1 < σ') :
   ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
   A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ)
     (u / (2 * π)) = ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I) := by
 have hint : Integrable ψ := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
 have l3 : 0 < x := zero_lt_one.trans_le hx
 have l1 (σ') (hσ' : 1 < σ') := first_fourier hf hint l3 hσ'
 have l2 (σ') (hσ' : 1 < σ') := second_fourier ψ.h1.continuous.measurable hint l3 hσ'
 have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
   continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [l3])
 have l6 : Continuous fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
   apply ((conLSA (hf _ hσ')).mul ψ.h1.continuous).mul l8
 have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
   exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
 have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := by
   intro h ; have := congr_arg Complex.re h ; simp at this ; linarith
 have l7 : Continuous fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
     (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
   simp only [one_div, ← mul_assoc]
   refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
   fun_prop
 have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
     (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
   apply l7.integrable_of_hasCompactSupport
   exact ψ.h2.mul_left.mul_right.mul_left.mul_left
 simp_rw [l1 σ' hσ', l2 σ' hσ', ← integral_const_mul, ← integral_sub l4 l5]
 apply integral_congr_ae
 apply Eventually.of_forall
 intro u
 have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
 simp_rw [hG' e1, sub_mul, ← mul_assoc]
 simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
   mul_eq_zero, I_ne_zero, or_false]
 left ; left
 field_simp [e2]
 norm_cast
 simp [mul_assoc, ← rpow_add l3]
section nabla
variable {α E : Type*} [OfNat α 1] [Add α] [Sub α] {u : α → ℂ}
def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ Finset.range n, u i
def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n
def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)
def shift (u : α → E) (n : α) : E := u (n + 1)
@[simp] lemma cumZ [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]
lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
   cumsum u (n + 1) = cumsum u n + u n := by
 simp [cumsum, Finset.sum_range_succ]
@[simp] lemma nabC [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
 ext n ; simp [nabla, cumsum, Finset.range_add_one]
lemma negC [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
 funext (fun n => by simp [cumsum])
lemma cumN {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
 fun _ => Finset.sum_nonneg (fun i _ => hu i)
omit [Sub α] in
lemma neg_nabla [Ring E] {u : α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla, nnabla]
omit [Sub α] in
@[simp] lemma nabla_mul [Ring E] {u : α → E} {c : E} : nabla (fun n => c * u n) = c • nabla u := by
 ext n ; simp [nabla, mul_sub]
omit [Sub α] in
@[simp] lemma nnaM [Ring E] {u : α → E} {c : E} :
   nnabla (fun n => c * u n) = c • nnabla u := by
 ext n ; simp [nnabla, mul_sub]
end nabla
lemma Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
   cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
 simp_rw [add_comm n, cumsum, sum_range_add, sum_range_one, add_comm 1] ; rfl
lemma Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
   cumsum u (n + 1) = cumsum u n + u n := by
 simp [cumsum, Finset.range_add_one, add_comm]
lemma sumBP {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
   cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
   cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
 have l1 : ∑ x ∈ Finset.range (n + 1), A (x + 1) * b x = ∑ x ∈ Finset.range n,
     A (x + 1) * b x + A (n + 1) * b n :=
   Finset.sum_shift_back
 have l2 : ∑ x ∈ Finset.range (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ Finset.range n,
     A (x + 1) * b (x + 1) :=
   Finset.sum_shift_front
 simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, Finset.sum_sub_distrib, l1, l2, shift,
   mul_sub]
 abel
lemma sumBP2 {E : Type*} [Ring E] {a b : ℕ → E} {n : ℕ} :
   cumsum (a * b) (n + 1) = cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * nabla b) n := by
 simpa using! sumBP (a := a) (b := b) (A := cumsum a) (by simp)
lemma sumBP3 {E : Type*} [Ring E] {a b : ℕ → E} :
   shift (cumsum (a * b)) = shift (cumsum a) * b - cumsum (shift (cumsum a) * nabla b) := by
 ext n ; apply sumBP2
lemma sumIB {u : ℕ → ℝ} (hu : 0 ≤ u) :
   Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
 have l1 : (cumsum u =O[atTop] 1) ↔ _ := isBigO_one_nat_atTop_iff
 have l2 n : ‖cumsum u n‖ = cumsum u n := by simpa using cumN hu n
 simp only [BoundedAtFilter, l1, l2]
 constructor <;> intro ⟨C, h1⟩
 · exact ⟨C, fun n => sum_le_hasSum _ (fun i _ => hu i) h1⟩
 · exact summable_of_sum_range_le hu h1
lemma Filter.EventuallyEq.summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
   Summable u :=
 summable_of_isBigO_nat hu h.isBigO
lemma sumCA {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
 constructor <;> intro h <;> simp [huv.summable, huv.symm.summable, h]
lemma BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
   BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
 have : u = fun n => (u n + c) + (-c) := by ext n ; ring
 simp only [BoundedAtFilter]
 constructor <;> intro h
 on_goal 1 => rw [this]
 all_goals { exact h.add (const_boundedAtFilter _ _) }
lemma BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
   BoundedAtFilter atTop (fun n => u (n + N)) ↔ BoundedAtFilter atTop u := by
 simp only [BoundedAtFilter, isBigO_iff, norm_eq_abs, Pi.one_apply,
   eventually_atTop]
 constructor <;> intro ⟨C, n₀, h⟩ <;> use C
 · refine ⟨n₀ + N, fun n hn => ?_⟩
   obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (m := N) (n := n) (by grind)
   exact h _ <| Nat.add_le_add_iff_right.mp hn
 · exact ⟨n₀, fun n hn => h _ (by grind)⟩
lemma sumIB2 {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
   Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
 obtain ⟨N, hu⟩ := eventually_atTop.mp hu
 have e2 : cumsum (fun i ↦ u (i + N)) = fun n => cumsum u (n + N) - cumsum u N := by
   ext n ; simp_rw [cumsum, add_comm _ N, Finset.sum_range_add] ; ring
 rw [← summable_nat_add_iff N, sumIB (fun n => hu _ <| Nat.le_add_left N n), e2]
 simp_rw [sub_eq_add_neg, BoundedAtFilter.add_const, BoundedAtFilter.comp_add]
lemma bouOS {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
   BoundedAtFilter atTop u := by
 simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
 obtain ⟨C, N, hC⟩ := h
 refine ⟨C, N + 1, fun n hn => ?_⟩
 simp only [shift] at hC
 have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
 have r2 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
 simpa [r2] using hC (n - 1) r1
lemma dirT {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
   (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
   (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
 have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
   filter_upwards [hbb] with n hb
   exact mul_nonneg (by simpa [shift] using! Finset.sum_nonneg' ha) (sub_nonneg.mpr hb)
 rw [sumIB (mul_nonneg ha hb)]
 rw [sumIB2 l1] at h
 apply bouOS
 simpa only [sumBP3, sub_eq_add_neg, negC, ← mul_neg, neg_nabla]
   using hAb.add h
lemma exiAOE {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, u (n + 1) ≤ u n) :
   ∃ v : ℕ → ℝ, range v ⊆ range u ∧ Antitone v ∧ v =ᶠ[atTop] u := by
 obtain ⟨N, hN⟩ := eventually_atTop.mp hu
 let v (n : ℕ) := u (if n < N then N else n)
 refine ⟨v, ?_, ?_, ?_⟩
 · exact fun x ⟨n, hn⟩ => ⟨if n < N then N else n, hn⟩
 · refine antitone_nat_of_succ_le (fun n => ?_)
   by_cases h : n < N
   · by_cases h' : n + 1 < N <;> simp [v, h, h']
     have : n + 1 = N := by linarith
     simp [this]
   · have : ¬(n + 1 < N) := by linarith
     simp only [this, ↓reduceIte, h, ge_iff_le, v] ; apply hN ; linarith
 · have : ∀ᶠ n in atTop, ¬(n < N) := by simpa using ⟨N, fun b hb => by linarith⟩
   filter_upwards [this] with n hn ; simp [v, hn]
lemma suIMLS : Summable (fun n : ℕ => (n * (Real.log n) ^ 2)⁻¹) := by
 let u (n : ℕ) := (n * (Real.log n) ^ 2)⁻¹
 have l7 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
   tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
 have l8 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
 have l9 : ∀ᶠ n in atTop, u (n + 1) ≤ u n := by
   filter_upwards [l7, l8] with n l2 l8; dsimp [u]; gcongr <;> simp
 obtain ⟨v, l1, l2, l3⟩ := exiAOE l9
 rw [sumCA l3.symm]
 have l4 (n : ℕ) : 0 ≤ v n := by obtain ⟨k, hk⟩ := l1 ⟨n, rfl⟩ ; rw [← hk] ; positivity
 apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a ↦ l2 a)).mp
 suffices this : ∀ᶠ k : ℕ in atTop, 2 ^ k * v (2 ^ k) = ((k : ℝ) ^ 2)⁻¹ * ((Real.log 2) ^ 2)⁻¹ by
   exact (sumCA this).mpr <| (Real.summable_nat_pow_inv.mpr one_lt_two).mul_right _
 have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
   l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
 filter_upwards [l5, l8] with k l5 l8
 simp only [l5, mul_inv_rev, Nat.cast_pow, Nat.cast_ofNat, log_pow, u]
 field_simp
lemma teMAAT {a : ℝ} (ha : 0 < a) (b : ℝ) :
   Tendsto (fun x => a * x + b) atTop atTop :=
 tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)
lemma isLOCAT {α : Type*} [Preorder α] (a : ℝ) {f : α → ℝ}
   (hf : Tendsto f atTop atTop) : (fun _ => a) =o[atTop] f := by
 simp [tendsto_norm_atTop_atTop.comp hf]
lemma isLOMAS (a b : ℝ) : (fun x => a * x + b) =o[atTop] (fun x => x ^ 2) := by
 apply IsLittleO.add
 · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
 · apply isLOCAT _ <| tendsto_pow_atTop (by linarith)
lemma loMAIOL {a : ℝ} (ha : 0 < a) (b : ℝ) :
   (fun x => Real.log (a * x + b)) =O[atTop] Real.log := by
 apply IsBigO.of_bound (2 : ℕ)
 have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := tendsto_atTop.mp tendsto_log_atTop 0
 have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
   tendsto_atTop.mp (tendsto_log_atTop.comp (teMAAT ha b)) 0
 have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := tendsto_atTop.mp (teMAAT ha b) 1
 have l1 : ∀ᶠ x : ℝ in atTop, a * x + b ≤ x ^ 2 := by
   filter_upwards [(isLOMAS a b).eventuallyLE, l5] with x r2 l5
   simpa [abs_eq_self.mpr (zero_le_one.trans l5)] using r2
 filter_upwards [l1, l2, l3, l5] with x l1 l2 l3 l5
 simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, Real.log_pow] using
   Real.log_le_log (by linarith) l1
lemma isBOLMA {a : ℝ} (ha : 0 < a) (b : ℝ) :
   Real.log =O[atTop] (fun x => Real.log (a * x + b)) := by
 convert! (loMAIOL (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
   (teMAAT (b := b) ha) using 1
 ext x
 simp only [Function.comp_apply]
 congr
 field_simp
 simp
lemma logILD {d : ℝ} (hb : 0 < d) :
   (fun n ↦ Real.log n) =O[atTop] (fun n ↦ Real.log (n / d)) := by
 convert isBOLMA (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp
lemma Asymptotics.IsBigO.add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
   f =O[atTop] (f + g) := by
 rw [isLittleO_iff] at h ; specialize h (c := 2⁻¹) (by norm_num)
 rw [isBigO_iff'']
 refine ⟨2⁻¹, by norm_num, ?_⟩
 filter_upwards [h] with x h
 simp only [norm_eq_abs, Pi.add_apply] at h ⊢
 calc _ = |f x| - 2⁻¹ * |f x| := by ring
      _ ≤ |f x| - |g x| := by linarith
      _ ≤ |(|f x| - |g x|)| := le_abs_self _
      _ ≤ _ := by rw [← sub_neg_eq_add, ← abs_neg (g x)] ; exact abs_abs_sub_abs_le (f x) (-g x)
lemma Asymptotics.IsBigO.sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
   (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
 simpa [pow_two] using h.mul h
lemma logSIM {a b : ℝ} (hb : 0 < b) :
   (fun x ↦ Real.log x ^ 2) =O[atTop] (fun x ↦ a + Real.log (x / b) ^ 2) := by
 apply (logILD hb).sq.trans ; simp_rw [add_comm a]
 refine IsBigO.add_isLittleO_right <| isLOCAT _ ?_
 exact (tendsto_pow_atTop two_ne_zero).comp <|
   tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb
theorem loADIOL (a : ℝ) {b : ℝ} (hb : 0 < b) :
   (fun x ↦ Real.log ((x + a) / b)) =O[atTop] fun x ↦ Real.log x := by
 convert loMAIOL (inv_pos.mpr hb) (a / b) using 3 ; ring
lemma loAOSLL {x : ℝ} (hx : 0 < x) : nabla Real.log x ≤ x⁻¹ := by
 have l1 : ContinuousOn Real.log (Icc x (x + 1)) := by
   apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
 have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt Real.log t⁻¹ t :=
   Real.hasDerivAt_log (by linarith [ht.1])
 obtain ⟨t, ⟨ht1, _⟩, htx⟩ := exists_hasDerivAt_eq_slope Real.log (·⁻¹) (by linarith) l1 l2
 simp only [add_sub_cancel_left, div_one] at htx
 rw [nabla, ← htx, inv_le_inv₀ (by linarith) hx]
 exact ht1.le
lemma nabLM : nabla Real.log =O[atTop] fun x ↦ 1 / x := by
 apply IsBigO.of_bound 1
 filter_upwards [eventually_gt_atTop 0] with x l1
 have l2 : log x ≤ log (x + 1) := log_le_log l1 (by linarith)
 simpa [nabla, abs_eq_self.mpr l1.le, abs_eq_self.mpr (sub_nonneg.mpr l2)] using
   loAOSLL l1
lemma nabla_log {b : ℝ} (hb : 0 < b) :
   nabla (fun x => Real.log (x / b)) =O[atTop] (fun x => 1 / x) := by
 refine EventuallyEq.trans_isBigO ?_ nabLM
 filter_upwards [eventually_gt_atTop 0] with x l2
 rw [nabla, log_div (by linarith) (by linarith), log_div l2.ne.symm (by linarith), nabla] ; ring
lemma nnaMLS (a : ℝ) {b : ℝ} (hb : 0 < b) :
   nabla (fun x => x * (a + Real.log (x / b) ^ 2)) =O[atTop] (fun x => Real.log x ^ 2) := by
 have l1 : nabla (fun n => n * (a + Real.log (n / b) ^ 2)) = fun n =>
     a + Real.log ((n + 1) / b) ^ 2 +
       (n * (Real.log ((n + 1) / b) ^ 2 - Real.log (n / b) ^ 2)) := by
   ext n ; simp [nabla] ; ring
 have l2 := (isLOCAT a
   ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
 have l3 := (loADIOL 1 hb).sq
 have l4 : (fun x => Real.log ((x + 1) / b) + Real.log (x / b)) =O[atTop] Real.log := by
   simpa using (loADIOL _ hb).add (loADIOL 0 hb)
 have e2 : (fun x : ℝ => x * (Real.log x * (1 / x))) =ᶠ[atTop] Real.log := by
   filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
 have l5 : (fun n ↦ n * (Real.log n * (1 / n))) =O[atTop] (fun n ↦ (Real.log n) ^ 2) :=
   e2.trans_isBigO
     (by simpa using! (isLOMAS 1 0).isBigO.comp_tendsto Real.tendsto_log_atTop)
 simp_rw [l1, _root_.sq_sub_sq]
 exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))
lemma nnaBA (a : ℝ) {b : ℝ} (hb : 0 < b) :
   Tendsto (fun x => x * (a + Real.log (x / b) ^ 2)) atTop atTop :=
 tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
   (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb
lemma nnaBA2 (a : ℝ) {b : ℝ} (hb : 0 < b) :
   ∀ᶠ x in atTop, 0 < x * (a + Real.log (x / b) ^ 2) :=
 (nnaBA a hb).eventually (eventually_gt_atTop 0)
lemma Real.log_eventually_gt_atTop (a : ℝ) :
   ∀ᶠ x in atTop, a < Real.log x :=
 Real.tendsto_log_atTop.eventually (eventually_gt_atTop a)
theorem noLNON (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
   ‖x‖ ≤ ‖y‖ := by
 simp_rw [Real.norm_eq_abs]
 apply abs_le_abs hxy
 linarith
lemma nnaBA3 {x : ℝ} (hx : 0 < x) :
   nnabla (fun n ↦ 1 / (n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2))) =O[atTop]
   (fun n ↦ 1 / (Real.log n ^ 2 * n ^ 2)) := by
 let d n : ℝ := n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2)
 change (fun x_1 ↦ nnabla (fun n ↦ 1 / d n) x_1) =O[atTop] _
 have l2 : ∀ᶠ n in atTop, 0 < d n := (nnaBA2 ((2 * π) ^ 2) hx)
 have l3 : ∀ᶠ n in atTop, 0 < d (n + 1) :=
   (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually l2
 have l1 : ∀ᶠ n : ℝ in atTop,
     nnabla (fun n ↦ 1 / d n) n = (d (n + 1) - d n) * (d n)⁻¹ * (d (n + 1))⁻¹ := by
   filter_upwards [l2, l3] with n l2 l3
   rw [nnabla, one_div, one_div, inv_sub_inv l2.ne.symm l3.ne.symm, div_eq_mul_inv, mul_inv,
     mul_assoc]
 have l4 : (fun n => (d n)⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
   apply IsBigO.inv_rev
   · refine (isBigO_refl _ _).mul <| (logSIM hx)
   · filter_upwards [Real.log_eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx'
     rw [← not_imp_not]
     intro _
     positivity
 have l5 : (fun n => (d (n + 1))⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
   refine IsBigO.trans ?_ l4
   rw [isBigO_iff]; use 1
   have e3 : ∀ᶠ n in atTop, d n ≤ d (n + 1) := by
     filter_upwards [eventually_ge_atTop x] with n hn
     have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
     have : 0 ≤ n := hx.le.trans hn
     simp only [d]
     gcongr <;> simp [Real.log_nonneg, *]
   filter_upwards [l2, l3, e3] with n e1 e2 e3
   simp_rw [one_mul]
   exact noLNON _ _ (inv_nonneg.mpr e2.le) (inv_anti₀ e1 e3)
 have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (Real.log n) ^ 2) := by
   simpa [d, nabla] using! (nnaMLS ((2 * π) ^ 2) hx)
 apply EventuallyEq.trans_isBigO l1
 apply ((l6.mul l4).mul l5).trans_eventuallyEq
 filter_upwards [eventually_ge_atTop 2, Real.log_eventually_gt_atTop 0] with n hn hn'
 field_simp
lemma nnaB (C : ℝ) {x : ℝ} (hx : 0 < x) :
   nnabla (fun n => C / (1 + (Real.log (n / x) / (2 * π)) ^ 2) / n) =O[atTop]
   (fun n => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
 field_simp
 simp only [div_eq_mul_inv, mul_inv, nnaM, one_mul]
 apply IsBigO.const_mul_left
 simpa [div_eq_mul_inv, mul_pow, mul_comm] using nnaBA3 hx
def chebyWith (C : ℝ) (f : ℕ → ℂ) : Prop := ∀ n, cumsum (‖f ·‖) n ≤ C * n
def cheby (f : ℕ → ℂ) : Prop := ∃ C, chebyWith C f
lemma cheby.bigO (h : cheby f) : cumsum (‖f ·‖) =O[atTop] ((↑) : ℕ → ℝ) := by
 have l1 : 0 ≤ cumsum (‖f ·‖) := cumN (fun _ => norm_nonneg _)
 obtain ⟨C, hC⟩ := h
 apply isBigO_of_le' (c := C) atTop
 intro n
 rw [Real.norm_eq_abs, abs_eq_self.mpr (l1 n)]
 simpa using hC n
lemma limFLA (hcheby : cheby f) (hx : 0 < x) (C : ℝ) (hC : 0 ≤ C) :
   Summable fun n ↦ ‖f n‖ / ↑n * (C / (1 + (1 / (2 * π) * Real.log (↑n / x)) ^ 2)) := by
 let a (n : ℕ) := (C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2) / ↑n)
 replace hcheby := hcheby.bigO
 have l1 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n : ℕ => (↑(n + 1) : ℝ)) :=
   hcheby.comp_tendsto <| tendsto_add_atTop_nat 1
 have l2 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n => (n : ℝ)) :=
   l1.trans
     (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1, by simpa using ⟨1, by tauto⟩⟩)
 have l5 : BoundedAtFilter atTop (fun n : ℕ => C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2)) := by
   simp only [BoundedAtFilter]
   field_simp
   apply isBigO_of_le' (c := C) ; intro n
   have : 0 ≤ 2 ^ 2 * π ^ 2 + Real.log (n / x) ^ 2 := by positivity
   simp only [norm_div, norm_mul, norm_eq_abs, abs_eq_self.mpr hC, norm_pow,
     abs_eq_self.mpr pi_nonneg, abs_eq_self.mpr this, Pi.one_apply, one_mem,
     CStarRing.norm_of_mem_unitary, mul_one, ge_iff_le, Nat.abs_ofNat]
   apply div_le_of_le_mul₀ this hC
   rw [mul_add, ← mul_assoc]
   apply le_add_of_le_of_nonneg le_rfl
   positivity
 have l3 : a =O[atTop] (fun n => 1 / (n : ℝ)) := by
   simpa [a] using! IsBigO.mul l5 (isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) _)
 have l4 : nnabla a =O[atTop] (fun n : ℕ => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
   convert (nnaB C hx).natCast ; simp [nnabla, a]
 simp_rw [div_mul_eq_mul_div, mul_div_assoc, one_mul]
 apply dirT
 · intro n ; exact norm_nonneg _
 · intro n ; positivity
 · apply (l2.mul l3).trans_eventuallyEq
   apply eventually_of_mem (Ici_mem_atTop 1)
   intro x (hx : 1 ≤ x)
   have : x ≠ 0 := Nat.one_le_iff_ne_zero.mp hx
   simp [this]
 · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
   filter_upwards [this] with n hn
   have e1 : 0 < (n : ℝ) := by linarith
   have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
   have e3 := Nat.le_succ n
   gcongr
   refine div_nonneg (Real.log_nonneg e2) (by norm_num [pi_nonneg])
 · apply summable_of_isBigO_nat suIMLS
   apply (l2.mul l4).trans_eventuallyEq
   apply eventually_of_mem (Ici_mem_atTop 2)
   intro x (hx : 2 ≤ x)
   have : (x : ℝ) ≠ 0 := by simp ; linarith
   have : Real.log x ≠ 0 := by
     have ll : 2 ≤ (x : ℝ) := by simp [hx]
     simp
     grind
   field_simp
theorem limFL (hcheby : cheby f) (ψ : W21) (hx : 0 < x) :
   Tendsto (fun σ' : ℝ ↦
       ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x))) (𝓝[>] 1)
     (𝓝 (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x)))) := by
 obtain ⟨C, hC⟩ := decBC ψ
 have : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
 refine tendsto_tsum_of_dominated_convergence
   (limFLA hcheby hx C this) (fun n => ?_) ?_
 · apply Tendsto.mul_const
   by_cases h : n = 0 <;> simp only [term, h, ↓reduceIte, CharP.cast_eq_zero, div_zero,
     tendsto_const_nhds_iff]
   refine tendsto_const_nhds.div ?_ (by simp [h])
   simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
 · rw [eventually_nhdsWithin_iff]
   apply Eventually.of_forall
   intro σ' (hσ' : 1 < σ') n
   rw [norm_mul, ← nteENT]
   refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
   by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
   have : 1 ≤ (n : ℝ) := by simpa using! Nat.pos_iff_ne_zero.mpr h
   refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [Nat.pos_iff_ne_zero]) ?_
   simpa using Real.rpow_le_rpow_of_exponent_le this hσ'.le
theorem limFLA2 (x : ℝ) (C : ℝ) :
   Integrable (fun t ↦ max |x| 1 * (C / (1 + (t / (2 * π)) ^ 2)))
     (Measure.restrict volume (Ici (-Real.log x))) := by
 simp_rw [div_eq_mul_inv C]
 exact (((integrable_inv_one_add_sq.comp_div
   (by simp [pi_ne_zero])).const_mul _).const_mul _).restrict
theorem limFL2 (A : ℝ) (ψ : W21) (hx : 1 ≤ x) :
   Tendsto (fun σ' ↦ A * ↑(x ^ (1 - σ')) *
       ∫ u in Ici (-Real.log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))
     (𝓝[>] 1) (𝓝 (A * ∫ u in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))) := by
 obtain ⟨C, hC⟩ := decBC ψ
 apply Tendsto.mul
 · suffices h : Tendsto (fun σ' : ℝ ↦ ofReal (x ^ (1 - σ'))) (𝓝[>] 1) (𝓝 1) by
     simpa using h.const_mul ↑A
   suffices h : Tendsto (fun σ' : ℝ ↦ x ^ (1 - σ')) (𝓝[>] 1) (𝓝 1) from
     (continuous_ofReal.tendsto 1).comp h
   have : Tendsto (fun σ' : ℝ ↦ σ') (𝓝 1) (𝓝 1) := fun _ a ↦ a
   have : Tendsto (fun σ' : ℝ ↦ 1 - σ') (𝓝[>] 1) (𝓝 0) :=
     tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
   simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
 · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
     (limFLA2 x C) ?_
   · apply Eventually.of_forall ; intro σ'
     apply Continuous.aestronglyMeasurable
     have := conFI ψ
     continuity
   · apply eventually_of_mem (U := Ioo 1 2)
     · apply Ioo_mem_nhdsGT_of_mem ; simp
     · intro σ' ⟨h1, h2⟩
       rw [ae_restrict_iff' measurableSet_Ici]
       apply Eventually.of_forall
       intro t (ht : - Real.log x ≤ t)
       rw [norm_mul]
       have hdom_nonneg : 0 ≤ max |x| 1 := by
         exact (abs_nonneg x).trans (le_max_left _ _)
       refine mul_le_mul ?_ (hC _) (norm_nonneg _) hdom_nonneg
       simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, norm_exp,
         neg_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, sub_self, mul_zero,
         sub_zero]
       have : -Real.log x * (σ' - 1) ≤ t * (σ' - 1) := mul_le_mul_of_nonneg_right ht (by linarith)
       have : -(t * (σ' - 1)) ≤ Real.log x * (σ' - 1) := by simpa using neg_le_neg this
       have := Real.exp_monotone this
       apply this.trans
       have l1 : σ' - 1 ≤ 1 := by linarith
       have : 0 ≤ Real.log x := Real.log_nonneg hx
       have := mul_le_mul_of_nonneg_left l1 this
       refine (Real.exp_monotone this).trans ?_
       have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
       calc
         Real.exp (Real.log x * 1) = |x| := by
           simpa [mul_one, hxabs] using (Real.exp_log (zero_lt_one.trans_le hx))
         _ ≤ max |x| 1 := le_max_left _ _
   · apply Eventually.of_forall
     intro x
     suffices h : Tendsto (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) (𝓝[>] 1) (𝓝 1) by
       simpa using h.mul_const _
     apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
     suffices h : Continuous (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) by simpa using h.tendsto 1
     continuity
theorem limFL3 (hG : ContinuousOn G {s | 1 ≤ s.re}) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
   Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I)) (𝓝[>] 1)
     (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I))) := by
 by_cases hh : tsupport ψ = ∅
 · simp [tsupport_eq_empty_iff.mp hh]
 obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh
 let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
 have l1 : IsCompact S := by
   refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
   · exact isClosed_Icc.reProdIm (isClosed_tsupport ψ)
   · exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
 have l2 : S ⊆ {s : ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
 have l3 : ContinuousOn (‖G ·‖) S := (hG.mono l2).norm
 have l4 : S.Nonempty := ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩
 obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn l4 l3
 let MG := ‖G z‖
 let bound (a : ℝ) : ℝ := MG * ‖ψ a‖
 apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
 · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp)) ; intro u hu
   apply Continuous.aestronglyMeasurable
   apply Continuous.mul
   · exact (hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous
   · apply Continuous.const_cpow (by fun_prop) ; simp ; linarith
 · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
   intro u hu
   apply Eventually.of_forall ; intro v
   by_cases h : v ∈ tsupport ψ
   · have r1 : u + v * I ∈ S := by simp [S, mem_reProdIm, hu.1, hu.2, h]
     have r2 := isMaxOn_iff.mp hmax _ r1
     have r4 : (x : ℂ) ≠ 0 := by simp ; linarith
     have r5 : arg x = 0 := by simp [arg_eq_zero_iff] ; linarith
     have r3 : ‖(x : ℂ) ^ (v * I)‖ = 1 := by simp [norm_cpow_of_ne_zero r4, r5]
     simp_rw [norm_mul, r3, mul_one]
     exact mul_le_mul_of_nonneg_right r2 (norm_nonneg _)
   · have : v ∉ Function.support ψ := fun a ↦ h (subset_tsupport ψ a)
     simp at this ; simp [this, bound]
 · suffices h : Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
   have := ψ.h1.continuous ; fun_prop
 · apply Eventually.of_forall ; intro t
   apply Tendsto.mul_const
   apply Tendsto.mul_const
   refine (hG (1 + t * I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
   · exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
   · exact eventually_nhdsWithin_of_forall (fun x (hx : 1 < x) => by simp [hx.le])
lemma limF (hcheby : cheby f)
   (hG : ContinuousOn G {s | 1 ≤ s.re})
   (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
   (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
   ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
     A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
     ∫ (t : ℝ), (G (1 + t * I)) * (ψ t) * x ^ (t * I) := by
 have l1 := limFL hcheby ψ (by linarith)
 have l2 := limFL2 A ψ hx
 have l3 := limFL3 hG ψ hx
 apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
 simpa [eventuallyEq_nhdsWithin_iff] using! Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)
lemma limiting_cor_aux {f : ℝ → ℂ} : Tendsto (fun x : ℝ ↦ ∫ t, f t * x ^ (t * I)) atTop (𝓝 0) := by
 have l1 : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x ^ (t * I) = exp (log x * t * I) := by
   filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx' t
   rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf
 have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
   filter_upwards [l1] with x hx
   refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))
 simp_rw [tendsto_congr' l2]
 convert_to Tendsto (fun x => 𝓕 f (-Real.log x / (2 * π))) atTop (𝓝 0)
 · ext x
   rw [Real.fourier_real_eq]
   congr 1
   ext t
   rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
   rw [mul_comm (f t)]
   congr 1
   push_cast
   field_simp
 refine (Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
 exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)
lemma limC (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
   (hG : ContinuousOn G {s | 1 ≤ s.re})
   (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
   Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
     A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by
 apply limiting_cor_aux.congr'
 filter_upwards [eventually_ge_atTop 1] with x hx using
   limF hcheby hG hG' hf ψ hx |>.symm
lemma smoU (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
   (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
     Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 := by
 obtain ⟨ψ, l1, l2, l3, l4, -⟩ := smoUSI h1 h3
 refine ⟨ψ, l1, l2, l3, l4⟩
noncomputable def exiT : trunc := by
 choose ψ h1 h2 h3 h4 using smoU (-2) (-1) (1) (2) (by linarith) (by linarith)
 exact ⟨⟨ψ, h1.of_le (by norm_cast), h2⟩, h3, h4⟩
noncomputable def pp (a x : ℝ) : ℝ := a ^ 2 * (x + 1) ^ 2 + (1 - a) * (1 + a)
lemma pp_pos {a : ℝ} (ha : a ∈ Ioo (-1) 1) (x : ℝ) : 0 < pp a x := by
 simp only [pp]
 have : 0 < 1 - a := by linarith [ha.2]
 have : 0 < 1 + a := by linarith [ha.1]
 positivity
noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹
noncomputable def hh' (a t : ℝ) : ℝ := - pp a (log t) * hh a t ^ 2
lemma hh_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hh a t := by dsimp only [hh] ; positivity
lemma hh_deriv (a : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (hh a) (hh' a t) t := by
 have e1 : t * (1 + (a * log t) ^ 2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
 have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := Real.hasDerivAt_log ht
 have l4 : HasDerivAt (fun t : ℝ => a * log t) (a * t⁻¹) t := l5.const_mul _
 have l3 : HasDerivAt (fun t : ℝ => (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t := by
   convert! l4.pow 2 using 1 ; ring
 have l2 : HasDerivAt (fun t : ℝ => 1 + (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t :=
   l3.const_add _
 have l1 : HasDerivAt (fun t : ℝ => t * (1 + (a * log t) ^ 2))
     (1 + 2 * a ^ 2 * log t + a ^ 2 * log t ^ 2) t := by
   convert! (hasDerivAt_id' t).mul l2 using 1; field_simp; ring
 convert! l1.inv e1 using 1; simp only [hh', pp, hh]; field_simp; ring
lemma hhC (a : ℝ) : ContinuousOn (hh a) (Ioi 0) :=
 fun t (ht : 0 < t) => (hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt
lemma hh'N {a x : ℝ} (ha : a ∈ Ioo (-1) 1) : hh' a x ≤ 0 := by
 have := pp_pos ha (log x)
 simp only [hh', neg_mul, Left.neg_nonpos_iff, ge_iff_le]
 positivity
lemma hhA {a : ℝ} (ha : a ∈ Ioo (-1) 1) : AntitoneOn (hh a) (Ioi 0) := by
 have l1 x (hx : x ∈ interior (Ioi 0)) :
     HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x := by
   have : x ≠ 0 := by contrapose! hx ; simp [hx]
   exact (hh_deriv a this).hasDerivWithinAt
 apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hhC _) l1
   (fun x _ => hh'N ha)
noncomputable def gg (x i : ℝ) : ℝ := 1 / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹
lemma gg_of_hh {x : ℝ} (hx : x ≠ 0) (i : ℝ) : gg x i = x⁻¹ * hh (1 / (2 * π)) (i / x) := by
 simp only [gg, hh]
 field_simp
lemma gg_le_one (i : ℕ) : gg x i ≤ 1 := by
 by_cases hi : i = 0 <;> simp only [gg, hi, CharP.cast_eq_zero, div_zero, one_div, mul_inv_rev,
   zero_div, Real.log_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
   add_zero, inv_one, mul_one, zero_le_one]
 have l1 : 1 ≤ (i : ℝ) := by simp ; omega
 have l2 : 1 ≤ 1 + (π⁻¹ * 2⁻¹ * Real.log (↑i / x)) ^ 2 := by
   simp only [le_add_iff_nonneg_right] ; positivity
 rw [← mul_inv] ; apply inv_le_one_of_one_le₀ ; simpa using mul_le_mul l1 l2 zero_le_one (by simp)
lemma onDTPMI : 1 / (2 * π) ∈ Ioo (-1) 1 := by
 constructor
 · trans 0
   · linarith
   · positivity
 · rw [div_lt_iff₀ (by positivity)]
   convert_to! 1 * 1 < 2 * π
   · simp
   · simp
   apply mul_lt_mul one_lt_two ?_ zero_lt_one zero_le_two
   trans 2
   · exact one_le_two
   · exact two_le_pi
lemma canA {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
   (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
   ∑ i ∈ Finset.range n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
     - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
   ((n - 1 - 1) • (C * g 0) - ∑ x ∈ Finset.range (n - 1 - 1), C * g (x + 1))) := by
 have l1 (n : ℕ) :
     (g n - g (n + 1)) * ∑ i ∈ Finset.range (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
   apply mul_le_mul le_rfl (by simpa using! hf' (n + 1)) (Finset.sum_nonneg' hf) ?_
   simp only [sub_nonneg] ; apply hg' ; simp
 have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
 have l3 (n : ℕ) : 0 ≤ cumsum f n := Finset.sum_nonneg' hf
 convert_to ∑ i ∈ Finset.range n, (g i) • (f i) ≤ _
 · simp [mul_comm]
 rw [Finset.sum_range_by_parts, sub_eq_add_neg, ← Finset.sum_neg_distrib]
 simp_rw [← neg_smul, neg_sub, smul_eq_mul]
 apply _root_.add_le_add
 · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
 · apply Finset.sum_le_sum (fun n _ => l1 n) |>.trans
   convert_to! ∑ i ∈ Finset.range (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) ≤ _
   · congr ; ext i ; simp ; ring
   rw [Finset.sum_range_by_parts]
   simp_rw [Finset.sum_range_sub', l2, smul_sub, smul_eq_mul, Finset.sum_sub_distrib,
     Finset.sum_const, Finset.card_range]
   apply le_of_eq ; ring_nf
lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
   ∑ i ∈ Finset.range n, a (i + 1) = (∑ i ∈ Finset.range (n + 1), a i) - a 0 := by
 have := Finset.sum_range_sub a n
 rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at this
 rw [Finset.sum_range_succ, this] ; ring
lemma canA2 {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
   (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
   ∑ i ∈ Finset.range n, f i * g i ≤
       C * n * g (n - 1)
     + C * cumsum g (n - 1 - 1 + 1)
     - C * (↑(n - 1 - 1) + 1) * g (n - 1)
     := by
 have := canA hf hg hf' hg' n
 simp only [nsmul_eq_mul, ← Finset.mul_sum, sum_range_succ] at this
 convert this using 1 ; unfold cumsum ; ring
lemma canM {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
   (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
   cumsum (f * g) n ≤ C * cumsum g n := by
 match n with
 | 0 => simp [cumsum]
 | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, Finset.range_one,
   Finset.sum_singleton, hf0, Nat.cast_one, mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
   ge_iff_le] at hf' hg ⊢ ; positivity
 | n + 2 => convert! canA2 hf hg hf' hg' (n + 2) using 1 ; simp [cumsum_succ] ; ring
theorem sumLI {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
   (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
   (∑ i ∈ Finset.range n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by
 cases n with simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero,
     lt_self_iff_false, not_false_eq_true,
   Ioc_eq_empty, Finset.range_zero, Nat.cast_add, Nat.cast_one, Finset.sum_empty,
   intervalIntegral.integral_same, le_refl] at hf ⊢
 | succ n =>
 have : Finset.range (n + 1) = {0} ∪ Finset.Ico 1 (n + 1) := by
   ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
 simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
   lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
   Finset.sum_insert, CharP.cast_eq_zero, zero_add, ge_iff_le]
 have l4 : IntervalIntegrable f volume x₀ (x₀ + 1) := by
   apply IntegrableOn.intervalIntegrable
   simp only [le_add_iff_nonneg_right, zero_le_one, uIcc_of_le]
   apply hfi.mono_set
   apply Icc_subset_Icc le_rfl
   simp
 have l5 x (hx : x ∈ Ioc x₀ (x₀ + 1)) : (fun x ↦ f (x₀ + 1)) x ≤ f x := by
   rcases hx with ⟨hx1, hx2⟩
   refine hf ⟨hx1, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
 have l6 : ∫ x in x₀..x₀ + 1, f (x₀ + 1) = f (x₀ + 1) := by simp
 have l1 : f (x₀ + 1) ≤ ∫ x in x₀..x₀ + 1, f x := by
   rw [← l6] ; apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
   apply eventually_of_mem _ l5
   have : (Ioc x₀ (x₀ + 1))ᶜ ∩ Icc x₀ (x₀ + 1) = {x₀} := by simp [← sdiff_eq_compl_inter]
   rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioc.compl, this]
   simp
 have l2 : AntitoneOn (fun x ↦ f (x₀ + x)) (Icc 1 ↑(n + 1)) := by
   intro u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ; push_cast at hv2
   refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith
 have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n + 1) (fun x => f (x₀ + x)) (by simp)
   (by simpa using l2)
 simp only [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_comp_add_left] at l3
 convert! _root_.add_le_add l1 l3
 have := @intervalIntegral.integral_comp_mul_add ℝ _ _ 1 (n + 1) 1 f one_ne_zero x₀
 rw [intervalIntegral.integral_add_adjacent_intervals]
 · exact l4
 · apply IntegrableOn.intervalIntegrable
   simp only [add_le_add_iff_left, le_add_iff_nonneg_left, Nat.cast_nonneg, uIcc_of_le]
   apply hfi.mono_set
   apply Icc_subset_Icc
   · linarith
   · simp
lemma hhIA (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
   (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
   (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by
 rw [integrableOn_Ici_iff_integrableOn_Ioi]
 simp only [hh]
 let g (x : ℝ) := (a * c / b) * Real.arctan (b * log (x / c))
 let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
 let g' (x : ℝ) := a * (x / c * (1 + (b * Real.log (x / c)) ^ 2))⁻¹
 have l3 (x) (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x := by apply Real.hasDerivAt_log (by linarith)
 have l4 (x) : HasDerivAt (fun t => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
 have l2 (x) (hx : 0 < x) : HasDerivAt (fun t => log (t / c)) x⁻¹ x := by
   have := @HasDerivAt.comp _ _ _ _ _ _ (fun t => t / c) _ _ _  (l3 (x / c) (by positivity)) (l4 x)
   convert! this using 1 ; field_simp
 have l5 (x) (hx : 0 < x) := (l2 x hx).const_mul b
 have l1 (x) (hx : 0 < x) := (l5 x hx).arctan
 have l6 (x) (hx : 0 < x) : HasDerivAt g (g' x) x := by
   convert! (l1 x hx).const_mul (a * c / b) using 1
   simp only [g']
   field_simp
 have key (x) (hx : 0 < x) : HasDerivAt g₀ (g' x) x := by
   apply (l6 x hx).congr_of_eventuallyEq
   apply eventually_of_mem <| Ioi_mem_nhds hx
   intro y (hy : 0 < y)
   simp [g₀, hy.ne.symm]
 have k1 : Tendsto g₀ atTop (𝓝 ((a * c / b) * (π / 2))) := by
   have : g =ᶠ[atTop] g₀ := by
     apply eventually_of_mem (Ioi_mem_atTop 0)
     intro y (hy : 0 < y)
     simp [g₀, hy.ne.symm]
   apply Tendsto.congr' this
   apply Tendsto.const_mul
   apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
   apply Tendsto.const_mul_atTop hb
   apply tendsto_log_atTop.comp
   apply Tendsto.atTop_div_const hc
   apply tendsto_id
 have k2 : Tendsto g₀ (𝓝[>] 0) (𝓝 (g₀ 0)) := by
   have : g =ᶠ[𝓝[>] 0] g₀ := by
     apply eventually_of_mem self_mem_nhdsWithin
     intro x (hx : 0 < x) ; simp [g₀, hx.ne.symm]
   simp only [g₀]
   apply Tendsto.congr' this
   apply Tendsto.const_mul
   apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
   apply Tendsto.const_mul_atBot hb
   apply tendsto_log_nhdsGT_zero.comp
   rw [Metric.tendsto_nhdsWithin_nhdsWithin]
   intro ε hε
   refine ⟨c * ε, by positivity, fun x hx1 hx2 => ⟨?_, ?_⟩⟩
   · simp only [mem_Ioi] at hx1 ⊢ ; positivity
   · simp only [dist_zero_right, norm_eq_abs, norm_div, abs_eq_self.mpr hc.le] at hx2 ⊢
     rwa [div_lt_iff₀ hc, mul_comm]
 have k3 : ContinuousWithinAt g₀ (Ici 0) 0 := by
   rw [Metric.continuousWithinAt_iff]
   rw [Metric.tendsto_nhdsWithin_nhds] at k2
   peel k2 with ε hε δ hδ x h
   intro (hx : 0 ≤ x)
   have := le_iff_lt_or_eq.mp hx
   cases this with
   | inl hx => exact h hx
   | inr hx => simp [g₀, hx.symm, hε]
 have k4 : ∀ x ∈ Ioi 0, 0 ≤ g' x := by
   intro x (hx : 0 < x) ; simp only [mul_inv_rev, inv_div, g'] ; positivity
 constructor
 · convert_to IntegrableOn g' _
   exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
 · have := integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
   simp only [mul_inv_rev, inv_div, mul_neg, ↓reduceIte, sub_neg_eq_add, g', g₀] at this ⊢
   convert this using 1 ; field_simp ; ring
lemma hhI (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
   IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0) :=
 hhIA ha hb hc |>.1
lemma hhI2 (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
   ∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π :=
 hhIA ha hb hc |>.2
lemma hhI3 : ∫ t in Ioi 0, hh (1 / (2 * π)) t = 2 * π ^ 2 := by
 have := hhI2 (a := 1) (b := 1 / (2 * π)) (c := 1)
   (by positivity) (by positivity) (by positivity)
 convert this using 1 <;> simp ; ring
lemma bouSL {C : ℝ} (hf0 : f 0 = 0) (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
   ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
     C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by
 let ggg (i : ℕ) : ℝ := if i = 0 then 1 else gg x i
 have l0 : x ≠ 0 := by linarith
 have l1 i : 0 ≤ ggg i := by by_cases hi : i = 0 <;> simp only [gg, one_div, mul_inv_rev, hi,
   ↓reduceIte, zero_le_one, ggg] ; positivity
 have l2 : Antitone ggg := by
   intro i j hij ; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, hi,
     le_refl, ggg]
   · exact gg_le_one _
   · omega
   · simp only [gg_of_hh l0]
     gcongr
     apply hhA onDTPMI
     · simp only [mem_Ioi] ; positivity
     · simp only [mem_Ioi] ; positivity
     · gcongr
 have l3 : 0 ≤ C := by simpa [cumsum, hf0] using hf 1
 have l4 : 0 ≤ ∫ (t : ℝ) in Ioi 0, hh (π⁻¹ * 2⁻¹) t :=
   setIntegral_nonneg measurableSet_Ioi (fun x hx => hh_nonneg _ (LT.lt.le hx))
 have l5 {n : ℕ} : AntitoneOn (fun t ↦ x⁻¹ * hh (1 / (2 * π)) (t / x)) (Ioc 0 n) := by
   intro u ⟨hu1, _⟩ v ⟨hv1, _⟩ huv
   simp only
   apply mul_le_mul le_rfl ?_ (hh_nonneg _ (by positivity)) (by positivity)
   apply hhA onDTPMI (by simp only [mem_Ioi] ; positivity)
     (by simp only [mem_Ioi] ; positivity)
   apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv
 have l6 {n : ℕ} : IntegrableOn (fun t ↦ x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (Icc 0 n) volume := by
   apply IntegrableOn.mono_set
     (hhI (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self
 apply Real.tsum_le_of_sum_range_le (fun n => by positivity) ; intro n
 convert_to! ∑ i ∈ Finset.range n, ‖f i‖ * ggg i ≤ _
 · congr ; ext i
   by_cases hi : i = 0
   · simp [hi, hf0]
   · simp only [gg, hi, ↓reduceIte, ggg]
     field_simp
 apply canM (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n |>.trans
 gcongr ; simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]
 by_cases hn : n = 0
 · simp only [hn, Finset.range_zero, Finset.sum_empty] ; positivity
 replace hn : 0 < n := by omega
 have : Finset.range n = {0} ∪ Finset.Ico 1 n := by
   ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
 simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
   false_and, not_false_eq_true, Finset.sum_insert, ↓reduceIte, add_le_add_iff_left, ge_iff_le]
 convert_to! ∑ x_1 ∈ Finset.Ico 1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) ≤ _
 · apply Finset.sum_congr rfl (fun i hi => ?_)
   simp at hi
   have : i ≠ 0 := by omega
   simp [this]
 simp_rw [Finset.sum_Ico_eq_sum_range, add_comm 1]
 have := @sumLI 0 (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (n - 1)
   (by simpa using l5) (by simpa using l6)
 simp only [zero_add] at this
 apply this.trans
 rw [@intervalIntegral.integral_comp_div ℝ _ _ 0 ↑(n - 1) x (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t)) l0]
 simp only [zero_div, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc,
   mul_inv_cancel₀ l0, one_mul]
 have : (0 : ℝ) ≤ ↑(n - 1) / x := by positivity
 rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
 simp only [this, ↓reduceIte, uIoc_of_le, smul_eq_mul, one_mul, ge_iff_le]
 apply integral_mono_measure
 · apply Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
 · apply eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
   intro x (hx : 0 < x)
   apply hh_nonneg _ hx.le
 · have := (@hhI 1 (1 / (2 * π)) 1 (by positivity) (by positivity) (by positivity))
   simpa using! this.mono_set Ioi_subset_Ici_self
lemma bouSL2 {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
   ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
     C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by
 let f0 i := if i = 0 then 0 else f i
 have l1 : chebyWith C f0 := by
   intro n ; refine Finset.sum_le_sum (fun i _ => ?_) |>.trans (hf n)
   by_cases hi : i = 0 <;> simp [hi, f0]
 have l2 i : ‖f i‖ / i = ‖f0 i‖ / i := by by_cases hi : i = 0 <;> simp [hi, f0]
 simp_rw [l2] ; apply bouSL rfl l1 hx
lemma bouSL3 {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
   ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤ C * (1 + 2 * π ^ 2) := by
 simpa only [hhI3] using bouSL2 hf hx
variable (f x) in
lemma sumFA (ψ : W21) (i : ℕ) :
   ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖ ≤
     W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
 convert! mul_le_mul_of_nonneg_left (decBK ψ (1 / (2 * π) * log (i / x)))
   (norm_nonneg (f i / i)) using 1
 · simp
 · change _ = _ * (W21.norm ψ * _)
   simp only [W21.norm, mul_inv_rev, one_div, Complex.norm_div, RCLike.norm_natCast]
   ring
lemma sumF (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
   Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
 have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
   simpa using limFLA hcheby hx 1 (zero_le_one' ℝ)
 have l6 := sumFA x f ψ
 exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
   (by simpa using l5.const_smul (W21.norm ψ))
lemma bound_I1 (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
   ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
   W21.norm ψ • ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ := by
 have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
   simpa using limFLA hcheby hx 1 (zero_le_one' ℝ)
 have l6 := sumFA x f ψ
 have l1 : Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
   exact sumF x hx ψ hcheby
 apply (norm_tsum_le_tsum_norm l1).trans
 simpa only [← Summable.tsum_const_smul _ l5] using!
   Summable.tsum_mono l1 (by simpa using l5.const_smul (W21.norm ψ)) l6
lemma bound_I1' {C : ℝ} (x : ℝ) (hx : 1 ≤ x) (ψ : W21) (hcheby : chebyWith C f) :
   ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
     W21.norm ψ * C * (1 + 2 * π ^ 2) := by
 apply bound_I1 x (by linarith) ψ ⟨_, hcheby⟩ |>.trans
 rw [smul_eq_mul, mul_assoc]
 apply mul_le_mul le_rfl (bouSL3 hcheby hx) ?_ W21.norm_nonneg
 apply tsum_nonneg (fun i => by positivity)
lemma bound_I2 (x : ℝ) (ψ : W21) :
   ‖∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤ W21.norm ψ * (2 * π ^ 2) := by
 have key a : ‖𝓕 (ψ : ℝ → ℂ) (a / (2 * π))‖ ≤ W21.norm ψ * (1 + (a / (2 * π)) ^ 2)⁻¹ :=
   decBK ψ _
 have twopi : 0 ≤ 2 * π := by simp [pi_nonneg]
 have l3 : Integrable (fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹) :=
   integrable_inv_one_add_sq.comp_div (by norm_num [pi_ne_zero])
 have l2 : IntegrableOn (fun i ↦ W21.norm ψ * (1 + (i / (2 * π)) ^ 2)⁻¹) (Ici (-Real.log x)) := by
   exact (l3.const_mul _).integrableOn
 have l1 : IntegrableOn (fun i ↦ ‖𝓕 (ψ : ℝ → ℂ) (i / (2 * π))‖) (Ici (-Real.log x)) := by
   refine ((l3.const_mul (W21.norm ψ)).mono' ?_ ?_).integrableOn
   · exact ((conFI ψ).comp (continuous_id.div_const _)).norm.aestronglyMeasurable
   · simp only [norm_norm, key] ; simp
 have l5 : 0 ≤ᵐ[volume] fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹ := by
   apply Eventually.of_forall ; intro x ; positivity
 refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
 rw [integral_const_mul] ; gcongr
 · apply W21.norm_nonneg
 refine (setIntegral_le_integral l3 l5).trans ?_
 rw [Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) (2 * π)]
 simp [abs_eq_self.mpr twopi] ; ring_nf ; rfl
lemma bouM {C : ℝ} (A : ℂ) (x : ℝ) (hx : 1 ≤ x) (ψ : W21)
   (hcheby : chebyWith C f) :
   ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
     A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤
     W21.norm ψ * (C * (1 + 2 * π ^ 2) + ‖A‖ * (2 * π ^ 2)) := by
 have l1 := bound_I1' x hx ψ hcheby
 have l2 := mul_le_mul (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
 apply norm_sub_le _ _ |>.trans ; rw [norm_mul]
 convert _root_.add_le_add l1 l2 using 1 ; ring
lemma limiting_cor_W21 (ψ : W21) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
   (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
   (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
   Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
     A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by
 let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑n / x))
 let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
 let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ) atTop (𝓝 0)
 obtain g := exiT
 let Ψ R := g.scale R * ψ
 have key R : Tendsto (fun x ↦ S x (Ψ R)) atTop (𝓝 0) := limC (Ψ R) hf hcheby hG hG'
 obtain ⟨C, hcheby⟩ := hcheby
 have hC : 0 ≤ C := by
   have : ‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
   have : 0 ≤ ‖f 0‖ := by positivity
   linarith
 have key2 : Tendsto (fun R ↦ W21.norm (ψ - Ψ R)) atTop (𝓝 0) := W21_approximation ψ g
 simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
 let M := C * (1 + 2 * π ^ 2) + ‖(A : ℂ)‖ * (2 * π ^ 2)
 obtain ⟨R, hRψ⟩ := (key2 ((ε / 2) / (1 + M)) (by positivity)).exists
 simp only [dist_zero_right, Real.norm_eq_abs, abs_eq_self.mpr W21.norm_nonneg] at hRψ key
 filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key
 have key3 : ‖S x (ψ - Ψ R)‖ < ε / 2 := by
   have : ‖S x _‖ ≤ _ * M := @bouM f C A x hx (ψ - Ψ R) hcheby
   apply this.trans_lt
   apply (mul_le_mul (d := 1 + M) le_rfl (by simp) (by positivity) W21.norm_nonneg).trans_lt
   have : 0 < 1 + M := by positivity
   convert! (mul_lt_mul_iff_left₀ this).mpr hRψ using 1 ; field_simp
 have S1_sub_1 x : 𝓕 (⇑ψ - ⇑(Ψ R)) x = 𝓕 (ψ : ℝ → ℂ) x - 𝓕 ⇑(Ψ R) x := by
   have l1 : AEStronglyMeasurable (fun x_1 : ℝ ↦ cexp (-(2 * ↑π * (↑x_1 * ↑x) * I))) volume := by
     refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
     apply continuous_const.mul <| conDOR.continuous.mul continuous_const
   simp only [Real.fourier_eq', neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
     ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
   apply integral_sub
   · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [Complex.norm_exp]
   · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
     simp [Complex.norm_exp]
 have S1_sub : S1 x (ψ - Ψ R) = S1 x ψ - S1 x (Ψ R) := by
   simp only [one_div, mul_inv_rev, S1_sub_1, mul_sub, S1] ; apply Summable.tsum_sub
   · have := sumF x (by positivity) ψ ⟨_, hcheby⟩
     rw [summable_norm_iff] at this
     simpa using this
   · have := sumF x (by positivity) (Ψ R) ⟨_, hcheby⟩
     rw [summable_norm_iff] at this
     simpa using! this
 have S2_sub : S2 x (ψ - Ψ R) = S2 x ψ - S2 x (Ψ R) := by
   simp only [S1_sub_1, S2] ; rw [integral_sub]
   · ring
   · exact ψ.integrable_fourier (by positivity) |>.restrict
   · exact (Ψ R : W21).integrable_fourier (by positivity) |>.restrict
 have S_sub : S x (ψ - Ψ R) = S x ψ - S x (Ψ R) := by simp [S, S1_sub, S2_sub] ; ring
 simpa [S_sub, Ψ] using norm_add_le _ _ |>.trans_lt (_root_.add_lt_add key3 key)
lemma limCS (ψ : 𝓢(ℝ, ℂ)) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
   (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
   (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
   Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
     A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) :=
 limiting_cor_W21 ψ hf hcheby hG hG'
lemma fouSOS (f : 𝓢(ℝ, ℂ)) : ∃ g : 𝓢(ℝ, ℂ), 𝓕 g = f := by
 refine ⟨𝓕⁻ f, ?_⟩
 exact FourierTransform.fourier_fourierInv_eq f
noncomputable def toS (f : ℝ → ℂ) (h1 : ContDiff ℝ ∞ f)
   (h2 : HasCompactSupport f) : 𝓢(ℝ, ℂ) where
 toFun := f
 smooth' := h1
 decay' k n := by
   have l1 : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
     have : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h1.iteratedFDeriv_right (mod_cast le_top)
     exact Continuous.mul (by continuity) this.continuous.norm
   have l2 : HasCompactSupport (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
     (h2.iteratedFDeriv _).norm.mul_left
   simpa using l1.bounded_above_of_compact_support l2
@[simp] lemma toSA (f : ℝ → ℂ) {h1 h2 x} : SchwartzMap.mk f h1 h2 x = f x := rfl
lemma comES {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
   ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
 notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))
lemma comES2 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
   ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
 Real.tendsto_exp_atBot <| comES hplus
lemma comES3 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
   ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
 simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
   cocompact_eq_atBot_atTop] at hsupp
 exact Real.tendsto_exp_atTop hsupp.2
theorem comES4 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
   (hplus : closure (Function.support Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
 simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
   cocompact_eq_atBot_atTop]
 exact ⟨comES2 hplus, comES3 hsupp⟩
lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
   (hplus : closure (Function.support Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
   ∫ (u : ℝ) in Ioi (-Real.log x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by
 have l1 : ContinuousOn rexp (Ici (-Real.log x)) := by fun_prop
 have l2 : Tendsto rexp atTop atTop := Real.tendsto_exp_atTop
 have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
   (Real.hasDerivAt_exp t).hasDerivWithinAt
 have l4 : ContinuousOn Ψ (rexp '' Ioi (-Real.log x)) := by fun_prop
 have l5 : IntegrableOn Ψ (rexp '' Ici (-Real.log x)) volume :=
   (l0.integrable_of_hasCompactSupport hsupp).integrableOn
 have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-Real.log x)) volume := by
   refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
   change HasCompactSupport (rexp • (Ψ ∘ rexp))
   exact (comES4 hsupp hplus).smul_left
 have := MeasureTheory.integral_deriv_smul_comp_Ioi l1 l2 l3 l4 l5 l6
 simpa [Real.exp_neg, Real.exp_log hx] using this
theorem wieISS (h1 : Integrable Ψ)
   (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
   Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
     atTop (𝓝 0) := by
 obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comES hplus
 apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε
 have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
 have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
 simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
 simp only [mul_eq_zero, ofReal_eq_zero]
 right
 apply MeasureTheory.integral_eq_zero_of_ae
 apply Eventually.of_forall
 intro t
 simp only [Pi.zero_apply]
 have hε' : 0 < ε⁻¹ := by positivity
 have hx : 0 < x := by linarith
 have hx' : 0 < x⁻¹ := by positivity
 have hεx : x⁻¹ < ε := (inv_lt_comm₀ hε hx).mp hxε
 have l3 : Ioi 0 = Ioc 0 x⁻¹ ∪ Ioi x⁻¹ := by
   ext t ; simp only [mem_Ioi, mem_union, mem_Ioc] ; constructor <;> intro h
   · simp [h, le_or_gt]
   · cases h with
     | inl h => exact h.1
     | inr h => exact hx'.trans h
 have l4 : Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹) := by simp
 have l5 := Set.indicator_union_of_disjoint l4 Ψ
 rw [l3, l5]
 simp only
 rw [add_comm, sub_add_cancel_left]
 by_cases ht : t ∈ Ioc 0 x⁻¹
 · simp only [ht, indicator_of_mem, neg_eq_zero]
   apply hh ; simp only [mem_Ioc, dist_zero_right, norm_eq_abs] at ht ⊢
   apply hεx.trans_le'
   rw [abs_le] ; constructor <;> linarith
 simp [ht]
lemma wieIS (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
   (hG : ContinuousOn G {s | 1 ≤ s.re})
   (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
   (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
   (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
   Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x - A * ∫ y in Set.Ioi 0, Ψ y)
     atTop (𝓝 0) := by
 let h (x : ℝ) : ℂ := rexp (2 * π * x) * Ψ (exp (2 * π * x))
 have h1 : ContDiff ℝ ∞ h := by
   have : ContDiff ℝ ∞ (fun x : ℝ => (rexp (2 * π * x))) := (contDiff_const.mul contDiff_id).exp
   exact (conDOR.comp this).mul (hsmooth.comp this)
 have h2 : HasCompactSupport h := by
   have : 2 * π ≠ 0 := by simp [pi_ne_zero]
   simpa using! (comES4 hsupp hplus).comp_smul this |>.mul_left
 obtain ⟨g, hg⟩ := fouSOS (toS h h1 h2)
 have l1 {y} (hy : 0 < y) : y * Ψ y = 𝓕 g (1 / (2 * π) * Real.log y) := by
   simp only [one_div, mul_inv_rev, hg, toS, ofReal_exp, ofReal_mul, ofReal_ofNat,
     toSA, ofReal_inv, h]
   field_simp
   norm_cast
   rw [Real.exp_log hy]
 have key := limCS g hf hcheby hG hG'
 have l2 : ∀ᶠ x in atTop, ∑' (n : ℕ), f n / ↑n * 𝓕 g (1 / (2 * π) * Real.log (↑n / x)) =
     ∑' (n : ℕ), f n * Ψ (↑n / x) / x := by
   filter_upwards [eventually_gt_atTop 0] with x hx
   congr ; ext n
   by_cases hn : n = 0
   · simp [hn, (comES hplus).self_of_nhds]
   rw [← l1 (by positivity)]
   have : (n : ℂ) ≠ 0 := by simpa using hn
   have : (x : ℂ) ≠ 0 := by simpa using hx.ne.symm
   simp only [ofReal_div, ofReal_natCast]
   field_simp
 have l3 : ∀ᶠ x in atTop, ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 g (u / (2 * π)) =
     ↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y := by
   filter_upwards [eventually_gt_atTop 0] with x hx
   congr 1
   simp only [hg, toS, ofReal_exp, ofReal_mul, ofReal_ofNat, toSA,
     ofReal_div, h]
   norm_cast ; field_simp; norm_cast
   rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
   exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx
 have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
     atTop (𝓝 0) := by
   exact wieISS (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus
 simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4
lemma wieIS2 (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
   (hG : ContinuousOn G {s | 1 ≤ s.re})
   (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
   (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
   (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
   Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
 tendsto_sub_nhds_zero_iff.mp <| wieIS hf hcheby hG hG' hsmooth hsupp hplus
local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩
theorem setIOR {f : ℝ → ℝ} {s : Set ℝ} : ∫ x in s, (f x : ℂ) = ∫ x in s, f x :=
 integral_ofReal
lemma wieISR {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
   (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
   (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
   (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
   (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
   (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
   Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by
 let Ψ' := ofReal ∘ Ψ
 have l1 : ContDiff ℝ ∞ Ψ' := conDOR.comp hsmooth
 have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
 have l3 : closure (Function.support Ψ') ⊆ Ioi 0 := by rwa [Function.support_comp_eq] ; simp
 have key := (continuous_re.tendsto _).comp
   (@wieIS2 A Ψ G f hf hcheby hG hG' l1 l2 l3)
 rw [setIOR] at key ; simp at key ; norm_cast at key
lemma intAI (ha : 0 < a) (hab : a < b) :
   ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
     closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
       ψ ≤ indicator (Ico a b) 1 ∧ b - a - ε ≤ ∫ y in Ioi 0, ψ y := by
 have l1 : Iio ((b - a) / 3) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds <| by
   rw [← sub_pos] at hab
   positivity
 filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < (b - a) / 3)
 have l2 : a < a + ε / 2 := by simp [hε]
 have l3 : b - ε / 2 < b := by simp [hε]
 obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smoUSI l2 l3
 refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
 · simp [h5, hab.ne, Icc_subset_Ioi_iff hab.le, ha]
 · exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
 · have l4 : 0 ≤ b - a - ε := by linarith
   have l5 : Icc (a + ε / 2) (b - ε / 2) ⊆ Ioi 0 := by
     intro t ht
     simp only [mem_Icc, mem_Ioi] at ht ⊢
     exact ha.trans <| l2.trans_le <| ht.1
   have l6 : Icc (a + ε / 2) (b - ε / 2) ∩ Ioi 0 = Icc (a + ε / 2) (b - ε / 2) :=
     inter_eq_left.mpr l5
   have l7 : ∫ y in Ioi 0, indicator (Icc (a + ε / 2) (b - ε / 2)) 1 y = b - a - ε := by
     simp only [measurableSet_Icc, integral_indicator_one, measureReal_restrict_apply, l6,
       volume_real_Icc]
     convert max_eq_left l4 using 1 ; ring_nf
   have l8 : IntegrableOn ψ (Ioi 0) volume :=
     (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
   rw [← l7] ; apply setIntegral_mono ?_ l8 h3
   rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
   apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
   apply integrableOn_const <;>
   simp
lemma intAS (ha : 0 < a) (hab : a < b) :
   ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
     closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
       indicator (Ico a b) 1 ≤ ψ ∧ ∫ y in Ioi 0, ψ y ≤ b - a + ε := by
 have l1 : Iio (a / 2) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
 filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < a / 2)
 have l2 : a - ε / 2 < a := by linarith
 have l3 : b < b + ε / 2 := by linarith
 obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smoUSI l2 l3
 refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
 · have l4 : a - ε / 2 < b + ε / 2 := by linarith
   have l5 : ε / 2 < a := by linarith
   simp [h5, l4.ne, Icc_subset_Ioi_iff l4.le, l5]
 · apply le_trans ?_ h3
   apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
 · have l4 : 0 ≤ b - a + ε := by linarith
   have l5 : Ioo (a - ε / 2) (b + ε / 2) ⊆ Ioi 0 := by intro t ht ; simp at ht ⊢ ; linarith
   have l6 : Ioo (a - ε / 2) (b + ε / 2) ∩ Ioi 0 = Ioo (a - ε / 2) (b + ε / 2) := inter_eq_left.mpr l5
   have l7 : ∫ y in Ioi 0, indicator (Ioo (a - ε / 2) (b + ε / 2)) 1 y = b - a + ε := by
     simp only [measurableSet_Ioo, integral_indicator_one, measureReal_restrict_apply, l6,
       volume_real_Ioo]
     convert max_eq_left l4 using 1 ; ring_nf
   have l8 : IntegrableOn ψ (Ioi 0) volume := (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
   rw [← l7]
   refine setIntegral_mono l8 ?_ h4
   rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
   apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
   apply integrableOn_const <;>
   simp
lemma WIS {f : ℕ → ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
   Summable (fun n => f n * g (n / x)) := by
 obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
 apply summable_of_hasFiniteSupport
 unfold Function.HasFiniteSupport
 simp only [Function.support_mul] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
 exact ⟨Nat.ceil (M * x), fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩
lemma WI_sum_le {f : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} (hf : 0 ≤ f) (hg : g₁ ≤ g₂) (hx : 0 < x)
   (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) :
   (∑' n, f n * g₁ (n / x)) / x ≤ (∑' n, f n * g₂ (n / x)) / x := by
 apply div_le_div_of_nonneg_right ?_ hx.le
 exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hg _) (hf _))
   (WIS hg₁ hx) (WIS hg₂ hx)
lemma WISIL {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) (hxb : 2 / b < x) :
   (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
 have hb' : 0 < 2 / b := by positivity
 have hx : 0 < x := by linarith
 have hxb' : 2 < x * b := (div_lt_iff₀ hb).mp hxb
 have l1 (i : ℕ) (hi : i ∉ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
   simp_all [le_div_iff₀ hx]
 have l2 (i : ℕ) (_ : i ∈ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
   rw [abs_eq_self.mpr (hpos _)]
   convert_to _ ≤ f i * 1
   · ring
   apply mul_le_mul_of_nonneg_left ?_ (hpos _)
   by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
 rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
 apply Finset.sum_le_sum l2 |>.trans
 have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
 have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, Finset.range_one, norm_real,
   Finset.sum_singleton, Nat.cast_one, mul_one] at this ; exact (abs_nonneg _).trans this
 refine mul_le_mul_of_nonneg_left ?_ this
 apply (Nat.ceil_lt_add_one (by positivity)).le.trans
 linarith
lemma WISIL2 {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) :
   ∀ᶠ x : ℝ in atTop, (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
 filter_upwards [eventually_gt_atTop (2 / b)] with x hx using WISIL hpos hcheby hb hx
lemma leOENW {a b : ℝ} (h : ∀ᶠ c in 𝓝[>] b, a ≤ c) : a ≤ b := by
 apply le_of_forall_gt ; intro d hd
 have key : ∀ᶠ c in 𝓝[>] b, c < d := by
   apply eventually_of_mem (U := Iio d) ?_ (fun x hx => hx)
   rw [mem_nhdsWithin]
   refine ⟨Iio d, isOpen_Iio, hd, inter_subset_left⟩
 obtain ⟨x, h1, h2⟩ := (h.and key).exists
 linarith
lemma geOENW {a b : ℝ} (h : ∀ᶠ c in 𝓝[<] b, c ≤ a) : b ≤ a := by
 apply le_of_forall_lt ; intro d hd
 have key : ∀ᶠ c in 𝓝[<] b, c > d := by
   apply eventually_of_mem (U := Ioi d) ?_ (fun x hx => hx)
   rw [mem_nhdsWithin]
   refine ⟨Ioi d, isOpen_Ioi, hd, inter_subset_left⟩
 obtain ⟨x, h1, h2⟩ := (h.and key).exists
 linarith
lemma WITA (a b : ℝ) {A : ℝ} (hA : 0 < A) :
   Tendsto (fun c => c / A - (b - a)) (𝓝[>] (A * (b - a))) (𝓝[>] 0) := by
 rw [Metric.tendsto_nhdsWithin_nhdsWithin]
 intro ε hε
 refine ⟨A * ε, by positivity, ?_⟩
 intro x hx1 hx2
 constructor
 · simpa [lt_div_iff₀' hA]
 · simp only [Real.dist_eq, dist_zero_right, Real.norm_eq_abs] at hx2 ⊢
   have : |x / A - (b - a)| = |x - A * (b - a)| / A := by
     rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
   rwa [this, div_lt_iff₀' hA]
lemma WITA2 (a b : ℝ) {A : ℝ} (hA : 0 < A) :
   Tendsto (fun c => (b - a) - c / A) (𝓝[<] (A * (b - a))) (𝓝[>] 0) := by
 rw [Metric.tendsto_nhdsWithin_nhdsWithin]
 intro ε hε
 refine ⟨A * ε, by positivity, ?_⟩
 intro x hx1 hx2
 constructor
 · simpa [div_lt_iff₀' hA]
 · simp only [Real.dist_eq, dist_zero_right, norm_eq_abs] at hx2 ⊢
   have : |(b - a) - x / A| = |A * (b - a) - x| / A := by
     rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
   rwa [this, div_lt_iff₀' hA, ← neg_sub, abs_neg]
theorem resN {f : ℕ → ℝ} (hpos : 0 ≤ f)
   (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n ↦ ↑(f n)) σ')) (hcheby : cheby fun n ↦ ↑(f n))
   (hG : ContinuousOn G {s | 1 ≤ s.re}) (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ ↑(f n)) s - ↑A / (s - 1)) {s | 1 < s.re}) : 0 ≤ A := by
 let S (g : ℝ → ℝ) (x : ℝ) := (∑' n, f n * g (n / x)) / x
 have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
   filter_upwards [eventually_ge_atTop 0] with x hx
   exact div_nonneg (tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))) hx
 obtain ⟨ε, ψ, h1, h2, h3, h4, -⟩ := (intAS zero_lt_one one_lt_two).exists
 have key := @wieISR A G f ψ hf hcheby hG hG' h1 h2 h3
 have l2 : 0 ≤ ψ := by apply le_trans _ h4 ; apply indicator_nonneg ; simp
 have l1 : ∀ᶠ x in atTop, 0 ≤ S ψ x := hSnonneg l2
 have l3 : 0 ≤ A * ∫ (y : ℝ) in Ioi 0, ψ y := ge_of_tendsto key l1
 have l4 : 0 < ∫ (y : ℝ) in Ioi 0, ψ y := by
   have r1 : 0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ := Eventually.of_forall l2
   have r2 : IntegrableOn (fun y ↦ ψ y) (Ioi 0) volume :=
     (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
   have r3 : Ico 1 2 ⊆ Function.support ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
   have r4 : Ico 1 2 ⊆ Function.support ψ ∩ Ioi 0 := by
     simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
   have r5 : 1 ≤ volume ((Function.support fun y ↦ ψ y) ∩ Ioi 0) := by convert! volume.mono r4 ; norm_num
   simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using! zero_lt_one.trans_le r5
 have := div_nonneg l3 l4.le ; field_simp at this ; exact this
lemma WieII {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
   (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
   (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
   Tendsto (fun x : ℝ ↦ (∑' n, f n * (indicator (Ico a b) 1 (n / x))) / x) atTop (nhds (A * (b - a))) := by
 by_cases hab : a = b
 · simp [hab]
 replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab
 let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
 have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
   filter_upwards [eventually_ge_atTop 0] with x hx
   refine div_nonneg ?_ hx
   refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
 have hA : 0 ≤ A := resN hpos hf hcheby hG hG'
 let Iab : ℝ → ℝ := indicator (Ico a b) 1
 change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
 have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
 have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
 have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
   obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WISIL2 hpos hC (by linarith)⟩
 have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
 have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
 have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le
 have sup_le : limsup (S Iab) atTop ≤ A * (b - a) := by
   have l_sup : ∀ᶠ ε in 𝓝[>] 0, limsup (S Iab) atTop ≤ A * (b - a + ε) := by
     filter_upwards [intAS ha hb] with ε ⟨ψ, h1, h2, h3, h4, h6⟩
     have l1 : Tendsto (S ψ) atTop _ := wieISR hf hcheby hG hG' h1 h2 h3
     have l6 : S Iab ≤ᶠ[atTop] S ψ := by
       filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h4 hx hIab h2
     have l5 : IsBoundedUnder (· ≤ ·) atTop (S ψ) := l1.isBoundedUnder_le
     have l3 : limsup (S Iab) atTop ≤ limsup (S ψ) atTop := limsup_le_limsup l6 Iab1 l5
     apply l3.trans ; rw [l1.limsup_eq] ; gcongr
   obtain rfl | h := eq_or_ne A 0
   · simpa using l_sup
   apply leOENW
   have key : 0 < A := lt_of_le_of_ne hA h.symm
   filter_upwards [WITA a b key l_sup] with x hx
   simpa [mul_div_cancel₀ _ h] using hx
 have le_inf : A * (b - a) ≤ liminf (S Iab) atTop := by
   have l_inf : ∀ᶠ ε in 𝓝[>] 0, A * (b - a - ε) ≤ liminf (S Iab) atTop := by
     filter_upwards [intAI ha hb] with ε ⟨ψ, h1, h2, h3, h5, h6⟩
     have l1 : Tendsto (S ψ) atTop _ := wieISR hf hcheby hG hG' h1 h2 h3
     have l2 : S ψ ≤ᶠ[atTop] S Iab := by
       filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
     have l4 : IsBoundedUnder (· ≥ ·) atTop (S ψ) := l1.isBoundedUnder_ge
     have l3 : liminf (S ψ) atTop ≤ liminf (S Iab) atTop := liminf_le_liminf l2 l4 Iab0
     apply le_trans ?_ l3 ; rw [l1.liminf_eq] ; gcongr
   obtain rfl | h := eq_or_ne A 0
   · simpa using l_inf
   apply geOENW
   have key : 0 < A := lt_of_le_of_ne hA h.symm
   filter_upwards [WITA2 a b key l_inf] with x hx
   simpa [mul_div_cancel₀ _ h] using hx
 have : liminf (S Iab) atTop ≤ limsup (S Iab) atTop := liminf_le_limsup Iab2 Iab3
 refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith
lemma ltCMI (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
 rw [div_lt_iff₀ hx, Nat.lt_ceil]
lemma ceiMLI (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
 rw [le_div_iff₀ hx, Nat.ceil_le]
lemma memIID (hx : 0 < x) : n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
 rw [Finset.mem_Ico, mem_Ico, ceiMLI hx, ltCMI hx]
lemma tsuI {f : ℕ → ℝ} (hx : 0 < x) :
   ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
 have l1 : ∀ n ∉ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
   simp [memIID hx] ; tauto
 rw [tsum_eq_sum l1] ; apply Finset.sum_congr rfl ; simp only [memIID hx] ; intro n hn ; simp [hn]
lemma WieIID {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
   (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
   (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
   Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
 apply (WieII hpos hf hcheby hG hG' ha hb).congr'
 filter_upwards [eventually_gt_atTop 0] with x hx
 rw [tsuI hx]
lemma WieIID2 {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
   (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
   (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
   Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ico ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
 WieIID hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop
lemma tenMCD :
   Tendsto (fun (p : ℝ × ℕ) => ⌈p.1 * p.2⌉₊ / (p.2 : ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
 rw [Metric.tendsto_nhds] ; intro δ hδ
 have l1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (δ / 2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
 have l2 : ∀ᶠ N : ℕ in atTop, 1 ≤ δ / 2 * N := by
   apply Tendsto.eventually_ge_atTop
   exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
 filter_upwards [l1.prod_mk l2] with (ε, N) ⟨⟨hε, h1⟩, h2⟩ ; dsimp only at *
 have l3 : 0 < (N : ℝ) := by
   simp only [Nat.cast_pos, Nat.pos_iff_ne_zero] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
 have l5 : 0 ≤ ε * ↑N := by positivity
 have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
 simp only [dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
 convert (Nat.ceil_lt_add_one l5).trans_le (add_le_add l6 h2) using 1 ; ring
noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ Finset.Ico ⌈ε * N⌉₊ N, f n) / N
lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
 have hceilN : ⌈ε * N⌉₊ ≤ N := by
   simp only [Nat.ceil_le]
   exact mul_le_of_le_one_left N.cast_nonneg hε
 have r1 : Finset.range N = Finset.range ⌈ε * N⌉₊ ∪ Finset.Ico ⌈ε * N⌉₊ N := by
   ext n
   simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
   omega
 have r2 : Disjoint (Finset.range ⌈ε * N⌉₊) (Finset.Ico ⌈ε * N⌉₊ N) := by
   rw [Finset.range_eq_Ico] ; apply Finset.Ico_disjoint_Ico_consecutive
 simp [S, r1, Finset.sum_union r2, cumsum, add_div]
lemma tenSSZ {f : ℕ → ℝ} (hpos : 0 ≤ f) (hcheby : cheby f) :
   TendstoUniformlyOnFilter (S f) (S f 0) (𝓝[>] 0) atTop := by
 rw [Metric.tendstoUniformlyOnFilter_iff] ; intro δ hδ
 obtain ⟨C, hC⟩ := hcheby
 have l1 : ∀ᶠ (p : ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop, C * ⌈p.1 * p.2⌉₊ / p.2 < δ := by
   have r1 := tenMCD.const_mul C
   simp only [mul_div_assoc', mul_zero] at r1 ; exact r1 (Iio_mem_nhds hδ)
 have : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
 filter_upwards [l1, Eventually.prod_inl this _] with (ε, N) h1 h2
 have l2 : ‖cumsum f ⌈ε * ↑N⌉₊ / ↑N‖ ≤ C * ⌈ε * N⌉₊ / N := by
   have r1 := hC ⌈ε * N⌉₊
   have r2 : 0 ≤ cumsum f ⌈ε * N⌉₊ := by apply cumN hpos
   simp only [norm_real, norm_of_nonneg (hpos _), norm_div,
     norm_of_nonneg r2, Real.norm_natCast] at r1 ⊢
   apply div_le_div_of_nonneg_right r1 (by positivity)
 simpa [← S_sub_S h2.2] using! l2.trans_lt h1
theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
   (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
   (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
   (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
   Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by
 convert_to Tendsto (S f 0) atTop (𝓝 A) ; · ext N ; simp [S, cumsum]
 apply (tenSSZ hpos hcheby).tendsto_of_eventually_tendsto
 · have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
   apply eventually_of_mem L0
   · intro ε hε
     simpa using! WieIID2 hpos hf hcheby hG hG' hε.1 hε.2
 · have : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
   simpa using (this.const_sub 1).const_mul A
theorem vonMangoldt_cheby : cheby Λ := by
 use Real.log 4 + 4
 intro N
 by_cases! h : N = 0
 · simp [h, cumsum]
 simp only [cumsum, norm_real, norm_eq_abs]
 rw [Nat.range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊)]
 simp_rw [abs_of_nonneg vonMangoldt_nonneg]
 rw [← Chebyshev.psi_eq_sum_Icc]
 grw [Chebyshev.psi_le_const_mul_self <| sub_nonneg_of_le <| Nat.one_le_cast_iff_ne_zero.mpr h]
 gcongr
 linarith
section
variable {f : ℕ → ℝ}
theorem WienerIkeharaTheorem'' (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
   (hG : ContinuousOn G {s | 1 ≤ s.re})
   (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
   (hb : ∀ n, f n ≤ 4 * Λ n) :
   Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by
 refine WienerIkeharaTheorem' hpos hf ?_ hG hG'
 obtain ⟨C,hC⟩ := vonMangoldt_cheby
 refine ⟨4*C, fun N => ?_⟩
 have hCN := hC N
 simp only [cumsum,norm_real,norm_eq_abs] at hCN ⊢
 rw [mul_assoc]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hCN (by norm_num : (0:ℝ) ≤ 4))
 rw [Finset.mul_sum]
 refine Finset.sum_le_sum fun n _ => ?_
 have h : 0 ≤ f n := hpos n
 rw [abs_of_nonneg h,abs_of_nonneg vonMangoldt_nonneg]
 exact hb n
end
theorem WeakPNT_AP_prelim {q : ℕ} {a : ℕ} (hq : q ≥ 1) (ha : Nat.Coprime a q) (ha' : a < q) :
   ∃ G: ℂ → ℂ, (ContinuousOn G {s | 1 ≤ s.re}) ∧
   (Set.EqOn G (fun s ↦ LSeries (fun n ↦ if n % q = a then Λ n else 0) s - 1 /
     ((Nat.totient q) * (s - 1))) {s | 1 < s.re}) := by
 have : NeZero q := NeZero.of_pos hq
 have hG : ∃ G : ℂ → ℂ, ContinuousOn G {s | 1 ≤ s.re} ∧ Set.EqOn G
     (fun s ↦ LSeries (fun n ↦ if (n : ZMod q) = a then Λ n else 0) s - (q.totient : ℂ)⁻¹ / (s - 1)) {s | 1 < s.re} := by
   use vonMangoldt.LFunctionResidueClassAux (a : ZMod q), vonMangoldt.continuousOn_LFunctionResidueClassAux (q := q) (a := a)
   have := vonMangoldt.eqOn_LFunctionResidueClassAux ((ZMod.isUnit_iff_coprime a q).mpr ha)
   convert this using 6; split <;> simp_all
 convert hG using 6
 · simp [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha']
 · rw [inv_eq_one_div, div_div]
theorem WeakPNT_AP {q : ℕ} {a : ℕ} (hq : q ≥ 1) (ha : a.Coprime q) (ha' : a < q) :
   Tendsto (fun N ↦ cumsum (fun n ↦ if n % q = a then Λ n else 0) N / N) atTop (𝓝 (1 / q.totient)) := by
 obtain ⟨G, hG₁, hG₂⟩ := WeakPNT_AP_prelim hq ha ha'
 refine WienerIkeharaTheorem'' (G := G) ?_ ?_ hG₁ ?_ ?_
 · intro n
   change 0 ≤ if n % q = a then Λ n else 0
   split <;> simp [vonMangoldt_nonneg]
 · intro σ' hσ'
   have hs : Summable (nterm (fun n => (Λ n : ℂ)) σ') :=
     K3Lean.HeckeBoundaryToMoment.nteVMS hσ'
   refine Summable.of_nonneg_of_le ?_ ?_ hs
   · intro n
     simp only [nterm]
     split <;> positivity
   · intro n
     change (if n = 0 then 0 else ‖((if n % q = a then Λ n else 0 : ℝ) : ℂ)‖ / n ^ σ') ≤
       (if n = 0 then 0 else ‖(Λ n : ℂ)‖ / n ^ σ')
     split_ifs <;> simp <;> positivity
 · convert hG₂ using 3
   · exact tsum_congr fun n ↦ by cases n <;> aesop
   · norm_num [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
 · intro n
   have h := vonMangoldt_nonneg (n := n)
   change (if n % q = a then Λ n else 0) ≤ 4 * Λ n
   split <;> linarith
end
section
open ArithmeticFunction hiding log
open Nat hiding log
open Finset
open BigOperators Filter Real Classical Asymptotics MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega Chebyshev
theorem Asymptotics.IsEquivalent.add_isLittleO'' {α : Type*} {β : Type*} [NormedAddCommGroup β]
   {u : α → β} {v : α → β} {w : α → β} {l : Filter α}
   (huv : Asymptotics.IsEquivalent l u v) (hwu : (u - w) =o[l] v) :
   Asymptotics.IsEquivalent l w v := by
 rw [← sub_sub_self u w]
 exact sub_isLittleO huv hwu
lemma isLOSML : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] _root_.id := by
 have : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] fun x ↦ x := by
   refine (isLittleO_mul_iff_isLittleO_div ?_).mpr ?_
   · filter_upwards [eventually_gt_atTop 0] with x hx; exact (sqrt_ne_zero hx.le).mpr hx.ne'
   · convert! isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 2 with x
     rw [div_sqrt, sqrt_eq_rpow]
 exact this
lemma teFAODS : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ + 1 : ℝ) / x) atTop (nhds 1) := by
 have h := Asymptotics.isEquivalent_nat_floor (R := ℝ)
 have h' : IsEquivalent atTop (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) + 1) _root_.id :=
   h.add_isLittleO (isLittleO_const_id_atTop 1)
 rwa [isEquivalent_iff_tendsto_one
   (by filter_upwards [eventually_gt_atTop 0] with x hx a; simp only [_root_.id] at a; linarith)] at h'
lemma isTSDC {c : ℝ} (hc : c ≠ 0) : (fun x : ℝ ↦ x) =Θ[atTop] fun x ↦ x / c := by
 have : (fun x : ℝ ↦ x / c) = fun x ↦ c⁻¹ * x := by ext x; ring
 exact this ▸ (isTheta_const_mul_left (inv_ne_zero hc)).mpr (isTheta_refl ..) |>.symm
lemma fiPIEI (n : ℕ) : filter Prime (Iic n) = filter Prime (Icc 1 n) := by
 ext p; simp only [mem_filter, mem_Iic, mem_Icc, and_congr_left_iff]
 exact fun hp ↦ ⟨fun h ↦ ⟨hp.one_lt.le, h⟩, fun ⟨_, h⟩ ↦ h⟩
lemma IccZEI (n : ℕ) : Icc 0 n = insert 0 (Icc 1 n) := by
 ext m; simp [mem_Icc]; omega
theorem chebyshev_asymptotic_pnt
   {q : ℕ} {a : ℕ} (hq : q ≥ 1) (ha : a.Coprime q) (ha' : a < q) :
   (fun x ↦ ∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊), if p % q = a then log p else 0) ~[atTop]
     fun x ↦ x / q.totient := by
 let ψ_aq : ℝ → ℝ := fun x ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, if n % q = a then Λ n else 0
 have htot_pos : (0 : ℝ) < q.totient := cast_pos.mpr (totient_pos.mpr hq)
 have hψ_equiv : ψ_aq ~[atTop] fun x ↦ x / q.totient := by
   have hW := WeakPNT_AP hq ha ha'
   simp only [cumsum, ← Iio_eq_range] at hW
   have hψ_eq x : ψ_aq x = ∑ n ∈ Iio (⌊x⌋₊ + 1), if n % q = a then Λ n else 0 := by
     simp only [ψ_aq, show Icc 1 ⌊x⌋₊ = (Iio (⌊x⌋₊ + 1)).filter (1 ≤ ·) by
       ext n; simp [mem_Icc, mem_filter]; tauto, sum_filter]
     refine sum_congr rfl fun n _ ↦ ?_
     by_cases hn : 1 ≤ n <;> simp only [hn, ↓reduceIte]
     push Not at hn; interval_cases n; simp
   refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
   · filter_upwards [eventually_ge_atTop 1] with x hx; exact div_ne_zero (by linarith) htot_pos.ne'
   have hlim1 : Tendsto (fun x : ℝ ↦ (∑ n ∈ Iio (⌊x⌋₊ + 1), if n % q = a then Λ n else 0) /
       (⌊x⌋₊ + 1 : ℝ)) atTop (nhds (1 / q.totient)) := by
     have heq : (fun x : ℝ ↦ (∑ n ∈ Iio (⌊x⌋₊ + 1), if n % q = a then Λ n else 0) /
         (⌊x⌋₊ + 1 : ℝ)) = (fun N ↦ (∑ n ∈ Iio N, if n % q = a then Λ n else 0) / N) ∘
         (fun x : ℝ ↦ ⌊x⌋₊ + 1) := by ext x; simp [Function.comp_apply]
     exact heq ▸ hW.comp ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)
   have hgoal_eq : (ψ_aq / fun x ↦ x / (q.totient : ℝ)) =
       fun x ↦ ψ_aq x / x * q.totient := by ext x; simp only [Pi.div_apply, div_div_eq_mul_div]; ring
   rw [hgoal_eq, show (1 : ℝ) = 1 / q.totient * 1 * q.totient by field_simp]
   refine Tendsto.mul ?_ tendsto_const_nhds
   have heq' : (fun x ↦ ψ_aq x / x) =ᶠ[atTop]
       fun x ↦ (∑ n ∈ Iio (⌊x⌋₊ + 1), if n % q = a then Λ n else 0) / (⌊x⌋₊ + 1 : ℝ) * ((⌊x⌋₊ + 1 : ℝ) / x) := by
     filter_upwards [eventually_gt_atTop 0] with x hx
     simp only [hψ_eq]; field_simp
   exact Tendsto.congr' heq'.symm (hlim1.mul teFAODS)
 refine hψ_equiv.add_isLittleO'' (IsBigO.trans_isLittleO (g := fun x ↦ 2 * x.sqrt * x.log) ?_ ?_)
 · rw [isBigO_iff']; refine ⟨1, one_pos, eventually_atTop.mpr ⟨2, fun x hx ↦ ?_⟩⟩
   simp only [Pi.sub_apply, norm_eq_abs, one_mul]
   have hdiff_nonneg : 0 ≤ ψ_aq x - ∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊), if p % q = a then log p else 0 := by
     simp only [ψ_aq, sub_nonneg]
     calc (∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊), if p % q = a then log p else (0 : ℝ))
         ≤ ∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊), if p % q = a then Λ p else (0 : ℝ) :=
           sum_le_sum fun p hp ↦ by split_ifs <;> simp [vonMangoldt_apply_prime (mem_filter.mp hp).2]
       _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, if n % q = a then Λ n else (0 : ℝ) :=
           sum_le_sum_of_subset_of_nonneg
             (fun p hp ↦ by simp only [mem_filter, mem_Iic, mem_Icc] at hp ⊢; exact ⟨hp.2.one_lt.le, hp.1⟩)
             (fun n _ _ ↦ by split_ifs <;> [exact vonMangoldt_nonneg; rfl])
   have hdiff_le : ψ_aq x - (∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊), if p % q = a then log p else (0 : ℝ)) ≤ ψ x - θ x := by
     simp only [ψ_aq, Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
     conv_rhs => rw [IccZEI, sum_insert (by simp : (0 : ℕ) ∉ Icc 1 ⌊x⌋₊),
       show Λ 0 = 0 by simp only [ArithmeticFunction.map_zero], zero_add,
       show filter Nat.Prime (insert 0 (Icc 1 ⌊x⌋₊)) = filter Nat.Prime (Icc 1 ⌊x⌋₊) by
         simp [filter_insert, Nat.not_prime_zero]]
     rw [fiPIEI, ← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊) Nat.Prime,
       show (∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊), if p % q = a then log p else (0 : ℝ)) =
         ∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊), if p % q = a then Λ p else (0 : ℝ) from
         sum_congr rfl fun p hp ↦ by simp only [mem_filter] at hp; split_ifs <;> simp [vonMangoldt_apply_prime hp.2],
       ← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊) Nat.Prime,
       show (∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊), Λ p) = ∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊), log p from
         sum_congr rfl fun p hp ↦ vonMangoldt_apply_prime (mem_filter.mp hp).2]
     have h1 : (∑ n ∈ (Icc 1 ⌊x⌋₊).filter (¬Nat.Prime ·), if n % q = a then Λ n else (0 : ℝ)) ≤
         ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (¬Nat.Prime ·), Λ n :=
       sum_le_sum fun n _ ↦ by split_ifs <;> [exact le_refl _; exact vonMangoldt_nonneg]
     linarith
   rw [abs_of_nonneg hdiff_nonneg, abs_of_nonneg (by bound)]
   exact hdiff_le.trans ((le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith)))
 · simpa only [mul_assoc] using
     (isLOSML.const_mul_left 2).trans_isTheta (isTSDC htot_pos.ne')
end
section

namespace K3Lean.PNTImports
open Filter Finset Asymptotics
open K3Lean.AuditedWienerIkehara
open K3Lean.LogWeightRemoval
open K3Lean.HeckeDeuringReduction
theorem pntPlusWienerIkehara : PNTPlusWienerIkehara := by
 intro A G f hpos hb hsum hG hEq
 exact WienerIkeharaTheorem'' hpos hsum hG hEq hb
noncomputable section
private lemma IccZEI2 (N : ℕ) : Finset.Icc 0 N = Finset.Iic N := by
 ext n; simp
private lemma theSDT :
   Tendsto (fun x : ℝ =>
       (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
         if p % 3 = 1 then Real.log p else 0) / x)
     atTop (nhds (1/2)) := by
 have h := chebyshev_asymptotic_pnt (q := 3) (a := 1)
   (by norm_num) (by norm_num) (by norm_num)
 have htot : ((3 : ℕ).totient : ℝ) = 2 := by norm_num [Nat.totient_prime]
 have hne : ∀ᶠ x : ℝ in atTop, x / ((3:ℕ).totient : ℝ) ≠ 0 := by
   filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
   rw [htot]; positivity
 have h1 := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp h
 have h2 : Tendsto (fun x : ℝ =>
     ((∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
       if p % 3 = 1 then Real.log p else 0) / (x / ((3:ℕ).totient : ℝ)))
       * (1/2)) atTop (nhds (1 * (1/2))) := h1.mul_const _
 rw [one_mul] at h2
 refine h2.congr' ?_
 filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
 rw [htot]
 field_simp
private lemma split_count_div_tendsto :
   Tendsto (fun x : ℝ =>
       ((splitPrimesUpTo ⌊x⌋₊).card : ℝ) / (x / Real.log x))
     atTop (nhds (1/2)) := by
 let c : ℕ → ℝ := fun n => if n % 3 = 1 then 1 else 0
 have hw : Tendsto (fun x => weiPS c x / x) atTop (nhds (1/2)) := by
   refine theSDT.congr fun x => ?_
   rw [weiPS,IccZEI2,Finset.sum_filter]
   congr 1
   refine Finset.sum_congr rfl fun n _ => ?_
   by_cases h : n % 3 = 1 <;> simp [c,h]
 have hu := unweightedPrimeSum_normalized_tendsto_zero c 1 (by norm_num)
   (by intro n; unfold c; split <;> norm_num) hw
 refine hu.congr fun x => ?_
 have hr : Finset.Icc 0 ⌊x⌋₊ = Finset.range (⌊x⌋₊ + 1) := by
   ext n
   simp only [Finset.mem_Icc,Finset.mem_range]
   omega
 rw [unwPS,hr,splitPrimesUpTo,← Finset.sum_boole]
 congr 1
 refine Finset.sum_congr rfl fun n _ => ?_
 by_cases h : Nat.Prime n <;> simp [c,h]
theorem primeNumberTheoremModThreeOne :
   K3Lean.HeckeDeuringReduction.PrNTMTO := by
 unfold K3Lean.HeckeDeuringReduction.PrNTMTO
 have h := split_count_div_tendsto.comp
   (tendsto_natCast_atTop_atTop (R := ℝ))
 refine h.congr ?_
 intro X
 simp only [Function.comp_apply, Nat.floor_natCast]
 rw [div_div_eq_mul_div]
end
end K3Lean.PNTImports
end

theorem OMA.solution : OMA.R_Erdos979_erdos_979_R1.H2 := by
 exact K3Lean.HeckeBoundaryFinal.erdos_979_k3_from_fermat_dirichlet_models
   K3Lean.CubicJacobi.fermat_hasse_bound
   K3Lean.PNTImports.pntPlusWienerIkehara
   K3Lean.HeckeModels.fermatRequiredDirichletModels
   K3Lean.PNTImports.primeNumberTheoremModThreeOne
