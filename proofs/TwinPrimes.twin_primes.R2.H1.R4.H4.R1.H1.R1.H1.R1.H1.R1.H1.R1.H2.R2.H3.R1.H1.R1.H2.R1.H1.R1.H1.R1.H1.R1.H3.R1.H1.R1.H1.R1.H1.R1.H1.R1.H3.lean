import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace H1.ShortC2
end H1.ShortC2
namespace H1Head.BFI
end H1Head.BFI
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1Head.Spectrum
end H1Head.Spectrum
namespace H1Spectrum
end H1Spectrum
namespace H1Transfer
end H1Transfer
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.BFISection8
end TwinH2.BFISection8
namespace TwinH2.MaynardW4
end TwinH2.MaynardW4
namespace TwinH2.ReciprocalWeil
end TwinH2.ReciprocalWeil
section
open Finset
namespace H1.ShortC2
noncomputable section
def bfiNatDyad (U k : ℕ) : Finset ℕ := (Icc 1 U).filter (fun n => Nat.log 2 n = k)
end
end H1.ShortC2
end

section
open Finset
namespace H1.ShortC2
noncomputable section
theorem sum_bfiNatDyad {A : Type*} [AddCommMonoid A] (U : ℕ) (F : ℕ → A) :
    (∑ n ∈ Icc 1 U,F n) = ∑ k ∈ range (Nat.log 2 U+1),∑ n ∈ bfiNatDyad U k,F n := by
  have h (n : ℕ) (hn : n ∈ Icc 1 U) : Nat.log 2 n ∈ range (Nat.log 2 U+1) :=
    mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.1 hn).2))
  exact (sum_fiberwise_of_maps_to h F).symm
end
end H1.ShortC2
end

section
open Finset
namespace H1.ShortC2
noncomputable section
def bfiSignedFrequency (positive : Bool) : ℕ ↪ ℤ :=
  ⟨if positive then fun n => (n:ℤ) else fun n => -(n:ℤ),by
    cases positive
    · exact fun a b h => Int.ofNat_inj.1 (neg_injective h)
    · exact fun a b h => Int.ofNat_inj.1 h⟩
end
end H1.ShortC2
end

section
open Finset
namespace H1.ShortC2
noncomputable section
theorem sum_bfiSignedFrequencies {A : Type*} [AddCommMonoid A] (U : ℕ) (F : ℤ → A) :
    (∑ n ∈ (Icc (-(U:ℤ)) (U:ℤ)).erase 0,F n) =
      ∑ positive : Bool,∑ k ∈ range (Nat.log 2 U+1),∑ m ∈ bfiNatDyad U k,F (bfiSignedFrequency positive m) := by
  let S := Icc 1 U
  have hCoverage : ((Icc (-(U:ℤ)) (U:ℤ)).erase 0) =
      S.map (bfiSignedFrequency false) ∪ S.map (bfiSignedFrequency true) := by
    ext n
    constructor
    · intro h
      obtain ⟨hn,hu⟩ := mem_erase.1 h
      have hN : n.natAbs ∈ S := by
        apply mem_Icc.2
        refine ⟨Int.natAbs_pos.2 hn,?_⟩
        exact_mod_cast (show (n.natAbs:ℤ) ≤ U by rw [Int.natCast_natAbs]; exact abs_le.mpr (mem_Icc.1 hu))
      rcases lt_or_gt_of_ne hn with hneg | hpos
      · have he : bfiSignedFrequency false n.natAbs = n := by
          change -(n.natAbs:ℤ) = n
          rw [Int.natCast_natAbs,abs_of_neg hneg,neg_neg]
        exact mem_union.2 (Or.inl (mem_map.2 ⟨_,hN,he⟩))
      · have he : bfiSignedFrequency true n.natAbs = n := (Int.natAbs_of_nonneg hpos.le)
        exact mem_union.2 (Or.inr (mem_map.2 ⟨_,hN,he⟩))
    · intro h
      obtain h | h := mem_union.1 h
      · obtain ⟨m,hm,he⟩ := mem_map.1 h
        rw [← he]
        change -(m:ℤ) ∈ (Icc (-(U:ℤ)) (U:ℤ)).erase 0
        have h := mem_Icc.1 hm
        have h' : (1:ℤ) ≤ m ∧ (m:ℤ) ≤ U := by exact_mod_cast h
        exact mem_erase.2 ⟨by omega,mem_Icc.2 ⟨by omega,by omega⟩⟩
      · obtain ⟨m,hm,he⟩ := mem_map.1 h
        rw [← he]
        change (m:ℤ) ∈ (Icc (-(U:ℤ)) (U:ℤ)).erase 0
        have h := mem_Icc.1 hm
        have h' : (1:ℤ) ≤ m ∧ (m:ℤ) ≤ U := by exact_mod_cast h
        exact mem_erase.2 ⟨by omega,mem_Icc.2 ⟨by omega,by omega⟩⟩
  have hDisj : Disjoint (S.map (bfiSignedFrequency false)) (S.map (bfiSignedFrequency true)) := by
    apply disjoint_left.2
    intro n hn hn'
    obtain ⟨a,ha,he⟩ := mem_map.1 hn
    obtain ⟨b,hb,hf⟩ := mem_map.1 hn'
    have h := he.trans hf.symm
    change -(a:ℤ) = (b:ℤ) at h
    have ha₀ := (mem_Icc.1 ha).1
    omega
  rw [hCoverage,sum_union hDisj,sum_map,sum_map,Fintype.sum_bool]
  rw [← sum_bfiNatDyad U (fun m => F (bfiSignedFrequency false m)),
    ← sum_bfiNatDyad U (fun m => F (bfiSignedFrequency true m))]
  ac_rfl
end
end H1.ShortC2
end

noncomputable section
open Finset H1.ShortC2
open scoped Classical BigOperators
namespace FinitePoisson195
def block (Z V U:Finset ℕ)(σ τ:Bool)(f:(ℤ×ℕ)→ℤ→ℂ)(b:(ℤ×ℕ)→ℂ) :=
  ∑ r∈Z,∑ n∈V,b (bfiSignedFrequency τ n,r)*∑ j∈U,f (bfiSignedFrequency τ n,r) (bfiSignedFrequency σ j)
end FinitePoisson195
open FinitePoisson195
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro T a R N J hT f
  classical
  let S := (Icc (-(N:ℤ)) (N:ℤ)).erase 0
  let I := Icc 1 R
  let U := (Icc (-(J:ℤ)) (J:ℤ)).erase 0
  let b (p : ℤ × ℕ) := if p ∈ T then a p else 0
  let F (p : ℤ × ℕ) := ∑ j ∈ U,f p j
  have hSub : T ⊆ S ×ˢ I := by
    intro p hp
    obtain ⟨hn,hN,hr,hR⟩ := hT p hp
    have h : |p.1| ≤ (N:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hN
    exact mem_product.2 ⟨mem_erase.2 ⟨hn,mem_Icc.2 (abs_le.1 h)⟩,mem_Icc.2 ⟨hr,hR⟩⟩
  have he : (∑ p ∈ T,a p*F p) = ∑ p ∈ S ×ˢ I,b p*F p := by
    symm
    calc
      _ = ∑ p ∈ T,b p*F p := (sum_subset hSub (fun p _ hp => by simp only [b,if_neg hp,zero_mul])).symm
      _ = _ := sum_congr rfl (fun p hp => by simp only [b,if_pos hp])
  change (∑ p ∈ T,a p*F p) = _
  rw [he,sum_product,sum_comm]
  simp_rw [I,sum_bfiNatDyad R]
  apply sum_congr rfl
  intro r _
  let V := bfiNatDyad R r
  let A := range (Nat.log 2 N+1)
  let B := range (Nat.log 2 J+1)
  let g (σ τ : Bool) (r' n' j' : ℕ) := b (bfiSignedFrequency τ n',r') *
    f (bfiSignedFrequency τ n',r') (bfiSignedFrequency σ j')
  have hSplit (r' : ℕ) : (∑ n ∈ S,b (n,r')*F (n,r')) =
      ∑ τ : Bool,∑ n ∈ A,∑ n' ∈ bfiNatDyad N n,∑ σ : Bool,∑ j ∈ B,
        ∑ j' ∈ bfiNatDyad J j,g σ τ r' n' j' := by
    rw [show S = _ from rfl,sum_bfiSignedFrequencies N]
    simp only [F,U,sum_bfiSignedFrequencies J,Finset.mul_sum,g,A,B]
  simp_rw [hSplit]
  change (∑ r' ∈ V,∑ τ : Bool,∑ n ∈ A,∑ n' ∈ bfiNatDyad N n,∑ σ : Bool,∑ j ∈ B,
    ∑ j' ∈ bfiNatDyad J j,g σ τ r' n' j') =
    ∑ n ∈ A,∑ j ∈ B,∑ σ : Bool,∑ τ : Bool,
      block V (bfiNatDyad N n) (bfiNatDyad J j) σ τ f b
  simp only [block,Finset.mul_sum]
  change _ = ∑ n ∈ A,∑ j ∈ B,∑ σ : Bool,∑ τ : Bool,∑ r' ∈ V,∑ n' ∈ bfiNatDyad N n,
    ∑ j' ∈ bfiNatDyad J j,g σ τ r' n' j'
  simp_rw [sum_comm (s := (univ : Finset Bool)) (t := A)]
  rw [sum_comm (s := V) (t := A)]
  apply sum_congr rfl
  intro n _
  rw [sum_comm (s := V) (t := (univ : Finset Bool))]
  have hSwap (τ : Bool) :
      (∑ r' ∈ V,∑ n' ∈ bfiNatDyad N n,∑ σ : Bool,∑ j ∈ B,
        ∑ j' ∈ bfiNatDyad J j,g σ τ r' n' j') =
      ∑ j ∈ B,∑ σ : Bool,∑ r' ∈ V,∑ n' ∈ bfiNatDyad N n,∑ j' ∈ bfiNatDyad J j,
        g σ τ r' n' j' := by
    simp_rw [sum_comm (s := (univ : Finset Bool)) (t := B)]
    simp_rw [sum_comm (s := bfiNatDyad N n) (t := B)]
    rw [sum_comm (s := V) (t := B)]
    apply sum_congr rfl
    intro j _
    simp_rw [sum_comm (s := bfiNatDyad N n) (t := (univ : Finset Bool))]
    exact sum_comm
  simp_rw [hSwap]
  rw [sum_comm (s := (univ : Finset Bool)) (t := B)]
  apply sum_congr rfl
  intro j _
  exact sum_comm
end
