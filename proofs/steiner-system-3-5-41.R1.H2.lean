import OMAReductions.R_steiner_system_3_5_41_R1
import Mathlib

open Finset
open OMA.R_steiner_system_3_5_41_R1

theorem OMA.solution : OMA.R_steiner_system_3_5_41_R1.H2 := by
  unfold OMA.R_steiner_system_3_5_41_R1.H2
  intro X B hB hb hpack
  have hX : X.card = 40 := by
    simp [X, Nat.card_Icc]
  have hle : ∀ p ∈ X.powersetCard 2, (B.filter (fun b => p ⊆ b)).card ≤ 12 := by
    intro p hp
    obtain ⟨hpX, hpc⟩ := mem_powersetCard.mp hp
    have hp3 : p.card ≤ 3 := by omega
    have h := ct_count X B 5 hb p hp3
    have hu : (B.filter (fun b => p ⊆ b)).card * Nat.choose (5 - p.card) (3 - p.card) ≤
        ((X.powersetCard 3).filter (fun t => p ⊆ t)).card := by
      rw [← h]
      calc
        _ ≤ ∑ _t ∈ (X.powersetCard 3).filter (fun t => p ⊆ t), 1 := by
          exact Finset.sum_le_sum fun t ht => hpack t (mem_filter.mp ht).1
        _ = _ := by simp
    rw [card_filter_powersetCard_subset p X 3 hpX hp3, hX, hpc] at hu
    norm_num at hu
    omega
  have hsum : ∑ p ∈ X.powersetCard 2, (B.filter (fun b => p ⊆ b)).card = 9360 := by
    calc
      _ = ∑ b ∈ B, ((X.powersetCard 2).filter (fun p => p ⊆ b)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      _ = ∑ _b ∈ B, 10 := by
        refine Finset.sum_congr rfl fun b hbB => ?_
        obtain ⟨hbX, hbc⟩ := hb b hbB
        have he : (X.powersetCard 2).filter (fun p => p ⊆ b) = b.powersetCard 2 := by
          ext p
          simp only [mem_filter, mem_powersetCard]
          exact ⟨fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩,
            fun ⟨hs, hc⟩ => ⟨⟨hs.trans hbX, hc⟩, hs⟩⟩
        rw [he, card_powersetCard, hbc]
        decide
      _ = 9360 := by rw [sum_const, smul_eq_mul, hB]
  have htotal : ∑ _p ∈ X.powersetCard 2, (12 : ℕ) = 9360 := by
    rw [sum_const, smul_eq_mul, card_powersetCard, hX]
    decide
  intro p hp
  by_contra hne
  have hlt : (∑ q ∈ X.powersetCard 2, (B.filter (fun b => q ⊆ b)).card) <
      ∑ _q ∈ X.powersetCard 2, (12 : ℕ) := by
    exact Finset.sum_lt_sum hle ⟨p, hp, lt_of_le_of_ne (hle p hp) hne⟩
  rw [hsum, htotal] at hlt
  omega