import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R3
import Mathlib

namespace OMA.PeelAux

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

lemma erase_mem (V' : Finset ℝ²) (p : ℝ²) (L : AffineSubspace ℝ ℝ²)
    (hL : L ∈ linesWithPointsFor 4 (V' : Set ℝ²)) (hp : p ∉ (L : Set ℝ²)) :
    L ∈ linesWithPointsFor 4 ((V'.erase p : Finset ℝ²) : Set ℝ²) := by
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩ := hL
  have hset : ((affineSpan ℝ {a, b} : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ ((V'.erase p : Finset ℝ²) : Set ℝ²)
      = ((affineSpan ℝ {a, b} : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ (V' : Set ℝ²) := by
    ext x
    simp only [Set.mem_inter_iff, Finset.coe_erase, Set.mem_diff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, h2, ?_⟩
      rintro rfl
      exact hp h1
  have hpa : a ≠ p := by
    rintro rfl
    exact hp (subset_affineSpan ℝ _ (by simp))
  have hpb : b ≠ p := by
    rintro rfl
    exact hp (subset_affineSpan ℝ _ (by simp))
  refine ⟨⟨a, ?_, b, ?_, hab, rfl⟩, ?_⟩
  · simp [Finset.mem_erase, hpa, ha]
  · simp [Finset.mem_erase, hpb, hb]
  · rw [hset]; exact hcard

lemma peel (c : ℝ) (hc : 0 < c) (V : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²)) :
    ∀ m : ℕ, ∀ (V' : Finset ℝ²) (G' : Finset (AffineSubspace ℝ ℝ²)),
      V'.card = m → V' ⊆ V → G' ⊆ G →
      (∀ L ∈ G', L ∈ linesWithPointsFor 4 (V' : Set ℝ²)) →
      (G.card : ℝ) - (G'.card : ℝ) ≤ c * (V.card : ℝ) * ((V.card : ℝ) - (V'.card : ℝ)) →
      ∃ (V'' : Finset ℝ²) (G'' : Finset (AffineSubspace ℝ ℝ²)),
        V'' ⊆ V ∧ G'' ⊆ G ∧
        (G.card : ℝ) - (G''.card : ℝ) ≤ c * (V.card : ℝ) ^ 2 ∧
        (∀ L ∈ G'', L ∈ linesWithPointsFor 4 (V'' : Set ℝ²)) ∧
        (∀ p ∈ V'', c * (V.card : ℝ) ≤ ((G''.filter (fun L => p ∈ L)).card : ℝ)) := by
  intro m
  induction m with
  | zero =>
    intro V' G' hm hVV hGG hG1 hbd
    have : V' = ∅ := Finset.card_eq_zero.mp hm
    subst this
    refine ⟨∅, G', hVV, hGG, ?_, hG1, by simp⟩
    simp at hbd
    nlinarith
  | succ m ih =>
    intro V' G' hm hVV hGG hG1 hbd
    by_cases h : ∀ p ∈ V', c * (V.card : ℝ) ≤ ((G'.filter (fun L => p ∈ L)).card : ℝ)
    · refine ⟨V', G', hVV, hGG, ?_, hG1, h⟩
      have h0 : (0 : ℝ) ≤ c * (V.card : ℝ) * (V'.card : ℝ) := by positivity
      nlinarith
    · push Not at h
      obtain ⟨p, hp, hlt⟩ := h
      have hcardsplit := Finset.card_filter_add_card_filter_not (s := G') (fun L : AffineSubspace ℝ ℝ² => p ∈ L)
      have hcs : ((G'.filter (fun L => p ∈ L)).card : ℝ) + ((G'.filter (fun L => ¬ p ∈ L)).card : ℝ) = (G'.card : ℝ) := by
        exact_mod_cast hcardsplit
      have hVc : (V'.erase p).card = m := by
        rw [Finset.card_erase_of_mem hp]; omega
      have hVc' : ((V'.erase p).card : ℝ) = (V'.card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hp]
        have : 1 ≤ V'.card := Finset.card_pos.mpr ⟨p, hp⟩
        push_cast [Nat.cast_sub this]; ring
      apply ih (V'.erase p) (G'.filter (fun L => ¬ p ∈ L)) hVc
        (fun x hx => hVV (Finset.mem_of_mem_erase hx))
        (fun L hL => hGG (Finset.mem_filter.mp hL).1)
      · intro L hL
        obtain ⟨hL1, hL2⟩ := Finset.mem_filter.mp hL
        exact erase_mem V' p L (hG1 L hL1) hL2
      · rw [hVc']
        nlinarith

end OMA.PeelAux

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R3.H3 := by
  intro c hc V G hG
  exact OMA.PeelAux.peel c hc V G _ V G rfl (Finset.Subset.refl _) (Finset.Subset.refl _) hG (by simp)
