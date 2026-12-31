import OMAReductions.R_erdos_928_R1
import Mathlib

-- Credit: @GusEllerm
/-!
Proof of `erdos-928.R1.H1`.
Let `FA = (range N).filter (· ∈ A)` and `FB = (Icc 1 N).filter (· ∈ B)`.
Every `n ∈ (FB \ FA).erase N` satisfies `1 ≤ n < N` and `(g n : ℝ) ≤ n^b < (n + 1)^b`,
forcing `(f n : ℝ) = n^a ∈ [1, N^a]`; strict monotonicity of `n ↦ n^a` makes `f`
injective on `(FB \ FA).erase N` into `Icc 1 ⌊N^a⌋₊`, giving `v - (N^a + 2) ≤ u`.
Similarly every `n ∈ (FA \ FB).erase 0` satisfies `1 ≤ n < N` and `n^b < (g n : ℝ) < (n + 1)^b ≤ N^b`;
disjointness of the open intervals `(n^b, (n + 1)^b)` makes `g` injective into `Icc 1 ⌊N^b⌋₊`,
giving `u ≤ v + (N^b + 2)`.
-/

namespace OMA.P_erdos_928_R1_H1

open Finset Real
open scoped Classical

private theorem h1_proof :
    ∀ (f g : ℕ → ℕ) (a b : ℝ), 0 < a → 0 < b → ∀ N : ℕ,
      let A := {n : ℕ | (f n : ℝ) < (n : ℝ) ^ a ∧ (g n : ℝ) < ((n + 1 : ℕ) : ℝ) ^ b}
      let B := {n : ℕ | (f n : ℝ) ≤ (n : ℝ) ^ a ∧ (g n : ℝ) ≤ (n : ℝ) ^ b}
      let u : ℝ := (A ∩ Set.Iio N).ncard
      let v : ℝ := (B ∩ Set.Icc 1 N).ncard
      v - ((N : ℝ) ^ a + 2) ≤ u ∧ u ≤ v + ((N : ℝ) ^ b + 2) := by
  intro f g a b ha hb N A B u v
  let FA : Finset ℕ := (Finset.range N).filter (fun n => n ∈ A)
  let FB : Finset ℕ := (Finset.Icc 1 N).filter (fun n => n ∈ B)
  have hFA_coe : (FA : Set ℕ) = A ∩ Set.Iio N := by
    ext n
    simp only [FA, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Set.mem_inter_iff,
      Set.mem_Iio, and_comm]
  have hFB_coe : (FB : Set ℕ) = B ∩ Set.Icc 1 N := by
    ext n
    simp only [FB, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff,
      Set.mem_Icc, and_comm]
  have hu_eq : u = (FA.card : ℝ) := by
    simp only [u, ← hFA_coe, Set.ncard_coe_finset]
  have hv_eq : v = (FB.card : ℝ) := by
    simp only [v, ← hFB_coe, Set.ncard_coe_finset]
  rw [hu_eq, hv_eq]
  constructor
  · let E1 : Finset ℕ := (FB \ FA).erase N
    have hE1_eq : ∀ n ∈ E1, 1 ≤ n ∧ n < N ∧ (f n : ℝ) = (n : ℝ) ^ a := by
      intro n hn
      have hnN : n ≠ N := (Finset.mem_erase.mp hn).1
      have hnsd := Finset.mem_sdiff.mp (Finset.mem_erase.mp hn).2
      have hnB := Finset.mem_filter.mp hnsd.1
      have hnIcc := Finset.mem_Icc.mp hnB.1
      have hnlt : n < N := lt_of_le_of_ne hnIcc.2 hnN
      have hn_notA : n ∉ A := by
        intro hA
        exact hnsd.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnlt, hA⟩)
      have hgn_lt : (g n : ℝ) < ((n + 1 : ℕ) : ℝ) ^ b := by
        have hstep : (n : ℝ) ^ b < ((n + 1 : ℕ) : ℝ) ^ b :=
          Real.rpow_lt_rpow (Nat.cast_nonneg n) (by exact_mod_cast Nat.lt_succ_self n) hb
        exact lt_of_le_of_lt hnB.2.2 hstep
      have hfn_ge : (n : ℝ) ^ a ≤ (f n : ℝ) := by
        by_contra hlt
        push Not at hlt
        exact hn_notA ⟨hlt, hgn_lt⟩
      exact ⟨hnIcc.1, hnlt, le_antisymm hnB.2.1 hfn_ge⟩
    have hE1_img : E1.image f ⊆ Finset.Icc 1 ⌊(N : ℝ) ^ a⌋₊ := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hn1, hnlt, hfeq⟩ := hE1_eq n hn
      have h1le : (1 : ℝ) ≤ (f n : ℝ) := by
        rw [hfeq]
        exact Real.one_le_rpow (by exact_mod_cast hn1) ha.le
      have hleN : (f n : ℝ) ≤ (N : ℝ) ^ a := by
        rw [hfeq]
        exact Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnlt.le) ha.le
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h1le, Nat.le_floor hleN⟩
    have hE1_inj : Set.InjOn f (E1 : Set ℕ) := by
      intro n1 hn1 n2 hn2 hfeq
      have h1 := (hE1_eq n1 hn1).2.2
      have h2 := (hE1_eq n2 hn2).2.2
      have hr : (n1 : ℝ) ^ a = (n2 : ℝ) ^ a := by
        rw [← h1, ← h2, hfeq]
      rcases lt_trichotomy n1 n2 with hlt | heq | hgt
      · exact absurd hr (ne_of_lt (Real.rpow_lt_rpow (Nat.cast_nonneg n1)
          (by exact_mod_cast hlt) ha))
      · exact heq
      · exact absurd hr.symm (ne_of_lt (Real.rpow_lt_rpow (Nat.cast_nonneg n2)
          (by exact_mod_cast hgt) ha))
    have hE1_card : (E1.card : ℝ) ≤ (N : ℝ) ^ a := by
      have hle : E1.card ≤ ⌊(N : ℝ) ^ a⌋₊ := by
        calc
          E1.card = (E1.image f).card := (Finset.card_image_of_injOn hE1_inj).symm
          _ ≤ (Finset.Icc 1 ⌊(N : ℝ) ^ a⌋₊).card := Finset.card_le_card hE1_img
          _ = ⌊(N : ℝ) ^ a⌋₊ := by simp [Nat.card_Icc]
      exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) a))
    have hdiff_le : FB.card ≤ FA.card + E1.card + 1 := by
      have h1 : FB.card ≤ (FB \ FA).card + FA.card := by
        have hadd := Finset.card_sdiff_add_card_inter FB FA
        have hinter : (FB ∩ FA).card ≤ FA.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have h2 : (FB \ FA).card ≤ E1.card + 1 := by
        by_cases hN : N ∈ FB \ FA
        · have he := Finset.card_erase_add_one hN
          dsimp only [E1]
          omega
        · rw [show E1 = FB \ FA from Finset.erase_eq_of_notMem hN]
          omega
      omega
    have hdiff_r : (FB.card : ℝ) ≤ (FA.card : ℝ) + (E1.card : ℝ) + 1 := by exact_mod_cast hdiff_le
    linarith
  · let E2 : Finset ℕ := (FA \ FB).erase 0
    have hE2_bounds : ∀ n ∈ E2, 1 ≤ n ∧ n < N ∧
        (n : ℝ) ^ b < (g n : ℝ) ∧ (g n : ℝ) < ((n + 1 : ℕ) : ℝ) ^ b := by
      intro n hn
      have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
      have hnsd := Finset.mem_sdiff.mp (Finset.mem_erase.mp hn).2
      have hnA := Finset.mem_filter.mp hnsd.1
      have hnlt : n < N := Finset.mem_range.mp hnA.1
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hn_notB : n ∉ B := by
        intro hB
        exact hnsd.2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnlt.le⟩, hB⟩)
      have hgn_gt : (n : ℝ) ^ b < (g n : ℝ) := by
        by_contra hle
        push Not at hle
        exact hn_notB ⟨hnA.2.1.le, hle⟩
      exact ⟨hn1, hnlt, hgn_gt, hnA.2.2⟩
    have hE2_img : E2.image g ⊆ Finset.Icc 1 ⌊(N : ℝ) ^ b⌋₊ := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hn1, hnlt, hlo, hhi⟩ := hE2_bounds n hn
      have h1lt : (1 : ℝ) < (g n : ℝ) := by
        have h1le : (1 : ℝ) ≤ (n : ℝ) ^ b := Real.one_le_rpow (by exact_mod_cast hn1) hb.le
        exact lt_of_le_of_lt h1le hlo
      have hleN : (g n : ℝ) ≤ (N : ℝ) ^ b := by
        have hstep : ((n + 1 : ℕ) : ℝ) ^ b ≤ (N : ℝ) ^ b :=
          Real.rpow_le_rpow (Nat.cast_nonneg (n + 1)) (by exact_mod_cast hnlt) hb.le
        exact le_trans hhi.le hstep
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h1lt.le, Nat.le_floor hleN⟩
    have hE2_inj : Set.InjOn g (E2 : Set ℕ) := by
      intro n1 hn1 n2 hn2 hgeq
      obtain ⟨_, _, hlo1, hhi1⟩ := hE2_bounds n1 hn1
      obtain ⟨_, _, hlo2, hhi2⟩ := hE2_bounds n2 hn2
      rcases lt_trichotomy n1 n2 with hlt | heq | hgt
      · have hstep : ((n1 + 1 : ℕ) : ℝ) ^ b ≤ (n2 : ℝ) ^ b :=
          Real.rpow_le_rpow (Nat.cast_nonneg (n1 + 1)) (by exact_mod_cast hlt) hb.le
        have : (g n1 : ℝ) < (g n2 : ℝ) := lt_trans (lt_of_lt_of_le hhi1 hstep) hlo2
        rw [hgeq] at this
        exact absurd this (lt_irrefl _)
      · exact heq
      · have hstep : ((n2 + 1 : ℕ) : ℝ) ^ b ≤ (n1 : ℝ) ^ b :=
          Real.rpow_le_rpow (Nat.cast_nonneg (n2 + 1)) (by exact_mod_cast hgt) hb.le
        have : (g n2 : ℝ) < (g n1 : ℝ) := lt_trans (lt_of_lt_of_le hhi2 hstep) hlo1
        rw [hgeq] at this
        exact absurd this (lt_irrefl _)
    have hE2_card : (E2.card : ℝ) ≤ (N : ℝ) ^ b := by
      have hle : E2.card ≤ ⌊(N : ℝ) ^ b⌋₊ := by
        calc
          E2.card = (E2.image g).card := (Finset.card_image_of_injOn hE2_inj).symm
          _ ≤ (Finset.Icc 1 ⌊(N : ℝ) ^ b⌋₊).card := Finset.card_le_card hE2_img
          _ = ⌊(N : ℝ) ^ b⌋₊ := by simp [Nat.card_Icc]
      exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) b))
    have hdiff_le : FA.card ≤ FB.card + E2.card + 1 := by
      have h1 : FA.card ≤ (FA \ FB).card + FB.card := by
        have hadd := Finset.card_sdiff_add_card_inter FA FB
        have hinter : (FA ∩ FB).card ≤ FB.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have h2 : (FA \ FB).card ≤ E2.card + 1 := by
        by_cases h0 : 0 ∈ FA \ FB
        · have he := Finset.card_erase_add_one h0
          dsimp only [E2]
          omega
        · rw [show E2 = FA \ FB from Finset.erase_eq_of_notMem h0]
          omega
      omega
    have hdiff_r : (FA.card : ℝ) ≤ (FB.card : ℝ) + (E2.card : ℝ) + 1 := by exact_mod_cast hdiff_le
    linarith

end OMA.P_erdos_928_R1_H1

theorem OMA.solution : OMA.R_erdos_928_R1.H1 :=
  OMA.P_erdos_928_R1_H1.h1_proof
