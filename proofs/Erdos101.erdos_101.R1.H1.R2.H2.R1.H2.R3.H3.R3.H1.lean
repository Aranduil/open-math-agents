-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R3.H3.R3.H1
-- Credit: @filandra (clone of merged proof of Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R2.H3.R3.H1)

import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R3_H3_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R2.H3.R3.H1
-- Credit: @dogaozden

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

open Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R3_H3_R3.H1 := by
  intro S _ A hA p hp
  have := card_mul_le_card_mul (fun (L : AffineSubspace ℝ ℝ²) (q : ℝ²) => q ∈ L)
    (s := A.filter (p ∈ ·)) (t := S.erase p) (m := 3) (n := 1)
    (fun L hL => by
      obtain ⟨hLA, hpL⟩ := mem_filter.1 hL
      rw [bipartiteAbove, filter_erase, card_erase_of_mem (mem_filter.2 ⟨hp, hpL⟩),
        show (S.filter (· ∈ L)).card = 4 by
          rw [← (hA L hLA).2, ← Set.ncard_coe_finset]
          congr 1
          ext x
          simp [and_comm]])
    (fun q hq => card_le_one.2 fun L1 h1 L2 h2 => by
      simp only [bipartiteBelow, mem_filter] at h1 h2
      obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hA L1 h1.1.1
      obtain ⟨⟨c, _, d, _, _, rfl⟩, _⟩ := hA L2 h2.1.1
      rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne h1.1.2 h1.2 (ne_of_mem_erase hq).symm,
        affineSpan_pair_eq_of_mem_of_mem_of_ne h2.1.2 h2.2 (ne_of_mem_erase hq).symm])
  rw [card_erase_of_mem hp] at this
  have := card_pos.2 ⟨p, hp⟩
  omega
