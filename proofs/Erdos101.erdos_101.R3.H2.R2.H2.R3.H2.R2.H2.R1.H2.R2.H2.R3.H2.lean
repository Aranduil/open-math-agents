import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R3

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R2.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R2.H2.R3
-- Credit: @ProprietorIvan
-- H2 := ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),     (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →     12 * A.card ≤ S.card * (S.card - 1)

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R3.H2 := by
  intro S A hA
  have hc : ∀ L ∈ A, (S.filter (· ∈ L)).card = 4 := fun L hL => by
    rw [← (hA L hL).2, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [and_comm]
  have h1 : ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card :=
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _).trans
      ((sum_congr rfl hc).trans (by simp [mul_comm]))
  calc 12 * A.card = ∑ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card := by
        rw [← mul_sum, h1]
        omega
    _ ≤ ∑ p ∈ S, (S.card - 1) := sum_le_sum fun p hp => by
        have := card_mul_le_card_mul (fun (L : AffineSubspace ℝ ℝ²) (q : ℝ²) => q ∈ L)
          (s := A.filter (p ∈ ·)) (t := S.erase p) (m := 3) (n := 1)
          (fun L hL => by
            obtain ⟨hLA, hpL⟩ := mem_filter.1 hL
            rw [bipartiteAbove, filter_erase, card_erase_of_mem (mem_filter.2 ⟨hp, hpL⟩),
              hc L hLA])
          (fun q hq => card_le_one.2 fun L1 h1 L2 h2 => by
            simp only [bipartiteBelow, mem_filter] at h1 h2
            obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hA L1 h1.1.1
            obtain ⟨⟨c, _, d, _, _, rfl⟩, _⟩ := hA L2 h2.1.1
            rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne h1.1.2 h1.2 (ne_of_mem_erase hq).symm,
              affineSpan_pair_eq_of_mem_of_mem_of_ne h2.1.2 h2.2 (ne_of_mem_erase hq).symm])
        rw [card_erase_of_mem hp] at this
        omega
    _ = _ := by simp
