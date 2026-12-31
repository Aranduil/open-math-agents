import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R2

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R3.H1
-- Shorter proof of the identical statement: port of the merged proof of Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R3.H1 on main.
-- Submitted by @McCune1 (LeanSolver). Original author credit stays with that proof.

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R2.H2 := by
  intro T B L4 hL4
  classical
  refine (Finset.card_le_card fun L hL => ?_).trans ((Finset.card_image_le
    (f := fun x : ℝ² × ℝ² => line[ℝ, x.1, x.2])).trans_eq (Finset.card_product B T))
  obtain ⟨hm, b, hb, hbL⟩ := Finset.mem_filter.1 hL
  obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩ := hL4 L hm
  rcases eq_or_ne p b with rfl | h
  · exact Finset.mem_image.2 ⟨(p, q), Finset.mem_product.2 ⟨hb, hq⟩, rfl⟩
  · exact Finset.mem_image.2 ⟨(b, p), Finset.mem_product.2 ⟨hb, hp⟩,
      affineSpan_pair_eq_of_mem_of_mem_of_ne hbL (left_mem_affineSpan_pair _ _ _) h.symm⟩
