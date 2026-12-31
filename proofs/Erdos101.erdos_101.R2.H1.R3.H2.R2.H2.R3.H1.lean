import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3

-- Shorter proof (the first solve keeps its credit, @DPS0340): every counted line passes through some b in B
-- and a second point x of T, so it is line[b, x]; there are at most |B| * |T| such lines.

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3.H1 := by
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
