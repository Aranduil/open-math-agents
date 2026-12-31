import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R2

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R2.H1.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R2.H1.R2
-- Credit: @HomelessNoodles
-- H2 := ∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),   (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →   (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card

/-
Every line L of L4 is the affine span of two distinct points p, q of T. If L also contains a point
b of B, then one of p, q (call it t) differs from b, and the line through the two distinct points
b, t of L is L itself. So the lines counted on the left all lie in the image of B x T under
(b, t) mapsto the affine span of b and t, which has at most |B| |T| elements.
-/

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R2.H2 := by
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
