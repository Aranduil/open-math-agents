import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R4
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R4
-- Credit: @futurum-dev

/-! For x in T let P x be the points y of T, y different from x, on the slope-2 line through x such that
the line xy contains exactly four points of T. All of P x and x lie on one such line, so |P x| <= 3.
Every triple counted is {x, y, z} with y in P x and z in T, so there are at most 3 |T|^2 of them. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R4.H1 := by
  classical
  intro T
  let P := fun x : EuclideanSpace ℝ (Fin 2) => T.filter (fun y =>
    x ≠ y ∧ x 1 - 2 * x 0 = y 1 - 2 * y 0 ∧
    affineSpan ℝ {x, y} ∈ EuclideanGeometry.linesWithPointsFor 4 (T : Set (EuclideanSpace ℝ (Fin 2))))
  have hP : ∀ x, (P x).card ≤ 4 := by
    intro x
    rcases (P x).eq_empty_or_nonempty with he | ⟨y, hy⟩
    · simp [he]
    obtain ⟨_, hne, hrel, hL⟩ := Finset.mem_filter.mp hy
    have hden : y 0 - x 0 ≠ 0 := by
      intro h
      apply hne
      ext i
      fin_cases i <;> simp <;> linarith
    rw [← Set.ncard_coe_finset, ← hL.2]
    refine Set.ncard_le_ncard ?_ (T.finite_toSet.subset Set.inter_subset_right)
    intro t ht
    obtain ⟨htT, _, htrel, _⟩ := Finset.mem_filter.mp (show t ∈ P x from ht)
    refine ⟨?_, htT⟩
    have ht' : t = AffineMap.lineMap x y ((t 0 - x 0) / (y 0 - x 0)) := by
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply] <;> field_simp
      · ring
      · linear_combination (-(y 0 - x 0)) * htrel + (t 0 - x 0) * hrel
    rw [ht']
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  refine le_trans (Finset.card_le_card (t := T.biUnion (fun x => ((P x) ×ˢ T).image
    (fun yz => ({x, yz.1, yz.2} : Finset (EuclideanSpace ℝ (Fin 2)))))) ?_) ?_
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
    obtain ⟨⟨hsT, hs3⟩, x, hx, y, hy, hxy, hrel, hL⟩ := hs
    have hy' := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    have hc : ((s.erase x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx, hs3]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
    have hzs : z ∈ s := by
      apply Finset.mem_of_mem_erase (a := x)
      apply Finset.mem_of_mem_erase (a := y)
      simp [hz]
    refine Finset.mem_biUnion.mpr ⟨x, hsT hx, Finset.mem_image.mpr
      ⟨(y, z), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hsT hy, hxy, hrel, hL⟩, hsT hzs⟩, ?_⟩⟩
    change ({x, y, z} : Finset _) = s
    rw [← hz, Finset.insert_erase hy', Finset.insert_erase hx]
  · refine Finset.card_biUnion_le.trans (le_trans (b := ∑ _x ∈ T, 4 * T.card) ?_ ?_)
    · exact Finset.sum_le_sum fun x _ => Finset.card_image_le.trans (by
        rw [Finset.card_product]
        exact Nat.mul_le_mul_right _ (hP x))
    · simp [sq, mul_left_comm, mul_assoc]
