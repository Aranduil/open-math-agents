import OMAReductions.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1_H2_R1_H1_R1.H1
  intro V _ _ A _ _ N B s χ hχ hne
  have hchar : ∀ y : ZMod 3, y ≠ 0 → (∑ x : ZMod 3, χ (y * x)) = 0 := by
    intro y hy
    have hshift : χ y * (∑ x : ZMod 3, χ (y * x)) = ∑ x : ZMod 3, χ (y * x) := by
      rw [Finset.mul_sum]
      have h1 : ∀ x : ZMod 3, χ y * χ (y * x) = χ (y * (1 + x)) := by
        intro x
        rw [← AddChar.map_add_eq_mul, mul_add, mul_one]
      simp_rw [h1]
      exact Equiv.sum_comp (Equiv.addLeft (1 : ZMod 3)) (fun x => χ (y * x))
    have hne1 : χ y ≠ 1 := by
      intro h
      exact hy (hχ (h.trans (AddChar.map_zero_eq_one χ).symm))
    have hmul : (χ y - 1) * (∑ x : ZMod 3, χ (y * x)) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)
  have hexpand :
      (∑ c : A → ZMod 3, (∏ i, ∑ j ∈ N i, χ (c j)) *
        ∑ T ∈ B.powersetCard s, ∏ i ∈ T, ∏ j ∈ N i, χ (-c j)) =
      ∑ d ∈ Fintype.piFinset N, ∑ T ∈ B.powersetCard s,
        ∑ c : A → ZMod 3, (∏ i, χ (c (d i))) * (∏ i ∈ T, ∏ j ∈ N i, χ (-c j)) := by
    have hstep : ∀ c : A → ZMod 3,
        (∏ i, ∑ j ∈ N i, χ (c j)) * (∑ T ∈ B.powersetCard s, ∏ i ∈ T, ∏ j ∈ N i, χ (-c j)) =
        ∑ d ∈ Fintype.piFinset N, ∑ T ∈ B.powersetCard s,
          (∏ i, χ (c (d i))) * (∏ i ∈ T, ∏ j ∈ N i, χ (-c j)) := by
      intro c
      rw [Finset.prod_univ_sum, Finset.sum_mul_sum]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
  rw [hexpand] at hne
  obtain ⟨d, hd, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨T, hT, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
  refine ⟨d, T, Fintype.mem_piFinset.mp hd, (Finset.mem_powersetCard.mp hT).1,
    (Finset.mem_powersetCard.mp hT).2, ?_⟩
  let y : A → ZMod 3 := fun j =>
    ((Finset.univ.filter fun i => d i = j).card : ZMod 3) -
      ((T.filter fun i => j ∈ N i).card : ZMod 3)
  have hinner : ∀ c : A → ZMod 3,
      (∏ i, χ (c (d i))) * (∏ i ∈ T, ∏ j ∈ N i, χ (-c j)) = ∏ j : A, χ (y j * c j) := by
    intro c
    have hsum1 : ∑ i : V, c (d i) =
        ∑ j : A, ((Finset.univ.filter fun i => d i = j).card : ZMod 3) * c j := by
      calc ∑ i : V, c (d i)
          = ∑ i : V, ∑ j : A, if d i = j then c j else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp
        _ = ∑ j : A, ∑ i : V, if d i = j then c j else 0 := Finset.sum_comm
        _ = ∑ j : A, ((Finset.univ.filter fun i => d i = j).card : ZMod 3) * c j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ i ∈ T, ∑ j ∈ N i, (-c j) =
        ∑ j : A, -(((T.filter fun i => j ∈ N i).card : ZMod 3) * c j) := by
      calc ∑ i ∈ T, ∑ j ∈ N i, (-c j)
          = ∑ i ∈ T, ∑ j : A, if j ∈ N i then -c j else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ j : A, ∑ i ∈ T, if j ∈ N i then -c j else 0 := Finset.sum_comm
        _ = ∑ j : A, -(((T.filter fun i => j ∈ N i).card : ZMod 3) * c j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_neg]
    have hmap_sum : ∀ {ι : Type} [DecidableEq ι] (u : Finset ι) (f : ι → ZMod 3),
        χ (∑ i ∈ u, f i) = ∏ i ∈ u, χ (f i) := by
      intro ι _ u f
      induction u using Finset.induction_on with
      | empty => simp [AddChar.map_zero_eq_one]
      | insert a u ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
    have hp1 : (∏ i : V, χ (c (d i))) = χ (∑ i : V, c (d i)) := (hmap_sum Finset.univ _).symm
    have hp2 : (∏ i ∈ T, ∏ j ∈ N i, χ (-c j)) = χ (∑ i ∈ T, ∑ j ∈ N i, (-c j)) := by
      simp_rw [← hmap_sum]
    rw [hp1, hp2, ← AddChar.map_add_eq_mul, hsum1, hsum2, ← Finset.sum_add_distrib, hmap_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    dsimp only [y]
    ring
  have hprod : (∑ c : A → ZMod 3, (∏ i, χ (c (d i))) * (∏ i ∈ T, ∏ j ∈ N i, χ (-c j))) =
      ∏ j : A, ∑ x : ZMod 3, χ (y j * x) := by
    simp_rw [hinner]
    exact (Fintype.prod_sum (fun j x => χ (y j * x))).symm
  rw [hprod] at hne2
  intro j
  have hfj : (∑ x : ZMod 3, χ (y j * x)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hne2 j (Finset.mem_univ j)
  have hyj : y j = 0 := by
    by_contra hne0
    exact hfj (hchar (y j) hne0)
  have heq : ((Finset.univ.filter fun i => d i = j).card : ZMod 3) =
      ((T.filter fun i => j ∈ N i).card : ZMod 3) := sub_eq_zero.mp hyj
  have hval := congrArg ZMod.val heq
  simpa [ZMod.val_natCast] using hval
