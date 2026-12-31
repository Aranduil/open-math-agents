import OMAReductions.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @GusEllerm

/-
Proof of `opg-partition-of-a-cubic-3-connected-graphs-into-paths-of-length-2.R1.H2.R1.H1.R1.H2.R1.H1`:
Expand the character sum over `z = (d, T)`, exchange summation with `c : A → ZMod 3`, factor
across `j : A`, and evaluate each factor by additive character orthogonality on `ZMod 3`.
-/

open Finset in
theorem OMA.solution :
    OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro V A _ _ _ _ N B s χ hχ
  have hp : χ.IsPrimitive := .of_ne_one fun h => hχ.ne one_ne_zero (by simp [h])
  have key (z : (V → A) × Finset V) :
      ∑ c : A → ZMod 3, (∏ i, χ (c (z.1 i))) * ∏ i ∈ z.2, ∏ j ∈ N i, χ (-c j) =
      if ∀ j, #{i | z.1 i = j} % 3 = #{i ∈ z.2 | j ∈ N i} % 3 then 3 ^ Fintype.card A else 0 := by
    trans ∏ j, ∑ x : ZMod 3, χ (x * (#{i | z.1 i = j} - #{i ∈ z.2 | j ∈ N i}))
    · rw [Fintype.prod_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [← prod_fiberwise_of_maps_to' (fun i _ => mem_univ (z.1 i)) (χ <| c ·),
        prod_comm' (t' := univ) (s' := fun j => {i ∈ z.2 | j ∈ N i}) (by simp), ← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      simp only [prod_const, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
      congr 1
      simp
      ring
    · simp [AddChar.sum_mulShift _ hp, Fintype.prod_ite_zero, sub_eq_zero, ZMod.natCast_eq_natCast_iff']
  simp_rw [prod_univ_sum, sum_mul_sum, ← sum_product' (Fintype.piFinset N)]
  rw [sum_comm, sum_congr rfl fun z _ => key z, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
