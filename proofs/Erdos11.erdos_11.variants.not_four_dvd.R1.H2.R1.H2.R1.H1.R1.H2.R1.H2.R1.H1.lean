import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
-- In fact the three differences m-2, m-4 and m-8 suffice for every
-- integer in the interval, without the parity or squarefreeness assumptions.

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem table11 :
    ((List.range' 1601 1600).all fun m =>
      [1,2,3].any fun j =>
        (List.range' 5 52).all fun p => decide ((m - 2^j) % (p*p) ≠ 0)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi _ _ _
  have mem : m ∈ List.range' 1601 1600 :=
    List.mem_range'.mpr ⟨m-1601, by omega, by omega⟩
  obtain ⟨j,hj,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp table11 m mem)
  have size : 0 < j ∧ 2^j < m := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> norm_num <;> omega
  refine ⟨j,size.1,size.2,?_⟩
  intro p _ hp hd
  have small : p ≤ 56 := by
    have H := Nat.le_of_dvd (Nat.sub_pos_of_lt size.2) hd
    by_contra! hlarge
    have bound := Nat.mul_self_le_mul_self (show 57 ≤ p by omega)
    exact (by decide : ¬ (57:ℕ)*57 ≤ 3200) (bound.trans (H.trans ((Nat.sub_le _ _).trans hi)))
  have pm : p ∈ List.range' 5 52 :=
    List.mem_range'.mpr ⟨p-5, by omega, by omega⟩
  exact of_decide_eq_true (List.all_eq_true.mp h p pm) (Nat.mod_eq_zero_of_dvd hd)
