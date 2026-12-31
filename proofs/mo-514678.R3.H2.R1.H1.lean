import OMAReductions.R_mo_514678_R3_H2_R1

-- Step mo-514678.R3.H2.R1.H1: hypothesis H1 of reduction mo-514678.R3.H2.R1
-- Credit: @nobody519

theorem OMA.solution : OMA.R_mo_514678_R3_H2_R1.H1 := by
  intro A U w
  calc
    ∑ B ∈ U.powerset, (-1 : ℤ) ^ B.card * ∑ z ∈ A \ B, w B z
      = ∑ B ∈ U.powerset, ∑ z ∈ A \ B, (-1 : ℤ) ^ B.card * w B z := by
          refine Finset.sum_congr rfl fun B _ => Finset.mul_sum ..
    _ = ∑ B ∈ U.powerset, ∑ z ∈ A, if z ∉ B then (-1 : ℤ) ^ B.card * w B z else 0 := by
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [Finset.sdiff_eq_filter, Finset.sum_filter]
    _ = ∑ z ∈ A, ∑ B ∈ U.powerset, if z ∉ B then (-1 : ℤ) ^ B.card * w B z else 0 := by
          exact Finset.sum_comm
    _ = ∑ z ∈ A, ∑ B ∈ (U.erase z).powerset, (-1 : ℤ) ^ B.card * w B z := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext B
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
