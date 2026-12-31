import OMAReductions.R_oeis_a375345_R1_H2_R1

-- Step oeis-a375345.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a375345.R1.H2.R1
-- Credit: @huurou

theorem OMA.solution : OMA.R_oeis_a375345_R1_H2_R1.H2 := by
  intro n m r _ _ hg hgr hbound hlate _
  have hsq : r * (r - 1) + r = r ^ 2 := by
    rw [pow_two, ← Nat.mul_succ, show (r - 1).succ = r by omega]
  omega
