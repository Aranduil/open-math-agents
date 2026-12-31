import OMAReductions.R_oeis_a386928_R1_H3_R1_H2_R1_H1_R1

-- Step oeis-a386928.R1.H3.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a386928.R1.H3.R1.H2.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ n : ℕ, 210 < n → n ≤ 360 → n ≤ 87 → vals.getD (n-29) 0 = 2 →     Module.rank ℤ (E n).toAffine.Point ≤ 2

theorem OMA.solution : OMA.R_oeis_a386928_R1_H3_R1_H2_R1_H1_R1.H2 := λ n ↦ by lia
