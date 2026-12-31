import OMAReductions.R_Erdos770_erdos_770_parts_iii_R1_H1_R1_H1_R1

-- Step Erdos770.erdos_770.parts.iii.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos770.erdos_770.parts.iii.R1.H1.R1.H1.R1
-- Credit: @op200
-- H1 := ∀ q : ℕ, q ≤ 300 → q.Prime → 159902 < q → ∀ H : Subgroup (ZMod q)ˣ, H.index = 2 →     79951 ≤ Nat.card H →     ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ 21 / 5 * Real.log q ^ 2
-- The bounds q <= 300 and 159902 < q are incompatible.

theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_iii_R1_H1_R1_H1_R1.H1 := by
  intro q hq _ hlarge
  omega

