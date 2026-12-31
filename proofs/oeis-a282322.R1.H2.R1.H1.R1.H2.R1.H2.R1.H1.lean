import OMAReductions.R_oeis_a282322_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a282322.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a282322.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → 7 < p → p % 3 = 1 → p % 5 = 3 →     ¬ (p-2).Prime → 97 < (p-2).minFac →     ((p-2)/(p-2).minFac).Prime → p ∈ Set.range a135508

theorem OMA.solution : OMA.R_oeis_a282322_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi _ _ _ _ hcomp hmin _
  have hsq : 98 ^ 2 ≤ p - 2 :=
    (Nat.pow_le_pow_left (show 98 ≤ (p - 2).minFac from hmin) 2).trans
      (Nat.minFac_sq_le_self (by omega) hcomp)
  omega
