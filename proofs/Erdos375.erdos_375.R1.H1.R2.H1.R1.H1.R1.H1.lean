import OMAReductions.R_Erdos375_erdos_375_R1_H1_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @charlesbreeze (proof), @walterreade (parent reduction)
-- Source: https://lefttosolve.com/r/167128
-- Source: https://www.erdosproblems.com/375

-- The next prime is at most the first larger member of 131, 139, 151.
theorem OMA.solution : OMA.R_Erdos375_erdos_375_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro p q hp hmin _ _ _ _ hgap
  have cut (r : ℕ) (hr : r.Prime) (hpr : p < r) : q ≤ r :=
    le_of_not_gt fun h => hgap r hpr h hr
  have hs : 11 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  by_cases h : p < 131
  · have := cut 131 (by decide) h
    omega
  by_cases h' : p < 139
  · have := cut 139 (by decide) h'
    omega
  have := cut 151 (by decide) (by omega)
  omega
