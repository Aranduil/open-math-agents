import OMAReductions.R_Erdos375_erdos_375_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @walterreade (parent)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos375.erdos_375.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ae323ee1fdedfa778fa59ac69e7334a1f3bebb4e/reductions/Erdos375.erdos_375.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean
-- Source: https://lefttosolve.com/r/169064#reductions/Erdos375.erdos_375.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean

open Finset

-- At a prime offset j the gap condition forces k ≤ j.  Check a larger set
-- of offsets, allowing every prime strictly below j in place of P.
private def offsets (n j : ℕ) : Finset ℕ :=
  (range j).filter fun i => (n + i + 1).primeFactors ⊆ range j

private def gapBound (n : ℕ) : Bool :=
  (List.range 32).any fun j =>
    decide (2 ≤ n + j + 1 ∧ (n + j + 1).minFac = n + j + 1) && decide ((offsets n j).card ≤ 4)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem checkedGaps : (List.range' 603 602).all gapBound = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos375_erdos_375_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hn' k _ _ gap a D hD P hcard hP _ _
  have hrow := List.all_eq_true.mp checkedGaps n (List.mem_range'_1.mpr (by omega))
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hrow
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  have hkj : k ≤ j := le_of_not_gt fun hjk => gap j hjk (Nat.prime_def_minFac.mpr hj.1)
  refine le_trans (Finset.card_le_card ?_) (le_trans hj.2 hcard)
  intro i hi
  obtain ⟨hi, hsub⟩ := mem_filter.mp hi
  rw [mem_Icc] at hi
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
  intro p hp
  exact mem_range.mpr (lt_of_le_of_lt (hP p (hsub hp)).2 (by omega))
