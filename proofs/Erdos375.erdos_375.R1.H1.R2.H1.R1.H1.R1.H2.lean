import OMAReductions.R_Erdos375_erdos_375_R1_H1_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @charlesbreeze (proof), @walterreade (parent reduction)
-- Source: https://lefttosolve.com/r/167128
-- Source: https://www.erdosproblems.com/375

-- A sparse list of overlapping prime windows covers the whole interval.
private def inWindow (p t : ℕ) : Bool :=
  decide (p < t ∧ t ≤ p + p.sqrt + 1 ∧ 2 ≤ t ∧ t.minFac = t)

private def witness (p : ℕ) : Bool :=
  [163, 173, 181, 193, 199, 211, 223, 233, 241, 257, 271, 283, 293, 307].any (inWindow p)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem windows : (List.range' 151 150).all witness = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos375_erdos_375_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro p q hlo hhi _ _ _ _ _ hgap
  have hw := List.all_eq_true.mp windows p (List.mem_range'_1.mpr (by omega))
  unfold witness at hw
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp hw
  simp only [inWindow, decide_eq_true_eq, ← Nat.prime_def_minFac] at ht
  exact (le_of_not_gt fun h => hgap t ht.1 h ht.2.2).trans ht.2.1
