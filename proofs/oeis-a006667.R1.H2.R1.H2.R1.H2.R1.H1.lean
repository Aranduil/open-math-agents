import OMAReductions.R_oeis_a006667_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a006667.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (new interval proof and verification)
-- Credit: @walterreade (interval split)
-- Credit: @Dugongue with Claude Code (claude-opus-5-5, statement)
-- Credit: @SultanovIlnur (301–600, cycle criterion)
-- Source: https://oeis.org/A006667
-- Source: https://lefttosolve.com/r/172870
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ea4ac291765ccc5f3be1d36264d2ae309b83301/reductions/oeis-a006667.R1.lean
-- Source: https://lefttosolve.com/r/177741
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ea4ac291765ccc5f3be1d36264d2ae309b83301/reductions/oeis-a006667.R1.H2.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ea4ac291765ccc5f3be1d36264d2ae309b83301/proofs/oeis-a006667.R1.H2.R1.H2.R1.H1.lean

open OMA.S_oeis_a006667

private def smallCycle (x : ℕ) := x = 1 ∨ x = 2 ∨ x = 4

private instance (x : ℕ) : Decidable (smallCycle x) := by
  unfold smallCycle
  infer_instance

private lemma stable {x : ℕ} (h : smallCycle x) (m : ℕ) :
    smallCycle (T^[m] x) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    generalize T^[m] x = z at ih ⊢
    rcases ih with rfl | rfl | rfl <;> decide

-- The least uniform time to enter the cycle in this interval is 179.
private theorem during (u : Fin 6) : ∀ v : Fin 100,
    smallCycle (T^[179] (601 + 100*u.val + v.val)) := by
  fin_cases u <;> decide +kernel

private theorem sharp : ¬ smallCycle (T^[178] 1161) := by decide +kernel

theorem cycle_from_179 {n j : ℕ} (hn : 600 < n) (hu : n ≤ 1200)
    (hj : 179 ≤ j) : T^[j] n = 1 ∨ T^[j] n = 2 ∨ T^[j] n = 4 := by
  let u : Fin 6 := ⟨(n-601)/100, by omega⟩
  let v : Fin 100 := ⟨(n-601)%100, by omega⟩
  have h := during u v
  rw [show 601+100*u.val+v.val=n by dsimp [u,v]; omega] at h
  have h' := stable h (j-179)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj] at h'
  exact h'

theorem OMA.solution : OMA.R_oeis_a006667_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n j hn hu hn' h _
  have he : 2^n ≤ 2^(j+5) :=
    (Nat.pow_le_pow_left (show 2 ≤ 6 by decide) n).trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0 < n)).trans h)
  have hj : n ≤ j+5 := by
    by_contra! hlt
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt).not_ge he
  have hc := cycle_from_179 (j := j) hn hu (by omega)
  omega
