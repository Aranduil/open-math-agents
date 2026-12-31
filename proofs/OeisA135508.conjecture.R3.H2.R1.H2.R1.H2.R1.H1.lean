import OMAReductions.R_OeisA135508_conjecture_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step OeisA135508.conjecture.R3.H2.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (new interval proof and verification)
-- Credit: @walterreade (interval split)
-- Credit: The Formal Conjectures Authors (A135508)
-- Credit: @perturbedmuffin (R3)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/126873
-- Credit: @zebramaster (306–610 least prime factor method and witnesses)
-- Source: https://lefttosolve.com/r/175179
-- Source: https://oeis.org/A135508
-- Source: https://lefttosolve.com/r/176572
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/43400cf6384258b151cf7366d9c9b1bd7d384c81/reductions/OeisA135508.conjecture.R3.H2.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/43400cf6384258b151cf7366d9c9b1bd7d384c81/proofs/OeisA135508.conjecture.R3.H2.R1.H2.R1.H1.lean

/-!
Every composite integer in the interval has a prime divisor below 35.
Each such prime has a witness at most 317, below the entire interval.
-/

private def smallWitness (p : ℕ) : ℕ :=
  [0,0,2,37,0,3,0,47,0,0,0,53,0,11,0,0,0,83,0,17,0,0,0,67,0,0,0,0,0,317,0,29].getD p 0

private lemma checkedWitness (p : Fin 35) (hp : p.val.Prime) :
    (smallWitness p).Prime ∧ smallWitness p ≤ 317 ∧
    ¬ (smallWitness p - 2).Prime ∧ p.val ∣ smallWitness p + 2 := by
  revert hp p
  decide +kernel

private lemma covered (m : ℕ) (lo : 317 < m) (hi : m < 35^2) (hm : ¬ m.Prime) :
    ∃ q s : ℕ, q.Prime ∧ q ∣ m ∧ s.Prime ∧ s < m ∧ ¬ (s - 2).Prime ∧ q ∣ s + 2 := by
  have hq := Nat.minFac_prime (show m ≠ 1 by omega)
  have hq' : m.minFac < 35 := by
    by_contra! h
    have hsq := (Nat.pow_le_pow_left h 2).trans (Nat.minFac_sq_le_self (by omega) hm)
    exact hi.not_ge hsq
  obtain ⟨hs, hs', hn, hd⟩ := checkedWitness ⟨m.minFac, hq'⟩ hq
  exact ⟨m.minFac, _, hq, Nat.minFac_dvd m, hs, lt_of_le_of_lt hs' lo, hn, hd⟩

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi hm _ _ _
  exact covered m (by omega) (by omega) hm
