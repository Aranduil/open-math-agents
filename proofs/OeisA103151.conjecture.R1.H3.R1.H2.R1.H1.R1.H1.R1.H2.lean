import OMAReductions.R_OeisA103151_conjecture_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Data.Nat.Prime.Basic

-- Credit: @charlesbreeze (proof), @walterreade (parent reduction)
-- Source: https://lefttosolve.com/r/167145
-- Credit: The Formal Conjectures Authors (statement), @ihateSAS and @Alewawa (earlier reductions)
-- Source: https://oeis.org/A103151

private def smallPrime (n : ℕ) : Bool := decide (2 ≤ n ∧ n.minFac = n)

-- In the residual cases one of these five offsets suffices.
private def validSplit (t i : ℕ) : Bool :=
  decide (2 ≤ i ∧ i < t ∧ smallPrime (6 * i + 1) = true ∧ smallPrime (12 * (t - i) + 5) = true)

private def covered (p : ℕ) : Bool :=
  let t := p ^ 2 / 12
  decide (¬ smallPrime p = true ∨ p ^ 2 ≠ 12 * t + 1 ∨
    smallPrime (6 * t + 1) = true ∨ smallPrime (12 * t - 7) = true) ||
    [2, 3, 5, 6, 7].any (validSplit t)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
private theorem covered_small : (List.range' 151 150).all covered = true := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro p t hlo hp hp' he ht hu
  have hdiv : p ^ 2 / 12 = t := by omega
  have h := List.all_eq_true.mp covered_small p (List.mem_range'_1.mpr (by omega))
  simp only [covered, hdiv, Bool.or_eq_true, smallPrime, decide_eq_true_eq, ← Nat.prime_def_minFac] at h
  rcases h with (hn | hn | hn | hn) | good
  · exact (hn hp').elim
  · exact (hn he).elim
  · exact (ht hn).elim
  · exact (hu hn).elim
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp good
  simp only [validSplit, smallPrime, decide_eq_true_eq, ← Nat.prime_def_minFac] at hi
  exact ⟨i, t - i, by omega, hi.1, by omega, hi.2.2⟩
