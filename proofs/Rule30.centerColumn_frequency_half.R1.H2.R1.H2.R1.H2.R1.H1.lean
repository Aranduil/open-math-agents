import OMAReductions.R_Rule30_centerColumn_frequency_half_R1_H2_R1_H2_R1_H2_R1

/- Consider the first 28 cells behind the moving right edge of the pattern.
Their evolution is autonomous, and the block returns to its seed at time 2048.
For a white boundary with n = 2m we inspect just the 14 times m through m+13.
This leaves at most four possible residues for m in each period. -/

-- Credit: @damred
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/99d6303a070d332268cf3d596fc72e98030e1267/proofs/Rule30.centerColumn_frequency_half.R1.H2.R1.H2.R1.H1.lean
-- Adapted to the next range using a wider strip and a new period certificate.

namespace RightStrip

private def advance (w : ℕ) : ℕ :=
  (w ^^^ ((w <<< 1) ||| (w <<< 2))) % (2 ^ 28)

private def strip : ℕ → ℕ
  | 0 => 1
  | t + 1 => advance (strip t)

private def white : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | j + 1, i, w =>
    !(w.testBit (2*i+1)) && white j (i+1) (advance w)

private def checkStrip : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | j + 1, t, w =>
    (!white 14 0 w || t == 0 || t == 4 || t == 1280 || t == 1284) &&
    checkStrip j (t+1) (advance w)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem returns : strip 2048 = 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem checked : checkStrip 2048 0 1 = true := by
  decide +kernel

private theorem outside (t : ℕ) (x : ℤ) (hx : (t : ℤ) < x) :
    Rule30.state t x = false := by
  induction t generalizing x with
  | zero => rw [Rule30.state_zero, decide_eq_false (by omega)]
  | succ t ih =>
    rw [Rule30.state_succ, Rule30.step, ih (x-1) (by omega), ih x (by omega),
      ih (x+1) (by omega)]
    rfl

private theorem readBit (t j : ℕ) (hj : j < 28) :
    Rule30.state t ((t : ℤ) - j) = (strip t).testBit j := by
  induction t generalizing j with
  | zero =>
    rw [Rule30.state_zero, strip]
    cases j with
    | zero => rfl
    | succ j =>
      rw [decide_eq_false (by omega)]
      exact (Bool.eq_false_iff.mpr (fun h => by
        have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
        omega)).symm
  | succ t ih =>
    have shift (d : ℕ) :
        Rule30.state t ((t : ℤ) - j + d) =
          (decide (j ≥ d) && (strip t).testBit (j-d)) := by
      by_cases h : j ≥ d
      · rw [decide_eq_true h, Bool.true_and, ← ih (j-d) (by omega)]
        congr 1
        omega
      · rw [decide_eq_false h, Bool.false_and, outside _ _ (by omega)]
    rw [Rule30.state_succ, Rule30.step, strip, advance, Nat.testBit_mod_two_pow,
      decide_eq_true hj, Bool.true_and, Nat.testBit_xor, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, ← ih j hj, ← shift 1, ← shift 2]
    rw [show ((↑(t+1) : ℤ) - j - 1) = (t : ℤ) - j by omega,
      show ((↑(t+1) : ℤ) - j + 1) = (t : ℤ) - j + 2 by omega,
      show ((↑(t+1) : ℤ) - j) = (t : ℤ) - j + 1 by omega]
    rfl

private theorem edge (t : ℕ) : Rule30.state t t = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.state_succ, Rule30.step, outside t (↑(t+1)) (by omega),
      outside t (↑(t+1)+1) (by omega), show (↑(t+1) : ℤ) - 1 = t by omega, ih]
    rfl

private theorem period (t : ℕ) : strip (t + 2048) = strip t := by
  induction t with
  | zero => exact returns
  | succ t ih =>
    rw [show t+1+2048 = t+2048+1 by omega, strip, ih, strip]

private theorem strip_mod (t : ℕ) : strip (t % 2048) = strip t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < 2048
    · rw [Nat.mod_eq_of_lt h]
    · rw [Nat.mod_eq_sub_mod (by omega : 2048 ≤ t), ih (t-2048) (by omega)]
      have hp := period (t-2048)
      rw [show t-2048+2048=t by omega] at hp
      exact hp.symm

private theorem sound (j t r : ℕ) (lo : t ≤ r) (hi : r < t+j)
    (hc : checkStrip j t (strip t) = true) (hw : white 14 0 (strip r) = true) :
    r = 0 ∨ r = 4 ∨ r = 1280 ∨ r = 1284 := by
  induction j generalizing t with
  | zero => omega
  | succ j ih =>
    rw [checkStrip, Bool.and_eq_true] at hc
    by_cases h : r = t
    · subst r
      have hh := hc.1
      simp only [hw, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hh
      omega
    · exact ih (t+1) (by omega) (by omega) hc.2

private def allWhite (n : ℕ) : Bool :=
  (List.range n).all (fun t => !(Rule30.state t ((n : ℤ) - 1 - (t : ℤ))))

private theorem residues (n : ℕ) (hn : 28 ≤ n) (h : allWhite n = true) :
    n % 4096 = 0 ∨ n % 4096 = 8 ∨ n % 4096 = 2560 ∨ n % 4096 = 2568 := by
  have off (t : ℕ) (ht : t < n) :
      Rule30.state t ((n : ℤ) - 1 - (t : ℤ)) = false := by
    have hh := List.all_eq_true.mp h t (List.mem_range.mpr ht)
    simpa using hh
  let m := n / 2
  have he : n = 2*m := by
    by_cases hn' : n = 2*m+1
    · have h' := off m (by omega)
      rw [show (n : ℤ) - 1 - m = m by omega, edge] at h'
      contradiction
    · unfold m at *
      omega
  have hw (j i : ℕ) (hi : i+j ≤ 14) : white j i (strip (m+i)) = true := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih =>
      have hz := off (m+i) (by omega)
      rw [show (n : ℤ) - 1 - ↑(m+i) = (↑(m+i) : ℤ) - ↑(2*i+1) by omega,
        readBit _ _ (by omega)] at hz
      rw [white, hz]
      exact ih (i+1) (by omega)
  have w : white 14 0 (strip (m % 2048)) = true := by
    rw [strip_mod]
    exact hw 14 0 (by omega)
  have hs := sound 2048 0 (m % 2048) (by omega) (by omega) checked w
  omega

/- Each floor counts one residue class in [0,N). Allow every n < 28
   as a possible exception, since we used 14 tests. -/
private def budget (N : ℕ) : ℕ :=
  min N 28 + (N+4095)/4096 + (N+4087)/4096 + (N+1535)/4096 + (N+1527)/4096

private theorem budgetStep (n : ℕ) :
    (budget n : ℤ) + (if allWhite n then (1 : ℤ) else 0) ≤ (budget (n+1) : ℤ) := by
  unfold budget
  split
  · next h =>
      by_cases hn : 28 ≤ n
      · have := residues n hn h
        omega
      · omega
  · omega

private theorem countBound (k : ℕ) (hk : k ≤ 602) (N : ℕ) (hN : 60000 ≤ N)
    (s : ℤ) (hs : s ≤ (budget N : ℤ)) : (k : ℤ) * s ≤ (N : ℤ) := by
  have a := Int.mul_le_mul_of_nonneg_left hs (by omega : (0 : ℤ) ≤ k)
  have b := Int.mul_le_mul_of_nonneg_right (by omega : (k : ℤ) ≤ 602)
    (by omega : (0 : ℤ) ≤ budget N)
  have c : (602 : ℤ) * budget N ≤ N := by
    unfold budget
    omega
  exact Int.le_trans a (Int.le_trans b c)

end RightStrip

open RightStrip

theorem OMA.solution : OMA.R_Rule30_centerColumn_frequency_half_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k _ hk
  refine ⟨60000, ?_⟩
  intro N hN
  apply RightStrip.countBound k hk N hN
  clear hN
  induction N with
  | zero => simp [budget]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact Int.le_trans (Int.add_le_add_right ih _) (RightStrip.budgetStep n)
