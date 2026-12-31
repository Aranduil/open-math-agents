import OMAReductions.R_oeis_a284024_R2_H3_R2

/-!
Pack the lattice into bits of a natural number with stride 67.
On the shrinking square of radius 32 - t each neighbour is still
represented at the previous time, so no boundary rule is needed.
Rule 782 lights a site with one or four live neighbours, and retains
its old value when there are none. The Boolean circuit below applies
that rule in parallel, with its truth table checked in the kernel.
-/

open OMA.S_oeis_a284024 (cell)

private def indexOf (i j : ℤ) : ℕ := (i + 33).toNat + 67 * (j + 33).toNat

private def without (a b : ℕ) := a ^^^ (a &&& b)

private def updateBits (c e w n s : ℕ) : ℕ :=
  without (e ^^^ w) (n ||| s) ||| without (n ^^^ s) (e ||| w) |||
    (e &&& w &&& n &&& s) ||| without c (e ||| w ||| n ||| s)

private def board : ℕ → ℕ
  | 0 => 2 ^ 2244
  | t + 1 =>
    let a := board t
    updateBits a (a >>> 1) (a <<< 1) (a >>> 67) (a <<< 67)

private theorem oneBit (c e w n s k : ℕ) :
    (updateBits c e w n s).testBit k = (782 : ℕ).testBit ((c.testBit k).toNat +
      2 * ((e.testBit k).toNat + (w.testBit k).toNat +
        (n.testBit k).toNat + (s.testBit k).toNat)) := by
  simp only [updateBits, without, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  cases c.testBit k <;> cases e.testBit k <;> cases w.testBit k <;>
    cases n.testBit k <;> cases s.testBit k <;> decide +kernel

private theorem represents (t : ℕ) (i j : ℤ)
    (hi : -32 + (t : ℤ) ≤ i ∧ i ≤ 32 - (t : ℤ))
    (hj : -32 + (t : ℤ) ≤ j ∧ j ≤ 32 - (t : ℤ)) :
    cell 782 t i j = (board t).testBit (indexOf i j) := by
  induction t generalizing i j with
  | zero =>
    rw [cell, board, Nat.testBit_two_pow]
    have he : i = 0 ∧ j = 0 ↔ 2244 = indexOf i j := by
      unfold indexOf
      omega
    simp only [he]
  | succ t ih =>
    have h₁ : indexOf i j ≥ 1 := by unfold indexOf; omega
    have h₂ : indexOf i j ≥ 67 := by unfold indexOf; omega
    rw [cell, board, oneBit, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, decide_eq_true h₁,
      decide_eq_true h₂, Bool.true_and, Bool.true_and]
    rw [show 1 + indexOf i j = indexOf (i + 1) j by unfold indexOf; omega,
        show indexOf i j - 1 = indexOf (i - 1) j by unfold indexOf; omega,
        show 67 + indexOf i j = indexOf i (j + 1) by unfold indexOf; omega,
        show indexOf i j - 67 = indexOf i (j - 1) by unfold indexOf; omega]
    dsimp only
    rw [ih i j (by omega) (by omega), ih (i + 1) j (by omega) (by omega),
      ih (i - 1) j (by omega) (by omega), ih i (j + 1) (by omega) (by omega),
      ih i (j - 1) (by omega) (by omega)]

theorem OMA.solution : OMA.R_oeis_a284024_R2_H3_R2.H1 := by
  unfold OMA.R_oeis_a284024_R2_H3_R2.H1
  simp only [represents 27 3 0 (by decide) (by decide),
    represents 27 2 1 (by decide) (by decide), represents 27 3 2 (by decide) (by decide),
    represents 27 4 1 (by decide) (by decide), represents 27 3 3 (by decide) (by decide),
    represents 27 1 0 (by decide) (by decide), represents 27 4 3 (by decide) (by decide),
    represents 27 5 2 (by decide) (by decide)]
  decide +kernel
