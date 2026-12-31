-- oeis-a152930.R1.H1: with m = l = 2, aa = 8, bb = 15, cc = 9, dd = 17, so lambda and delta are the roots
-- of x^2 - 25x + 1 (sum 25, product dd*aa - bb*cc = 1), which gives the recurrence.
import OMAReductions.R_oeis_a152930_R1
import Mathlib
open Real

open OMA.S_oeis_a152930

namespace OMA.P_a152930

theorem vals : aa 2 2 = 8 ∧ bb 2 2 = 15 ∧ cc 2 2 = 9 ∧ dd 2 2 = 17 := by
  norm_num [aa, bb, cc, dd, lucR, fibR, Nat.fib_add_two]

theorem roots : lamb 2 2 ^ 2 = 25 * lamb 2 2 - 1 ∧ delt 2 2 ^ 2 = 25 * delt 2 2 - 1 := by
  obtain ⟨ha, hb, hc, hd⟩ := vals
  have hs : sqrt 621 ^ 2 = 621 := sq_sqrt (by norm_num)
  constructor <;> simp only [lamb, delt, ha, hb, hc, hd] <;>
    rw [show ((17 : ℝ) - 8) ^ 2 + 4 * 15 * 9 = 621 by norm_num] <;>
    linear_combination (1 / 4 : ℝ) * hs

theorem rec2 (n : ℕ) (hn : 3 ≤ n) : a n = 25 * a (n - 1) - a (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  obtain ⟨hl, hd⟩ := roots
  simp only [a, show k + 3 - 2 = k + 1 by omega,
    if_neg (show k + 3 ≠ 0 by omega), if_neg (show k + 2 ≠ 0 by omega), if_neg (show k + 1 ≠ 0 by omega),
    show k + 3 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
  linear_combination (RR 2 2 * lamb 2 2 ^ k) * hl + (SS 2 2 * delt 2 2 ^ k) * hd

end OMA.P_a152930

theorem OMA.solution : OMA.R_oeis_a152930_R1.H1 := OMA.P_a152930.rec2
