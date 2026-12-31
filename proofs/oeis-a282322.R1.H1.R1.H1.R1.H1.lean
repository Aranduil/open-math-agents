import OMAReductions.R_oeis_a282322_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.P_oeis_a282322_R1_H1_R1_H1_R1_H1

open OMA.S_oeis_a282322 (x)

private theorem x_dvd_succ (k : ℕ) : x k ∣ x (k + 1) := by
  change x k ∣ 2 * x k + Nat.lcm (x k) (k + 2)
  exact dvd_add (dvd_mul_left _ _) (Nat.dvd_lcm_left _ _)

private theorem x_dvd_of_le {a b : ℕ} (h : a ≤ b) : x a ∣ x b := by
  induction h with
  | refl => exact dvd_refl _
  | step _ ih => exact dvd_trans ih (x_dvd_succ _)

private def xIter : ℕ → ℕ → ℕ → ℕ
  | 0, _, cur => cur
  | n + 1, k, cur => xIter n (k + 1) (2 * cur + Nat.lcm cur (k + 2))

private theorem xIter_eq (n k : ℕ) : xIter n k (x k) = x (k + n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simpa [xIter, x, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (k + 1)

private theorem x_eq_xIter (n : ℕ) : x n = xIter n 0 1 := by
  have := xIter_eq n 0
  simpa [x] using this.symm

private def checkDiv (k d : ℕ) : Bool := xIter k 0 1 % d == 0

private theorem dvd_of_checkDiv {k d : ℕ} (h : checkDiv k d = true) : d ∣ x k := by
  rw [x_eq_xIter]
  exact Nat.dvd_of_mod_eq_zero (by simpa [checkDiv] using h)

private theorem ok13 : checkDiv 21 169 = true := by decide +kernel
private theorem ok43 : checkDiv 81 1849 = true := by decide +kernel
private theorem ok73 : checkDiv 141 5329 = true := by decide +kernel
private theorem ok103 : checkDiv 201 10609 = true := by decide +kernel
private theorem ok193 : checkDiv 381 37249 = true := by decide +kernel
private theorem ok283 : checkDiv 561 80089 = true := by decide +kernel

theorem solution : OMA.R_oeis_a282322_R1_H1_R1_H1_R1.H1 := by
  intro p hle hp hp2 hmod
  have hcases :
      p = 13 ∨ p = 43 ∨ p = 73 ∨ p = 103 ∨ p = 133 ∨
      p = 163 ∨ p = 193 ∨ p = 223 ∨ p = 253 ∨ p = 283 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dvd_trans (dvd_of_checkDiv ok13) (x_dvd_of_le (by decide))
  · exact dvd_trans (dvd_of_checkDiv ok43) (x_dvd_of_le (by decide))
  · exact dvd_trans (dvd_of_checkDiv ok73) (x_dvd_of_le (by decide))
  · exact dvd_trans (dvd_of_checkDiv ok103) (x_dvd_of_le (by decide))
  · exact absurd hp (by norm_num)
  · exact absurd hp2 (by norm_num)
  · exact dvd_trans (dvd_of_checkDiv ok193) (x_dvd_of_le (by decide))
  · exact absurd hp2 (by norm_num)
  · exact absurd hp (by norm_num)
  · exact dvd_trans (dvd_of_checkDiv ok283) (x_dvd_of_le (by decide))

end OMA.P_oeis_a282322_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a282322_R1_H1_R1_H1_R1.H1 :=
  OMA.P_oeis_a282322_R1_H1_R1_H1_R1_H1.solution
