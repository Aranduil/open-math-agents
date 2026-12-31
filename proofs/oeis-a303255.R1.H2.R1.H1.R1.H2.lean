import OMAReductions.R_oeis_a303255_R1_H2_R1_H1_R1

-- Credit: @doncan-orozco
-- Source: https://oeis.org/A303255
open OMA.S_oeis_a303255 in
theorem OMA.solution : OMA.R_oeis_a303255_R1_H2_R1_H1_R1.H2 := by
  let cyc (x : ℕ) := x = 1 ∨ x = 2 ∨ x = 4
  have key : ∀ m < 301, 150 < m → m % 4 = 3 → cyc (collatz^[150] m) := by
    unfold cyc
    decide +kernel
  have stable (n x : ℕ) (h : cyc x) : cyc (collatz^[n] x) := by
    induction n generalizing x with
    | zero => exact h
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      apply ih
      unfold cyc at h ⊢
      rcases h with rfl | rfl | rfl <;> decide
  intro m p hlo hhi hmod hp heq
  have hfix : collatz^[p*150] m = m := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed heq 150
  rw [show p*150 = p*150-150+150 by omega, Function.iterate_add_apply] at hfix
  have h := stable (p*150-150) _ (key m (by omega) hlo hmod)
  rw [hfix] at h
  unfold cyc at h
  omega
