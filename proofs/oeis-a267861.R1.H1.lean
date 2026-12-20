import OMAReductions.R_oeis_a267861_R1
import Mathlib.Tactic
import Mathlib
-- Step oeis-a267861.R1.H1: hypothesis H1 of reduction oeis-a267861.R1
-- Credit: @prathameshnium. Kernel-checked finite verification (decide +kernel): for every n in range, witnesses
-- (t, u, v, w, x, y, z) packed 17 bits per n into one natural number, each checked by `decide`.

set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 1000, 1 ≤ n → ∃ t < 2, ∃ v < 5, ∃ w < 5, ∃ x < 5, ∃ y < 4, ∃ z < 4, 2 * t + (v + 1) ^ 4 + 2
  * w ^ 4 + 3 * x ^ 4 + 4 * y ^ 4 + 6 * z ^ 4 ≤ n ∧ (n - (2 * t + (v + 1) ^ 4 + 2 * w ^ 4 + 3 * x
  ^ 4 + 4 * y ^ 4 + 6 * z ^ 4)).sqrt.sqrt ^ 4 = n - (2 * t + (v + 1) ^ 4 + 2 * w ^ 4 + 3 * x ^ 4
  + 4 * y ^ 4 + 6 * z ^ 4) ∧ (n - (2 * t + (v + 1) ^ 4 + 2 * w ^ 4 + 3 * x ^ 4 + 4 * y ^ 4 + 6 *
  z ^ 4)).sqrt.sqrt ≤ v + 1 := by
  have h : ∀ c < 201, ∀ n : ℕ, n < 5 * c + 5 → n < 5 * c ∨ 1000 < n ∨
      (1 ≤ n → ∃ t < 2, ∃ v < 5, ∃ w < 5, ∃ x < 5, ∃ y < 4, ∃ z < 4, 2 * t + (v + 1) ^ 4 + 2 * w
        ^ 4 + 3 * x ^ 4 + 4 * y ^ 4 + 6 * z ^ 4 ≤ n ∧ (n - (2 * t + (v + 1) ^ 4 + 2 * w ^ 4 + 3 *
        x ^ 4 + 4 * y ^ 4 + 6 * z ^ 4)).sqrt.sqrt ^ 4 = n - (2 * t + (v + 1) ^ 4 + 2 * w ^ 4 + 3
        * x ^ 4 + 4 * y ^ 4 + 6 * z ^ 4) ∧ (n - (2 * t + (v + 1) ^ 4 + 2 * w ^ 4 + 3 * x ^ 4 + 4
        * y ^ 4 + 6 * z ^ 4)).sqrt.sqrt ≤ v + 1) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 5) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a267861_R1.H1 := fun n h1 h2 => by
  obtain ⟨t, _, v, _, w, _, x, _, y, _, z, _, a, b, c⟩ := T n h2 h1
  generalize (n - (2 * t + (v + 1) ^ 4 + 2 * w ^ 4 + 3 * x ^ 4 + 4 * y ^ 4 + 6 * z ^ 4)).sqrt.sqrt =
    u at b c
  exact ⟨t, u, v + 1, w, x, y, z, by omega, c, v.succ_pos, by omega⟩
