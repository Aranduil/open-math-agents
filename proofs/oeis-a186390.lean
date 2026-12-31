import OMAStatements.S_oeis_a186390
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Proof of `oeis-a186390`

`a n = n + (g n - 1) / 6`. For the recurrence write `n = 12 q + r + 8`: in each residue class every
term is an explicit quadratic in `q`, and `omega` checks the identity. The generating function
follows coefficientwise: the first eight coefficients are computed, the others vanish by the
recurrence.
-/

open OMA.S_oeis_a186390 Finset PowerSeries in
set_option maxHeartbeats 500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a186390.main := by
  have ha (n : ℕ) : a n = n + ((g n - 1) / 6 : ℕ) := by
    rw [a, ← Nat.add_sub_cancel ((g n - 1) / 6) 1, ← Nat.card_Icc]
    congr; ext; unfold f; simp; omega
  rw [and_iff_left_of_imp]
  · intro n hn
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 12 ∧ n = 12 * q + r + 8 :=
      ⟨(n - 8) / 12, (n - 8) % 12, by omega, by omega⟩
    interval_cases r <;> simp [ha, g, Nat.reduceSubDiff] <;> ring_nf <;> omega
  intro hr
  ring_nf
  ext (_|_|_|_|_|_|_|_|k) <;>
    simp [-eq_intCast,←map_ofNat C,coeff_X_pow_mul',coeff_mul_X_pow',coeff_X_pow,coeff_X,Nat.add_assoc] <;>
    try (simp [ha,g];done)
  have h := hr (k+8) (by omega)
  simp at h
  omega
