import OMAStatements.S_oeis_a265723

-- The state of rule 1 repeats after two steps. Count its cells in each phase
-- and use the resulting recurrence to verify the power-series identity.
-- Proof by @anmolspace. The statement is due to @snoozingnewt.

namespace L0

open OMA.S_oeis_a265723
open PowerSeries

-- A single parity invariant describes the infinite row, including its tails.
private theorem row (m : ℕ) (i : ℤ) : cell 1 m i = true ↔
    if m % 2 = 0 then i = 0 else i < -1 ∨ 1 < i := by
  have rule : ∀ l c r, ruleOut 1 l c r = true ↔ l ≠ true ∧ c ≠ true ∧ r ≠ true := by decide
  induction m generalizing i with
  | zero => simp [cell]
  | succ m ih =>
    rw [cell, rule]
    simp only [ne_eq, ih]
    split_ifs <;> omega

private theorem L2 (k : ℕ) : (∀ i, cell 1 (2 * k) i = true ↔ i = 0) ∧
    (∀ i, cell 1 (2 * k + 1) i = true ↔ i < -1 ∨ 1 < i) := by
  simp [row, Nat.add_mod]

private theorem L3 (k : ℕ) : a (2 * k) = 4 * (k : ℤ) := by
  let n := 2 * k
  change a n = _
  have val (j : ℕ) : (if cell 1 n ((j : ℤ) - n) then (0 : ℤ) else (1 : ℤ)) = 1 - (if j = n then (1 : ℤ) else 0) := by
    simp only [n, (L2 k).1]
    split_ifs <;> omega
  have hn : n < 2 * n + 1 := by omega
  simp only [a, val]
  simp [Finset.sum_sub_distrib, hn]
  dsimp [n]
  ring

private theorem L4 (k : ℕ) : a (2 * k + 1) = 3 := by
  let n := 2 * k + 1
  change a n = _
  have val (j : ℕ) : (if cell 1 n ((j : ℤ) - n) then (0 : ℤ) else (1 : ℤ)) = (if j = n - 1 then (1 : ℤ) else 0) + (if j = n then (1 : ℤ) else 0) + (if j = n + 1 then (1 : ℤ) else 0) := by
    simp only [n, (L2 k).2]
    split_ifs <;> omega
  simp only [a, val]
  simp [Finset.sum_add_distrib, show n - 1 < 2 * n + 1 by omega, show n < 2 * n + 1 by omega, show n + 1 < 2 * n + 1 by omega]

private theorem L5 (n : ℕ) : a (n + 4) = 2 * a (n + 2) - a n := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show 2 * k + 4 = 2 * (k + 2) by omega, show 2 * k + 2 = 2 * (k + 1) by omega,
      L3, L3, L3]
    push_cast
    ring
  · rw [show 2 * k + 1 + 4 = 2 * (k + 2) + 1 by omega,
      show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega, L4, L4, L4]
    norm_num

private theorem L6 (n : ℕ) (hn : 3 < n) : a n = 2 * a (n - 2) - a (n - 4) := by
  have h := L5 (n - 4)
  rwa [show n - 4 + 4 = n by omega, show n - 4 + 2 = n - 2 by omega] at h



private theorem L7 : mk (fun n => (a n : ℚ)) * ((1 - X) ^ 2 * (1 + X) ^ 2) = X * (3 + 4 * X - 3 * X ^ 2) := by
  ext (_ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, add_mul, sub_mul, ← mul_assoc,
      coeff_succ_mul_X, coeff_X, coeff_mul_C, ← map_ofNat (C : ℚ →+* _), -eq_intCast] <;>
    first | linarith [show (a (n+4) : ℚ) = 2*a (n+2)-a n by exact_mod_cast L5 n]
          | norm_num [show a 0 = 0 by decide, show a 1 = 3 by decide,
              show a 2 = 4 by decide, show a 3 = 3 by decide]

end L0

open OMA.S_oeis_a265723 L0 in
theorem OMA.solution : type_of% @OMA.S_oeis_a265723.main := by
  refine ⟨?_, L6, L7⟩
  intro n
  rw [zpow_natCast]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · norm_num [L3, pow_mul, pow_add]
    ring
  · norm_num [L4, pow_mul, pow_add]
