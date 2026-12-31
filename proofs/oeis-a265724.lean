import OMAStatements.S_oeis_a265724

open OMA.S_oeis_a265724 PowerSeries

namespace A265724Aux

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

private theorem phases (k : ℕ) : (∀ i, cell 1 (2 * k) i = true ↔ i = 0) ∧
    (∀ i, cell 1 (2 * k + 1) i = true ↔ i < -1 ∨ 1 < i) := by
  simp [row, Nat.add_mod]

lemma on_even (k : ℕ) : ((onCount 1 (2 * k) : ℕ) : ℤ) = 1 := by
  have h := (phases k).1
  generalize 2 * k = n at h ⊢
  unfold onCount
  have val : ∀ j : ℕ, (if cell 1 n ((j : ℤ) - n) = true then 1 else 0) =
      (if j = n then 1 else 0) := by
    intro j
    simp only [h]
    split_ifs <;> omega
  have hn : n < 2 * n + 1 := by omega
  simp only [val]
  simp [hn]

lemma on_odd (k : ℕ) : ((onCount 1 (2 * k + 1) : ℕ) : ℤ) = 4 * (k : ℤ) := by
  have h := (phases k).2
  have hk : 1 ≤ 2 * k + 1 := by omega
  have e : (4 * (k : ℤ)) = 2 * ((2 * k + 1 : ℕ) : ℤ) + 1 - 3 := by push_cast; ring
  rw [e]
  generalize 2 * k + 1 = n at h hk ⊢
  unfold onCount
  have val : ∀ j : ℕ, (if cell 1 n ((j : ℤ) - n) = true then (1 : ℤ) else 0) =
      1 - (if j = n - 1 then (1 : ℤ) else 0) - (if j = n then (1 : ℤ) else 0)
        - (if j = n + 1 then (1 : ℤ) else 0) := by
    intro j
    simp only [h]
    split_ifs <;> omega
  have h1 : n - 1 < 2 * n + 1 := by omega
  have h2 : n < 2 * n + 1 := by omega
  have h3 : n + 1 < 2 * n + 1 := by omega
  push_cast
  simp only [val]
  simp [Finset.sum_sub_distrib, h1, h2, h3]
  ring

lemma a_succ (n : ℕ) : a (n + 1) = a n + ((2 * ((n + 1 : ℕ) : ℤ) + 1) - onCount 1 (n + 1)) := by
  unfold a
  rw [Finset.sum_range_succ]

lemma a_zero : a 0 = 0 := by
  unfold a
  have h := on_even 0
  simp only [Nat.mul_zero] at h
  simp [h]

lemma closed (k : ℕ) : a (2 * k) = 2 * (k : ℤ) ^ 2 + 5 * k ∧
    a (2 * k + 1) = 2 * (k : ℤ) ^ 2 + 5 * k + 3 := by
  induction k with
  | zero =>
    refine ⟨by simpa using a_zero, ?_⟩
    have h := a_succ 0
    rw [a_zero, show 0 + 1 = 2 * 0 + 1 from rfl, on_odd 0] at h
    rw [h] <;> norm_num
  | succ k ih =>
    have h1 : a (2 * (k + 1)) = 2 * ((k + 1 : ℕ) : ℤ) ^ 2 + 5 * ((k + 1 : ℕ) : ℤ) := by
      have h := a_succ (2 * k + 1)
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring] at h
      rw [h, ih.2, on_even]
      push_cast
      ring
    refine ⟨h1, ?_⟩
    have h := a_succ (2 * (k + 1))
    rw [h, h1, on_odd]
    push_cast
    ring

lemma a_cl (n : ℕ) : (a n : ℚ) =
    1 / 2 * ((n : ℚ) ^ 2 + (-1 : ℚ) ^ n * (n : ℚ) + 4 * (n : ℚ) - (-1 : ℚ) ^ n + 1) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have e : (-1 : ℚ) ^ (2 * k) = 1 := by rw [pow_mul] <;> norm_num
    rw [(closed k).1, e]
    push_cast
    ring
  · have e : (-1 : ℚ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul] <;> norm_num
    rw [(closed k).2, e]
    push_cast
    ring

end A265724Aux
open A265724Aux

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a265724.main := by
  refine ⟨a_cl, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ := hn
    rw [← two_mul, (closed k).1]
    push_cast
    ring
  · intro n hn
    obtain ⟨k, rfl⟩ := hn
    rw [(closed k).2]
    push_cast
    ring
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [a_cl, pow_add]
    ring
  · ext (_ | _ | _ | _ | _ | n) <;>
      simp [pow_succ, mul_sub, mul_add, add_mul, sub_mul, ← mul_assoc,
        coeff_succ_mul_X, coeff_X, coeff_mul_C, ← map_ofNat (C : ℚ →+* _),
        -eq_intCast, a_cl] <;> ring
