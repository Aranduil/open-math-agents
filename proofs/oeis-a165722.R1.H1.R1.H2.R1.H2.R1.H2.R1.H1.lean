import OMAReductions.R_oeis_a165722_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Adapted from the block-sum certificate used for the range 1500 < k <= 3000.

namespace DecimalBlocks

private def block (n : ℕ) := n % 10 + (n / 10 % 10 + (n / 100 % 10 + n / 1000))

private def total : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, n => block (n % 10000) + total t (n / 10000)

private def good (k : ℕ) : Bool :=
  total ((3*k/10 + 3) / 4) (16^k % 10^(3*k/10)) ≤ 3*k/2

private lemma digit (n : ℕ) :
    (Nat.digits 10 n).sum = n % 10 + (Nat.digits 10 (n / 10)).sum := by
  by_cases h : n = 0
  · simp [h]
  rw [Nat.digits_eq_cons_digits_div (by decide) h, List.sum_cons]

private lemma step (n : ℕ) :
    (Nat.digits 10 n).sum =
      block (n % 10000) + (Nat.digits 10 (n / 10000)).sum := by
  rw [digit n, digit (n / 10), digit (n / 10 / 10), digit (n / 10 / 10 / 10)]
  have : n / 10 / 10 / 10 / 10 = n / 10000 := by omega
  rw [this]
  unfold block
  omega

private lemma total_eq (t n : ℕ) (h : n < 10000 ^ t) :
    total t n = (Nat.digits 10 n).sum := by
  induction t generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [this, total]
  | succ t ih =>
    rw [pow_succ] at h
    rw [total, ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr h), step n]

private lemma good_iff (k : ℕ) :
    good k = true ↔ (Nat.digits 10 (16 ^ k % 10 ^ (3 * k / 10))).sum ≤ 3 * k / 2 := by
  have h : 16 ^ k % 10 ^ (3 * k / 10) < 10000 ^ ((3 * k / 10 + 3) / 4) := by
    refine lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) ?_
    rw [show (10000 : ℕ) = 10^4 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold good
  rw [total_eq _ _ h, decide_eq_true_iff]

-- Keep the independent kernel checks small and use quotient and remainder
-- to cover the full interval, including both endpoints.
set_option maxHeartbeats 4000000 in
private theorem batch (j : Fin 120) : ∀ i : Fin 25, good (3001 + 25 * j.val + i.val) = true := by
  fin_cases j <;> decide +kernel

end DecimalBlocks

theorem OMA.solution : OMA.R_oeis_a165722_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi
  let j : Fin 120 := ⟨(k - 3001) / 25, by omega⟩
  let i : Fin 25 := ⟨(k - 3001) % 25, by omega⟩
  have hk : 3001 + 25 * j.val + i.val = k := by dsimp [i, j]; omega
  have h := DecimalBlocks.batch j i
  rw [hk] at h
  exact (DecimalBlocks.good_iff k).mp h
