import OMAStatements.S_oeis_a257499
import Mathlib

open OMA.S_oeis_a257499

private lemma pform (n : ℕ) : ∃ c : ℤ, (2 : ℤ) ^ n = 3 * c + (-1) ^ n := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih => obtain ⟨c, hc⟩ := ih; exact ⟨2 * c + (-1) ^ n, by rw [pow_succ, pow_succ, hc]; ring⟩

private lemma tmul (n k : ℕ) : ∃ t : ℤ, 1 + 2 ^ n * (6 * (k : ℤ) - 3 + 2 * (-1) ^ n) = 3 * t := by
  obtain ⟨c, hc⟩ := pform n
  have he : ((-1 : ℤ)) ^ n * (-1) ^ n = 1 := by rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [h] <;> norm_num
  exact ⟨1 + c * (6 * (k : ℤ) - 3 + 2 * (-1) ^ n) + 2 * k * (-1) ^ n - (-1) ^ n, by rw [hc]; linear_combination 2 * he⟩

private lemma a_iff (n k : ℕ) (v : ℤ) : A n k = v ↔ 2 ^ n * (6 * (k : ℤ) - 3 + 2 * (-1) ^ n) = 3 * v - 1 := by
  obtain ⟨t, ht⟩ := tmul n k
  unfold A; rw [ht]; generalize (2 : ℤ) ^ n * (6 * (k : ℤ) - 3 + 2 * (-1) ^ n) = x at ht ⊢; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a257499.main := by
  refine ⟨fun n k _ _ => tmul n k, fun n k hn hk => ?_, fun m => ?_⟩
  · obtain ⟨t, ht⟩ := tmul n k
    have hA : A n k = t := by rw [a_iff]; linarith
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    have hp : (0 : ℤ) < 2 ^ d := by positivity
    have hq : (1 : ℤ) ≤ 6 * (k : ℤ) - 3 + 2 * (-1) ^ (d + 1) := by rcases neg_one_pow_eq_or ℤ (d + 1) with e | e <;> rw [e] <;> omega
    have hpos : (0 : ℤ) < 2 ^ d * (6 * (k : ℤ) - 3 + 2 * (-1) ^ (d + 1)) := by positivity
    have ht' : 1 + 2 * (2 ^ d * (6 * (k : ℤ) - 3 + 2 * (-1) ^ (d + 1))) = 3 * t := by grind
    generalize (2 : ℤ) ^ d * (6 * (k : ℤ) - 3 + 2 * (-1) ^ (d + 1)) = y at ht' hpos
    exact ⟨((t - 1) / 2).toNat, by rw [hA]; omega⟩
  · have hex : ∃ n k : ℕ, 1 ≤ n ∧ 1 ≤ k ∧ (2 : ℤ) ^ n * (6 * (k : ℤ) - 3 + 2 * (-1) ^ n) = 6 * (m : ℤ) + 2 := by
      obtain ⟨n, q, ⟨r, rfl⟩, hN⟩ := Nat.exists_eq_two_pow_mul_odd (n := 6 * m + 2) (by omega)
      have hn : 1 ≤ n := by grind
      have hZ : (2 : ℤ) ^ n * (2 * (r : ℤ) + 1) = 6 * (m : ℤ) + 2 := by grind
      obtain ⟨c, hc⟩ := pform n
      rcases neg_one_pow_eq_or ℤ n with e | e <;> rw [e] at hc
      · have hx' : 3 * (c * (2 * (r : ℤ) + 1)) + (2 * (r : ℤ) + 1) = 6 * (m : ℤ) + 2 := by grind
        generalize c * (2 * (r : ℤ) + 1) = x at hx'
        obtain ⟨j, hj⟩ : ∃ j : ℕ, r = 3 * j + 2 := ⟨(r - 2) / 3, by omega⟩
        exact ⟨n, j + 1, hn, by omega, by rw [e, ← hZ, hj]; push_cast; ring⟩
      · have hx' : 3 * (c * (2 * (r : ℤ) + 1)) - (2 * (r : ℤ) + 1) = 6 * (m : ℤ) + 2 := by grind
        generalize c * (2 * (r : ℤ) + 1) = x at hx'
        obtain ⟨j, hj⟩ : ∃ j : ℕ, r = 3 * j := ⟨r / 3, by omega⟩
        exact ⟨n, j + 1, hn, by omega, by rw [e, ← hZ, hj]; push_cast; ring⟩
    obtain ⟨n, k, hn, hk, h⟩ := hex
    refine ⟨(n, k), ⟨hn, hk, by rw [a_iff]; linarith⟩, ?_⟩
    rintro ⟨n', k'⟩ ⟨hn', hk', h'⟩
    rw [a_iff] at h'
    have heq : (2 : ℤ) ^ n' * (6 * (k' : ℤ) - 3 + 2 * (-1) ^ n') = 2 ^ n * (6 * (k : ℤ) - 3 + 2 * (-1) ^ n) := by rw [h', h]; ring
    have pc (a b : ℕ) (q q' : ℤ) (hq : q % 2 = 1) (e : (2 : ℤ) ^ a * q = 2 ^ b * q') : b ≤ a := by
      by_contra hlt; obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
      have := mul_left_cancel₀ (pow_ne_zero a (two_ne_zero : (2 : ℤ) ≠ 0)) (show (2 : ℤ) ^ a * q = 2 ^ a * (2 * (2 ^ d * q')) by rw [e]; ring)
      omega
    obtain rfl : n' = n := le_antisymm (pc n n' _ _ (by omega) heq.symm) (pc n' n _ _ (by omega) heq)
    have := mul_left_cancel₀ (pow_ne_zero n' (two_ne_zero : (2 : ℤ) ≠ 0)) heq
    exact Prod.ext rfl (by omega)
