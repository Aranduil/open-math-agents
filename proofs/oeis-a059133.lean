import OMAStatements.S_oeis_a059133
import Mathlib

open OMA.S_oeis_a059133 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a059133.main := by
  have sos : ∀ (f : ℕ → ℕ) N, ∑ i ∈ Finset.range (2 * N + 1), f i =
      ∑ j ∈ Finset.range N, (f (2 * j) + f (2 * j + 1)) + f (2 * N) := fun f N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
      ring
  have veq : ∀ t, ∑ i ∈ Finset.range (2 ^ t - 1), padicValNat 2 (i + 1) + t + 1 = 2 ^ t := fun t => by
    have vo : ∀ j, padicValNat 2 (2 * j + 1) = 0 := fun j => padicValNat.eq_zero_of_not_dvd (by omega)
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      rw [show 2 ^ (t + 1) - 1 = 2 * (2 ^ t - 1) + 1 by rw [pow_succ]; omega,
        sos fun i => padicValNat 2 (i + 1)]
      have h3 : ∀ j, padicValNat 2 (2 * j + 1) + padicValNat 2 (2 * j + 1 + 1) =
          padicValNat 2 (j + 1) + 1 := fun j => by
        rw [vo, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, padicValNat.mul (by norm_num) (by omega)]
        simp; ring
      simp only [h3]
      rw [vo, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      rw [pow_succ]; omega
  have ai : ∀ n, (a n : ℤ) = 4 * (-4 + 5 * 2 ^ n) - 6 * n := fun n => by
    have hV := veq (n + 1); have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    have hW : ∀ k, W2c k = 6 * padicValNat 2 k + 4 := fun k => by
      simp only [W2c, phrase, A001511, List.sum_cons, List.sum_nil]; omega
    have e : a n = 6 * ∑ i ∈ Finset.range (2 ^ (n + 1) - 1), padicValNat 2 (i + 1) +
        4 * (2 ^ (n + 1) - 1) := by
      simp only [a, S, hW, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
        Finset.card_range, smul_eq_mul]; ring
    have hn : a n + 6 * (n + 2) + 4 = 10 * 2 ^ (n + 1) := by omega
    have h' : ((a n + 6 * (n + 2) + 4 : ℕ) : ℤ) = ((10 * 2 ^ (n + 1) : ℕ) : ℤ) := by rw [hn]
    push_cast at h'; rw [pow_succ] at h'; linarith
  refine ⟨ai, fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
      show m + 3 - 3 = m by omega, ai, ai, ai, ai]; push_cast; ring
  · rw [show ((X - 1) ^ 2 * (2 * X - 1) * mk (fun n => (a n : ℤ)) : ℤ⟦X⟧) =
        C 2 * (X ^ 3 * mk (fun n => (a n : ℤ))) - C 5 * (X ^ 2 * mk (fun n => (a n : ℤ))) +
        C 4 * (X ^ 1 * mk (fun n => (a n : ℤ))) - mk (fun n => (a n : ℤ)) by simp only [map_ofNat]; ring,
      show (-2 * (X + 2) : ℤ⟦X⟧) = -(C 2 * X ^ 1) - C 4 by simp only [map_ofNat]; ring]
    ext n
    simp only [map_sub, map_add, map_neg, coeff_C_mul, coeff_X_pow_mul', coeff_C, coeff_X_pow, coeff_mk]
    rcases n with _ | _ | _ | n
    · simp [ai]
    · simp [ai]
    · simp [ai]
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
        show n + 3 - 3 = n by omega, show n + 3 - 2 = n + 1 by omega, show n + 3 - 1 = n + 2 by omega,
        ai, ai, ai, ai]; push_cast; ring
