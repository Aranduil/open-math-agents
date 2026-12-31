import OMAStatements.S_oeis_a274139_c2
import Mathlib

namespace OMA.OEISA274139C2

open OMA.S_oeis_a274139_c2

open OMA.S_oeis_a274139_c2

theorem fact_two (k j : ℕ) : (2 ^ k * (2 * j + 1)).factorization 2 = k := by
  rw [Nat.factorization_mul (by positivity) (by omega), Nat.Prime.factorization_pow Nat.prime_two,
    Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 2 * j + 1 by omega), Nat.add_zero]

theorem main' : 
    ∀ n : ℕ, 1 ≤ n → a n = 2 * b (n - 1) ^ 2
    := by
  intro n hn
  obtain ⟨k, m, hm, hnm⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  obtain ⟨j, rfl⟩ := hm
  have hk : k < n + 1 := by
    have h1 : 2 ^ k ≤ n := by
      rw [hnm]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  have hj : j < n + 1 := by
    have h1 : 2 * j + 1 ≤ n := by
      rw [hnm]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hb : b (n - 1) = 2 ^ j := by
    unfold b
    have e : n - 1 + 2 = n + 1 := by omega
    have e' : n - 1 + 1 = n := by omega
    rw [e, e']
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single j]
      · rw [if_pos hnm.symm]
      · intro j' _ hj'
        rw [if_neg]
        intro h
        apply hj'
        rw [hnm] at h
        have h3 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k) h
        omega
      · intro h
        exact absurd (Finset.mem_range.2 hj) h
    · intro k' _ hk'
      apply Finset.sum_eq_zero
      intro j' _
      rw [if_neg]
      intro h
      apply hk'
      have h1 := fact_two k' j'
      rw [h, hnm, fact_two] at h1
      exact h1.symm
    · intro h
      exact absurd (Finset.mem_range.2 hk) h
  rw [hb]
  unfold a oddPart
  have hf : n.factorization 2 = k := by rw [hnm, fact_two]
  have hdiv : n / 2 ^ k = 2 * j + 1 := by
    rw [hnm]
    exact Nat.mul_div_cancel_left _ (by positivity)
  rw [hf, hdiv]
  ring

end OMA.OEISA274139C2

theorem OMA.solution : type_of% @OMA.S_oeis_a274139_c2.main := by
  exact OMA.OEISA274139C2.main'
