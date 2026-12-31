import OMAStatements.S_oeis_a232540_c2
import Mathlib

namespace OMA.P_oeis_a232540_c2

open OMA.S_oeis_a232540_c2

theorem sigma_prime (r : ℕ) (hr : r.Prime) : ArithmeticFunction.sigma 1 r = r + 1 := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors hr]

theorem sigma_two : ArithmeticFunction.sigma 1 2 = 3 := by
  rw [sigma_prime 2 Nat.prime_two]

theorem sigma_four : ArithmeticFunction.sigma 1 4 = 7 := by
  rw [ArithmeticFunction.sigma_one_apply]
  decide

/-- The case n = 2r with r a prime other than 2 and 2r of the form 6m+4. -/
theorem key (r : ℕ) (hr : r.Prime) (h6 : (2 * r) % 6 = 4) (h2 : r ≠ 2) : IsA232540 (2 * r) := by
  have hodd : r % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hr with h | h
    · exact absurd h h2
    · exact h
  obtain ⟨s, hs⟩ : ∃ s, r = 6 * s + 5 := ⟨r / 6, by omega⟩
  have hcop : Nat.Coprime 2 r := by
    rw [Nat.coprime_primes Nat.prime_two hr]
    exact fun h => h2 h.symm
  have hsig : ArithmeticFunction.sigma 1 (2 * r) = 3 * (r + 1) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_two,
      sigma_prime r hr]
  refine ⟨by omega, ?_⟩
  rw [hsig]
  subst hs
  have e1 : 2 * (6 * s + 5) * (2 * (6 * s + 5) + 1) / 2 =
      1 + 3 * (6 * s + 5 + 1) * (4 * s + 3) := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    ring
  rw [e1, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  omega

theorem main' : (IsA112774 4 ∧ ¬ IsA232540 4) ∧
    ∀ n : ℕ, IsA112774 n → n ≠ 4 → IsA232540 n := by
  refine ⟨⟨⟨⟨2, 2, Nat.prime_two, Nat.prime_two, by norm_num⟩, by norm_num⟩, ?_⟩, ?_⟩
  · intro h
    have h2 := h.2
    rw [sigma_four] at h2
    norm_num at h2
  · rintro n ⟨⟨p, q, hp, hq, rfl⟩, h6⟩ h4
    have heven : (p * q) % 2 = 0 := by omega
    have hdvd : 2 ∣ p * q := Nat.dvd_of_mod_eq_zero heven
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hdvd with h | h
    · have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
      subst hp2
      exact key q hq h6 (fun e => h4 (by rw [e]))
    · have hq2 : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
      subst hq2
      rw [mul_comm] at h6 h4 ⊢
      exact key p hp h6 (fun e => h4 (by rw [e]; rfl))

end OMA.P_oeis_a232540_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a232540_c2.main := OMA.P_oeis_a232540_c2.main'
