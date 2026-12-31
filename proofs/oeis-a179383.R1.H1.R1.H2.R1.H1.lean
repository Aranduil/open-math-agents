import OMAReductions.R_oeis_a179383_R1_H1_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
Three primes suffice for the interval. In each case q - 1 = 4r with r prime,
so the only proper exponents that need checking are 2r and 4.
-/

private theorem full_order (q r : ℕ) (hr : r.Prime) (hq : q - 1 = 2 * 2 * r)
    (h : (2 : ZMod q) ^ (2 * 2 * r) = 1)
    (h2 : (2 : ZMod q) ^ (2 * r) ≠ 1) (h4 : (2 : ZMod q) ^ 4 ≠ 1) :
    orderOf (2 : ZMod q) = q - 1 := by
  rw [hq]
  have pos := hr.pos
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) h
  intro p hp hd
  rcases hp.dvd_mul.mp hd with hd | hd
  · have hp2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((hp.dvd_mul.mp hd).elim id id)
    rw [hp2, show 2 * 2 * r / 2 = 2 * r by omega]
    exact h2
  · rw [(Nat.prime_dvd_prime_iff_eq hp hr).mp hd, Nat.mul_div_cancel _ pos]
    exact h4

theorem OMA.solution : OMA.R_oeis_a179383_R1_H1_R1_H2_R1.H1 := by
  intro d lo hi _
  have ht := Nat.totient_le d
  by_cases h₁ : d ≤ 390
  · refine ⟨293, by decide +kernel, by decide, ?_, by omega, by omega⟩
    exact full_order 293 73 (by decide +kernel) rfl (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  by_cases h₂ : d ≤ 518
  · refine ⟨389, by decide +kernel, by decide, ?_, by omega, by omega⟩
    exact full_order 389 97 (by decide +kernel) rfl (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · refine ⟨509, by decide +kernel, by decide, ?_, by omega, by omega⟩
    exact full_order 509 127 (by decide +kernel) rfl (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
