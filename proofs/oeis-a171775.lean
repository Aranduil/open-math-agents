import OMAStatements.S_oeis_a171775

/-!
# A171775: a counterexample at n = 18

Credit: @CubeJerry. The original sequence is due to James G. Merickel,
the general equality conjecture to Max Alekseyev, and the canonical
Lean statement to @gaudinfrederic. The conjectured value 2^272 is not
a fourteen-digit palindrome in any base. The exact definitions are unchanged.
-/

open OMA.S_oeis_a171775

private theorem base_add_one_dvd {b n : ℕ}
    (p : (Nat.digits b n).Palindrome) (h : Even (Nat.digits b n).length) :
    b + 1 ∣ n := by
  have hd : ((b + 1 : ℕ) : ℤ) ∣ (b : ℤ) - (-1) := by
    norm_num
  apply (Nat.dvd_iff_dvd_ofDigits (b + 1) b (-1 : ℤ) hd n).2
  rw [Nat.ofDigits_neg_one]
  let dig := (Nat.digits b n).map fun m : ℕ => (m : ℤ)
  replace h : Even dig.length := by rwa [List.length_map]
  refine ⟨0, (?_ : dig.alternatingSum = 0)⟩
  have heq := dig.alternatingSum_reverse
  rw [(p.map _).reverse_eq, _root_.pow_succ', h.neg_one_pow, mul_one,
    neg_one_zsmul] at heq
  exact eq_zero_of_neg_eq heq.symm

-- The digit bounds force b+1, a power of two, to equal 2^20.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a171775.main) := λ h ↦ by
  have e := h 18 (by decide)
  rw [show (18-1)*(18-2) = 272 by decide] at e
  have m := Nat.sInf_mem (s := goodSet 18) (by
    by_contra! hn
    rw [hn, Nat.sInf_empty] at e
    exact absurd e (by decide +kernel))
  rw [e] at m
  obtain ⟨b,hb,l,p⟩ := m 14 (by decide)
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (base_add_one_dvd p (by rw [l]; decide))
  have lo := (Nat.lt_digits_length_iff (b := b) (by omega) (2^272)).mp (show 13 < _ by omega)
  have hi := (Nat.digits_length_le_iff (b := b) (by omega) (2^272)).mp l.le
  obtain rfl : r = 20 := by
    rcases lt_trichotomy r 20 with h|h|h
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 19 by omega)
      have t := Nat.pow_le_pow_left (show b ≤ 524287 by omega) 14
      omega
    · exact h
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 21 ≤ r from h)
      have t := Nat.pow_le_pow_left (show 2097151 ≤ b by omega) 13
      omega
  obtain rfl : b = 1048575 := by omega
  exact absurd p (by decide +kernel)
