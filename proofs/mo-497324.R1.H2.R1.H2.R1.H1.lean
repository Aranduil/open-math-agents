import OMAReductions.R_mo_497324_R1_H2_R1_H2_R1

/-!
Proof of `H1` for `mo-497324.R1.H2.R1.H2.R1` (`300 < N ≤ 600`, `Odd N`):
the single prime `q = 683` satisfies `600 < 683`, `683 % 24 = 11`, `37^2 ≡ 3 (mod 683)`,
`orderOf (2 : ZMod 683) = 22`, and `orderOf (3 : ZMod 683) = 31`, which are coprime.
-/

theorem OMA.solution : OMA.R_mo_497324_R1_H2_R1_H2_R1.H1 := by
  intro N _ hN _
  refine ⟨683, by omega, by norm_num, by omega, by norm_num, by norm_num,
    Or.inr ⟨(37 : ZMod 683), by decide +kernel⟩, ?_⟩
  have hord2 : orderOf (2 : ZMod 683) = 22 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
    intro p hp hdvd
    have hp211 : p = 2 ∨ p = 11 := by
      rcases hp.dvd_mul.1 (show p ∣ 2 * 11 from hdvd) with h2 | h11
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h2)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h11)
    rcases hp211 with rfl | rfl <;> decide +kernel
  have hord3 : orderOf (3 : ZMod 683) = 31 := by
    have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
    exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)
  rw [hord2, hord3]
  norm_num
