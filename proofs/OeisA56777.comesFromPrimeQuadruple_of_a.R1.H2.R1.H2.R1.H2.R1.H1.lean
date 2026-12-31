import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1_H2_R1

/-!
# Proof of OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R1.H2.R1.H2.R1.H1

For `300 < u ≤ 600` the equation `u + 6 = r ^ (2 * j) * s ^ d` forces `d = 1`, `j ≤ 2`,
`r ≤ 14` and `s = 8 * k + 3` with `k ≤ 8`. Each remaining case is either out of range or
contradicts `φ(u + 6) = φ(u) + 12`, computed from the prime factorisations. Primality of
`r` and `s` is not needed.
-/

theorem OMA.solution :
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u r s j d hu300 hu600 _ _ _ _ _ hr4 hs8 hj hd4 heq htot _ _
  have hr3 : 3 ≤ r := by omega
  have hs3 : 3 ≤ s := by omega
  have key : ∀ a n : ℕ, 3 ≤ a → a ^ n ≤ 202 → n < 5 := fun a n ha h =>
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).1
      (((Nat.pow_le_pow_left ha n).trans h).trans_lt (by norm_num))
  have h : r ^ (2 * j) * s ^ d ≤ 606 := by omega
  have hsd : 3 ≤ s ^ d := hs3.trans (Nat.le_self_pow (by omega) s)
  have hr2 : r ^ 2 ≤ r ^ (2 * j) := Nat.pow_le_pow_right (by omega) (by omega)
  have h9 : 9 ≤ r ^ (2 * j) := (Nat.pow_le_pow_left hr3 2).trans hr2
  have := key r (2 * j) hr3 (by nlinarith)
  have := key s d hs3 (by nlinarith)
  obtain rfl : d = 1 := by omega
  have : r ≤ 14 := by nlinarith
  obtain ⟨k, rfl⟩ : ∃ k, s = 8 * k + 3 := ⟨s / 8, by omega⟩
  have : k ≤ 8 := by nlinarith
  have : j ≤ 2 := by omega
  interval_cases r <;> (try omega) <;> interval_cases j <;> interval_cases k <;>
    simp at heq <;> (try omega) <;> subst u <;>
    simp [Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors, Finset.prod_insert] at htot
