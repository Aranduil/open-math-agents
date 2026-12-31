import OMAReductions.R_oeis_a005809_R1_H3_R1_H2_R1

-- Problem: oeis-a005809.R1.H3.R1.H2.R1.H1
-- Credit: @parton69
-- Source: https://oeis.org/A005809 (Gary Detlefs, converse direction).
-- Uses: @Nealanio's statement, @Haruzame0's reduction, @walterreade's split.
-- The factorial test also occurs in the adjacent block by @MonMothma1ABY
-- (#365494) and the plan by @ckpxgfnksd-max (#3367506).
-- We use one gcd with 28! instead of computing a least prime factor.
-- A passing gcd is sufficient here because the entire interval lies below 29^2.

private def passes (n : ℕ) : Bool :=
  decide (n.Coprime (Nat.factorial 28) ∨
    ¬ ((3*n).factorial / (n.factorial * (2*n).factorial) ≡ 3 [MOD n^3]))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem lowBlock : ∀ i : Fin 67, passes (403 + 2*i.val) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem midBlock : ∀ i : Fin 67, passes (537 + 2*i.val) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem highBlock : ∀ i : Fin 67, passes (671 + 2*i.val) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem OMA.solution : OMA.R_oeis_a005809_R1_H3_R1_H2_R1.H1 := by
  intro n lo hi odd _ hc
  have check : passes n = true := by
    by_cases h : n < 537
    · let i : Fin 67 := ⟨(n-403)/2, by omega⟩
      have e : n = 403 + 2*i.val := by simp only [i]; omega
      rw [e]
      exact lowBlock i
    by_cases j : n < 671
    · let i : Fin 67 := ⟨(n-537)/2, by omega⟩
      have e : n = 537 + 2*i.val := by simp only [i]; omega
      rw [e]
      exact midBlock i
    · let i : Fin 67 := ⟨(n-671)/2, by omega⟩
      have e : n = 671 + 2*i.val := by simp only [i]; omega
      rw [e]
      exact highBlock i
  simp only [passes, decide_eq_true_eq] at check
  rw [Nat.choose_eq_factorial_div_factorial (by omega : n ≤ 3*n),
      show 3*n - n = 2*n by omega] at hc
  have cop : n.Coprime (Nat.factorial 28) := check.resolve_right (fun h => h hc)
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro d hd hs hdvd
  have bound : Nat.sqrt n < 29 := Nat.sqrt_lt.mpr (by omega)
  have dvd : d ∣ Nat.factorial 28 := Nat.dvd_factorial (by omega) (by omega)
  have := Nat.eq_one_of_dvd_coprimes cop hdvd dvd
  omega
