import OMAReductions.R_oeis_a239546_R2_H3_R1_H2_R1_H2_R1

/-!
Vacuous proof of `H1` for `oeis-a239546.R2.H3.R1.H2.R1.H2.R1`:
every odd integer `t` with at least 9 distinct prime factors satisfies
`3 ^ 9 = 19683 ≤ ∏ p ∈ t.primeFactors, p ≤ t`, contradicting `t ≤ 1200`.
-/

open scoped BigOperators

theorem OMA.solution : OMA.R_oeis_a239546_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro t _ _ hlo hhi hodd _ _ _ _ hcard
  have h3 : 3 ^ 9 ≤ t := by
    calc
      3 ^ 9 ≤ 3 ^ t.primeFactors.card := Nat.pow_le_pow_right (by omega) hcard
      _ = ∏ _p ∈ t.primeFactors, (3 : ℕ) := (Finset.prod_const 3).symm
      _ ≤ ∏ p ∈ t.primeFactors, p := by
        refine Finset.prod_le_prod' fun p hp => ?_
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hdvd : p ∣ t := Nat.dvd_of_mem_primeFactors hp
        have hne2 : p ≠ 2 := by
          intro h2
          rw [h2] at hdvd
          obtain ⟨m, hm⟩ := hodd
          obtain ⟨r, hr⟩ := hdvd
          omega
        have h2le := hpr.two_le
        omega
      _ ≤ t := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd t)
  omega
