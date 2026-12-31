import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step PerfectNumbers.odd_perfect_number_conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction PerfectNumbers.odd_perfect_number_conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @sashaMSU

-- Each distinct prime factor of an odd number contributes at least 3.
theorem OMA.odd_prime_support (n : ℕ) (ho : Odd n) :
    3 ^ n.primeFactors.card ≤ n := by
  obtain ⟨k, hk⟩ := ho
  have lower (p : ℕ) (hp : p ∈ n.primeFactors) : 3 ≤ p := by
    have hle := (Nat.prime_of_mem_primeFactors hp).two_le
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hne : p ≠ 2 := by
      intro he
      rw [he] at hd
      omega
    omega
  calc
    3 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.pow_card_le_prod n.primeFactors (fun p => p) 3 lower
    _ ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n _ hi _ ho hc
  have hb : 3 ^ 7 ≤ n :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) hc) (OMA.odd_prime_support n ho)
  omega
