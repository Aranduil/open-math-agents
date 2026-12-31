import OMAReductions.R_OeisA76495_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Step OeisA76495.conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA76495.conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 600 → Odd n → ¬ IsSquare n → 9 ≤ n.primeFactors.card → 3 ∣ n →     (n.primeFactors.card ≤ 15 → 5 ∣ n) →     (n.primeFactors.card ≤ 11 → 7 ∣ n) →     (n.primeFactors.card ≤ 9 → 11 ∣ n) →     (∀ p ∈ n.primeFactors, (Odd (n.factorization p) → n.gcd (p+1) ∣ 5) ∧       (n.gcd (p-1)).gcd (n.factorization p+1) ∣ 5) →     sigma 1 n ≠ 3*n+5

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hodd _ hcard _ _ _ _ _
  have h3 : ∀ p ∈ n.primeFactors, (3 : ℕ) ≤ p := by
    intro p hp
    have hmem := Nat.mem_primeFactors.mp hp
    have h2 : 2 ≤ p := hmem.1.two_le
    have hne : p ≠ 2 := by
      intro hEq
      subst hEq
      rcases hodd with ⟨k, hk⟩
      rcases hmem.2.1 with ⟨m, hm⟩
      omega
    omega
  have hprod : 3 ^ n.primeFactors.card ≤ n.primeFactors.prod (fun p => p) := by
    calc
      3 ^ n.primeFactors.card = n.primeFactors.prod (fun _ => (3 : ℕ)) :=
        (Finset.prod_const (3 : ℕ)).symm
      _ ≤ n.primeFactors.prod (fun p => p) :=
        Finset.prod_le_prod' h3
  have hdvd : n.primeFactors.prod (fun p => p) ≤ n :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have hpow : 3 ^ 9 ≤ 3 ^ n.primeFactors.card :=
    Nat.pow_le_pow_right (by decide : 0 < 3) hcard
  have h39 : 3 ^ 9 = 19683 := by decide
  omega
