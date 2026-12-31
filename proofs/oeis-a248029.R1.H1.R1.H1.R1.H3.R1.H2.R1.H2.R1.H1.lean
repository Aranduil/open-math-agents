import OMAReductions.R_oeis_a248029_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a248029.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a248029.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 602 < n → n ≤ 1204 → Odd n →     Odd (∑ d ∈ n.divisors, d) → IsSquare n →     (∀ k t : ℕ, 2^k ∣ (∑ d ∈ n.divisors, d) →       (∀ p ∈ n.primeFactors, 2*t+3 ≤ p) →       (2*t+1)*(2^(k+1))^2 < 2*(n.primeFactors.card+t)+1) →     (∀ b t : ℕ, n = b*t → t.Coprime b → Odd t → Squarefree t → 2*b < (∑ j ∈ b.divisors, j)) ∧     (∀ a u : ℕ, n = 2^a*u → Odd u → 2*u < (∑ j ∈ u.divisors, j)) ∧     (∀ a u d : ℕ, n = 2^a*u → Odd u → d ∣ (∑ j ∈ u.divisors, j) → u+1 < d → 2*u < d) ∧     (∀ d : ℕ, d ∣ 2*(∑ j ∈ n.divisors, j) → n+2 < d → 2*n < d) →     ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ (m+n) ∣ Nat.totient m * (∑ j ∈ n.divisors, j)

theorem OMA.solution : OMA.R_oeis_a248029_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hodd _ hsquare _ h
  have hsum := h.2.1 0 n (by simp) hodd
  exfalso
  apply (not_lt_of_ge ?_) hsum
  obtain ⟨r, rfl⟩ := hsquare
  have hmin : 25 ≤ r := by
    by_contra! hlt
    have := Nat.mul_self_le_mul_self (show r ≤ 24 by omega)
    omega
  have hmax : r ≤ 34 := by
    by_contra! hgt
    have := Nat.mul_self_le_mul_self (show 35 ≤ r by omega)
    omega
  obtain ⟨k, hk⟩ := (Nat.odd_mul.mp hodd).1
  have cases : r = 25 ∨ r = 27 ∨ r = 29 ∨ r = 31 ∨ r = 33 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
