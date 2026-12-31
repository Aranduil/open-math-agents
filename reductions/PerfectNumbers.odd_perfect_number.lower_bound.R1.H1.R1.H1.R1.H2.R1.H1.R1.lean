import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → Odd n → n.Perfect → n ≤ 10 ^ 1500 → n.Coprime 105 →
    10^1238 < (∏ p ∈ n.primeFactors, p^(if p ≤ 23815 then min (n.factorization p)
      (if p = 17 then 24 else if p = 19 then 38 else 42) else n.factorization p)) → (n.factorization 11 ≤ 148 ∧ n.factorization 13 ≤ 154 ∧ n.factorization 17 ≤ 124 ∧
      n.factorization 19 ≤ 132 ∧ n.factorization 23 ≤ 120) → ¬ 11^6 * 13^4 * 17^2 * 19^4 * 23^4 ∣ n

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → Odd n → n.Perfect → n ≤ 10 ^ 1500 → n.Coprime 105 →
    10^1238 < (∏ p ∈ n.primeFactors, p^(if p ≤ 23815 then min (n.factorization p)
      (if p = 17 then 24 else if p = 19 then 38 else 42) else n.factorization p)) → (n.factorization 11 ≤ 148 ∧ n.factorization 13 ≤ 154 ∧ n.factorization 17 ≤ 124 ∧
      n.factorization 19 ≤ 132 ∧ n.factorization 23 ≤ 120) → ¬ 11^6 * 13^4 * 17^2 * 19^4 * 23^4 ∣ n

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H2_R1_H1_R1
