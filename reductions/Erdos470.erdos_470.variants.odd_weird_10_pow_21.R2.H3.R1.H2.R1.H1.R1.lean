import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2_H3_R1_H2_R1

/-!
Bisect H1 band (10300, 20600] at n = 15450.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 10300 < n → n ≤ 15450 → n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    ((3 ∣ n ∧ 5 ∣ n ∧ 3 ≤ n.primeFactors.card) ∨
     (3 ∣ n ∧ ¬ 5 ∣ n ∧ 4 ≤ n.primeFactors.card) ∨
     (¬ 3 ∣ n ∧ 5 ∣ n ∧ 7 ≤ n.primeFactors.card)) →
    n.Pseudoperfect

def H2 : Prop :=
  ∀ n : ℕ, 15450 < n → n ≤ 20600 → n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    ((3 ∣ n ∧ 5 ∣ n ∧ 3 ≤ n.primeFactors.card) ∨
     (3 ∣ n ∧ ¬ 5 ∣ n ∧ 4 ≤ n.primeFactors.card) ∨
     (¬ 3 ∣ n ∧ 5 ∣ n ∧ 7 ≤ n.primeFactors.card)) →
    n.Pseudoperfect

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 15450
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2_H3_R1_H2_R1_H1_R1
