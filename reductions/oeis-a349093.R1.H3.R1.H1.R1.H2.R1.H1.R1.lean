import OMAReductions.R_oeis_a349093_R1_H3_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at m = 450.
-/

namespace OMA.R_oeis_a349093_R1_H3_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a349093
open OMA.S_oeis_a349093
open NonprimeThreshold
open OMA.S_oeis_a349093
open OMA.S_oeis_a349093

def H1 : Prop :=
  ∀ m t : ℕ, 300 < m → m ≤ 450 → 201 < m → 10^35 < t^2 → t^2 ∈ (P m).divisors →
    (t-1)*(t+1) ∣ P m / t^2 →
    ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p ∣ m → q ∣ m →
      p ^ (m-1).factorial.factorization p ∣ (t-1)*(t+1) →
      ¬ q ^ (m-1).factorial.factorization q ∣ t^2

def H2 : Prop :=
  ∀ m t : ℕ, 450 < m → m ≤ 600 → 201 < m → 10^35 < t^2 → t^2 ∈ (P m).divisors →
    (t-1)*(t+1) ∣ P m / t^2 →
    ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p ∣ m → q ∣ m →
      p ^ (m-1).factorial.factorization p ∣ (t-1)*(t+1) →
      ¬ q ^ (m-1).factorial.factorization q ∣ t^2

theorem main : H1 → H2 → OMA.R_oeis_a349093_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 m t hlo hhi
  by_cases h : m ≤ 450
  · exact h1 m t hlo h
  · exact h2 m t (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a349093_R1_H3_R1_H1_R1_H2_R1_H1_R1
