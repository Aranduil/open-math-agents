import OMAReductions.R_oeis_a261352_R1_H1_R1_H2_R1

/-!
Refine H2 at K = 1200.
-/

namespace OMA.R_oeis_a261352_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a261352 (prime)

def H1 : Prop :=
  ∀ K : ℕ, 600 < K → K ≤ 1200 → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    4 * (Nat.sqrt (X + 1) + K) ≤
      {P : ℕ | P < X ∧ P.Prime ∧ (Nat.primeCounting P).Prime ∧ 11 ≤ (P + 2).minFac ∧
        ∀ l ∈ (P + 2).primeFactors, (Nat.primeCounting l).Prime}.ncard

def H2 : Prop :=
  ∀ K : ℕ, 1200 < K → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    4 * (Nat.sqrt (X + 1) + K) ≤
      {P : ℕ | P < X ∧ P.Prime ∧ (Nat.primeCounting P).Prime ∧ 11 ≤ (P + 2).minFac ∧
        ∀ l ∈ (P + 2).primeFactors, (Nat.primeCounting l).Prime}.ncard

theorem main : H1 → H2 → OMA.R_oeis_a261352_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 K hlo
  by_cases h : K ≤ 1200
  · exact h1 K hlo h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_oeis_a261352_R1_H1_R1_H2_R1_H2_R1
