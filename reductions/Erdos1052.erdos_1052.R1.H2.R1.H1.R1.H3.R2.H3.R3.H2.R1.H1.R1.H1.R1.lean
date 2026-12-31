import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R3_H2_R1_H1_R1

/-!
Bisect H1 at K = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ K p E : ℕ, K ≤ 75 → p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) → n.factorization p ≤ E →
    ((n.primeFactors \ S).filter (fun q => ¬ p ∣ 1 + q ^ n.factorization q)).card ≤ A

def H2 : Prop :=
  ∀ K p E : ℕ, 75 < K → K ≤ 150 → p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) → n.factorization p ≤ E →
    ((n.primeFactors \ S).filter (fun q => ¬ p ∣ 1 + q ^ n.factorization q)).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 K p E hhi
  by_cases h : K ≤ 75
  · exact h1 K p E h
  · exact h2 K p E (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1
