import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at c = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ c : ℕ, c ≤ 75 → Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c ≠ 3^7*139^2 → ∃ K : ℕ, ∀ F : Finset ℕ, F ⊆ {5,13} →
    (∀ p ∈ F, ¬p ∣ c) → 65 ∣ c * ∏ p ∈ F, p →
    ∀ b : ℕ, Odd b → ∀ T : Finset ℕ, 4 ≤ T.card + F.card →
    (∀ p ∈ T, p.Prime ∧ ¬p ∣ 2^(6*b)*c ∧ p ≠ 5 ∧ p ≠ 13) →
    ((1+2^(6*b))/65) * (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) *
      (∏ p ∈ F, (1+p)) * (∏ p ∈ T, (1+p)) =
      (2*2^(6*b)) * ((c*(∏ p ∈ F, p))/65) * ∏ p ∈ T, p → T.card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, 75 < c → c ≤ 150 → Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c ≠ 3^7*139^2 → ∃ K : ℕ, ∀ F : Finset ℕ, F ⊆ {5,13} →
    (∀ p ∈ F, ¬p ∣ c) → 65 ∣ c * ∏ p ∈ F, p →
    ∀ b : ℕ, Odd b → ∀ T : Finset ℕ, 4 ≤ T.card + F.card →
    (∀ p ∈ T, p.Prime ∧ ¬p ∣ 2^(6*b)*c ∧ p ≠ 5 ∧ p ≠ 13) →
    ((1+2^(6*b))/65) * (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) *
      (∏ p ∈ F, (1+p)) * (∏ p ∈ T, (1+p)) =
      (2*2^(6*b)) * ((c*(∏ p ∈ F, p))/65) * ∏ p ∈ T, p → T.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 c hhi
  by_cases h : c ≤ 75
  · exact h1 c h
  · exact h2 c (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1
