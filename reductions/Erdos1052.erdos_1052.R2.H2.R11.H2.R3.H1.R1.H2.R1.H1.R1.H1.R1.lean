import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at c = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ c : ℕ, c ≤ 75 → Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    ∃ L : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) →
      (2^a+1) * (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) *
        (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * ∏ p ∈ S, p →
      (S.filter (fun p => (1+p).primeFactors ⊆ {2})).card ≤ L

def H2 : Prop :=
  ∀ c : ℕ, 75 < c → c ≤ 150 → Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    ∃ L : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) →
      (2^a+1) * (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) *
        (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * ∏ p ∈ S, p →
      (S.filter (fun p => (1+p).primeFactors ⊆ {2})).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 c hhi
  by_cases h : c ≤ 75
  · exact h1 c h
  · exact h2 c (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H1_R1_H2_R1_H1_R1_H1_R1
