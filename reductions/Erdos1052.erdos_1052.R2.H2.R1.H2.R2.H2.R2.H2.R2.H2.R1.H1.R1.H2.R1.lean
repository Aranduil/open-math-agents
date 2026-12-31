import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1_H1_R1

/-!
Refine H2 at q = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ q e : ℕ, 150 < q → q ≤ 300 → q ≤ 300 → q.Prime → q % 12 = 5 → 2 ≤ e → Odd e →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card → Even a → q ∣ 1+2^a →
      S ⊆ Finset.Icc 3 ((1+2^a)*(1+q^e)) → 3 ∈ S →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*q^e) → (∀ p ∈ S, p % 3 ≠ 2) →
      (1+2^a)*(1+q^e)*(∏ p ∈ S, (1+p)) = (2^(a+1)*q^e)*(∏ p ∈ S, p) →
      (1 + q ^ e).factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      ∀ p ∈ S, p % 12 = 7 → (1+p).factorization 2 ≤ V

def H2 : Prop :=
  ∀ q e : ℕ, 300 < q → q ≤ 300 → q.Prime → q % 12 = 5 → 2 ≤ e → Odd e →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card → Even a → q ∣ 1+2^a →
      S ⊆ Finset.Icc 3 ((1+2^a)*(1+q^e)) → 3 ∈ S →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*q^e) → (∀ p ∈ S, p % 3 ≠ 2) →
      (1+2^a)*(1+q^e)*(∏ p ∈ S, (1+p)) = (2^(a+1)*q^e)*(∏ p ∈ S, p) →
      (1 + q ^ e).factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      ∀ p ∈ S, p % 12 = 7 → (1+p).factorization 2 ≤ V

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 q e hlo
  by_cases h : q ≤ 300
  · exact h1 q e hlo h
  · exact h2 q e (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1_H1_R1_H2_R1
