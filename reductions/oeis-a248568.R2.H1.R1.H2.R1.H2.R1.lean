import OMAReductions.R_oeis_a248568_R2_H1_R1_H2_R1

/-!
Refine H2 at m = 1204.
-/

namespace OMA.R_oeis_a248568_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 602 < m → m ≤ 1204 → Odd m → Squarefree m →
    (¬ ∃ a b c : ℕ, m = 3^a * 5^b * 7^c) →
    (¬ ∃ p a : ℕ, p.Prime ∧ m = p^(a+1)) →
    (¬ ∃ p q s : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      m = (p+q-1)*s ∧ s.primeFactors ⊆ {p,q}) →
    ∃ (S : Finset ℕ) (d s k : ℕ), (∀ p ∈ S, Nat.Prime p) ∧ m = d*s ∧
      s ∣ (∏ p ∈ S, p) ∧ 0 < k ∧ (∏ p ∈ S, p) = d + k*(∏ p ∈ S, (p-1)) ∧
      (∏ p ∈ S, p) ≤ d*m

def H2 : Prop :=
  ∀ m : ℕ, 1204 < m → Odd m → Squarefree m →
    (¬ ∃ a b c : ℕ, m = 3^a * 5^b * 7^c) →
    (¬ ∃ p a : ℕ, p.Prime ∧ m = p^(a+1)) →
    (¬ ∃ p q s : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      m = (p+q-1)*s ∧ s.primeFactors ⊆ {p,q}) →
    ∃ (S : Finset ℕ) (d s k : ℕ), (∀ p ∈ S, Nat.Prime p) ∧ m = d*s ∧
      s ∣ (∏ p ∈ S, p) ∧ 0 < k ∧ (∏ p ∈ S, p) = d + k*(∏ p ∈ S, (p-1)) ∧
      (∏ p ∈ S, p) ≤ d*m

theorem main : H1 → H2 → OMA.R_oeis_a248568_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1204
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a248568_R2_H1_R1_H2_R1_H2_R1
