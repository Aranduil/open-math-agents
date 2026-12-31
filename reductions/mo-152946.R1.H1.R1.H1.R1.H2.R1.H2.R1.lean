import OMAReductions.R_mo_152946_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_mo_152946_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_mo_152946 PrimeTransfer Finset

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → (∀ d : ℕ, ∃ t ≥ d, ∃ p : ℕ, p.Prime ∧ ∃ q ∈ (f^[t] n).primeFactors,
      d < q ∧ q < p ∧ (∀ s ≤ t, (f^[s] n).factorization p < q) ∧
      (∀ s ≤ t, ∀ u ≥ t+1,
        (f^[s] n).factorization p + d < (f^[u] n).factorization p) ∧
      (∀ u ≥ t, p^d ≤ (f^[u] n).factorization q) ∧
      d < ((f^[t] n).factorization q).factorization p) →
    ∃ r : ℕ, r.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → (∀ d : ℕ, ∃ t ≥ d, ∃ p : ℕ, p.Prime ∧ ∃ q ∈ (f^[t] n).primeFactors,
      d < q ∧ q < p ∧ (∀ s ≤ t, (f^[s] n).factorization p < q) ∧
      (∀ s ≤ t, ∀ u ≥ t+1,
        (f^[s] n).factorization p + d < (f^[u] n).factorization p) ∧
      (∀ u ≥ t, p^d ≤ (f^[u] n).factorization q) ∧
      d < ((f^[t] n).factorization q).factorization p) →
    ∃ r : ℕ, r.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B

theorem main : H1 → H2 → OMA.R_mo_152946_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_152946_R1_H1_R1_H1_R1_H2_R1_H2_R1
