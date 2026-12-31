import OMAReductions.R_mo_152946_R1_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at n = 450.
-/

namespace OMA.R_mo_152946_R1_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.S_mo_152946 PrimeTransfer Finset

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → (∀ d : ℕ, ∃ t ≥ d, ∃ p : ℕ, p.Prime ∧ ∃ q ∈ (f^[t] n).primeFactors,
      d < q ∧ q < p ∧ (∀ s ≤ t, (f^[s] n).factorization p < q) ∧
      (∀ s ≤ t, ∀ u ≥ t+1,
        (f^[s] n).factorization p + d < (f^[u] n).factorization p) ∧
      (∀ u ≥ t, p^d ≤ (f^[u] n).factorization q) ∧
      d < ((f^[t] n).factorization q).factorization p) →
    ∃ r : ℕ, r.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 600 → (∀ d : ℕ, ∃ t ≥ d, ∃ p : ℕ, p.Prime ∧ ∃ q ∈ (f^[t] n).primeFactors,
      d < q ∧ q < p ∧ (∀ s ≤ t, (f^[s] n).factorization p < q) ∧
      (∀ s ≤ t, ∀ u ≥ t+1,
        (f^[s] n).factorization p + d < (f^[u] n).factorization p) ∧
      (∀ u ≥ t, p^d ≤ (f^[u] n).factorization q) ∧
      d < ((f^[t] n).factorization q).factorization p) →
    ∃ r : ℕ, r.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B

theorem main : H1 → H2 → OMA.R_mo_152946_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_152946_R1_H1_R1_H1_R1_H2_R1_H1_R1
