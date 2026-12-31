import OMAReductions.R_arxiv_2307_09736_R2_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at n = 450.
-/

namespace OMA.R_arxiv_2307_09736_R2_H2_R1_H2_R1_H1_R1

open Finset Matrix

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → Even n →
    (¬ ∃ k : ℕ, n ≤ 2^k ∧ 2^k ≤ n+3) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ n ≤ p^k+1 ∧
      (p^k+1 ≤ n+1 ∨ (p^k % 4 = 3 ∧ p^k+1 ≤ n+3))) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ (3 : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 600 → Even n →
    (¬ ∃ k : ℕ, n ≤ 2^k ∧ 2^k ≤ n+3) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ n ≤ p^k+1 ∧
      (p^k+1 ≤ n+1 ∨ (p^k % 4 = 3 ∧ p^k+1 ≤ n+3))) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ (3 : ℤ)

theorem main : H1 → H2 → OMA.R_arxiv_2307_09736_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2307_09736_R2_H2_R1_H2_R1_H1_R1
