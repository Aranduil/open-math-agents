import OMAReductions.R_arxiv_2307_09736_R1_H2_R1_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at n = 450.
-/

namespace OMA.R_arxiv_2307_09736_R1_H2_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → Even n → (∀ k : ℕ, n ≤ 2 ^ k → n + 3 < 2 ^ k) →
    (∀ a p : ℕ, p.Prime → p % 4 = 3 → n ≠ 2 ^ a * (p + 1) ∧ n + 2 ≠ 2 ^ a * (p + 1)) →
    (∀ p : ℕ, p.Prime → p % 4 = 1 → n ≠ p + 1) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (3 : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 600 → Even n → (∀ k : ℕ, n ≤ 2 ^ k → n + 3 < 2 ^ k) →
    (∀ a p : ℕ, p.Prime → p % 4 = 3 → n ≠ 2 ^ a * (p + 1) ∧ n + 2 ≠ 2 ^ a * (p + 1)) →
    (∀ p : ℕ, p.Prime → p % 4 = 1 → n ≠ p + 1) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (3 : ℤ)

theorem main : H1 → H2 → OMA.R_arxiv_2307_09736_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2307_09736_R1_H2_R1_H3_R1_H2_R1_H1_R1
