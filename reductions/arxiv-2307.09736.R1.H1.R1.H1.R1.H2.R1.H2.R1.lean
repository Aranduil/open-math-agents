import OMAReductions.R_arxiv_2307_09736_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_arxiv_2307_09736_R1_H1_R1_H1_R1_H2_R1_H2_R1

open scoped BigOperators Classical

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → Odd n → n % 4 = 1 →
    (∀ k : ℕ, n ≤ 2 ^ k → n + 3 < 2 ^ k) →
    (¬ ∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ n = p ^ e ∧ p ^ e % 4 = 1) →
    (¬ ∃ a p e : ℕ, 1 ≤ a ∧ p.Prime ∧ 1 ≤ e ∧ p ^ e % 4 = 1 ∧
      n ≤ 2 ^ a * (p ^ e + 1) ∧ 2 ^ a * (p ^ e + 1) ≤ n + 3) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (3 : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → Odd n → n % 4 = 1 →
    (∀ k : ℕ, n ≤ 2 ^ k → n + 3 < 2 ^ k) →
    (¬ ∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ n = p ^ e ∧ p ^ e % 4 = 1) →
    (¬ ∃ a p e : ℕ, 1 ≤ a ∧ p.Prime ∧ 1 ≤ e ∧ p ^ e % 4 = 1 ∧
      n ≤ 2 ^ a * (p ^ e + 1) ∧ 2 ^ a * (p ^ e + 1) ≤ n + 3) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (3 : ℤ)

theorem main : H1 → H2 → OMA.R_arxiv_2307_09736_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2307_09736_R1_H1_R1_H1_R1_H2_R1_H2_R1
