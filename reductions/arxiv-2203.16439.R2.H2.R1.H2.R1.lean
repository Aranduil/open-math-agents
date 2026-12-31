import OMAReductions.R_arxiv_2203_16439_R2_H2_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_arxiv_2203_16439_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 600 → (¬ ∃ k : ℕ, m = 2 ^ k) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ,
      ((∀ i j, H i j = 1 ∨ H i j = -1) ∧
        H * H.transpose = (((2 * m) ^ 2 : ℕ) : ℤ) • (1 : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ)) ∧
      ∃ X : Fin ((2 * m) ^ 2) → ℤ, (∀ i, X i = 1 ∨ X i = -1) ∧
        H.mulVec X = (2 * (m : ℤ)) • X

def H2 : Prop :=
  ∀ m : ℕ, 600 < m → (¬ ∃ k : ℕ, m = 2 ^ k) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ,
      ((∀ i j, H i j = 1 ∨ H i j = -1) ∧
        H * H.transpose = (((2 * m) ^ 2 : ℕ) : ℤ) • (1 : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ)) ∧
      ∃ X : Fin ((2 * m) ^ 2) → ℤ, (∀ i, X i = 1 ∨ X i = -1) ∧
        H.mulVec X = (2 * (m : ℤ)) • X

theorem main : H1 → H2 → OMA.R_arxiv_2203_16439_R2_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 600
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2203_16439_R2_H2_R1_H2_R1
