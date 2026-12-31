import OMAReductions.R_OeisA232194_conjecture_6_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 8000.
-/

namespace OMA.R_OeisA232194_conjecture_6_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 4000 < n → n ≤ 8000 → ∃ u v w : ℕ, 0 < u ∧ u < v ∧ v < w ∧ w < n ∧
    ∀ q ∈ ({u, v, w} : Finset ℕ), (n - q).Prime ∧
      ((n * q ^ 2 + 1).Prime ∨ ∃ r : ℕ, r.Prime ∧ n * q ^ 2 + 1 = r ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 8000 < n → ∃ u v w : ℕ, 0 < u ∧ u < v ∧ v < w ∧ w < n ∧
    ∀ q ∈ ({u, v, w} : Finset ℕ), (n - q).Prime ∧
      ((n * q ^ 2 + 1).Prime ∨ ∃ r : ℕ, r.Prime ∧ n * q ^ 2 + 1 = r ^ 2)

theorem main : H1 → H2 → OMA.R_OeisA232194_conjecture_6_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 8000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA232194_conjecture_6_R1_H2_R1_H1_R1_H2_R1_H2_R1
