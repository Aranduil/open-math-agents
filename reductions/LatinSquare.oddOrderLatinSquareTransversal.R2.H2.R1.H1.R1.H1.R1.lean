import OMAReductions.R_LatinSquare_oddOrderLatinSquareTransversal_R2_H2_R1_H1_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R2_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → Odd (k + 1) → ∀ L : LatinSquare (k + 1),
    ¬ (∃ a b : ℕ, a < (k + 1) ∧ b < (k + 1) ∧ (k + 1) = a * b ∧
      ∃ (R C S : (Fin a × Fin b) ≃ Fin (k + 1)) (Q : LatinSquare a)
        (B : Fin a → Fin a → LatinSquare b),
        ∀ i j u v, L.mat (R (i,u)) (C (j,v)) = S (Q.mat i j, (B i j).mat u v)) →
    (∀ i : Fin k, L.mat i.castSucc i.castSucc = i.castSucc) →
    L.mat (Fin.last k) (Fin.last k) ≠ Fin.last k →
    (¬ ∃ σ, IsTransversal L σ) →
    ∃ (E : Finset (Fin (k+1) × Fin (k+1))) (A B : Finset (Fin (k+1)))
      (r c w : Fin (k+1) → ℤ),
      100 * E.card ≤ (k+1)^2 ∧ k+1 ≤ 20 * A.card ∧ k+1 ≤ 20 * B.card ∧
      (∀ a ∈ A, ∀ b ∈ B, ∀ t : ℤ,
        w a - w b - 100*t < -12 ∨ 12 < w a - w b - 100*t) ∧
      ∀ i j, (i,j) ∉ E → ∃ t : ℤ,
        -2 ≤ r i + c j - w (L.mat i j) - 100*t ∧
        r i + c j - w (L.mat i j) - 100*t ≤ 2

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → Odd (k + 1) → ∀ L : LatinSquare (k + 1),
    ¬ (∃ a b : ℕ, a < (k + 1) ∧ b < (k + 1) ∧ (k + 1) = a * b ∧
      ∃ (R C S : (Fin a × Fin b) ≃ Fin (k + 1)) (Q : LatinSquare a)
        (B : Fin a → Fin a → LatinSquare b),
        ∀ i j u v, L.mat (R (i,u)) (C (j,v)) = S (Q.mat i j, (B i j).mat u v)) →
    (∀ i : Fin k, L.mat i.castSucc i.castSucc = i.castSucc) →
    L.mat (Fin.last k) (Fin.last k) ≠ Fin.last k →
    (¬ ∃ σ, IsTransversal L σ) →
    ∃ (E : Finset (Fin (k+1) × Fin (k+1))) (A B : Finset (Fin (k+1)))
      (r c w : Fin (k+1) → ℤ),
      100 * E.card ≤ (k+1)^2 ∧ k+1 ≤ 20 * A.card ∧ k+1 ≤ 20 * B.card ∧
      (∀ a ∈ A, ∀ b ∈ B, ∀ t : ℤ,
        w a - w b - 100*t < -12 ∨ 12 < w a - w b - 100*t) ∧
      ∀ i j, (i,j) ∉ E → ∃ t : ℤ,
        -2 ≤ r i + c j - w (L.mat i j) - 100*t ∧
        r i + c j - w (L.mat i j) - 100*t ≤ 2

theorem main : H1 → H2 → OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R2_H2_R1_H1_R1_H1_R1
