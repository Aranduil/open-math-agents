import OMAReductions.R_LatinSquare_oddOrderLatinSquareTransversal_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R1_H2_R1_H1_R1_H1_R1

open LatinSquare

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → Odd n → ∀ (L : LatinSquare n),
    (¬ ∃ (G : Type) (_ : Group G) (α β : Fin n ≃ G) (γ : G ≃ Fin n), ∀ i j, L.mat i j = γ (α i * β j)) →
    (¬ ∃ rows cols : Equiv.Perm (Fin n), ∀ i j, L.mat (rows i) (cols j) = L.mat (rows j) (cols i)) →
    (¬ ∃ M : LatinSquare n, L.Orthogonal M) → ∃ ρ σ, IsNearTransversal L ρ σ

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → Odd n → ∀ (L : LatinSquare n),
    (¬ ∃ (G : Type) (_ : Group G) (α β : Fin n ≃ G) (γ : G ≃ Fin n), ∀ i j, L.mat i j = γ (α i * β j)) →
    (¬ ∃ rows cols : Equiv.Perm (Fin n), ∀ i j, L.mat (rows i) (cols j) = L.mat (rows j) (cols i)) →
    (¬ ∃ M : LatinSquare n, L.Orthogonal M) → ∃ ρ σ, IsNearTransversal L ρ σ

theorem main : H1 → H2 → OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R1_H2_R1_H1_R1_H1_R1
