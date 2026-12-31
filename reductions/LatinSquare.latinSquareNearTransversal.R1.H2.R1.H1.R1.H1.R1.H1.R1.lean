import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 6 ≤ n → Even n → n % 4 = 0 → ∀ (L : LatinSquare n),
    (¬ ∃ f g h : Equiv.Perm (Fin n), ∀ i j, h (L.mat i j) = f i + g j) →
    (¬ ∃ (K : Type) (_ : Field K) (f g h : Fin n ≃ K), ∀ i j, h (L.mat i j) = f i + g j) →
    ∃ ρ σ, IsNearTransversal L ρ σ

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → 6 ≤ n → Even n → n % 4 = 0 → ∀ (L : LatinSquare n),
    (¬ ∃ f g h : Equiv.Perm (Fin n), ∀ i j, h (L.mat i j) = f i + g j) →
    (¬ ∃ (K : Type) (_ : Field K) (f g h : Fin n ≃ K), ∀ i j, h (L.mat i j) = f i + g j) →
    ∃ ρ σ, IsNearTransversal L ρ σ

theorem main : H1 → H2 → OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H1_R1_H1_R1_H1_R1
