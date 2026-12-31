import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H2_R1_H1_R1

-- Reduction LatinSquare.latinSquareNearTransversal.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step LatinSquare.latinSquareNearTransversal.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H2_R1_H1_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → n % 2 ≠ 0 → n ≤ 300 → 5 ≤ n → Odd n → ∀ (L : LatinSquare n),
    (¬ ∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G), ∀ i j, h (L.mat i j) = f i * g j) →
    ∃ ρ σ, IsNearTransversal L ρ σ

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → n % 2 ≠ 0 → n ≤ 300 → 5 ≤ n → Odd n → ∀ (L : LatinSquare n),
    (¬ ∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G), ∀ i j, h (L.mat i j) = f i * g j) →
    ∃ ρ σ, IsNearTransversal L ρ σ

theorem main : H1 → H2 →
    OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H2_R1_H1_R1_H2_R1
