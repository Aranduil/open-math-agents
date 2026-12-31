import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1_H2_R1_H2_R1

-- Reduction LatinSquare.latinSquareNearTransversal.R2.H1.R1.H2.R1.H2.R1.H2.R1 of step LatinSquare.latinSquareNearTransversal.R2.H1.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 300 < n → ∀ (T : LatinSquare n), Even n → 2 ≤ n →
    (∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G),
      (∀ i j, h (T.mat i j) = f i * g j) ∧
      (¬ ∃ σ : G ≃ G, Function.Injective (fun x : G => x * σ x))) →
    ∃ S : Finset (Fin n × Fin n),
      S.card = n - 1 ∧
      Function.Injective (fun x : S => x.val.1) ∧
      Function.Injective (fun x : S => x.val.2) ∧
      Function.Injective (fun x : S => T.mat x.val.1 x.val.2)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 300 < n → ∀ (T : LatinSquare n), Even n → 2 ≤ n →
    (∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G),
      (∀ i j, h (T.mat i j) = f i * g j) ∧
      (¬ ∃ σ : G ≃ G, Function.Injective (fun x : G => x * σ x))) →
    ∃ S : Finset (Fin n × Fin n),
      S.card = n - 1 ∧
      Function.Injective (fun x : S => x.val.1) ∧
      Function.Injective (fun x : S => x.val.2) ∧
      Function.Injective (fun x : S => T.mat x.val.1 x.val.2)

theorem main : H1 → H2 →
    OMA.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1_H2_R1_H2_R1_H2_R1
