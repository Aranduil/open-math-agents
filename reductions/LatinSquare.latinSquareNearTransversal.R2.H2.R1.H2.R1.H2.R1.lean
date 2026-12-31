import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1_H2_R1

-- Reduction LatinSquare.latinSquareNearTransversal.R2.H2.R1.H2.R1.H2.R1 of step LatinSquare.latinSquareNearTransversal.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh

open Finset
open scoped BigOperators

namespace OMA.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1_H2_R1_H2_R1

open OMA.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (L : LatinSquare n), n % 2 = 0 → n % 2 ≠ 0 → 2 ≤ n →
    let D (T : LatinSquare n) := univ.filter (fun x : Fin n × Fin n ↦ L.mat x.1 x.2 ≠ T.mat x.1 x.2)
    (∀ T : LatinSquare n, (∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G),
      ∀ i j, h (T.mat i j) = f i * g j) → n + 1 < (D T).card) →
    (∀ (T : LatinSquare n) (s : Fin n → Finset (Fin n × Fin n)),
      (∀ b, (s b).card = n ∧ Function.Injective (fun x : s b ↦ x.val.1) ∧
        Function.Injective (fun x : s b ↦ x.val.2) ∧
        Function.Injective (fun x : s b ↦ T.mat x.val.1 x.val.2)) →
      (∀ x, (∑ b : Fin n, if x ∈ s b then 1 else 0) ≤ 1) → 3 * n ≤ (D T).card) →
    (∀ (T : LatinSquare n) (m : ℕ), (∃ label : Fin n × Fin n → Fin m,
      ∀ g : Fin m, ∃ (B cap : ℕ) (s : Fin B → Finset (Fin n × Fin n)),
        cap * 2 < B ∧ (∀ b, (s b).card = n - 1 ∧ Function.Injective (fun x : s b ↦ x.val.1) ∧
          Function.Injective (fun x : s b ↦ x.val.2) ∧
          Function.Injective (fun x : s b ↦ T.mat x.val.1 x.val.2)) ∧
        (∀ x, (∑ b : Fin B, if x ∈ s b then 1 else 0) ≤ cap) ∧
        (∀ b, ∀ x ∈ s b, label x = g)) → 3 * m ≤ (D T).card) →
    ∃ ρ σ, IsNearTransversal L ρ σ

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (L : LatinSquare n), n % 2 ≠ 0 → n % 2 ≠ 0 → 2 ≤ n →
    let D (T : LatinSquare n) := univ.filter (fun x : Fin n × Fin n ↦ L.mat x.1 x.2 ≠ T.mat x.1 x.2)
    (∀ T : LatinSquare n, (∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G),
      ∀ i j, h (T.mat i j) = f i * g j) → n + 1 < (D T).card) →
    (∀ (T : LatinSquare n) (s : Fin n → Finset (Fin n × Fin n)),
      (∀ b, (s b).card = n ∧ Function.Injective (fun x : s b ↦ x.val.1) ∧
        Function.Injective (fun x : s b ↦ x.val.2) ∧
        Function.Injective (fun x : s b ↦ T.mat x.val.1 x.val.2)) →
      (∀ x, (∑ b : Fin n, if x ∈ s b then 1 else 0) ≤ 1) → 3 * n ≤ (D T).card) →
    (∀ (T : LatinSquare n) (m : ℕ), (∃ label : Fin n × Fin n → Fin m,
      ∀ g : Fin m, ∃ (B cap : ℕ) (s : Fin B → Finset (Fin n × Fin n)),
        cap * 2 < B ∧ (∀ b, (s b).card = n - 1 ∧ Function.Injective (fun x : s b ↦ x.val.1) ∧
          Function.Injective (fun x : s b ↦ x.val.2) ∧
          Function.Injective (fun x : s b ↦ T.mat x.val.1 x.val.2)) ∧
        (∀ x, (∑ b : Fin B, if x ∈ s b then 1 else 0) ≤ cap) ∧
        (∀ b, ∀ x ∈ s b, label x = g)) → 3 * m ≤ (D T).card) →
    ∃ ρ σ, IsNearTransversal L ρ σ

theorem main : H1 → H2 →
    OMA.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n L
  by_cases hc : n % 2 = 0
  · exact @h1 n L hc
  · exact @h2 n L hc

end OMA.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1_H2_R1_H2_R1
