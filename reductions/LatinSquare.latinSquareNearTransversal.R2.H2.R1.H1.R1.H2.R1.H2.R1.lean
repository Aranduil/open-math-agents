import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1_H1_R1_H2_R1

-- Reduction LatinSquare.latinSquareNearTransversal.R2.H2.R1.H1.R1.H2.R1.H2.R1 of step LatinSquare.latinSquareNearTransversal.R2.H2.R1.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1_H1_R1_H2_R1_H2_R1

open Finset
open scoped Classical
open OMA.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (L T : LatinSquare n) (s : Fin n → Finset (Fin n × Fin n)), n % 2 = 0 → n % 2 ≠ 0 → 2 ≤ n →
    let D := univ.filter (fun x : Fin n × Fin n ↦ L.mat x.1 x.2 ≠ T.mat x.1 x.2)
    (∀ b, (s b).card = n ∧ Function.Injective (fun x : s b ↦ x.val.1) ∧
      Function.Injective (fun x : s b ↦ x.val.2) ∧
      Function.Injective (fun x : s b ↦ T.mat x.val.1 x.val.2)) →
    (∀ x, (∑ b : Fin n, if x ∈ s b then 1 else 0) ≤ 1) →
    (∀ b, 2 ≤ (s b ∩ D).card) → D.card < 3 * n →
    (∀ r t : Fin n, ¬ ∀ x ∈ D, x.1 = r ∨ x.1 = t) →
    3 * n - D.card ≤ ((univ : Finset (Fin n)).filter fun b ↦ (s b ∩ D).card = 2).card →
    (¬ ∃ R : Finset (Fin n), R.card = 3 ∧
      ((∀ i j, L.mat i j ≠ T.mat i j → i ∈ R) ∨
       (∀ i j, L.mat i j ≠ T.mat i j → j ∈ R) ∨
       (∀ i j, L.mat i j ≠ T.mat i j → T.mat i j ∈ R))) →
    (∀ b, ∀ E : Finset (Fin n × Fin n), E.card ≤ 3 →
      (∀ x ∈ E, ∀ y ∈ E, x.1 = y.1 ∨ x.2 = y.2 ∨ L.mat x.1 x.2 = L.mat y.1 y.2 → x = y) →
      E.card + 2 ≤ (s b ∩ D).card + ((s b \ D).filter (fun y =>
        ∃ x ∈ E, x.1 = y.1 ∨ x.2 = y.2 ∨ L.mat x.1 x.2 = L.mat y.1 y.2)).card) →
    ∃ ρ σ, IsNearTransversal L ρ σ

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (L T : LatinSquare n) (s : Fin n → Finset (Fin n × Fin n)), n % 2 ≠ 0 → n % 2 ≠ 0 → 2 ≤ n →
    let D := univ.filter (fun x : Fin n × Fin n ↦ L.mat x.1 x.2 ≠ T.mat x.1 x.2)
    (∀ b, (s b).card = n ∧ Function.Injective (fun x : s b ↦ x.val.1) ∧
      Function.Injective (fun x : s b ↦ x.val.2) ∧
      Function.Injective (fun x : s b ↦ T.mat x.val.1 x.val.2)) →
    (∀ x, (∑ b : Fin n, if x ∈ s b then 1 else 0) ≤ 1) →
    (∀ b, 2 ≤ (s b ∩ D).card) → D.card < 3 * n →
    (∀ r t : Fin n, ¬ ∀ x ∈ D, x.1 = r ∨ x.1 = t) →
    3 * n - D.card ≤ ((univ : Finset (Fin n)).filter fun b ↦ (s b ∩ D).card = 2).card →
    (¬ ∃ R : Finset (Fin n), R.card = 3 ∧
      ((∀ i j, L.mat i j ≠ T.mat i j → i ∈ R) ∨
       (∀ i j, L.mat i j ≠ T.mat i j → j ∈ R) ∨
       (∀ i j, L.mat i j ≠ T.mat i j → T.mat i j ∈ R))) →
    (∀ b, ∀ E : Finset (Fin n × Fin n), E.card ≤ 3 →
      (∀ x ∈ E, ∀ y ∈ E, x.1 = y.1 ∨ x.2 = y.2 ∨ L.mat x.1 x.2 = L.mat y.1 y.2 → x = y) →
      E.card + 2 ≤ (s b ∩ D).card + ((s b \ D).filter (fun y =>
        ∃ x ∈ E, x.1 = y.1 ∨ x.2 = y.2 ∨ L.mat x.1 x.2 = L.mat y.1 y.2)).card) →
    ∃ ρ σ, IsNearTransversal L ρ σ

theorem main : H1 → H2 →
    OMA.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n L T s
  by_cases hc : n % 2 = 0
  · exact @h1 n L T s hc
  · exact @h2 n L T s hc

end OMA.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1_H1_R1_H2_R1_H2_R1
