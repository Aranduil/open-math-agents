import OMAReductions.R_Green28_green_28_R2_H2_R1_H2_R1

-- Reduction Green28.green_28.R2.H2.R1.H2.R1.H2.R1 of step Green28.green_28.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Green28_green_28_R2_H2_R1_H2_R1_H2_R1

open Finset Polynomial OMA.R_Green28_green_28_R2_H2_R1
open OMA.R_Green28_green_28_R2_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (P Q : ℝ[X]), Nonempty (ℝ[X]) → P.Monic → Q.Monic →
    (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 6 ≤ P.natDegree →
    P.natDegree < Q.natDegree →
    (∃ k ≤ P.natDegree, (P*Q).reverse.coeff k ≠ (P*Q).coeff k) →
    (∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1) →
    4 ≤ P.support.card →
    (∃ n, ∃ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 ∧ z.im ≠ 0) →

    let A := P.support
    let B := Q.support
    let rep := fun S T : Finset ℕ => ∃ t ∈ S, ∃ k ∈ S, k ≠ t ∧
      ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ∃ u ∈ T, ∃ v ∈ T, t+x=k+u ∧ t+y=k+v
    ((A ×ˢ B).image (fun p => p.1+p.2)).card + (A ∪ B).card ≤ A.card * B.card →
    (A.card ≤ B.card → rep A B) → (B.card ≤ A.card → rep B A) →
    ∀ δ : ℝ, 0 < δ → 4 * δ ≤ 1 →
    (∀ i ∈ A, ∀ j ∈ B, δ ≤ P.coeff i * Q.coeff j) →
    (∃ i ∈ A, ∃ j ∈ B, P.coeff i * Q.coeff j = δ) →
    (∀ i ∈ A, ∀ j ∈ B, P.coeff i * Q.coeff j = δ →
       ∃ k ∈ A, ∃ l ∈ B, ∃ u ∈ A, ∃ v ∈ B,
         k ≠ i ∧ u ≠ i ∧ u ≠ k ∧ k+l=i+j ∧ u+v=i+j) →
    ∀ i, P.coeff i = 0 ∨ P.coeff i = 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (P Q : ℝ[X]), ¬ Nonempty (ℝ[X]) → P.Monic → Q.Monic →
    (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 6 ≤ P.natDegree →
    P.natDegree < Q.natDegree →
    (∃ k ≤ P.natDegree, (P*Q).reverse.coeff k ≠ (P*Q).coeff k) →
    (∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1) →
    4 ≤ P.support.card →
    (∃ n, ∃ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 ∧ z.im ≠ 0) →

    let A := P.support
    let B := Q.support
    let rep := fun S T : Finset ℕ => ∃ t ∈ S, ∃ k ∈ S, k ≠ t ∧
      ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ∃ u ∈ T, ∃ v ∈ T, t+x=k+u ∧ t+y=k+v
    ((A ×ˢ B).image (fun p => p.1+p.2)).card + (A ∪ B).card ≤ A.card * B.card →
    (A.card ≤ B.card → rep A B) → (B.card ≤ A.card → rep B A) →
    ∀ δ : ℝ, 0 < δ → 4 * δ ≤ 1 →
    (∀ i ∈ A, ∀ j ∈ B, δ ≤ P.coeff i * Q.coeff j) →
    (∃ i ∈ A, ∃ j ∈ B, P.coeff i * Q.coeff j = δ) →
    (∀ i ∈ A, ∀ j ∈ B, P.coeff i * Q.coeff j = δ →
       ∃ k ∈ A, ∃ l ∈ B, ∃ u ∈ A, ∃ v ∈ B,
         k ≠ i ∧ u ≠ i ∧ u ≠ k ∧ k+l=i+j ∧ u+v=i+j) →
    ∀ i, P.coeff i = 0 ∨ P.coeff i = 1

theorem main : H1 → H2 →
    OMA.R_Green28_green_28_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro P Q
  by_cases hc : Nonempty (ℝ[X])
  · exact @h1 P Q hc
  · exact @h2 P Q hc

end OMA.R_Green28_green_28_R2_H2_R1_H2_R1_H2_R1
