import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R2_H2_R1

-- Reduction Mathoverflow339137.mathoverflow_339137.R2.H2.R1.H3.R1 of step Mathoverflow339137.mathoverflow_339137.R2.H2.R1.H3
-- Credit: @adavidzh

open Polynomial Mathoverflow339137
open scoped Polynomial

namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R2_H2_R1_H3_R1

open OMA.R_Mathoverflow339137_mathoverflow_339137_R2_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (P Q : ℝ[X]), Nonempty (ℝ[X]) → P.Monic → Q.Monic → P.coeff 0 = 1 → Q.coeff 0 = 1 →
    (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    4 ≤ P.support.card → 4 ≤ Q.support.card → IsZeroOne (P*Q) →
    let A := P.support.filter (fun n => P.coeff n ≠ 1)
    let B := Q.support.filter (fun n => Q.coeff n ≠ 1)
    ∀ r i s, r ∈ A → i ∈ A → s ∈ A → (∀ k ∈ A, r ≤ k ∧ k ≤ s) →
      r < i → i ≤ r+r → i < s → 3 ≤ A.card → 3 ≤ B.card → False

/-- Second half. -/
def H2 : Prop :=
  ∀ (P Q : ℝ[X]), ¬ Nonempty (ℝ[X]) → P.Monic → Q.Monic → P.coeff 0 = 1 → Q.coeff 0 = 1 →
    (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    4 ≤ P.support.card → 4 ≤ Q.support.card → IsZeroOne (P*Q) →
    let A := P.support.filter (fun n => P.coeff n ≠ 1)
    let B := Q.support.filter (fun n => Q.coeff n ≠ 1)
    ∀ r i s, r ∈ A → i ∈ A → s ∈ A → (∀ k ∈ A, r ≤ k ∧ k ≤ s) →
      r < i → i ≤ r+r → i < s → 3 ≤ A.card → 3 ≤ B.card → False

theorem main : H1 → H2 →
    OMA.R_Mathoverflow339137_mathoverflow_339137_R2_H2_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro P Q
  by_cases hc : Nonempty (ℝ[X])
  · exact @h1 P Q hc
  · exact @h2 P Q hc

end OMA.R_Mathoverflow339137_mathoverflow_339137_R2_H2_R1_H3_R1
