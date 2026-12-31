import OMAReductions.R_oeis_a354732_R3_H2_R1_H1_R1

/-!
Bisect H1 at A = 75.
-/

namespace OMA.R_oeis_a354732_R3_H2_R1_H1_R1_H1_R1

open Finset
open OMA.S_oeis_a354732
open scoped Classical
open CleanStep OMA.S_oeis_a354732

def H1 : Prop :=
  ∀ A T : ℕ, A ≤ 75 → 1 ≤ A → ∃ R N p : ℕ, T ≤ R ∧ R^8 ≤ N ∧ N ≤ 2*R^8 ∧
    p ≤ N + N/A ∧ p.Prime ∧ (∀ j < N, ¬p ∣ a (j+1)) ∧
    ∀ j < N, R^2 + 3 ≤ j → ∃ t, j < t + R^2 ∧ t+2 < j ∧
      a (t+1) ≤ p ∧ a (t+2) ≤ p ∧ a (t+3) ≤ p

def H2 : Prop :=
  ∀ A T : ℕ, 75 < A → A ≤ 150 → 1 ≤ A → ∃ R N p : ℕ, T ≤ R ∧ R^8 ≤ N ∧ N ≤ 2*R^8 ∧
    p ≤ N + N/A ∧ p.Prime ∧ (∀ j < N, ¬p ∣ a (j+1)) ∧
    ∀ j < N, R^2 + 3 ≤ j → ∃ t, j < t + R^2 ∧ t+2 < j ∧
      a (t+1) ≤ p ∧ a (t+2) ≤ p ∧ a (t+3) ≤ p

theorem main : H1 → H2 → OMA.R_oeis_a354732_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 A T hhi
  by_cases h : A ≤ 75
  · exact h1 A T h
  · exact h2 A T (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a354732_R3_H2_R1_H1_R1_H1_R1
