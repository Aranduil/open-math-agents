import OMAReductions.R_Erdos28_erdos_28_R3_H2_R1_H1_R1

-- Reduction Erdos28.erdos_28.R3.H2.R1.H1.R1.H1.R1 of step Erdos28.erdos_28.R3.H2.R1.H1.R1.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos28_erdos_28_R3_H2_R1_H1_R1_H1_R1

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise

/-- First half. -/
def H1 : Prop :=
  ∀ (A : Set ℕ) (M p q r : ℕ), A.Nonempty → (1 : ℕ) ∈ A → (A + A)ᶜ.Finite → (∀ n, sumRep A n ≤ M) →
    ¬ (∃ᶠ k : ℕ in atTop, ∃ L D : ℕ, ∃ᶠ X : ℕ in atTop,
      X ≤ D * #((range X).filter (fun d => 0 < d ∧
        ∃ V : Finset ℕ, k ≤ #V ∧
          (∀ x ∈ V, x ∈ A ∧ x+d ∈ A ∧ x+d < L*d) ∧
          ∀ x ∈ V, ∀ y ∈ V, x < y →
            sumRep A (x+y) = p ∧ sumRep A (x+y+d) = q ∧
            sumRep A (x+y+2*d) = r ∧ k * (y-x) < d)))

/-- Second half. -/
def H2 : Prop :=
  ∀ (A : Set ℕ) (M p q r : ℕ), ¬ A.Nonempty → (1 : ℕ) ∈ A → (A + A)ᶜ.Finite → (∀ n, sumRep A n ≤ M) →
    ¬ (∃ᶠ k : ℕ in atTop, ∃ L D : ℕ, ∃ᶠ X : ℕ in atTop,
      X ≤ D * #((range X).filter (fun d => 0 < d ∧
        ∃ V : Finset ℕ, k ≤ #V ∧
          (∀ x ∈ V, x ∈ A ∧ x+d ∈ A ∧ x+d < L*d) ∧
          ∀ x ∈ V, ∀ y ∈ V, x < y →
            sumRep A (x+y) = p ∧ sumRep A (x+y+d) = q ∧
            sumRep A (x+y+2*d) = r ∧ k * (y-x) < d)))

theorem main : H1 → H2 →
    OMA.R_Erdos28_erdos_28_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A M p q r
  by_cases hc : A.Nonempty
  · exact @h1 A M p q r hc
  · exact @h2 A M p q r hc

end OMA.R_Erdos28_erdos_28_R3_H2_R1_H1_R1_H1_R1
