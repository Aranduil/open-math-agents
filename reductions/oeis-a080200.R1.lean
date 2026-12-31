import OMAStatements.S_oeis_a080200

-- Reduction oeis-a080200.R1 of A080200: Numbers that do not occur as differences between terms of the Mian-Chowla sequence A005282.
-- Credit: @adavidzh

namespace OMA.R_oeis_a080200_R1
open OMA.S_oeis_a080200

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), Function.Injective a → MC a →
      ∀ d ∈ ({33, 88, 98, 99, 105, 106, 112, 126, 130, 132, 134, 150,
        152, 154, 156, 162, 163, 165, 170, 176, 184, 188, 198, 205, 214,
        215, 217, 220, 222, 228, 234, 235, 240, 246, 252, 255, 263, 266,
        267, 268, 274, 276, 279, 281, 287, 290, 291, 294, 297, 302} :
          Finset ℕ),
        ¬ ∃ i j : ℕ, i < j ∧ a j - a i = d

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), ¬ Function.Injective a → MC a →
      ∀ d ∈ ({33, 88, 98, 99, 105, 106, 112, 126, 130, 132, 134, 150,
        152, 154, 156, 162, 163, 165, 170, 176, 184, 188, 198, 205, 214,
        215, 217, 220, 222, 228, 234, 235, 240, 246, 252, 255, 263, 266,
        267, 268, 274, 276, 279, 281, 287, 290, 291, 294, 297, 302} :
          Finset ℕ),
        ¬ ∃ i j : ℕ, i < j ∧ a j - a i = d

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a080200.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : Function.Injective a
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_oeis_a080200_R1
