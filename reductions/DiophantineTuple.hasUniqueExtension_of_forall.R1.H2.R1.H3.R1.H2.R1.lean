import OMAReductions.R_DiophantineTuple_hasUniqueExtension_of_forall_R1_H2_R1_H3_R1

-- Reduction DiophantineTuple.hasUniqueExtension_of_forall.R1.H2.R1.H3.R1.H2.R1 of step DiophantineTuple.hasUniqueExtension_of_forall.R1.H2.R1.H3.R1.H2
-- Credit: @adavidzh


namespace OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1_H2_R1_H3_R1_H2_R1

open DiophantineTuple
open OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (a b c h n : ℕ), a % 2 = 0 → a % 2 ≠ 0 → 0 < a → a < b → b < c →
    IsSquare (b*a+1) → IsSquare (c*a+1) → IsSquare (b*c+1) →
    0 < h → h < c → h ≠ a → IsSquare (b*h+1) → IsSquare (c*h+1) →
    2 ≤ n →
    64*a^2*b^2*c^3 < (b-a)^2 * (regularExtension b c)^[n] h →
    ¬ IsSquare (a * (regularExtension b c)^[n] h + 1)

/-- Second half. -/
def H2 : Prop :=
  ∀ (a b c h n : ℕ), a % 2 ≠ 0 → a % 2 ≠ 0 → 0 < a → a < b → b < c →
    IsSquare (b*a+1) → IsSquare (c*a+1) → IsSquare (b*c+1) →
    0 < h → h < c → h ≠ a → IsSquare (b*h+1) → IsSquare (c*h+1) →
    2 ≤ n →
    64*a^2*b^2*c^3 < (b-a)^2 * (regularExtension b c)^[n] h →
    ¬ IsSquare (a * (regularExtension b c)^[n] h + 1)

theorem main : H1 → H2 →
    OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a b c h n
  by_cases hc : a % 2 = 0
  · exact @h1 a b c h n hc
  · exact @h2 a b c h n hc

end OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1_H2_R1_H3_R1_H2_R1
