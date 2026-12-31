import OMAStatements.S_mo_47956

-- Reduction mo-47956.R1 of Do Isometry Groups Tell Us How Difficult Norms are to Compute?
-- Credit: @adavidzh

namespace OMA.R_mo_47956_R1
open OMA.S_mo_47956

/-- First half. -/
def H1 : Prop :=
  ∀ (N M : Family), Nonempty (Family) → isNorm N → isNorm M → sameIsometries N M →
      hard (thresholdLanguage N) → hard (thresholdLanguage M)

/-- Second half. -/
def H2 : Prop :=
  ∀ (N M : Family), ¬ Nonempty (Family) → isNorm N → isNorm M → sameIsometries N M →
      hard (thresholdLanguage N) → hard (thresholdLanguage M)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_47956.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N M
  by_cases hc : Nonempty (Family)
  · exact @h1 N M hc
  · exact @h2 N M hc

end OMA.R_mo_47956_R1
