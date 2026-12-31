import OMAStatements.S_wilson_countably_categorical_locally_nilpotent_groups

-- Reduction wilson-countably-categorical-locally-nilpotent-groups.R1 of Wilson conjecture on countably categorical locally nilpotent groups
-- Credit: @adavidzh

namespace OMA.R_wilson_countably_categorical_locally_nilpotent_groups_R1
open OMA.S_wilson_countably_categorical_locally_nilpotent_groups
open FirstOrder FirstOrder.Language

/-- First half. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Countable G], Nonempty G → IsCountablyCategorical G →
    (∀ K : Subgroup G, K.FG → Group.IsNilpotent K) → Group.IsNilpotent G

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Countable G], ¬ Nonempty G → IsCountablyCategorical G →
    (∀ K : Subgroup G, K.FG → Group.IsNilpotent K) → Group.IsNilpotent G

theorem main : H1 → H2 →
    type_of% @OMA.S_wilson_countably_categorical_locally_nilpotent_groups.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1 _inst2
  by_cases hc : Nonempty G
  · exact @h1 G _inst1 _inst2 hc
  · exact @h2 G _inst1 _inst2 hc

end OMA.R_wilson_countably_categorical_locally_nilpotent_groups_R1
