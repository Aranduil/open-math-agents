import OMAStatements.S_am_vs_np

-- Reduction am-vs-np.R1 of AM versus NP
-- Credit: @adavidzh

namespace OMA.R_am_vs_np_R1
open OMA.S_am_vs_np

/-- First half. -/
def H1 : Prop :=
  ∀ (L : BitString → Prop), Function.Injective L → inAM L → inNP L

/-- Second half. -/
def H2 : Prop :=
  ∀ (L : BitString → Prop), ¬ Function.Injective L → inAM L → inNP L

theorem main : H1 → H2 →
    type_of% @OMA.S_am_vs_np.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro L
  by_cases hc : Function.Injective L
  · exact @h1 L hc
  · exact @h2 L hc

end OMA.R_am_vs_np_R1
