import OMAStatements.S_wp_quadrisecants_of_wild_knots_c2

-- Reduction wp-quadrisecants-of-wild-knots-c2.R1 of Quadrisecants of wild knots
-- Credit: @adavidzh

namespace OMA.R_wp_quadrisecants_of_wild_knots_c2_R1
open OMA.S_wp_quadrisecants_of_wild_knots_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (k : Circle → Space), Function.Injective k → Topology.IsEmbedding k →
      ¬ IsTame (Set.range k) → (quadrisecants (Set.range k)).Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : Circle → Space), ¬ Function.Injective k → Topology.IsEmbedding k →
      ¬ IsTame (Set.range k) → (quadrisecants (Set.range k)).Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_quadrisecants_of_wild_knots_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : Function.Injective k
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_wp_quadrisecants_of_wild_knots_c2_R1
