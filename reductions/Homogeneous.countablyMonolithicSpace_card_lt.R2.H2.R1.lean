import OMAReductions.R_Homogeneous_countablyMonolithicSpace_card_lt_R2

-- Reduction Homogeneous.countablyMonolithicSpace_card_lt.R2.H2.R1 of step Homogeneous.countablyMonolithicSpace_card_lt.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R2_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), Nonempty X → ¬ Cardinal.mk X ≤ Cardinal.aleph0 →
    T2Space X → CompactSpace X →
    Homogeneous.HomogeneousSpace X → Homogeneous.CountablyMonolithicSpace X →
      Cardinal.mk X ≤ Cardinal.continuum

/-- Second half. -/
def H2 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), ¬ Nonempty X → ¬ Cardinal.mk X ≤ Cardinal.aleph0 →
    T2Space X → CompactSpace X →
    Homogeneous.HomogeneousSpace X → Homogeneous.CountablyMonolithicSpace X →
      Cardinal.mk X ≤ Cardinal.continuum

theorem main : H1 → H2 →
    OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro X _v1_0
  by_cases hc : Nonempty X
  · exact @h1 X _v1_0 hc
  · exact @h2 X _v1_0 hc

end OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R2_H2_R1
