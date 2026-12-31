import OMAStatements.S_mo_387370

-- Reduction mo-387370.R1 of Is each Lipschitz action of a finite group on the 3-sphere equivalent to a linear action?
-- Credit: @adavidzh

namespace OMA.R_mo_387370_R1
open OMA.S_mo_387370

/-- First half. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (ρ : G →* (S3 ≃ₜ S3)), Nonempty G → (∀ g : G, ∃ K, LipschitzWith K (ρ g)) →
    ∃ (h : S3 ≃ₜ S3)
      (σ : G →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))),
      ∀ (g : G) (x : S3), (h (ρ g x) : EuclideanSpace ℝ (Fin 4)) = σ g (h x)

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (ρ : G →* (S3 ≃ₜ S3)), ¬ Nonempty G → (∀ g : G, ∃ K, LipschitzWith K (ρ g)) →
    ∃ (h : S3 ≃ₜ S3)
      (σ : G →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))),
      ∀ (g : G) (x : S3), (h (ρ g x) : EuclideanSpace ℝ (Fin 4)) = σ g (h x)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_387370.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1 _inst2 ρ
  by_cases hc : Nonempty G
  · exact @h1 G _inst1 _inst2 ρ hc
  · exact @h2 G _inst1 _inst2 ρ hc

end OMA.R_mo_387370_R1
