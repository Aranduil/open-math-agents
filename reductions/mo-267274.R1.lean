import OMAStatements.S_mo_267274

-- Reduction mo-267274.R1 of Let $G$ be a group of finite cohomological dimension. $\mathbb Z$ normal in $G$. Is it true that $cd_{\mathbb Q}(G/\mathbb Z) < cd_{\mathbb Q} (G)$?
-- Credit: @adavidzh

namespace OMA.R_mo_267274_R1
open OMA.S_mo_267274

/-- First half. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], Nonempty G → rationalCD G < ⊤ →
      ∀ (N : Subgroup G) [N.Normal], Nonempty (N ≃* Multiplicative ℤ) →
        rationalCD (G ⧸ N) < rationalCD G

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], ¬ Nonempty G → rationalCD G < ⊤ →
      ∀ (N : Subgroup G) [N.Normal], Nonempty (N ≃* Multiplicative ℤ) →
        rationalCD (G ⧸ N) < rationalCD G

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_267274.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1
  by_cases hc : Nonempty G
  · exact @h1 G _inst1 hc
  · exact @h2 G _inst1 hc

end OMA.R_mo_267274_R1
