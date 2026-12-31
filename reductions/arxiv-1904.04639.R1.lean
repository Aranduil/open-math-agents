import OMAStatements.S_arxiv_1904_04639

-- Reduction arxiv-1904.04639.R1 of Poorly connected groups
-- Credit: @adavidzh

namespace OMA.R_arxiv_1904_04639_R1
open OMA.S_arxiv_1904_04639
open Filter

/-- First half. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], Nonempty G → FinitelyPresented G →
      ∀ (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
        Asymptotics.IsLittleO atTop
          (fun n : ℕ => (separation (cayleyGraph S) n : ℝ))
          (fun n : ℕ => Real.sqrt (n : ℝ)) →
        FourPointHyperbolic (cayleyGraph S)

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], ¬ Nonempty G → FinitelyPresented G →
      ∀ (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
        Asymptotics.IsLittleO atTop
          (fun n : ℕ => (separation (cayleyGraph S) n : ℝ))
          (fun n : ℕ => Real.sqrt (n : ℝ)) →
        FourPointHyperbolic (cayleyGraph S)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_1904_04639.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1
  by_cases hc : Nonempty G
  · exact @h1 G _inst1 hc
  · exact @h2 G _inst1 hc

end OMA.R_arxiv_1904_04639_R1
