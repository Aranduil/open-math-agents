import OMAStatements.S_arxiv_1906_04971

/-!
Reduction R2 for `arxiv-1906.04971`.

Decouples the polynomial-growth / finite-dimensional harmonic-functions equivalence into:
* `H1`: polynomial growth implies finite-dimensional harmonic-function span;
* `H2`: finite-dimensional harmonic-function span implies polynomial growth.
-/

namespace OMA.R_arxiv_1906_04971_R2

open OMA.S_arxiv_1906_04971

/-- Forward direction: polynomial growth implies finite-dimensional harmonic span. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G),
    (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ μ : G → ℝ, admissible S μ →
    polynomialGrowth S → FiniteDimensional ℝ (Submodule.span ℝ (harmonicFunctions S μ))

/-- Reverse direction: finite-dimensional harmonic span implies polynomial growth. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G),
    (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ μ : G → ℝ, admissible S μ →
    FiniteDimensional ℝ (Submodule.span ℝ (harmonicFunctions S μ)) → polynomialGrowth S

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1906_04971.main := by
  intro h1 h2 G _ S hsym hgen μ hadm
  exact ⟨h1 G S hsym hgen μ hadm, h2 G S hsym hgen μ hadm⟩

end OMA.R_arxiv_1906_04971_R2
