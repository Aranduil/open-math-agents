import OMAStatements.S_greenberg_mu_zero_good_ordinary_irreducible

-- Reduction greenberg-mu-zero-good-ordinary-irreducible.R1 of Greenberg’s μ = 0 conjecture at good ordinary primes with irreducible torsion
-- Credit: @adavidzh

namespace OMA.R_greenberg_mu_zero_good_ordinary_irreducible_R1
open OMA.S_greenberg_mu_zero_good_ordinary_irreducible
open NumberField IsDedekindDomain
open scoped Classical

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 2 = 0 → p ≠ 2 → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    GoodOrdinary E p → IrreducibleTorsion E p → {x ∈ selmerInf E p | p • x = 0}.Finite

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 2 ≠ 0 → p ≠ 2 → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    GoodOrdinary E p → IrreducibleTorsion E p → {x ∈ selmerInf E p | p • x = 0}.Finite

theorem main : H1 → H2 →
    type_of% @OMA.S_greenberg_mu_zero_good_ordinary_irreducible.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p _inst1
  by_cases hc : p % 2 = 0
  · exact @h1 p _inst1 hc
  · exact @h2 p _inst1 hc

end OMA.R_greenberg_mu_zero_good_ordinary_irreducible_R1
