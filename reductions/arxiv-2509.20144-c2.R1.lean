import OMAStatements.S_arxiv_2509_20144_c2

-- Reduction arxiv-2509.20144-c2.R1 of A Hilbert 90 Property for S-Class Groups and Applications to the Gross--Kuz'min Conjecture
-- Credit: @adavidzh

namespace OMA.R_arxiv_2509_20144_c2_R1
open OMA.S_arxiv_2509_20144_c2
open NumberField IsDedekindDomain

/-- First half. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K], Nonempty K → {p : ℕ | p.Prime ∧ IsUnramifiedIn K p ∧
        ∀ P : HeightOneSpectrum (𝓞 K), LiesAbove p P → ¬ TauSurjective p P}.Finite

/-- Second half. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K], ¬ Nonempty K → {p : ℕ | p.Prime ∧ IsUnramifiedIn K p ∧
        ∀ P : HeightOneSpectrum (𝓞 K), LiesAbove p P → ¬ TauSurjective p P}.Finite

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2509_20144_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K _inst1 _inst2 _inst3
  by_cases hc : Nonempty K
  · exact @h1 K _inst1 _inst2 _inst3 hc
  · exact @h2 K _inst1 _inst2 _inst3 hc

end OMA.R_arxiv_2509_20144_c2_R1
