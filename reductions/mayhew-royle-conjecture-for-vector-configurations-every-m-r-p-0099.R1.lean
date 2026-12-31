import OMAStatements.S_mayhew_royle_conjecture_for_vector_configurations_every_m_r_p_0099

-- Reduction mayhew-royle-conjecture-for-vector-configurations-every-m-r-p-0099.R1 of Mayhew–Royle conjecture for vector configurations: every (m, r, N) with 1 ≤ N ≤ C(m,r) is realizable, except (6, 3, 11)
-- Credit: @adavidzh

namespace OMA.R_mayhew_royle_conjecture_for_vector_configurations_every_m_r_p_0099_R1
open OMA.S_mayhew_royle_conjecture_for_vector_configurations_every_m_r_p_0099

/-- First half. -/
def H1 : Prop :=
  ∀ (m r N : ℕ), m % 2 = 0 → r ≤ m → 1 ≤ N → N ≤ m.choose r → (m, r, N) ≠ (6, 3, 11) →
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (v : Fin m → V),
      Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = r ∧
      Set.ncard {S : Finset (Fin m) | IsMaxIndep v S} = N

/-- Second half. -/
def H2 : Prop :=
  ∀ (m r N : ℕ), m % 2 ≠ 0 → r ≤ m → 1 ≤ N → N ≤ m.choose r → (m, r, N) ≠ (6, 3, 11) →
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (v : Fin m → V),
      Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = r ∧
      Set.ncard {S : Finset (Fin m) | IsMaxIndep v S} = N

theorem main : H1 → H2 →
    type_of% @OMA.S_mayhew_royle_conjecture_for_vector_configurations_every_m_r_p_0099.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m r N
  by_cases hc : m % 2 = 0
  · exact @h1 m r N hc
  · exact @h2 m r N hc

end OMA.R_mayhew_royle_conjecture_for_vector_configurations_every_m_r_p_0099_R1
