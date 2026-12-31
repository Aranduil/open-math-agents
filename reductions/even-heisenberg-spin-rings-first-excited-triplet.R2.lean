import OMAStatements.S_even_heisenberg_spin_rings_first_excited_triplet

/-!
A split of the conjecture on even Heisenberg rings by the number of sites:
six sites, or at least eight sites. In both cases every single-site spin is
allowed. The split proves nothing by itself about the conjecture.
-/

namespace OMA.R_even_heisenberg_spin_rings_first_excited_triplet_R2

open OMA.S_even_heisenberg_spin_rings_first_excited_triplet

/-- For six sites and every spin, the second lowest level is threefold degenerate and all its states have total spin one. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∃ E₀ E₁ : ℝ, IsLeast (levels 6 d) E₀ ∧ IsLeast {E ∈ levels 6 d | E₀ < E} E₁ ∧
      Module.finrank ℂ
        (Module.End.eigenspace (Matrix.toLin' (hamiltonian 6 d)) (E₁ : ℂ)) = 3 ∧
      ∀ v ∈ Module.End.eigenspace (Matrix.toLin' (hamiltonian 6 d)) (E₁ : ℂ),
        (totalSpinSq 6 d).mulVec v = (2 : ℂ) • v

/-- For every even number of sites from eight on and every spin, the second lowest level is threefold degenerate and all its states have total spin one. -/
def H2 : Prop :=
  ∀ N d : ℕ, 8 ≤ N → Even N → 2 ≤ d →
    ∃ E₀ E₁ : ℝ, IsLeast (levels N d) E₀ ∧ IsLeast {E ∈ levels N d | E₀ < E} E₁ ∧
      Module.finrank ℂ
        (Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ)) = 3 ∧
      ∀ v ∈ Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ),
        (totalSpinSq N d).mulVec v = (2 : ℂ) • v

theorem main : H1 → H2 →
    type_of% @OMA.S_even_heisenberg_spin_rings_first_excited_triplet.main := by
  intro h₁ h₂ N d hN he hd
  by_cases h6 : N = 6
  · subst h6
    exact h₁ d hd
  · obtain ⟨k, hk⟩ := he
    exact h₂ N d (by omega) ⟨k, hk⟩ hd

end OMA.R_even_heisenberg_spin_rings_first_excited_triplet_R2
