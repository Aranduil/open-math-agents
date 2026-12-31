import OMAStatements.S_even_heisenberg_spin_rings_first_excited_triplet

/-!
A split of the conjecture on even Heisenberg rings by the size of the spin: at least N ^ 28 states
per site, or fewer than N ^ 28 states per site, where N is the number of sites. The split proves
nothing by itself about the conjecture.
-/

namespace OMA.R_even_heisenberg_spin_rings_first_excited_triplet_R3

open OMA.S_even_heisenberg_spin_rings_first_excited_triplet

/-- For every even number N ≥ 6 of sites and every number d ≥ N ^ 28 of states per site, the second lowest level is threefold degenerate and all its states have total spin one. -/
def H1 : Prop :=
  ∀ N d : ℕ, 6 ≤ N → Even N → N ^ 28 ≤ d →
    ∃ E₀ E₁ : ℝ, IsLeast (levels N d) E₀ ∧ IsLeast {E ∈ levels N d | E₀ < E} E₁ ∧
      Module.finrank ℂ
        (Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ)) = 3 ∧
      ∀ v ∈ Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ),
        (totalSpinSq N d).mulVec v = (2 : ℂ) • v

/-- For every even number N ≥ 6 of sites and every number d of states per site with 2 ≤ d < N ^ 28, the second lowest level is threefold degenerate and all its states have total spin one. -/
def H2 : Prop :=
  ∀ N d : ℕ, 6 ≤ N → Even N → 2 ≤ d → d < N ^ 28 →
    ∃ E₀ E₁ : ℝ, IsLeast (levels N d) E₀ ∧ IsLeast {E ∈ levels N d | E₀ < E} E₁ ∧
      Module.finrank ℂ
        (Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ)) = 3 ∧
      ∀ v ∈ Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ),
        (totalSpinSq N d).mulVec v = (2 : ℂ) • v

theorem main : H1 → H2 →
    type_of% @OMA.S_even_heisenberg_spin_rings_first_excited_triplet.main := by
  intro h₁ h₂ N d hN he hd
  rcases le_or_gt (N ^ 28) d with h | h
  · exact h₁ N d hN he h
  · exact h₂ N d hN he hd h

end OMA.R_even_heisenberg_spin_rings_first_excited_triplet_R3
