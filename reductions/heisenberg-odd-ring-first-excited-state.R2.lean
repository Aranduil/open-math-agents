import OMAStatements.S_heisenberg_odd_ring_first_excited_state

/-!
Reduction to low magnetization sectors for Schnack's conjecture (2000).
The reduction proves nothing by itself about the conjecture. It separates the
support bound |M| ≤ (N+1)(d−1)/4 + 1 from the quantum numbers within that range,
where M is N(d−1)/2 minus the sum of the product indices.

Schmidt's fixed-magnon bound (2002, Theorem 1) already implies
E ≥ N(d−1)²/2 − 4(d−1)w at fixed index sum w, and by spin reversal
also at fixed reversed sum w.
-/

namespace OMA.R_heisenberg_odd_ring_first_excited_state_R2

open OMA.S_heisenberg_odd_ring_first_excited_state

/-- The two lowest distinct levels exist and every vector at E₁ is supported on |M| ≤ (N+1)(d−1)/4 + 1. -/
def H1 : Prop :=
  ∀ N d : ℕ, 7 ≤ N → Odd N → 2 ≤ d → Even d →
    ∃ E₀ E₁ : ℝ, IsLeast (levels N d) E₀ ∧ IsLeast {E ∈ levels N d | E₀ < E} E₁ ∧
      ∀ v ∈ Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ),
        ∀ x : Fin N → Fin d,
          4 * ((∑ i, (x i).val) + 1) < (N - 1) * (d - 1) ∨
          4 * ((∑ i, (d - 1 - (x i).val)) + 1) < (N - 1) * (d - 1) → v x = 0

/-- Given this support bound at the second distinct level, its dimension, spin and momentum multiplicities are as conjectured. -/
def H2 : Prop :=
  ∀ N d : ℕ, 7 ≤ N → Odd N → 2 ≤ d → Even d →
    ∀ E₀ E₁ : ℝ, IsLeast (levels N d) E₀ → IsLeast {E ∈ levels N d | E₀ < E} E₁ →
      (∀ v ∈ Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ),
        ∀ x : Fin N → Fin d,
          4 * ((∑ i, (x i).val) + 1) < (N - 1) * (d - 1) ∨
          4 * ((∑ i, (d - 1 - (x i).val)) + 1) < (N - 1) * (d - 1) → v x = 0) →
      Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ)) = 8 ∧
      (∀ v ∈ Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ),
        (totalSpinSq N d).mulVec v = ((15 / 4 : ℝ) : ℂ) • v) ∧
      Module.finrank ℂ (↥(Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ) ⊓
        momentumSpace N d (3 * ((N + 1) / 4 : ℕ)))) = 4 ∧
      Module.finrank ℂ (↥(Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ) ⊓
        momentumSpace N d (-(3 * ((N + 1) / 4 : ℕ))))) = 4

theorem main : H1 → H2 → type_of% @OMA.S_heisenberg_odd_ring_first_excited_state.main := by
  intro h₁ h₂ N d hN ho hd he
  obtain ⟨E₀, E₁, hg, ht, hs⟩ := h₁ N d hN ho hd he
  exact ⟨E₀, E₁, hg, ht, h₂ N d hN ho hd he E₀ E₁ hg ht hs⟩

end OMA.R_heisenberg_odd_ring_first_excited_state_R2
