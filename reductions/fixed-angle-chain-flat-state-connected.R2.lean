import OMAStatements.S_fixed_angle_chain_flat_state_connected

/-!
A split of the question by the number of edges. It proves nothing by itself.
-/

namespace OMA.R_fixed_angle_chain_flat_state_connected_R2

open OMA.S_fixed_angle_chain_flat_state_connected

/-- Open fixed-angle chains with at most five edges are flat-state connected. -/
def H1 : Prop :=
  ∀ (m : ℕ) (l : Fin m → ℝ) (a : ℕ → ℝ), m ≤ 5 → (∀ e, 0 < l e) →
    (∀ i, i + 1 < m → 0 < a i ∧ a i ≤ Real.pi) →
    ∀ v w, v ∈ configurations l a → w ∈ configurations l a → IsFlat v → IsFlat w →
      JoinedIn (configurations l a) v w

/-- Open fixed-angle chains with at least six edges are flat-state connected. -/
def H2 : Prop :=
  ∀ (m : ℕ) (l : Fin m → ℝ) (a : ℕ → ℝ), 6 ≤ m → (∀ e, 0 < l e) →
    (∀ i, i + 1 < m → 0 < a i ∧ a i ≤ Real.pi) →
    ∀ v w, v ∈ configurations l a → w ∈ configurations l a → IsFlat v → IsFlat w →
      JoinedIn (configurations l a) v w

/-- The question follows from the two cases. -/
theorem main : H1 → H2 → type_of% @OMA.S_fixed_angle_chain_flat_state_connected.main := by
  intro h1 h2 m l a
  by_cases h : m ≤ 5
  · exact h1 m l a h
  · exact h2 m l a (by omega)

end OMA.R_fixed_angle_chain_flat_state_connected_R2
