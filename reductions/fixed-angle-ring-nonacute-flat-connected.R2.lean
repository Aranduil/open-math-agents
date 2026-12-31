import OMAStatements.S_fixed_angle_ring_nonacute_flat_connected

/-!
A split of the question by the number of joints. It proves nothing by itself.
-/

namespace OMA.R_fixed_angle_ring_nonacute_flat_connected_R2

open OMA.S_fixed_angle_ring_nonacute_flat_connected

/-- Rings with at most seven joints and no acute joint angle are flat-state connected. -/
def H1 : Prop :=
  ∀ (m : ℕ) (l a : Fin m → ℝ), 3 ≤ m → m ≤ 7 → (∀ i, 0 < l i) →
    (∀ i, Real.pi / 2 ≤ a i ∧ a i ≤ Real.pi) →
    ∀ v w, v ∈ configurations l a → w ∈ configurations l a → IsFlat v → IsFlat w →
      JoinedIn (configurations l a) v w

/-- Rings with at least eight joints and no acute joint angle are flat-state connected. -/
def H2 : Prop :=
  ∀ (m : ℕ) (l a : Fin m → ℝ), 3 ≤ m → 8 ≤ m → (∀ i, 0 < l i) →
    (∀ i, Real.pi / 2 ≤ a i ∧ a i ≤ Real.pi) →
    ∀ v w, v ∈ configurations l a → w ∈ configurations l a → IsFlat v → IsFlat w →
      JoinedIn (configurations l a) v w

/-- The question follows from the two cases. -/
theorem main : H1 → H2 → type_of% @OMA.S_fixed_angle_ring_nonacute_flat_connected.main := by
  intro h1 h2 m l a hm
  by_cases h : m ≤ 7
  · exact h1 m l a hm h
  · exact h2 m l a hm (by omega)

end OMA.R_fixed_angle_ring_nonacute_flat_connected_R2
