import OMAReductions.R_mse_4373284_R1

/-!
Split step `mse-4373284.R1.H1` at `m = 1000`.
H1 is the finite range `2 ≤ m ≤ 1000`, checked by kernel computation with a witness table.
H2 is the remaining tail `1000 < m`.
-/

namespace OMA.R_mse_4373284_R1_H1_R1

/-- The finite range `2 ≤ m ≤ 1000`. -/
def H1 : Prop := ∀ m : ℕ, 2 ≤ m → m ≤ 1000 →
    (∃ p ∈ Finset.Ioo (m * (m - 1)) (m ^ 2), p.Prime) ∧
    (∃ p ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), p.Prime)

/-- The tail `1000 < m`. -/
def H2 : Prop := ∀ m : ℕ, 1000 < m →
    (∃ p ∈ Finset.Ioo (m * (m - 1)) (m ^ 2), p.Prime) ∧
    (∃ p ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), p.Prime)

theorem main : H1 → H2 → OMA.R_mse_4373284_R1.H1 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 1000
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_mse_4373284_R1_H1_R1
