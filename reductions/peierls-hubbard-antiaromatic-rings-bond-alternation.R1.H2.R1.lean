import OMAReductions.R_peierls_hubbard_antiaromatic_rings_bond_alternation_R1

/-!
A reduction of step R1.H2 by the size of the bond correlations of the given state y.
It proves nothing by itself.

Notation, for a spin-balanced unit vector y on a ring of L = 4k sites: B_j(y) is the
bond correlation, D(y) the centered interaction, d = min(0, 4D(y)/L) and r = √(1−d²).
The first hypothesis takes the states with ∑ B_j(y) ≤ L r, for every threshold c > 0, and the
pairs (y, c) with ∑ max(0, c + B_j(y))² ≤ (L/2)((c+2r)² + c²). The second takes all other pairs.
-/

namespace OMA.R_peierls_hubbard_antiaromatic_rings_bond_alternation_R1_H2_R1

open Matrix OMA.S_peierls_hubbard_antiaromatic_rings_bond_alternation

/-- The parent comparison at c > 0 for each balanced unit y with ∑ B_j ≤ L r or ∑ max(0, c+B_j)² ≤ (L/2)((c+2r)² + c²), where r = √(1 − min(0, 4D(y)/L)²). -/
def H1 : Prop :=
  ∀ L : ℕ, 4 ≤ L → L % 4 = 0 →
    let unit := fun x : State L → ℝ => x ⬝ᵥ x = 1 ∧
      ∀ s, x s ≠ 0 → ∀ σ : Fin 2, (Finset.univ.filter fun j => s σ j = true).card = L / 2
    let D := fun x : State L → ℝ =>
      x ⬝ᵥ (∑ j : Fin L, (number 0 j - (1 / 2 : ℝ) • 1) *
        (number 1 j - (1 / 2 : ℝ) • 1)) *ᵥ x
    let B := fun (x : State L → ℝ) (j : Fin L) =>
      ∑ σ : Fin 2, x ⬝ᵥ (create σ (next j) * annih σ j + create σ j * annih σ (next j)) *ᵥ x
    let S := fun i : Fin L => Finset.univ.filter fun j : Fin L => j.val % 2 = i.val % 2
    let P := fun x i => (∑ j ∈ S i, B x j) / ((S i).card : ℝ)
    let r := fun x => Real.sqrt (1 - min 0 (4 * D x / L) ^ 2)
    ∀ c : ℝ, 0 < c →
      let A := fun x => ∑ j, max 0 (c + P x j) ^ 2
      ∀ y, unit y →
        ((∑ j, B y j) ≤ L * r y ∨
          (∑ j, max 0 (c + B y j) ^ 2) ≤ L / 2 * ((c + 2 * r y) ^ 2 + c ^ 2)) →
        ∃ z w, unit z ∧ unit w ∧ ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
          θ * D z + (1-θ) * D w ≤ D y ∧
          (∑ j, max 0 (c + B y j) ^ 2) ≤ θ * A z + (1-θ) * A w

/-- The parent comparison at c > 0 for each balanced unit y with ∑ B_j > L r and ∑ max(0, c+B_j)² > (L/2)((c+2r)² + c²), where r = √(1 − min(0, 4D(y)/L)²). -/
def H2 : Prop :=
  ∀ L : ℕ, 4 ≤ L → L % 4 = 0 →
    let unit := fun x : State L → ℝ => x ⬝ᵥ x = 1 ∧
      ∀ s, x s ≠ 0 → ∀ σ : Fin 2, (Finset.univ.filter fun j => s σ j = true).card = L / 2
    let D := fun x : State L → ℝ =>
      x ⬝ᵥ (∑ j : Fin L, (number 0 j - (1 / 2 : ℝ) • 1) *
        (number 1 j - (1 / 2 : ℝ) • 1)) *ᵥ x
    let B := fun (x : State L → ℝ) (j : Fin L) =>
      ∑ σ : Fin 2, x ⬝ᵥ (create σ (next j) * annih σ j + create σ j * annih σ (next j)) *ᵥ x
    let S := fun i : Fin L => Finset.univ.filter fun j : Fin L => j.val % 2 = i.val % 2
    let P := fun x i => (∑ j ∈ S i, B x j) / ((S i).card : ℝ)
    let r := fun x => Real.sqrt (1 - min 0 (4 * D x / L) ^ 2)
    ∀ c : ℝ, 0 < c →
      let A := fun x => ∑ j, max 0 (c + P x j) ^ 2
      ∀ y, unit y →
        L * r y < (∑ j, B y j) →
        L / 2 * ((c + 2 * r y) ^ 2 + c ^ 2) < (∑ j, max 0 (c + B y j) ^ 2) →
        ∃ z w, unit z ∧ unit w ∧ ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
          θ * D z + (1-θ) * D w ≤ D y ∧
          (∑ j, max 0 (c + B y j) ^ 2) ≤ θ * A z + (1-θ) * A w

theorem main : H1 → H2 → OMA.R_peierls_hubbard_antiaromatic_rings_bond_alternation_R1.H2 := by
  intro h h' L hL h4 unit D B S P c hc A y hy
  rcases le_or_gt (∑ j, B y j)
      (L * Real.sqrt (1 - min 0 (4 * D y / L) ^ 2)) with hm | hm
  · exact h L hL h4 c hc y hy (.inl hm)
  rcases le_or_gt (∑ j, max 0 (c + B y j) ^ 2)
      (L / 2 * ((c + 2 * Real.sqrt (1 - min 0 (4 * D y / L) ^ 2)) ^ 2 + c ^ 2)) with hb | hb
  · exact h L hL h4 c hc y hy (.inr hb)
  · exact h' L hL h4 c hc y hy hm hb

end OMA.R_peierls_hubbard_antiaromatic_rings_bond_alternation_R1_H2_R1
