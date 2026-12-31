import OMAStatements.S_mo_304687

namespace OMA.R_mo_304687_R1

open OMA.S_mo_304687

def H1 : Prop :=
  ∀ X : ℝ, 2 ≤ X → (fractions X).Nonempty

def H2 : Prop :=
  ∀ X : ℝ, ∀ q ∈ fractions X, 0 < (q : ℝ) ∧ (q : ℝ) < 1

def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X ≥ X₀,
    0 < (fractions X).card →
    (∀ q ∈ fractions X, 0 < (q : ℝ) ∧ (q : ℝ) < 1) →
    let B := fractions X
    let L := (B.card : ℝ)⁻¹
    ∀ t : ℝ, 0 ≤ t → t + L ≤ 1 →
      (((B.filter fun (q : ℚ) => t ≤ (q : ℝ) ∧ (q : ℝ) ≤ t + L).card : ℝ) ≤ ε * Real.log X)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_304687.main := by
  intro h1 h2 h3 ε hε
  obtain ⟨X₀, hX₀, hmain⟩ := h3 ε hε
  refine ⟨X₀, hX₀, ?_⟩
  intro X hX
  have hpos : 0 < (fractions X).card := Finset.Nonempty.card_pos (h1 X (hX₀.trans hX))
  exact hmain X hX hpos (h2 X)

end OMA.R_mo_304687_R1
