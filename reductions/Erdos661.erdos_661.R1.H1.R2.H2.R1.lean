import OMAReductions.R_Erdos661_erdos_661_R1_H1_R2

-- Reduction Erdos661.erdos_661.R1.H1.R2.H2.R1 of step Erdos661.erdos_661.R1.H1.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos661_erdos_661_R1_H1_R2_H2_R1

open Filter Finset
open OMA.R_Erdos661_erdos_661_R1_H1_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ∀ᶠ n : ℕ in atTop,
    let I := Fin (2*n)
    ∃ (d : ℕ) (δ : ℝ), 0 < δ ∧
      (d : ℝ) ≤ ε * ((n : ℝ) / (Real.log n).sqrt) ∧
      ∀ t : ℝ, 0 < t → ∃ z : (I ⊕ I) → Fin 3 → ℝ,
        z ∈ Set.Icc 0 1 ∧ (∀ i j, ∃ a : ℚ, z i j = (a : ℝ)) ∧
        (∀ i j, i ≠ j → δ ≤ (z i 0 - z j 0)^2 + (z i 1 - z j 1)^2) ∧
        (∑ i, z (.inl i) 2) + (∑ j, z (.inr j) 2) ≤ (n : ℝ) ∧
        let r (e : I × I) := (z (.inl e.1) 0 - z (.inr e.2) 0)^2 +
          (z (.inl e.1) 1 - z (.inr e.2) 1)^2
        let w (e : I × I) := max 0 (1 - (z (.inl e.1) 2 + z (.inr e.2) 2))
        |(Matrix.of fun i j : Fin (d+1) =>
          ∑ e, w e * r e ^ (i.val + j.val)).det| ≤ t

set_option maxHeartbeats 1600000 in

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ∀ᶠ n : ℕ in atTop,
    let I := Fin (2*n)
    ∃ (d : ℕ) (δ : ℝ), 0 < δ ∧
      (d : ℝ) ≤ ε * ((n : ℝ) / (Real.log n).sqrt) ∧
      ∀ t : ℝ, 0 < t → ∃ z : (I ⊕ I) → Fin 3 → ℝ,
        z ∈ Set.Icc 0 1 ∧ (∀ i j, ∃ a : ℚ, z i j = (a : ℝ)) ∧
        (∀ i j, i ≠ j → δ ≤ (z i 0 - z j 0)^2 + (z i 1 - z j 1)^2) ∧
        (∑ i, z (.inl i) 2) + (∑ j, z (.inr j) 2) ≤ (n : ℝ) ∧
        let r (e : I × I) := (z (.inl e.1) 0 - z (.inr e.2) 0)^2 +
          (z (.inl e.1) 1 - z (.inr e.2) 1)^2
        let w (e : I × I) := max 0 (1 - (z (.inl e.1) 2 + z (.inr e.2) 2))
        |(Matrix.of fun i j : Fin (d+1) =>
          ∑ e, w e * r e ^ (i.val + j.val)).det| ≤ t

set_option maxHeartbeats 1600000 in

theorem main : H1 → H2 →
    OMA.R_Erdos661_erdos_661_R1_H1_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_Erdos661_erdos_661_R1_H1_R2_H2_R1
