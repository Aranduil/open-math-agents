import OMAReductions.R_Erdos312_erdos_312_R2_H2_R1

-- Reduction Erdos312.erdos_312.R2.H2.R1.H2.R1 of step Erdos312.erdos_312.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos312_erdos_312_R2_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℕ), C % 2 = 0 ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (r : ℕ) (b : Fin r → ℕ),
    (∀ i, 0 < b i ∧ b i < 2 ^ m) → (∀ i : Fin r, ∀ p : ℕ, 1 < p → p ∣ b i →
      (Finset.univ.filter fun j => b j = b i).card < p) →
    (∀ U : Finset (Fin r), (∑ i ∈ U, (b i : ℚ)⁻¹) ≤ 1 →
      (1 : ℚ) / 2 ^ m ≤ 1 - (∑ i ∈ U, (b i : ℚ)⁻¹)) →
    (∑ i ∈ Finset.univ, (b i : ℚ)⁻¹) ≤ (C : ℚ) * m

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℕ), C % 2 ≠ 0 ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (r : ℕ) (b : Fin r → ℕ),
    (∀ i, 0 < b i ∧ b i < 2 ^ m) → (∀ i : Fin r, ∀ p : ℕ, 1 < p → p ∣ b i →
      (Finset.univ.filter fun j => b j = b i).card < p) →
    (∀ U : Finset (Fin r), (∑ i ∈ U, (b i : ℚ)⁻¹) ≤ 1 →
      (1 : ℚ) / 2 ^ m ≤ 1 - (∑ i ∈ U, (b i : ℚ)⁻¹)) →
    (∑ i ∈ Finset.univ, (b i : ℚ)⁻¹) ≤ (C : ℚ) * m

theorem main : H1 → H2 →
    OMA.R_Erdos312_erdos_312_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_Erdos312_erdos_312_R2_H2_R1_H2_R1
