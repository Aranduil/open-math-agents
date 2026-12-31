import OMAReductions.R_Erdos1159_erdos_1159_R1_H2_R1_H1_R1

-- Reduction Erdos1159.erdos_1159.R1.H2.R1.H1.R1.H2.R1 of step Erdos1159.erdos_1159.R1.H2.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1159_erdos_1159_R1_H2_R1_H1_R1_H2_R1

open scoped Classical

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℕ), C % 2 = 0 ∧ C % 2 ≠ 0 ∧ 1 < C ∧
    ∀ (q : ℕ), 2 ≤ q →
      ∀ inc : Fin (q ^ 2 + q + 1) → Fin (q ^ 2 + q + 1) → Prop,
        (∀ l, (Finset.univ.filter fun p => inc p l).card = q + 1) →
        (∀ p, (Finset.univ.filter fun l => inc p l).card = q + 1) →
        (∀ p₁ p₂, p₁ ≠ p₂ → ∃! l, inc p₁ l ∧ inc p₂ l) →
        (∀ l₁ l₂, l₁ ≠ l₂ → ∃! p, inc p l₁ ∧ inc p l₂) →
        ∃ S : Finset (Fin (q ^ 2 + q + 1)),
          (∀ l, (S.filter fun p => inc p l).card ≤ C) ∧
          (Finset.univ.filter fun l => ¬ ∃ p ∈ S, inc p l).card ^ 2 ≤ q

-- Each secant of A forbids at most one point on the external line l.
-- There are at most |A|² secants, so one point remains available.

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℕ), C % 2 ≠ 0 ∧ C % 2 ≠ 0 ∧ 1 < C ∧
    ∀ (q : ℕ), 2 ≤ q →
      ∀ inc : Fin (q ^ 2 + q + 1) → Fin (q ^ 2 + q + 1) → Prop,
        (∀ l, (Finset.univ.filter fun p => inc p l).card = q + 1) →
        (∀ p, (Finset.univ.filter fun l => inc p l).card = q + 1) →
        (∀ p₁ p₂, p₁ ≠ p₂ → ∃! l, inc p₁ l ∧ inc p₂ l) →
        (∀ l₁ l₂, l₁ ≠ l₂ → ∃! p, inc p l₁ ∧ inc p l₂) →
        ∃ S : Finset (Fin (q ^ 2 + q + 1)),
          (∀ l, (S.filter fun p => inc p l).card ≤ C) ∧
          (Finset.univ.filter fun l => ¬ ∃ p ∈ S, inc p l).card ^ 2 ≤ q

-- Each secant of A forbids at most one point on the external line l.
-- There are at most |A|² secants, so one point remains available.

theorem main : H1 → H2 →
    OMA.R_Erdos1159_erdos_1159_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_Erdos1159_erdos_1159_R1_H2_R1_H1_R1_H2_R1
