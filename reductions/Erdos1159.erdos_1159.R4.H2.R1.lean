import OMAReductions.R_Erdos1159_erdos_1159_R4

-- Reduction Erdos1159.erdos_1159.R4.H2.R1 of step Erdos1159.erdos_1159.R4.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1159_erdos_1159_R4_H2_R1

open Erdos1159
open Configuration

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℕ), C % 2 = 0 ∧ C % 2 ≠ 0 ∧ 1 < C ∧
      ∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
        ∀ _ : ProjectivePlane P L, ∃ S : Set P, ∀ l : L,
          1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧ (S ∩ {p : P | p ∈ l}).ncard ≤ C

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℕ), C % 2 ≠ 0 ∧ C % 2 ≠ 0 ∧ 1 < C ∧
      ∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
        ∀ _ : ProjectivePlane P L, ∃ S : Set P, ∀ l : L,
          1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧ (S ∩ {p : P | p ∈ l}).ncard ≤ C

theorem main : H1 → H2 →
    OMA.R_Erdos1159_erdos_1159_R4.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_Erdos1159_erdos_1159_R4_H2_R1
