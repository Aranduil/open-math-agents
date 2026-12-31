import OMAReductions.R_Erdos564_erdos_564_R3_H2_R1

-- Reduction Erdos564.erdos_564.R3.H2.R1.H2.R1 of step Erdos564.erdos_564.R3.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos564_erdos_564_R3_H2_R1_H2_R1

open Finset Combinatorics
open scoped Classical
open OMA.R_Erdos564_erdos_564_R3_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (C₂ : ℕ), C₂ % 2 = 0 ∧ 1 ≤ C₂ ∧ ∀ m k : ℕ,
    (∃ f₃ : Finset (Fin m) → Fin 3,
      ∀ S : Finset (Fin m), S.card = k →
        ∀ b : Fin 3, ∃ e : Finset (Fin m), e ⊆ S ∧ e.card = 3 ∧ f₃ e ≠ b) →
    ∃ f₂ : Finset (Fin m) → Bool,
      ∀ S : Finset (Fin m), S.card = C₂ * k →
        ∀ b : Bool, ∃ e : Finset (Fin m), e ⊆ S ∧ e.card = 3 ∧ f₂ e ≠ b

/-- Second half. -/
def H2 : Prop :=
  ∃ (C₂ : ℕ), C₂ % 2 ≠ 0 ∧ 1 ≤ C₂ ∧ ∀ m k : ℕ,
    (∃ f₃ : Finset (Fin m) → Fin 3,
      ∀ S : Finset (Fin m), S.card = k →
        ∀ b : Fin 3, ∃ e : Finset (Fin m), e ⊆ S ∧ e.card = 3 ∧ f₃ e ≠ b) →
    ∃ f₂ : Finset (Fin m) → Bool,
      ∀ S : Finset (Fin m), S.card = C₂ * k →
        ∀ b : Bool, ∃ e : Finset (Fin m), e ⊆ S ∧ e.card = 3 ∧ f₂ e ≠ b

theorem main : H1 → H2 →
    OMA.R_Erdos564_erdos_564_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C₂, _hc, hrest⟩
  exact ⟨C₂, hrest⟩

end OMA.R_Erdos564_erdos_564_R3_H2_R1_H2_R1
