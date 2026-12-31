import OMAReductions.R_Erdos564_erdos_564_R2_H2_R2_H3_R1

-- Reduction Erdos564.erdos_564.R2.H2.R2.H3.R1.H2.R1 of step Erdos564.erdos_564.R2.H2.R2.H3.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos564_erdos_564_R2_H2_R2_H3_R1_H2_R1

open Filter

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℕ), C % 2 = 0 ∧ 1 ≤ C ∧ ∀ᶠ r : ℕ in atTop, ∀ m s : ℕ, r ≤ s^2 → s < r/C →
    (∀ f : Finset (Fin m) → Fin 4,
      ∃ S : Finset (Fin m), ∃ b : Fin 4,
        S.card = (if b.val < 2 then r else s) ∧
        ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
    ∀ f : Finset (Fin m) → Fin 4,
      ∃ S : Finset (Fin m), ∃ b : Fin 4,
        S.card = r/C ∧ ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℕ), C % 2 ≠ 0 ∧ 1 ≤ C ∧ ∀ᶠ r : ℕ in atTop, ∀ m s : ℕ, r ≤ s^2 → s < r/C →
    (∀ f : Finset (Fin m) → Fin 4,
      ∃ S : Finset (Fin m), ∃ b : Fin 4,
        S.card = (if b.val < 2 then r else s) ∧
        ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
    ∀ f : Finset (Fin m) → Fin 4,
      ∃ S : Finset (Fin m), ∃ b : Fin 4,
        S.card = r/C ∧ ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b

theorem main : H1 → H2 →
    OMA.R_Erdos564_erdos_564_R2_H2_R2_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_Erdos564_erdos_564_R2_H2_R2_H3_R1_H2_R1
