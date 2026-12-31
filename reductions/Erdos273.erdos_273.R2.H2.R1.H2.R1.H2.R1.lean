import OMAReductions.R_Erdos273_erdos_273_R2_H2_R1_H2_R1

-- Reduction Erdos273.erdos_273.R2.H2.R1.H2.R1.H2.R1 of step Erdos273.erdos_273.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos273_erdos_273_R2_H2_R1_H2_R1_H2_R1

open Finset

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ N % 2 ≠ 0 ∧ ∃ (_ : 0 < N) (c : Fin N → ℕ), (∀ i : Fin N, (c i).Prime ∧ 5 ≤ c i ∧ c i ∉ ({5, 7, 11, 13, 17, 19, 31, 37, 41, 61, 181, 241} : Finset ℕ) ∧ (c i - 1) / 2 ∣ N) ∧
    ∀ i j : Fin N, c i = c j → i.val ≤ j.val → (c i - 1) / 2 ∣ j.val - i.val

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ N % 2 ≠ 0 ∧ ∃ (_ : 0 < N) (c : Fin N → ℕ), (∀ i : Fin N, (c i).Prime ∧ 5 ≤ c i ∧ c i ∉ ({5, 7, 11, 13, 17, 19, 31, 37, 41, 61, 181, 241} : Finset ℕ) ∧ (c i - 1) / 2 ∣ N) ∧
    ∀ i j : Fin N, c i = c j → i.val ≤ j.val → (c i - 1) / 2 ∣ j.val - i.val

theorem main : H1 → H2 →
    OMA.R_Erdos273_erdos_273_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_Erdos273_erdos_273_R2_H2_R1_H2_R1_H2_R1
