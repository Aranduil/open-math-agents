import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R3_H2_R1_H2_R1_H2_R1

-- Reduction MeynielConjecture.meyniel_conjecture.R3.H2.R1.H2.R1.H2.R1.H2.R1 of step MeynielConjecture.meyniel_conjecture.R3.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh

open SimpleGraph MeynielConjecture Finset

namespace OMA.R_MeynielConjecture_meyniel_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.R_MeynielConjecture_meyniel_conjecture_R3_H2_R1_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℕ), C % 2 = 0 ∧ 1 ≤ C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → 4 ≤ n →
      (∀ u v : Fin n, u ≠ v → G.Adj u v → ∃ w : Fin n, G.Adj v w ∧ w ≠ u ∧ ¬ G.Adj u w) →
      (¬ ∃ (d : ℕ) (g : Fin d → Fin n), d ^ 2 ≤ n ∧ ∀ v, ∃ i, Step G (g i) v) →
      (¬ ∃ (d : ℕ) (g : Fin d → Fin n) (S : Finset (Fin n)), (d + 1) ^ 2 ≤ n ∧
        (G.induce (S : Set (Fin n))).IsTree ∧ ∀ v, v ∉ S → ∃ i, Step G (g i) v) →
      ¬ G.CliqueFree 3 → 
      (¬ ∀ u v : Fin n, ∃ w : Fin n, Step G u w ∧ Step G w v) →
      (¬ ∀ u v : Fin n, ∃ w x : Fin n, Step G u w ∧ Step G w x ∧ Step G x v) →
      copNumber G ^ 2 ≤ C * n

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℕ), C % 2 ≠ 0 ∧ 1 ≤ C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → 4 ≤ n →
      (∀ u v : Fin n, u ≠ v → G.Adj u v → ∃ w : Fin n, G.Adj v w ∧ w ≠ u ∧ ¬ G.Adj u w) →
      (¬ ∃ (d : ℕ) (g : Fin d → Fin n), d ^ 2 ≤ n ∧ ∀ v, ∃ i, Step G (g i) v) →
      (¬ ∃ (d : ℕ) (g : Fin d → Fin n) (S : Finset (Fin n)), (d + 1) ^ 2 ≤ n ∧
        (G.induce (S : Set (Fin n))).IsTree ∧ ∀ v, v ∉ S → ∃ i, Step G (g i) v) →
      ¬ G.CliqueFree 3 → 
      (¬ ∀ u v : Fin n, ∃ w : Fin n, Step G u w ∧ Step G w v) →
      (¬ ∀ u v : Fin n, ∃ w x : Fin n, Step G u w ∧ Step G w x ∧ Step G x v) →
      copNumber G ^ 2 ≤ C * n

theorem main : H1 → H2 →
    OMA.R_MeynielConjecture_meyniel_conjecture_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_MeynielConjecture_meyniel_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1
