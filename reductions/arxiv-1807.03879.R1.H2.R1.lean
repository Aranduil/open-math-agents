import OMAReductions.R_arxiv_1807_03879_R1

-- Reduction arxiv-1807.03879.R1.H2.R1 of step arxiv-1807.03879.R1.H2
-- Credit: @adavidzh


namespace OMA.R_arxiv_1807_03879_R1_H2_R1

open Filter Topology
open OMA.R_arxiv_1807_03879_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (k : ℕ), k % 2 = 0 ∧ 2 ≤ k ∧ ∃ m : ℕ, ∀ j : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    1 - 1 / ((j + 1 : ℕ) : ℝ) ≤
      (Nat.card {x : Fin k → alternatingGroup (Fin n) //
        ∀ Y : Finset (alternatingGroup (Fin n)),
          n < Y.card → 2 * Y.card ≤ Fintype.card (alternatingGroup (Fin n)) →
          (1 / ((m + 1 : ℕ) : ℝ)) * (Y.card : ℝ) ≤
            (OMA.S_arxiv_1807_03879.edgesOut
              (OMA.S_arxiv_1807_03879.symmGens x) Y : ℝ)} : ℝ) /
        (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k

/-- Second half. -/
def H2 : Prop :=
  ∃ (k : ℕ), k % 2 ≠ 0 ∧ 2 ≤ k ∧ ∃ m : ℕ, ∀ j : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    1 - 1 / ((j + 1 : ℕ) : ℝ) ≤
      (Nat.card {x : Fin k → alternatingGroup (Fin n) //
        ∀ Y : Finset (alternatingGroup (Fin n)),
          n < Y.card → 2 * Y.card ≤ Fintype.card (alternatingGroup (Fin n)) →
          (1 / ((m + 1 : ℕ) : ℝ)) * (Y.card : ℝ) ≤
            (OMA.S_arxiv_1807_03879.edgesOut
              (OMA.S_arxiv_1807_03879.symmGens x) Y : ℝ)} : ℝ) /
        (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k

theorem main : H1 → H2 →
    OMA.R_arxiv_1807_03879_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨k, _hc, hrest⟩
  exact ⟨k, hrest⟩

end OMA.R_arxiv_1807_03879_R1_H2_R1
