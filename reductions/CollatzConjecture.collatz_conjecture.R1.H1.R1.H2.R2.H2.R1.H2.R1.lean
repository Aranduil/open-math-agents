import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H1.R1.H2.R2.H2.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R1.H1.R1.H2.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2_H2_R1_H2_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∃ (M : ℕ), M % 2 = 0 ∧ M % 2 ≠ 0 ∧ 10000 ≤ M ∧
    ∀ n t : ℕ, M ≤ n →
      n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
      (∀ s ≤ t, n ≤ collatzStep^[s] n) →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      17 ≤ o → 27 ≤ e → 44 ≤ t → 19 * o < 12 * e → 5 * e < 8 * o →
      3 ^ o < 2 ^ e → 3 * n * (2 ^ e - 3 ^ o) ≤ o * 2 ^ e → False

/-- Second half. -/
def H2 : Prop :=
  ∃ (M : ℕ), M % 2 ≠ 0 ∧ M % 2 ≠ 0 ∧ 10000 ≤ M ∧
    ∀ n t : ℕ, M ≤ n →
      n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
      (∀ s ≤ t, n ≤ collatzStep^[s] n) →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      17 ≤ o → 27 ≤ e → 44 ≤ t → 19 * o < 12 * e → 5 * e < 8 * o →
      3 ^ o < 2 ^ e → 3 * n * (2 ^ e - 3 ^ o) ≤ o * 2 ^ e → False

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨M, _hc, hrest⟩
  exact ⟨M, hrest⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2_H2_R1_H2_R1
