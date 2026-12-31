import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R2_H2_R1_H2_R1

-- Reduction Erdos1029.erdos_1029.R2.H1.R2.H2.R1.H2.R1.H2.R1 of step Erdos1029.erdos_1029.R2.H1.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1029_erdos_1029_R2_H1_R2_H2_R1_H2_R1_H2_R1

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos1029_erdos_1029_R2_H1_R2_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (a K : ℕ), a % 2 = 0 → a % 2 ≠ 0 → 1 ≤ a → ∃ k : ℕ, max 1 K ≤ k ∧
    let n : ℕ := ⌊(a : ℝ) * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))⌋₊
    ∃ (d : ℕ) (L : Sym2 (Fin (2 * n)) → Fin d × Bool),
      let seen := fun (S : Finset (Fin (2 * n))) (i : Fin d) (b : Bool) =>
        ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ L s(u, v) = (i, b)
      let weight := fun (R : Fin d → Bool → Prop) =>
        if ∃ i, R i true ∧ R i false then 0
        else 2 * 2 ^ (univ.filter (fun i => ¬ ∃ b, R i b)).card
      (∑ S ∈ (univ : Finset (Fin (2 * n))).powersetCard k, weight (seen S)) ≤
        2 ^ d * n

/-- Second half. -/
def H2 : Prop :=
  ∀ (a K : ℕ), a % 2 ≠ 0 → a % 2 ≠ 0 → 1 ≤ a → ∃ k : ℕ, max 1 K ≤ k ∧
    let n : ℕ := ⌊(a : ℝ) * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))⌋₊
    ∃ (d : ℕ) (L : Sym2 (Fin (2 * n)) → Fin d × Bool),
      let seen := fun (S : Finset (Fin (2 * n))) (i : Fin d) (b : Bool) =>
        ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ L s(u, v) = (i, b)
      let weight := fun (R : Fin d → Bool → Prop) =>
        if ∃ i, R i true ∧ R i false then 0
        else 2 * 2 ^ (univ.filter (fun i => ¬ ∃ b, R i b)).card
      (∑ S ∈ (univ : Finset (Fin (2 * n))).powersetCard k, weight (seen S)) ≤
        2 ^ d * n

theorem main : H1 → H2 →
    OMA.R_Erdos1029_erdos_1029_R2_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a K
  by_cases hc : a % 2 = 0
  · exact @h1 a K hc
  · exact @h2 a K hc

end OMA.R_Erdos1029_erdos_1029_R2_H1_R2_H2_R1_H2_R1_H2_R1
