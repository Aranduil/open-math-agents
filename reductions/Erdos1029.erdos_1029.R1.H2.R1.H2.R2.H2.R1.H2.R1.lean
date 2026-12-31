import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R2_H2_R1

-- Reduction Erdos1029.erdos_1029.R1.H2.R1.H2.R2.H2.R1.H2.R1 of step Erdos1029.erdos_1029.R1.H2.R1.H2.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R2_H2_R1_H2_R1

open SimpleGraph Finset
open scoped BigOperators
open OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ), a % 2 = 0 → a % 2 ≠ 0 → ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
    let k := 2 * (2 * s + 1)
    let n := a * (k * 2 ^ (2 * s + 1))
    ∃ (m M : ℕ) (g : Fin M → SimpleGraph (Fin (n + m))) (w : Fin M → ℝ)
      (B : Fin M → Finset (Finset (Fin (n + m)))),
      (∀ ω, 0 ≤ w ω) ∧ (0 < ∑ ω, w ω) ∧
      (∀ ω, ∀ S ∈ B ω, S.card = k) ∧
      (∀ ω, ∀ S : Finset (Fin (n + m)),
        ((g ω).IsNClique k S ∨ (g ω)ᶜ.IsNClique k S) → S ∈ B ω) ∧
      (∑ S ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard k,
         ∑ ω ∈ Finset.univ.filter (fun ω => S ∈ B ω), w ω) <
        ((m + 1 : ℕ) : ℝ) * (∑ ω, w ω)

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ), a % 2 ≠ 0 → a % 2 ≠ 0 → ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
    let k := 2 * (2 * s + 1)
    let n := a * (k * 2 ^ (2 * s + 1))
    ∃ (m M : ℕ) (g : Fin M → SimpleGraph (Fin (n + m))) (w : Fin M → ℝ)
      (B : Fin M → Finset (Finset (Fin (n + m)))),
      (∀ ω, 0 ≤ w ω) ∧ (0 < ∑ ω, w ω) ∧
      (∀ ω, ∀ S ∈ B ω, S.card = k) ∧
      (∀ ω, ∀ S : Finset (Fin (n + m)),
        ((g ω).IsNClique k S ∨ (g ω)ᶜ.IsNClique k S) → S ∈ B ω) ∧
      (∑ S ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard k,
         ∑ ω ∈ Finset.univ.filter (fun ω => S ∈ B ω), w ω) <
        ((m + 1 : ℕ) : ℝ) * (∑ ω, w ω)

theorem main : H1 → H2 →
    OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : a % 2 = 0
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R2_H2_R1_H2_R1
