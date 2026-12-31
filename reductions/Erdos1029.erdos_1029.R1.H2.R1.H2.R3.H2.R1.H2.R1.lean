import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R3_H2_R1

-- Reduction Erdos1029.erdos_1029.R1.H2.R1.H2.R3.H2.R1.H2.R1 of step Erdos1029.erdos_1029.R1.H2.R1.H2.R3.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R3_H2_R1_H2_R1

open SimpleGraph Finset
open scoped BigOperators

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ), a % 2 = 0 → a % 2 ≠ 0 → ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
    let k := 2 * (2 * s + 1)
    let n := a * (k * 2 ^ (2 * s + 1))
    ∃ (m M K : ℕ) (g : Fin M → SimpleGraph (Fin (n + m))) (w : Fin M → ℝ)
      (I : Finset (Fin K)) (E : Fin K → Finset (Fin M))
      (Γ : Fin K → Finset (Fin K)) (p x : Fin K → ℝ),
      (∀ ω, 0 ≤ w ω) ∧ (0 < ∑ ω, w ω) ∧
      (∀ i ∈ I, Γ i ⊆ I) ∧
      (∀ i ∈ I, 0 ≤ x i ∧ x i ≤ (1 : ℝ) / 2) ∧
      (∀ i ∈ I, p i ≤ x i * Real.exp (-2 * ∑ j ∈ Γ i, x j)) ∧
      (∀ i ∈ I, ∀ S ⊆ I, i ∉ S → Disjoint S (Γ i) →
        (∑ ω ∈ (E i).filter (fun ω => ∀ j ∈ S, ω ∉ E j), w ω) ≤
          p i * (∑ ω ∈ (Finset.univ : Finset (Fin M)).filter (fun ω => ∀ j ∈ S, ω ∉ E j), w ω)) ∧
      (∀ ω : Fin M, (∀ i ∈ I, ω ∉ E i) →
        {S : Finset (Fin (n + m)) | (g ω).IsNClique k S ∨ (g ω)ᶜ.IsNClique k S}.ncard ≤ m)

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ), a % 2 ≠ 0 → a % 2 ≠ 0 → ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
    let k := 2 * (2 * s + 1)
    let n := a * (k * 2 ^ (2 * s + 1))
    ∃ (m M K : ℕ) (g : Fin M → SimpleGraph (Fin (n + m))) (w : Fin M → ℝ)
      (I : Finset (Fin K)) (E : Fin K → Finset (Fin M))
      (Γ : Fin K → Finset (Fin K)) (p x : Fin K → ℝ),
      (∀ ω, 0 ≤ w ω) ∧ (0 < ∑ ω, w ω) ∧
      (∀ i ∈ I, Γ i ⊆ I) ∧
      (∀ i ∈ I, 0 ≤ x i ∧ x i ≤ (1 : ℝ) / 2) ∧
      (∀ i ∈ I, p i ≤ x i * Real.exp (-2 * ∑ j ∈ Γ i, x j)) ∧
      (∀ i ∈ I, ∀ S ⊆ I, i ∉ S → Disjoint S (Γ i) →
        (∑ ω ∈ (E i).filter (fun ω => ∀ j ∈ S, ω ∉ E j), w ω) ≤
          p i * (∑ ω ∈ (Finset.univ : Finset (Fin M)).filter (fun ω => ∀ j ∈ S, ω ∉ E j), w ω)) ∧
      (∀ ω : Fin M, (∀ i ∈ I, ω ∉ E i) →
        {S : Finset (Fin (n + m)) | (g ω).IsNClique k S ∨ (g ω)ᶜ.IsNClique k S}.ncard ≤ m)

theorem main : H1 → H2 →
    OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : a % 2 = 0
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R3_H2_R1_H2_R1
