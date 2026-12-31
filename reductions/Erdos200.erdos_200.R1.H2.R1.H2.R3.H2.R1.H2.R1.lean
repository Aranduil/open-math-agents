import OMAReductions.R_Erdos200_erdos_200_R1_H2_R1_H2_R3_H2_R1

-- Reduction Erdos200.erdos_200.R1.H2.R1.H2.R3.H2.R1.H2.R1 of step Erdos200.erdos_200.R1.H2.R1.H2.R3.H2.R1.H2
-- Credit: @adavidzh

open Finset

namespace OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R3_H2_R1_H2_R1

open OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R3

/-- First half. -/
def H1 : Prop :=
  ∀ (K : ℕ), K % 2 = 0 → K % 2 ≠ 0 → 1 ≤ K → ∃ A : ℝ, 0 < A ∧ ∀ C : ℕ, 2 ≤ C →
    ∃ M : ℕ, ∀ k : ℕ, M ≤ k →
      let P := primorial (k-1)
      let N := 2 ^ (K*k)
      let S := (Ico k (k^C)).filter Nat.Prime
      let μ := ((k : ℝ) - 1) * ∑ p ∈ S, (1 : ℝ) / p
      let center := fun b : ℕ =>
        ((k : ℝ) - 1) * ∑ p ∈ S.filter (fun p => ¬ p ∣ b), (1 : ℝ) / p
      let count := fun a b : ℕ =>
        (S.filter (fun p => ¬ p ∣ b ∧ ∃ i ∈ Ico 1 k, p ∣ a + i * (P*b))).card
      (∑ a ∈ (Ico k N).filter (fun a => Nat.Coprime a P), ∑ b ∈ Ico 1 N,
        ((max (center b - (count a b : ℝ)) 0)^2)^k) ≤
          (N : ℝ) * N * (A * k * μ)^k

/-- Second half. -/
def H2 : Prop :=
  ∀ (K : ℕ), K % 2 ≠ 0 → K % 2 ≠ 0 → 1 ≤ K → ∃ A : ℝ, 0 < A ∧ ∀ C : ℕ, 2 ≤ C →
    ∃ M : ℕ, ∀ k : ℕ, M ≤ k →
      let P := primorial (k-1)
      let N := 2 ^ (K*k)
      let S := (Ico k (k^C)).filter Nat.Prime
      let μ := ((k : ℝ) - 1) * ∑ p ∈ S, (1 : ℝ) / p
      let center := fun b : ℕ =>
        ((k : ℝ) - 1) * ∑ p ∈ S.filter (fun p => ¬ p ∣ b), (1 : ℝ) / p
      let count := fun a b : ℕ =>
        (S.filter (fun p => ¬ p ∣ b ∧ ∃ i ∈ Ico 1 k, p ∣ a + i * (P*b))).card
      (∑ a ∈ (Ico k N).filter (fun a => Nat.Coprime a P), ∑ b ∈ Ico 1 N,
        ((max (center b - (count a b : ℝ)) 0)^2)^k) ≤
          (N : ℝ) * N * (A * k * μ)^k

theorem main : H1 → H2 →
    OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K
  by_cases hc : K % 2 = 0
  · exact @h1 K hc
  · exact @h2 K hc

end OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R3_H2_R1_H2_R1
