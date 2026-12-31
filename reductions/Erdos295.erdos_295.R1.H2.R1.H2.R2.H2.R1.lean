import OMAReductions.R_Erdos295_erdos_295_R1_H2_R1_H2_R2

-- Reduction Erdos295.erdos_295.R1.H2.R1.H2.R2.H2.R1 of step Erdos295.erdos_295.R1.H2.R1.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R2_H2_R1

open Filter Finset Chebyshev
set_option maxHeartbeats 800000 in
open OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (A : ℕ), A % 2 = 0 → ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (a : Fin m → ℕ),
    StrictMono a → (∀ i, N ≤ a i) →
    (N : ℚ) * ((∑ i : Fin (m + 2), 1 / ((N + i.val : ℕ) : ℚ)) - 1) ≤ A →
    let B := N + m - 1
    let t := (Finset.univ.filter fun i => B < a i).card
    N * t ^ 2 ≤ A * (B * (B + t)) →
    5 * N ≤ 2 * B → 5 * B ≤ 14 * N → t ^ 2 ≤ 18 * A * N →
    ∀ q z : ℕ, 2 * B < q → (∀ i, a i < q) → q < z →
      2 ^ N ≤ z ^ (150 * (A + 1)) →
      1 - ∑ i, 1 / (a i : ℚ) = 1 / (q : ℚ) + 1 / (z : ℚ) → False

/-- Second half. -/
def H2 : Prop :=
  ∀ (A : ℕ), A % 2 ≠ 0 → ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (a : Fin m → ℕ),
    StrictMono a → (∀ i, N ≤ a i) →
    (N : ℚ) * ((∑ i : Fin (m + 2), 1 / ((N + i.val : ℕ) : ℚ)) - 1) ≤ A →
    let B := N + m - 1
    let t := (Finset.univ.filter fun i => B < a i).card
    N * t ^ 2 ≤ A * (B * (B + t)) →
    5 * N ≤ 2 * B → 5 * B ≤ 14 * N → t ^ 2 ≤ 18 * A * N →
    ∀ q z : ℕ, 2 * B < q → (∀ i, a i < q) → q < z →
      2 ^ N ≤ z ^ (150 * (A + 1)) →
      1 - ∑ i, 1 / (a i : ℚ) = 1 / (q : ℚ) + 1 / (z : ℚ) → False

theorem main : H1 → H2 →
    OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A
  by_cases hc : A % 2 = 0
  · exact @h1 A hc
  · exact @h2 A hc

end OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R2_H2_R1
