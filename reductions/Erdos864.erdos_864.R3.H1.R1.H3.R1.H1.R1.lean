import OMAReductions.R_Erdos864_erdos_864_R3_H1_R1_H3_R1

-- Reduction Erdos864.erdos_864.R3.H1.R1.H3.R1.H1.R1 of step Erdos864.erdos_864.R3.H1.R1.H3.R1.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos864_erdos_864_R3_H1_R1_H3_R1_H1_R1

open Finset
open scoped Pointwise

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 1 ≤ m → m ≤ 301 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ B : Finset ℕ, B ⊆ Icc 1 (N-1) →
    (∀ x ∈ B, ∀ y ∈ B, x % 2 = y % 2) →
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ u ∈ B,
      x ≤ y → z ≤ u → x+y = z+u → (x,y) = (z,u)) →
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ u ∈ B, x+y+z ≠ u) →
    (∀ u v : ℕ, v ≤ N → N ≤ 3*(v-u) → ∃ x ∈ B, x ∈ Ico u v) →
    3*m^2*B.card^2 ≤ (m+1)^2*N

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 1 ≤ m → m ≤ 301 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ B : Finset ℕ, B ⊆ Icc 1 (N-1) →
    (∀ x ∈ B, ∀ y ∈ B, x % 2 = y % 2) →
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ u ∈ B,
      x ≤ y → z ≤ u → x+y = z+u → (x,y) = (z,u)) →
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ u ∈ B, x+y+z ≠ u) →
    (∀ u v : ℕ, v ≤ N → N ≤ 3*(v-u) → ∃ x ∈ B, x ∈ Ico u v) →
    3*m^2*B.card^2 ≤ (m+1)^2*N

theorem main : H1 → H2 →
    OMA.R_Erdos864_erdos_864_R3_H1_R1_H3_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_Erdos864_erdos_864_R3_H1_R1_H3_R1_H1_R1
