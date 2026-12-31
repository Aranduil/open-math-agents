import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R2_H2_R1

-- Reduction Erdos1135.erdos_1135.R2.H1.R1.H1.R2.H2.R1.H2.R1 of step Erdos1135.erdos_1135.R2.H1.R1.H1.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R2_H2_R1_H2_R1

open Function Finset
open OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R2_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (s : ℕ), s % 2 = 0 → 1636 ≤ s →
    let k := (3 ^ s).log2 + 1
    let D := 2 ^ k - 3 ^ s
    let U := ∑ r ∈ range s, 2 ^ (3 ^ r).log2 * 3 ^ (s - 1 - r)
    ∀ e : ℕ, 4 * e < s + 1 → 250001 * D + 2 ^ k * e ≤ U →
      ∀ S : Finset ℕ, S ⊆ range k → S.card = s →
        (∀ i < k, 2 ^ i ≤ 3 ^ (S.filter fun j => j < i).card) →
        let b := ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card
        let r := b - 2 ^ k * e
        D ∣ r → 250000 < r / D →
        (r / D) % 256 ∉ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159,
          167, 191, 207, 223, 231, 239, 251, 255] : List ℕ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (s : ℕ), s % 2 ≠ 0 → 1636 ≤ s →
    let k := (3 ^ s).log2 + 1
    let D := 2 ^ k - 3 ^ s
    let U := ∑ r ∈ range s, 2 ^ (3 ^ r).log2 * 3 ^ (s - 1 - r)
    ∀ e : ℕ, 4 * e < s + 1 → 250001 * D + 2 ^ k * e ≤ U →
      ∀ S : Finset ℕ, S ⊆ range k → S.card = s →
        (∀ i < k, 2 ^ i ≤ 3 ^ (S.filter fun j => j < i).card) →
        let b := ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card
        let r := b - 2 ^ k * e
        D ∣ r → 250000 < r / D →
        (r / D) % 256 ∉ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159,
          167, 191, 207, 223, 231, 239, 251, 255] : List ℕ)

theorem main : H1 → H2 →
    OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro s
  by_cases hc : s % 2 = 0
  · exact @h1 s hc
  · exact @h2 s hc

end OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R2_H2_R1_H2_R1
