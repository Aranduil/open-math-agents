import OMAReductions.R_Erdos30_erdos_30_R1_H1_R3_H3_R1

-- Reduction Erdos30.erdos_30.R1.H1.R3.H3.R1.H2.R1 of step Erdos30.erdos_30.R1.H1.R3.H3.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos30_erdos_30_R1_H1_R3_H3_R1_H2_R1

open OMA.R_Erdos30_erdos_30_R1_H1_R3_H3_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 5 ≤ k → ∀ᶠ t : ℕ in Filter.atTop,
    let series (D : Finset ℕ) : ℝ := ∏' p : Nat.Primes,
      (1 - ((D.image fun j => j % p.val).card:ℝ)/p.val) /
        (1 - 1/(p.val:ℝ))^D.card
    let centered (A : Finset ℕ) :=
      ∑ D ∈ A.powerset, (-1:ℝ)^(A.card-D.card) * series D
    let sets := (Finset.range (t^4)).powersetCard (2*k)
    ((2*k).factorial:ℝ) * (∑ A ∈ sets,
      ((∑ x ∈ Finset.range (t^k), ∏ j ∈ A, (ArithmeticFunction.vonMangoldt (x+j+1) - 1))
        - (t:ℝ)^k * centered A)) ≤ (t:ℝ)^(7*k)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 5 ≤ k → ∀ᶠ t : ℕ in Filter.atTop,
    let series (D : Finset ℕ) : ℝ := ∏' p : Nat.Primes,
      (1 - ((D.image fun j => j % p.val).card:ℝ)/p.val) /
        (1 - 1/(p.val:ℝ))^D.card
    let centered (A : Finset ℕ) :=
      ∑ D ∈ A.powerset, (-1:ℝ)^(A.card-D.card) * series D
    let sets := (Finset.range (t^4)).powersetCard (2*k)
    ((2*k).factorial:ℝ) * (∑ A ∈ sets,
      ((∑ x ∈ Finset.range (t^k), ∏ j ∈ A, (ArithmeticFunction.vonMangoldt (x+j+1) - 1))
        - (t:ℝ)^k * centered A)) ≤ (t:ℝ)^(7*k)

theorem main : H1 → H2 →
    OMA.R_Erdos30_erdos_30_R1_H1_R3_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_Erdos30_erdos_30_R1_H1_R3_H3_R1_H2_R1
