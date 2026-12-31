import OMAReductions.R_Erdos661_erdos_661_R3

-- Reduction Erdos661.erdos_661.R3.H2.R1 of step Erdos661.erdos_661.R3.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos661_erdos_661_R3_H2_R1

open Filter Asymptotics Finset EuclideanGeometry
open scoped Classical EuclideanGeometry
open OMA.R_Erdos661_erdos_661_R3

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ (A B : Finset (ℕ × ℕ)) (q R : ℕ) (C : Finset ℕ),
      A.card = n ∧ B.card = n ∧ Disjoint A B ∧ 0 < q ∧
      (∀ p ∈ A ×ˢ B,
        let t := Nat.dist p.1.1 p.2.1 ^ 2 + Nat.dist p.1.2 p.2.2 ^ 2
        t ≤ R ∧ t % q ∈ C) ∧
      ((((Finset.range (R+1)).filter (fun t => t % q ∈ C ∧
        ∀ p ∈ t.primeFactors, p % 4 = 3 → Even (padicValNat p t))).card : ℕ) : ℝ) ≤
        ε * ((n : ℝ) / (Real.log n).sqrt)

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ (A B : Finset (ℕ × ℕ)) (q R : ℕ) (C : Finset ℕ),
      A.card = n ∧ B.card = n ∧ Disjoint A B ∧ 0 < q ∧
      (∀ p ∈ A ×ˢ B,
        let t := Nat.dist p.1.1 p.2.1 ^ 2 + Nat.dist p.1.2 p.2.2 ^ 2
        t ≤ R ∧ t % q ∈ C) ∧
      ((((Finset.range (R+1)).filter (fun t => t % q ∈ C ∧
        ∀ p ∈ t.primeFactors, p % 4 = 3 → Even (padicValNat p t))).card : ℕ) : ℝ) ≤
        ε * ((n : ℝ) / (Real.log n).sqrt)

theorem main : H1 → H2 →
    OMA.R_Erdos661_erdos_661_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_Erdos661_erdos_661_R3_H2_R1
