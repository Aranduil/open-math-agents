import OMAReductions.R_Erdos661_erdos_661_R2_H2_R2_H2_R1

-- Reduction Erdos661.erdos_661.R2.H2.R2.H2.R1.H2.R1 of step Erdos661.erdos_661.R2.H2.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos661_erdos_661_R2_H2_R2_H2_R1_H2_R1

open Filter EuclideanGeometry
open scoped Classical
open OMA.R_Erdos661_erdos_661_R2_H2_R2_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ (S : Finset ℝ²) (D : Finset ℝ), 3*2^k ≤ S.card ∧
      (D.card : ℝ) ≤ ε * ((2 ^ k : ℝ) / Real.sqrt (k : ℝ)) ∧
      ∀ x ∈ S, (S.filter fun y => Relation.ReflTransGen
        (fun a b => a ∈ S ∧ b ∈ S ∧ dist a b ∉ D) x y).card ≤ 2^k

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ (S : Finset ℝ²) (D : Finset ℝ), 3*2^k ≤ S.card ∧
      (D.card : ℝ) ≤ ε * ((2 ^ k : ℝ) / Real.sqrt (k : ℝ)) ∧
      ∀ x ∈ S, (S.filter fun y => Relation.ReflTransGen
        (fun a b => a ∈ S ∧ b ∈ S ∧ dist a b ∉ D) x y).card ≤ 2^k

theorem main : H1 → H2 →
    OMA.R_Erdos661_erdos_661_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_Erdos661_erdos_661_R2_H2_R2_H2_R1_H2_R1
