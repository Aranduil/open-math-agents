import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R1_H3_R1

-- Reduction Erdos1029.erdos_1029.R1.H1.R2.H2.R1.H3.R1.H2.R1 of step Erdos1029.erdos_1029.R1.H1.R2.H2.R1.H3.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R1_H3_R1_H2_R1

open SimpleGraph Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ), a % 2 = 0 → a % 2 ≠ 0 → ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s)
    let n := a * (k * 2 ^ (2 * s))
    let A := powersetCard k (univ : Finset (Fin n))
    let edges := fun S : Finset (Fin n) =>
      (S ×ˢ S).filter (fun p => p.1 < p.2)
    let linked := fun (F : Finset (Finset (Fin n))) (x y : Fin n × Fin n) =>
      ∃ S ∈ F, x ∈ edges S ∧ y ∈ edges S
    ∃ d : ℕ, Odd d ∧
      0 < ∑ F ∈ A.powerset.filter (fun F => F.card ≤ d),
        (-1 : ℤ) ^ F.card * 2 ^ Nat.card (Quot (linked F))

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ), a % 2 ≠ 0 → a % 2 ≠ 0 → ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s)
    let n := a * (k * 2 ^ (2 * s))
    let A := powersetCard k (univ : Finset (Fin n))
    let edges := fun S : Finset (Fin n) =>
      (S ×ˢ S).filter (fun p => p.1 < p.2)
    let linked := fun (F : Finset (Finset (Fin n))) (x y : Fin n × Fin n) =>
      ∃ S ∈ F, x ∈ edges S ∧ y ∈ edges S
    ∃ d : ℕ, Odd d ∧
      0 < ∑ F ∈ A.powerset.filter (fun F => F.card ≤ d),
        (-1 : ℤ) ^ F.card * 2 ^ Nat.card (Quot (linked F))

theorem main : H1 → H2 →
    OMA.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : a % 2 = 0
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R1_H3_R1_H2_R1
