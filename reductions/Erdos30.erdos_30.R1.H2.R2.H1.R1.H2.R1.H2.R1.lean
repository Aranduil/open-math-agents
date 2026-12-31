import OMAReductions.R_Erdos30_erdos_30_R1_H2_R2_H1_R1_H2_R1

-- Reduction Erdos30.erdos_30.R1.H2.R2.H1.R1.H2.R1.H2.R1 of step Erdos30.erdos_30.R1.H2.R2.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos30_erdos_30_R1_H2_R2_H1_R1_H2_R1_H2_R1

open Finset
open OMA.R_Erdos30_erdos_30_R1_H2_R2_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (K : ℕ), K % 2 = 0 ∧ K % 2 ≠ 0 ∧ ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → K ≤ A.card →
    ∀ a b : ℕ, a ∈ A → b ∈ A → A ⊆ Icc a b →
    let k := A.card
    let q := Nat.sqrt k
    let t := k * q
    let D := ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < t)).image
      (fun p => p.2 - p.1)
    let M := ∑ d ∈ Ico 1 t \ D, (t - d)
    let c := fun j => (A.filter (fun x => x ≤ j ∧ j < x + t)).card
    2 * M < k * t →
      k * t ≤ 2 * M + ∑ i ∈ range k, (2 * i + 1) *
        ((Ico a (b + t)).filter (fun j => c j + i < q ∨ q + i < c j)).card

/-- Second half. -/
def H2 : Prop :=
  ∃ (K : ℕ), K % 2 ≠ 0 ∧ K % 2 ≠ 0 ∧ ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → K ≤ A.card →
    ∀ a b : ℕ, a ∈ A → b ∈ A → A ⊆ Icc a b →
    let k := A.card
    let q := Nat.sqrt k
    let t := k * q
    let D := ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < t)).image
      (fun p => p.2 - p.1)
    let M := ∑ d ∈ Ico 1 t \ D, (t - d)
    let c := fun j => (A.filter (fun x => x ≤ j ∧ j < x + t)).card
    2 * M < k * t →
      k * t ≤ 2 * M + ∑ i ∈ range k, (2 * i + 1) *
        ((Ico a (b + t)).filter (fun j => c j + i < q ∨ q + i < c j)).card

theorem main : H1 → H2 →
    OMA.R_Erdos30_erdos_30_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨K, _hc, hrest⟩
  exact ⟨K, hrest⟩

end OMA.R_Erdos30_erdos_30_R1_H2_R2_H1_R1_H2_R1_H2_R1
