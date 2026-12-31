import OMAReductions.R_Erdos30_erdos_30_R1_H2_R1

-- Reduction Erdos30.erdos_30.R1.H2.R1.H3.R1 of step Erdos30.erdos_30.R1.H2.R1.H3
-- Credit: @adavidzh


namespace OMA.R_Erdos30_erdos_30_R1_H2_R1_H3_R1

open Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ∃ K : ℕ, ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → K ≤ A.card →
    (¬ ∃ (s m : ℕ) (_ : NeZero m) (D : Finset (ZMod m)),
      s ∈ A ∧ (∀ a ∈ A, s ≤ a) ∧ D.card+1=A.card ∧ A.card^2 ≤ m+3*A.card ∧
      IsSidon (D : Set (ZMod m)) ∧ (∀ z : ZMod m, z ≠ 0 → ∃ b ∈ D, ∃ c ∈ D, b-c=z) ∧
      64*(D.filter (fun d => s+d.val ∉ A)).card < D.card) →
    ∃ a ∈ A, ∃ b ∈ A, (A.card : ℝ)^2-(A.card : ℝ)^(1+ε) ≤ (b : ℝ)-a

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ∃ K : ℕ, ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → K ≤ A.card →
    (¬ ∃ (s m : ℕ) (_ : NeZero m) (D : Finset (ZMod m)),
      s ∈ A ∧ (∀ a ∈ A, s ≤ a) ∧ D.card+1=A.card ∧ A.card^2 ≤ m+3*A.card ∧
      IsSidon (D : Set (ZMod m)) ∧ (∀ z : ZMod m, z ≠ 0 → ∃ b ∈ D, ∃ c ∈ D, b-c=z) ∧
      64*(D.filter (fun d => s+d.val ∉ A)).card < D.card) →
    ∃ a ∈ A, ∃ b ∈ A, (A.card : ℝ)^2-(A.card : ℝ)^(1+ε) ≤ (b : ℝ)-a

theorem main : H1 → H2 →
    OMA.R_Erdos30_erdos_30_R1_H2_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_Erdos30_erdos_30_R1_H2_R1_H3_R1
