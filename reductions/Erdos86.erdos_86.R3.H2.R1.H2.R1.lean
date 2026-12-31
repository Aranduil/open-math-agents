import OMAReductions.R_Erdos86_erdos_86_R3_H2_R1

-- Reduction Erdos86.erdos_86.R3.H2.R1.H2.R1 of step Erdos86.erdos_86.R3.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos86_erdos_86_R3_H2_R1_H2_R1

open Filter SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos86_erdos_86_R3_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (δ : ℝ), δ < 0 → 0 < δ → ∃ m : ℕ, 2 ≤ m ∧ ∃ a : ℕ → ℝ, a 0 = 0 ∧
    (1/4 - δ) * m * (m - 1 : ℝ) ≤ a m ∧
    ∀ n : ℕ, n < m → ∀ G : SimpleGraph (Fin (n+1) → Bool), G ≤ hypercube (n+1) →
      ¬ cycleGraph 4 ⊑ G → ∃ i : Fin (n+1),
        (a (n+1) - a n) * 2^(n+1) ≤ 2 * (∑ v,
          if G.Adj v (Function.update v i (!v i)) then (0 : ℝ) else (n : ℝ) - G.degree v)

/-- Second half. -/
def H2 : Prop :=
  ∀ (δ : ℝ), ¬ (δ < 0) → 0 < δ → ∃ m : ℕ, 2 ≤ m ∧ ∃ a : ℕ → ℝ, a 0 = 0 ∧
    (1/4 - δ) * m * (m - 1 : ℝ) ≤ a m ∧
    ∀ n : ℕ, n < m → ∀ G : SimpleGraph (Fin (n+1) → Bool), G ≤ hypercube (n+1) →
      ¬ cycleGraph 4 ⊑ G → ∃ i : Fin (n+1),
        (a (n+1) - a n) * 2^(n+1) ≤ 2 * (∑ v,
          if G.Adj v (Function.update v i (!v i)) then (0 : ℝ) else (n : ℝ) - G.degree v)

theorem main : H1 → H2 →
    OMA.R_Erdos86_erdos_86_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro δ
  by_cases hc : δ < 0
  · exact @h1 δ hc
  · exact @h2 δ hc

end OMA.R_Erdos86_erdos_86_R3_H2_R1_H2_R1
