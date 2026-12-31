import OMAReductions.R_Erdos572_erdos_572_R3_H1_R1

-- Reduction Erdos572.erdos_572.R3.H1.R1.H2.R1 of step Erdos572.erdos_572.R3.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos572_erdos_572_R3_H1_R1_H2_R1

open SimpleGraph Finset Filter
open scoped Classical
open OMA.R_Erdos572_erdos_572_R3_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 3 ≤ k → k % 2 = 0 →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop,
    let n := 2^j
    ∃ (G : SimpleGraph (Fin n)) (P : Finset (Finset (Sym2 (Fin n))))
      (w : Sym2 (Fin n) → ℝ) (a : Finset (Sym2 (Fin n)) → ℝ),
      (∀ i ∈ G.edgeFinset, 0 ≤ w i ∧ w i ≤ 1) ∧
      (∀ B ∈ P, B ⊆ G.edgeFinset ∧ 2 ≤ B.card ∧ 0 ≤ a B) ∧
      c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ ∑ i ∈ G.edgeFinset, w i ∧
      (∑ B ∈ P, a B * ∏ i ∈ B, w i) ≤ C * ∑ i ∈ G.edgeFinset, w i ∧
      ∀ H : SimpleGraph (Fin n), H ≤ G →
        (∃ f : Fin (2*k) ↪ Fin n, H = (cycleGraph (2*k)).map f) →
        ∃ i ∈ H.edgeFinset, 1 ≤ ∑ B ∈ P with B ⊆ H.edgeFinset ∧ i ∈ B, a B

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 3 ≤ k → k % 2 = 0 →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop,
    let n := 2^j
    ∃ (G : SimpleGraph (Fin n)) (P : Finset (Finset (Sym2 (Fin n))))
      (w : Sym2 (Fin n) → ℝ) (a : Finset (Sym2 (Fin n)) → ℝ),
      (∀ i ∈ G.edgeFinset, 0 ≤ w i ∧ w i ≤ 1) ∧
      (∀ B ∈ P, B ⊆ G.edgeFinset ∧ 2 ≤ B.card ∧ 0 ≤ a B) ∧
      c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ ∑ i ∈ G.edgeFinset, w i ∧
      (∑ B ∈ P, a B * ∏ i ∈ B, w i) ≤ C * ∑ i ∈ G.edgeFinset, w i ∧
      ∀ H : SimpleGraph (Fin n), H ≤ G →
        (∃ f : Fin (2*k) ↪ Fin n, H = (cycleGraph (2*k)).map f) →
        ∃ i ∈ H.edgeFinset, 1 ≤ ∑ B ∈ P with B ⊆ H.edgeFinset ∧ i ∈ B, a B

theorem main : H1 → H2 →
    OMA.R_Erdos572_erdos_572_R3_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_Erdos572_erdos_572_R3_H1_R1_H2_R1
