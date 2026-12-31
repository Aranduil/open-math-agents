import OMAReductions.R_Erdos85_erdos_85_R1_H2_R1_H1_R1_H2_R1

-- Reduction Erdos85.erdos_85.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step Erdos85.erdos_85.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos85_erdos_85_R1_H2_R1_H1_R1_H2_R1_H2_R1

open SimpleGraph Filter Finset OMA.R_Erdos85_erdos_85_R1
open scoped Classical
open OMA.R_Erdos85_erdos_85_R1_H2_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ N % 2 ≠ 0 ∧ ∀ n ≥ N, ∀ d M : ℕ, n+6 ≤ M →
    (∃ j < n, d < Erdos85.f j) →
    n < M → M ≤ n+d+2 → Even (M-n) → Odd d →
    d+1 < Erdos85.f M → (∀ j < M, Erdos85.f j ≤ d+1) →
    (∀ G : SimpleGraph (Fin M), ¬ cycleGraph 4 ⊑ G → d+1 ≤ G.minDegree →
      G.IsRegularOfDegree (d+1) ∧ (∀ v a, G.Adj v a → ∃ x, G.Adj v x ∧ G.Adj x a) ∧
      (∀ u v, u=v ∨ G.Adj u v ∨ (∃ x, G.Adj u x ∧ G.Adj x v) ∨
         ∃ a b, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v) ∧
      (∃ u v, u≠v ∧ ¬ G.Adj u v ∧ (¬ ∃ x, G.Adj u x ∧ G.Adj x v) ∧
         ∃ a b, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v)) → d < Erdos85.f n

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ N % 2 ≠ 0 ∧ ∀ n ≥ N, ∀ d M : ℕ, n+6 ≤ M →
    (∃ j < n, d < Erdos85.f j) →
    n < M → M ≤ n+d+2 → Even (M-n) → Odd d →
    d+1 < Erdos85.f M → (∀ j < M, Erdos85.f j ≤ d+1) →
    (∀ G : SimpleGraph (Fin M), ¬ cycleGraph 4 ⊑ G → d+1 ≤ G.minDegree →
      G.IsRegularOfDegree (d+1) ∧ (∀ v a, G.Adj v a → ∃ x, G.Adj v x ∧ G.Adj x a) ∧
      (∀ u v, u=v ∨ G.Adj u v ∨ (∃ x, G.Adj u x ∧ G.Adj x v) ∨
         ∃ a b, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v) ∧
      (∃ u v, u≠v ∧ ¬ G.Adj u v ∧ (¬ ∃ x, G.Adj u x ∧ G.Adj x v) ∧
         ∃ a b, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v)) → d < Erdos85.f n

theorem main : H1 → H2 →
    OMA.R_Erdos85_erdos_85_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_Erdos85_erdos_85_R1_H2_R1_H1_R1_H2_R1_H2_R1
