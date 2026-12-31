import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R1

-- Reduction GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H2.R1.H1.R1 of step GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H2.R1.H1
-- Credit: @adavidzh


namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R1_H1_R1

open SimpleGraph
open OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (K : ℕ), Nonempty V → T.IsTree → 5 ≤ T.edgeFinset.card → (∀ c : V, ∃ v : V, v ≠ c ∧ ¬ T.Adj c v) →
    T.edgeFinset.card + 2 ≤ K → K ≤ T.edgeFinset.card + (T.edgeFinset.card - 1) / 2 →
    ∀ f : V → ℕ, Function.Injective f → (∀ v, f v ≤ K) →
    (∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d) →
    (∃ u v : V, u ≠ v ∧ ¬ T.Adj u v ∧ f u = 0 ∧ f v = K) →
    ¬ (∀ v a b c a' b' c' : V, T.Adj v a → T.Adj v b → T.Adj v c →
      T.Adj a a' → T.Adj b b' → T.Adj c c' → a' ≠ v → b' ≠ v → c' ≠ v →
      a = b ∨ a = c ∨ b = c) →
    (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
    (∃ c : V, ∀ v : V, T.dist c v ≤ 3) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (K : ℕ), ¬ Nonempty V → T.IsTree → 5 ≤ T.edgeFinset.card → (∀ c : V, ∃ v : V, v ≠ c ∧ ¬ T.Adj c v) →
    T.edgeFinset.card + 2 ≤ K → K ≤ T.edgeFinset.card + (T.edgeFinset.card - 1) / 2 →
    ∀ f : V → ℕ, Function.Injective f → (∀ v, f v ≤ K) →
    (∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d) →
    (∃ u v : V, u ≠ v ∧ ¬ T.Adj u v ∧ f u = 0 ∧ f v = K) →
    ¬ (∀ v a b c a' b' c' : V, T.Adj v a → T.Adj v b → T.Adj v c →
      T.Adj a a' → T.Adj b b' → T.Adj c c' → a' ≠ v → b' ≠ v → c' ≠ v →
      a = b ∨ a = c ∨ b = c) →
    (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
    (∃ c : V, ∀ v : V, T.dist c v ≤ 3) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d

theorem main : H1 → H2 →
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 T _inst4 K
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 T _inst4 K hc
  · exact @h2 V _inst1 _inst2 T _inst4 K hc

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R1_H1_R1
