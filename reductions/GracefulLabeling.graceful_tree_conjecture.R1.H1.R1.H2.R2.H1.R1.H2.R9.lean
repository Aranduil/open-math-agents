import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1

-- Reduction GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H2.R2.H1.R1.H2.R9 of step GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H2.R2.H1.R1.H2
-- Credit: @LiamQuatrevaux

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H2_R9

open Finset SimpleGraph

/-- Diameter-five class with a central edge in the interior obstruction. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (K : ℕ),
    T.IsTree → (∃ a b : V, T.Adj a b ∧ ∀ v : V, T.dist a v ≤ 2 ∨ T.dist b v ≤ 2) → 5 ≤ T.edgeFinset.card → (∀ c : V, ∃ v : V, v ≠ c ∧ ¬ T.Adj c v) →
    T.edgeFinset.card + 2 ≤ K → K ≤ T.edgeFinset.card + (T.edgeFinset.card - 1) / 2 →
    ∀ f : V → ℕ, Function.Injective f → (∀ v, f v ≤ K) →
    (∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d) →
    ∀ u p, f u = 0 → T.Adj u p → (∀ y, T.Adj u y → y = p) → 2 * f p ≤ K →
    ∀ S : Finset V, u ∈ S → 2 ≤ S.card →
    (∀ x ∈ S, ∀ q, T.Adj x q → (∀ y, T.Adj x y → y = q) →
      ∀ n ∈ Icc 1 K, f x + n = 2 * f q → ∃ y ∈ S, f y = n) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d

/-- The remainder excluding the central-edge class. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (K : ℕ),
    T.IsTree → ¬ (∃ a b : V, T.Adj a b ∧ ∀ v : V, T.dist a v ≤ 2 ∨ T.dist b v ≤ 2) → 5 ≤ T.edgeFinset.card → (∀ c : V, ∃ v : V, v ≠ c ∧ ¬ T.Adj c v) →
    T.edgeFinset.card + 2 ≤ K → K ≤ T.edgeFinset.card + (T.edgeFinset.card - 1) / 2 →
    ∀ f : V → ℕ, Function.Injective f → (∀ v, f v ≤ K) →
    (∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d) →
    ∀ u p, f u = 0 → T.Adj u p → (∀ y, T.Adj u y → y = p) → 2 * f p ≤ K →
    ∀ S : Finset V, u ∈ S → 2 ≤ S.card →
    (∀ x ∈ S, ∀ q, T.Adj x q → (∀ y, T.Adj x y → y = q) →
      ∀ n ∈ Icc 1 K, f x + n = 2 * f q → ∃ y ∈ S, f y = n) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d

theorem main : H1 → H2 → OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 V _ _ T _ K tree m5 ns hK1 hK2 f fi fb fc u p hu hp only low S mem card closed
  by_cases hd : ∃ a b : V, T.Adj a b ∧ ∀ v : V, T.dist a v ≤ 2 ∨ T.dist b v ≤ 2
  · exact h1 (V := V) T K tree hd m5 ns hK1 hK2 f fi fb fc u p hu hp only low S mem card closed
  · exact h2 (V := V) T K tree hd m5 ns hK1 hK2 f fi fb fc u p hu hp only low S mem card closed

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H2_R9
