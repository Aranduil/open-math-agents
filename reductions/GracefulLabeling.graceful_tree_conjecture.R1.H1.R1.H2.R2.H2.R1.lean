import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2

-- Reduction GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H2.R2.H2.R1 of step GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H2_R1

open SimpleGraph
variable {V : Type} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
open OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (K : ℕ), Nonempty V → T.IsTree → 5 ≤ T.edgeFinset.card → (∀ c : V, ∃ v : V, v ≠ c ∧ ¬ T.Adj c v) →
    T.edgeFinset.card + 2 ≤ K → K ≤ T.edgeFinset.card + (T.edgeFinset.card - 1) / 2 →
    let valid := fun f : V → ℕ => Function.Injective f ∧ (∀ v, f v ≤ K) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d
    (∃ f, valid f) →
    (∀ f, valid f → (∃ v, f v = K) ∧ ∃ u, f u = 0 ∧
      (∀ p, T.Adj u p → ∃ y, T.Adj u y ∧ y ≠ p) ∧
      ∀ p, 2 * f p < K → p ≠ u → ∃ z, 2 * f p ≤ f z ∧
        Relation.ReflTransGen (fun x y => (T.Adj x y ∧ x ≠ p ∧ y ≠ p) ∨
          f x + f y = 2 * f p) u z) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (K : ℕ), ¬ Nonempty V → T.IsTree → 5 ≤ T.edgeFinset.card → (∀ c : V, ∃ v : V, v ≠ c ∧ ¬ T.Adj c v) →
    T.edgeFinset.card + 2 ≤ K → K ≤ T.edgeFinset.card + (T.edgeFinset.card - 1) / 2 →
    let valid := fun f : V → ℕ => Function.Injective f ∧ (∀ v, f v ≤ K) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d
    (∃ f, valid f) →
    (∀ f, valid f → (∃ v, f v = K) ∧ ∃ u, f u = 0 ∧
      (∀ p, T.Adj u p → ∃ y, T.Adj u y ∧ y ≠ p) ∧
      ∀ p, 2 * f p < K → p ≠ u → ∃ z, 2 * f p ≤ f z ∧
        Relation.ReflTransGen (fun x y => (T.Adj x y ∧ x ≠ p ∧ y ≠ p) ∨
          f x + f y = 2 * f p) u z) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d

theorem main : H1 → H2 →
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 T _inst4 K
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 T _inst4 K hc
  · exact @h2 V _inst1 _inst2 T _inst4 K hc

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H2_R1
