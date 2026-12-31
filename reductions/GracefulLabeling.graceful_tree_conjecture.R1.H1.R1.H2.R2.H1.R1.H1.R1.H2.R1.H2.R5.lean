import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1

-- Reduction GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R5 of step GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2
-- Credit: @LiamQuatrevaux

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R5

open Finset SimpleGraph

/-- Four-leg even-b spiders with d = 2c +- 1 in the boundary remainder. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (K : ℕ),
    T.IsTree → (∃ (a b c d : ℕ) (φ : V → ℕ), (Even b ∧ 0 < b ∧ (d + 1 = 2 * c ∨ d = 2 * c + 1)) ∧
      Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c + 4 * d) ∧
      (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
        (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
        (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
        (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) → (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) → ¬ (∀ v a b c a' b' c' : V, T.Adj v a → T.Adj v b → T.Adj v c →
      T.Adj a a' → T.Adj b b' → T.Adj c c' → a' ≠ v → b' ≠ v → c' ≠ v →
      a = b ∨ a = c ∨ b = c) → 5 ≤ T.edgeFinset.card → (∀ c : V, ∃ v : V, v ≠ c ∧ ¬ T.Adj c v) →
    T.edgeFinset.card + 2 ≤ K → K ≤ T.edgeFinset.card + (T.edgeFinset.card - 1) / 2 →
    let valid := fun f : V → ℕ => Function.Injective f ∧ (∀ v, f v ≤ K) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d
    (∃ f, valid f ∧ ∃ u p, f u = 0 ∧ T.Adj u p ∧ ∀ y, T.Adj u y → y = p) →
    (∀ f, valid f → ∀ u p, f u = 0 → T.Adj u p → (∀ y, T.Adj u y → y = p) → K < 2 * f p) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d

/-- The remainder excluding that family. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (K : ℕ),
    T.IsTree → ¬ ((∃ (a b c d : ℕ) (φ : V → ℕ), (Even b ∧ 0 < b ∧ (d + 1 = 2 * c ∨ d = 2 * c + 1)) ∧
      Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c + 4 * d) ∧
      (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
        (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
        (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
        (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u))) → (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) → ¬ (∀ v a b c a' b' c' : V, T.Adj v a → T.Adj v b → T.Adj v c →
      T.Adj a a' → T.Adj b b' → T.Adj c c' → a' ≠ v → b' ≠ v → c' ≠ v →
      a = b ∨ a = c ∨ b = c) → 5 ≤ T.edgeFinset.card → (∀ c : V, ∃ v : V, v ≠ c ∧ ¬ T.Adj c v) →
    T.edgeFinset.card + 2 ≤ K → K ≤ T.edgeFinset.card + (T.edgeFinset.card - 1) / 2 →
    let valid := fun f : V → ℕ => Function.Injective f ∧ (∀ v, f v ≤ K) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d
    (∃ f, valid f ∧ ∃ u p, f u = 0 ∧ T.Adj u p ∧ ∀ y, T.Adj u y → y = p) →
    (∀ f, valid f → ∀ u p, f u = 0 → T.Adj u p → (∀ y, T.Adj u y → y = p) → K < 2 * f p) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d

theorem main : H1 → H2 → OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ T _ K tree nr ncat m5 ns hK1 hK2
  by_cases hsp : ∃ (a b c d : ℕ) (φ : V → ℕ), (Even b ∧ 0 < b ∧ (d + 1 = 2 * c ∨ d = 2 * c + 1)) ∧
      Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c + 4 * d) ∧
      (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
        (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
        (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
        (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)
  · exact h1 (V := V) T K tree hsp nr ncat m5 ns hK1 hK2
  · exact h2 (V := V) T K tree hsp nr ncat m5 ns hK1 hK2

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R5
