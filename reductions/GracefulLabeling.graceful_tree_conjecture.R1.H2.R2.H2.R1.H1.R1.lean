import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R2_H2_R1

-- Reduction GracefulLabeling.graceful_tree_conjecture.R1.H2.R2.H2.R1.H1.R1 of step GracefulLabeling.graceful_tree_conjecture.R1.H2.R2.H2.R1.H1
-- Credit: @adavidzh


namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R2_H2_R1_H1_R1

open SimpleGraph
open OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R2_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], Nonempty V → T.IsTree →
    let m := T.edgeFinset.card
    ∀ b ∈ Finset.Icc 1 m, ∀ f : V → ℕ, Function.Injective f → (∀ x, f x ≤ m) →
      (∀ d ∈ Finset.Icc 1 m, d ≠ b → ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d) →
      (¬ ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = b) →
      (∃ x y u v, T.Adj x y ∧ T.Adj u v ∧ s(x,y) ≠ s(u,v) ∧
        Nat.dist (f x) (f y) = m+2-b ∧ Nat.dist (f u) (f v) = m+2-b) →
      ¬ (∀ v a b c a' b' c' : V, T.Adj v a → T.Adj v b → T.Adj v c →
        T.Adj a a' → T.Adj b b' → T.Adj c c' → a' ≠ v → b' ≠ v → c' ≠ v →
        a = b ∨ a = c ∨ b = c) →
      (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
      (∃ c : V, ∀ v : V, T.dist c v ≤ 3) →
      ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ m) ∧
        ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (g x) (g y) = d

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], ¬ Nonempty V → T.IsTree →
    let m := T.edgeFinset.card
    ∀ b ∈ Finset.Icc 1 m, ∀ f : V → ℕ, Function.Injective f → (∀ x, f x ≤ m) →
      (∀ d ∈ Finset.Icc 1 m, d ≠ b → ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d) →
      (¬ ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = b) →
      (∃ x y u v, T.Adj x y ∧ T.Adj u v ∧ s(x,y) ≠ s(u,v) ∧
        Nat.dist (f x) (f y) = m+2-b ∧ Nat.dist (f u) (f v) = m+2-b) →
      ¬ (∀ v a b c a' b' c' : V, T.Adj v a → T.Adj v b → T.Adj v c →
        T.Adj a a' → T.Adj b b' → T.Adj c c' → a' ≠ v → b' ≠ v → c' ≠ v →
        a = b ∨ a = c ∨ b = c) →
      (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
      (∃ c : V, ∀ v : V, T.dist c v ≤ 3) →
      ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ m) ∧
        ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (g x) (g y) = d

theorem main : H1 → H2 →
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 T _inst4
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 T _inst4 hc
  · exact @h2 V _inst1 _inst2 T _inst4 hc

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R2_H2_R1_H1_R1
