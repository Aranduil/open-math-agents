import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R2_H2_R1_H2_R1

-- Reduction GracefulLabeling.graceful_tree_conjecture.R2.H2.R1.H2.R1.H2.R1 of step GracefulLabeling.graceful_tree_conjecture.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R2_H2_R1_H2_R1_H2_R1

open SimpleGraph
open OMA.R_GracefulLabeling_graceful_tree_conjecture_R2_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], Nonempty V → T.IsTree → 6 ≤ T.edgeFinset.card →
    let m := T.edgeFinset.card
    let width (f : V → ℕ) : Sym2 V → ℕ :=
      Sym2.lift ⟨fun u v => Nat.dist (f u) (f v), fun u v => Nat.dist_comm (f u) (f v)⟩
    let counts (f : V → ℕ) := ∀ j a : ℕ, a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 6 ∨ a = m / 6 ^ j →
      (T.edgeFinset.filter (fun e => 6 ^ j * a ∣ width f e)).card = m / (6 ^ j * a)
    (∃ f : V → ℕ, Function.Injective f ∧ (∀ x, f x ≤ m) ∧ counts f) →
    ¬ (∀ v a b c a' b' c' : V, T.Adj v a → T.Adj v b → T.Adj v c →
      T.Adj a a' → T.Adj b b' → T.Adj c c' → a' ≠ v → b' ≠ v → c' ≠ v →
      a = b ∨ a = c ∨ b = c) →
    (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 3) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ m) ∧ counts g ∧
      ((∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (g x) (g y) = d) ∨
        ∃ a ∈ Finset.Icc 1 m, ∃ b ∈ Finset.Icc 1 m, a ≠ b ∧
          T.edgeFinset.val.map (width g) + {b} = (Finset.Icc 1 m).val + {a})

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], ¬ Nonempty V → T.IsTree → 6 ≤ T.edgeFinset.card →
    let m := T.edgeFinset.card
    let width (f : V → ℕ) : Sym2 V → ℕ :=
      Sym2.lift ⟨fun u v => Nat.dist (f u) (f v), fun u v => Nat.dist_comm (f u) (f v)⟩
    let counts (f : V → ℕ) := ∀ j a : ℕ, a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 6 ∨ a = m / 6 ^ j →
      (T.edgeFinset.filter (fun e => 6 ^ j * a ∣ width f e)).card = m / (6 ^ j * a)
    (∃ f : V → ℕ, Function.Injective f ∧ (∀ x, f x ≤ m) ∧ counts f) →
    ¬ (∀ v a b c a' b' c' : V, T.Adj v a → T.Adj v b → T.Adj v c →
      T.Adj a a' → T.Adj b b' → T.Adj c c' → a' ≠ v → b' ≠ v → c' ≠ v →
      a = b ∨ a = c ∨ b = c) →
    (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 3) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ m) ∧ counts g ∧
      ((∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (g x) (g y) = d) ∨
        ∃ a ∈ Finset.Icc 1 m, ∃ b ∈ Finset.Icc 1 m, a ≠ b ∧
          T.edgeFinset.val.map (width g) + {b} = (Finset.Icc 1 m).val + {a})

theorem main : H1 → H2 →
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 T _inst4
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 T _inst4 hc
  · exact @h2 V _inst1 _inst2 T _inst4 hc

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R2_H2_R1_H2_R1_H2_R1
