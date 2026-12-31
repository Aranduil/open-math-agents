import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R2_H3_R1_H2_R1

-- Reduction GracefulLabeling.graceful_tree_conjecture.R2.H3.R1.H2.R1.H2.R1 of step GracefulLabeling.graceful_tree_conjecture.R2.H3.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R2_H3_R1_H2_R1_H2_R1

open Finset
open OMA.R_GracefulLabeling_graceful_tree_conjecture_R2_H3_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], Nonempty V → T.IsTree →
    7 ≤ T.edgeFinset.card →
    (¬ ∃ (k : ℕ) (p : Fin k → V), Function.Injective p ∧
      (∀ i : Fin k, (h : i.val + 1 < k) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
      (∀ v : V, (∃ i : Fin k, v = p i) ∨ ∃ i : Fin k, T.Adj v (p i))) →
    (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 3) →
    let m := T.edgeFinset.card
    let width (f : V → ℕ) : Sym2 V → ℕ :=
      Sym2.lift ⟨fun u v => Nat.dist (f u) (f v), fun u v => Nat.dist_comm (f u) (f v)⟩
    ∀ a ∈ Finset.Icc 1 m, ∀ b ∈ Finset.Icc 1 m, a ≠ b → a < m → b < m →
      (∀ j c : ℕ, c=1 ∨ c=2 ∨ c=3 ∨ c=6 ∨ c=m/6^j → (6^j*c ∣ a ↔ 6^j*c ∣ b)) →
      (∃ f : V → ℕ, Function.Injective f ∧ (∀ x, f x ≤ m) ∧
        T.edgeFinset.val.map (width f) + {b} = (Finset.Icc 1 m).val + {a}) →
      ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ m) ∧
        ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (g x) (g y) = d

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], ¬ Nonempty V → T.IsTree →
    7 ≤ T.edgeFinset.card →
    (¬ ∃ (k : ℕ) (p : Fin k → V), Function.Injective p ∧
      (∀ i : Fin k, (h : i.val + 1 < k) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
      (∀ v : V, (∃ i : Fin k, v = p i) ∨ ∃ i : Fin k, T.Adj v (p i))) →
    (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 3) →
    let m := T.edgeFinset.card
    let width (f : V → ℕ) : Sym2 V → ℕ :=
      Sym2.lift ⟨fun u v => Nat.dist (f u) (f v), fun u v => Nat.dist_comm (f u) (f v)⟩
    ∀ a ∈ Finset.Icc 1 m, ∀ b ∈ Finset.Icc 1 m, a ≠ b → a < m → b < m →
      (∀ j c : ℕ, c=1 ∨ c=2 ∨ c=3 ∨ c=6 ∨ c=m/6^j → (6^j*c ∣ a ↔ 6^j*c ∣ b)) →
      (∃ f : V → ℕ, Function.Injective f ∧ (∀ x, f x ≤ m) ∧
        T.edgeFinset.val.map (width f) + {b} = (Finset.Icc 1 m).val + {a}) →
      ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ m) ∧
        ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (g x) (g y) = d

theorem main : H1 → H2 →
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 T _inst4
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 T _inst4 hc
  · exact @h2 V _inst1 _inst2 T _inst4 hc

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R2_H3_R1_H2_R1_H2_R1
