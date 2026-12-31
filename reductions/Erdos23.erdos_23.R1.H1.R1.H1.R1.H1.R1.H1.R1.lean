import OMAReductions.R_Erdos23_erdos_23_R1_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_Erdos23_erdos_23_R1_H1_R1_H1_R1_H1_R1_H1_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (V : Type) [Fintype V], Fintype.card V = 5 * n →
    ∀ G : SimpleGraph V, G.CliqueFree 3 →
      (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
      2 * n ^ 2 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 3 * n ^ 2 + 2 →
      (¬ ∃ c : V → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y) →
      ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (V : Type) [Fintype V], Fintype.card V = 5 * n →
    ∀ G : SimpleGraph V, G.CliqueFree 3 →
      (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
      2 * n ^ 2 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 3 * n ^ 2 + 2 →
      (¬ ∃ c : V → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y) →
      ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos23_erdos_23_R1_H1_R1_H1_R1_H1_R1_H1_R1
