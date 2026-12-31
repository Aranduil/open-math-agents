import OMAReductions.R_Erdos23_erdos_23_R3_H2_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_Erdos23_erdos_23_R3_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 600 < k → k ≤ 1200 → ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧
    ∀ (V : Type) [Fintype V], Fintype.card V = 5 * m →
    ∀ (G : SimpleGraph V), Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G →
      (2486 * (5 * m) ^ 2 < 20000 * G.edgeFinset.card ∧
        20000 * G.edgeFinset.card < 3197 * (5 * m) ^ 2) →
      ∃ c : V → Bool, k * (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0)
        ≤ 2 * (k + 1) * m ^ 2

def H2 : Prop :=
  ∀ k : ℕ, 1200 < k → ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧
    ∀ (V : Type) [Fintype V], Fintype.card V = 5 * m →
    ∀ (G : SimpleGraph V), Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G →
      (2486 * (5 * m) ^ 2 < 20000 * G.edgeFinset.card ∧
        20000 * G.edgeFinset.card < 3197 * (5 * m) ^ 2) →
      ∃ c : V → Bool, k * (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0)
        ≤ 2 * (k + 1) * m ^ 2

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1200
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos23_erdos_23_R3_H2_R1_H2_R1_H2_R1
