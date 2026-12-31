import OMAReductions.R_Erdos23_erdos_23_R3_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at k = 450.
-/

namespace OMA.R_Erdos23_erdos_23_R3_H2_R1_H2_R1_H1_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 450 → ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧
    ∀ (V : Type) [Fintype V], Fintype.card V = 5 * m →
    ∀ (G : SimpleGraph V), Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G →
      (2486 * (5 * m) ^ 2 < 20000 * G.edgeFinset.card ∧
        20000 * G.edgeFinset.card < 3197 * (5 * m) ^ 2) →
      ∃ c : V → Bool, k * (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0)
        ≤ 2 * (k + 1) * m ^ 2

def H2 : Prop :=
  ∀ k : ℕ, 450 < k → k ≤ 600 → ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧
    ∀ (V : Type) [Fintype V], Fintype.card V = 5 * m →
    ∀ (G : SimpleGraph V), Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G →
      (2486 * (5 * m) ^ 2 < 20000 * G.edgeFinset.card ∧
        20000 * G.edgeFinset.card < 3197 * (5 * m) ^ 2) →
      ∃ c : V → Bool, k * (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0)
        ≤ 2 * (k + 1) * m ^ 2

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 450
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos23_erdos_23_R3_H2_R1_H2_R1_H1_R1
