import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1

open SimpleGraph Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n))
      (a b : Fin n),
    a ∈ S → b ∈ S → a ≠ b → ¬ G.Adj a b →
    (∀ v ∈ S, ((G.neighborFinset v) ∩ S).card = if v = a ∨ v = b then 2 else 3) →
    (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, G.Adj u v → G.Adj v w → ¬ G.Adj w u) →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      (((G.neighborFinset u) ∩ G.neighborFinset v) ∩ S).card ≤ 1) →
    (∀ m ∈ ({5, 6, 8} : Finset ℕ), ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S) →
    (∀ T ⊆ S, T.Nonempty → T.card < S.card →
      3 ≤ ((T.product (S \ T)).filter (fun p => G.Adj p.1 p.2)).card +
        (if a ∈ T ↔ b ∈ T then 0 else 1)) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k ∧ ∀ x ∈ c.support, x ∈ S

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n))
      (a b : Fin n),
    a ∈ S → b ∈ S → a ≠ b → ¬ G.Adj a b →
    (∀ v ∈ S, ((G.neighborFinset v) ∩ S).card = if v = a ∨ v = b then 2 else 3) →
    (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, G.Adj u v → G.Adj v w → ¬ G.Adj w u) →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      (((G.neighborFinset u) ∩ G.neighborFinset v) ∩ S).card ≤ 1) →
    (∀ m ∈ ({5, 6, 8} : Finset ℕ), ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S) →
    (∀ T ⊆ S, T.Nonempty → T.card < S.card →
      3 ≤ ((T.product (S \ T)).filter (fun p => G.Adj p.1 p.2)).card +
        (if a ∈ T ↔ b ∈ T then 0 else 1)) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k ∧ ∀ x ∈ c.support, x ∈ S

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1
