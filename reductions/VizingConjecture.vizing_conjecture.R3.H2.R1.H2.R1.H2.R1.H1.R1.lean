import OMAReductions.R_VizingConjecture_vizing_conjecture_R3_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R1_H2_R1_H2_R1_H1_R1

open SimpleGraph Finset
open SimpleGraph
open SimpleGraph Finset
open SimpleGraph Finset
open Finset
open Finset SimpleGraph
open Classical in
open Classical in
open Classical in
open Classical in
open Classical in
open Classical in

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 150 → ∀ (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
    2 ≤ G.dominationNumber → G.dominationNumber ≤ H.dominationNumber →
    (¬ ∃ c : Fin m → Fin G.dominationNumber, ∀ x y : Fin m, x ≠ y → c x = c y → G.Adj x y) →
    (¬ ∃ d : Fin n → Fin H.dominationNumber, ∀ x y : Fin n, x ≠ y → d x = d y → H.Adj x y) →
    (¬ ∃ S : Finset (Fin m), S.card = G.dominationNumber ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y ∧ ∀ z : Fin m, ¬ (G.Adj x z ∧ G.Adj y z)) →
    (¬ ∃ T : Finset (Fin n), T.card = H.dominationNumber ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ H.Adj x y ∧ ∀ z : Fin n, ¬ (H.Adj x z ∧ H.Adj y z)) →
    5 ≤ G.dominationNumber →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

def H2 : Prop :=
  ∀ m n : ℕ, 150 < m → m ≤ 300 → ∀ (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
    2 ≤ G.dominationNumber → G.dominationNumber ≤ H.dominationNumber →
    (¬ ∃ c : Fin m → Fin G.dominationNumber, ∀ x y : Fin m, x ≠ y → c x = c y → G.Adj x y) →
    (¬ ∃ d : Fin n → Fin H.dominationNumber, ∀ x y : Fin n, x ≠ y → d x = d y → H.Adj x y) →
    (¬ ∃ S : Finset (Fin m), S.card = G.dominationNumber ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y ∧ ∀ z : Fin m, ¬ (G.Adj x z ∧ G.Adj y z)) →
    (¬ ∃ T : Finset (Fin n), T.card = H.dominationNumber ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ H.Adj x y ∧ ∀ z : Fin n, ¬ (H.Adj x z ∧ H.Adj y z)) →
    5 ≤ G.dominationNumber →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

theorem main : H1 → H2 → OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m n hhi
  by_cases h : m ≤ 150
  · exact h1 m n h
  · exact h2 m n (Nat.lt_of_not_ge h) hhi

end OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R1_H2_R1_H2_R1_H1_R1
