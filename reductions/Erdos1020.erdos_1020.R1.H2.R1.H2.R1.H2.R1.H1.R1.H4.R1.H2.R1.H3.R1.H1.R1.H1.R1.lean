import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1

/-!
Bisect H1 at s = 75.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1

open Finset UV FinsetFamily
open Finset UV FinsetFamily
open Finset UV FinsetFamily
open Finset Erdos1020
open Finset
open Finset
open Finset
open Finset
open Finset

def H1 : Prop :=
  ∀ s m : ℕ, s ≤ 75 → 3 ≤ s → 4 * s + 4 ≤ m →
    (m - 1).choose 4 - (m - 1 - s).choose 4 < (4 * s + 3).choose 4 →
    (4 * s + 3).choose 4 ≤ (m + 1).choose 4 - (m + 1 - s).choose 4 →
    ∀ G : Finset (Finset (Fin m)),
      (∀ E ∈ G, E.card = 4) →
      (∀ E ∈ G, ∀ i j : Fin m, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ G) →
      ¬ G.HasHypergraphMatching (s + 1) →
      (G.filter fun E => ∀ x ∈ E, x.val ≠ 0).HasHypergraphMatching s →
      G.card ≤ max ((4 * s + 3).choose 4) (m.choose 4 - (m - s).choose 4)

open Finset

/- The rank-3 star bound used for the link of the last vertex. -/

def H2 : Prop :=
  ∀ s m : ℕ, 75 < s → s ≤ 150 → 3 ≤ s → 4 * s + 4 ≤ m →
    (m - 1).choose 4 - (m - 1 - s).choose 4 < (4 * s + 3).choose 4 →
    (4 * s + 3).choose 4 ≤ (m + 1).choose 4 - (m + 1 - s).choose 4 →
    ∀ G : Finset (Finset (Fin m)),
      (∀ E ∈ G, E.card = 4) →
      (∀ E ∈ G, ∀ i j : Fin m, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ G) →
      ¬ G.HasHypergraphMatching (s + 1) →
      (G.filter fun E => ∀ x ∈ E, x.val ≠ 0).HasHypergraphMatching s →
      G.card ≤ max ((4 * s + 3).choose 4) (m.choose 4 - (m - s).choose 4)

open Finset

/- The rank-3 star bound used for the link of the last vertex. -/

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 s m hhi
  by_cases h : s ≤ 75
  · exact h1 s m h
  · exact h2 s m (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
