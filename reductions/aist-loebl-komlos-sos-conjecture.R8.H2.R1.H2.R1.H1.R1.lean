import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R8_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_aist_loebl_komlos_sos_conjecture_R8_H2_R1_H2_R1_H1_R1

open SimpleGraph
open SimpleGraph Finset
open Finset SimpleGraph
open SimpleGraph Finset
open Classical
open Classical
open SimpleGraph

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 150 → 7 ≤ k → Odd k → k + 4 ≤ n → n < 2 * k →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      (∑ v : Fin n, G.degree v) ≤ (k - 1) * n →
      n ≤ ∑ u ∈ Finset.univ.filter (fun v : Fin n => k ≤ G.degree v),
            (G.neighborFinset u ∩ Finset.univ.filter (fun v : Fin n => k ≤ G.degree v)).card →
      (∀ U : Finset (Fin n), U.Nonempty → ∃ v ∈ U, (G.neighborFinset v ∩ U).card < k) →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → ¬ (T.diam ≤ 5) → Nonempty (T.Copy G)

def H2 : Prop :=
  ∀ n k : ℕ, 150 < n → n ≤ 300 → 7 ≤ k → Odd k → k + 4 ≤ n → n < 2 * k →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      (∑ v : Fin n, G.degree v) ≤ (k - 1) * n →
      n ≤ ∑ u ∈ Finset.univ.filter (fun v : Fin n => k ≤ G.degree v),
            (G.neighborFinset u ∩ Finset.univ.filter (fun v : Fin n => k ≤ G.degree v)).card →
      (∀ U : Finset (Fin n), U.Nonempty → ∃ v ∈ U, (G.neighborFinset v ∩ U).card < k) →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → ¬ (T.diam ≤ 5) → Nonempty (T.Copy G)

theorem main : H1 → H2 → OMA.R_aist_loebl_komlos_sos_conjecture_R8_H2_R1_H2_R1.H1 := by
  intro h1 h2 n k hhi
  by_cases h : n ≤ 150
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h) hhi

end OMA.R_aist_loebl_komlos_sos_conjecture_R8_H2_R1_H2_R1_H1_R1
