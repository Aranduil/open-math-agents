import OMAReductions.R_Erdos644_erdos_644_parts_ii_R1_H1_R2_H4_R1

/-!
Refine H2 at r = 614.
-/

namespace OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R2_H4_R1_H2_R1

open Finset Filter Asymptotics

def H1 : Prop :=
  ∀ r : ℕ, 307 < r → r ≤ 614 → ∃ L : ℝ, Tendsto
    (fun k : ℕ => ((Hypergraph.subfamilyTransversalBound k r 2).toNat : ℝ) / (k : ℝ)) atTop (nhds L)

def H2 : Prop :=
  ∀ r : ℕ, 614 < r → ∃ L : ℝ, Tendsto
    (fun k : ℕ => ((Hypergraph.subfamilyTransversalBound k r 2).toNat : ℝ) / (k : ℝ)) atTop (nhds L)

theorem main : H1 → H2 → OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R2_H4_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 614
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R2_H4_R1_H2_R1
