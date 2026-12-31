import OMAReductions.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R1

-- Reduction opg-long-directed-cycles-in-digraph-with-minimum-in-and-out-degree.R1.H1.R1 of step opg-long-directed-cycles-in-digraph-with-minimum-in-and-out-degree.R1.H1
-- Credit: @Gonhog-Creator

/-!
Case split on the degree bound: the leaf quantifies over d with
2 <= d <= 3. Splitting into the single-degree cases d = 2 (directed
cycle of length at least 5) and d = 3 (length at least 7) lets the two
cases be attacked independently - the d = 2 case is the smallest
instance of the Jackson-type bound and the most plausible paper-level
proof. Random sampling found no counterexample for d = 2 on n <= 8.
-/

namespace OMA.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R1_H1_R1

open OMA.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree
open scoped Classical

/-- Degree case d = 2: cycle of length at least 5. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n →
    ∀ (G : Digraph (Fin n)) [DecidableRel G.Adj],
      IsOriented G → IsStrong G →
      (∀ v : Fin n, 2 ≤ indegree G v ∧ 2 ≤ outdegree G v) →
      ∃ k : ℕ, 5 ≤ k ∧ HasDirectedCycleOfLength G k

/-- Degree case d = 3: cycle of length at least 7. -/
def H2 : Prop := ∀ n : ℕ, 7 ≤ n →
    ∀ (G : Digraph (Fin n)) [DecidableRel G.Adj],
      IsOriented G → IsStrong G →
      (∀ v : Fin n, 3 ≤ indegree G v ∧ 3 ≤ outdegree G v) →
      ∃ k : ℕ, 7 ≤ k ∧ HasDirectedCycleOfLength G k

theorem main : H1 → H2 →
    OMA.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R1.H1 := by
  intro h2 h3 n d hd2 hd3 hn G inst hO hS hdeg
  interval_cases d
  · exact h2 n hn G hO hS hdeg
  · exact h3 n hn G hO hS hdeg

end OMA.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R1_H1_R1
