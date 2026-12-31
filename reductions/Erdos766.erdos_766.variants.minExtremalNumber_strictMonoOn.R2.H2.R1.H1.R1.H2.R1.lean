import OMAReductions.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R2_H2_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R2_H2_R1_H1_R1_H2_R1

open SimpleGraph
open scoped SimpleGraph
open Filter SimpleGraph Fintype
open scoped SimpleGraph
open Filter SimpleGraph Fintype
open scoped SimpleGraph
open Filter SimpleGraph
open Filter SimpleGraph
open scoped SimpleGraph

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, k < l → l+1 < k^2/4 → 2*k-3 < l+1 →
    ∃ A : SimpleGraph (Fin k), A.edgeSet.ncard = l ∧ A.IsBipartite ∧
      ∀ B : SimpleGraph (Fin k), B.edgeSet.ncard = l+1 → B.IsBipartite →
        extremalNumber n A < extremalNumber n B

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 300 → ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, k < l → l+1 < k^2/4 → 2*k-3 < l+1 →
    ∃ A : SimpleGraph (Fin k), A.edgeSet.ncard = l ∧ A.IsBipartite ∧
      ∀ B : SimpleGraph (Fin k), B.edgeSet.ncard = l+1 → B.IsBipartite →
        extremalNumber n A < extremalNumber n B

theorem main : H1 → H2 → OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 300
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R2_H2_R1_H1_R1_H2_R1
