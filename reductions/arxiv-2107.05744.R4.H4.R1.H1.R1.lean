import OMAReductions.R_arxiv_2107_05744_R4_H4_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_arxiv_2107_05744_R4_H4_R1_H1_R1

open Finset OMA.S_arxiv_2107_05744

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 150 → ∀ [Fact p.Prime] (S : Finset (GroupPoints p)), S.card = p → IsSidon S →
    (p ≤ 100000 ∨ ∃ i j : ℕ, i+j ≤ p/8+10 ∧ ∑ z ∈ S, z.1^i * z.2^j ≠ 0) →
    ∃ H : AddSubgroup (GroupPoints p), (H : Set (GroupPoints p)) = missingDifferences S

def H2 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → ∀ [Fact p.Prime] (S : Finset (GroupPoints p)), S.card = p → IsSidon S →
    (p ≤ 100000 ∨ ∃ i j : ℕ, i+j ≤ p/8+10 ∧ ∑ z ∈ S, z.1^i * z.2^j ≠ 0) →
    ∃ H : AddSubgroup (GroupPoints p), (H : Set (GroupPoints p)) = missingDifferences S

theorem main : H1 → H2 → OMA.R_arxiv_2107_05744_R4_H4_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 150
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2107_05744_R4_H4_R1_H1_R1
