import OMAReductions.R_arxiv_2107_05744_R3_H1_R1_H2_R1

/-!
Bisect H1 at q = 150.
-/

namespace OMA.R_arxiv_2107_05744_R3_H1_R1_H2_R1_H1_R1

open Finset
open OMA.S_arxiv_2107_05744
open scoped BigOperators

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 150 → ∀ [Fact q.Prime], 11 ≤ q →
    ∀ S : Finset (GroupPoints q), S.card = q → IsSidon S →
      ∀ a b : ZMod q, (a ≠ 0 ∨ b ≠ 0) →
        ¬ (6 ≤ (S.offDiag.filter fun p => a * p.1.1 + b * p.1.2 = a * p.2.1 + b * p.2.2).card ∧
          (S.offDiag.filter fun p => a * p.1.1 + b * p.1.2 = a * p.2.1 + b * p.2.2).card ≤ q - 3)

def H2 : Prop :=
  ∀ q : ℕ, 150 < q → q ≤ 300 → ∀ [Fact q.Prime], 11 ≤ q →
    ∀ S : Finset (GroupPoints q), S.card = q → IsSidon S →
      ∀ a b : ZMod q, (a ≠ 0 ∨ b ≠ 0) →
        ¬ (6 ≤ (S.offDiag.filter fun p => a * p.1.1 + b * p.1.2 = a * p.2.1 + b * p.2.2).card ∧
          (S.offDiag.filter fun p => a * p.1.1 + b * p.1.2 = a * p.2.1 + b * p.2.2).card ≤ q - 3)

theorem main : H1 → H2 → OMA.R_arxiv_2107_05744_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 q hhi
  by_cases h : q ≤ 150
  · exact h1 q h
  · exact h2 q (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2107_05744_R3_H1_R1_H2_R1_H1_R1
