import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H4_R1_H1_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1

open Finset Arxiv.«2607.08366»

def H1 : Prop :=
  ∀ k p : ℕ, k ≤ 75 → 8 ≤ k → p.Prime → p < minModulus k →
    ∀ B : Finset (ZMod p), B.card = k → ¬ IsValidMod B

def H2 : Prop :=
  ∀ k p : ℕ, 75 < k → k ≤ 150 → 8 ≤ k → p.Prime → p < minModulus k →
    ∀ B : Finset (ZMod p), B.card = k → ¬ IsValidMod B

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 k p hhi
  by_cases h : k ≤ 75
  · exact h1 k p h
  · exact h2 k p (Nat.lt_of_not_ge h) hhi

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
