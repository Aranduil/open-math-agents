import OMAReductions.R_arxiv_1906_02538_R1_H4_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_arxiv_1906_02538_R1_H4_R1_H1_R1

open OMA.S_arxiv_1906_02538

def H1 : Prop :=
  ∀ p l a b c : ℕ, p ≤ 150 → (p, l, a, b, c) ∈ table → 5 < p → IsUniversal p l a b c

def H2 : Prop :=
  ∀ p l a b c : ℕ, 150 < p → p ≤ 300 → (p, l, a, b, c) ∈ table → 5 < p → IsUniversal p l a b c

theorem main : H1 → H2 → OMA.R_arxiv_1906_02538_R1_H4_R1.H1 := by
  intro h1 h2 p l a b c hhi
  by_cases h : p ≤ 150
  · exact h1 p l a b c h
  · exact h2 p l a b c (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_1906_02538_R1_H4_R1_H1_R1
