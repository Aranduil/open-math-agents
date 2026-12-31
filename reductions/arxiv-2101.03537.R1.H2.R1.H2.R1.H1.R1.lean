import OMAReductions.R_arxiv_2101_03537_R1_H2_R1_H2_R1

/-!
Bisect H1 at a = 150.
-/

namespace OMA.R_arxiv_2101_03537_R1_H2_R1_H2_R1_H1_R1

open OMA.S_arxiv_2101_03537
open OMA.R_arxiv_2101_03537_R1 (exists_mono_of_mul_le_one has_linear_mono_of_transpose)

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 150 → ∀ (H : Bigraph a b), (underlyingGraph H).IsAcyclic →
    2 ≤ a → 2 ≤ b →
    ¬ (∀ i j, H i j = false) →
    ¬ (∀ i j, H i j = true) →
    ¬ (a = 2 ∧ b = 2 ∧
        ((∀ i j, H i j = decide (i.val = j.val)) ∨
         (∀ i j, H i j = decide (i.val ≠ j.val)) ∨
         (∀ i j, H i j = decide (i.val = 0)) ∨
         (∀ i j, H i j = decide (i.val = 1)) ∨
         (∀ i j, H i j = decide (j.val = 0)) ∨
         (∀ i j, H i j = decide (j.val = 1)))) →
    (a = 2 → ¬ ∃ r c, ∀ j, H r j = c) →
    (b = 2 → ¬ ∃ s c, ∀ i, H i s = c) →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n → ¬ Contains G H → ¬ Contains G (bicomplement H) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c

def H2 : Prop :=
  ∀ a b : ℕ, 150 < a → a ≤ 300 → ∀ (H : Bigraph a b), (underlyingGraph H).IsAcyclic →
    2 ≤ a → 2 ≤ b →
    ¬ (∀ i j, H i j = false) →
    ¬ (∀ i j, H i j = true) →
    ¬ (a = 2 ∧ b = 2 ∧
        ((∀ i j, H i j = decide (i.val = j.val)) ∨
         (∀ i j, H i j = decide (i.val ≠ j.val)) ∨
         (∀ i j, H i j = decide (i.val = 0)) ∨
         (∀ i j, H i j = decide (i.val = 1)) ∨
         (∀ i j, H i j = decide (j.val = 0)) ∨
         (∀ i j, H i j = decide (j.val = 1)))) →
    (a = 2 → ¬ ∃ r c, ∀ j, H r j = c) →
    (b = 2 → ¬ ∃ s c, ∀ i, H i s = c) →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n → ¬ Contains G H → ¬ Contains G (bicomplement H) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c

theorem main : H1 → H2 → OMA.R_arxiv_2101_03537_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 a b hhi
  by_cases h : a ≤ 150
  · exact h1 a b h
  · exact h2 a b (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2101_03537_R1_H2_R1_H2_R1_H1_R1
