import OMAReductions.R_oeis_a398149_R1_H1_R1

/-!
Bisect H1 band [2, 302] at m = 152.
-/

namespace OMA.R_oeis_a398149_R1_H1_R1_H1_R1

open OMA.S_oeis_a398149

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 152 → Set.Infinite {k : ℕ | 1 ≤ k ∧
      ∀ j ∈ Finset.Ico 1 m,
        ∃ i < (tab k).length,
          ((pos i).2 ≠ (pos k).2 ∧
            rowSum (tab k) (pos k).2 + j = rowSum (tab k) (pos i).2) ∨
          ((pos i).1 ≠ (pos k).1 ∧
            rowSum (tab k) (pos k).2 + j = colSum (tab k) (pos i).1) ∨
          ((pos i).2 ≠ (pos k).2 ∧
            colSum (tab k) (pos k).1 + j = rowSum (tab k) (pos i).2) ∨
          ((pos i).1 ≠ (pos k).1 ∧
            colSum (tab k) (pos k).1 + j = colSum (tab k) (pos i).1)}

def H2 : Prop :=
  ∀ m : ℕ, 152 < m → m ≤ 302 → Set.Infinite {k : ℕ | 1 ≤ k ∧
      ∀ j ∈ Finset.Ico 1 m,
        ∃ i < (tab k).length,
          ((pos i).2 ≠ (pos k).2 ∧
            rowSum (tab k) (pos k).2 + j = rowSum (tab k) (pos i).2) ∨
          ((pos i).1 ≠ (pos k).1 ∧
            rowSum (tab k) (pos k).2 + j = colSum (tab k) (pos i).1) ∨
          ((pos i).2 ≠ (pos k).2 ∧
            colSum (tab k) (pos k).1 + j = rowSum (tab k) (pos i).2) ∨
          ((pos i).1 ≠ (pos k).1 ∧
            colSum (tab k) (pos k).1 + j = colSum (tab k) (pos i).1)}

theorem main : H1 → H2 → OMA.R_oeis_a398149_R1_H1_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 152
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a398149_R1_H1_R1_H1_R1
