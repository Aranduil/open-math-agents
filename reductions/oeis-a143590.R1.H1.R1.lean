import OMAReductions.R_oeis_a143590_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a143590_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n →
    (∑ i ∈ Finset.Ico m n,
      (((OMA.S_oeis_a143590.row i).count 2 : ℝ) -
        ((OMA.S_oeis_a143590.row i).count 1 : ℝ)) * (2 / 3 : ℝ) ^ i) ≤
      3 / ((k + 1 : ℕ) : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n →
    (∑ i ∈ Finset.Ico m n,
      (((OMA.S_oeis_a143590.row i).count 2 : ℝ) -
        ((OMA.S_oeis_a143590.row i).count 1 : ℝ)) * (2 / 3 : ℝ) ^ i) ≤
      3 / ((k + 1 : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a143590_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a143590_R1_H1_R1
