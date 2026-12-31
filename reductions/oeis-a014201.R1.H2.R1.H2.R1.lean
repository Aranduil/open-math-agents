import OMAReductions.R_oeis_a014201_R1_H2_R1

/-!
Split tail 1 ≤ k at k = 301.
-/

namespace OMA.R_oeis_a014201_R1_H2_R1_H2_R1

open Asymptotics Filter OMA.S_oeis_a014201

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 301 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |(a n : ℝ) - 2 * (Real.pi / Real.sqrt 3) * n| ^ (4 * k) ≤ (n : ℝ) ^ (k + 4)

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |(a n : ℝ) - 2 * (Real.pi / Real.sqrt 3) * n| ^ (4 * k) ≤ (n : ℝ) ^ (k + 4)

theorem main : H1 → H2 → OMA.R_oeis_a014201_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 301
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a014201_R1_H2_R1_H2_R1
