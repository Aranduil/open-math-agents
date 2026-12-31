import OMAReductions.R_oeis_a330411_R1_H2_R1

/-!
Bisect H1 at b = 150.
-/

namespace OMA.R_oeis_a330411_R1_H2_R1_H1_R1

open OMA.S_oeis_a330411

def H1 : Prop :=
  ∀ b d : ℕ, b ≤ 150 → ∀ (r : ℤ), 2 < b → 1 < d → 0 < r → r < (d : ℤ) →
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → z b (b*d) ((b : ℤ)*r) k = 0

def H2 : Prop :=
  ∀ b d : ℕ, 150 < b → b ≤ 300 → ∀ (r : ℤ), 2 < b → 1 < d → 0 < r → r < (d : ℤ) →
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → z b (b*d) ((b : ℤ)*r) k = 0

theorem main : H1 → H2 → OMA.R_oeis_a330411_R1_H2_R1.H1 := by
  intro h1 h2 b d hhi
  by_cases h : b ≤ 150
  · exact h1 b d h
  · exact h2 b d (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a330411_R1_H2_R1_H1_R1
