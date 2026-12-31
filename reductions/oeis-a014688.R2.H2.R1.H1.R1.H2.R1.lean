import OMAReductions.R_oeis_a014688_R2_H2_R1_H1_R1

/-!
Refine H2 at q = 300.
-/

namespace OMA.R_oeis_a014688_R2_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ q length : ℕ, 150 < q → q ≤ 300 → q ≤ 300 → 3 ≤ q → ∃ a : ℕ, 1 ≤ a ∧
    ∀ j < length, Nat.ModEq q (Nat.nth Nat.Prime (a + j - 1)) 1

def H2 : Prop :=
  ∀ q length : ℕ, 300 < q → q ≤ 300 → 3 ≤ q → ∃ a : ℕ, 1 ≤ a ∧
    ∀ j < length, Nat.ModEq q (Nat.nth Nat.Prime (a + j - 1)) 1

theorem main : H1 → H2 → OMA.R_oeis_a014688_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 q length hlo
  by_cases h : q ≤ 300
  · exact h1 q length hlo h
  · exact h2 q length (Nat.lt_of_not_ge h)

end OMA.R_oeis_a014688_R2_H2_R1_H1_R1_H2_R1
