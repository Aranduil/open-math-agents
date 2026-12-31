import OMAReductions.R_oeis_a014688_R2_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at q = 450.
-/

namespace OMA.R_oeis_a014688_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ q length : ℕ, 300 < q → q ≤ 450 → 3 ≤ q → ∃ a : ℕ, 1 ≤ a ∧
    ∀ j < length, Nat.ModEq q (Nat.nth Nat.Prime (a + j - 1)) 1

def H2 : Prop :=
  ∀ q length : ℕ, 450 < q → q ≤ 600 → 3 ≤ q → ∃ a : ℕ, 1 ≤ a ∧
    ∀ j < length, Nat.ModEq q (Nat.nth Nat.Prime (a + j - 1)) 1

theorem main : H1 → H2 → OMA.R_oeis_a014688_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 q length hlo hhi
  by_cases h : q ≤ 450
  · exact h1 q length hlo h
  · exact h2 q length (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a014688_R2_H2_R1_H2_R1_H1_R1
