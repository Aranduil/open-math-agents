import OMAReductions.R_oeis_a399572_R2_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at a = 1200.
-/

namespace OMA.R_oeis_a399572_R2_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a b c k : ℕ, 600 < a → a ≤ 1200 → 0 < a → 0 < b → 0 < c → a ≠ b → a ≠ c → b ≠ c →
    (a % 3, b % 3, c % 3) ∈ ({(0,0,1), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,2)} : Finset (ℕ × ℕ × ℕ)) →
    a ^ 3 + 2 * a ^ 2 * c + a * c ^ 2 + b ^ 3 + c ^ 3 = 1 + a * b ^ 2 + 3 * a * b * c + b * c ^ 2 →
    2 * (b ^ 2 + 2 * a * c + c ^ 2) = k * (k + 1) →
    b ^ 2 + 2 * a * c + c ^ 2 ∈ ({0, 1, 3, 21, 28, 351, 465, 1081} : Set ℕ)

def H2 : Prop :=
  ∀ a b c k : ℕ, 1200 < a → 0 < a → 0 < b → 0 < c → a ≠ b → a ≠ c → b ≠ c →
    (a % 3, b % 3, c % 3) ∈ ({(0,0,1), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,2)} : Finset (ℕ × ℕ × ℕ)) →
    a ^ 3 + 2 * a ^ 2 * c + a * c ^ 2 + b ^ 3 + c ^ 3 = 1 + a * b ^ 2 + 3 * a * b * c + b * c ^ 2 →
    2 * (b ^ 2 + 2 * a * c + c ^ 2) = k * (k + 1) →
    b ^ 2 + 2 * a * c + c ^ 2 ∈ ({0, 1, 3, 21, 28, 351, 465, 1081} : Set ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a399572_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a b c k hlo
  by_cases h : a ≤ 1200
  · exact h1 a b c k hlo h
  · exact h2 a b c k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a399572_R2_H2_R1_H2_R1_H2_R1_H2_R1
