import OMAReductions.R_oeis_a358074_R1_H1_R1_H1_R1

/-!
Refine H2 at a = 300.
-/

namespace OMA.R_oeis_a358074_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a358074

def H1 : Prop :=
  ∀ a b : ℕ, 150 < a → a ≤ 300 → a ≤ 300 → 6 ≤ a → a < b → ∀ u v c d : ℕ, 0 < u → u ≤ v → u % 2 = v % 2 →
    u * v = b.factorial - a.factorial → b < c → c < d →
    ∀ x y : ℕ, x ^ 2 + c.factorial = ((u + v) / 2) ^ 2 + a.factorial →
      y ^ 2 + d.factorial = ((u + v) / 2) ^ 2 + a.factorial → False

def H2 : Prop :=
  ∀ a b : ℕ, 300 < a → a ≤ 300 → 6 ≤ a → a < b → ∀ u v c d : ℕ, 0 < u → u ≤ v → u % 2 = v % 2 →
    u * v = b.factorial - a.factorial → b < c → c < d →
    ∀ x y : ℕ, x ^ 2 + c.factorial = ((u + v) / 2) ^ 2 + a.factorial →
      y ^ 2 + d.factorial = ((u + v) / 2) ^ 2 + a.factorial → False

theorem main : H1 → H2 → OMA.R_oeis_a358074_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 a b hlo
  by_cases h : a ≤ 300
  · exact h1 a b hlo h
  · exact h2 a b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a358074_R1_H1_R1_H1_R1_H2_R1
