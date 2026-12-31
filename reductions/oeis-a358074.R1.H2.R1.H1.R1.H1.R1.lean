import OMAReductions.R_oeis_a358074_R1_H2_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_oeis_a358074_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a358074

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 75 → (a = 1 ∨ a = 4 ∨ a = 5) → 6 ≤ b →
    ∀ u v c d : ℕ, 0 < u → u ≤ v → u % 2 = v % 2 → u * v = b.factorial - a.factorial → b < c → c < d →
    ∀ x y : ℕ, x ^ 2 + c.factorial = ((u + v) / 2) ^ 2 + a.factorial →
      y ^ 2 + d.factorial = ((u + v) / 2) ^ 2 + a.factorial → False

def H2 : Prop :=
  ∀ a b : ℕ, 75 < a → a ≤ 150 → (a = 1 ∨ a = 4 ∨ a = 5) → 6 ≤ b →
    ∀ u v c d : ℕ, 0 < u → u ≤ v → u % 2 = v % 2 → u * v = b.factorial - a.factorial → b < c → c < d →
    ∀ x y : ℕ, x ^ 2 + c.factorial = ((u + v) / 2) ^ 2 + a.factorial →
      y ^ 2 + d.factorial = ((u + v) / 2) ^ 2 + a.factorial → False

theorem main : H1 → H2 → OMA.R_oeis_a358074_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 a b hhi
  by_cases h : a ≤ 75
  · exact h1 a b h
  · exact h2 a b (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a358074_R1_H2_R1_H1_R1_H1_R1
