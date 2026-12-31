import OMAReductions.R_oeis_a219842_R2_H1_R1_H1_R1

/-!
Refine H2 at n = 50000534.
-/

namespace OMA.R_oeis_a219842_R2_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 25000267 < n → n ≤ 50000534 → n ≤ 50000178 → n ≤ 100000000 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧
      (2 * x * y - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 50000534 < n → n ≤ 50000178 → n ≤ 100000000 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧
      (2 * x * y - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a219842_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 50000534
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a219842_R2_H1_R1_H1_R1_H2_R1
