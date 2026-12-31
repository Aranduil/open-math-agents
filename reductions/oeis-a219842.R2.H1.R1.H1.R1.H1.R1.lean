import OMAReductions.R_oeis_a219842_R2_H1_R1_H1_R1

/-!
Bisect H1 band (357, 25000267] at n = 12500312.
-/

namespace OMA.R_oeis_a219842_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 357 < n → n ≤ 12500312 → n ≤ 100000000 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧
      (2 * x * y - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 12500312 < n → n ≤ 25000267 → n ≤ 100000000 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧
      (2 * x * y - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a219842_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 12500312
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a219842_R2_H1_R1_H1_R1_H1_R1
