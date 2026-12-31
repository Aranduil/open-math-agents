import OMAReductions.R_oeis_a228431_R2_H3_R1_H2_R1

/-!
Refine H2 at n = 9200.
-/

namespace OMA.R_oeis_a228431_R2_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 4600 < n → n ≤ 9200 → n % 3 = 2 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x * (x + 1) / 2 + y * (2 * y - 1)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 9200 < n → n % 3 = 2 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x * (x + 1) / 2 + y * (2 * y - 1)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a228431_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 9200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a228431_R2_H3_R1_H2_R1_H2_R1
