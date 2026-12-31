import OMAReductions.R_oeis_a237595_R1_H3_R1_H2_R1

/-!
Bisect H1 band (301, 602] at n = 451.
-/

namespace OMA.R_oeis_a237595_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 301 < n → n ≤ 451 → ∃ k, 0 < k ∧ 2 * k ≤ n + 1 ∧
    (Nat.primeCounting (n + k * (k + 1) / 2)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 451 < n → n ≤ 602 → ∃ k, 0 < k ∧ 2 * k ≤ n + 1 ∧
    (Nat.primeCounting (n + k * (k + 1) / 2)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a237595_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 451
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a237595_R1_H3_R1_H2_R1_H1_R1
