import OMAReductions.R_oeis_a374264_R2_H2_R1_H2_R1

/-!
Bisect H1 band (306, 612] at n = 459.
-/

namespace OMA.R_oeis_a374264_R2_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a374264

def H1 : Prop :=
  ∀ n : ℕ, 306 < n → n ≤ 459 → ¬ n.Prime → ∃ p l : ℕ, p.Prime ∧ n < p ∧
    (∀ b : ℕ, 2 ≤ b → b ≤ n → (baseVal p b).Prime) ∧
    l.Prime ∧ n < l ∧ l < baseVal p (n+1) ∧ l ∣ baseVal p (n+1)

def H2 : Prop :=
  ∀ n : ℕ, 459 < n → n ≤ 612 → ¬ n.Prime → ∃ p l : ℕ, p.Prime ∧ n < p ∧
    (∀ b : ℕ, 2 ≤ b → b ≤ n → (baseVal p b).Prime) ∧
    l.Prime ∧ n < l ∧ l < baseVal p (n+1) ∧ l ∣ baseVal p (n+1)

theorem main : H1 → H2 → OMA.R_oeis_a374264_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 459
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a374264_R2_H2_R1_H2_R1_H1_R1
