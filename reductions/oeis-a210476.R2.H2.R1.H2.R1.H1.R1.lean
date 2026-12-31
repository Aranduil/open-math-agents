import OMAReductions.R_oeis_a210476_R2_H2_R1_H2_R1

/-!
Bisect H1 band (302, 604] at n = 453.
-/

namespace OMA.R_oeis_a210476_R2_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a210476

def H1 : Prop :=
  ∀ n : ℕ, 302 < n → n ≤ 453 → n ≠ 7 → ∀ q : ℕ, P3 q →
    ((Finset.Ioo (q * n) (nextP3 q * n)).filter P3).card = 1 →
    (∀ r : ℕ, r < q → P3 r →
      ((Finset.Ioo (r * n) (nextP3 r * n)).filter P3).card ≠ 1) →
    (q + 4).Prime

def H2 : Prop :=
  ∀ n : ℕ, 453 < n → n ≤ 604 → n ≠ 7 → ∀ q : ℕ, P3 q →
    ((Finset.Ioo (q * n) (nextP3 q * n)).filter P3).card = 1 →
    (∀ r : ℕ, r < q → P3 r →
      ((Finset.Ioo (r * n) (nextP3 r * n)).filter P3).card ≠ 1) →
    (q + 4).Prime

theorem main : H1 → H2 → OMA.R_oeis_a210476_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 453
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a210476_R2_H2_R1_H2_R1_H1_R1
