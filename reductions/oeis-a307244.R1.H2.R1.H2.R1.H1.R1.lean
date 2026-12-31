import OMAReductions.R_oeis_a307244_R1_H2_R1_H2_R1

/-!
Bisect H1 band (301, 602] at n = 451.
-/

namespace OMA.R_oeis_a307244_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a307244

def H1 : Prop :=
  ∀ n : ℕ, 301 < n → n ≤ 451 → ∀ k p : ℕ, a n < k → p.Prime → p ^ 2 ∣ k → 3 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    3 ^ (k - 1) ≡ 1 [MOD a n * k] →
    ∃ q : ℕ, q.Prime ∧ a n < q ∧ q < k ∧ q ≠ 3 ∧ orderOf (3 : ZMod (a n)) ∣ q - 1

def H2 : Prop :=
  ∀ n : ℕ, 451 < n → n ≤ 602 → ∀ k p : ℕ, a n < k → p.Prime → p ^ 2 ∣ k → 3 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    3 ^ (k - 1) ≡ 1 [MOD a n * k] →
    ∃ q : ℕ, q.Prime ∧ a n < q ∧ q < k ∧ q ≠ 3 ∧ orderOf (3 : ZMod (a n)) ∣ q - 1

theorem main : H1 → H2 → OMA.R_oeis_a307244_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 451
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a307244_R1_H2_R1_H2_R1_H1_R1
