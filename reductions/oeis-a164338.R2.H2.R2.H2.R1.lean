import OMAReductions.R_oeis_a164338_R2_H2_R2

/-!
Refine H2 at n = 10.
-/

namespace OMA.R_oeis_a164338_R2_H2_R2_H2_R1

open OMA.S_oeis_a164338

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 10 → n % 9 = 3 →
    ∃ B : ℕ, ∀ k : ℕ, (Nat.digits 10 ((rats^[k]) n)).length ≤ B

def H2 : Prop :=
  ∀ n : ℕ, 10 < n → n % 9 = 3 →
    ∃ B : ℕ, ∀ k : ℕ, (Nat.digits 10 ((rats^[k]) n)).length ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a164338_R2_H2_R2.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 10
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a164338_R2_H2_R2_H2_R1
