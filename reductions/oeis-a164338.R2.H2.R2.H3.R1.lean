import OMAReductions.R_oeis_a164338_R2_H2_R2

/-!
Refine H3 at n = 10.
-/

namespace OMA.R_oeis_a164338_R2_H2_R2_H3_R1

open OMA.S_oeis_a164338

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 10 → n % 9 = 1 →
    (∀ B : ℕ, ∃ k : ℕ, B < (Nat.digits 10 ((rats^[k]) n)).length) →
    ∃ k j : ℕ, (rats^[k]) n = (rats^[j]) 12334444

def H2 : Prop :=
  ∀ n : ℕ, 10 < n → n % 9 = 1 →
    (∀ B : ℕ, ∃ k : ℕ, B < (Nat.digits 10 ((rats^[k]) n)).length) →
    ∃ k j : ℕ, (rats^[k]) n = (rats^[j]) 12334444

theorem main : H1 → H2 → OMA.R_oeis_a164338_R2_H2_R2.H3 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 10
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a164338_R2_H2_R2_H3_R1
