import OMAReductions.R_oeis_a382055_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 2432.
-/

namespace OMA.R_oeis_a382055_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1216 < n → n ≤ 2432 → n % 4 = 0 → IsPrimePow (n - 1) →
    ∃ (digits : List ℕ) (k : ℕ),
      digits.Perm (List.range' 1 (n - 2)) ∧ 0 < k ∧
        (Nat.ofDigits n digits = (n - 1) * (k * ((n - 1) * k + 1)) ∨
         Nat.ofDigits n digits = (n - 1) * (k * ((n - 1) * k - 1)))

def H2 : Prop :=
  ∀ n : ℕ, 2432 < n → n % 4 = 0 → IsPrimePow (n - 1) →
    ∃ (digits : List ℕ) (k : ℕ),
      digits.Perm (List.range' 1 (n - 2)) ∧ 0 < k ∧
        (Nat.ofDigits n digits = (n - 1) * (k * ((n - 1) * k + 1)) ∨
         Nat.ofDigits n digits = (n - 1) * (k * ((n - 1) * k - 1)))

theorem main : H1 → H2 → OMA.R_oeis_a382055_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 2432
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a382055_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
