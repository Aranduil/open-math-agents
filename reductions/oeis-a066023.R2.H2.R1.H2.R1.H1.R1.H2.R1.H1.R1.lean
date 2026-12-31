import OMAReductions.R_oeis_a066023_R2_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (350, 700] at n = 525.
-/

namespace OMA.R_oeis_a066023_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 350 < n → n ≤ 525 → ∀ m : ℕ, n < m → m < n ^ 2 →
      (∀ p e : ℕ, Nat.Prime p → p ^ e ∣ n ^ 7 + 1 →
        p ^ e ≤ n ^ 4 + m ∨
          (p ^ e + m ≤ n ^ 5 ∧ p ^ e ≤ m * n ^ 2 + 1)) →
      (∀ i j : Fin 7, i < j →
        ¬ ((n : ℤ) ^ 6 - (n : ℤ) ^ 5 + (n : ℤ) ^ 4 - (n : ℤ) ^ 3 + (n : ℤ) ^ 2 - (n : ℤ) + 1 ∣
          ((m : ℤ) + (-(n : ℤ)) ^ i.val) * ((m : ℤ) + (-(n : ℤ)) ^ j.val))) →
      ¬ (n ^ 7 + 1 ∣ m ^ 7 + 1)

def H2 : Prop :=
  ∀ n : ℕ, 525 < n → n ≤ 700 → ∀ m : ℕ, n < m → m < n ^ 2 →
      (∀ p e : ℕ, Nat.Prime p → p ^ e ∣ n ^ 7 + 1 →
        p ^ e ≤ n ^ 4 + m ∨
          (p ^ e + m ≤ n ^ 5 ∧ p ^ e ≤ m * n ^ 2 + 1)) →
      (∀ i j : Fin 7, i < j →
        ¬ ((n : ℤ) ^ 6 - (n : ℤ) ^ 5 + (n : ℤ) ^ 4 - (n : ℤ) ^ 3 + (n : ℤ) ^ 2 - (n : ℤ) + 1 ∣
          ((m : ℤ) + (-(n : ℤ)) ^ i.val) * ((m : ℤ) + (-(n : ℤ)) ^ j.val))) →
      ¬ (n ^ 7 + 1 ∣ m ^ 7 + 1)

theorem main : H1 → H2 → OMA.R_oeis_a066023_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 525
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a066023_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
