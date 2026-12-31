import OMAReductions.R_OeisA262781_conjecture_2_R2_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 27792.
-/

namespace OMA.R_OeisA262781_conjecture_2_R2_H2_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 13896 < n → n ≤ 27792 → (∃ p q : ℕ, p < q ∧
      (p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient)) ∧
      (q.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = q * (q - 1) + (x ^ 2 + z * z.totient))) →
    ∃ p q r : ℕ, p < q ∧ q < r ∧
      (p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient)) ∧
      (q.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = q * (q - 1) + (x ^ 2 + z * z.totient)) ∧
      (r.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = r * (r - 1) + (x ^ 2 + z * z.totient))

def H2 : Prop :=
  ∀ n : ℕ, 27792 < n → (∃ p q : ℕ, p < q ∧
      (p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient)) ∧
      (q.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = q * (q - 1) + (x ^ 2 + z * z.totient))) →
    ∃ p q r : ℕ, p < q ∧ q < r ∧
      (p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient)) ∧
      (q.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = q * (q - 1) + (x ^ 2 + z * z.totient)) ∧
      (r.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = r * (r - 1) + (x ^ 2 + z * z.totient))

theorem main : H1 → H2 → OMA.R_OeisA262781_conjecture_2_R2_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 27792
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA262781_conjecture_2_R2_H2_R1_H3_R1_H2_R1_H2_R1
