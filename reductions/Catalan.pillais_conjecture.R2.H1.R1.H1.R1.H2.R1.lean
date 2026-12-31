import OMAReductions.R_Catalan_pillais_conjecture_R2_H1_R1_H1_R1

/-!
Refine H2 at a = 300.
-/

namespace OMA.R_Catalan_pillais_conjecture_R2_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ a b c : ℕ, 150 < a → a ≤ 300 → a ≤ 300 → 0 < a → 0 < b → 0 < c → ∀ k : ℕ, ∃ B : ℕ,
    ∀ x y m n : ℕ, 1 < x → 1 < y → 1 < m → 1 < n → (m, n) ≠ (2, 2) →
      (m = k ∨ n = k) → a * x ^ n = b * y ^ m + c → x ^ n + y ^ m ≤ B

def H2 : Prop :=
  ∀ a b c : ℕ, 300 < a → a ≤ 300 → 0 < a → 0 < b → 0 < c → ∀ k : ℕ, ∃ B : ℕ,
    ∀ x y m n : ℕ, 1 < x → 1 < y → 1 < m → 1 < n → (m, n) ≠ (2, 2) →
      (m = k ∨ n = k) → a * x ^ n = b * y ^ m + c → x ^ n + y ^ m ≤ B

theorem main : H1 → H2 → OMA.R_Catalan_pillais_conjecture_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 a b c hlo
  by_cases h : a ≤ 300
  · exact h1 a b c hlo h
  · exact h2 a b c (Nat.lt_of_not_ge h)

end OMA.R_Catalan_pillais_conjecture_R2_H1_R1_H1_R1_H2_R1
