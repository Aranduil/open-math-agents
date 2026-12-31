import OMAReductions.R_Catalan_pillais_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at c = 450.
-/

namespace OMA.R_Catalan_pillais_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ c : ℕ, 300 < c → c ≤ 450 → ∃ B : ℕ, ∀ x y m n : ℕ,
    2 ≤ x → 2 ≤ y →
    ((m = 4 ∧ n.Prime ∧ Odd n) ∨ (n = 4 ∧ m.Prime ∧ Odd m) ∨
      (m.Prime ∧ n.Prime ∧ Odd m ∧ Odd n ∧ m ≠ n)) →
    ¬ x ^ n ∣ y ^ m → ¬ y ^ m ∣ x ^ n → x ^ n = y ^ m + c → y ^ m ≤ B

def H2 : Prop :=
  ∀ c : ℕ, 450 < c → c ≤ 600 → ∃ B : ℕ, ∀ x y m n : ℕ,
    2 ≤ x → 2 ≤ y →
    ((m = 4 ∧ n.Prime ∧ Odd n) ∨ (n = 4 ∧ m.Prime ∧ Odd m) ∨
      (m.Prime ∧ n.Prime ∧ Odd m ∧ Odd n ∧ m ≠ n)) →
    ¬ x ^ n ∣ y ^ m → ¬ y ^ m ∣ x ^ n → x ^ n = y ^ m + c → y ^ m ≤ B

theorem main : H1 → H2 → OMA.R_Catalan_pillais_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 c hlo hhi
  by_cases h : c ≤ 450
  · exact h1 c hlo h
  · exact h2 c (Nat.lt_of_not_ge h) hhi

end OMA.R_Catalan_pillais_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
