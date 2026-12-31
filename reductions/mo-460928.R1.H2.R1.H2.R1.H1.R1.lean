import OMAReductions.R_mo_460928_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at a = 450.
-/

namespace OMA.R_mo_460928_R1_H2_R1_H2_R1_H1_R1

open Classical OMA.S_mo_460928

def H1 : Prop :=
  ∀ a b c d : ℕ, 300 < a → a ≤ 450 → 1 ≤ a → a < c → c ≤ d → d < b → a + 32 ≤ b →
    a + b + 30 ≤ c + d → 30 ∣ (c + d - (a + b)) →
    Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
    Odd (a + b) → a ^ 5 + b ^ 5 ≠ c ^ 5 + d ^ 5

def H2 : Prop :=
  ∀ a b c d : ℕ, 450 < a → a ≤ 600 → 1 ≤ a → a < c → c ≤ d → d < b → a + 32 ≤ b →
    a + b + 30 ≤ c + d → 30 ∣ (c + d - (a + b)) →
    Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
    Odd (a + b) → a ^ 5 + b ^ 5 ≠ c ^ 5 + d ^ 5

theorem main : H1 → H2 → OMA.R_mo_460928_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 a b c d hlo hhi
  by_cases h : a ≤ 450
  · exact h1 a b c d hlo h
  · exact h2 a b c d (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_460928_R1_H2_R1_H2_R1_H1_R1
