import OMAReductions.R_oeis_a088703_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at a = 450.
-/

namespace OMA.R_oeis_a088703_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a b c d : ℕ, 300 < a → a ≤ 450 → 0 < a → a < c → c ≤ d → d < b →
    Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
    ¬ (5 ∣ a + b) → (a + b) % 5 = (c + d) % 5 →
    a ^ 5 + b ^ 5 ≠ c ^ 5 + d ^ 5

def H2 : Prop :=
  ∀ a b c d : ℕ, 450 < a → a ≤ 600 → 0 < a → a < c → c ≤ d → d < b →
    Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
    ¬ (5 ∣ a + b) → (a + b) % 5 = (c + d) % 5 →
    a ^ 5 + b ^ 5 ≠ c ^ 5 + d ^ 5

theorem main : H1 → H2 → OMA.R_oeis_a088703_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 a b c d hlo hhi
  by_cases h : a ≤ 450
  · exact h1 a b c d hlo h
  · exact h2 a b c d (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a088703_R1_H2_R1_H2_R1_H1_R1
