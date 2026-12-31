import OMAReductions.R_OeisA113609_conjecture_R1_H2_R1_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at x = 450.
-/

namespace OMA.R_OeisA113609_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ x y r s : ℕ, 300 < x → x ≤ 450 → IsPrimePow x → 2 ≤ y → r.Prime → s.Prime → r ≠ s →
    r % 2 = 1 → s % 2 = 1 → x % 2 = 1 → y % 2 = 1 →
    y % 8 = (x + 2) % 8 → Nat.Coprime x y →
    1000000 ≤ x ^ r → x ^ r + 2 = y ^ s → IsPrimePow y

def H2 : Prop :=
  ∀ x y r s : ℕ, 450 < x → x ≤ 600 → IsPrimePow x → 2 ≤ y → r.Prime → s.Prime → r ≠ s →
    r % 2 = 1 → s % 2 = 1 → x % 2 = 1 → y % 2 = 1 →
    y % 8 = (x + 2) % 8 → Nat.Coprime x y →
    1000000 ≤ x ^ r → x ^ r + 2 = y ^ s → IsPrimePow y

theorem main : H1 → H2 → OMA.R_OeisA113609_conjecture_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 x y r s hlo hhi
  by_cases h : x ≤ 450
  · exact h1 x y r s hlo h
  · exact h2 x y r s (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA113609_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1
