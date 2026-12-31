import OMAReductions.R_OeisA113609_conjecture_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at x = 75.
-/

namespace OMA.R_OeisA113609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ x y r : ℕ, x ≤ 75 → IsPrimePow x → 2 ≤ y → r.Prime → r % 2 = 1 →
    x % 8 = 7 → y % 2 = 1 → Nat.Coprime x y →
    1000000 ≤ x ^ r → x ^ r + 2 = y ^ 2 → IsPrimePow y

def H2 : Prop :=
  ∀ x y r : ℕ, 75 < x → x ≤ 150 → IsPrimePow x → 2 ≤ y → r.Prime → r % 2 = 1 →
    x % 8 = 7 → y % 2 = 1 → Nat.Coprime x y →
    1000000 ≤ x ^ r → x ^ r + 2 = y ^ 2 → IsPrimePow y

theorem main : H1 → H2 → OMA.R_OeisA113609_conjecture_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 x y r hhi
  by_cases h : x ≤ 75
  · exact h1 x y r h
  · exact h2 x y r (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA113609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1
