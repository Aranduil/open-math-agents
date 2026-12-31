import OMAReductions.R_oeis_a000720_R1_H1_R1_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at x = 450.
-/

namespace OMA.R_oeis_a000720_R1_H1_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ x y : ℕ, 300 < x → x ≤ 450 → 424 ≤ x → x + 1 < y → y ≤ x ^ 2 → 180000 < x + y →
    x % 2 = 0 → y % 2 = 1 → ¬ Nat.Prime (x + 1) → Nat.Prime y → Nat.Prime (x + y) →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

def H2 : Prop :=
  ∀ x y : ℕ, 450 < x → x ≤ 600 → 424 ≤ x → x + 1 < y → y ≤ x ^ 2 → 180000 < x + y →
    x % 2 = 0 → y % 2 = 1 → ¬ Nat.Prime (x + 1) → Nat.Prime y → Nat.Prime (x + y) →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

theorem main : H1 → H2 → OMA.R_oeis_a000720_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 x y hlo hhi
  by_cases h : x ≤ 450
  · exact h1 x y hlo h
  · exact h2 x y (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a000720_R1_H1_R1_H3_R1_H2_R1_H1_R1
