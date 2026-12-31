import OMAReductions.R_oeis_a402459_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at L = 1200.
-/

namespace OMA.R_oeis_a402459_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ L d e x : ℕ, 600 < L → L ≤ 1200 → 160 < L → ¬ L.Prime →
    (∀ m : ℕ, L = 2 * m → ¬ Nat.Prime ((3 ^ m - 1) / 2) ∧
      ¬ Nat.Prime ((3 ^ m + 1) / 2)) →
    d * e = (3 ^ L - 1) / 2 → 4 * d < e → e < 6 * d → e = d + 2 * x →
    (Nat.digits 3 (x * x)).length = L → 2 ∈ Nat.digits 3 (x * x)

def H2 : Prop :=
  ∀ L d e x : ℕ, 1200 < L → 160 < L → ¬ L.Prime →
    (∀ m : ℕ, L = 2 * m → ¬ Nat.Prime ((3 ^ m - 1) / 2) ∧
      ¬ Nat.Prime ((3 ^ m + 1) / 2)) →
    d * e = (3 ^ L - 1) / 2 → 4 * d < e → e < 6 * d → e = d + 2 * x →
    (Nat.digits 3 (x * x)).length = L → 2 ∈ Nat.digits 3 (x * x)

theorem main : H1 → H2 → OMA.R_oeis_a402459_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 L d e x hlo
  by_cases h : L ≤ 1200
  · exact h1 L d e x hlo h
  · exact h2 L d e x (Nat.lt_of_not_ge h)

end OMA.R_oeis_a402459_R1_H2_R1_H2_R1_H2_R1_H2_R1
