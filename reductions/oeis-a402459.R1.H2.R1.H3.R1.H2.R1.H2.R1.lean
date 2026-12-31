import OMAReductions.R_oeis_a402459_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at L = 1200.
-/

namespace OMA.R_oeis_a402459_R1_H2_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ L d e y : ℕ, 600 < L → L ≤ 1200 → 160 < L → L.Prime →
    (∀ p k : ℕ, p.Prime → 0 < k → (3 ^ L - 1) / 2 ≠ p ^ k) →
    (∀ p : ℕ, p.Prime → p ∣ ((3 ^ L - 1) / 2 : ℕ) →
      6 * (d * e) ≤ ((2 * L + 1) * p) ^ 2 → p = d ∨ p = e) →
    d * e = (3 ^ L - 1) / 2 → 4 * d < e → e < 6 * d → e = d + 2 * (L * y) →
    (Nat.digits 3 ((L * y) * (L * y))).length = L →
    2 ∈ Nat.digits 3 ((L * y) * (L * y))

def H2 : Prop :=
  ∀ L d e y : ℕ, 1200 < L → 160 < L → L.Prime →
    (∀ p k : ℕ, p.Prime → 0 < k → (3 ^ L - 1) / 2 ≠ p ^ k) →
    (∀ p : ℕ, p.Prime → p ∣ ((3 ^ L - 1) / 2 : ℕ) →
      6 * (d * e) ≤ ((2 * L + 1) * p) ^ 2 → p = d ∨ p = e) →
    d * e = (3 ^ L - 1) / 2 → 4 * d < e → e < 6 * d → e = d + 2 * (L * y) →
    (Nat.digits 3 ((L * y) * (L * y))).length = L →
    2 ∈ Nat.digits 3 ((L * y) * (L * y))

theorem main : H1 → H2 → OMA.R_oeis_a402459_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 L d e y hlo
  by_cases h : L ≤ 1200
  · exact h1 L d e y hlo h
  · exact h2 L d e y (Nat.lt_of_not_ge h)

end OMA.R_oeis_a402459_R1_H2_R1_H3_R1_H2_R1_H2_R1
