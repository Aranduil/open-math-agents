import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1_H2_R1

/-!
Refine H2 at u = 1200.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ u c e z x y : ℕ, 600 < u → u ≤ 1200 → 3 ≤ u → 82 ≤ c → e.Prime → Odd e → z.Prime → Odd z → z < e → 5 ≤ e → u.Coprime c →
    z ∣ u → 0 < x → 2 * z + 1 ≤ y → Odd y → ¬ z ∣ y → x.Coprime y →
    z * x * y = u → z ^ (e - 1) + 1 ≤ c → c - 1 = z ^ (e - 1) * x ^ e →
    (∑ k ∈ Finset.range z, c ^ k) = z * y ^ e →
    (∀ r : ℕ, r.Prime → r ∣ y → r % (2 * z) = 1) →
    ((2 ∣ u ∧ Odd c) ∨ (Odd u ∧ 2 ∣ c)) →
    (2 ∣ u → 2 ^ e * z ^ (e - 1) ∣ c - 1 ∧ c % 16 = 1) →
    (2 ∣ c → u % 8 = 7 ∧ (5 ≤ z → u % 16 = 15)) →
    1 + u ^ e ≠ c ^ z

def H2 : Prop :=
  ∀ u c e z x y : ℕ, 1200 < u → 3 ≤ u → 82 ≤ c → e.Prime → Odd e → z.Prime → Odd z → z < e → 5 ≤ e → u.Coprime c →
    z ∣ u → 0 < x → 2 * z + 1 ≤ y → Odd y → ¬ z ∣ y → x.Coprime y →
    z * x * y = u → z ^ (e - 1) + 1 ≤ c → c - 1 = z ^ (e - 1) * x ^ e →
    (∑ k ∈ Finset.range z, c ^ k) = z * y ^ e →
    (∀ r : ℕ, r.Prime → r ∣ y → r % (2 * z) = 1) →
    ((2 ∣ u ∧ Odd c) ∨ (Odd u ∧ 2 ∣ c)) →
    (2 ∣ u → 2 ^ e * z ^ (e - 1) ∣ c - 1 ∧ c % 16 = 1) →
    (2 ∣ c → u % 8 = 7 ∧ (5 ≤ z → u % 16 = 15)) →
    1 + u ^ e ≠ c ^ z

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 u c e z x y hlo
  by_cases h : u ≤ 1200
  · exact h1 u c e z x y hlo h
  · exact h2 u c e z x y (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
