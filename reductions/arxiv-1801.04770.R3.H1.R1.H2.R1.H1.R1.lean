import OMAReductions.R_arxiv_1801_04770_R3_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at a = 450.
-/

namespace OMA.R_arxiv_1801_04770_R3_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a b n g r s d u q t : ℕ, 300 < a → a ≤ 450 → 2 < a → a < b → 6 < n →
    (∀ m : ℕ, m ∣ n → 6 < m → m = n) →
    g = (a.gcd b) ^ n → r.Coprime s → r < s →
    a ^ n = g * r ^ 2 → b ^ n = g * s ^ 2 →
    0 < d → 0 < u → 0 < q → 0 < t → a ^ n = d * u ^ 2 + 2 →
    (a ∣ b → a ^ 3 < b) → d * (a ^ n - 2) < s ^ 2 →
    (s < 2 * r ^ 2 ∨ a ^ n - 2 < s) → r ∣ s * u + q →
    s = d * q * u + t → 2 * s * t ≠ 2 * r ^ 2 + d * q ^ 2

def H2 : Prop :=
  ∀ a b n g r s d u q t : ℕ, 450 < a → a ≤ 600 → 2 < a → a < b → 6 < n →
    (∀ m : ℕ, m ∣ n → 6 < m → m = n) →
    g = (a.gcd b) ^ n → r.Coprime s → r < s →
    a ^ n = g * r ^ 2 → b ^ n = g * s ^ 2 →
    0 < d → 0 < u → 0 < q → 0 < t → a ^ n = d * u ^ 2 + 2 →
    (a ∣ b → a ^ 3 < b) → d * (a ^ n - 2) < s ^ 2 →
    (s < 2 * r ^ 2 ∨ a ^ n - 2 < s) → r ∣ s * u + q →
    s = d * q * u + t → 2 * s * t ≠ 2 * r ^ 2 + d * q ^ 2

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 a b n g r s d u q t hlo hhi
  by_cases h : a ≤ 450
  · exact h1 a b n g r s d u q t hlo h
  · exact h2 a b n g r s d u q t (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_1801_04770_R3_H1_R1_H2_R1_H1_R1
