import OMAReductions.R_oeis_a248008_R2_H3_R1

/-!
Refine H2 at n = 60.
-/

namespace OMA.R_oeis_a248008_R2_H3_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 30 < n → n ≤ 60 → (∀ D : ℕ, n < D → Nat.Coprime D n → ¬ D ∣ sigma 1 n) →
    (∀ l a c u V R : ℕ, l.Prime → ¬ l ∣ V → ¬ l ∣ R → Nat.Coprime V R →
      Nat.Coprime V (sigma 1 V) → ¬ l ∣ u → n = l ^ a * V * R →
      sigma 1 V + (l - 1) * n = l ^ c * u →
      Nat.Coprime (sigma 1 (l ^ (a + c))) V → ¬ n < sigma 1 (l ^ (a + c)) * sigma 1 V) →
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n)

def H2 : Prop :=
  ∀ n : ℕ, 60 < n → (∀ D : ℕ, n < D → Nat.Coprime D n → ¬ D ∣ sigma 1 n) →
    (∀ l a c u V R : ℕ, l.Prime → ¬ l ∣ V → ¬ l ∣ R → Nat.Coprime V R →
      Nat.Coprime V (sigma 1 V) → ¬ l ∣ u → n = l ^ a * V * R →
      sigma 1 V + (l - 1) * n = l ^ c * u →
      Nat.Coprime (sigma 1 (l ^ (a + c))) V → ¬ n < sigma 1 (l ^ (a + c)) * sigma 1 V) →
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n)

theorem main : H1 → H2 → OMA.R_oeis_a248008_R2_H3_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 60
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a248008_R2_H3_R1_H2_R1
