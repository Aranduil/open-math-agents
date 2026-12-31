import OMAReductions.R_oeis_a399669_R2_H2_R1_H2_R1

/-!
Refine H2 at n = 1620.
-/

namespace OMA.R_oeis_a399669_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 810 < n → n ≤ 1620 → 3 ∣ n → n ≠ 165 → ¬ (2 * n - 1).Prime →
    ∃ l p q : ℕ, l.Prime ∧ ¬ l ∣ 2 * n ∧
      (∀ r : ℕ, r.Prime → r < l → r ∣ 2 * n) ∧
      p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 ∧ l + 2 < q ∧ l ∣ q - 2

def H2 : Prop :=
  ∀ n : ℕ, 1620 < n → 3 ∣ n → n ≠ 165 → ¬ (2 * n - 1).Prime →
    ∃ l p q : ℕ, l.Prime ∧ ¬ l ∣ 2 * n ∧
      (∀ r : ℕ, r.Prime → r < l → r ∣ 2 * n) ∧
      p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 ∧ l + 2 < q ∧ l ∣ q - 2

theorem main : H1 → H2 → OMA.R_oeis_a399669_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1620
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a399669_R2_H2_R1_H2_R1_H2_R1
