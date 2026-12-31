import OMAReductions.R_mo_331984_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_mo_331984_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime →
    (¬ ∃ a b i j : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧
      2 * p - 1 = a ^ i * b ^ j * (a + b - 1)) →
    (¬ ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ 2 * p - 1 = q ^ e) →
    ∃ x : ℕ, x = (2 * p - 1) + x.totient

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p.Prime →
    (¬ ∃ a b i j : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧
      2 * p - 1 = a ^ i * b ^ j * (a + b - 1)) →
    (¬ ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ 2 * p - 1 = q ^ e) →
    ∃ x : ℕ, x = (2 * p - 1) + x.totient

theorem main : H1 → H2 → OMA.R_mo_331984_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_mo_331984_R1_H2_R1_H2_R1_H2_R1
