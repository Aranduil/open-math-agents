import OMAReductions.R_oeis_a219842_R1_H1_R2

/-!
Split tail 1 < n at n = 301.
-/

namespace OMA.R_oeis_a219842_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → 1000000 < n → n ≤ 100000000 →
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → 1000000 < n → n ≤ 100000000 →
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a219842_R1_H1_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a219842_R1_H1_R2_H2_R1
