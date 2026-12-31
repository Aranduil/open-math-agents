import OMAReductions.R_oeis_a386703_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1228.
-/

namespace OMA.R_oeis_a386703_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a386703

def H1 : Prop :=
  ∀ n : ℕ, 614 < n → n ≤ 1228 → 4 ∣ q n → (q n).factorization 2 ≤ (p n).factorization 2 →
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ (p n).factorization ℓ < (q n).factorization ℓ

def H2 : Prop :=
  ∀ n : ℕ, 1228 < n → 4 ∣ q n → (q n).factorization 2 ≤ (p n).factorization 2 →
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ (p n).factorization ℓ < (q n).factorization ℓ

theorem main : H1 → H2 → OMA.R_oeis_a386703_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1228
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a386703_R1_H2_R1_H2_R1_H2_R1_H2_R1
