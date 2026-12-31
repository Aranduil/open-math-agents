import OMAReductions.R_oeis_a386703_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (614, 1228] at n = 921.
-/

namespace OMA.R_oeis_a386703_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a386703

def H1 : Prop :=
  ∀ n : ℕ, 614 < n → n ≤ 921 → q n % 4 = 2 → Even (p n) →
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ (p n).factorization ℓ < (q n).factorization ℓ

def H2 : Prop :=
  ∀ n : ℕ, 921 < n → n ≤ 1228 → q n % 4 = 2 → Even (p n) →
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ (p n).factorization ℓ < (q n).factorization ℓ

theorem main : H1 → H2 → OMA.R_oeis_a386703_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 921
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a386703_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
