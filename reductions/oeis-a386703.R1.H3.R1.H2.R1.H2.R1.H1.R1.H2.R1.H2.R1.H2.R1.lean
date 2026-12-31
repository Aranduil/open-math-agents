import OMAReductions.R_oeis_a386703_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 40768.
-/

namespace OMA.R_oeis_a386703_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a386703

def H1 : Prop :=
  ∀ n : ℕ, 20384 < n → n ≤ 40768 → 8 ∣ q n → (p n).Coprime (q n) →
    p n ≡ 1 [MOD 2 ^ (q n).factorization 2] →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ¬ ℓ ^ 2 ∣ q n) →
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ∣ q n ∧ ¬ (p n ≡ 1 [MOD ℓ])

def H2 : Prop :=
  ∀ n : ℕ, 40768 < n → 8 ∣ q n → (p n).Coprime (q n) →
    p n ≡ 1 [MOD 2 ^ (q n).factorization 2] →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ¬ ℓ ^ 2 ∣ q n) →
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ∣ q n ∧ ¬ (p n ≡ 1 [MOD ℓ])

theorem main : H1 → H2 → OMA.R_oeis_a386703_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 40768
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a386703_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
