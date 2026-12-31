import OMAReductions.R_oeis_a327943_R1_H2_R1_H1_R1

/-!
Bisect H1 band [3, 303] at k = 153.
-/

namespace OMA.R_oeis_a327943_R1_H2_R1_H1_R1_H1_R1

open Nat

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 153 → k % 3 = 2 → ∀ B : ℕ,
    ∃ c r q : ℕ, 0 < c ∧ 0 < r ∧ q ∈ r.primeFactors ∧ B < q ∧
      Nat.Coprime r (6 * k * (k - 1) * (k ^ 2 - k + 1)) ∧
      ((∃ a : ℕ, 1 ≤ a ∧ c = 3 ^ a ∧ c ∣ k - 2) ∨
        (c ∣ k ^ 2 - k + 1 ∧ ¬ 3 ∣ c ∧ (c ≠ 1 → r % 6 = 5))) ∧
      ∀ p ∈ r.primeFactors,
        (k : ZMod p) ^ ((c * (r / p ^ r.factorization p)) % orderOf (k : ZMod p)) =
          1 - (k : ZMod p) ∧
        (k - 1) ^ (p - 1) ≡ 1 [MOD p ^ r.factorization p]

def H2 : Prop :=
  ∀ k : ℕ, 153 < k → k ≤ 303 → k % 3 = 2 → ∀ B : ℕ,
    ∃ c r q : ℕ, 0 < c ∧ 0 < r ∧ q ∈ r.primeFactors ∧ B < q ∧
      Nat.Coprime r (6 * k * (k - 1) * (k ^ 2 - k + 1)) ∧
      ((∃ a : ℕ, 1 ≤ a ∧ c = 3 ^ a ∧ c ∣ k - 2) ∨
        (c ∣ k ^ 2 - k + 1 ∧ ¬ 3 ∣ c ∧ (c ≠ 1 → r % 6 = 5))) ∧
      ∀ p ∈ r.primeFactors,
        (k : ZMod p) ^ ((c * (r / p ^ r.factorization p)) % orderOf (k : ZMod p)) =
          1 - (k : ZMod p) ∧
        (k - 1) ^ (p - 1) ≡ 1 [MOD p ^ r.factorization p]

theorem main : H1 → H2 → OMA.R_oeis_a327943_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 153
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a327943_R1_H2_R1_H1_R1_H1_R1
