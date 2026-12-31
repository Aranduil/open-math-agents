import OMAStatements.S_oeis_a248597

/-!
# Reduction oeis-a248597.R1

For `p·r + 2n = q` with `p, r, q > 3`, `p·r ≡ ±1 (mod 3)` and `q ≢ 0 (mod 3)`: when `3 ∣ n` any admissible
product works modulo 3, while for `3 ∤ n` the product `p·r` is forced into one class modulo 3. So:

* `H1`: `3 ∣ n`;
* `H2`: `3 ∤ n`.
-/

namespace OMA.R_oeis_a248597_R1

/-- `3 ∣ n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 3 ∣ n →
    ∃ p r q : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ Nat.Prime q ∧ p * r + 2 * n = q

/-- `3 ∤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ¬ 3 ∣ n →
    ∃ p r q : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ Nat.Prime q ∧ p * r + 2 * n = q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248597.main := by
  intro h1 h2 n hn
  by_cases h : 3 ∣ n
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a248597_R1
