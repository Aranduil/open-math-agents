import OMAStatements.S_oeis_a219254

/-!
# Reduction oeis-a219254.R1

In `m = p + 4q` the prime `p` lies in the class of `m` modulo 4, so the odd `m` split into two
independent problems: `p ≡ 1 (mod 4)` primes for `m ≡ 1 (mod 4)`, and `p ≡ 3 (mod 4)` primes for `m ≡ 3 (mod 4)`.
-/

namespace OMA.R_oeis_a219254_R1

/-- Odd `m > 9`, `m ≠ 77`, `m ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ m : ℕ, 9 < m → m % 4 = 1 → m ≠ 77 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + 4 * q

/-- Odd `m > 9`, `m ≠ 77`, `m ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ m : ℕ, 9 < m → m % 4 = 3 → m ≠ 77 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + 4 * q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219254.main := by
  intro h1 h2 m hm ho h77
  obtain ⟨t, rfl⟩ := ho
  rcases (by omega : (2 * t + 1) % 4 = 1 ∨ (2 * t + 1) % 4 = 3) with h | h
  · exact h1 _ hm h h77
  · exact h2 _ hm h h77

end OMA.R_oeis_a219254_R1
