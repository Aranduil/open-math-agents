import Mathlib
example (u : ℕ) (hu : 1 < u) : 0 < u ^ 2 ∧ 1 < u * u ^ 2 ∧
    4 * ((u ^ 2 : ℕ) : ℤ) ^ 5 = (u : ℤ) ^ 10 + 3 * ((u : ℤ) ^ 5) ^ 2 := by
  constructor
  · positivity
  constructor
  · nlinarith [Nat.one_le_pow 2 u (by omega : 0 < u)]
  · push_cast
    ring
