-- corrects: mo-447826
import Mathlib

/-!
# Four Ramanujan-type Legendrian sequences satisfy their recurrences for all n

Source: https://mathoverflow.net/questions/447826
Credit: @zarnab222-dev

Corrected edition of `mo-447826`, which checked the four three-term recurrences only for
`0 <= n < 40` by kernel evaluation. This edition states the same four recurrences for the
exact same integer sequences `alpha`, `beta`, `gamma`, `delta` for all natural numbers `n`.

At `n = 0`, the truncated natural subtraction `n - 1 = 0` is harmless because the trailing
term carries the factor `n`.

Not formalized: whether these sequences yield new formulas for `1 / pi` or why Cooper's
computer search missed them.
-/

namespace OMA.S_mo_447826_c2

/-- The sequence alpha_n of the source. -/
def alpha (n : ℕ) : ℤ :=
  (-1) ^ n * ((2 * n).choose n : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-432 : ℤ) ^ (n - j) * ((n.choose j * (3 * j).choose j * (6 * j).choose (3 * j) : ℕ) : ℤ)

/-- The sequence beta_n of the source. -/
def beta (n : ℕ) : ℤ :=
  (-1) ^ n * ((2 * n).choose n : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-64 : ℤ) ^ (n - j) * ((n.choose j * (2 * j).choose j * (4 * j).choose (2 * j) : ℕ) : ℤ)

/-- The sequence gamma_n of the source. -/
def gamma (n : ℕ) : ℤ :=
  (-1) ^ n * ((2 * n).choose n : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-27 : ℤ) ^ (n - j) * ((n.choose j * (2 * j).choose j * (3 * j).choose j : ℕ) : ℤ)

/-- The sequence delta_n of the source. -/
def delta (n : ℕ) : ℤ :=
  (-1) ^ n * ((2 * n).choose n : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-16 : ℤ) ^ (n - j) * ((n.choose j * (2 * j).choose j * (2 * j).choose j : ℕ) : ℤ)

theorem main : ∀ n : ℕ,
    (((n : ℤ) + 1) ^ 3 * alpha (n + 1) =
      (2 * n + 1) * (1728 * n ^ 2 + 1728 * n + 744) * alpha n - 864 ^ 2 * n * (4 * n ^ 2 - 1) * alpha (n - 1)) ∧
    (((n : ℤ) + 1) ^ 3 * beta (n + 1) =
      (2 * n + 1) * (256 * n ^ 2 + 256 * n + 104) * beta n - 128 ^ 2 * n * (4 * n ^ 2 - 1) * beta (n - 1)) ∧
    (((n : ℤ) + 1) ^ 3 * gamma (n + 1) =
      (2 * n + 1) * (108 * n ^ 2 + 108 * n + 42) * gamma n - 54 ^ 2 * n * (4 * n ^ 2 - 1) * gamma (n - 1)) ∧
    (((n : ℤ) + 1) ^ 3 * delta (n + 1) =
      (2 * n + 1) * (64 * n ^ 2 + 64 * n + 24) * delta n - 32 ^ 2 * n * (4 * n ^ 2 - 1) * delta (n - 1)) := by
  sorry

end OMA.S_mo_447826_c2
