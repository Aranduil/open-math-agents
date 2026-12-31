-- corrects: mo-59192
import Mathlib

/-!
# Partitions with no even part repeated, modulo 4 (all n)

Source: https://mathoverflow.net/questions/59192
Credit: @yhay81 (correcting `mo-59192`, originally formalized by @Genbox).

`A001935(n)` is the number of partitions of `n` in which no even part is repeated
(defined below by the usual recursion on the largest allowed part size). The question
recalls (with a proof by Zaimi) the congruence `σ(8n+1) ≡ A001935(n) (mod 4)`, and observes
numerically (up to `10^7`) that `A001935(9n+4) ≡ 0` and `A001935(9n+7) ≡ 0 (mod 4)`.

What changed relative to `mo-59192`:
- The parent edition checked `σ(8n+1) ≡ A001935(n) (mod 4)` only for `n < 20`, and
  `A001935(9n+4) ≡ A001935(9n+7) ≡ 0 (mod 4)` only for `n < 3`.
- This corrected edition removes both finite cutoffs and states all three congruences for
  every natural number `n`.

Conventions:
- `pc` and `a001935` are kept verbatim from `mo-59192`.

Not covered: the algorithmic question of whether `A001935(n) mod 4` (equivalently
`σ(8n+1) mod 4`) is computable in time polynomial in `log n`.
-/

namespace OMA.S_mo_59192_c2

/-- `pc k n`: the number of partitions of `n` into parts of size at most `k` in which no even part
is repeated. Recursion on the largest allowed part size `k + 1`: choose its multiplicity `j`
(at most `1` when `k + 1` is even), the rest of the partition uses parts of size at most `k`. -/
def pc : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n =>
    ∑ j ∈ Finset.range (n / (k + 1) + 1),
      if (k + 1) % 2 = 0 ∧ 2 ≤ j then 0 else pc k (n - j * (k + 1))

/-- `A001935(n)`: the number of partitions of `n` in which no even part is repeated. -/
def a001935 (n : ℕ) : ℕ := pc n n

/-- All-`n` congruences for A001935 modulo 4: Zaimi's identity `σ(8n+1) ≡ A001935(n) (mod 4)`
and the vanishing `A001935(9n+4) ≡ A001935(9n+7) ≡ 0 (mod 4)`. -/
theorem main :
    (∀ n : ℕ,
        (((ArithmeticFunction.sigma 1 (8 * n + 1) : ℕ) : ZMod 4) = (a001935 n : ZMod 4))) ∧
    (∀ n : ℕ, (a001935 (9 * n + 4) : ZMod 4) = 0 ∧ (a001935 (9 * n + 7) : ZMod 4) = 0) := by
  sorry

end OMA.S_mo_59192_c2
