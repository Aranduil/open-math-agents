-- corrects: mo-379135
import Mathlib

/-!
# Quadratic residuosity and Jacobi-symbol compositeness test for all repunits `(B^N - 1) / (B - 1)`

The previous edition `mo-379135` only checked the base `B = 2` for `2 ≤ N ≤ 68` against a
hardcoded six-element list, omitting the general repunit theory for arbitrary bases `B ≥ 2`
and odd exponents `N ≥ 3`.

Here we formalize the general theorem for all bases `B ≥ 2` and odd integers `N ≥ 3`,
writing `repunit B N = ∑ j ∈ Finset.range N, B ^ j` (so `(B - 1) * repunit B N = B ^ N - 1`):
1. If `n = repunit B N` is prime, then `N` is prime and `N ∣ n - 1` (`n ≡ 1 (mod N)`).
2. If `n = repunit B N` is prime and `n ≡ 3 (mod 4)`:
   - When `N ≡ 1 (mod 4)`, `jacobiSym N n = 1`, `jacobiSym (-N) n = -1`, `IsSquare (N : ZMod n)`,
     and `¬ IsSquare (-(N : ZMod n))`.
   - When `N ≡ 3 (mod 4)`, `jacobiSym (-N) n = 1`, `jacobiSym N n = -1`,
     `IsSquare (-(N : ZMod n))`, and `¬ IsSquare (N : ZMod n)`.
3. General Jacobi-symbol compositeness test: for any `B ≥ 2` and odd `N ≥ 3` with
   `n = repunit B N ≡ 3 (mod 4)`, if either (`N ≡ 1 (mod 4)` and `jacobiSym (-N) n = 1`)
   or (`N ≡ 3 (mod 4)` and `jacobiSym N n = 1`), then `n` is composite (`¬ Nat.Prime n`).

Source: https://mathoverflow.net/questions/379135
-/

namespace OMA.S_mo_379135_c2

/-- The base-`B` repunit `(B^N - 1) / (B - 1) = ∑_{j=0}^{N-1} B^j`. -/
def repunit (B N : ℕ) : ℕ :=
  ∑ j ∈ Finset.range N, B ^ j

theorem main :
    (∀ B N : ℕ, 2 ≤ B → 3 ≤ N → Nat.Prime (repunit B N) →
      Nat.Prime N ∧ N ∣ repunit B N - 1) ∧
    (∀ B N : ℕ, 2 ≤ B → 3 ≤ N → N % 4 = 1 →
      Nat.Prime (repunit B N) → repunit B N % 4 = 3 →
      jacobiSym (N : ℤ) (repunit B N) = 1 ∧
      jacobiSym (-(N : ℤ)) (repunit B N) = -1 ∧
      IsSquare (N : ZMod (repunit B N)) ∧
      ¬ IsSquare (-(N : ZMod (repunit B N)))) ∧
    (∀ B N : ℕ, 2 ≤ B → 3 ≤ N → N % 4 = 3 →
      Nat.Prime (repunit B N) → repunit B N % 4 = 3 →
      jacobiSym (-(N : ℤ)) (repunit B N) = 1 ∧
      jacobiSym (N : ℤ) (repunit B N) = -1 ∧
      IsSquare (-(N : ZMod (repunit B N))) ∧
      ¬ IsSquare (N : ZMod (repunit B N))) ∧
    (∀ B N : ℕ, 2 ≤ B → 3 ≤ N → repunit B N % 4 = 3 →
      ((N % 4 = 1 ∧ jacobiSym (-(N : ℤ)) (repunit B N) = 1) ∨
       (N % 4 = 3 ∧ jacobiSym (N : ℤ) (repunit B N) = 1)) →
      ¬ Nat.Prime (repunit B N)) := by
  sorry

end OMA.S_mo_379135_c2
