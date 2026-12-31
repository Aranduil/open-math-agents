-- corrects: mo-224351
import Mathlib

/-!
# Simsun (André) numbers: general weighted factorial identity and sharp upper bounds on `A_p`

The previous edition `mo-224351` only verified the weighted sum identity for `1 ≤ p ≤ 12`
and omitted both the general identity for all `n` and the question's weighted sum `A_p` and
its bounds.

Here we formalize the general theory for all `n ≥ 1` and `p ≥ 1`:
1. General weighted factorial identity for all `n ≥ 1`:
   `∑ k ∈ Finset.range (n / 2 + 1), c n k * 2 ^ (n - k) = (n + 1)!`,
   and in particular `∑ k ∈ Finset.range (p + 1), c (2 * p) k * 2 ^ (2 * p - k) = (2 * p + 1)!`
   for all `p ≥ 1`.
2. Exact odd-double-factorial identity: `2 ^ m * m! * oddDoubleFact m = (2 * m)!`, where
   `oddDoubleFact m = ∏ j ∈ Finset.range m, (2 * j + 1) = (2m)! / (2^m m!)`.
3. Sharp upper bound on `A_p = ∑_{k=0}^p c (2p) k * (2p - 2k)! / (2^{p-k} (p-k)!)`:
   for every `p ≥ 1`, `4 ^ p * A_p ≤ 2 * oddDoubleFact p * (2 * p + 1)!`, which improves the
   OP's benchmark bound `2 ^ p * A_p ≤ p! * (2 * p + 1)!` by an exponential factor.
4. Recovery of the OP's benchmark upper bound and nontrivial lower bound for all `p ≥ 1`:
   `oddDoubleFact p ≤ A_p` and `2 ^ p * A_p ≤ p! * (2 * p + 1)!`.

Source: https://mathoverflow.net/questions/224351
-/

namespace OMA.S_mo_224351_c2

/-- The Simsun (André) recurrence `c n k` from the question. -/
def c : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 =>
      if (n + 1) / 2 < k + 1 then 0
      else (k + 2) * c n (k + 1) + (n + 1 - 2 * (k + 1) + 1) * c n k

/-- The odd double factorial `(2m - 1)!! = ∏_{j=0}^{m-1} (2j + 1) = (2m)! / (2^m m!)`. -/
def oddDoubleFact (m : ℕ) : ℕ :=
  ∏ j ∈ Finset.range m, (2 * j + 1)

/-- The weighted Simsun sum `A_p = ∑_{k=0}^p c_{2p, k} * (2(p - k) - 1)!!`. -/
def weightedSum (p : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (p + 1), c (2 * p) k * oddDoubleFact (p - k)

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range (n / 2 + 1), c n k * 2 ^ (n - k) = (n + 1).factorial) ∧
    (∀ m : ℕ, 2 ^ m * m.factorial * oddDoubleFact m = (2 * m).factorial) ∧
    (∀ p : ℕ, 1 ≤ p →
      4 ^ p * weightedSum p ≤ 2 * oddDoubleFact p * (2 * p + 1).factorial) ∧
    (∀ p : ℕ, 1 ≤ p →
      oddDoubleFact p ≤ weightedSum p ∧
      2 ^ p * weightedSum p ≤ p.factorial * (2 * p + 1).factorial) := by
  sorry

end OMA.S_mo_224351_c2
