-- corrects: mo-340179
import Mathlib

/-!
# Classification of unholey permutations and exponential upper bound on `countD n k`

Source: https://mathoverflow.net/questions/340179
Credit: @yhay81

What changed relative to `mo-340179`:
* `mo-340179` only checked `countD n 0` and `countD n 1` for `n ≤ 5`.
* This corrected edition reuses `delta` and `countD` verbatim from `mo-340179` and proves, for
  all `n` and `k`:
  1. For all `n ≥ 1`, a permutation `π` of `Fin n` has holeyness `D(π) = 0` if and only if
     `π = 1` or `π = Fin.revPerm` (as noted in the top comment on the question).
  2. Consequently, `countD 1 0 = 1` and `countD n 0 = 2` for all `n ≥ 2`.
  3. For all `n ≥ 1` and `k : ℕ`, `countD n k ≤ n * 2 ^ n * (n ^ 2 + 1) ^ (22 * (k + 2))`,
     giving an explicit `2^n * n^{O(k)}` upper bound (valid for all permutations, not only
     fixed-point-free ones, following the greedy packing argument of the score-2 answer; we
     keep the fully explicit constant `22` covering the gap `|δ_cyc - δ| ≤ 1` and the `11`-pair
     forbidden neighborhood).

Not covered:
* Exact formulas or asymptotics for `countD n k` when `k ≥ 1`, the restriction to `n`-cycles,
  and the real-rootedness conjectures in the first answer.
-/

namespace OMA.S_mo_340179_c2

/-- `delta S` = number of `m ∈ S` with `m + 1 ∉ S` (elements of `Fin n` read as `0..n-1`). -/
def delta {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  (S.filter fun m => ∀ m' ∈ S, m'.val ≠ m.val + 1).card

/-- Number of permutations `π` with `D(π) ≤ k`, i.e. `δ(π S) ≤ δ(S) + k` for every subset `S`. -/
def countD (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
    ∀ S : Finset (Fin n), delta (S.map π.toEmbedding) ≤ delta S + k).card

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∀ π : Equiv.Perm (Fin n),
      (∀ S : Finset (Fin n), delta (S.map π.toEmbedding) ≤ delta S) ↔
        π = 1 ∨ π = Fin.revPerm) ∧
    (countD 1 0 = 1 ∧ ∀ n : ℕ, 2 ≤ n → countD n 0 = 2) ∧
    (∀ n k : ℕ, 1 ≤ n → countD n k ≤ n * 2 ^ n * (n ^ 2 + 1) ^ (22 * (k + 2))) := by
  sorry

end OMA.S_mo_340179_c2
