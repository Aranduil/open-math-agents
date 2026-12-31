-- corrects: mo-98330
import Mathlib

/-!
# Minimum separating modulus for disjoint equal-size sets of positive integers

The previous edition `mo-98330` formalized only the single example `A = {2, 4, 11, 15}` and
`B = {6, 8, 13, 17}` with `k = 4`, omitting the general theory in `n`, `m`, and `k`.

Here we formalize the general results for all `n, m, k` and disjoint subsets `A, B ⊆ {1, ..., n}`
of size `m`:
1. Existence and linear upper bound: `modMS A n = modMS B n ↔ A = B` for `A, B ⊆ Icc 1 n`,
   so every pair of distinct subsets of `{1, ..., n}` is separated by some `k ≤ n`.
2. Translation invariance: equality of `modMS` is preserved under adding a constant shift.
3. General LCM divisibility and `(n - 1)^m` upper bound on `lcm(1, ..., k - 1)`: if
   `A, B ⊆ Icc 1 n` are disjoint with `|A| = |B| = m ≥ 1` and `modMS A i = modMS B i` for
   all `1 ≤ i < k`, then for every `a ∈ A`,
   `lcm(1, ..., k - 1) ∣ ∏ b ∈ B, |b - a|`, and consequently `lcm(1, ..., k - 1) ≤ (n - 1)^m`.
4. Exact `m = 1` characterization: `{a} mod i = {b} mod i` for all `1 ≤ i < k` iff
   `lcm(1, ..., k - 1) ∣ |a - b|`.
5. Sharp prime-power realization: for every prime `p` and `r ≥ 1`, letting `k = p ^ r` and
   `L = lcm(1, ..., k - 1)`, the disjoint singletons `{1}` and `{1 + L}` in `{1, ..., L + 1}`
   have least separating modulus exactly `k`.

Source: https://mathoverflow.net/questions/98330
-/

namespace OMA.S_mo_98330_c2

/-- The multiset `A mod k` obtained by reducing each element of `A` modulo `k`. -/
def modMS (A : Finset ℕ) (k : ℕ) : Multiset ℕ :=
  A.val.map (fun a => a % k)

/-- The least common multiple `lcm(1, 2, ..., t)`. -/
def lcmUpTo (t : ℕ) : ℕ :=
  (Finset.Icc 1 t).lcm id

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∀ A B : Finset ℕ,
      A ⊆ Finset.Icc 1 n → B ⊆ Finset.Icc 1 n →
      (modMS A n = modMS B n ↔ A = B)) ∧
    (∀ A B : Finset ℕ, ∀ c k : ℕ,
      modMS A k = modMS B k →
      modMS (A.image (· + c)) k = modMS (B.image (· + c)) k) ∧
    (∀ n m k : ℕ, 1 ≤ m → 1 ≤ k → ∀ A B : Finset ℕ,
      A ⊆ Finset.Icc 1 n → B ⊆ Finset.Icc 1 n →
      Disjoint A B → A.card = m → B.card = m →
      (∀ i : ℕ, 1 ≤ i → i < k → modMS A i = modMS B i) →
      (∀ a ∈ A, lcmUpTo (k - 1) ∣ ∏ b ∈ B, Int.natAbs ((b : ℤ) - (a : ℤ))) ∧
      lcmUpTo (k - 1) ≤ (n - 1) ^ m) ∧
    (∀ a b k : ℕ, 1 ≤ k →
      ((∀ i : ℕ, 1 ≤ i → i < k → modMS {a} i = modMS {b} i) ↔
        lcmUpTo (k - 1) ∣ Int.natAbs ((a : ℤ) - (b : ℤ)))) ∧
    (∀ p r : ℕ, Nat.Prime p → 1 ≤ r →
      let k := p ^ r
      let L := lcmUpTo (k - 1)
      Disjoint ({1} : Finset ℕ) {1 + L} ∧
      ({1} : Finset ℕ) ⊆ Finset.Icc 1 (1 + L) ∧
      ({1 + L} : Finset ℕ) ⊆ Finset.Icc 1 (1 + L) ∧
      IsLeast {i : ℕ | 1 ≤ i ∧ modMS {1} i ≠ modMS {1 + L} i} k) := by
  sorry

end OMA.S_mo_98330_c2
