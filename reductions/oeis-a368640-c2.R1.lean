import OMAStatements.S_oeis_a368640_c2
import Mathlib

/-!
# Reduction oeis-a368640-c2.R1

The claim is that every even gap `2n` occurs between consecutive primes outside any run of three
primes with equal gaps. `H1` covers `n < 10`. It is proved below as `H1_holds`: for each such `n`
an explicit index `k` is given, the five primes around it are identified with `Nat.nth` through
`Nat.count` (a kernel check), and the gap conditions are checked numerically. `H2` is the open
tail `n ≥ 10`.
-/

namespace OMA.R_oeis_a368640_c2_R1

open OMA.S_oeis_a368640_c2

/-- The values `n < 10`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n < 10 → ∃ k : ℕ, gap k = 2 * n ∧ gap (k + 1) ≠ gap k ∧
    (k = 0 ∨ gap (k - 1) ≠ gap k) ∧ (k < 2 ∨ gap (k - 1) ≠ gap (k - 2))

/-- The values `n ≥ 10`. -/
def H2 : Prop := ∀ n : ℕ, 10 ≤ n → ∃ k : ℕ, gap k = 2 * n ∧ gap (k + 1) ≠ gap k ∧
    (k = 0 ∨ gap (k - 1) ≠ gap k) ∧ (k < 2 ∨ gap (k - 1) ≠ gap (k - 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a368640_c2.main := by
  intro h1 h2 n hn
  by_cases hlt : n < 10
  · exact h1 n hn hlt
  · exact h2 n (by omega)

/-- The `k`-th prime through its prime count. -/
lemma nthP (k p : ℕ) (hp : 2 ≤ p ∧ p.minFac = p)
    (hc : Nat.count (fun m => 2 ≤ m ∧ m.minFac = m) p = k) : Nat.nth Nat.Prime k = p := by
  have e : Nat.count Nat.Prime p = Nat.count (fun m => 2 ≤ m ∧ m.minFac = m) p := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    ext m
    simp only [Finset.mem_filter, Nat.prime_def_minFac]
  rw [← hc, ← e]
  exact Nat.nth_count (Nat.prime_def_minFac.mpr hp)

/-- A witness `k = j + 2` from the five primes `p_j, ..., p_(j+4)`. -/
lemma wit (n j a b c d e : ℕ) (ha : Nat.nth Nat.Prime j = a) (hb : Nat.nth Nat.Prime (j + 1) = b)
    (hc : Nat.nth Nat.Prime (j + 2) = c) (hd : Nat.nth Nat.Prime (j + 3) = d)
    (he : Nat.nth Nat.Prime (j + 4) = e) (h1 : d - c = 2 * n) (h2 : e - d ≠ d - c)
    (h3 : c - b ≠ d - c) (h4 : c - b ≠ b - a) :
    ∃ k : ℕ, gap k = 2 * n ∧ gap (k + 1) ≠ gap k ∧
      (k = 0 ∨ gap (k - 1) ≠ gap k) ∧ (k < 2 ∨ gap (k - 1) ≠ gap (k - 2)) := by
  refine ⟨j + 2, ?_, ?_, Or.inr ?_, Or.inr ?_⟩ <;>
    simp only [gap, show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega,
      show j + 1 + 1 = j + 2 by omega, show j + 2 + 1 = j + 3 by omega,
      show j + 2 + 1 + 1 = j + 4 by omega, ha, hb, hc, hd, he] <;>
    assumption

theorem H1_holds : H1 := by
  intro n hn hlt
  interval_cases n
  · exact wit 1 2 5 7 11 13 17 (nthP _ _ (by decide +kernel) (by decide +kernel))
      (nthP _ _ (by decide +kernel) (by decide +kernel)) (nthP _ _ (by decide +kernel) (by decide +kernel))
      (nthP _ _ (by decide +kernel) (by decide +kernel)) (nthP _ _ (by decide +kernel) (by decide +kernel))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit 2 3 7 11 13 17 19 (nthP _ _ (by decide +kernel) (by decide +kernel))
      (nthP _ _ (by decide +kernel) (by decide +kernel)) (nthP _ _ (by decide +kernel) (by decide +kernel))
      (nthP _ _ (by decide +kernel) (by decide +kernel)) (nthP _ _ (by decide +kernel) (by decide +kernel))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit 3 6 17 19 23 29 31 (nthP _ _ (by decide +kernel) (by decide +kernel))
      (nthP _ _ (by decide +kernel) (by decide +kernel)) (nthP _ _ (by decide +kernel) (by decide +kernel))
      (nthP _ _ (by decide +kernel) (by decide +kernel)) (nthP _ _ (by decide +kernel) (by decide +kernel))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit 4 21 79 83 89 97 101 (nthP _ _ (by decide +kernel) (by decide +kernel))
      (nthP _ _ (by decide +kernel) (by decide +kernel)) (nthP _ _ (by decide +kernel) (by decide +kernel))
      (nthP _ _ (by decide +kernel) (by decide +kernel)) (nthP _ _ (by decide +kernel) (by decide +kernel))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit 5 31 131 137 139 149 151 (nthP _ _ (by decide +kernel) (by decide +kernel))
      (nthP _ _ (by decide +kernel) (by decide +kernel)) (nthP _ _ (by decide +kernel) (by decide +kernel))
      (nthP _ _ (by decide +kernel) (by decide +kernel)) (nthP _ _ (by decide +kernel) (by decide +kernel))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit 6 88 461 463 467 479 487 (nthP _ _ (by decide +kernel) (by decide +kernel))
      (nthP _ _ (by decide +kernel) (by decide +kernel)) (nthP _ _ (by decide +kernel) (by decide +kernel))
      (nthP _ _ (by decide +kernel) (by decide +kernel)) (nthP _ _ (by decide +kernel) (by decide +kernel))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit 7 27 107 109 113 127 131 (nthP _ _ (by decide +kernel) (by decide +kernel))
      (nthP _ _ (by decide +kernel) (by decide +kernel)) (nthP _ _ (by decide +kernel) (by decide +kernel))
      (nthP _ _ (by decide +kernel) (by decide +kernel)) (nthP _ _ (by decide +kernel) (by decide +kernel))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit 8 279 1811 1823 1831 1847 1861 (nthP _ _ (by decide +kernel) (by decide +kernel))
      (nthP _ _ (by decide +kernel) (by decide +kernel)) (nthP _ _ (by decide +kernel) (by decide +kernel))
      (nthP _ _ (by decide +kernel) (by decide +kernel)) (nthP _ _ (by decide +kernel) (by decide +kernel))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit 9 96 509 521 523 541 547 (nthP _ _ (by decide +kernel) (by decide +kernel))
      (nthP _ _ (by decide +kernel) (by decide +kernel)) (nthP _ _ (by decide +kernel) (by decide +kernel))
      (nthP _ _ (by decide +kernel) (by decide +kernel)) (nthP _ _ (by decide +kernel) (by decide +kernel))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
end OMA.R_oeis_a368640_c2_R1
