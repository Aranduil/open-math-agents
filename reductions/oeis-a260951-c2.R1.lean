import OMAStatements.S_oeis_a260951_c2
import Mathlib

/-!
# Reduction oeis-a260951-c2.R1

The claim is that for every `n > 2` some `k` makes `2 P_k - prime(n)` a positive prime, where
`P_k` is the `k`-th primorial. `H1` covers `n < 51`. It is proved below as `H1_holds`: the first
`50` primes are identified with `Nat.nth` through `Nat.count` (a kernel check), and for each `n`
an explicit `k ≤ 7` is checked, by the kernel, to give a positive prime. `H2` is the open tail
`n ≥ 51`.
-/

namespace OMA.R_oeis_a260951_c2_R1

open OMA.S_oeis_a260951_c2

/-- The values `n < 51`. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n < 51 → ∃ k : ℕ,
    Nat.nth Nat.Prime (n - 1) < 2 * S_oeis_a260951_c2.primorial k ∧
      (2 * S_oeis_a260951_c2.primorial k - Nat.nth Nat.Prime (n - 1)).Prime

/-- The values `n ≥ 51`. -/
def H2 : Prop := ∀ n : ℕ, 51 ≤ n → ∃ k : ℕ,
    Nat.nth Nat.Prime (n - 1) < 2 * S_oeis_a260951_c2.primorial k ∧
      (2 * S_oeis_a260951_c2.primorial k - Nat.nth Nat.Prime (n - 1)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260951_c2.main := by
  intro h1 h2 n hn
  by_cases hlt : n < 51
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

/-- `H1` from a list `Q` of the first `50` primes and a list `K` of witnesses. -/
lemma of_table (Q K : List ℕ)
    (hQ : ∀ i < 50, (2 ≤ Q.getD i 0 ∧ (Q.getD i 0).minFac = Q.getD i 0) ∧
      Nat.count (fun m => 2 ≤ m ∧ m.minFac = m) (Q.getD i 0) = i)
    (hW : ∀ n < 51, 2 < n → K.getD n 0 ≤ 50 ∧
      Q.getD (n - 1) 0 < 2 * ∏ i ∈ Finset.range (K.getD n 0), Q.getD i 0 ∧
      2 ≤ 2 * ∏ i ∈ Finset.range (K.getD n 0), Q.getD i 0 - Q.getD (n - 1) 0 ∧
      (2 * ∏ i ∈ Finset.range (K.getD n 0), Q.getD i 0 - Q.getD (n - 1) 0).minFac =
        2 * ∏ i ∈ Finset.range (K.getD n 0), Q.getD i 0 - Q.getD (n - 1) 0) : H1 := by
  intro n hn hlt
  obtain ⟨hk, hw1, hw2, hw3⟩ := hW n hlt hn
  have hp : Nat.nth Nat.Prime (n - 1) = Q.getD (n - 1) 0 :=
    nthP _ _ (hQ (n - 1) (by omega)).1 (hQ (n - 1) (by omega)).2
  have hprim : S_oeis_a260951_c2.primorial (K.getD n 0) = ∏ i ∈ Finset.range (K.getD n 0), Q.getD i 0 := by
    unfold S_oeis_a260951_c2.primorial
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    exact nthP _ _ (hQ i (by omega)).1 (hQ i (by omega)).2
  refine ⟨K.getD n 0, ?_, ?_⟩
  · rw [hp, hprim]
    exact hw1
  · rw [hp, hprim]
    exact Nat.prime_def_minFac.mpr ⟨hw2, hw3⟩

theorem H1_holds : H1 :=
  of_table
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
      89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
      181, 191, 193, 197, 199, 211, 223, 227, 229]
    [0, 0, 0, 2, 2, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 4, 4, 4, 4, 6, 4, 4, 5, 5, 4, 4, 4,
      4, 4, 6, 4, 4, 4, 4, 4, 4, 7, 5, 4, 4, 4, 4, 4, 5, 5, 4, 4, 4]
    (by decide +kernel) (by decide +kernel)

end OMA.R_oeis_a260951_c2_R1
