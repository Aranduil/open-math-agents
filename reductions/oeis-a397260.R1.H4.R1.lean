import OMAReductions.R_oeis_a397260_R1

-- Reduction oeis-a397260.R1.H4.R1 of step oeis-a397260.R1.H4
-- Credit: @thematty85-bit

/-!
# Reduction of H4: `10^k − 2` is a record for every `k > 4`

**Proved here (lower bound).** `10^k − 2 = 2·q` with `q = 5·10^(k−1) − 1 = 49…9`. Its divisors include
`1, 2, q, 2q`, whose digit products are `1, 2, 4·9^(k−1), 8·9^(k−1)`. So
`A(10^k − 2) ≥ 12·9^(k−1) + 3` (`A_top_ge`).

**Left open (upper bound).** It then suffices that every smaller `m` has `A m ≤ 12·9^(k−1) + 2`. We split
this by the number of digits of `m`:

* `H1`: `m` has fewer than `k` digits. There is a lot of slack here (the bound is about nine times the
  record one digit lower), so a cruder estimate should do.
* `H2`: `m` has exactly `k` digits. This is the tight case: an exhaustive sieve shows the maximum over
  `m < 10^k − 2` is attained at `m = 10^k − 4`, at 91.5%, 89.1%, 87.9% of the bound for `k = 5, 6, 7`.
  (For `k = 4` the bound fails, `A 9996 = 9119 > 8750`, which is why H4 has `4 < k`.)
-/

namespace OMA.R_oeis_a397260_R1_H4_R1

open OMA.S_oeis_a397260

/-- Every `m` with fewer than `k` digits scores at most `12·9^(k−1) + 2`. -/
def H1 : Prop := ∀ k : ℕ, 4 < k → ∀ m : ℕ, 0 < m → m < 10 ^ (k - 1) → A m ≤ 12 * 9 ^ (k - 1) + 2

/-- Every `k`-digit `m` below `10^k − 2` scores at most `12·9^(k−1) + 2` (the tight case). -/
def H2 : Prop := ∀ k : ℕ, 4 < k → ∀ m : ℕ, 10 ^ (k - 1) ≤ m → m < 10 ^ k - 2 → A m ≤ 12 * 9 ^ (k - 1) + 2

lemma digits_nines (j : ℕ) : Nat.digits 10 (10 ^ j - 1) = List.replicate j 9 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : 10 ^ (j + 1) - 1 = 9 + 10 * (10 ^ j - 1) := by
      have := Nat.one_le_pow j 10 (by norm_num)
      rw [pow_succ]; omega
    rw [h, Nat.digits_add 10 (by norm_num) 9 _ (by norm_num) (Or.inl (by norm_num)), ih,
      List.replicate_succ]

lemma digProd_top (j : ℕ) : digProd (10 ^ (j + 1) - 2) = 8 * 9 ^ j := by
  have h : 10 ^ (j + 1) - 2 = 8 + 10 * (10 ^ j - 1) := by
    have := Nat.one_le_pow j 10 (by norm_num)
    rw [pow_succ]; omega
  unfold digProd
  rw [h, Nat.digits_add 10 (by norm_num) 8 _ (by norm_num) (Or.inl (by norm_num)), digits_nines]
  simp

lemma digProd_half (j : ℕ) : digProd (5 * 10 ^ j - 1) = 4 * 9 ^ j := by
  have h : 5 * 10 ^ j - 1 = (10 ^ j - 1) + 10 ^ (Nat.digits 10 (10 ^ j - 1)).length * 4 := by
    rw [digits_nines, List.length_replicate]
    have := Nat.one_le_pow j 10 (by norm_num)
    omega
  unfold digProd
  rw [h, ← Nat.digits_append_digits (by norm_num), digits_nines]
  simp [mul_comm]

/-- The four divisors `1, 2, 49…9, 99…98` alone give `A(10^(j+1) − 2) ≥ 12·9^j + 3`. -/
lemma A_top_ge (j : ℕ) (hj : 1 ≤ j) : 12 * 9 ^ j + 3 ≤ A (10 ^ (j + 1) - 2) := by
  set q := 5 * 10 ^ j - 1 with hq
  have hp : 10 ≤ 10 ^ j := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have hn : 10 ^ (j + 1) - 2 = 2 * q := by rw [pow_succ]; omega
  have hq3 : 3 ≤ q := by omega
  have hsub : ({1, 2, q, 2 * q} : Finset ℕ) ⊆ (10 ^ (j + 1) - 2).divisors := by
    rw [hn]
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    rcases hd with rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact dvd_mul_right 2 q
    · exact dvd_mul_left q 2
    · exact dvd_rfl
  unfold A
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_singleton]
  have h1 : digProd 1 = 1 := by decide
  have h2 : digProd 2 = 2 := by decide
  have h3 : digProd q = 4 * 9 ^ j := digProd_half j
  have h4 : digProd (2 * q) = 8 * 9 ^ j := by rw [← hn]; exact digProd_top j
  rw [h1, h2, h3, h4]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a397260_R1.H4 := by
  intro h1 h2 k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hlow := A_top_ge j (by omega)
  have hpos : 0 < 10 ^ (j + 1) - 2 := by
    have : 10 ≤ 10 ^ (j + 1) := by
      calc 10 = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨hpos, fun m hm hmn => ?_⟩
  have hb : A m ≤ 12 * 9 ^ j + 2 := by
    rcases Nat.lt_or_ge m (10 ^ j) with hs | hs
    · simpa using h1 (j + 1) hk m hm (by simpa using hs)
    · simpa using h2 (j + 1) hk m (by simpa using hs) hmn
  omega

end OMA.R_oeis_a397260_R1_H4_R1
