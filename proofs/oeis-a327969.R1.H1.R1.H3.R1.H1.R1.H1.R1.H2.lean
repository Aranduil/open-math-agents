import OMAReductions.R_oeis_a327969_R1_H1_R1_H3_R1_H1_R1_H1_R1

-- Step oeis-a327969.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a327969.R1.H1.R1.H3.R1.H1.R1.H1.R1
-- Credit: @huurou
-- H2 := ∀ y : ℕ, 75 < y → y ≤ 150 → Relation.ReflTransGen Move 128 y → ∀ k : ℕ, 0 < k →     ad y ≠ ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

open OMA.S_oeis_a327969

-- 素因数の重複回数を使えば、各指数を同じリストから計算できる。
private def arithDerivByCount (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, (n / p) * n.primeFactorsList.count p

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6000 in
private theorem checked : ∀ i : Fin 75,
    let d := arithDerivByCount (76 + i.val)
    d ≤ 448 ∧ d ≠ 2 ∧ d ≠ 6 ∧ d ≠ 30 ∧ d ≠ 210 := by
  decide +kernel

private theorem large_product (k : ℕ) (hk : 5 ≤ k) :
    2310 ≤ ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Finset.prod_range_succ]
  | succ k _ ih =>
    rw [Finset.prod_range_succ]
    exact ih.trans (Nat.le_mul_of_pos_right _ (Nat.prime_nth_prime k).pos)

theorem OMA.solution : OMA.R_oeis_a327969_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro y lo hi _ k hk
  have h := checked ⟨y - 76, by omega⟩
  simp only [show 76 + (y - 76) = y by omega, arithDerivByCount, Nat.primeFactorsList_count_eq] at h
  unfold ad
  by_cases big : 5 ≤ k
  · exact ne_of_lt (lt_of_le_of_lt h.1 (lt_of_lt_of_le (by decide : 448 < 2310)
      (large_product k big)))
  have hlast : k < 5 := Nat.lt_of_not_ge big
  interval_cases k <;> norm_num [Finset.prod_range_succ] <;> omega
