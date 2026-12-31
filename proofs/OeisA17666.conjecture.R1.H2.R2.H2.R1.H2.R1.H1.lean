import OMAReductions.R_OeisA17666_conjecture_R1_H2_R2_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-
Every odd integer below 945 is deficient. This cutoff is sharp since
σ(945) = 1920. To check all the smaller odd inputs, count the divisors
below 31 directly and the remaining ones via their small complements.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

private def large (b d : ℕ) := if d < b then 0 else d

private def pairedSum (n b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => pairedSum n b k + if n % k = 0 then k + large b (n / k) else 0

private theorem paired_spec (n b k : ℕ) :
    pairedSum n b k = ∑ d ∈ range k, if d ∣ n then d + large b (n / d) else 0 := by
  induction k with
  | zero => simp [pairedSum]
  | succ k ih =>
    rw [pairedSum, ih, sum_range_succ]
    simp only [Nat.dvd_iff_mod_eq_zero]

private theorem sigma_spec (n b : ℕ) (hn : n ≠ 0) (hb : n < b * b) :
    σ 1 n = pairedSum n b b := by
  have small : (range b).filter (· ∣ n) = n.divisors.filter (· < b) := by
    ext d
    simp [Nat.mem_divisors, hn, and_comm]
  have swap : (∑ d ∈ n.divisors.filter (· < b), large b (n / d)) =
      ∑ d ∈ n.divisors, large b d := by
    rw [← Nat.sum_div_divisors n (large b)]
    apply sum_subset (filter_subset _ _)
    intro d hd h
    have hbd : b ≤ d := le_of_not_gt fun hlt => h (mem_filter.mpr ⟨hd, hlt⟩)
    have hq : n / d < b := (Nat.div_lt_iff_lt_mul (Nat.pos_of_mem_divisors hd)).mpr
      (hb.trans_le (Nat.mul_le_mul_left b hbd))
    exact if_pos hq
  rw [paired_spec, ← sum_filter, small, sum_add_distrib, swap, sum_filter,
    ← sum_add_distrib, sigma_apply]
  apply sum_congr rfl
  intro d _
  by_cases h : d < b <;> simp [large, h]

private theorem odd_deficient {n : ℕ} (ho : Odd n) (hn : n < 945) :
    σ 1 n < 2 * n := by
  have check : ∀ i : Fin 472,
      pairedSum (2 * i.val + 1) 31 31 < 2 * (2 * i.val + 1) := by
    decide +kernel
  obtain ⟨k, rfl⟩ := ho
  rw [sigma_spec _ 31 (by omega) (by omega)]
  exact check ⟨k, by omega⟩

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro b k _ hhi _ ho hk _
  exact ne_of_lt ((odd_deficient ho (by omega)).trans_le
    (Nat.mul_le_mul_right b (by omega : 2 ≤ k)))
