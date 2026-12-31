import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-
For n < b², sum the divisors below b and account for the remaining ones
through the complementary divisor n / d. This lets the kernel check the
divisor-sum condition on this interval with only 24 positive trial divisors per input.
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

private theorem check_range :
    ∀ i : Fin 300,
      let u := 301 + i.val
      pairedSum (u + 6) 25 25 ≠ pairedSum u 25 25 + 4 := by
  decide +kernel

theorem OMA.solution :
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro u hlo hhi _ _ _ hs
  rw [sigma_spec (u + 6) 25 (by omega) (by omega), sigma_spec u 25 (by omega) (by omega)] at hs
  let i : Fin 300 := ⟨u - 301, by omega⟩
  have hu : 301 + i.val = u := by dsimp [i]; omega
  have h := check_range i
  dsimp only at h
  rw [hu] at h
  exact (h hs).elim
