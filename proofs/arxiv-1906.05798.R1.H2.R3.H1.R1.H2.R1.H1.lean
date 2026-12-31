import OMAReductions.R_arxiv_1906_05798_R1_H2_R3_H1_R1_H2_R1

-- Step arxiv-1906.05798.R1.H2.R3.H1.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-1906.05798.R1.H2.R3.H1.R1.H2.R1
-- Credit: @Cameron-Lyons
private def SD (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => SD n i + if i ∣ n then i else 0

theorem OMA.solution : OMA.R_arxiv_1906_05798_R1_H2_R3_H1_R1_H2_R1.H1 := by
  intro n a l u o b _ _ _ e
  have v : ∀ n ≤ 600, 300 < n → n%2=1 → SD n (n+1) < 2*n := by decide +kernel
  have t (i) : SD n i = ∑ j ∈ Finset.range i, if j ∣ n then j else 0 := by
    induction i <;> simp_all only [SD, Finset.sum_range_zero, Finset.sum_range_succ]
  have w := v n u l (Nat.odd_iff.mp o)
  rw [t, ← Finset.sum_filter, Nat.filter_dvd_eq_divisors (by omega), ← ArithmeticFunction.sigma_one_apply, e] at w
  exact w.not_ge (Nat.mul_le_mul_right n b)
