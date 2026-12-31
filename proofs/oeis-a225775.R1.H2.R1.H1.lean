import OMAReductions.R_oeis_a225775_R1_H2_R1

-- Step oeis-a225775.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a225775.R1.H2.R1
-- Credit: @Stewasev

namespace OMA.P_oeis_a225775_R1_H2_R1_H1

open ArithmeticFunction OMA.S_oeis_a225775

private theorem sum_Icc_one (m : ℕ) : ∑ k ∈ Finset.Icc 1 m, k = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp [Finset.mem_Icc]; omega
    rw [h1, Finset.sum_insert (by simp [Finset.mem_Icc]), ih]
    have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have h3 : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 1 + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
    nlinarith

private theorem sigma_le_bound {n : ℕ} (hn : 1 ≤ n) :
    sigma 1 n ≤ n + (n / 2) * (n / 2 + 1) / 2 := by
  rw [sigma_apply]
  simp only [pow_one]
  have hsub : n.divisors ⊆ insert n (Finset.Icc 1 (n / 2)) := by
    intro d hd
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
    by_cases hdn : d = n
    · subst hdn; exact Finset.mem_insert_self d _
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_Icc]
      refine ⟨hdpos, ?_⟩
      rcases hdvd with ⟨q, hq⟩
      have hq2 : 2 ≤ q := by
        by_contra hlt
        have : q = 0 ∨ q = 1 := by omega
        rcases this with rfl | rfl <;> omega
      have hmul : 2 * d ≤ d * q := by nlinarith
      omega
  have hnotmem : n ∉ Finset.Icc 1 (n / 2) := by simp [Finset.mem_Icc]; omega
  calc
    ∑ d ∈ n.divisors, d ≤ ∑ d ∈ insert n (Finset.Icc 1 (n / 2)), d :=
      Finset.sum_le_sum_of_subset hsub
    _ = n + ∑ d ∈ Finset.Icc 1 (n / 2), d := Finset.sum_insert hnotmem
    _ = n + (n / 2) * (n / 2 + 1) / 2 := by rw [sum_Icc_one]

private theorem antisigma_gt_300 {n : ℕ} (hn : 31 ≤ n) : 300 < antisigma n := by
  unfold antisigma
  suffices h : sigma 1 n + 300 < n * (n + 1) / 2 by omega
  have hsig := sigma_le_bound (by omega : 1 ≤ n)
  set q := n / 2
  have h1 : 2 * q ≤ n := Nat.mul_div_le n 2
  have h2 : 2 * (q * (q + 1) / 2) ≤ q * (q + 1) := Nat.mul_div_le _ 2
  have h3 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  have h4 : (2 * q) * (2 * q + 2) ≤ n * (n + 2) := Nat.mul_le_mul h1 (by omega)
  nlinarith

private theorem antisigma_val : ∀ n : Fin 31, 1 ≤ n.1 →
    antisigma n.1 =
      match n.1 with
      | 1 => 0 | 2 => 0 | 3 => 2 | 4 => 3 | 5 => 9 | 6 => 9
      | 7 => 20 | 8 => 21 | 9 => 32 | 10 => 37 | 11 => 54 | 12 => 50
      | 13 => 77 | 14 => 81 | 15 => 96 | 16 => 105 | 17 => 135 | 18 => 132
      | 19 => 170 | 20 => 168 | 21 => 199 | 22 => 217 | 23 => 252 | 24 => 240
      | 25 => 294 | 26 => 309 | 27 => 338 | 28 => 350 | 29 => 405 | 30 => 393
      | _ => 0 := by
  decide

private theorem small_coinc (n m : Fin 31) (hn : 1 ≤ n.1) (hm : 1 ≤ m.1)
    (hne : n.1 ≠ m.1) (heq : antisigma n.1 = antisigma m.1) :
    antisigma n.1 = 0 ∨ antisigma n.1 = 9 := by
  rw [antisigma_val n hn, antisigma_val m hm] at heq
  rw [antisigma_val n hn]
  revert n m hn hm hne heq
  decide

end OMA.P_oeis_a225775_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a225775_R1_H2_R1.H1 := by
  intro k hk ⟨n, m, hn1, hm1, hne, hnk, hmk⟩
  have hn30 : n < 31 := by
    by_contra h
    have := OMA.P_oeis_a225775_R1_H2_R1_H1.antisigma_gt_300 (by omega : 31 ≤ n)
    omega
  have hm30 : m < 31 := by
    by_contra h
    have := OMA.P_oeis_a225775_R1_H2_R1_H1.antisigma_gt_300 (by omega : 31 ≤ m)
    omega
  have hcoinc := OMA.P_oeis_a225775_R1_H2_R1_H1.small_coinc ⟨n, hn30⟩ ⟨m, hm30⟩ hn1 hm1 hne (by rw [hnk, hmk])
  rw [hnk] at hcoinc
  rcases hcoinc with rfl | rfl
  · exact ⟨1, by omega, by decide, by decide⟩
  · exact ⟨5, by omega, by decide, by decide⟩
