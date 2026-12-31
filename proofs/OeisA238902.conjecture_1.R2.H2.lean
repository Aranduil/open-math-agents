import OMAReductions.R_OeisA238902_conjecture_1_R2
import Mathlib

open scoped Nat.Prime

namespace OMA.P_OeisA238902_conjecture_1_R2_H2

lemma pi_mul_log_ge_three_fifths {k : ℕ} (hk : 1000 ≤ k) : (3 / 5 : ℝ) * k ≤ (π k : ℝ) * Real.log k := by
  have hk_real : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlogk_pos : (0 : ℝ) < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog_k1 : Real.log ((k : ℝ) + 1) ≤ (9 / 100 : ℝ) * (k : ℝ) := by
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hsq_pos : (0 : ℝ) < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hk1_pos
    have h1 : Real.log ((k : ℝ) + 1) = 2 * Real.log (Real.sqrt ((k : ℝ) + 1)) := by
      rw [← Real.sq_sqrt hk1_pos.le, Real.log_pow]
      norm_num
    have h2 : Real.log (Real.sqrt ((k : ℝ) + 1)) ≤ Real.sqrt ((k : ℝ) + 1) - 1 := by
      exact Real.log_le_sub_one_of_pos hsq_pos
    have h3 : 2 * Real.sqrt ((k : ℝ) + 1) ≤ (9 / 100 : ℝ) * (k : ℝ) := by
      have hsq : (2 * Real.sqrt ((k : ℝ) + 1)) ^ 2 ≤ ((9 / 100 : ℝ) * (k : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hk1_pos.le]
        nlinarith
      nlinarith
    linarith
  have hpi := Chebyshev.pi_ge k
  have hpi_mul : (k : ℝ) * Real.log 2 - Real.log ((k : ℝ) + 1) ≤ (π k : ℝ) * Real.log (k : ℝ) := by
    exact (div_le_iff₀ hlogk_pos).mp hpi
  nlinarith

end OMA.P_OeisA238902_conjecture_1_R2_H2

open OMA.P_OeisA238902_conjecture_1_R2_H2 in
theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2.H2 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2.H2
  intro n hn
  have hn_real : (200000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set s : ℝ := Real.sqrt (Real.sqrt (n : ℝ)) with hs_def
  have hsqn_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hs_pos : (0 : ℝ) < s := Real.sqrt_pos.mpr hsqn_pos
  have hs_sq : s ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt hsqn_pos.le
  have hs_pow4 : s ^ 4 = (n : ℝ) := by
    have h1 : s ^ 4 = (s ^ 2) ^ 2 := by ring
    rw [h1, hs_sq, Real.sq_sqrt hn_pos.le]
  have hlog_n_le : Real.log (n : ℝ) ≤ 4 * s := by
    have h1 : Real.log (n : ℝ) = 4 * Real.log s := by
      rw [← hs_pow4, Real.log_pow]
      norm_num
    have h2 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
    linarith
  have hlog_nn : Real.log ((n * n : ℕ) : ℝ) = 2 * Real.log (n : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hn_pos.ne' hn_pos.ne']
    ring
  have hlog_nn_pos : (0 : ℝ) < Real.log ((n * n : ℕ) : ℝ) := by
    apply Real.log_pos
    have : (1 : ℕ) < n * n := by nlinarith
    exact_mod_cast this
  have hlog_nn_le : Real.log ((n * n : ℕ) : ℝ) ≤ 8 * s := by
    rw [hlog_nn]
    linarith
  set m : ℕ := π (n * n) with hm_def
  have hnn_ge : 1000 ≤ n * n := by nlinarith
  have hcheb1 : (3 / 5 : ℝ) * ((n * n : ℕ) : ℝ) ≤ (m : ℝ) * Real.log ((n * n : ℕ) : ℝ) := by
    exact pi_mul_log_ge_three_fifths hnn_ge
  have hs_le_n : s ≤ (n : ℝ) := by
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hs_ge1 : (1 : ℝ) ≤ s := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hsq_ge1
    have hs_le_sqn : s ≤ Real.sqrt (n : ℝ) := by nlinarith [hs_sq]
    have hsqn_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by nlinarith [Real.sq_sqrt hn_pos.le]
    linarith
  have hm_ge : 1000 ≤ m := by
    by_contra hlt
    push_neg at hlt
    have hm_le : (m : ℝ) ≤ 999 := by exact_mod_cast Nat.lt_succ_iff.mp hlt
    have h_rhs : (m : ℝ) * Real.log ((n * n : ℕ) : ℝ) ≤ 7992 * (n : ℝ) := by
      calc (m : ℝ) * Real.log ((n * n : ℕ) : ℝ)
          ≤ 999 * (8 * s) := by gcongr
        _ = 7992 * s := by ring
        _ ≤ 7992 * (n : ℝ) := by linarith
    have h_lhs : (3 / 5 : ℝ) * (n : ℝ) ^ 2 = (3 / 5 : ℝ) * ((n * n : ℕ) : ℝ) := by
      rw [Nat.cast_mul, sq]
    nlinarith
  have hcheb2 : (3 / 5 : ℝ) * (m : ℝ) ≤ (π m : ℝ) * Real.log (m : ℝ) := by
    exact pi_mul_log_ge_three_fifths hm_ge
  have hm_le_nn : m ≤ n * n := by
    rw [hm_def, Nat.primeCounting, Nat.primeCounting']
    rw [Nat.count_eq_card_filter_range]
    have hsub : (Finset.range (n * n + 1)).filter Nat.Prime ⊆ Finset.Ico 1 (n * n + 1) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hp ⊢
      exact ⟨hp.2.one_le, hp.1⟩
    calc ((Finset.range (n * n + 1)).filter Nat.Prime).card
        ≤ (Finset.Ico 1 (n * n + 1)).card := Finset.card_le_card hsub
      _ = n * n := by simp
  have hlog_m_le : Real.log (m : ℝ) ≤ Real.log ((n * n : ℕ) : ℝ) := by
    apply Real.log_le_log
    · exact_mod_cast (show 0 < m by omega)
    · exact_mod_cast hm_le_nn
  have hcomb : (9 / 25 : ℝ) * (n : ℝ) ^ 2 ≤ (π m : ℝ) * (Real.log ((n * n : ℕ) : ℝ)) ^ 2 := by
    have h1 : (3 / 5 : ℝ) * ((3 / 5 : ℝ) * ((n * n : ℕ) : ℝ)) ≤ (3 / 5 : ℝ) * ((m : ℝ) * Real.log ((n * n : ℕ) : ℝ)) := by
      gcongr
    have h2 : (3 / 5 : ℝ) * (m : ℝ) * Real.log ((n * n : ℕ) : ℝ) ≤ (π m : ℝ) * Real.log (m : ℝ) * Real.log ((n * n : ℕ) : ℝ) := by
      gcongr
    have h3 : (π m : ℝ) * Real.log (m : ℝ) * Real.log ((n * n : ℕ) : ℝ) ≤ (π m : ℝ) * Real.log ((n * n : ℕ) : ℝ) * Real.log ((n * n : ℕ) : ℝ) := by
      gcongr
    have hnn_cast : ((n * n : ℕ) : ℝ) = (n : ℝ) ^ 2 := by rw [Nat.cast_mul, sq]
    rw [hnn_cast] at h1
    linarith [h1, h2, h3]
  have h_log_sq : (Real.log ((n * n : ℕ) : ℝ)) ^ 2 ≤ 64 * Real.sqrt (n : ℝ) := by
    calc (Real.log ((n * n : ℕ) : ℝ)) ^ 2
        ≤ (8 * s) ^ 2 := by gcongr
      _ = 64 * s ^ 2 := by ring
      _ = 64 * Real.sqrt (n : ℝ) := by rw [hs_sq]
  have h_pi_gt_2n : (2 * n : ℝ) < (π m : ℝ) := by
    have h_rhs : (π m : ℝ) * (Real.log ((n * n : ℕ) : ℝ)) ^ 2 ≤ (π m : ℝ) * (64 * Real.sqrt (n : ℝ)) := by
      gcongr
    have h_sq_bound : 3200 * Real.sqrt (n : ℝ) < 9 * (n : ℝ) := by
      have h1 : (3200 * Real.sqrt (n : ℝ)) ^ 2 < (9 * (n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]
        nlinarith
      nlinarith
    have h_2n : (2 * n : ℝ) * (64 * Real.sqrt (n : ℝ)) < (9 / 25 : ℝ) * (n : ℝ) ^ 2 := by
      nlinarith
    have h_strict : (2 * n : ℝ) * (64 * Real.sqrt (n : ℝ)) < (π m : ℝ) * (64 * Real.sqrt (n : ℝ)) := by
      linarith
    nlinarith
  have h_pi_gt_2n_nat : 2 * n < π m := by
    exact_mod_cast h_pi_gt_2n
  have h_sqrt_le : (n.sqrt + 1) ^ 2 ≤ 2 * n := by
    have hsq : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
    nlinarith
  omega
