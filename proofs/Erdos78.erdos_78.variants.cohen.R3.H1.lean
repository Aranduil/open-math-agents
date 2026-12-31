import OMAReductions.R_Erdos78_erdos_78_variants_cohen_R3
import Mathlib
open Real

open Filter ComplexityTheory

theorem log3_le_log (m : ℕ) (hm : 1 ≤ m) : ((Nat.log 3 m : ℕ) : ℝ) ≤ log m := by
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have hpowL : 3 ^ Nat.log 3 m ≤ m := Nat.pow_log_le_self 3 (by omega)
  have hLlog : ((Nat.log 3 m : ℕ) : ℝ) * log 3 ≤ log m := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast hpowL)
  have hlog3 : 1 < log 3 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    have := exp_one_lt_d9; linarith
  have hL0 : (0 : ℝ) ≤ ((Nat.log 3 m : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_cohen_R3.H1 := by
  rintro ⟨C, hC, adj, hpoly, hev⟩
  refine ⟨(C : ℝ), by exact_mod_cast hC, adj, hpoly, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 3] with n hn hn3
  set L : ℕ := Nat.log 3 n with hL
  have hlt : n < 3 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hL1 : 1 ≤ L := by
    by_contra h
    have : L = 0 := by omega
    rw [this] at hlt
    omega
  set M : ℕ := Nat.log 3 L with hM
  have hLn : (L : ℝ) ≤ log n := log3_le_log n (by omega)
  have hML : (M : ℝ) ≤ log L := log3_le_log L hL1
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL1
  have hMll : (M : ℝ) ≤ log (log n) :=
    hML.trans (log_le_log hLp hLn)
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h1 : (M : ℝ) ^ C ≤ (log (log n)) ^ (C : ℝ) := by
    rw [rpow_natCast]; exact pow_le_pow_left₀ hM0 hMll C
  have h2 : (2 : ℝ) ^ ((M : ℝ) ^ C) ≤ (2 : ℝ) ^ ((log (log n)) ^ (C : ℝ)) :=
    rpow_le_rpow_of_exponent_le (by norm_num) h1
  have h3 : ((2 ^ (M ^ C) : ℕ) : ℝ) = (2 : ℝ) ^ (((M ^ C : ℕ) : ℝ)) := by
    rw [rpow_natCast]; norm_cast
  have h3' : (((M ^ C : ℕ) : ℝ)) = (M : ℝ) ^ C := by norm_cast
  have hsize : 2 ^ (M ^ C) ≤ ⌈(2 : ℝ) ^ (log (log n)) ^ (C : ℝ)⌉₊ := by
    have h4 : ((2 ^ (M ^ C) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (log (log n)) ^ (C : ℝ) := by
      rw [h3, h3']; exact h2
    exact_mod_cast h4.trans (Nat.le_ceil _)
  exact ⟨hn.1.mono hsize, hn.2.mono hsize⟩
