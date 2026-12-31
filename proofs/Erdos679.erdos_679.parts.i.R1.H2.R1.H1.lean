import OMAReductions.R_Erdos679_erdos_679_parts_i_R1_H2_R1
import Mathlib
open Real

/-!
# Erdos679.erdos_679.parts.i.R1.H2.R1.H1: take logarithms of the power comparison

With L = Nat.log 2 k + 1 we have k < 2^L, so log k < L and log (log k) ≤ log L. Taking logs of
L^(m w) < k^(m+1) gives m w log L < (m+1) log k, hence w log (log k) < (1 + 1/m) log k.
-/

theorem OMA.solution : OMA.R_Erdos679_erdos_679_parts_i_R1_H2_R1.H1 := by
  intro h m hm
  obtain ⟨K, hK3, hK⟩ := h m hm
  refine ⟨K, hK3, fun N => ?_⟩
  obtain ⟨n, hNn, hn⟩ := hK N
  refine ⟨n, hNn, fun k hKk hkn => ?_⟩
  have hb := hn k hKk hkn
  set w := (n - k).primeFactors.card
  set L := Nat.log 2 k + 1 with hLdef
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
  have hk0 : (0 : ℝ) < k := by linarith
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  -- log k < L
  have hk2 : k < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) k
  have hlogk : log k < L := by
    have h1 : log k < log ((2 : ℝ) ^ L) :=
      log_lt_log hk0 (by exact_mod_cast hk2)
    rw [log_pow] at h1
    have h2 : log 2 < 1 := by
      have := log_two_lt_d9; linarith
    have : (L : ℝ) * log 2 ≤ L := by nlinarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
    linarith
  have hlogkpos : 0 < log k := log_pos (by linarith)
  have hll : log (log k) ≤ log L := log_le_log hlogkpos hlogk.le
  -- logs of the power comparison
  have hR : (L : ℝ) ^ (m * w) < (k : ℝ) ^ (m + 1) := by exact_mod_cast hb
  have hlog := log_lt_log (by positivity) hR
  rw [log_pow, log_pow] at hlog
  push_cast at hlog
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have h1 : (w : ℝ) * log (log k) ≤ w * log L := mul_le_mul_of_nonneg_left hll hw0
  have h2 : (w : ℝ) * log L < (1 + 1 / (m : ℝ)) * log k := by
    have e : (1 + 1 / (m : ℝ)) * log k = ((m : ℝ) + 1) * log k / m := by
      field_simp
    rw [e, lt_div_iff₀ hm0]
    linarith
  linarith
