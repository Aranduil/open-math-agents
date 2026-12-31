import OMAReductions.R_mo_515583_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_515583_R1_H3

private lemma m_lt_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    calc
      m + 1 + 1 ≤ 2 ^ m + 2 ^ m := by omega
      _ = 2 ^ (m + 1) := by ring

private lemma linear_term_le (q k : ℕ) :
    ((q * (k + 2) + 1 : ℕ) : ℝ) ≤ (5 * (q : ℝ) + 1) * (2 : ℝ) ^ ((k : ℝ) / 4) := by
  set m : ℕ := k / 4
  have hm_pow : m + 1 ≤ 2 ^ m := m_lt_two_pow m
  have h1_pow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hk2 : k + 2 ≤ 5 * (m + 1) := by omega
  have hk2_pow : k + 2 ≤ 5 * 2 ^ m := le_trans hk2 (Nat.mul_le_mul_left 5 hm_pow)
  have hnat : q * (k + 2) + 1 ≤ (5 * q + 1) * 2 ^ m := by
    calc
      q * (k + 2) + 1 ≤ q * (5 * 2 ^ m) + 2 ^ m :=
        Nat.add_le_add (Nat.mul_le_mul_left q hk2_pow) h1_pow
      _ = (5 * q + 1) * 2 ^ m := by ring
  have hreal1 : ((q * (k + 2) + 1 : ℕ) : ℝ) ≤ (5 * (q : ℝ) + 1) * ((2 : ℝ) ^ m) := by
    exact_mod_cast hnat
  have hm_le : (m : ℝ) ≤ (k : ℝ) / 4 := by
    have h4m : 4 * m ≤ k := Nat.mul_div_le k 4
    have h4m_real : (4 : ℝ) * (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast h4m
    linarith
  have hrpow : ((2 : ℝ) ^ m) ≤ (2 : ℝ) ^ ((k : ℝ) / 4) := by
    rw [← Real.rpow_natCast 2 m]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le
  have hcoeff : 0 ≤ 5 * (q : ℝ) + 1 := by positivity
  exact le_trans hreal1 (mul_le_mul_of_nonneg_left hrpow hcoeff)

private lemma exp_bound (C k : ℕ) :
    (C : ℝ) * (k : ℝ) / Real.sqrt (Real.logb 2 ((k : ℝ) + 2)) ≤
      (C : ℝ) * ((2 ^ (16 * C * C) : ℕ) : ℝ) + (k : ℝ) / 4 := by
  set K : ℕ := 2 ^ (16 * C * C)
  rcases eq_or_ne C 0 with rfl | hC
  · simp
    positivity
  · by_cases hk : k ≤ K
    · have h2le : (2 : ℝ) ≤ (k : ℝ) + 2 := by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have hlog1 : (1 : ℝ) ≤ Real.logb 2 ((k : ℝ) + 2) := by
        have h1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
        rw [← h1]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2le
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (Real.logb 2 ((k : ℝ) + 2)) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hlog1
      have hdiv :
          (C : ℝ) * (k : ℝ) / Real.sqrt (Real.logb 2 ((k : ℝ) + 2)) ≤ (C : ℝ) * (k : ℝ) / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one hsqrt1
      have hk_real : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hk
      have hmul : (C : ℝ) * (k : ℝ) ≤ (C : ℝ) * (K : ℝ) :=
        mul_le_mul_of_nonneg_left hk_real (Nat.cast_nonneg C)
      have hk4 : (0 : ℝ) ≤ (k : ℝ) / 4 := by positivity
      linarith
    · have hKk : K ≤ k := Nat.le_of_not_le hk
      have hpow_nat : 2 ^ (16 * C * C) ≤ k + 2 := le_trans hKk (Nat.le_add_right k 2)
      have hpow_real : (2 : ℝ) ^ (16 * C * C) ≤ (k : ℝ) + 2 := by
        exact_mod_cast hpow_nat
      have hlog_pow : Real.logb 2 ((2 : ℝ) ^ (16 * C * C)) = ((16 * C * C : ℕ) : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      have hlog_le : ((16 * C * C : ℕ) : ℝ) ≤ Real.logb 2 ((k : ℝ) + 2) := by
        rw [← hlog_pow]
        exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_real
      have hsq_eq : (4 * (C : ℝ)) ^ 2 = ((16 * C * C : ℕ) : ℝ) := by
        push_cast
        ring
      have hsq_le : (4 * (C : ℝ)) ^ 2 ≤ Real.logb 2 ((k : ℝ) + 2) := by
        linarith
      have hsqrt_le : 4 * (C : ℝ) ≤ Real.sqrt (Real.logb 2 ((k : ℝ) + 2)) := by
        calc
          4 * (C : ℝ) = Real.sqrt ((4 * (C : ℝ)) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (Real.logb 2 ((k : ℝ) + 2)) := Real.sqrt_le_sqrt hsq_le
      have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC)
      have h4C_pos : (0 : ℝ) < 4 * (C : ℝ) := by positivity
      have hdiv :
          (C : ℝ) * (k : ℝ) / Real.sqrt (Real.logb 2 ((k : ℝ) + 2)) ≤
            (C : ℝ) * (k : ℝ) / (4 * (C : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) h4C_pos hsqrt_le
      have hsimp : (C : ℝ) * (k : ℝ) / (4 * (C : ℝ)) = (k : ℝ) / 4 := by
        have hC_ne : (C : ℝ) ≠ 0 := ne_of_gt hC_pos
        field_simp
      have hCK_nonneg : (0 : ℝ) ≤ (C : ℝ) * (K : ℝ) := by positivity
      linarith

private lemma two_pow_bits_quarter (x : ℕ) (hx : 1 ≤ x) :
    (2 : ℝ) ^ ((x.bits.length : ℝ) / 4) ≤ 2 * (x : ℝ) ^ ((1 : ℝ) / 2 - 1 / 4) := by
  set k : ℕ := x.bits.length
  have hx_pos : 0 < x := hx
  have hk_size : k = x.size := Nat.size_eq_bits_len x
  have hk_pos : 0 < k := by
    rw [hk_size]
    exact Nat.size_pos.mpr hx_pos
  have hpow_pred : 2 ^ (k - 1) ≤ x := by
    apply Nat.lt_size.mp
    rw [← hk_size]
    omega
  have hpow_k : 2 ^ k ≤ 2 * x := by
    have hk_eq : k = (k - 1) + 1 := by omega
    calc
      2 ^ k = 2 ^ ((k - 1) + 1) := by rw [← hk_eq]
      _ = 2 * 2 ^ (k - 1) := by ring
      _ ≤ 2 * x := Nat.mul_le_mul_left 2 hpow_pred
  have hpow_real : (2 : ℝ) ^ k ≤ 2 * (x : ℝ) := by
    exact_mod_cast hpow_k
  have hrpow_le : ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 4) ≤ (2 * (x : ℝ)) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) hpow_real (by norm_num)
  have hlhs : ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ ((k : ℝ) / 4) := by
    rw [← Real.rpow_natCast 2 k, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hrhs1 : (2 * (x : ℝ)) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ ((1 : ℝ) / 4) * (x : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.mul_rpow (by norm_num) (by positivity)
  have h2_quarter : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
    calc
      (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hexp_eq : (1 : ℝ) / 4 = (1 : ℝ) / 2 - 1 / 4 := by norm_num
  calc
    (2 : ℝ) ^ ((k : ℝ) / 4) = ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 4) := hlhs.symm
    _ ≤ (2 * (x : ℝ)) ^ ((1 : ℝ) / 4) := hrpow_le
    _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * (x : ℝ) ^ ((1 : ℝ) / 4) := hrhs1
    _ ≤ 2 * (x : ℝ) ^ ((1 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_right h2_quarter (by positivity)
    _ = 2 * (x : ℝ) ^ ((1 : ℝ) / 2 - 1 / 4) := by rw [← hexp_eq]

theorem prove_h3 : OMA.R_mo_515583_R1.H3 := by
  intro C q
  set K : ℕ := 2 ^ (16 * C * C)
  set A : ℝ := (C : ℝ) * (K : ℝ)
  refine ⟨2 * (5 * (q : ℝ) + 1 + (C : ℝ) * (2 : ℝ) ^ A), fun x hx => ?_⟩
  set k : ℕ := (Nat.bits x).length
  change ((q * (k + 2) + 1 +
    ⌊(C : ℝ) * (2 : ℝ) ^ ((C : ℝ) * (k : ℝ) /
      Real.sqrt (Real.logb 2 ((k : ℝ) + 2)))⌋₊ : ℕ) : ℝ) ≤
      2 * (5 * (q : ℝ) + 1 + (C : ℝ) * (2 : ℝ) ^ A) * (x : ℝ) ^ ((1 : ℝ) / 2 - 1 / 4)
  have hcast :
      ((q * (k + 2) + 1 +
        ⌊(C : ℝ) * (2 : ℝ) ^ ((C : ℝ) * (k : ℝ) /
          Real.sqrt (Real.logb 2 ((k : ℝ) + 2)))⌋₊ : ℕ) : ℝ) =
      ((q * (k + 2) + 1 : ℕ) : ℝ) +
        (⌊(C : ℝ) * (2 : ℝ) ^ ((C : ℝ) * (k : ℝ) /
          Real.sqrt (Real.logb 2 ((k : ℝ) + 2)))⌋₊ : ℕ) := by
    push_cast
    ring
  rw [hcast]
  have hlin : ((q * (k + 2) + 1 : ℕ) : ℝ) ≤ (5 * (q : ℝ) + 1) * (2 : ℝ) ^ ((k : ℝ) / 4) :=
    linear_term_le q k
  have hexp :
      (C : ℝ) * (k : ℝ) / Real.sqrt (Real.logb 2 ((k : ℝ) + 2)) ≤ A + (k : ℝ) / 4 :=
    exp_bound C k
  have hfl_arg_nonneg :
      (0 : ℝ) ≤ (C : ℝ) * (2 : ℝ) ^ ((C : ℝ) * (k : ℝ) / Real.sqrt (Real.logb 2 ((k : ℝ) + 2))) := by
    positivity
  have hfl1 :
      ((⌊(C : ℝ) * (2 : ℝ) ^ ((C : ℝ) * (k : ℝ) /
        Real.sqrt (Real.logb 2 ((k : ℝ) + 2)))⌋₊ : ℕ) : ℝ) ≤
      (C : ℝ) * (2 : ℝ) ^ ((C : ℝ) * (k : ℝ) / Real.sqrt (Real.logb 2 ((k : ℝ) + 2))) :=
    Nat.floor_le hfl_arg_nonneg
  have hfl2 :
      (C : ℝ) * (2 : ℝ) ^ ((C : ℝ) * (k : ℝ) / Real.sqrt (Real.logb 2 ((k : ℝ) + 2))) ≤
        (C : ℝ) * (2 : ℝ) ^ A * (2 : ℝ) ^ ((k : ℝ) / 4) := by
    calc
      (C : ℝ) * (2 : ℝ) ^ ((C : ℝ) * (k : ℝ) / Real.sqrt (Real.logb 2 ((k : ℝ) + 2))) ≤
          (C : ℝ) * (2 : ℝ) ^ (A + (k : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
          (Nat.cast_nonneg C)
      _ = (C : ℝ) * ((2 : ℝ) ^ A * (2 : ℝ) ^ ((k : ℝ) / 4)) := by
        rw [Real.rpow_add (by norm_num)]
      _ = (C : ℝ) * (2 : ℝ) ^ A * (2 : ℝ) ^ ((k : ℝ) / 4) := by ring
  have hsum :
      ((q * (k + 2) + 1 : ℕ) : ℝ) +
        ((⌊(C : ℝ) * (2 : ℝ) ^ ((C : ℝ) * (k : ℝ) /
          Real.sqrt (Real.logb 2 ((k : ℝ) + 2)))⌋₊ : ℕ) : ℝ) ≤
        (5 * (q : ℝ) + 1 + (C : ℝ) * (2 : ℝ) ^ A) * (2 : ℝ) ^ ((k : ℝ) / 4) := by
    have hfl :
        ((⌊(C : ℝ) * (2 : ℝ) ^ ((C : ℝ) * (k : ℝ) /
          Real.sqrt (Real.logb 2 ((k : ℝ) + 2)))⌋₊ : ℕ) : ℝ) ≤
          (C : ℝ) * (2 : ℝ) ^ A * (2 : ℝ) ^ ((k : ℝ) / 4) := le_trans hfl1 hfl2
    linarith
  have hbits : (2 : ℝ) ^ ((k : ℝ) / 4) ≤ 2 * (x : ℝ) ^ ((1 : ℝ) / 2 - 1 / 4) :=
    two_pow_bits_quarter x hx
  have hcoeff_nonneg : (0 : ℝ) ≤ 5 * (q : ℝ) + 1 + (C : ℝ) * (2 : ℝ) ^ A := by positivity
  calc
    ((q * (k + 2) + 1 : ℕ) : ℝ) +
        ((⌊(C : ℝ) * (2 : ℝ) ^ ((C : ℝ) * (k : ℝ) /
          Real.sqrt (Real.logb 2 ((k : ℝ) + 2)))⌋₊ : ℕ) : ℝ) ≤
        (5 * (q : ℝ) + 1 + (C : ℝ) * (2 : ℝ) ^ A) * (2 : ℝ) ^ ((k : ℝ) / 4) := hsum
    _ ≤ (5 * (q : ℝ) + 1 + (C : ℝ) * (2 : ℝ) ^ A) * (2 * (x : ℝ) ^ ((1 : ℝ) / 2 - 1 / 4)) :=
      mul_le_mul_of_nonneg_left hbits hcoeff_nonneg
    _ = 2 * (5 * (q : ℝ) + 1 + (C : ℝ) * (2 : ℝ) ^ A) * (x : ℝ) ^ ((1 : ℝ) / 2 - 1 / 4) := by
      ring

end OMA.P_mo_515583_R1_H3

theorem OMA.solution : OMA.R_mo_515583_R1.H3 :=
  OMA.P_mo_515583_R1_H3.prove_h3
