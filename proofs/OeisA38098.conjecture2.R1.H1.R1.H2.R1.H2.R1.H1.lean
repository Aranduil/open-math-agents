import OMAReductions.R_OeisA38098_conjecture2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Source: proofs/OeisA38098.conjecture2.R1.H1.R1.H1.R1.H1.lean
-- Source: proofs/OeisA38098.conjecture2.R1.H1.R1.H2.R1.H1.lean
-- Credit: @mjkang-estrella (adapted Chebyshev upper bound, prime-counting interval certificates,
--   and partial-summation tail bound from OeisA38098.conjecture2.R1.H1.R1.H1.R1.H1
--   and OeisA38098.conjecture2.R1.H1.R1.H2.R1.H1)
-- Credit: @meishijin10086 (log-factorial estimates via https://github.com/lefttosolve2/open-math-agents/pull/344810)
-- Credit: @Andyi955, @PetrouilFan, @walterreade (reductions for OeisA38098.conjecture2)
-- Zhi-Wei Sun's conjecture of 17 Oct 2015 on https://oeis.org/A038098
-- and the Formal Conjectures authors
-- https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/OEIS/38098.lean
--
-- For 300 < m ≤ 600 and 1 ≤ n with ¬ Nat.Coprime m n:
--   * n = 1 is excluded by ¬ Nat.Coprime m n.
--   * Every 301 ≤ m ≤ 600 satisfies 427/5000 ≤ π(m²)/m² < 121/1250, and these 300 ratios are
--     strictly distinct (certified in sorted order via 299 adjacent comparisons).
--   * Every 2 ≤ n ≤ 300 satisfies π(n²)/n² > 121/1250.
--   * Every 601 ≤ n ≤ 954 satisfies π(n²)/n² < 427/5000 (verified by interval prime counting).
--   * Every n > 954 satisfies π(n²)/n² < 427/5000 via partial summation from x = 954² = 910116,
--     using a dyadic lower bound on ψ(910116) from the certified checkpoints and the Chebyshev
--     upper bound sharpU.
namespace PrimeRate
open Finset Real Chebyshev ArithmeticFunction

private noncomputable def F (n : ℕ) := Real.log (n.factorial : ℝ)
private noncomputable def chunks (n k : ℕ) := F (n+k) - F n - F k

private lemma factor_sum (N n : ℕ) (hn : n ≤ N) :
    F n = ∑ d ∈ Icc 0 N, (Λ d) * (↑(n / d) : ℝ) := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    have h : F (n+1) = F n + Real.log (n+1 : ℕ) := by
      unfold F
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),add_comm]
    rw [h, ih (by omega), ← ArithmeticFunction.vonMangoldt_sum]
    have hd : (n+1).divisors = (Icc 0 N).filter (· ∣ n+1) := by
      ext d
      simp only [Nat.mem_divisors, ne_eq, Nat.succ_ne_zero, not_false_eq_true, and_true,
        mem_filter, mem_Icc, zero_le, true_and]
      exact ⟨fun h => ⟨(Nat.le_of_dvd (by omega) h).trans hn,h⟩,And.right⟩
    rw [hd, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [Nat.succ_div]
    split <;> simp [mul_add]

private lemma chunks_sum (n k : ℕ) :
    chunks n k = ∑ d ∈ Icc 0 (n+k), (Λ d) *
      ((↑((n+k)/d) : ℝ) - ↑(n/d) - ↑(k/d)) := by
  unfold chunks
  rw [factor_sum _ _ (le_refl (n+k)),factor_sum (n+k) n (by omega),factor_sum (n+k) k (by omega),
    ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun d _ => by ring

private lemma carry (n k d : ℕ) :
    0 ≤ ((↑((n+k)/d) : ℝ) - ↑(n/d) - ↑(k/d)) ∧
    ((↑((n+k)/d) : ℝ) - ↑(n/d) - ↑(k/d)) ≤ 1 := by
  by_cases hd : d = 0
  · simp [hd]
  have h := Nat.pos_of_ne_zero hd
  have hl : n/d + k/d ≤ (n+k)/d := Nat.div_add_div_le_add_div
  have hu : (n+k)/d < n/d + k/d + 2 := by
    rw [Nat.div_lt_iff_lt_mul h]
    have h₁ := Nat.mod_lt n h
    have h₂ := Nat.mod_lt k h
    nlinarith [Nat.div_add_mod n d, Nat.div_add_mod k d]
  constructor
  · have : (↑(n/d) : ℝ) + ↑(k/d) ≤ ↑((n+k)/d) := by exact_mod_cast hl
    linarith
  · have : (↑((n+k)/d) : ℝ) ≤ ↑(n/d) + ↑(k/d) + 1 := by
      exact_mod_cast (show (n+k)/d ≤ n/d+k/d+1 by omega)
    linarith

private lemma chunks_le (n k y : ℕ)
    (hy : ∀ d : ℕ, IsPrimePow d → y < d → d ≤ n+k → (n+k)/d ≤ n/d) :
    chunks n k ≤ ψ y := by
  rw [chunks_sum,psi_eq_sum_Icc,Nat.floor_natCast]
  let S := (Icc 0 (n+k)).filter (· ≤ y)
  calc
    _ ≤ ∑ d ∈ S, Λ d := by
      rw [show S = _ from rfl, sum_filter]
      refine sum_le_sum fun d hd => ?_
      split
      · exact mul_le_of_le_one_right vonMangoldt_nonneg (carry n k d).2
      next h =>
        by_cases hh : IsPrimePow d
        · have hle := hy d hh (by omega) (mem_Icc.mp hd).2
          refine mul_nonpos_of_nonneg_of_nonpos vonMangoldt_nonneg ?_
          have : (↑((n+k)/d) : ℝ) ≤ ↑(n/d) := by exact_mod_cast hle
          linarith [(show (0 : ℝ) ≤ ↑(k/d) by positivity)]
        · simp [vonMangoldt_eq_zero_iff.mpr hh]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun _ h => mem_Icc.mpr ⟨Nat.zero_le _,(mem_filter.mp h).2⟩)
      (fun _ _ _ => vonMangoldt_nonneg)

private lemma chunks_eq (n k : ℕ) :
    chunks n k = log ((n+k).choose k : ℝ) := by
  unfold chunks F
  rw [← Nat.add_choose_mul_factorial_mul_factorial, Nat.cast_mul, Nat.cast_mul]
  have h : 0 < ((n+k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n + k)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  ring

private lemma psi_gap (n k : ℕ) (h : k ≤ n) :
    ψ ↑(n+k) ≤ ψ n + chunks n k := by
  rw [psi_eq_sum_Icc,psi_eq_sum_Icc,Nat.floor_natCast,Nat.floor_natCast,chunks_sum]
  have hi : Icc 0 n = (Icc 0 (n+k)).filter (· ≤ n) := by ext; simp; omega
  rw [hi, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  split
  · exact le_add_of_nonneg_right (mul_nonneg vonMangoldt_nonneg (carry n k d).1)
  next hn =>
    have hd' := (mem_Icc.mp hd).2
    have hp : (1:ℝ) ≤ ↑((n+k)/d) := by
      exact_mod_cast (show 1 ≤ (n+k)/d from (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa))
    rw [Nat.div_eq_of_lt (show n < d by omega),Nat.div_eq_of_lt (show k < d by omega)]
    simp only [Nat.cast_zero, sub_zero, zero_add]
    exact le_mul_of_one_le_right vonMangoldt_nonneg hp

private lemma odd_row (k : ℕ) :
    (k+1+k).choose k ≤ 2^(k+k) := by
  have h : ({k,k+1} : Finset ℕ) ⊆ range (k+1+k+1) := by
    intro i hi
    simp at hi ⊢
    omega
  have ht := sum_le_sum_of_subset_of_nonneg (f := (k+1+k).choose) h (fun _ _ _ => Nat.zero_le _)
  have he := Nat.choose_symm (show k ≤ k+1+k by omega)
  rw [show k+1+k-k = k+1 by omega] at he
  rw [sum_insert (by simp), sum_singleton, he,Nat.sum_range_choose,
    show k+1+k = k+k+1 by omega, pow_succ] at ht
  rw [show k+1+k = k+k+1 by omega]
  omega

private lemma rough (n : ℕ) : ψ n ≤ (1.39 : ℝ) * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 1
    · rw [psi_eq_zero_of_lt_two (by exact_mod_cast (show n < 2 by omega))]
      positivity
    let k := n / 2
    have hk : k + k ≤ n ∧ n ≤ k + k + 1 := by unfold k; omega
    have help (m : ℕ) (hm : k ≤ m) (he : n = m+k)
        (hc : (m+k).choose k ≤ 2^(k+k)) :
        ψ n ≤ (1.39 : ℝ) * n := by
      have hl := ih m (by omega)
      have hg := psi_gap m k hm
      rw [chunks_eq] at hg
      have ht : log ((m+k).choose k : ℝ) ≤ log ((2:ℝ)^(k+k)) :=
        Real.log_le_log (by exact_mod_cast Nat.choose_pos (by omega : k ≤ m+k)) (by exact_mod_cast hc)
      rw [Real.log_pow] at ht
      have hlog := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
        (show (0 : ℝ) ≤ k by positivity)
      rw [he]
      push_cast at *
      linarith
    by_cases eq : n = k+k
    · exact help k le_rfl eq (Nat.choose_le_two_pow _ _)
    · exact help (k+1) (by omega) (by omega) (odd_row k)
private noncomputable def T (x : ℝ) : ℝ := Real.log (Nat.factorial ⌊x⌋₊ : ℝ)

private lemma g_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a * Real.log a - a ≤ b * Real.log b - b := by
  have hb : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb)
  rw [Real.log_div ha0.ne' hb.ne'] at h1
  have h2 : b * (Real.log a - Real.log b) ≤ a - b := by
    have := mul_le_mul_of_nonneg_left h1 hb.le
    have hmul : b * (a / b - 1) = a - b := by field_simp
    linarith
  have h3 : 0 ≤ (b - a) * Real.log a :=
    mul_nonneg (by linarith) (Real.log_nonneg ha)
  nlinarith

private lemma stirling_nat_bounds (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ Real.log (Nat.factorial n : ℝ) ∧
    Real.log (Nat.factorial n : ℝ) ≤ (n : ℝ) * Real.log n - n + 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hpos
    · simp
    · obtain ⟨hlo, hhi⟩ := ih hpos
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hpos
      have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hup : Real.log (((n : ℝ) + 1) / n) ≤ ((n : ℝ) + 1) / n - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) hn0.ne'] at hup
      have hup' : (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log n) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hup hn0.le
        have hmul : (n : ℝ) * (((n : ℝ) + 1) / n - 1) = 1 := by field_simp; ring
        linarith
      have hdn : Real.log ((n : ℝ) / ((n : ℝ) + 1)) ≤ (n : ℝ) / ((n : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hn0.ne' (by positivity)] at hdn
      have hdn' : ((n : ℝ) + 1) * (Real.log n - Real.log ((n : ℝ) + 1)) ≤ -1 := by
        have := mul_le_mul_of_nonneg_left hdn (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
        have hmul : ((n : ℝ) + 1) * ((n : ℝ) / ((n : ℝ) + 1) - 1) = -1 := by field_simp; ring
        linarith
      constructor <;> linarith

private lemma T_bounds {x : ℝ} (hx : 1 ≤ x) :
    x * Real.log x - x - Real.log x ≤ T x ∧
    T x ≤ x * Real.log x - x + Real.log x + 1 := by
  unfold T
  set n := ⌊x⌋₊ with hn_def
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  obtain ⟨hlo, hhi⟩ := stirling_nat_bounds n hn1
  have hn1R : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  constructor
  · by_cases hx2 : x < 2
    · have hn_eq : n = 1 := by
        have : n < 2 := (Nat.floor_lt (by linarith)).mpr hx2
        omega
      rw [hn_eq]
      simp only [Nat.factorial_one, Nat.cast_one, Real.log_one]
      have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
      have hlog2 : Real.log x ≤ Real.log 2 := Real.log_le_log (by linarith) hx2.le
      have h2 := Real.log_two_lt_d9
      nlinarith
    · push Not at hx2
      have hxm1 : 1 ≤ x - 1 := by linarith
      have hxm1_le_n : x - 1 ≤ (n : ℝ) := by linarith
      have hg := g_mono hxm1 hxm1_le_n
      have hlog_step : Real.log (x / (x - 1)) ≤ x / (x - 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by linarith) (by linarith)] at hlog_step
      have hmul : (x - 1) * (Real.log x - Real.log (x - 1)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog_step (by linarith : 0 ≤ x - 1)
        have hsim : (x - 1) * (x / (x - 1) - 1) = 1 := by field_simp; ring
        linarith
      linarith
  · have hg := g_mono hn1R hn_le_x
    have hlog := Real.log_le_log (by linarith) hn_le_x
    linarith

private lemma floor_div_nat {x : ℝ} (hx : 0 ≤ x) (c : ℕ) : ⌊x / (c : ℝ)⌋₊ = ⌊x⌋₊ / c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hc]
    have h1 : (⌊x / (c : ℝ)⌋₊ : ℝ) ≤ x / (c : ℝ) := Nat.floor_le (by positivity)
    have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
    have h2 : ((⌊x / (c : ℝ)⌋₊ * c : ℕ) : ℝ) ≤ x := by
      push_cast; exact (le_div_iff₀ hcR).mp h1
    exact (Nat.le_floor_iff hx).mpr h2
  · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (Nat.cast_pos.mpr hc)]
    calc ((⌊x⌋₊ / c : ℕ) : ℝ) * c = (((⌊x⌋₊ / c) * c : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ c
      _ ≤ x := Nat.floor_le hx


/-- An entry (i,a) contributes a*i copies of log(⌊n/i⌋!). -/
private abbrev Blocks := List (ℕ × ℕ)
private def remSum (u : ℕ) : Blocks → ℕ
  | [] => 0
  | (i,a)::xs => u%i*a + remSum u xs
private def weight : Blocks → ℕ
  | [] => 0
  | (_,a)::xs => a + weight xs
private def mass : Blocks → ℕ
  | [] => 0
  | (i,a)::xs => i*a + mass xs
private def good (xs : Blocks) := xs.all (fun t => decide (1 ≤ t.1 ∧ t.1 ≤ 260))
private def binaryExponents : List ℕ := [0, 0, 65536, 103872, 131072, 152169, 169408, 183982, 196608, 207744, 217705, 226717, 234944, 242512, 249518, 256041, 262144, 267875, 273280, 278392, 283241, 287854, 292253, 296456, 300480, 304339, 308048, 311616, 315054, 318372, 321577, 324678, 327680, 330589, 333411, 336152, 338816, 341406, 343928, 346384, 348777, 351112, 353390, 355615, 357789, 359914, 361992, 364025, 366016, 367965, 369875, 371748, 373584, 375384, 377152, 378887, 380590, 382264, 383908, 385524, 387113, 388676, 390214, 391727, 393216, 394681, 396125, 397547, 398947, 400328, 401688, 403029, 404352, 405656, 406942, 408211, 409464, 410700, 411920, 413124, 414313, 415488, 416648, 417794, 418926, 420045, 421151, 422244, 423325, 424393, 425450, 426494, 427528, 428550, 429561, 430562, 431552, 432531, 433501, 434461, 435411, 436352, 437284, 438206, 439120, 440024, 440920, 441808, 442688, 443559, 444423, 445278, 446126, 446967, 447800, 448626, 449444, 450256, 451060, 451858, 452649, 453434, 454212, 454984, 455750, 456509, 457263, 458010, 458752, 459487, 460217, 460942, 461661, 462374, 463083, 463786, 464483, 465176, 465864, 466546, 467224, 467897, 468565, 469229, 469888, 470542, 471192, 471837, 472478, 473115, 473747, 474376, 475000, 475620, 476236, 476848, 477456, 478060, 478660, 479257, 479849, 480438, 481024, 481606, 482184, 482759, 483330, 483898, 484462, 485024, 485581, 486136, 486687, 487235, 487780, 488322, 488861, 489396, 489929, 490459, 490986, 491509, 492030, 492548, 493064, 493576, 494086, 494593, 495097, 495599, 496098, 496594, 497088, 497579, 498067, 498553, 499037, 499518, 499997, 500473, 500947, 501419, 501888, 502355, 502820, 503282, 503742, 504200, 504656, 505109, 505560, 506009, 506456, 506901, 507344, 507785, 508224, 508661, 509095, 509528, 509959, 510387, 510814, 511239, 511662, 512083, 512503, 512920, 513336, 513750, 514162, 514572, 514980, 515387, 515792, 516195, 516596, 516996, 517394, 517791, 518185, 518579, 518970, 519360, 519748, 520135, 520520, 520904, 521286, 521666, 522045, 522423, 522799, 523173, 523546, 523917, 524288, 524656, 525023, 525389, 525753]
private def lg (i : ℕ) := binaryExponents[i]?.getD 0
private def encloses (i : ℕ) := decide (2^lg i ≤ i^65536 ∧ i^65536 < 2^(lg i + 1))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
private lemma enclosed : (List.range 260).all (fun j => encloses (j+1)) = true := by
  decide +kernel
private def tally : Blocks → ℕ
  | [] => 0
  | (i,a)::xs => lg i * a + tally xs
private noncomputable def logs (n : ℕ) : Blocks → ℝ
  | [] => 0
  | (i,a)::xs => (i:ℝ) * a * F (n/i) + logs n xs

private lemma remBound (u : ℕ) (xs : Blocks) (h : good xs = true) : remSum u xs ≤ mass xs := by
  induction xs with
  | nil => exact le_rfl
  | cons t xs ih =>
    rcases t with ⟨i,a⟩
    simp only [good, List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact Nat.add_le_add (Nat.mul_le_mul_right a (Nat.mod_lt _ h.1.1).le) (ih h.2)

private lemma logs_eq (n : ℕ) (xs : Blocks) (h : good xs = true) :
    logs n xs = ∑ d ∈ Icc 0 n, Λ d * ((↑(n/d):ℝ) * weight xs - remSum (n/d) xs) := by
  induction xs with
  | nil => simp [logs,weight,remSum]
  | cons t xs ih =>
    rcases t with ⟨i,a⟩
    simp only [good, List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [logs,ih h.2,factor_sum n _ (Nat.div_le_self n i),mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [Nat.div_div_eq_div_mul,mul_comm i d,← Nat.div_div_eq_div_mul,weight,remSum]
    push_cast
    have he : (i:ℝ) * ↑(n/d/i) + ↑(n/d%i) = ↑(n/d) := by exact_mod_cast Nat.div_add_mod _ _
    linear_combination (Λ d * a) * he

private lemma weighted_upper (n : ℕ) (xs ys : Blocks) (hx : good xs = true) (hy : good ys = true)
    (he : weight xs = weight ys) (A B R : ℕ)
    (chk : ((List.range 3200).all fun i =>
      decide (remSum (i+1) ys + A ≤ remSum (i+1) xs + B)) = true)
    (hr : mass ys + A ≤ B + R) :
    logs n xs - logs n ys ≤ (B - (A:ℝ)) * ψ n + R * (1.39 * (n:ℝ) / 3200) := by
  have hsub : Icc 0 (n/3200) = (Icc 0 n).filter (· ≤ n/3200) := by
    ext d
    simp
    omega
  have tail : ψ (↑(n/3200) : ℝ) ≤ 1.39 * (n:ℝ) / 3200 := by
    have h : (↑(n/3200) : ℝ) * 3200 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 3200
    linarith [rough (n/3200)]
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg R)))
  rw [logs_eq n xs hx,logs_eq n ys hy,he,← sum_sub_distrib,
      psi_eq_sum_Icc,psi_eq_sum_Icc,Nat.floor_natCast,Nat.floor_natCast,hsub,
      sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  by_cases hd' : d = 0
  · simp [hd']
  have hl : 1 ≤ n/d := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using (mem_Icc.mp hd).2)
  split
  · have h : remSum (n/d) ys + A ≤ remSum (n/d) xs + B + R := by
      have := remBound (n/d) ys hy
      omega
    have ht : (remSum (n/d) ys : ℝ) + A ≤ remSum (n/d) xs + (B:ℝ) + R := by exact_mod_cast h
    linear_combination Λ d * ht
  next h =>
    have hm : n/d < 3200 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      rw [mul_comm]
      exact lt_of_not_ge (fun h' => h ((Nat.le_div_iff_mul_le (by decide)).mpr h'))
    have hc := of_decide_eq_true (List.all_eq_true.mp chk (n/d-1) (List.mem_range.mpr (by omega)))
    rw [Nat.sub_add_cancel hl] at hc
    have ht : (remSum (n/d) ys : ℝ) + A ≤ remSum (n/d) xs + (B:ℝ) := by exact_mod_cast hc
    rw [mul_zero]
    linear_combination Λ d * ht

private lemma lg_bound {i : ℕ} (hi : 0 < i) (hit : i ≤ 260) :
    lg i * Real.log 2 ≤ 65536 * Real.log (i:ℝ) ∧
    65536 * Real.log (i:ℝ) ≤ (lg i + (1:ℝ)) * Real.log 2 := by
  have h := List.all_eq_true.mp enclosed (i-1) (List.mem_range.mpr (by omega))
  change encloses (i-1+1) = true at h
  rw [Nat.sub_add_cancel hi, encloses, decide_eq_true_eq] at h
  have hl : (2:ℝ)^(lg i) ≤ (i:ℝ)^65536 := by exact_mod_cast h.1
  have hu : (i:ℝ)^65536 < (2:ℝ)^(lg i + 1) := by exact_mod_cast h.2
  have hlo := Real.log_le_log (by positivity) hl
  have hhi := Real.log_le_log (by positivity) hu.le
  rw [Real.log_pow,Real.log_pow] at hlo hhi
  push_cast at hlo hhi
  exact ⟨hlo,hhi⟩

private lemma piece {n i : ℕ} (hi : 0 < i) (hit : i ≤ 260) (hin : i ≤ n) :
    n * (Real.log n - 1) - n * (lg i + (1:ℝ)) * Real.log 2 / 65536 - i * (Real.log n + 1) ≤
      i * F (n/i) ∧
    i * F (n/i) ≤ n * (Real.log n - 1) - n * (lg i:ℝ) * Real.log 2 / 65536 + i * (Real.log n + 1) := by
  have h : (0:ℝ) < i := by positivity
  have hn : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le hi hin
  have h1 : 1 ≤ (n:ℝ) / i := by rw [le_div_iff₀ h,one_mul]; exact_mod_cast hin
  have h2 : (n:ℝ) / i ≤ n :=
    div_le_self hn.le (by exact_mod_cast hi)
  obtain ⟨l,u⟩ := T_bounds h1
  have lt := Real.log_le_log (by positivity) h2
  have hT : T ((n:ℝ)/i) = F (n/i) := by
    unfold T F
    rw [floor_div_nat hn.le, Nat.floor_natCast]
  rw [hT] at l u
  obtain ⟨hl,hu⟩ := lg_bound hi hit
  have he : (i:ℝ) * ((n:ℝ)/i * Real.log ((n:ℝ)/i) - (n:ℝ)/i) = n*(Real.log n - 1) - n*Real.log i := by
    rw [Real.log_div hn.ne' h.ne']
    field_simp
    ring
  constructor
  · linear_combination (i:ℝ) * l + (i:ℝ) * lt + (n:ℝ)/65536 * hu - he + h.le
  · linear_combination (i:ℝ) * u + (i:ℝ) * lt + (n:ℝ)/65536 * hl + he

private theorem logs_bounds {n : ℕ} (hn : 260 ≤ n) (xs : Blocks) (hx : good xs = true) :
    n*(Real.log n - 1) * weight xs - n * ((tally xs:ℝ) + weight xs) * Real.log 2 / 65536 -
      mass xs * (Real.log n + 1) ≤ logs n xs ∧
    logs n xs ≤ n*(Real.log n - 1) * weight xs - n * (tally xs:ℝ) * Real.log 2 / 65536 +
      mass xs * (Real.log n + 1) := by
  induction xs with
  | nil => simp [weight,logs,mass,tally]
  | cons t xs ih =>
    rcases t with ⟨i,a⟩
    simp only [good,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hx
    obtain ⟨l,u⟩ := piece hx.1.1 hx.1.2 (hx.1.2.trans hn)
    obtain ⟨l',u'⟩ := ih hx.2
    rw [weight,logs,mass,tally]
    push_cast
    constructor
    · linear_combination (a:ℝ) * l + l'
    · linear_combination (a:ℝ) * u + u'
private def posU : List (ℕ × ℕ) := [(2, 5000000000), (3, 3333333333), (5, 2000000000), (7, 1428571429), (11, 909090909), (13, 572286819), (17, 588235294), (19, 431018546), (20, 18135652), (23, 259915473), (24, 167581005), (29, 299735499), (30, 376922351), (31, 115548960), (37, 27450550), (41, 213609594), (42, 172233350), (43, 51441050), (44, 34046911), (45, 98530157), (47, 15600328), (50, 511848), (53, 18715337), (56, 5078736), (59, 75116798), (61, 30373600), (63, 4661202), (66, 50322343), (67, 27227133), (68, 32319503), (70, 106281838), (72, 19515677), (73, 17646747), (76, 27485115), (78, 14815088), (79, 10896920), (81, 26738732), (97, 8933529), (99, 3025610), (100, 6916669), (102, 33001272), (104, 1864241), (105, 40191704), (110, 17161529), (112, 10720068), (113, 95218), (114, 29234653), (116, 9318615), (117, 15249200), (118, 9703699), (119, 5474521), (138, 7810457), (142, 131278), (144, 9572036), (147, 14670754), (149, 14043798), (151, 10295515), (154, 11138811), (160, 6327283), (165, 10155817), (166, 9977584), (167, 1637365), (170, 8778805), (174, 22820696), (175, 10771713), (178, 31043988), (179, 15376529), (188, 3774998), (189, 20266368), (190, 28060656), (192, 2476226), (206, 14260067), (207, 5483395), (213, 20711180), (223, 15430427), (227, 10043297), (229, 8673651), (230, 3583557), (238, 6679602), (245, 16029495), (250, 1774739), (254, 5332761), (256, 1018528), (257, 3301272), (258, 4019049), (260, 1001690)]
private def negU : List (ℕ × ℕ) := [(1, 9999999992), (6, 1666666667), (10, 1000000000), (14, 531409189), (15, 666666667), (21, 407241211), (22, 454545455), (26, 286143409), (28, 91438263), (32, 8148223), (33, 100644685), (34, 294117647), (35, 285714286), (38, 144451960), (39, 29630177), (40, 9067826), (46, 89607439), (48, 29471296), (51, 66002544), (55, 67068889), (57, 101348869), (58, 149867750), (65, 7040890), (77, 32727304), (80, 9353559), (82, 58063344), (83, 5653942), (85, 34609864), (87, 45641392), (88, 4707986), (89, 17329751), (90, 54627867), (93, 18533492), (94, 31287012), (95, 65017259), (96, 22411749), (98, 15153641), (106, 7803828), (108, 10997524), (109, 16544466), (115, 1950287), (123, 23916157), (133, 12330358), (140, 1187909), (155, 11232208), (163, 2858331), (164, 6561760), (177, 49314052), (194, 2145270), (199, 925699), (203, 14390278), (210, 32860241), (217, 2702793), (221, 24649993), (222, 4575092)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem testU : ((List.range 3200).all fun n =>
  decide (remSum (n+1) negU + 9999999128 ≤ remSum (n+1) posU + 0)) = true := by
  decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 2500000 in
private lemma sharpU (n : ℕ) (hn : 260 ≤ n) :
    ψ n ≤ 1.039 * n + 51 * (Real.log n + 1) := by
  have gposU : good posU = true := by decide +kernel
  have wposU : weight posU = 17128357742 := by decide +kernel
  have mposU : mass posU = 255139872568 := by decide +kernel
  have tposU : tally posU = 2913950601578971 := by decide +kernel
  have gnegU : good negU = true := by decide +kernel
  have wnegU : weight negU = 17128357742 := by decide +kernel
  have mnegU : mass negU = 209136221958 := by decide +kernel
  have tnegU : tally negU = 1940990931108779 := by decide +kernel
  have he : weight posU = weight negU := wposU.trans wnegU.symm
  have l := (logs_bounds hn posU gposU).1
  have r := (logs_bounds hn negU gnegU).2
  have hh := weighted_upper n posU negU gposU gnegU he
    9999999128 0 219136221086 testU (by rw [mnegU])
  rw [wposU, mposU, tposU] at l
  rw [wnegU, mnegU, tnegU] at r
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hl := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (show 1 ≤ n by omega))
  have hu := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hn'
  have hd := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hn'
  push_cast at hh l r
  linarith only [l,r,hh,hl,hn',hu,hd]


private lemma pi_next (x : ℕ) :
    (x+1).primeCounting = x.primeCounting + if (x+1).Prime then 1 else 0 := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ]
  split
  · rw [card_insert_of_notMem (show x+1 ∉ x.primesLE from Nat.notMem_primesBelow _)]
  simp

private def wheel : ℕ := 0x1671cd96f1bffeb25a52b5e898695a0d558bb93a01fae6e0725b74c9fcbb9afee89df0cc106cdbd5d604041cd96139bea4a00e1d918c5edd3a379f950d3730e18a31a955f207e9bac0f0f6f8d7f756e62ca7d137c0be3724542078581129e13bc156a9349c6a62ce9f830cae97031b8eca9100bb2827ede5c0ba36db1ab7374e8ce1a646c252dc775502ddeb1f7d9bbee016d48706b0a8493aedc19fc58104201d6ab55808fef926316c4faf5329c92e50f19b378002471379b6d48eaea992c81206f8d7bee04a9a82b876adb6b823c88b1cdfdd32d3c33078b91b6e3ca3b1bc54fd2b17a8c62a4b4039e9fbfd031f4cbb6291342061482b55d396c82496f3e911760d6afe182209682d99d8e3c436d7742c735a2413c8f641da232516e15ac8251a06e290d9eb68005fc7c5b9859633794640bee727e951718649c1650a380821036563bd03c3519e939bd2f25a6d9a731c6ac7d5ce8e14e85286d367952dc35b964202a153b1d3b67a9f193a3855ba6f44bcc4443d79abacd8d48e256b65a3c20bbece65a374b1e1fdacca37079f64c6b58897efbb7657da32fd3ca70113c75419711fa576ffb760898c6ac8caaff60b85436265269a7f07d02aa2236f96a255d914bc79e65a75b2462516b9ec41f0f4b5cac713c27e1036225b69a44ca85d7326ff04bb63e5cd0ac317ac549e47bf01dbca2fe979819942efa83154d877216ec221172b1e09a5bc16489fb065d644c1ea9910ac944ef0ae21620869973c3cc85f41697d418f56a1963cbabb0ec5c4f32f6f2946757d1e1558e93c5e948862f7914984a9ed405fe5e24fab78d4c2f3710edc3d5142c91dc4483abaec171d2c952b1e842eb6c456abdad0d1eb42b33c3e6287b4b6fa6209b4ce07672f5d7068f409c713d4e771426c26dff97d82382aa75eaec6db02c8349090b96784edbe80a10953156c58a10426582465cf25c7cd39af72f140957a48ca0de1710bc850e83c3e193b942b899c0c523505d5d477e081d4269a4538c5bf0bddc8e0eec6c97c804786f178758ad8a741d0fb9c943d1730f25876cfb5f297a3572eb9c8204b7b7833542625b0f51a2988203cb79c2b26d08d99feeca82cc3b54b6a5523fbe341d534e4f6a9d098e6c2e1d3beefb50de248f0d85a68e9d404d449c85f7149c68bc3925fb63869d39418243b78d693397ed9a8e530346707c9f45ec8c528cffb3b740343eab47b33716a0f9a8b9979ead8ab7d82811a0323ceb120a8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 5000 in
private lemma factorial_check : wheel = (954:ℕ).factorial := by decide +kernel

private def little : ℕ := 10333147966386144929666651337523200000000

private def tick (q : ℕ) : Bool :=
  if Nat.ble q 954 then
    if Nat.ble q 35 then decide q.Prime else Nat.beq (Nat.gcd q little) 1
  else Nat.beq (Nat.gcd q wheel) 1

private lemma precise (q b v : ℕ) (hb : 1 ≤ b) (hw : v = b.factorial) (hy : b < q)
    (hq : q ≤ b*b) : Nat.beq (Nat.gcd q v) 1 ↔ q.Prime := by
  rw [hw]
  constructor
  · intro h
    have hg := Nat.eq_of_beq_eq_true h
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro d h₁ h₂ hd
    have h : Nat.sqrt q < b+1 := Nat.sqrt_lt.mpr (by nlinarith)
    have ht : d ∣ 1 := hg ▸ Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (by omega))
    have := Nat.le_of_dvd (by omega : 0 < 1) ht
    omega
  intro hp
  have h := hp.coprime_iff_not_dvd.mpr (mt hp.dvd_factorial.mp hy.not_ge)
  rw [h.gcd_eq_one]
  exact Nat.beq_refl _

private lemma tick_ok (q : ℕ) (hq : q ≤ 910116) : tick q ↔ q.Prime := by
  simp only [tick,Nat.ble_eq]
  split_ifs
  · exact decide_eq_true_iff
  · exact precise q 35 little (by decide) (by decide +kernel) (by omega) (by omega)
  exact precise q 954 wheel (by decide) factorial_check (by omega) hq

private def count : ℕ → ℕ → ℕ → ℕ
  | 0,_,u => u
  | n+1,x,u => count n (x+1) (u+(tick (x+1)).toNat)

private lemma counted (x n : ℕ) (h : x+n ≤ 910116) :
    (x+n).primeCounting = count n x x.primeCounting := by
  induction n generalizing x with
  | zero => simp [count]
  | succ n ih =>
    rw [show x+(n+1) = x+1+n by omega, ih (x+1) (by omega), count, pi_next]
    have ht := tick_ok (x+1) (by omega)
    cases he : tick (x+1) <;> simp_all [Bool.toNat]

-- All 300 pairs (a, π(a²)) for 301 ≤ a ≤ 600, sorted by strictly increasing π(a²)/a².
private def sortedBook : List (ℕ × ℕ) := [
  (600,30757),(599,30667),(598,30568),(597,30482),(595,30294),(596,30397),(594,30201),(593,30103),(592,30010),
  (591,29914),(590,29827),(589,29731),(588,29636),(587,29544),(586,29454),(585,29361),(584,29269),(583,29178),
  (582,29096),(581,29001),(580,28904),(579,28818),(578,28725),(577,28632),(576,28546),(575,28453),(574,28361),
  (573,28274),(572,28176),(571,28092),(570,27996),(569,27903),(568,27820),(567,27729),(564,27445),(565,27543),
  (566,27641),(563,27356),(562,27261),(561,27177),(560,27082),(559,26992),(558,26906),(557,26820),(556,26734),
  (555,26646),(554,26565),(552,26380),(553,26476),(550,26193),(551,26290),(549,26112),(548,26020),(547,25936),
  (546,25855),(545,25775),(544,25684),(543,25602),(542,25516),(541,25438),(540,25356),(539,25267),(538,25182),
  (537,25089),(536,25018),(535,24933),(533,24760),(534,24856),(532,24684),(530,24507),(531,24601),(529,24421),
  (528,24341),(527,24258),(526,24179),(525,24091),(524,24000),(523,23925),(522,23849),(521,23760),(520,23676),
  (519,23594),(517,23415),(518,23511),(516,23332),(515,23247),(514,23168),(513,23079),(512,23000),(511,22925),
  (510,22845),(509,22765),(508,22679),(507,22599),(506,22529),(505,22441),(504,22363),(503,22282),(501,22115),
  (502,22204),(500,22044),(498,21876),(499,21964),(497,21799),(496,21714),(495,21634),(494,21549),(493,21470),
  (492,21395),(491,21310),(490,21231),(489,21150),(488,21068),(487,20997),(486,20919),(485,20851),(484,20768),
  (483,20694),(482,20621),(481,20548),(479,20385),(478,20301),(480,20476),(477,20224),(476,20148),(475,20074),
  (474,19993),(473,19918),(472,19836),(471,19765),(470,19688),(468,19530),(469,19614),(467,19451),(466,19373),
  (465,19304),(464,19231),(463,19157),(462,19084),(461,19012),(460,18942),(459,18866),(458,18784),(457,18707),
  (456,18627),(455,18549),(454,18475),(453,18399),(452,18324),(451,18259),(450,18185),(449,18108),(448,18038),
  (447,17969),(446,17897),(445,17823),(444,17746),(443,17678),(442,17607),(441,17531),(440,17463),(439,17388),
  (438,17317),(437,17243),(436,17175),(435,17097),(434,17027),(433,16964),(432,16886),(430,16735),(431,16813),
  (429,16667),(428,16594),(427,16522),(426,16449),(425,16393),(424,16318),(422,16165),(423,16242),(421,16104),
  (419,15953),(420,16030),(418,15894),(417,15823),(416,15758),(415,15687),(414,15613),(413,15548),(412,15473),
  (411,15406),(410,15346),(409,15283),(408,15209),(407,15146),(406,15084),(405,15018),(403,14877),(404,14951),
  (402,14818),(401,14752),(400,14683),(399,14615),(398,14552),(397,14490),(396,14420),(395,14360),(394,14293),
  (393,14228),(392,14164),(391,14100),(389,13960),(390,14034),(388,13895),(386,13756),(387,13829),(385,13692),
  (384,13631),(383,13566),(382,13499),(381,13435),(380,13372),(379,13314),(378,13255),(377,13196),(376,13129),
  (375,13062),(374,12997),(373,12934),(372,12873),(371,12813),(369,12677),(368,12613),(370,12751),(367,12553),
  (366,12490),(365,12433),(364,12366),(363,12307),(362,12248),(361,12187),(360,12131),(359,12064),(358,11998),
  (357,11936),(356,11882),(355,11823),(354,11762),(353,11701),(352,11641),(351,11578),(350,11522),(349,11460),
  (348,11399),(347,11335),(346,11274),(345,11214),(344,11159),(343,11098),(342,11041),(340,10921),(341,10987),
  (339,10867),(338,10811),(336,10690),(337,10756),(335,10639),(334,10580),(333,10523),(332,10466),(331,10415),
  (330,10353),(329,10298),(328,10238),(326,10127),(327,10191),(325,10077),(324,10022),(323,9964),(322,9907),
  (321,9855),(320,9805),(319,9745),(318,9685),(317,9631),(316,9580),(315,9525),(314,9466),(313,9416),
  (312,9361),(311,9309),(310,9260),(309,9205),(308,9147),(307,9089),(306,9041),(305,8985),(304,8928),
  (303,8870),(302,8821),(301,8769)]

private def checkpoints : List (ℕ × ℕ) :=
  [(128,1900),(153,2607),(182,3551),(216,4821),(256,6542),(305,8985),
   (363,12307),(431,16813),(512,23000),(609,31587),(725,43491),(862,59746)]

private def checkpoint (a u : ℕ) : Bool :=
  checkpoints.all (fun p => if Nat.beq a p.1 then Nat.beq u p.2 else true)

private def goodRow (a u : ℕ) : Bool :=
  checkpoint a u &&
  if Nat.ble a 300 then
    if Nat.ble 2 a then Nat.blt (121 * (a * a)) (1250 * u) else true
  else if Nat.ble a 600 then
    sortedBook.contains (a, u)
  else
    Nat.blt (5000 * u) (427 * (a * a))

private def Interval (a u b v : ℕ) : Prop :=
  (a*a).primeCounting = u → (b*b).primeCounting = v ∧
    ∀ j, a < j → j ≤ b → goodRow j (j*j).primeCounting

private def verify (b v : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [],a,u => Nat.beq a b && Nat.beq u v
  | w::ts,a,u =>
    Nat.blt a 954 && Nat.beq (count (2*a+1) (a*a) u) w &&
    goodRow (a+1) w && verify b v ts (a+1) w

private lemma verified {a u b v : ℕ} {ts : List ℕ} (h : verify b v ts a u) :
    Interval a u b v := by
  induction ts generalizing a u with
  | nil =>
    rw [verify,Bool.and_eq_true] at h
    obtain ⟨rfl,rfl⟩ := And.intro (Nat.eq_of_beq_eq_true h.1) (Nat.eq_of_beq_eq_true h.2)
    exact fun he => ⟨he, fun j hj hj' => by omega⟩
  | cons w ts ih =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨⟨⟨ha,hw⟩,hg⟩,ht⟩ := h
    have hle : a+1 ≤ 954 := Nat.ble_eq.mp ha
    have hm := Nat.mul_le_mul hle hle
    have he : (a+1)*(a+1) = a*a+(2*a+1) := by ring
    intro hu
    have hz : ((a+1)*(a+1)).primeCounting = w := by
      rw [he,counted _ _ (he ▸ hm),hu]
      exact Nat.eq_of_beq_eq_true hw
    obtain ⟨h₁,h₂⟩ := ih ht hz
    refine ⟨h₁,fun j hj ht => ?_⟩
    rcases (show a+1 ≤ j from hj).eq_or_lt with rfl|hl
    · rwa [hz]
    exact h₂ j hl ht

private lemma chain {a u b v c w : ℕ} (h₁ : Interval a u b v) (h₂ : Interval b v c w) :
    Interval a u c w := by
  intro h
  obtain ⟨hv,hv'⟩ := h₁ h
  obtain ⟨hw,hw'⟩ := h₂ hv
  exact ⟨hw,fun j hj hj' => if ht : j ≤ b then hv' j hj ht else hw' j (by omega) hj'⟩

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval0 : Interval 0 0 154 2637 :=
  verified (ts := [0,2,4,6,9,11,15,18,22,25,30,34,39,44,48,54,61,66,72,78,85,92,99,105,114,122,129,137,146,154,162,172,181,191,200,210,219,228,240,251,263,274,283,295,306,319,329,342,357,367,378,393,409,421,434,445,457,474,487,503,519,532,549,564,578,594,609,624,641,654,675,690,705,722,739,757,779,793,811,834,847,867,886,906,923,939,960,982,1000,1018,1038,1058,1077,1100,1121,1142,1163,1185,1208,1229,1252,1274,1294,1315,1336,1357,1381,1400,1423,1447,1471,1498,1523,1547,1572,1594,1617,1646,1667,1686,1715,1743,1766,1796,1821,1848,1877,1900,1924,1948,1976,2004,2032,2057,2088,2118,2141,2163,2190,2223,2248,2281,2310,2334,2366,2392,2426,2456,2489,2515,2547,2580,2607,2637]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval154 : Interval 154 2637 218 4899 :=
  verified (ts := [2672,2702,2729,2757,2788,2818,2851,2883,2915,2951,2980,3010,3043,3076,3107,3145,3178,3211,3241,3274,3302,3338,3377,3407,3436,3476,3512,3551,3585,3625,3656,3695,3731,3765,3795,3834,3868,3908,3945,3986,4018,4052,4089,4127,4164,4203,4236,4271,4313,4352,4396,4436,4480,4515,4551,4589,4627,4669,4707,4743,4781,4821,4857,4899]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval218 : Interval 218 4899 267 7057 :=
  verified (ts := [4942,4978,5022,5065,5106,5152,5191,5229,5274,5318,5356,5397,5442,5483,5522,5570,5611,5652,5698,5743,5792,5835,5882,5926,5968,6018,6059,6101,6147,6186,6232,6275,6320,6365,6414,6454,6495,6542,6595,6636,6684,6735,6783,6823,6869,6910,6960,7007,7057]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval267 : Interval 267 7057 308 9147 :=
  verified (ts := [7108,7161,7206,7252,7300,7351,7399,7450,7499,7544,7594,7650,7694,7743,7789,7842,7891,7950,7999,8053,8103,8152,8198,8251,8303,8354,8405,8452,8506,8555,8600,8657,8713,8769,8821,8870,8928,8985,9041,9089,9147]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval308 : Interval 308 9147 344 11159 :=
  verified (ts := [9205,9260,9309,9361,9416,9466,9525,9580,9631,9685,9745,9805,9855,9907,9964,10022,10077,10127,10191,10238,10298,10353,10415,10466,10523,10580,10639,10690,10756,10811,10867,10921,10987,11041,11098,11159]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval344 : Interval 344 11159 377 13196 :=
  verified (ts := [11214,11274,11335,11399,11460,11522,11578,11641,11701,11762,11823,11882,11936,11998,12064,12131,12187,12248,12307,12366,12433,12490,12553,12613,12677,12751,12813,12873,12934,12997,13062,13129,13196]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval377 : Interval 377 13196 407 15146 :=
  verified (ts := [13255,13314,13372,13435,13499,13566,13631,13692,13756,13829,13895,13960,14034,14100,14164,14228,14293,14360,14420,14490,14552,14615,14683,14752,14818,14877,14951,15018,15084,15146]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval407 : Interval 407 15146 435 17097 :=
  verified (ts := [15209,15283,15346,15406,15473,15548,15613,15687,15758,15823,15894,15953,16030,16104,16165,16242,16318,16393,16449,16522,16594,16667,16735,16813,16886,16964,17027,17097]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval435 : Interval 435 17097 461 19012 :=
  verified (ts := [17175,17243,17317,17388,17463,17531,17607,17678,17746,17823,17897,17969,18038,18108,18185,18259,18324,18399,18475,18549,18627,18707,18784,18866,18942,19012]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval461 : Interval 461 19012 486 20919 :=
  verified (ts := [19084,19157,19231,19304,19373,19451,19530,19614,19688,19765,19836,19918,19993,20074,20148,20224,20301,20385,20476,20548,20621,20694,20768,20851,20919]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval486 : Interval 486 20919 510 22845 :=
  verified (ts := [20997,21068,21150,21231,21310,21395,21470,21549,21634,21714,21799,21876,21964,22044,22115,22204,22282,22363,22441,22529,22599,22679,22765,22845]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval510 : Interval 510 22845 533 24760 :=
  verified (ts := [22925,23000,23079,23168,23247,23332,23415,23511,23594,23676,23760,23849,23925,24000,24091,24179,24258,24341,24421,24507,24601,24684,24760]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval533 : Interval 533 24760 555 26646 :=
  verified (ts := [24856,24933,25018,25089,25182,25267,25356,25438,25516,25602,25684,25775,25855,25936,26020,26112,26193,26290,26380,26476,26565,26646]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval555 : Interval 555 26646 576 28546 :=
  verified (ts := [26734,26820,26906,26992,27082,27177,27261,27356,27445,27543,27641,27729,27820,27903,27996,28092,28176,28274,28361,28453,28546]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval576 : Interval 576 28546 596 30397 :=
  verified (ts := [28632,28725,28818,28904,29001,29096,29178,29269,29361,29454,29544,29636,29731,29827,29914,30010,30103,30201,30294,30397]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval596 : Interval 596 30397 615 32157 :=
  verified (ts := [30482,30568,30667,30757,30835,30940,31033,31126,31221,31324,31417,31497,31587,31675,31774,31864,31973,32069,32157]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval615 : Interval 615 32157 634 33996 :=
  verified (ts := [32255,32349,32442,32538,32637,32736,32830,32917,33013,33118,33216,33326,33427,33525,33613,33713,33813,33910,33996]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval634 : Interval 634 33996 652 35787 :=
  verified (ts := [34094,34193,34286,34373,34478,34579,34681,34786,34875,34978,35083,35174,35278,35383,35483,35578,35684,35787]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval652 : Interval 652 35787 670 37619 :=
  verified (ts := [35880,35977,36075,36183,36287,36398,36503,36615,36714,36806,36903,37011,37115,37227,37339,37430,37525,37619]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval670 : Interval 670 37619 687 39387 :=
  verified (ts := [37728,37837,37933,38030,38136,38236,38337,38442,38538,38629,38734,38853,38950,39053,39164,39275,39387]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval687 : Interval 687 39387 704 41202 :=
  verified (ts := [39485,39596,39715,39809,39921,40026,40132,40243,40348,40433,40542,40654,40766,40874,40978,41084,41202]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval704 : Interval 704 41202 720 42938 :=
  verified (ts := [41306,41412,41527,41643,41737,41840,41957,42065,42169,42275,42385,42486,42602,42701,42820,42938]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval720 : Interval 720 42938 736 44699 :=
  verified (ts := [43048,43157,43274,43378,43491,43610,43715,43823,43934,44045,44155,44256,44381,44483,44588,44699]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval736 : Interval 736 44699 752 46487 :=
  verified (ts := [44813,44921,45030,45137,45251,45364,45481,45589,45704,45805,45922,46029,46158,46257,46369,46487]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval752 : Interval 752 46487 767 48233 :=
  verified (ts := [46596,46706,46821,46940,47064,47173,47287,47406,47520,47631,47753,47869,47982,48100,48233]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval767 : Interval 767 48233 782 49968 :=
  verified (ts := [48340,48446,48561,48680,48801,48916,49030,49145,49262,49377,49501,49613,49733,49857,49968]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval782 : Interval 782 49968 797 51730 :=
  verified (ts := [50086,50203,50327,50458,50568,50685,50799,50916,51035,51145,51256,51367,51489,51609,51730]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval797 : Interval 797 51730 811 53397 :=
  verified (ts := [51854,51967,52074,52192,52306,52431,52553,52676,52798,52913,53037,53156,53275,53397]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval811 : Interval 811 53397 825 55114 :=
  verified (ts := [53514,53645,53761,53886,54013,54129,54244,54367,54495,54614,54738,54858,54979,55114]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval825 : Interval 825 55114 839 56836 :=
  verified (ts := [55234,55356,55477,55602,55729,55851,55969,56100,56222,56350,56465,56585,56707,56836]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval839 : Interval 839 56836 853 58608 :=
  verified (ts := [56969,57097,57225,57356,57482,57605,57726,57848,57963,58090,58225,58355,58479,58608]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval853 : Interval 853 58608 866 60236 :=
  verified (ts := [58733,58858,58986,59113,59248,59372,59502,59622,59746,59862,59981,60105,60236]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval866 : Interval 866 60236 879 61929 :=
  verified (ts := [60364,60490,60629,60749,60872,61008,61145,61269,61408,61539,61670,61802,61929]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval879 : Interval 879 61929 892 63632 :=
  verified (ts := [62061,62182,62313,62444,62578,62705,62838,62968,63105,63229,63363,63498,63632]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval892 : Interval 892 63632 905 65335 :=
  verified (ts := [63768,63894,64040,64162,64288,64432,64547,64683,64820,64950,65077,65215,65335]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval905 : Interval 905 65335 918 67090 :=
  verified (ts := [65479,65616,65755,65895,66032,66156,66296,66436,66557,66692,66824,66950,67090]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval918 : Interval 918 67090 930 68707 :=
  verified (ts := [67230,67353,67488,67626,67761,67886,68018,68163,68294,68436,68578,68707]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval930 : Interval 930 68707 942 70361 :=
  verified (ts := [68848,68991,69134,69264,69389,69537,69669,69813,69957,70089,70221,70361]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval942 : Interval 942 70361 954 72035 :=
  verified (ts := [70503,70633,70774,70913,71052,71194,71319,71454,71583,71727,71879,72035]) (by decide +kernel)

private lemma combined : Interval 0 0 954 72035 := by
  apply chain interval0
  apply chain interval154
  apply chain interval218
  apply chain interval267
  apply chain interval308
  apply chain interval344
  apply chain interval377
  apply chain interval407
  apply chain interval435
  apply chain interval461
  apply chain interval486
  apply chain interval510
  apply chain interval533
  apply chain interval555
  apply chain interval576
  apply chain interval596
  apply chain interval615
  apply chain interval634
  apply chain interval652
  apply chain interval670
  apply chain interval687
  apply chain interval704
  apply chain interval720
  apply chain interval736
  apply chain interval752
  apply chain interval767
  apply chain interval782
  apply chain interval797
  apply chain interval811
  apply chain interval825
  apply chain interval839
  apply chain interval853
  apply chain interval866
  apply chain interval879
  apply chain interval892
  apply chain interval905
  apply chain interval918
  apply chain interval930
  exact interval942

private lemma row_good (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ 954) :
    goodRow j (j*j).primeCounting = true :=
  (combined (by simp)).2 j h1 h2

private lemma pi_954 : (910116 : ℕ).primeCounting = 72035 :=
  (combined (by simp)).1

private lemma low_band {n : ℕ} (h1 : 2 ≤ n) (h2 : n ≤ 300) :
    121 * (n * n) < 1250 * (n * n).primeCounting := by
  have h := row_good n (by omega) (by omega)
  simp only [goodRow, Bool.and_eq_true] at h
  have h2' := h.2
  rw [if_pos (Nat.ble_eq.mpr h2), if_pos (Nat.ble_eq.mpr h1)] at h2'
  exact Nat.ble_eq.mp h2'

private lemma mid_band {n : ℕ} (h1 : 300 < n) (h2 : n ≤ 600) :
    (n, (n * n).primeCounting) ∈ sortedBook := by
  have h := row_good n (by omega) (by omega)
  simp only [goodRow, Bool.and_eq_true] at h
  have h2' := h.2
  rw [if_neg (by rw [Nat.ble_eq]; omega), if_pos (Nat.ble_eq.mpr h2)] at h2'
  exact List.contains_iff_mem.mp h2'

private lemma high_band {n : ℕ} (h1 : 600 < n) (h2 : n ≤ 954) :
    5000 * (n * n).primeCounting < 427 * (n * n) := by
  have h := row_good n (by omega) h2
  simp only [goodRow, Bool.and_eq_true] at h
  have h2' := h.2
  rw [if_neg (by rw [Nat.ble_eq]; omega), if_neg (by rw [Nat.ble_eq]; omega)] at h2'
  exact Nat.ble_eq.mp h2'

private def sortedCheck : List (ℕ × ℕ) → Bool
  | (a, u) :: (b, v) :: rest =>
      Nat.blt 0 a && Nat.blt 0 b && Nat.blt (u * (b * b)) (v * (a * a)) &&
      sortedCheck ((b, v) :: rest)
  | _ => true

private lemma sortedBook_ok : sortedCheck sortedBook = true := by decide +kernel

private lemma sortedBook_bounds :
    sortedBook.all (fun t =>
      Nat.blt 0 t.1 &&
      Nat.ble (427 * (t.1 * t.1)) (5000 * t.2) &&
      Nat.blt (1250 * t.2) (121 * (t.1 * t.1))) = true := by
  decide +kernel

private lemma mid_bounds {a u : ℕ} (ha : (a, u) ∈ sortedBook) :
    0 < a ∧ 427 * (a * a) ≤ 5000 * u ∧ 1250 * u < 121 * (a * a) := by
  have h := List.all_eq_true.mp sortedBook_bounds _ ha
  simp only [Bool.and_eq_true] at h
  exact ⟨Nat.ble_eq.mp h.1.1, Nat.ble_eq.mp h.1.2, Nat.ble_eq.mp h.2⟩

private lemma sortedCheck_pairwise : ∀ l : List (ℕ × ℕ),
    sortedCheck l = true →
    l.Pairwise (fun x y => (x.2 : ℚ) / (x.1 : ℚ) ^ 2 < (y.2 : ℚ) / (y.1 : ℚ) ^ 2)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | x :: y :: rest, h => by
    simp only [sortedCheck, Bool.and_eq_true] at h
    have hx0 : (0 : ℚ) < (x.1 : ℚ) := by exact_mod_cast Nat.ble_eq.mp h.1.1.1
    have hy0 : (0 : ℚ) < (y.1 : ℚ) := by exact_mod_cast Nat.ble_eq.mp h.1.1.2
    have hxy : (x.2 : ℚ) / (x.1 : ℚ) ^ 2 < (y.2 : ℚ) / (y.1 : ℚ) ^ 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      simp only [pow_two]
      exact_mod_cast Nat.ble_eq.mp h.1.2
    have ih := sortedCheck_pairwise (y :: rest) h.2
    refine List.Pairwise.cons ?_ ih
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hxy
    · exact hxy.trans ((List.pairwise_cons.mp ih).1 z hz')

private lemma no_repeat {a u b v : ℕ} (ha : (a, u) ∈ sortedBook) (hb : (b, v) ∈ sortedBook)
    (he : u * (b * b) = v * (a * a)) : a = b := by
  have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (mid_bounds ha).1
  have hb0 : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (mid_bounds hb).1
  have heq : (u : ℚ) / (a : ℚ) ^ 2 = (v : ℚ) / (b : ℚ) ^ 2 := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    simp only [pow_two]
    exact_mod_cast he
  have hp := sortedCheck_pairwise sortedBook sortedBook_ok
  have hne : ∀ {l : List (ℕ × ℕ)},
      l.Pairwise (fun x y => (x.2 : ℚ) / (x.1 : ℚ) ^ 2 < (y.2 : ℚ) / (y.1 : ℚ) ^ 2) →
      ∀ {x y : ℕ × ℕ}, x ∈ l → y ∈ l →
      (x.2 : ℚ) / (x.1 : ℚ) ^ 2 = (y.2 : ℚ) / (y.1 : ℚ) ^ 2 → x = y := by
    intro l
    induction l with
    | nil => intro _ x _ hx; cases hx
    | cons z zs ih =>
      intro hpl x y hx hy hxy
      obtain ⟨hz, hzs⟩ := List.pairwise_cons.mp hpl
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact False.elim ((hz y hy').ne hxy)
      · exact False.elim ((hz x hx').ne hxy.symm)
      · exact ih hzs hx' hy' hxy
  exact congrArg Prod.fst (hne hp ha hb heq)

private lemma psi_nonneg (x : ℕ) : 0 ≤ ψ (x : ℝ) := by
  rw [psi_eq_sum_Icc, Nat.floor_natCast]
  exact sum_nonneg fun _ _ => vonMangoldt_nonneg

private lemma psi_interval_lower {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((b.primeCounting - a.primeCounting : ℕ) : ℝ) * Real.log (a : ℝ) ≤
    ψ (b : ℝ) - ψ (a : ℝ) := by
  have hunion : Icc 0 b = Icc 0 a ∪ Ioc a b := by
    ext d; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 0 a) (Ioc a b) := by
    rw [Finset.disjoint_left]; intro d h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  have hsub : ψ (b : ℝ) - ψ (a : ℝ) = ∑ d ∈ Ioc a b, Λ d := by
    rw [psi_eq_sum_Icc, psi_eq_sum_Icc, Nat.floor_natCast, Nat.floor_natCast,
      hunion, sum_union hdisj]
    ring
  rw [hsub]
  let P := (Ioc a b).filter Nat.Prime
  have hPsub : P ⊆ Ioc a b := filter_subset _ _
  have hPcard : P.card = b.primeCounting - a.primeCounting := by
    have hpu : b.primesLE = a.primesLE ∪ P := by
      ext p
      simp only [P, mem_union, mem_filter, mem_Ioc, Nat.mem_primesLE]
      constructor
      · intro ⟨hp1, hp2⟩
        by_cases hpa : p ≤ a
        · exact Or.inl ⟨hpa, hp2⟩
        · exact Or.inr ⟨⟨by omega, hp1⟩, hp2⟩
      · rintro (⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩)
        · exact ⟨h1.trans hab, h2⟩
        · exact ⟨h1, h2⟩
    have hpdisj : Disjoint a.primesLE P := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [P, mem_filter, mem_Ioc, Nat.mem_primesLE] at h1 h2
      omega
    have hcard := congrArg Finset.card hpu
    rw [card_union_of_disjoint hpdisj, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting] at hcard
    omega
  calc
    ((b.primeCounting - a.primeCounting : ℕ) : ℝ) * Real.log (a : ℝ)
      = ∑ _p ∈ P, Real.log (a : ℝ) := by rw [sum_const, nsmul_eq_mul, hPcard]
    _ ≤ ∑ p ∈ P, Λ p := by
      refine sum_le_sum fun p hp => ?_
      have hpm := mem_filter.mp hp
      rw [vonMangoldt_apply_prime hpm.2]
      exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (mem_Ioc.mp hpm.1).1.le)
    _ ≤ ∑ d ∈ Ioc a b, Λ d :=
      sum_le_sum_of_subset_of_nonneg hPsub fun _ _ _ => vonMangoldt_nonneg

private lemma psi_sq_dyadic {a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hk : 2 ^ k ≤ a ^ 4) :
    (((b * b).primeCounting - (a * a).primeCounting : ℕ) : ℝ) * ((k : ℝ) / 2 * Real.log 2) ≤
    ψ ((b * b : ℕ) : ℝ) - ψ ((a * a : ℕ) : ℝ) := by
  have ha2 : 1 ≤ a * a := Nat.mul_le_mul ha ha
  have hab2 : a * a ≤ b * b := Nat.mul_le_mul hab hab
  have hpow : (2 : ℝ) ^ k ≤ ((a * a : ℕ) : ℝ) ^ 2 := by
    have : 2 ^ k ≤ (a * a) ^ 2 := by
      calc 2 ^ k ≤ a ^ 4 := hk
        _ = (a * a) ^ 2 := by ring
    exact_mod_cast this
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hlog' : (k : ℝ) / 2 * Real.log 2 ≤ Real.log ((a * a : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    linarith
  exact (mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg _)).trans (psi_interval_lower ha2 hab2)

private lemma cp_lookup {a u : ℕ} (hm : (a, u) ∈ checkpoints) (h1 : 1 ≤ a) (h2 : a ≤ 954) :
    (a * a).primeCounting = u := by
  have h := row_good a h1 h2
  simp only [goodRow, Bool.and_eq_true] at h
  have h2' := List.all_eq_true.mp h.1 (a, u) hm
  dsimp only at h2'
  rw [if_pos (Nat.beq_refl a)] at h2'
  exact Nat.eq_of_beq_eq_true h2'

private lemma psi_954_lower : (881237 : ℝ) ≤ ψ ((910116 : ℕ) : ℝ) := by
  have p128 : (128 * 128).primeCounting = 1900 := cp_lookup (by decide) (by norm_num) (by norm_num)
  have p153 : (153 * 153).primeCounting = 2607 := cp_lookup (by decide) (by norm_num) (by norm_num)
  have p182 : (182 * 182).primeCounting = 3551 := cp_lookup (by decide) (by norm_num) (by norm_num)
  have p216 : (216 * 216).primeCounting = 4821 := cp_lookup (by decide) (by norm_num) (by norm_num)
  have p256 : (256 * 256).primeCounting = 6542 := cp_lookup (by decide) (by norm_num) (by norm_num)
  have p305 : (305 * 305).primeCounting = 8985 := cp_lookup (by decide) (by norm_num) (by norm_num)
  have p363 : (363 * 363).primeCounting = 12307 := cp_lookup (by decide) (by norm_num) (by norm_num)
  have p431 : (431 * 431).primeCounting = 16813 := cp_lookup (by decide) (by norm_num) (by norm_num)
  have p512 : (512 * 512).primeCounting = 23000 := cp_lookup (by decide) (by norm_num) (by norm_num)
  have p609 : (609 * 609).primeCounting = 31587 := cp_lookup (by decide) (by norm_num) (by norm_num)
  have p725 : (725 * 725).primeCounting = 43491 := cp_lookup (by decide) (by norm_num) (by norm_num)
  have p862 : (862 * 862).primeCounting = 59746 := cp_lookup (by decide) (by norm_num) (by norm_num)
  have p954 : (954 * 954).primeCounting = 72035 := pi_954
  have s0 := psi_nonneg (128 * 128)
  have s1 := psi_sq_dyadic (a := 128) (b := 153) (k := 28) (by norm_num) (by norm_num) (by norm_num)
  have s2 := psi_sq_dyadic (a := 153) (b := 182) (k := 29) (by norm_num) (by norm_num) (by norm_num)
  have s3 := psi_sq_dyadic (a := 182) (b := 216) (k := 30) (by norm_num) (by norm_num) (by norm_num)
  have s4 := psi_sq_dyadic (a := 216) (b := 256) (k := 31) (by norm_num) (by norm_num) (by norm_num)
  have s5 := psi_sq_dyadic (a := 256) (b := 305) (k := 32) (by norm_num) (by norm_num) (by norm_num)
  have s6 := psi_sq_dyadic (a := 305) (b := 363) (k := 33) (by norm_num) (by norm_num) (by norm_num)
  have s7 := psi_sq_dyadic (a := 363) (b := 431) (k := 34) (by norm_num) (by norm_num) (by norm_num)
  have s8 := psi_sq_dyadic (a := 431) (b := 512) (k := 35) (by norm_num) (by norm_num) (by norm_num)
  have s9 := psi_sq_dyadic (a := 512) (b := 609) (k := 36) (by norm_num) (by norm_num) (by norm_num)
  have s10 := psi_sq_dyadic (a := 609) (b := 725) (k := 37) (by norm_num) (by norm_num) (by norm_num)
  have s11 := psi_sq_dyadic (a := 725) (b := 862) (k := 38) (by norm_num) (by norm_num) (by norm_num)
  have s12 := psi_sq_dyadic (a := 862) (b := 954) (k := 39) (by norm_num) (by norm_num) (by norm_num)
  rw [p128, p153] at s1
  rw [p153, p182] at s2
  rw [p182, p216] at s3
  rw [p216, p256] at s4
  rw [p256, p305] at s5
  rw [p305, p363] at s6
  rw [p363, p431] at s7
  rw [p431, p512] at s8
  rw [p512, p609] at s9
  rw [p609, p725] at s10
  rw [p725, p862] at s11
  rw [p862, p954] at s12
  norm_num at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 ⊢
  linarith only [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, Real.log_two_gt_d9]

private lemma weakening {x : ℕ} (hx : 0 < x) :
    Real.log x ≤ 0.00002 * x + 16 := by
  have hpos : 0 < (x : ℝ) := by exact_mod_cast hx
  have he := Real.log_le_sub_one_of_pos (show 0 < (x:ℝ)/2^16 by positivity)
  rw [Real.log_div hpos.ne' (by positivity),Real.log_pow] at he
  norm_num at he
  linarith [Real.log_two_lt_d9]

private lemma dyadic_954 (x : ℕ) (hx : 910116 ≤ x) :
    13.689 ≤ Real.log x := by
  have h₁ : (2:ℝ)^79 ≤ (x:ℝ)^4 := by
    exact_mod_cast (show 2^79 ≤ x^4 from le_trans (by decide) (Nat.pow_le_pow_left hx 4))
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow, Real.log_pow] at h₂
  norm_num at h₂
  linarith only [h₂, Real.log_two_gt_d9]

private lemma psi_step (x : ℕ) :
    ψ (↑(x+1 : ℕ) : ℝ) = ψ x + Λ (x+1) := by
  have hψ (y : ℕ) : ψ y = ∑ d ∈ range (y+1), Λ d := by
    rw [psi_eq_sum_Icc, Nat.floor_natCast]
    congr 1
    ext d
    simp only [mem_range,mem_Icc]
    omega
  rw [hψ, sum_range_succ, hψ]

private lemma diff (x : ℕ) (hx : 910116 ≤ x) :
    (x.primeCounting : ℝ) * Real.log x ≤ ψ x + 0.085 * x + 30300 := by
  induction x, hx using Nat.le_induction with
  | base =>
    rw [pi_954]
    have hu : (910116 : ℝ) ^ 5 ≤ (2 : ℝ) ^ 99 := by
      exact_mod_cast (show (910116 : ℕ) ^ 5 ≤ 2 ^ 99 by decide)
    have hlog := Real.log_le_log (by positivity) hu
    rw [Real.log_pow, Real.log_pow] at hlog
    norm_num at hlog
    have hpsi := psi_954_lower
    norm_num at hpsi ⊢
    linarith only [hlog, hpsi, Real.log_two_lt_d9]
  | succ x hx ih =>
    have ht : (910116 : ℝ) ≤ x := by exact_mod_cast hx
    have hpos : 0 < (x : ℝ) := by linarith
    have h₁ := sharpU x (by omega)
    have h₂ := weakening (x := x) (by omega)
    have h₃ := mul_le_mul_of_nonneg_left (dyadic_954 x hx) (Nat.cast_nonneg x.primeCounting)
    have h₄ : (x.primeCounting : ℝ) ≤ 0.085 * x := by linarith only [ih, ht, h₁, h₂, h₃]
    have h₅ : Real.log ((x : ℝ) + 1) - Real.log x ≤ 1 / x := by
      rw [← Real.log_div (by positivity) hpos.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      exact le_of_eq (by field_simp; ring)
    have h₆ : (x.primeCounting : ℝ) * (Real.log ((x : ℝ) + 1) - Real.log x) ≤ 0.085 := by
      refine (mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg _)).trans ?_
      rw [← mul_div_assoc, mul_one, div_le_iff₀ hpos]
      exact h₄
    rw [pi_next, psi_step]
    split
    next h =>
      rw [vonMangoldt_apply_prime h]
      push_cast
      linarith only [ih, h₆]
    push_cast
    linarith only [ih, h₆, show 0 ≤ Λ (x + 1) from vonMangoldt_nonneg]

private lemma large (x : ℕ) (hx : 910116 ≤ x) :
    5000 * x.primeCounting < 427 * x := by
  have ht : (910116 : ℝ) ≤ x := by exact_mod_cast hx
  have h₁ := sharpU x (by omega)
  have h₂ := diff x hx
  have h₃ := weakening (x := x) (by omega)
  have h₄ := mul_le_mul_of_nonneg_left (dyadic_954 x hx) (Nat.cast_nonneg x.primeCounting)
  have hr : (5000 : ℝ) * x.primeCounting < 427 * x := by
    linarith only [ht, h₁, h₂, h₃, h₄]
  exact_mod_cast hr

end PrimeRate

open PrimeRate in
theorem OMA.solution : OMA.R_OeisA38098_conjecture2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m n hmlo hmhi hm1 hn1 hnc _ _ he
  have hm' : 0 < (m : ℚ) := by exact_mod_cast hm1
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn1
  have hq := (div_eq_div_iff (by positivity) (by positivity)).mp he
  simp only [pow_two] at hq
  have eq_nat : (m * m).primeCounting * (n * n) = (n * n).primeCounting * (m * m) := by
    exact_mod_cast hq
  have hn2 : 2 ≤ n := by
    by_contra! hf
    exact hnc (by rw [show n = 1 by omega]; simp)
  have hm_mem := mid_band hmlo hmhi
  obtain ⟨_, hm_lo, hm_hi⟩ := mid_bounds hm_mem
  by_cases hn_lo : n ≤ 300
  · have h1 := Nat.mul_le_mul_right (n * n) hm_hi.le
    have h2 := Nat.mul_lt_mul_of_pos_right (low_band hn2 hn_lo) (show 0 < m * m by positivity)
    rw [mul_assoc 1250, eq_nat, ← mul_assoc 1250] at h1
    rw [mul_assoc 121, mul_comm (m * m), ← mul_assoc 121] at h1
    omega
  · by_cases hn_mid : n ≤ 600
    · exact no_repeat hm_mem (mid_band (by omega) hn_mid) eq_nat
    · have hn_hi : 5000 * (n * n).primeCounting < 427 * (n * n) := by
        by_cases hn_954 : n ≤ 954
        · exact high_band (by omega) hn_954
        · exact large (n * n) (Nat.mul_le_mul (show 954 ≤ n by omega) (show 954 ≤ n by omega))
      have h1 := Nat.mul_le_mul_right (n * n) hm_lo
      have h2 := Nat.mul_lt_mul_of_pos_right hn_hi (show 0 < m * m by positivity)
      rw [mul_assoc 5000, eq_nat, ← mul_assoc 5000] at h1
      rw [mul_assoc 427, mul_comm (m * m), ← mul_assoc 427] at h1
      omega
