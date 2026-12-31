import OMAReductions.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2_H4_R1_H4_R1

-- 改编自 lefttosolve2/open-math-agents @ 9a3fcaa9，Apache-2.0。
-- 原文件为 Erdos462.erdos_462.R1.H1.R2.H4.R1.H4.R1.H2.lean，沿用 @laurilehtinen 对 OpenAI 证明的移植。
-- 本题将数域上的比较定理与临界线上的分析估计相接。

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Box ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Module
variable {K : Type*} [Field K] [NumberField K] {x y : 𝓞 K} {h : ℝ}
lemma absNorm_span_eq_prod (x : 𝓞 K) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) =
      ∏ v : InfinitePlace K, v x ^ v.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int, Ideal.absNorm_span_singleton,
    Nat.cast_natAbs]
  norm_cast
lemma WidthLE.absNorm_span_le (hx : WidthLE x h) :
    Ideal.absNorm (Ideal.span {x}) ≤ Real.exp (finrank ℚ K * h) := by
  rw [absNorm_span_eq_prod, Real.exp_nat_mul, ← InfinitePlace.sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun v _ => pow_nonneg (apply_nonneg v _) _)
    (fun v _ => pow_le_pow_left₀ (apply_nonneg v _) (hx.place v) _)
lemma WidthLE.eq_of_sub_mem (hx : WidthLE x h) (hy : WidthLE y h) {I : Ideal (𝓞 K)}
    (hi : Real.exp (finrank ℚ K * (h + Real.log 2)) < Ideal.absNorm I) (he : x - y ∈ I) :
    x = y := by
  by_contra hne
  have hp : 0 < Ideal.absNorm (Ideal.span {x - y}) := by
    rwa [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff,
      Ideal.span_singleton_eq_bot, sub_eq_zero]
  have hle := Nat.le_of_dvd hp (Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem I).mpr he))
  exact not_le_of_gt hi ((Nat.cast_le.mpr hle).trans (hx.sub_same hy).absNorm_span_le)
lemma WidthLE.eq_of_map_eq (hx : WidthLE x h) (hy : WidthLE y h)
    {m : ℕ} (hm : 0 < m) (hl : finrank ℚ K * (h + Real.log 2) < Real.log m)
    (f : 𝓞 K →+* ZMod m) (he : f x = f y) : x = y := by
  apply hx.eq_of_sub_mem hy (I := RingHom.ker f) _ (by rw [RingHom.mem_ker, map_sub, he, sub_self])
  have e : Ideal.absNorm (RingHom.ker f) = m :=
    (Nat.card_congr
      (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective f)).toEquiv).trans
      (Nat.card_zmod _)
  rw [e]
  exact (Real.lt_log_iff_exp_lt (by positivity)).mp hl
abbrev WidthBox (K : Type*) [Field K] [NumberField K] (h : ℝ) :=
  {x : 𝓞 K // WidthLE x h}
private lemma box_bound (K : Type*) [Field K] [NumberField K] (h : ℝ) :
    Finite (WidthBox K h) ∧
    Nat.card (WidthBox K h) ≤ (2 * Real.exp h + 1) ^ finrank ℚ K := by
  let m := ⌊2 * Real.exp h⌋₊ + 1
  have hm : 2 * Real.exp h < m := by
    simpa [m] using Nat.lt_floor_add_one (2 * Real.exp h)
  let I : Ideal (𝓞 K) := Ideal.span {(m : 𝓞 K)}
  have e : Ideal.absNorm I = m ^ finrank ℚ K := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have hi : Real.exp (finrank ℚ K * (h + Real.log 2)) < Ideal.absNorm I := by
    rw [e, Nat.cast_pow, Real.exp_nat_mul, Real.exp_add, Real.exp_log (by norm_num), mul_comm]
    exact pow_lt_pow_left₀ hm (by positivity) Module.finrank_pos.ne'
  have : Finite (𝓞 K ⧸ I) := Nat.card_pos_iff.mp (show 0 < Ideal.absNorm I from
    Nat.cast_pos.mp ((Real.exp_pos _).trans hi)) |>.2
  let f : WidthBox K h → 𝓞 K ⧸ I := fun x => Ideal.Quotient.mk I x.val
  have hinj : Function.Injective f := fun x y he =>
    Subtype.ext (x.prop.eq_of_sub_mem y.prop hi (Ideal.Quotient.eq.mp he))
  refine ⟨Finite.of_injective f hinj, ?_⟩
  have hc : Nat.card (WidthBox K h) ≤ Ideal.absNorm I :=
    show _ ≤ Nat.card (𝓞 K ⧸ I) from Nat.card_le_card_of_injective f hinj
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [e, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity)
    (by simpa [m] using Nat.floor_le (by positivity : 0 ≤ 2 * Real.exp h)) _
instance : Finite (WidthBox K h) := (box_bound K h).1
instance : Nonempty (WidthBox K h) := ⟨0, WidthLE.zero⟩
lemma log_card_widthBox_le (K : Type*) [Field K] [NumberField K] {h : ℝ} (hh : 0 ≤ h) :
    Real.log (Nat.card (WidthBox K h)) ≤ finrank ℚ K * (h + Real.log 3) := by
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos), Real.exp_nat_mul, Real.exp_add,
    Real.exp_log (by norm_num)]
  exact (box_bound K h).2.trans
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp h]) _)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Estimates ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open Primes Real Filter
def extra (m : ℕ) : ℕ := ⌊√(log m)⌋₊
def slack (m : ℕ) : ℝ := √(√(log m))
lemma slack_nonneg (m : ℕ) : 0 ≤ slack m :=
  sqrt_nonneg _
def credit (N j : ℕ) : ℝ := 2 / ((N : ℝ) - j + 1)
lemma credit_nonneg {N j : ℕ} (h : j ≤ N) : 0 ≤ credit N j :=
  div_nonneg (by norm_num) (add_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by norm_num))
lemma credit_end (N : ℕ) : credit N N = 2 := by simp [credit]
private lemma credit_step {N j : ℕ} (h : j < N) :
    credit N j + 1 / ((N : ℝ) - j) ^ 2 ≤ credit N (j + 1) := by
  have h' : (j : ℝ) + 1 ≤ N := by exact_mod_cast h
  unfold credit
  push_cast
  rw [← sub_sub, sub_add_cancel]
  have hpos : 0 < (N : ℝ) - j := by linarith
  field_simp
  linarith
private lemma add_exp_le {N j : ℕ} (h : j < N) {w z : ℝ}
    (hz : z + log (((N : ℝ) - j) ^ 2) ≤ w) :
    exp (w + credit N j) + exp z ≤ exp (w + credit N (j + 1)) := by
  have ht : 0 < ((N : ℝ) - j) ^ 2 :=
    pow_pos (sub_pos.mpr (by exact_mod_cast h)) _
  let t := 1 / ((N : ℝ) - j) ^ 2
  have hz' : exp z ≤ exp (w + credit N j) * t := by
    dsimp [t]
    rw [← mul_div_assoc, mul_one, le_div_iff₀ ht]
    nth_rw 1 [← exp_log ht]
    rw [← Real.exp_add, exp_le_exp]
    exact hz.trans (le_add_of_nonneg_right (credit_nonneg h.le))
  calc
    _ ≤ exp (w + credit N j) + exp (w + credit N j) * t := by gcongr
    _ ≤ exp (w + credit N j) * exp t := by
      rw [← mul_one_add]
      gcongr
      linarith [Real.add_one_le_exp t]
    _ ≤ _ := by
      rw [← Real.exp_add, exp_le_exp, add_assoc]
      exact add_le_add le_rfl (credit_step h)
variable {sa : ScaleParams}
lemma credit_step_τ {q : ℕ} {s : Scale q sa} (d : Digit s) :
    credit s.N d.j + d.τ ≤ credit s.N (d.j + 1) := by
  apply le_trans _ (credit_step d.lt)
  rw [Digit.τ, ← one_div]
  have hk : 0 < (s.N : ℝ) - d.j := sub_pos.mpr (by exact_mod_cast d.lt)
  have hm : 1 ≤ (s.m : ℝ) := by exact_mod_cast s.m_pos
  have hr : (s.N : ℝ) - d.j ≤ d.r := by
    by_cases hd : d.low
    · rw [d.r_low hd]
      exact (sub_le_self _ (by positivity)).trans <|
        s.N_le.trans (pow_le_pow_right₀ hm (by decide))
    · rw [d.r_high hd]
      exact le_add_of_nonneg_right (Real.log_nonneg hm)
  refine add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) ?_)
  exact (pow_le_pow_left₀ hk.le hr 2).trans (pow_le_pow_right₀ d.one_le_r (by decide))
variable {K : Type} [Field K] [NumberField K]
variable (Q : DigitPrime K)
def outputWidth (m : ℕ) : ℝ :=
  ((m : ℝ) + extra m) * Q.c + 2 * Q.C + log 2
def accWidth (s : Scale Q.q sa) (j : ℕ) : ℝ :=
  s.N * Q.c + slack s.m + credit s.N j
structure Fits (D : ℕ) (s : Scale Q.q sa) : Prop where
  initial : outputWidth Q s.m ≤ accWidth Q s s.m
  step (d : Digit s) :
    exp (accWidth Q s d.j) +
      exp (d.j * Q.c + (if d.low then (s.m : ℝ) else 1) * (log d.R) ^ D) ≤
    exp (accWidth Q s (d.j + 1))
private lemma log_pow_le_mul {x A : ℝ} (n : ℕ) (hx : 1 ≤ x)
    (h : A * ((n + 1).factorial : ℝ) ≤ log x) :
    A * (log x) ^ n ≤ x := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hlog : 0 ≤ log x := log_nonneg hx
  have hfact_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hexp : (log x) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ x := calc
    (log x) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ exp (log x) :=
      (Finset.single_le_sum (f := fun k => (log x) ^ k / k.factorial)
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1)))).trans
        (sum_le_exp_of_nonneg hlog (n + 2))
    _ = x := exp_log hxpos
  refine le_of_mul_le_mul_right ?_ hfact_pos
  calc A * (log x) ^ n * ((n + 1).factorial : ℝ)
      = (A * ((n + 1).factorial : ℝ)) * (log x) ^ n := by ring
    _ ≤ log x * (log x) ^ n := mul_le_mul_of_nonneg_right h (pow_nonneg hlog n)
    _ = (log x) ^ (n + 1) := (pow_succ' _ _).symm
    _ ≤ x * ((n + 1).factorial : ℝ) := (div_le_iff₀ hfact_pos).mp hexp
private lemma initial_estimate {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ m : ℕ, b ≤ m →
      ((m : ℝ) + extra m) * c + C ≤ (m : ℝ) * b ^ 2 * c := by
  refine (eventually_ge_atTop (max 2 (|C| / c))).mono fun b hb m hm => ?_
  have hb2 : 2 ≤ b := (le_max_left _ _).trans hb
  have hbC : |C| / c ≤ b := (le_max_right _ _).trans hb
  have hm2 : (2 : ℝ) ≤ m := hb2.trans hm
  have hextra : (extra m : ℝ) ≤ (m : ℝ) := by
    refine (Nat.floor_le (sqrt_nonneg _)).trans ?_
    rw [sqrt_le_iff]
    exact ⟨by linarith, by nlinarith [log_le_sub_one_of_pos (show (0 : ℝ) < m by linarith)]⟩
  have hC : C ≤ (m : ℝ) * c := by
    have h1 : |C| ≤ b * c := (div_le_iff₀ hc).mp hbC
    have h2 : b * c ≤ (m : ℝ) * c := mul_le_mul_of_nonneg_right hm hc.le
    linarith [le_abs_self C]
  have h3 : 3 * ((m : ℝ) * c) ≤ (m : ℝ) * b ^ 2 * c := by
    have hb4 : 4 ≤ b ^ 2 := by nlinarith
    have hmc : 0 ≤ (m : ℝ) * c := by positivity
    nlinarith
  have h4 : ((m : ℝ) + extra m) * c ≤ 2 * ((m : ℝ) * c) := by nlinarith
  linarith
private lemma high_polylog (D : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℝ, 1 ≤ k →
      (log ((k + log m) ^ 20)) ^ D + log (k ^ 2) ≤ c * k + slack m := by
  let L1 : ℝ := max 1 (((100 : ℝ) ^ D + 8) * ((D + 2).factorial : ℝ))
  let L2 : ℝ := max 1 ((((40 : ℝ) ^ D + 2) / c) * ((D + 2).factorial : ℝ))
  let M : ℝ := max ((exp L1) ^ 4) (exp L2)
  refine (eventually_ge_atTop ⌈exp M⌉₊).mono fun m hm k hk => ?_
  have hexpM : exp M ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have hlogm : M ≤ log m := by
    rw [← log_exp M]
    exact log_le_log (exp_pos _) hexpM
  have hL1_1 : 1 ≤ L1 := le_max_left _ _
  have hL2_1 : 1 ≤ L2 := le_max_left _ _
  have hlogm_pos : 0 < log m := lt_of_lt_of_le (exp_pos L2) ((le_max_right _ _).trans hlogm)
  have hlog2 : log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  by_cases hkm : k ≤ log m
  · have hy_ge : exp L1 ≤ slack m := by
      have h4 : (exp L1) ^ 4 ≤ log m := (le_max_left _ _).trans hlogm
      have h2 : (exp L1) ^ 2 ≤ √(log m) := by
        rw [← sqrt_sq (pow_nonneg (exp_pos L1).le 2)]
        exact sqrt_le_sqrt (by linarith [show ((exp L1) ^ 2) ^ 2 = (exp L1) ^ 4 by ring])
      rw [slack, ← sqrt_sq (exp_pos L1).le]
      exact sqrt_le_sqrt h2
    have hlogy : L1 ≤ log (slack m) := by
      rw [← log_exp L1]
      exact log_le_log (exp_pos _) hy_ge
    have hlogy1 : 1 ≤ log (slack m) := hL1_1.trans hlogy
    have hy1 : 1 ≤ slack m := (one_le_exp (by linarith)).trans hy_ge
    have hypos : 0 < slack m := zero_lt_one.trans_le hy1
    have hlogm_eq : log m = (slack m) ^ 4 := by
      have h1 : (slack m) ^ 2 = √(log m) := sq_sqrt (sqrt_nonneg _)
      calc log m = (√(log m)) ^ 2 := (sq_sqrt hlogm_pos.le).symm
        _ = ((slack m) ^ 2) ^ 2 := by rw [h1]
        _ = (slack m) ^ 4 := by ring
    have harg : log ((k + log m) ^ 20) ≤ 100 * log (slack m) := by
      rw [log_pow]
      push_cast
      have h1 : log (k + log m) ≤ log (2 * (slack m) ^ 4) :=
        log_le_log (by linarith) (by rw [← hlogm_eq]; linarith)
      have h2 : log (2 * (slack m) ^ 4) = log 2 + 4 * log (slack m) := by
        rw [log_mul (by norm_num) (pow_ne_zero 4 hypos.ne'), log_pow]
        norm_num
      linarith
    have hlogk : log (k ^ 2) ≤ 8 * log (slack m) := by
      rw [log_pow]
      push_cast
      have h1 : log k ≤ log ((slack m) ^ 4) := log_le_log (by linarith) (by rw [← hlogm_eq]; exact hkm)
      rw [log_pow] at h1
      push_cast at h1
      linarith
    have hterm1 : (log ((k + log m) ^ 20)) ^ D ≤ (100 : ℝ) ^ D * (log (slack m)) ^ (D + 1) := by
      have h0 : 0 ≤ log ((k + log m) ^ 20) := log_nonneg (one_le_pow₀ (by linarith))
      calc (log ((k + log m) ^ 20)) ^ D ≤ (100 * log (slack m)) ^ D := pow_le_pow_left₀ h0 harg D
        _ = (100 : ℝ) ^ D * (log (slack m)) ^ D := mul_pow _ _ _
        _ ≤ (100 : ℝ) ^ D * (log (slack m)) ^ (D + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlogy1 (Nat.le_succ D)) (by positivity)
    have hterm2 : log (k ^ 2) ≤ 8 * (log (slack m)) ^ (D + 1) :=
      hlogk.trans (mul_le_mul_of_nonneg_left
        (le_self_pow₀ hlogy1 (Nat.succ_ne_zero D)) (by norm_num))
    have hbound : ((100 : ℝ) ^ D + 8) * (log (slack m)) ^ (D + 1) ≤ slack m :=
      log_pow_le_mul (D + 1) hy1 ((le_max_right _ _).trans hlogy)
    have hck : 0 ≤ c * k := by positivity
    linarith
  · have hkm : log m < k := lt_of_not_ge hkm
    have hk_ge : exp L2 ≤ k := ((le_max_right _ _).trans hlogm).trans hkm.le
    have hlogk : L2 ≤ log k := by
      rw [← log_exp L2]
      exact log_le_log (exp_pos _) hk_ge
    have hlogk1 : 1 ≤ log k := hL2_1.trans hlogk
    have harg : log ((k + log m) ^ 20) ≤ 40 * log k := by
      rw [log_pow]
      push_cast
      have h1 : log (k + log m) ≤ log (2 * k) := log_le_log (by linarith) (by linarith)
      rw [log_mul (by norm_num) (by linarith)] at h1
      linarith
    have hterm1 : (log ((k + log m) ^ 20)) ^ D ≤ (40 : ℝ) ^ D * (log k) ^ (D + 1) := by
      have h0 : 0 ≤ log ((k + log m) ^ 20) := log_nonneg (one_le_pow₀ (by linarith))
      calc (log ((k + log m) ^ 20)) ^ D ≤ (40 * log k) ^ D := pow_le_pow_left₀ h0 harg D
        _ = (40 : ℝ) ^ D * (log k) ^ D := mul_pow _ _ _
        _ ≤ (40 : ℝ) ^ D * (log k) ^ (D + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlogk1 (Nat.le_succ D)) (by positivity)
    have hterm2 : log (k ^ 2) ≤ 2 * (log k) ^ (D + 1) := by
      rw [log_pow]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ hlogk1 (Nat.succ_ne_zero D)) (by norm_num)
    have hbound : (((40 : ℝ) ^ D + 2) / c) * (log k) ^ (D + 1) ≤ k :=
      log_pow_le_mul (D + 1) hk ((le_max_right _ _).trans hlogk)
    have hbound' : ((40 : ℝ) ^ D + 2) * (log k) ^ (D + 1) ≤ c * k := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc] at hbound
      linarith
    have hsl : 0 ≤ slack m := slack_nonneg m
    linarith
private lemma low_polylog (D J : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, ∀ m k : ℝ, m = b ^ J → m * b ^ 2 ≤ 2 * k →
      m * (log (m ^ 100)) ^ D + log (k ^ 2) ≤ c * k := by
  let A1 : ℝ := 4 * ((100 * (J : ℝ)) ^ D) / c
  let L : ℝ := max 1 (max (A1 * ((D + 1).factorial : ℝ)) (8 / c))
  refine (eventually_ge_atTop (exp L)).mono fun b hb m k hm hmk => ?_
  have hlogb : L ≤ log b := by
    rw [← log_exp L]
    exact log_le_log (exp_pos _) hb
  have hL1 : 1 ≤ L := le_max_left _ _
  have hb2 : 2 ≤ b := by
    have : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    exact this.trans ((exp_le_exp.mpr hL1).trans hb)
  have hb1 : 1 ≤ b := by linarith
  have hm1 : 1 ≤ m := by rw [hm]; exact one_le_pow₀ hb1
  have hk_ge_b : b ≤ k := by
    have : 2 * b ≤ m * b ^ 2 := by nlinarith
    linarith
  have hk1 : 1 ≤ k := hb1.trans hk_ge_b
  have hlogk : 8 / c ≤ log k := by
    have h1 : 8 / c ≤ log b := (le_max_right _ _).trans ((le_max_right _ _).trans hlogb)
    exact h1.trans (log_le_log (by linarith) hk_ge_b)
  have hterm1 : m * (log (m ^ 100)) ^ D ≤ (c / 2) * k := by
    have hlog1 : A1 * ((D + 1).factorial : ℝ) ≤ log b :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hlogb)
    have h1 : A1 * (log b) ^ D ≤ b := log_pow_le_mul D hb1 hlog1
    have h2 : (100 * (J : ℝ)) ^ D * (log b) ^ D ≤ (c / 4) * b := by
      dsimp [A1] at h1
      rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h1
      linarith
    have hlogm : log (m ^ 100) = 100 * (J : ℝ) * log b := by
      rw [hm, ← pow_mul, log_pow]
      push_cast
      ring
    rw [hlogm, mul_pow]
    calc m * ((100 * (J : ℝ)) ^ D * (log b) ^ D) ≤ m * ((c / 4) * b) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ m * ((c / 4) * b ^ 2) := by
          have hb_sq : b ≤ b ^ 2 := by nlinarith
          have hmc : 0 ≤ m * (c / 4) := by positivity
          nlinarith
      _ = (c / 4) * (m * b ^ 2) := by ring
      _ ≤ (c / 4) * (2 * k) := mul_le_mul_of_nonneg_left hmk (by positivity)
      _ = (c / 2) * k := by ring
  have hterm2 : log (k ^ 2) ≤ (c / 2) * k := by
    have h2 : (4 / c) * (log k) ^ 1 ≤ k := by
      apply log_pow_le_mul 1 hk1
      have hf : ((1 + 1).factorial : ℝ) = 2 := by norm_num
      rw [hf, show 4 / c * 2 = 8 / c by ring]
      exact hlogk
    rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hc] at h2
    rw [log_pow]
    push_cast
    linarith
  linarith
lemma eventually_fits (D : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, Fits Q D s := by
  filter_upwards [
    Scale.tendsto_b_real.eventually (initial_estimate Q.c_pos (2 * Q.C + log 2)),
    Scale.tendsto_b_real.eventually (low_polylog D sa.J Q.c_pos),
    Scale.tendsto_m.eventually (high_polylog D Q.c_pos)] with s hi hl hh
  constructor
  · apply le_trans _ (le_add_of_nonneg_right (credit_nonneg s.m_le_N))
    apply le_trans _ (le_add_of_nonneg_right (slack_nonneg _))
    rw [outputWidth, add_assoc, Scale.N]
    push_cast
    exact hi _ (by exact_mod_cast s.b_le_m)
  intro d
  apply add_exp_le d.lt
  rw [add_assoc, ← le_sub_iff_add_le', add_sub_right_comm, ← sub_mul, mul_comm _ Q.c]
  by_cases hd : d.low
  · rw [if_pos hd, d.R_low hd]
    apply le_trans _ (le_add_of_nonneg_right (slack_nonneg _))
    apply hl _ _ (by exact_mod_cast s.m_eq)
    have : 2 * (d.j : ℝ) < s.N := by exact_mod_cast hd
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← Scale.N]
    linarith
  · rw [if_neg hd, one_mul, Digit.R, d.r_high hd]
    exact hh _ (by rw [le_sub_iff_add_le, add_comm]; exact_mod_cast d.lt)
lemma eventually_outputWidth_le {C : ℝ} (h : Q.c < C) :
    ∀ᶠ m : ℕ in atTop, outputWidth Q m ≤ m * Q.c + C * √(log m) := by
  simp only [outputWidth, add_mul, add_assoc, add_le_add_iff_left]
  let L : ℝ := max 0 ((2 * Q.C + log 2) / (C - Q.c))
  refine (eventually_ge_atTop ⌈exp (L ^ 2)⌉₊).mono fun m hm => ?_
  have hexp : exp (L ^ 2) ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have hlog : L ^ 2 ≤ log m := by
    rw [← log_exp (L ^ 2)]
    exact log_le_log (exp_pos _) hexp
  have hL0 : 0 ≤ L := le_max_left 0 _
  have hsqrt : L ≤ √(log m) := by
    rw [← sqrt_sq hL0]
    exact sqrt_le_sqrt hlog
  have hdiff : 0 < C - Q.c := sub_pos.mpr h
  have h2 : 2 * Q.C + log 2 ≤ (C - Q.c) * √(log m) := by
    have := (div_le_iff₀ hdiff).mp ((le_max_right _ _).trans hsqrt)
    linarith
  have hex : (extra m : ℝ) ≤ √(log m) := Nat.floor_le (sqrt_nonneg _)
  have hQc : 0 < Q.c := Q.c_pos
  nlinarith
lemma eventually_extra_dominates (r t : ℝ) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ m : ℕ in atTop, r + t * slack m ≤ v * extra m := by
  let L : ℝ := max 1 ((|r + v| + |t|) / v)
  refine (eventually_ge_atTop ⌈exp (L ^ 4)⌉₊).mono fun m hm => ?_
  have hexp : exp (L ^ 4) ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have hlog : L ^ 4 ≤ log m := by
    rw [← log_exp (L ^ 4)]
    exact log_le_log (exp_pos _) hexp
  have hL1 : 1 ≤ L := le_max_left _ _
  have hy_ge : L ≤ slack m := by
    have h2 : L ^ 2 ≤ √(log m) := by
      rw [← sqrt_sq (pow_nonneg (by linarith) 2)]
      exact sqrt_le_sqrt (by linarith [show (L ^ 2) ^ 2 = L ^ 4 by ring])
    rw [slack, ← sqrt_sq (by linarith : 0 ≤ L)]
    exact sqrt_le_sqrt h2
  have hy1 : 1 ≤ slack m := hL1.trans hy_ge
  have hsq : (slack m) ^ 2 = √(log m) := sq_sqrt (sqrt_nonneg _)
  have hex : (slack m) ^ 2 - 1 ≤ (extra m : ℝ) := by
    rw [hsq]
    exact (Nat.sub_one_lt_floor _).le
  have hA : |r + v| + |t| ≤ slack m * v :=
    (div_le_iff₀ hv).mp ((le_max_right _ _).trans hy_ge)
  have h1 : (r + v) + t * slack m ≤ (|r + v| + |t|) * slack m := by
    have hr : r + v ≤ |r + v| * slack m :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hy1)
    have ht : t * slack m ≤ |t| * slack m :=
      mul_le_mul_of_nonneg_right (le_abs_self t) (by linarith)
    linarith
  have h2 : (|r + v| + |t|) * slack m ≤ v * (slack m) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hA (show 0 ≤ slack m by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hex hv.le]
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Frame ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory
structure ReadFrame where
  anchors : Finset Plane
  shares : Fin 3 → Finset Plane
namespace ReadFrame
variable (r : ReadFrame)
def cell : Cell := Cell.hull r.anchors
def F : Profile := Profile.mask r.shares
structure Good : Prop where
  aperture_profile : ApertureProfile r.F
  width : r.cell.width + apertureMass / 100 ≤ (r.cell ⊔ Cell.seg finalSite).width
  integral : apertureMass ≤
    (r.F ⊔ Profile.span r.anchors).mass - (Profile.span r.anchors).mass
  placement (P : Momentum) (hs : P.s = 1) :
    (∃ u ∈ r.anchors, ((3 / 4 : ℝ) : EReal) < P.coord u) ∨
    (∃ x ∈ aperturePlus, P = .of x ∧ x 0 = 1 ∧
      ∀ i, ∃ u ∈ r.shares i, ((3 / 4 : ℝ) : EReal) < P.coord u)
end ReadFrame
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Invariant ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable (Q : DigitPrime K)
def penalty (D : ℕ) : ℝ :=
  2 * (D : ℝ) + log Q.q
def quota (s : Scale Q.q sa) (D j : ℕ) : ℝ :=
  ((j : ℝ) + extra s.m / (100 : ℝ)) * apertureMass * log Q.q -
    credit s.N j * penalty Q D
def residue {E : Type} {n : ℕ} (j : ℕ) (w : Fin n → E → 𝓞 K) (e : E) (i : Fin n) :
    ZMod (Q.q ^ j) :=
  Q.red j (w i e)
variable {Q}
structure Progress (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (j : ℕ)
    {E : Type} [Finite E] (V : View Plane E) {ι : Type} [Fintype ι] (lows : ι → Low Q E)
    {n : ℕ} (y w : Fin n → E → 𝓞 K) : Prop where
  low : LowOK V n lows
    ((j : ℝ) * ((s.m : ℝ) * (s.b : ℝ) ^ 10))
    ((j : ℝ) * (s.m : ℝ) ^ D)
  has (i) (u) (hu : u ∈ r.anchors) : V.Has u (y i)
  output (i e) : WidthLE (y i e) (outputWidth Q s.m)
  width (i e) : WidthLE (w i e) (accWidth Q s j)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (i : Fin n) (P : Plane) (hP : P ∈ aperturePlus) (hs : P 0 = 1) :
    A.Pass s.m (t.eval (w i - y i)) (Momentum.of P)
  price :
    n * quota Q s D j ≤
      J.center (V.withFinal lows y) - H.center V - charge lows +
      J.readCost (V.withFinal lows y) (residue Q j w) r.F
variable (Q)
def Attainable (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (n j : ℕ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (lows : ι → Low Q E)
    (y w : Fin n → E → 𝓞 K), Progress s H J D r j V lows y w
lemma log_q_pos : 0 < log Q.q :=
  log_pos (by exact_mod_cast Q.q_one_lt)
lemma penalty_nonneg (D : ℕ) : 0 ≤ penalty Q D :=
  add_nonneg (by positivity) (log_q_pos Q).le
lemma log_card_fin_fun (n : ℕ) (A : Type) :
    log (Nat.card (Fin n → A)) = n * log (Nat.card A) := by
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, log_pow]
lemma log_card_vec (q j n : ℕ) :
    log (Nat.card (Fin n → ZMod (q ^ j))) = n * (j * log q) := by
  rw [log_card_fin_fun, Nat.card_zmod, Nat.cast_pow, log_pow]
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ExactSequence ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open Function
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {f : A →+ B} {g : B →+ C}
variable (hf : Injective f) (hg : Surjective g) (h : Exact f g)
include hf hg h
variable {ι : Type} [Finite ι] {E F : Type}
variable (V : View Plane E) (W : View Plane F)
variable (x : E → B) (y : F → A) (s : ι → Finset Plane)
private lemma pack :
    ∃ u : Shares ι (g ∘ x) → A,
      ∃ zip : Shares ι (fun ab => u ab.1 + y ab.2) → Shares ι (fun ab => x ab.1 + f (y ab.2)),
        ((V.read (g ∘ x) s).prod W).read _ s ≤
          ((V.prod W).read _ s).comap zip := by
  obtain ⟨lift, hlift⟩ := hg.hasRightInverse
  have (z : Shares ι (g ∘ x)) : ∃ a, f a = x z.base - ∑ᶠ i, lift (z.part i) := by
    apply (h _).mp
    rw [map_sub, map_finsum g (Set.toFinite _),
      finsum_congr (fun i => hlift (z.part i)), z.sum_part, comp_apply, sub_self]
  choose u hu using this
  have decode {c d : C} {a b : A} (eq : lift c + f a = lift d + f b) :
      c = d ∧ a = b := by
    have e := congrArg g eq
    simp only [map_add, hlift c, hlift d, h.apply_apply_eq_zero, add_zero] at e
    subst e
    exact ⟨rfl, hf (add_left_cancel eq)⟩
  refine ⟨u, fun z => {
    base := (z.base.1.base, z.base.2)
    part i := lift (z.base.1.part i) + f (z.part i)
    sum_part := by
      rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _),
        ← map_finsum f (Set.toFinite _), z.sum_part, map_add, hu, ← add_assoc, add_sub_cancel]
  }, ?_⟩
  rintro _ z z' ⟨⟨hv, hw⟩, h0, hz⟩
  refine ⟨⟨⟨hv, ?_, ?_⟩, hw⟩, ?_, ?_⟩
  · exact fun e => funext fun i => (decode (congrFun (h0 e) i)).1
  · exact fun i hi => (decode (hz i hi)).1
  · exact fun e => funext fun i => (decode (congrFun (h0 e) i)).2
  · exact fun i hi => (decode (hz i hi)).2
variable [FiniteRead] {K : Type} [Field K] (p : ColdPrice K)
variable [Finite A] [Finite B] [Finite C] [Nonempty ι]
private lemma baseline_add :
    p.baseline B s = p.baseline A s + p.baseline C s := by
  have card : Nat.card B = Nat.card A * Nat.card C := by
    have hA : Nat.card f.range = Nat.card A := Nat.card_range_of_injective hf
    rw [← g.ker.card_mul_index, AddSubgroup.index_ker,
      AddMonoidHom.range_eq_top.mpr hg, AddSubgroup.card_top, h.addMonoidHom_ker_eq, hA]
  rw [p.baseline_eq, p.baseline_eq, p.baseline_eq, card, Nat.cast_mul,
    Real.log_mul (Nat.cast_pos.mpr Nat.card_pos).ne' (Nat.cast_pos.mpr Nat.card_pos).ne', add_mul]
lemma exists_carry_readCost_le [Finite E] [Nonempty E] [Finite F] [Nonempty F] :
    ∃ u : Shares ι (g ∘ x) → A,
      p.readCost V (g ∘ x) (Profile.mask s) +
          p.readCost ((V.read (g ∘ x) s).prod W) (fun ab => u ab.1 + y ab.2) (Profile.mask s) ≤
        p.readCost (V.prod W) (fun ab => x ab.1 + f (y ab.2)) (Profile.mask s) := by
  obtain ⟨u, zip, hzip⟩ := pack hf hg h V W x y s
  have hcenter := (p.center_mono hzip).trans (p.center_comap_le ..)
  refine ⟨u, ?_⟩
  rw [p.readCost_mask, p.readCost_mask, p.readCost_mask]
  unfold Price.maskCost
  rw [p.center_prod, p.center_prod, baseline_add hf hg h]
  linear_combination hcenter
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.CostComparison ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
open OAI.NumberTheory.Transcendence.Tensor
variable {K E G H : Type} [Field K] [Finite E] [Nonempty E]
variable [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]
section
variable [FiniteRead] {ι : Type} [Finite ι] [Nonempty ι]
lemma readCost_le_add_after (p : ColdPrice K) (V : View Plane E)
    (x : E → G) (s : ι → Finset Plane) (y : E → H) (g : Profile) :
    p.readCost V y g ≤
      p.readCost V x (Profile.mask s) + p.readCost (V.read x s) (y ∘ Shares.base) g := by
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  rw [p.readCost_swap]
  exact le_add_of_nonneg_right (p.readCost_nonneg ..)
lemma Valid.readCost_after {p : ColdPrice K} {V : View Plane E}
    {x : E → G} {s : ι → Finset Plane} (hx : p.Valid V x (Profile.mask s))
    (y : E → H) (g : Profile) :
    p.readCost (V.read x s) (y ∘ Shares.base) g = p.readCost V y g := by
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  simpa only [hx.eq_zero, (hx.read y t).eq_zero, add_zero, zero_add] using
    p.readCost_swap V x s y t
end
variable [ReadKnowledge] (p : ColdPrice K)
variable {V : View Plane E} {x y : E → G} {f : Profile}
private lemma readCost_le_of_sub_valid (h : p.Valid V (x - y) f) :
    p.readCost V x f ≤ p.readCost V y f := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  refine (p.readCost_le_add_after V y s x _).trans (add_le_of_nonpos_right ?_)
  have hy := Valid.of_read p V y s
  have hxy : p.Valid (V.read y s)
      (x ∘ Shares.base - y ∘ Shares.base) (Profile.mask s) := h.read y s
  have hx := hxy.add hy
  rw [sub_add_cancel] at hx
  exact hx.eq_zero.le
theorem readCost_eq_of_sub_valid (h : p.Valid V (x - y) f) :
    p.readCost V x f = p.readCost V y f :=
  le_antisymm (p.readCost_le_of_sub_valid h)
    (p.readCost_le_of_sub_valid (neg_sub x y ▸ h.neg))
end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Triangular ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {K : Type} [Field K] (p : ColdPrice K)
variable {E F G : Type} [Finite E] [Nonempty E] [Finite F] [Nonempty F]
variable [AddCommGroup G] [Finite G]
variable {ι : Type} [Finite ι] [Nonempty ι]
section
variable [FiniteRead]
private lemma shallow (V : View Plane E) (x : E → G) (f : Profile)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    p.readCost V x (f.scale τ) ≤ τ * p.readCost V x f := by
  simpa [p.readCost_zero] using
    (p.convexOn_readCost V x f).2 (Set.mem_Ici.mpr zero_le_one) Set.self_mem_Ici
      hτ (sub_nonneg.mpr hτ') (add_sub_cancel ..)
private lemma after_aux (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (y : E → G) (f : Profile) :
    p.readCost (V.read x s) (y ∘ Shares.base) f ≤
      p.readCost V y f + Real.log (Nat.card G) * (Profile.mask s).mass := by
  obtain ⟨_, _, _, t, rfl⟩ := f.exists_mask
  refine le_trans (le_add_of_nonneg_left (p.readCost_nonneg V x (Profile.mask s))) ?_
  rw [p.readCost_swap]
  exact add_le_add le_rfl (p.readCost_le ..)
end
variable [ReadKnowledge] (V : View Plane E) (W : View Plane F) (x : E → G) (y : F → G)
private lemma same_depth (s : ι → Finset Plane) :
    p.readCost ((V.prod W).read (fun a => x a.1) s)
        ((fun a => x a.1 + y a.2) ∘ Shares.base) (Profile.mask s) =
      p.readCost W y (Profile.mask s) := by
  trans p.readCost ((V.prod W).read (fun a => x a.1) s) (fun z => y z.base.2) (Profile.mask s)
  · apply p.readCost_eq_of_sub_valid
    convert ReadKnowledge.of_read p (V.prod W) (fun a => x a.1) s using 1
    exact funext fun _ => add_sub_cancel_right _ _
  rw [V.read_prod, p.readCost_mask, p.readCost_mask]
  exact (p.maskCost_comap _ (y ∘ Prod.snd) _ _ (Shares.prod ι x F).surjective).trans
    (p.maskCost_prod_snd _ _ _ _)
lemma readCost_add_lower_bound (f : Profile) {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    p.readCost W y (f.scale τ) ≤
      τ * (p.readCost (V.prod W) (fun a => x a.1 + y a.2) f +
        Real.log (Nat.card G) * (τ * f.mass)) := by
  obtain ⟨_, _, _, s, hs⟩ := (f.scale τ).exists_mask
  rw [← hs, ← same_depth p V W x y s, hs]
  refine (shallow p _ _ f hτ hτ').trans (mul_le_mul_of_nonneg_left ?_ hτ)
  rw [← f.mass_scale hτ, ← hs]
  exact after_aux ..
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Soundness ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View.Knows
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable [ReadKnowledge] {E : Type} {V : View Plane E}
  {q : ℕ} [Fact (Nat.Prime q)] {K : Type} [Field K] [CharP K q]
  {G : Type} [AddCommGroup G] [fG : Finite G]
  {x : E → G} {f : Plane → ℝ}
theorem valid_majorant (hx : V.Knows q x f) (J : ColdPrice K) :
    x = 0 ∨ ∃ g : Profile, J.Valid V x g ∧ ∀ P, f P ≤ g P := by
  induction hx generalizing fG with
  | zero => exact .inl rfl
  | of_holds s hx hf =>
    have h := HoldsOn.convexHull (HoldsOn.insert_zero (S := ↑s) hx)
    refine .inr ⟨Profile.span s, ReadKnowledge.holds J (Cell.hull s) h, fun P => ?_⟩
    rcases hf P with h | ⟨a, ha, h⟩
    · exact h.trans ((Profile.span s).apply_nonneg P)
    · exact h.trans ((Cell.hull s).inner_le_support (Cell.mem_hull ha) P)
  | weaken_homogeneous _ hg ih =>
    rcases ih with h | ⟨f, hf, d⟩
    · exact .inl h
    refine .inr ⟨f, hf, fun P => ?_⟩
    rcases hg P with h | ⟨t, ht, h⟩
    · exact h.trans (f.apply_nonneg P)
    · rw [← mul_le_mul_iff_right₀ ht, ← f.apply_smul ht.le]
      exact h.trans (d _)
  | add _ _ ih ig =>
    rcases ih with rfl | ⟨f, hf, d⟩
    · rw [zero_add]
      exact ig
    rcases ig with rfl | ⟨g, hg, e⟩
    · rw [add_zero]
      exact .inr ⟨f, hf, d⟩
    exact .inr ⟨f ⊓ g, ReadKnowledge.add (hf.mono inf_le_left) (hg.mono inf_le_right),
      fun P => le_min (d P) (e P)⟩
  | neg _ ih =>
    rcases ih with rfl | ⟨f, hf, d⟩
    · exact .inl neg_zero
    exact .inr ⟨f, hf.neg, d⟩
  | map _ u ih =>
    rcases ih with rfl | ⟨f, hf, d⟩
    · exact .inl (funext fun _ => map_zero u)
    exact .inr ⟨f, hf.map u, d⟩
  | bilinear _ _ u hh ih ig =>
    rcases ih with rfl | ⟨f, hf, d⟩
    · exact .inl (by ext; simp)
    rcases ig with rfl | ⟨g, hg, e⟩
    · exact .inl (by ext; simp)
    obtain ⟨k, hk, hk'⟩ := hf.biadd hg u
    refine .inr ⟨k, hk, fun P => ?_⟩
    obtain ⟨Q, R, rfl, h⟩ := hk' P
    exact (hh Q R).trans ((add_le_add (d Q) (e R)).trans h)
  | sup _ _ ih ig =>
    rcases ih with h | ⟨f, hf, d⟩
    · exact .inl h
    rcases ig with h | ⟨g, hg, e⟩
    · exact .inl h
    exact .inr ⟨f ⊔ g, hf.sup hg, fun P => max_le_max (d P) (e P)⟩
theorem valid {g : Profile} (hx : V.Knows q x g) (J : ColdPrice K) :
    J.Valid V x g := by
  rcases hx.valid_majorant J with rfl | ⟨f, hf, d⟩
  · exact ReadKnowledge.const J V 0 _
  exact hf.mono d
end OAI.NumberTheory.ExtendedRiemannHypothesis.View.Knows
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Successor ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {sa : ScaleParams} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {D : ℕ} {d : Digit s} {r : ReadFrame}
private noncomputable def due (Q : DigitPrime K) (D : ℕ)
    {s : Scale Q.q sa} (d : Digit s) : ℝ :=
  apertureMass * log Q.q - d.τ * (D + log Q.q)
private lemma on_schedule (Q : DigitPrime K) (D : ℕ) {s : Scale Q.q sa} (d : Digit s) :
    quota Q s D (d.j + 1) + D / d.R ≤ quota Q s D d.j + due Q D d := by
  have hloss : D / d.R ≤ d.τ * D := by
    rw [div_eq_mul_inv, ← d.τ_sq, mul_comm d.τ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_of_le_one d.τ_pos.le d.τ_le_one (by decide)
  have hcredit := mul_le_mul_of_nonneg_right (credit_step_τ d) (penalty_nonneg Q D)
  unfold penalty at hcredit
  unfold quota penalty due
  push_cast
  linear_combination hcredit + hloss
variable {E F : Type} {n : ℕ}
section read_step
variable [ReadKnowledge] [Finite E] [Nonempty E] [Finite F] [Nonempty F]
variable {W : View Plane F}
variable {o z : Fin n → F → 𝓞 K}
private lemma collect (hr : r.Good) (hs : Saturation Q J D d r.F W o)
    (V : View Plane E) (u : E → Fin n → ZMod Q.q) :
    n * due Q D d ≤
      J.readCost (V.prod W) (fun t => u t.1 + fun i => Q.res (o i t.2)) r.F := by
  have h := readCost_add_lower_bound J V W u (fun t i => Q.res (o i t)) r.F d.τ_pos.le d.τ_le_one
  rw [log_card_fin_fun, Nat.card_zmod] at h
  have hm : r.F.mass ≤ 1 := hr.aperture_profile.integral_le_one r.F.integrable
  have h₁ := le_trans hs h
  rw [div_eq_mul_inv, ← d.τ_sq] at h₁
  unfold due
  have := log_q_pos Q
  apply le_of_mul_le_mul_left _ d.τ_pos
  linear_combination h₁ + n * log Q.q * d.τ ^ 2 * hm
private lemma collect_layer (hr : r.Good) (hs : Saturation Q J D d r.F W o)
    (V : View Plane E) (w : Fin n → E → 𝓞 K) :
    J.readCost V (residue Q d.j w) r.F + n * due Q D d ≤
      J.readCost (V.prod W)
        (residue Q (d.j + 1) (fun i t => w i t.1 + Q.β d.j * o i t.2)) r.F := by
  let f := (Q.layer d.j).compLeft (Fin n)
  let g := (Q.trunc (Nat.le_succ d.j)).toAddMonoidHom.compLeft (Fin n)
  have hf : Function.Injective f := (Q.layer_injective _).comp_left
  have hg : Function.Surjective g := (Q.trunc_surjective (Nat.le_succ d.j)).comp_left
  have hex : Function.Exact f g := by
    intro x
    constructor
    · intro hx
      choose a ha using fun i => (Q.layer_exact d.j (x i)).mp (congrFun hx i)
      exact ⟨a, funext ha⟩
    · rintro ⟨a, rfl⟩
      exact funext fun i => (Q.layer_exact d.j).apply_apply_eq_zero (a i)
  let x := residue Q (d.j + 1) w
  let y t i := Q.res (o i t)
  have shallow : residue Q d.j w = g ∘ x :=
    funext fun _ => funext fun _ => (Q.trunc_red (Nat.le_succ d.j) _).symm
  have deep : residue Q (d.j + 1) (fun i (t : E × F) => w i t.1 + Q.β d.j * o i t.2) =
      fun t => x t.1 + f (y t.2) := by
    funext t i
    rw [residue, map_add, ← Q.layer_res]
    rfl
  rw [shallow, deep]
  obtain ⟨u, hu⟩ := exists_carry_readCost_le hf hg hex V W x y r.shares J
  exact le_trans (add_le_add le_rfl (collect hr hs _ u)) hu
private lemma read_step (hr : r.Good) (hs : Saturation Q J D d r.F W o)
    (hp : ∀ i, W.Knows Q.q (fun t => Q.red s.N (z i t - Q.β d.j * o i t)) r.F)
    (V : View Plane E) (w : Fin n → E → 𝓞 K) :
    J.readCost V (residue Q d.j w) r.F + n * due Q D d ≤
      J.readCost (V.prod W)
        (residue Q (d.j + 1) (fun i t => w i t.1 + z i t.2)) r.F := by
  refine (collect_layer hr hs V w).trans (J.readCost_eq_of_sub_valid ?_).ge
  apply View.Knows.valid (q := Q.q)
  apply View.Knows.pi
  intro i
  have hi := (hp i).map (Q.trunc (show d.j + 1 ≤ s.N from d.lt)).toAddMonoidHom
  have hprod : W.comap Prod.snd ≤ (V.prod W).center :=
    le_sup_right.trans le_sup_left
  apply (hi.comap_of_le _ hprod).congr
  intro t
  simp only [Function.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
    Q.trunc_red, Pi.sub_apply, residue, ← map_sub, add_sub_add_left_eq_sub]
end read_step
section sum
variable {ι κ : Type} [Fintype ι] [Fintype κ]
private lemma charge_sum (a : ι → Low Q E) (b : κ → Low Q E) :
    charge (Sum.elim a b) = charge a + charge b :=
  Fintype.sum_sum_type _
variable {a : ι → Low Q E} {b : κ → Low Q E}
private lemma low_sum {V : View Plane E} {M B M' B' : ℝ}
    (ha : LowOK V n a M B) (hb : LowOK V n b M' B')
    (hB : 0 ≤ B) (hB' : 0 ≤ B') :
    LowOK V n (Sum.elim a b) (M + M') (B + B') := by
  have ha' := ha.mono le_rfl (le_add_of_nonneg_right hB')
  have hb' := hb.mono le_rfl (le_add_of_nonneg_left hB)
  exact {
    holds := Sum.forall.mpr ⟨ha.holds, hb.holds⟩
    budget := by rw [Fintype.sum_sum_type, mul_add]; exact add_le_add ha.budget hb.budget
    card := by rw [Fintype.card_sum, Nat.cast_add, mul_add]; exact add_le_add ha.card hb.card
    v_le := Sum.forall.mpr ⟨ha'.v_le, hb'.v_le⟩
    inv_s_le := Sum.forall.mpr ⟨ha'.inv_s_le, hb'.inv_s_le⟩
    card_S_le := Sum.forall.mpr ⟨ha'.card_S_le, hb'.card_S_le⟩
  }
end sum
lemma Attainable.step [ReadKnowledge]
    [Finite F] [Nonempty F] {W : View Plane F}
    {κ : Type} [Fintype κ] {b : κ → Low Q F} {o z : Fin n → F → 𝓞 K}
    (reach : Attainable Q s H J D r n d.j)
    (fit : Fits Q D s) (hr : r.Good)
    (digit : FullDigit Q H J D d r.F W b o z) :
    Attainable Q s H J D r n (d.j + 1) := by
  obtain ⟨E, _, _, ι, _, V, a, y, w, prog⟩ := reach
  let lows : ι ⊕ κ → Low Q (E × F) :=
    Sum.elim (fun i => (a i).comap Prod.fst) (fun j => (b j).comap Prod.snd)
  have hfst : V.comap Prod.fst ≤ (V.prod W).center := le_sup_left.trans le_sup_left
  have hsnd : W.comap Prod.snd ≤ (V.prod W).center := le_sup_right.trans le_sup_left
  refine ⟨E × F, inferInstance, inferInstance, ι ⊕ κ, inferInstance,
    V.prod W, lows, fun i => y i ∘ Prod.fst, fun i t => w i t.1 + z i t.2, {
      low := ?_
      has i u hu := fun _ _ h => prog.has i u hu h.1
      output i t := prog.output i t.1
      width i t := (prog.width i t.1).add_of_le (digit.height i t.2) (fit.step d)
      tag := ?_
      price := ?_
    }⟩
  · rw [Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, one_mul]
    exact low_sum (prog.low.pull hfst) (digit.low.pull hsnd) (by positivity) (by positivity)
  ·
    intro k _ A t ht i P hP hs
    change A.Pass _ (t.eval (w i ∘ Prod.fst + z i ∘ Prod.snd - _)) _
    rw [add_sub_right_comm, map_add]
    apply SpectralAlgebra.Pass.add
    · exact prog.tag (t.project _) (ht.project_of_mem hfst fun j => ⟨.inl j, rfl⟩) i P hP hs
    · exact digit.tag (t.project _) (ht.project_of_mem hsnd fun j => ⟨.inr j, rfl⟩) i P hP hs
  ·
    have hp :
        (V.prod W).withFinal lows (fun i => y i ∘ Prod.fst) =
        (V.withFinal a y).prod (W.withLows b) := by
      apply View.ext; intro _ _ _
      constructor
      · rintro ⟨⟨⟨hv, hw⟩, hab⟩, hy⟩
        exact ⟨⟨⟨hv, fun i => hab (.inl i)⟩, hy⟩, hw, fun j => hab (.inr j)⟩
      · rintro ⟨⟨⟨hv, ha⟩, hy⟩, hw, hb⟩
        exact ⟨⟨⟨hv, hw⟩, Sum.forall.mpr ⟨ha, hb⟩⟩, hy⟩
    rw [hp, J.center_prod, H.center_prod]
    unfold lows
    rw [charge_sum, charge_comap, charge_comap]
    have hrw := read_step hr digit.standalone digit.peel (V.withFinal a y) w
    linear_combination prog.price + digit.birth + hrw + (n : ℝ) * on_schedule Q D d
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.FrameExistence ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory Filter
open scoped RealInnerProductSpace Classical Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ReadFrame
variable (L : ℝ) (x : Plane)
private def a : Plane := L • !₂[2, -1]
private def b : Plane := L • !₂[-3, 1]
private def tip : Fin 3 → Plane :=
  ![axis, (2 : ℝ) • axis - a L, (2 : ℝ) • axis - b L]
private def frame : ReadFrame where
  anchors := {a L, b L}
  shares i := {tip L i}
private lemma dot_a : ⟪a L, x⟫ = L * (2 * x 0 - x 1) := by
  rw [a, real_inner_smul_left, plane_inner]
  simp [sub_eq_add_neg]
private lemma dot_b : ⟪b L, x⟫ = L * (x 1 - 3 * x 0) := by
  rw [b, real_inner_smul_left, plane_inner]
  simp [sub_eq_add_neg, add_comm]
private lemma profile :
    (frame L).F x = min (max (x 0) 0)
      (min (max (2 * x 0 - ⟪a L, x⟫) 0) (max (2 * x 0 - ⟪b L, x⟫) 0)) := by
  apply eq_of_forall_le_iff
  intro t
  simp [F, Profile.le_mask_apply, Profile.span, Cell.profile_apply, frame, tip,
    Fin.forall_fin_succ, inner_sub_left, real_inner_smul_left]
private lemma profile_le : (frame L).F x ≤ max (x 0) 0 := by
  rw [profile]
  exact min_le_left ..
private lemma profile_pos :
    0 < (frame L).F x ↔ 0 < x 0 ∧ ⟪a L, x⟫ < 2 * x 0 ∧ ⟪b L, x⟫ < 2 * x 0 := by
  simp [profile]
variable {L x}
private lemma in_plus (hL : 20 ≤ L) (hx : 0 < x 0)
    (ha : ⟪a L, x⟫ < 2 * x 0) (hb : ⟪b L, x⟫ < 2 * x 0) :
    x ∈ aperturePlus := by
  rw [dot_a] at ha
  rw [dot_b] at hb
  have h : 0 < L := by linarith
  have hLx := mul_le_mul_of_nonneg_right hL hx.le
  refine ⟨hx, (mul_le_mul_iff_right₀ h).mp ?_, (mul_le_mul_iff_right₀ h).mp ?_⟩ <;>
    linarith
private lemma in_aperture (hL : 20 ≤ L) (h : x ∈ aperture) :
    (frame L).cell.support x ≤ 0 ∧ (frame L).F x = x 0 := by
  have hL' : 0 ≤ L := by linarith
  have ha : ⟪a L, x⟫ ≤ 0 := by
    rw [dot_a]
    exact mul_nonpos_of_nonneg_of_nonpos hL' (sub_nonpos.mpr h.2.1)
  have hb : ⟪b L, x⟫ ≤ 0 := by
    rw [dot_b]
    exact mul_nonpos_of_nonneg_of_nonpos hL' (sub_nonpos.mpr h.2.2)
  constructor
  · simp [cell, frame, ha, hb]
  · rw [profile, max_eq_left h.1.le]
    refine min_eq_left (le_min (le_max_of_le_left ?_) (le_max_of_le_left ?_)) <;>
      linarith [h.1]
private lemma frame_profile (hL : 20 ≤ L) : ApertureProfile (frame L).F where
  le := profile_le L
  eqOn h := (in_aperture hL h).2
  outside {x} h := by
    apply le_antisymm _ ((frame L).F.apply_nonneg x)
    by_contra! hp
    obtain ⟨hx, ha, hb⟩ := (profile_pos ..).mp hp
    exact h (in_plus hL hx ha hb)
private lemma eventual_profile (x : Plane) :
    ∀ᶠ L in atTop, (frame L).F x = aperture.indicator (fun x => x 0) x := by
  have h (c : ℝ) : ∀ᶠ L in atTop, L * c < 2 * x 0 → c ≤ 0 := by
    rcases le_or_gt c 0 with hc | hc
    · exact .of_forall (fun _ _ => hc)
    · filter_upwards [eventually_ge_atTop (2 * x 0 / c)] with L hL h
      exact (h.not_ge ((div_le_iff₀ hc).mp hL)).elim
  filter_upwards [eventually_ge_atTop (20 : ℝ), h (2 * x 0 - x 1), h (x 1 - 3 * x 0)]
    with L hL hlo hhi
  by_cases hx : x ∈ aperture
  · rw [Set.indicator_of_mem hx]
    exact (frame_profile hL).eqOn hx
  rw [Set.indicator_of_notMem hx]
  apply le_antisymm _ ((frame L).F.apply_nonneg x)
  by_contra! hp
  rw [profile_pos, dot_a, dot_b] at hp
  exact hx ⟨hp.1, sub_nonpos.mp (hlo hp.2.1), sub_nonpos.mp (hhi hp.2.2)⟩
private lemma tendsto_mass :
    Tendsto (fun L => ∫ x, (frame L).F x ∂angular) atTop (𝓝 apertureMass) := by
  rw [apertureMass, ← integral_indicator measurableSet_aperture]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : Plane => max (x 0) 0)
  · exact .of_forall (fun L => (frame L).F.continuous.aestronglyMeasurable)
  · refine .of_forall (fun L => .of_forall (fun x => ?_))
    rw [Real.norm_of_nonneg ((frame L).F.apply_nonneg x)]
    exact profile_le ..
  · exact Continuous.integrable_angular (by fun_prop)
  · exact .of_forall (fun x => tendsto_const_nhds.congr' (EventuallyEq.symm (eventual_profile x)))
private lemma no_escape {P : Momentum} (hL : 20 ≤ L) (hs : P.s = 1)
    (ha : P.coord (a L) ≤ ((3 / 4 : ℝ) : EReal))
    (hb : P.coord (b L) ≤ ((3 / 4 : ℝ) : EReal)) :
    P ∈ Set.range Momentum.of := by
  suffices P ∈ Momentum.of '' Metric.closedBall 0 5 from Set.image_subset_range _ _ this
  apply ((isCompact_closedBall ..).image Momentum.continuous_of).isClosed.mem_of_tendsto
    P.tendsto_rigid_of
  filter_upwards [
      (Momentum.stableObs_s.eq 1).eventually (P := P) (by rw [hs, EReal.coe_one]),
      ((Momentum.stableObs_coord _).le _).eventually ha,
      ((Momentum.stableObs_coord _).le _).eventually hb]
    with x hx ax bx
  rw [Momentum.of_s, EReal.coe_eq_coe_iff] at hx
  rw [Momentum.of_coord, EReal.coe_le_coe_iff] at ax bx
  refine ⟨x, mem_closedBall_zero_iff.mpr ?_, rfl⟩
  obtain ⟨_, hlo, hhi⟩ :=
    in_plus (x := x) hL (by linarith) (by linarith) (by linarith)
  have : 0 ≤ x 1 := by linarith
  have : x 1 ≤ 4 := by linarith
  nlinarith [plane_norm_sq x]
private lemma frame_good (hL : 20 ≤ L) : (frame L).Good where
  aperture_profile := frame_profile hL
  width := by
    rw [add_comm, ← le_sub_iff_add_le, Cell.width_sup_seg_sub, div_eq_inv_mul]
    apply mul_apertureMass_le
    · exact Continuous.integrable_angular (by fun_prop)
    · exact fun _ => le_max_right ..
    · intro x hx
      apply le_max_of_le_left
      rw [finalSite, real_inner_smul_left, axis_inner, one_div]
      exact (le_sub_self_iff _).mpr (in_aperture hL hx).1
  integral := by
    let g := Profile.span (frame L).anchors
    let f := (frame L).F ⊔ g
    have hf := f.continuous.integrable_angular
    have hg := g.continuous.integrable_angular
    change apertureMass ≤ f.mass - g.mass
    rw [Profile.mass, Profile.mass, ← integral_sub hf hg, ← one_mul apertureMass]
    refine mul_apertureMass_le _ (hf.sub hg) (fun _ => sub_nonneg.mpr (le_max_right ..)) ?_
    intro x hx
    rw [one_mul]
    obtain ⟨h, he⟩ := in_aperture hL hx
    have : g x ≤ 0 := h
    exact (he.ge.trans (le_max_left _ (g x))).trans ((le_sub_self_iff _).mpr this)
  placement P hs := by
    refine or_iff_not_imp_left.mpr ?_
    intro h
    push Not at h
    have ha := h (a L) (by simp [frame])
    have hb := h (b L) (by simp [frame])
    obtain ⟨x, rfl⟩ := no_escape hL hs ha hb
    rw [Momentum.of_s, ← EReal.coe_one, EReal.coe_eq_coe_iff] at hs
    rw [Momentum.of_coord, EReal.coe_le_coe_iff] at ha hb
    refine ⟨x, in_plus hL (by linarith) (by linarith) (by linarith), rfl, hs, ?_⟩
    intro i
    refine ⟨tip L i, Finset.mem_singleton_self _, ?_⟩
    rw [Momentum.of_coord, EReal.coe_lt_coe_iff]
    fin_cases i <;> simp [tip, inner_sub_left, real_inner_smul_left] <;> linarith
theorem exists_good {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ReadFrame, r.Good ∧ r.F.mass ≤ apertureMass + ε := by
  obtain ⟨L, hL, h⟩ := ((eventually_ge_atTop 20).and
    (tendsto_mass.eventually (ge_mem_nhds (lt_add_of_pos_right apertureMass hε)))).exists
  exact ⟨frame L, frame_good hL, h⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.ReadFrame
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Carry ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {sa : ScaleParams} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {D n : ℕ} {r : ReadFrame}
variable {E ι : Type}
noncomputable section
private def carryOverhead (Q : DigitPrime K) : ℝ :=
  2 + 2 * Q.C + log 3 + log 2
private def carryWidth (Q : DigitPrime K) (m : ℕ) : ℝ :=
  slack m + carryOverhead Q
private lemma carryWidth_nonneg (Q : DigitPrime K) (m : ℕ) :
    0 ≤ carryWidth Q m := by
  apply add_nonneg (slack_nonneg m)
  unfold carryOverhead
  have := Q.C_pos
  positivity
private abbrev Extended (Q : DigitPrime K) (s : Scale Q.q sa) (w : Fin n → E → 𝓞 K) :=
  Shares (Fin 3) (residue Q s.N w)
private abbrev Box (Q : DigitPrime K) (s : Scale Q.q sa) :=
  WidthBox K (carryWidth Q s.m)
variable {y w : Fin n → E → 𝓞 K}
private def liftPart (i : Fin n) (j : Fin 3) (z : Extended Q s w) : 𝓞 K :=
  Q.rep s.N (z.part j i)
private def Decomposition (c : Extended Q s w → Fin n → Box Q s) : Prop :=
  ∀ i, w i ∘ Shares.base =
    (∑ j : Fin 3, liftPart i j) + fun z => Q.β s.N * (c z i).val
private def close (V : View Plane E) (r : ReadFrame) (c : Extended Q s w → Fin n → Box Q s) :
    View Plane (Extended Q s w) :=
  V.read (residue Q s.N w) r.shares ⊔ View.copy axis c
private lemma exists_carry (hw : ∀ i t, WidthLE (w i t) (accWidth Q s s.N)) :
    ∃ c : Extended Q s w → Fin n → Box Q s, Decomposition c := by
  suffices hc : ∀ (z : Extended Q s w) (i), ∃ b : Box Q s,
      w i z.base = (∑ j, liftPart i j z) + Q.β s.N * b.val by
    choose c hc using hc
    refine ⟨c, fun i => funext fun z => ?_⟩
    rw [Pi.add_apply, Finset.sum_apply]
    exact hc z i
  intro z i
  let x := w i z.base - ∑ j, liftPart i j z
  have hd : Q.β s.N ∣ x := by
    rw [← Q.red_eq_zero]
    unfold x
    rw [map_sub, map_sum]
    simp_rw [liftPart, Q.red_rep]
    rw [← Finset.sum_apply, ← finsum_eq_sum_of_fintype, z.sum_part, residue, sub_self]
  have hu : WidthLE (∑ j, liftPart i j z) (s.N * Q.c + Q.C + log 3) := by
    simpa using WidthLE.sum (f := fun j => liftPart i j z) (s := Finset.univ)
      (fun _ _ => Q.width_rep _ _)
  have ht : WidthLE (Q.div s.N x) (carryWidth Q s.m) := by
    apply (Q.width_div s.N ((hw i z.base).sub hu)).mono
    rw [accWidth, credit_end, carryWidth, carryOverhead]
    rcases max_choice (s.N * Q.c + slack s.m + 2)
      (s.N * Q.c + Q.C + log 3) with h | h <;>
      rw [h] <;> linarith [Q.C_pos, slack_nonneg s.m,
        log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
  refine ⟨⟨Q.div s.N x, ht⟩, ?_⟩
  change _ = _ + Q.β s.N * Q.div s.N x
  rw [Q.mul_div hd]
  exact (add_sub_cancel ..).symm
section
variable [Finite E] [Fintype ι] {V : View Plane E} {a : ι → Low Q E}
variable {c : Extended Q s w → Fin n → Box Q s}
private lemma admissible (prog : Progress s H J D r s.N V a y w)
    (hr : r.Good) (hc : Decomposition c)
    (C : ℕ) (hC : D + 3 ≤ C)
    (hy : outputWidth Q s.m ≤ s.m * Q.c + C * √(log s.m)) :
    Admissible Q s C (close V r c) (fun i => (a i).comap Shares.base)
      (fun i => y i ∘ Shares.base) := by
  have hclose : V.comap Shares.base ≤ (close V r c).center :=
    (V.comap_le_read _ _).trans (le_sup_left.trans le_sup_left)
  refine ⟨(prog.low.pull hclose).mono ?_ ?_, fun i z => (prog.output i z.base).mono hy, ?_⟩
  · rw [Scale.N, Nat.cast_mul, Nat.cast_pow, mul_mul_mul_comm, ← pow_two, ← pow_add]
    have : (1 : ℝ) ≤ s.b := by exact_mod_cast s.b_pos
    gcongr
    norm_num
  · calc
      _ ≤ (s.m : ℝ) ^ 3 * (s.m : ℝ) ^ D := by gcongr; exact s.N_le
      _ ≤ _ := by
        rw [mul_comm, ← pow_add]
        exact pow_le_pow_right₀ (by exact_mod_cast s.m_pos) hC
  intro k _ A t ht i P hP
  rcases hr.placement P hP with ⟨u, hu, hg⟩ | ⟨x, hx, rfl, hs, hj⟩
  ·
    exact ht.available.pass (View.Has.holds fun _ _ h => prog.has i u hu (hclose h)) hg
  have hdiff : A.Pass s.m (t.eval ((w i - y i) ∘ Shares.base)) (.of x) :=
    prog.tag (t.project _) (ht.project hclose) i x hx hs
  suffices hw : A.Pass s.m (t.eval (w i ∘ Shares.base)) (.of x) by
    have h := hw.sub hdiff
    rw [← map_sub] at h
    convert h using 2
    exact funext fun _ => (sub_sub_cancel ..).symm
  rw [hc i, map_add, map_sum]
  apply SpectralAlgebra.Pass.add
  · refine A.pass_sum fun j _ => ?_
    obtain ⟨u, hu, hg⟩ := hj j
    refine ht.available.pass (View.Has.holds fun z z' h => ?_) hg
    have ez : z.part j = z'.part j := V.has_read_part _ _ j u hu h.1.1
    rw [liftPart, liftPart, ez]
  · have haxis : ((3 / 4 : ℝ) : EReal) < (Momentum.of x).coord axis := by
      rw [Momentum.of_coord, axis_inner, hs, EReal.coe_lt_coe_iff]
      norm_num
    refine ht.available.pass (View.Has.holds fun z z' h => ?_) haxis
    rw [h.1.2 rfl]
private lemma gain_bound [Nonempty E] [NeZero n] [FiniteRead]
    (prog : Progress s H J D r s.N V a y w) (c : Extended Q s w → Fin n → Box Q s) :
    quota Q s D s.N - s.N * log Q.q * r.F.mass - log (Nat.card (Box Q s)) ≤
      gain H J (close V r c) (fun i => (a i).comap Shares.base) (fun i => y i ∘ Shares.base) := by
  have hH := (H.center_sup_le (V.read (residue Q s.N w) r.shares) _).trans
    (add_le_add le_rfl (H.center_copy_le axis c))
  rw [OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.width_pair, dist_zero_left, norm_axis, one_mul,
    log_card_fin_fun] at hH
  have hread := H.readCost_le V (residue Q s.N w) r.F
  rw [log_card_vec] at hread
  have hJ :
      J.center ((V.withFinal a y).read (residue Q s.N w) r.shares) ≤
        J.center ((close V r c).withFinal (fun i => (a i).comap Shares.base)
          (fun i => y i ∘ Shares.base)) := by
    apply J.center_mono
    rintro _ _ _ ⟨⟨⟨⟨hV, hshare⟩, _⟩, hl⟩, hy⟩
    exact ⟨⟨⟨hV, hl⟩, hy⟩, hshare⟩
  have base : ∀ G : Type, [AddCommGroup G] → [Finite G] →
      H.baseline G r.shares = J.baseline G r.shares := by
    intro G _ _
    rw [H.baseline_eq, J.baseline_eq]
  have hp := prog.price
  rw [ReadFrame.F, H.readCost_mask, Price.maskCost, base] at hread
  rw [ReadFrame.F, J.readCost_mask, Price.maskCost] at hp
  rw [gain, le_div_iff₀ (by exact_mod_cast NeZero.pos n), charge_comap, ReadFrame.F]
  unfold close at hJ ⊢
  linear_combination hH + hread + hJ + hp
end
private lemma eventually_margin (Q : DigitPrime K) (D : ℕ) (R : ℝ) :
    ∀ᶠ s in Scale.large Q.q sa, ∃ r : ReadFrame, r.Good ∧
      R ≤ quota Q s D s.N - s.N * log Q.q * r.F.mass - log (Nat.card (Box Q s)) := by
  have hq := log_q_pos Q
  have hv : 0 < apertureMass * log Q.q / 100 := by
    have := apertureMass_pos
    positivity
  filter_upwards [Scale.tendsto_m.eventually (eventually_extra_dominates
    (R + 2 * penalty Q D + log Q.q + Module.finrank ℚ K * (carryOverhead Q + log 3))
    (Module.finrank ℚ K) hv)] with s hs
  have hN : (0 : ℝ) < s.N := by exact_mod_cast s.m_pos.trans_le s.m_le_N
  obtain ⟨r, hr, h⟩ := ReadFrame.exists_good (one_div_pos.mpr hN)
  refine ⟨r, hr, ?_⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ hN] at h
  have hcard : log (Nat.card (Box Q s)) ≤
      Module.finrank ℚ K * (slack s.m + carryOverhead Q + log 3) :=
    log_card_widthBox_le K (carryWidth_nonneg _ _)
  rw [quota, credit_end]
  linear_combination hs + log Q.q * h + hcard
lemma unboundedGain_of_full_precision [FiniteRead] (D : ℕ)
    (h : ∀ᶠ s in Scale.large Q.q sa, ∀ r : ReadFrame, r.Good →
      ∃ (n : ℕ) (_ : NeZero n), Attainable Q s H J D r n s.N) :
    UnboundedGain Q sa H J := by
  obtain ⟨C, hC⟩ := exists_nat_gt (max Q.c (D + 3 : ℝ))
  rw [max_lt_iff] at hC
  refine ⟨C, fun R => ?_⟩
  filter_upwards [h, eventually_margin Q D R,
    Scale.tendsto_m.eventually (eventually_outputWidth_le Q hC.1)]
    with s hs ⟨r, hr, hm⟩ hy
  obtain ⟨n, _, E, _, _, ι, _, V, a, y, w, prog⟩ := hs r hr
  obtain ⟨c, hc⟩ := exists_carry prog.width
  exact ⟨_, inferInstance, inferInstance, ι, inferInstance, n, inferInstance,
    close V r c, _, _, admissible prog hr hc C (by exact_mod_cast hC.2.le) hy,
    hm.trans (gain_bound prog c)⟩
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Diagonal ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
section label
variable (m n : ℕ)
private abbrev Label : Type :=
  (Fin n → ZMod (Q.q ^ m)) × (Fin n → ZMod (Q.q ^ extra m))
variable {n}
private noncomputable def output (i : Fin n) (t : Label Q m n) : 𝓞 K :=
  Q.rep m (t.1 i) + Q.β m * Q.rep (extra m) (t.2 i)
private lemma red_output (t : Label Q m n) (i : Fin n) :
    Q.red m (output Q m i t) = t.1 i := by
  rw [output, map_add, Q.red_rep, map_mul, Q.red_β, zero_mul, add_zero]
private lemma output_injective : Function.Injective
    (fun t : Label Q m n => fun i => output Q m i t) := by
  intro t u h
  have h₀ : t.1 = u.1 := by
    funext i
    rw [← red_output, ← red_output, show output Q m i t = output Q m i u from congrFun h i]
  refine Prod.ext h₀ ?_
  funext i
  have e : output Q m i t = output Q m i u := congrFun h i
  rw [output, output, h₀] at e
  have h₁ := mul_left_cancel₀ (Q.β_ne_zero m) (add_left_cancel e)
  simpa using congrArg (Q.red (extra m)) h₁
private lemma output_width (i : Fin n) (t : Label Q m n) :
    WidthLE (output Q m i t) (outputWidth Q m) := by
  apply (WidthLE.add (Q.width_rep _ _) ((Q.width_β m).mul (Q.width_rep _ _))).mono
  have h := mul_nonneg (Nat.cast_nonneg (extra m)) Q.c_pos.le
  rw [outputWidth, add_le_add_iff_right]
  exact max_le (by linarith [Q.C_pos]) (by linarith)
variable (n)
private def diagonal (a : Finset Plane) : View Plane (Label Q m n) :=
  (View.copies a id).prod (View.copies a id)
private def emptyLows : Empty → Low Q (Label Q m n) := Empty.elim
variable (a : Finset Plane)
private lemma rel_diagonal (u : Plane) (x y : Label Q m n) :
    (diagonal Q m n a).rel u x y ↔ (u ∈ a → x = y) := by
  simp only [diagonal, View.rel_prod, View.rel_copies, id_eq, Prod.ext_iff, imp_and]
private lemma final_diagonal :
    (diagonal Q m n a).withFinal (emptyLows Q m n) (output Q m) =
      diagonal Q m n (insert finalSite a) := by
  apply View.ext; intro _ _ _
  simp only [View.withFinal, View.rel_sup, View.rel_withLows, rel_diagonal,
    IsEmpty.forall_iff, and_true, View.rel_copy, (output_injective Q m).eq_iff,
    Finset.mem_insert, or_imp]
  exact and_comm
private lemma price_diagonal {k : Type} [Field k] (p : ColdPrice k) :
    p.center (diagonal Q m n a) =
      (Cell.hull a).width * (n * (m * log Q.q)) +
        (Cell.hull a).width * (n * (extra m * log Q.q)) := by
  rw [diagonal, p.center_prod, p.center_copies, p.center_copies, Cell.width_hull,
    log_card_vec, log_card_vec]
private lemma price_read {k : Type} [Field k] (p : ColdPrice k) [FiniteRead] (f : Profile) :
    p.readCost (diagonal Q m n a) (residue Q m (output Q m)) f =
      n * (m * log Q.q) * ((f ⊔ Profile.span a).mass - (Profile.span a).mass) := by
  have e : residue (n := n) Q m (output Q m) = id ∘ Prod.fst :=
    funext fun _ => funext fun _ => red_output ..
  rw [e, diagonal, p.readCost_prod_fst, p.readCost_diag, log_card_vec]
end label
private lemma span_mass (a : Finset Plane) :
    (Profile.span a).mass = (Cell.hull a).width :=
  (Cell.width_eq_angular _).symm
variable {Q} {sa : ScaleParams} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {D n : ℕ} {r : ReadFrame}
lemma attainable_initial [FiniteRead] (fit : Fits Q D s) (hr : r.Good) :
    Attainable Q s H J D r n s.m := by
  refine ⟨Label Q s.m n, inferInstance, inferInstance, Empty, inferInstance,
    diagonal Q s.m n r.anchors, emptyLows Q s.m n, output Q s.m, output Q s.m, {
      low := ?_
      has i u hu := fun _ _ h => congrArg _ ((rel_diagonal ..).mp h hu)
      output := output_width Q s.m
      width i e := (output_width Q s.m i e).mono fit.initial
      tag _ _ _ _ _ _ := by simp
      price := ?_
    }⟩
  · constructor
    · exact fun i => i.elim
    · rw [Fintype.sum_empty]; positivity
    · rw [Fintype.card_empty, Nat.cast_zero]; positivity
    all_goals exact fun i => i.elim
  rw [final_diagonal, price_diagonal, price_diagonal, price_read, span_mass, charge,
    Fintype.sum_empty, sub_zero]
  have block :
      apertureMass ≤
        (r.F ⊔ Profile.span (insert finalSite r.anchors)).mass - (Cell.hull r.anchors).width := by
    rw [← span_mass]
    exact hr.integral.trans <| sub_le_sub (Profile.mass_mono
      (sup_le_sup le_rfl (Profile.span_mono (Finset.subset_insert _ _)))) le_rfl
  have extraBlock :
      (Cell.hull r.anchors).width + apertureMass / 100 ≤
        (Cell.hull (insert finalSite r.anchors)).width := by
    rw [Cell.hull_insert, sup_comm]
    exact hr.width
  unfold quota
  have := log_q_pos Q
  have loss := mul_nonneg (credit_nonneg s.m_le_N) (penalty_nonneg Q D)
  linear_combination (n : ℝ) * s.m * log Q.q * block +
    (n : ℝ) * extra s.m * log Q.q * extraBlock + (n : ℝ) * loss
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.UnboundedGain ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open Filter Primes
theorem unboundedGain_of_digitCircuits [ReadKnowledge]
    {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
    {sa : ScaleParams} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
    (hdigit : HasDigitCircuits Q sa H J) :
    UnboundedGain Q sa H J := by
  obtain ⟨D, hd⟩ := hdigit
  apply unboundedGain_of_full_precision D
  filter_upwards [hd, eventually_fits Q D] with s hs fit r hr
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and
    (eventually_all.mpr fun d => hs d _ hr.aperture_profile)).exists
  refine ⟨n, ⟨hn.ne'⟩, ?_⟩
  suffices ∀ j, s.m ≤ j → j ≤ s.N → Attainable Q s H J D r n j from this _ s.m_le_N le_rfl
  intro j hlo
  induction j, hlo using Nat.le_induction with
  | base => exact fun _ => attainable_initial fit hr
  | succ j hlo ih =>
    intro hj
    obtain ⟨_, _, _, _, _, _, _, _, _, digit⟩ := h ⟨j, hlo, hj⟩
    exact (ih (Nat.le_of_lt hj)).step fit hr digit
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end


theorem OMA.solution : OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2_H4_R1_H4_R1.H2 := by
  intro hRK K _ _ Q sa H J hd
  haveI := hRK
  exact OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.unboundedGain_of_digitCircuits hd
