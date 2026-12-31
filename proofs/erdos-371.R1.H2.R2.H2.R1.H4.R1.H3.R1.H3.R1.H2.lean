import OMAReductions.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H3_R1
/-!
改编自 OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15 的 JointDickman，
素数倒数估计取自 erdos-371.R1.H1 已移植的 PrimeNumberTheoremAnd
c39a751132c88b6e8080b74c74023fd95b3d8be0。按依赖裁剪并缩短局部引理名。
-/
namespace Erdos970

open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

end Erdos970

namespace Erdos970

namespace Real

open _root_.Real _root_.Filter _root_.Asymptotics

end Real

section Issue1584
open _root_.MeasureTheory _root_.Set _root_.Filter _root_.Topology

end Issue1584

namespace Mertens

open _root_.Real Erdos970.Real _root_.Finset _root_.Filter _root_.Asymptotics _root_.Topology
open ArithmeticFunction hiding log

lemma zcM {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa

theorem znd {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)

lemma zkG {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

theorem znc {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [zkG (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

theorem zgr {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x

theorem zgt (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d = log x + E₁Λ x := by
    grind

theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    zgr ▸ znc hx
  _ = _ := by ring

theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, zgr]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact znd hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

theorem zgu {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]

theorem E₁Λ.bounded' : ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun x hx ↦ zgu hx⟩

theorem E₁Λ.bounded : E₁Λ =O[atTop] (fun _ ↦ (1:ℝ)) := by
  simp only [isBigO_iff, norm_eq_abs, norm_one, mul_one,
    eventually_atTop]
  exact ⟨log 4 + 4, 1, fun _ hx ↦ zgu hx⟩

noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x

theorem zgs (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
    grind

theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity

theorem E₁p.le {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]

noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0

lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl

theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity

private lemma zeD :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : (t + 2) ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind), deriv_comp_add_const, deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1, rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]

private lemma zdP :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)

private lemma zfN :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := (1 : ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith

private lemma zgx :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp

private lemma zfz :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' zfN zdP zgx

private lemma zkF :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' zfN zdP zgx]
  ring_nf

private lemma znh :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact zeD.summable_of_integrableOn_Ioi_zero zfz zdP

private lemma znb :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact zeD.tsum_add_one_le_integral zfz zdP
  _ = _ := by
    exact zkF

theorem E₁.le : E₁ ≤ (5 * log 2 + 3) / 4 := by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
    rw [← E₁.summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n : ℕ), (3 / 2) * (log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact znh.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [znb]
    ring_nf
    rfl

theorem E₁.nonneg : E₁ ≥ 0 :=
  tsum_nonneg E₁.summand_nonneg

theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p

theorem E₁p.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx]

theorem zne {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]

theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ zne  hx⟩

noncomputable abbrev γ : ℝ := (∫ t in Set.Ioi 2, E₁Λ t / (t * log t^2)) + 1 - log (log 2)

noncomputable abbrev E₂Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ

lemma zew {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [zcM hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa

private theorem zgq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← zew (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← zew (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← zew (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)

private theorem zci {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)

private theorem zdr {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁Λ x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁Λ.bounded'
  apply MeasureTheory.Integrable.mono (zci c hx)
  · have h : Measurable (fun x : ℝ => ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d) := (show Measurable (fun n : ℕ => ∑ d ∈ Ioc 0 n, (Λ d) / d) from measurable_from_top).comp (by fun_prop : Measurable (fun x : ℝ => ⌊x⌋₊))
    exact Measurable.aestronglyMeasurable (by unfold E₁Λ; fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

private theorem zcH {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (zci c hx)
  · have h : Measurable (fun x : ℝ => ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p) := (show Measurable (fun n : ℕ => ∑ p ∈ Ioc 0 n with p.Prime, (log p) / p) from measurable_from_top).comp (by fun_prop : Measurable (fun x : ℝ => ⌊x⌋₊))
    exact Measurable.aestronglyMeasurable (by unfold E₁p; fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

lemma zfk {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field

lemma zfA {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [zfk]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact zfk (by linarith)

lemma zfB {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)

theorem E₂Λ.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂Λ x = E₁Λ x / log x - ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) := by
  unfold E₂Λ
  rw [← zcM (Nat.le_floor (by grind)) (by simp)]
  conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field : Λ n / (n * log n) = (Λ n / n) / log n)]
  rw [zgq hx]
  rw [zcM (Nat.le_floor (by grind)) (by simp), zgt]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, Λ n / n) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁Λ t / (t * log t ^ 2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [zcM (Nat.le_floor (by grind)) (by simp), zgt]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [zfA hx, add_div, div_self (by simp; grind)]
    unfold γ
    calc
    _ = E₁Λ x / log x + (∫ (x : ℝ) in 2..x, E₁Λ x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁Λ t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (zdr (by rfl)) (zdr hx)]
      ring
  · exact zfB hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact zdr (x := 2) (by rfl)|>.mono (by grind) (by rfl)

private theorem zcV {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (zci c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp

theorem E₂Λ.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂Λ.eq hx, abs_le']
    constructor
    · grw [E₁Λ.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≥ - 2 / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (zci (-2) hx)
            (zdr hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _ := zcV (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (zdr hx)
            (zci (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _ := zcV (log 4 + 4) hx
    grw [this]
    grind

section
open MeasureTheory Set

namespace LogZetaInteg

private noncomputable def c (d : ℕ) : ℝ := Λ d / (d * Real.log d)

private noncomputable def f (s : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
    c d * (Set.Ici (d:ℝ)).indicator (fun x => x ^ (-s)) x

@[simp] private lemma c_zero : c 0 = 0 := by simp [c]
@[simp] private lemma c_one : c 1 = 0 := by simp [c, vonMangoldt_apply_one]

end LogZetaInteg
end

section
open MeasureTheory Set

end

noncomputable def M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)

theorem M.le : M ≤ (log 4 + 4) / log 2 + 1 - log (log 2) := calc
    _ ≤ (∫ t in Set.Ioi 2, (log 4 + 4) / (t * log t^2)) + 1 - log (log 2) := by
      unfold M; gcongr with x hx
      · exact zcH (by norm_num)
      · exact zci _ (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.le (by linarith)
    _ = _ := by rw [zcV _ (by norm_num)]

theorem M.ge : M ≥ (-2 - E₁) / log 2 + 1 - log (log 2) := calc
    _ ≥ (∫ t in Set.Ioi 2, (-2 - E₁) / (t * log t^2)) + 1 - log (log 2) := by
      unfold M; gcongr with x hx
      · exact zci _ (by norm_num)
      · exact zcH (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.ge (by linarith)
    _ = _ := by rw [zcV _ (by norm_num)]

noncomputable abbrev E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M

theorem E₂p.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← zcM (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [zgq hx, zcM (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [zgs]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [zcM (Nat.le_floor (by grind)) (by simp), ← sum_filter, zgs]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [zfA hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (zcH (by rfl)) (zcH hx)]
      ring
  · exact zfB hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact zcH (x := 2) (by rfl)|>.mono (by grind) (by rfl)

theorem E₂p.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂p.eq hx, abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (zci (-2 - E₁) hx)
            (zcH hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := zcV (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (zcH hx)
            (zci (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := zcV (log 4 + 4) hx
    grw [this]
    grind

end Mertens
end Erdos970
namespace OAI
namespace JointDickman
open ArithmeticFunction Finset
noncomputable def zbt (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if Squarefree n then z ^ cardFactors n else 0, by simp⟩
noncomputable def zmU (E : Finset ℕ) (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else
    if n.primeFactors ⊆ E then (-z) ^ cardFactors n else 0, by simp⟩
noncomputable def zaJ (E : Finset ℕ) (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if Disjoint n.primeFactors E then zbt z n else 0, by simp⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def zmW (z Y : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊, zbt z n
noncomputable def zdy (z : ℝ) : ℝ :=
  (∏' p : {p : ℕ // p.Prime},
    (1 + z / (p.val : ℝ)) * (1 - 1 / (p.val : ℝ)) ^ z) / Real.Gamma z
namespace PublishedInputs
def znI : Prop :=
  ∀ z : ℝ, z = 1 / 4 ∨ z = 1 / 2 →
    ∃ c : ℕ → ℝ, c 0 = zdy z ∧ 0 < c 0 ∧
      ∀ H : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 3 ≤ Y →
        |zmW z Y -
          Y * ∑ j ∈ range (H + 1), c j * (Real.log Y) ^ (z - 1 - j)| ≤
            C * Y * (Real.log Y) ^ (z - 2 - H)
def PrimeReciprocalMertensInput : Prop :=
  ∃ M C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime, 1 / (p : ℝ)) -
      Real.log (Real.log x) - M| ≤ C / Real.log x
def znG : Prop :=
  Tendsto (fun x : ℝ => Real.log x *
    ∏ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)))
    atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant)))
end PublishedInputs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Asymptotics
open scoped Topology
noncomputable def zdb : ℝ := (1 - Real.log 2) / 2
noncomputable def zaz (τ : ℝ) : ℝ := zdb + τ * Real.log 2
noncomputable def zaK : ℝ := 1 / 1000
theorem znx : 0 < zdb := by
  have h := Real.log_two_lt_d9
  unfold zdb
  linarith
theorem zgA : Monotone zaz := by
  intro a b hab
  unfold zaz
  have hmul := mul_le_mul_of_nonneg_right hab
    (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
  linarith
theorem zmI :
    2 * zaz zaK < (32 / 100 : ℝ) ∧
      (7 / 100 : ℝ) < 1 - 6 * zaz zaK ∧
      (229 / 1000 : ℝ) < 1 - 5 * zaz zaK := by
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  unfold zaz zdb zaK
  constructor
  · linarith
  constructor <;> linarith
theorem zny {τ : ℝ} (hτ : τ ≤ zaK) :
    2 * zaz τ < (32 / 100 : ℝ) ∧
      (7 / 100 : ℝ) < 1 - 6 * zaz τ ∧
      (229 / 1000 : ℝ) < 1 - 5 * zaz τ := by
  have hm := zgA hτ
  obtain ⟨h₂, h₆, h₅⟩ := zmI
  constructor
  · linarith
  constructor <;> linarith
theorem zfV {a b : ℝ} (hab : a < b) :
    Tendsto (fun B : ℝ => B ^ a / B ^ b) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  rw [← Real.rpow_sub hB]
  congr 1
  ring
theorem zfU {k : ℕ} (hk : k < 1000) :
    Tendsto (fun B : ℝ => B ^ k / B ^ (1000 : ℕ)) atTop (𝓝 0) := by
  have h : (k : ℝ) < (1000 : ℝ) := by exact_mod_cast hk
  have hlim := zfV h
  change Tendsto (fun B : ℝ => B ^ (k : ℝ) / B ^ ((1000 : ℕ) : ℝ))
    atTop (𝓝 0) at hlim
  simpa only [Real.rpow_natCast] using hlim
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology BigOperators
noncomputable def zaB (N y : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p : ℝ))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def zbY (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)
theorem zes (N : ℕ) :
    Nat.primesLE N = (Icc 2 N).filter Nat.Prime := by
  apply Finset.ext
  intro p
  simp only [Nat.mem_primesLE, mem_filter, mem_Icc]
  constructor
  · rintro ⟨hle, hp⟩
    exact ⟨⟨hp.two_le, hle⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨hle, hp⟩
theorem zkN {N y : ℝ} (hy : 0 ≤ y) :
    zaB N y = Nat.primesLE ⌊N⌋₊ \ Nat.primesLE ⌊y⌋₊ := by
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff]
  simp only [zaB, Finset.mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpN, hp⟩, hpy⟩
    refine ⟨⟨hpN, hp⟩, ?_⟩
    rintro ⟨hpy', _⟩
    exact (not_le_of_gt hpy) ((Nat.le_floor_iff hy).mp hpy')
  · rintro ⟨⟨hpN, hp⟩, hnot⟩
    refine ⟨⟨hpN, hp⟩, ?_⟩
    by_contra h
    exact hnot ⟨Nat.le_floor (le_of_not_gt h), hp⟩
theorem zkO {N y : ℝ} (hy : 0 ≤ y) (hyN : y ≤ N) :
    (∑ p ∈ zaB N y, 1 / (p : ℝ)) = zbY N - zbY y := by
  have hsub : Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊N⌋₊ := by
    intro p hp
    obtain ⟨hpy, hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpy.trans (Nat.floor_mono hyN), hp⟩
  rw [zkN hy]
  exact eq_sub_of_add_eq (sum_sdiff hsub)
namespace PublishedInputs
end PublishedInputs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def zac {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (S : Finset α) : ℝ :=
  (∏ p ∈ S, q p) * ∏ p ∈ P \ S, (1 - q p)
theorem zcr {α : Type*} [DecidableEq α]
    {P S : Finset α} {q : α → ℝ} (hS : S ⊆ P)
    (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1) :
    0 ≤ zac P q S := by
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun p hp => (hq p (hS hp)).1)
  · exact Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hq p
      (Finset.mem_sdiff.mp hp).1).2)
theorem zcQ {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) :
    ∑ S ∈ P.powerset, zac P q S = 1 := by
  simp only [zac]
  rw [← Finset.prod_add]
  simp
theorem zdC {α : Type*} [DecidableEq α]
    (P : Finset α) (q v : α → ℝ) :
    ∑ S ∈ P.powerset, zac P q S * (∏ p ∈ S, v p) =
      ∏ p ∈ P, (1 - q p + q p * v p) := by
  calc
    _ = ∑ S ∈ P.powerset,
        (∏ p ∈ S, q p * v p) * ∏ p ∈ P \ S, (1 - q p) := by
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.prod_mul_distrib]
      unfold zac
      ring
    _ = _ := by rw [← Finset.prod_add]; congr 1; ext p; ring
theorem zeq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {S T : Finset ℕ} (hS : S ⊆ P) (hT : T ⊆ P)
    (heq : (∏ p ∈ S, p) = ∏ p ∈ T, p) : S = T := by
  have hSF := Nat.primeFactors_prod (fun p hp => hP p (hS hp))
  have hTF := Nat.primeFactors_prod (fun p hp => hP p (hT hp))
  rw [← hSF, ← hTF, heq]
noncomputable def zbO (P : Finset ℕ) (z : ℝ) (n : ℕ) : ℝ :=
  ∑ S ∈ P.powerset, if (∏ p ∈ S, p) = n then
    zac P (fun p => z / p) S else 0
theorem zlC {P S : Finset ℕ} (z : ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hS : S ⊆ P) :
    zbO P z (∏ p ∈ S, p) =
      zac P (fun p => z / p) S := by
  classical
  unfold zbO
  rw [Finset.sum_eq_single S]
  · simp
  · intro T hT hTS
    have hne : (∏ p ∈ T, p) ≠ ∏ p ∈ S, p :=
      fun heq => hTS (zeq hP (Finset.mem_powerset.mp hT) hS heq)
    simp [hne]
  · intro hn
    exact False.elim (hn (Finset.mem_powerset.mpr hS))
theorem zlD {P : Finset ℕ} (z : ℝ) (n : ℕ)
    (hn : n ∉ P.powerset.image (fun S => ∏ p ∈ S, p)) :
    zbO P z n = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro S hS
  have hne : (∏ p ∈ S, p) ≠ n := fun heq =>
    hn (Finset.mem_image.mpr ⟨S, hS, heq⟩)
  simp [hne]
theorem zjT {α : Type*} [DecidableEq α]
    {S T : Finset α} (hT : T ⊆ S) (L R : ℝ) (hR : 0 ≤ R) :
    (L * Real.sqrt R * (1 / 2 : ℝ) ^ T.card) *
        (Real.sqrt R * (1 / 2 : ℝ) ^ (S \ T).card) =
      L * R * (1 / 2 : ℝ) ^ S.card := by
  calc
    _ = L * (Real.sqrt R * Real.sqrt R) *
        ((1 / 2 : ℝ) ^ T.card * (1 / 2 : ℝ) ^ (S \ T).card) := by ring
    _ = _ := by
      rw [Real.mul_self_sqrt hR, ← pow_add, add_comm T.card,
        Finset.card_sdiff_add_card_eq_card hT]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def zaD {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (S : Finset α) : ℝ :=
  (if S = ∅ then 1 - ∑ i ∈ P, q i else 0) +
    ∑ i ∈ P, if S = {i} then q i else 0
private theorem zgv {α : Type*} [DecidableEq α]
    (P : Finset α) (w : α → ℝ) :
    (∑ S ∈ P.powerset, ∑ i ∈ P, if S = {i} then w i else 0) = ∑ i ∈ P, w i := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_powerset, Finset.singleton_subset_iff, hi]
@[simp] theorem ziv {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) :
    zaD P q ∅ = 1 - ∑ i ∈ P, q i := by
  simp [zaD]
theorem zix {α : Type*} [DecidableEq α]
    {P : Finset α} (q : α → ℝ) {i : α} (hi : i ∈ P) :
    zaD P q {i} = q i := by
  classical
  simp [zaD, Finset.singleton_inj, hi]
theorem zeW {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) :
    ∑ S ∈ P.powerset, zaD P q S = 1 := by
  classical
  unfold zaD
  rw [Finset.sum_add_distrib, zgv]
  simp
theorem ziw {α : Type*} [DecidableEq α]
    {P S : Finset α} {q : α → ℝ} (hq : ∀ i ∈ P, 0 ≤ q i)
    (hsum : ∑ i ∈ P, q i ≤ 1) : 0 ≤ zaD P q S := by
  unfold zaD
  apply add_nonneg
  · split_ifs <;> linarith
  · exact Finset.sum_nonneg (fun i hi => by split_ifs <;> simp_all)
private theorem zfc {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (hq : ∀ i ∈ P, 0 ≤ q i ∧ q i ≤ 1) :
    1 - ∑ i ∈ P, q i ≤ ∏ i ∈ P, (1 - q i) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i P hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hqi := hq i (Finset.mem_insert_self _ _)
    have hqP : ∀ j ∈ P, 0 ≤ q j ∧ q j ≤ 1 := fun j hj => hq j (Finset.mem_insert_of_mem hj)
    have hmul := mul_le_mul_of_nonneg_left (ih hqP) (sub_nonneg.mpr hqi.2)
    have hsum0 : 0 ≤ ∑ j ∈ P, q j := Finset.sum_nonneg (fun j hj => (hqP j hj).1)
    nlinarith
private theorem zhm {α : Type*} [DecidableEq α]
    {P : Finset α} {q : α → ℝ} (hq : ∀ i ∈ P, 0 ≤ q i ∧ q i ≤ 1)
    {i : α} (hi : i ∈ P) : zac P q {i} ≤ q i := by
  have hp : (∏ j ∈ P \ {i}, (1 - q j)) ≤ 1 := by
    apply Finset.prod_le_one
    · intro j hj
      exact sub_nonneg.mpr (hq j (Finset.mem_sdiff.mp hj).1).2
    · intro j hj
      linarith [(hq j (Finset.mem_sdiff.mp hj).1).1]
  simpa [zac] using mul_le_mul_of_nonneg_left hp (hq i hi).1
private theorem zmN {α : Type*} [DecidableEq α]
    {P : Finset α} {q : α → ℝ} (hq : ∀ i ∈ P, 0 ≤ q i ∧ q i ≤ 1)
    {i : α} (hi : i ∈ P) :
    q i - zac P q {i} ≤ q i * (∑ j ∈ P, q j) := by
  have hqsub : ∀ j ∈ P \ {i}, 0 ≤ q j ∧ q j ≤ 1 :=
    fun j hj => hq j (Finset.mem_sdiff.mp hj).1
  have hprod := zfc (P \ {i}) q hqsub
  have hsum : (∑ j ∈ P \ {i}, q j) ≤ ∑ j ∈ P, q j :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun j hj _ => (hq j hj).1)
  have hmul := mul_le_mul_of_nonneg_left hprod (hq i hi).1
  have hmul' := mul_le_mul_of_nonneg_left hsum (hq i hi).1
  simp only [zac, Finset.prod_singleton] at *
  nlinarith
theorem ziy {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (hq : ∀ i ∈ P, 0 ≤ q i ∧ q i ≤ 1) :
    (∑ S ∈ P.powerset, |zaD P q S - zac P q S|) =
      2 * ∑ i ∈ P, (q i - zac P q {i}) := by
  classical
  have hpoint (S : Finset α) (hS : S ∈ P.powerset) :
      |zaD P q S - zac P q S| =
      2 * (∑ i ∈ P, if S = {i} then q i - zac P q {i} else 0) -
        (zaD P q S - zac P q S) := by
    by_cases hS0 : S = ∅
    · subst S
      have he := zfc P q hq
      simp only [ziv, zac, Finset.prod_empty,
        Finset.sdiff_empty, one_mul] at *
      rw [abs_of_nonpos (by linarith)]
      simp
    · by_cases hs : ∃ i ∈ P, S = {i}
      · obtain ⟨i, hi, rfl⟩ := hs
        rw [zix q hi,
          abs_of_nonneg (sub_nonneg.mpr (zhm hq hi))]
        simp only [Finset.singleton_inj]
        simp [hi]
        ring
      · have hne (i : α) (hi : i ∈ P) : S ≠ {i} := fun heq => hs ⟨i, hi, heq⟩
        have hcat : zaD P q S = 0 := by
          simp only [zaD, if_neg hS0, zero_add]
          exact Finset.sum_eq_zero (fun i hi => by simp [hne i hi])
        have hd : (∑ i ∈ P, if S = {i} then q i - zac P q {i} else 0) = 0 :=
          Finset.sum_eq_zero (fun i hi => by simp [hne i hi])
        rw [hcat, hd, zero_sub, abs_neg,
          abs_of_nonneg (zcr (Finset.mem_powerset.mp hS) hq)]
        ring
  calc
    _ = ∑ S ∈ P.powerset,
        (2 * (∑ i ∈ P, if S = {i} then q i - zac P q {i} else 0) -
          (zaD P q S - zac P q S)) :=
      Finset.sum_congr rfl hpoint
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, zgv]
      simp only [Finset.sum_sub_distrib, zeW, zcQ]
      ring
theorem ziz {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (hq : ∀ i ∈ P, 0 ≤ q i ∧ q i ≤ 1) :
    (∑ S ∈ P.powerset, |zaD P q S - zac P q S|) ≤
      2 * (∑ i ∈ P, q i) ^ 2 := by
  rw [ziy P q hq]
  have h := Finset.sum_le_sum (s := P) (fun i hi => zmN hq hi)
  rw [← Finset.sum_mul] at h
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def zak {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    (a : ∀ i, Ω i → ℝ) (x : ∀ i, Ω i) : ℝ := ∏ i, a i (x i)
theorem zka {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    (a : ∀ i, Ω i → ℝ) (ha : ∀ i x, 0 ≤ a i x) (x : ∀ i, Ω i) :
    0 ≤ zak a x :=
  Finset.prod_nonneg (fun i _ => ha i (x i))
theorem zfr {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (a : ∀ i, Ω i → ℝ)
    (ha : ∀ i, ∑ x, a i x = 1) : ∑ x, zak a x = 1 := by
  classical
  unfold zak
  rw [← Fintype.prod_sum]
  simp only [ha, Finset.prod_const_one]
private theorem zjY {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (a b : ∀ i, Ω i → ℝ) (i : ι)
    (ha : ∀ j x, 0 ≤ a j x) (ha1 : ∀ j, ∑ x, a j x = 1)
    (hab : ∀ j, j ≠ i → ∀ x, a j x = b j x) :
    (∑ x, |zak a x - zak b x|) =
      ∑ y, |a i y - b i y| := by
  classical
  let c : ∀ j, Ω j → ℝ := fun j y => if j = i then |a j y - b j y| else a j y
  have hp (x : ∀ j, Ω j) :
      |zak a x - zak b x| = zak c x := by
    have hr : (∏ j ∈ Finset.univ.erase i, a j (x j)) =
        ∏ j ∈ Finset.univ.erase i, b j (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      exact hab j (Finset.ne_of_mem_erase hj) (x j)
    have hcr : (∏ j ∈ Finset.univ.erase i, c j (x j)) =
        ∏ j ∈ Finset.univ.erase i, a j (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [c, Finset.ne_of_mem_erase hj]
    unfold zak
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => b j (x j)) (Finset.mem_univ i), ← hr,
      ← sub_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg (fun j _ => ha j (x j))),
      ← Finset.mul_prod_erase _ (fun j => c j (x j)) (Finset.mem_univ i), hcr]
    simp [c]
  simp_rw [hp]
  unfold zak
  rw [← Fintype.prod_sum]
  have hc (j : ι) : (∑ y, c j y) = if j = i then (∑ y, |a j y - b j y|) else 1 := by
    by_cases hj : j = i
    · simp [c, hj]
    · simp [c, hj, ha1]
  simp_rw [hc]
  exact Fintype.prod_ite_eq' i (fun j => ∑ y, |a j y - b j y|)
theorem zjZ {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (a b : ∀ i, Ω i → ℝ)
    (ha : ∀ i x, 0 ≤ a i x) (hb : ∀ i x, 0 ≤ b i x)
    (ha1 : ∀ i, ∑ x, a i x = 1) (hb1 : ∀ i, ∑ x, b i x = 1) :
    (∑ x, |zak a x - zak b x|) ≤
      ∑ i, ∑ y, |a i y - b i y| := by
  classical
  let mix (s : Finset ι) : ∀ i, Ω i → ℝ := fun i y => if i ∈ s then a i y else b i y
  have hm (s : Finset ι) (i : ι) (y : Ω i) : 0 ≤ mix s i y := by
    dsimp [mix]
    split_ifs <;> [exact ha i y; exact hb i y]
  have hm1 (s : Finset ι) (i : ι) : ∑ y, mix s i y = 1 := by
    by_cases hi : i ∈ s <;> simp [mix, hi, ha1, hb1]
  have h (s : Finset ι) :
      (∑ x, |zak (mix s) x - zak b x|) ≤
        ∑ i ∈ s, ∑ y, |a i y - b i y| := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      have heq := zjY (mix (insert i s)) (mix s) i
        (hm _) (hm1 _) (by
          intro j hji y
          simp [mix, hji])
      have ht : (∑ x, |zak (mix (insert i s)) x - zak b x|) ≤
          (∑ x, |zak (mix (insert i s)) x - zak (mix s) x|) +
            ∑ x, |zak (mix s) x - zak b x| := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro x _
        exact abs_sub_le _ _ _
      rw [heq] at ht
      simp only [mix, Finset.mem_insert_self, ↓reduceIte, hi] at ht
      rw [Finset.sum_insert hi]
      linarith
  simpa [mix] using h Finset.univ
theorem zkc {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (a b : ∀ i, Ω i → ℝ)
    (ha : ∀ i x, 0 ≤ a i x) (hb : ∀ i x, 0 ≤ b i x)
    (ha1 : ∀ i, ∑ x, a i x = 1) (hb1 : ∀ i, ∑ x, b i x = 1)
    (F : (∀ i, Ω i) → ℂ) {L : ℝ} (hL : 0 ≤ L) (hF : ∀ x, ‖F x‖ ≤ L) :
    ‖(∑ x, (zak a x : ℂ) * F x) -
      (∑ x, (zak b x : ℂ) * F x)‖ ≤
      L * ∑ i, ∑ y, |a i y - b i y| := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x, ‖(zak a x : ℂ) * F x -
        (zak b x : ℂ) * F x‖ := norm_sum_le _ _
    _ ≤ ∑ x, |zak a x - zak b x| * L := by
      apply Finset.sum_le_sum
      intro x _
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hF x) (abs_nonneg _)
    _ = L * ∑ x, |zak a x - zak b x| := by
      rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (zjZ a b ha hb ha1 hb1) hL
noncomputable def zcR {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P : Finset α) (q : ι → α → ℝ) (x : ι → P.powerset) : ℝ :=
  zak (fun i S => zaD P (q i) S.val) x
noncomputable def zcB {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P : Finset α) (q : ι → α → ℝ) (x : ι → P.powerset) : ℝ :=
  zak (fun i S => zac P (q i) S.val) x
theorem ziu {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P : Finset α) (q : ι → α → ℝ)
    (hq : ∀ i j, j ∈ P → 0 ≤ q i j ∧ q i j ≤ 1)
    (hsum : ∀ i, ∑ j ∈ P, q i j ≤ 1)
    (F : (ι → P.powerset) → ℂ) {L : ℝ} (hL : 0 ≤ L) (hF : ∀ x, ‖F x‖ ≤ L) :
    ‖(∑ x, (zcR P q x : ℂ) * F x) -
      (∑ x, (zcB P q x : ℂ) * F x)‖ ≤
      2 * L * ∑ i, (∑ j ∈ P, q i j) ^ 2 := by
  classical
  have h := zkc
    (fun i (S : P.powerset) => zaD P (q i) S.val)
    (fun i (S : P.powerset) => zac P (q i) S.val)
    (fun i _ => ziw (fun j hj => (hq i j hj).1) (hsum i))
    (fun i S => zcr (Finset.mem_powerset.mp S.property) (hq i))
    (fun i => by simpa only [Finset.sum_coe_sort] using zeW P (q i))
    (fun i => by simpa only [Finset.sum_coe_sort] using zcQ P (q i))
    F hL hF
  refine h.trans ?_
  calc
    _ ≤ L * ∑ i, 2 * (∑ j ∈ P, q i j) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hL
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = ∑ S ∈ P.powerset, |zaD P (q i) S -
            zac P (q i) S| := Finset.sum_coe_sort _ _
        _ ≤ _ := ziz P (q i) (hq i)
    _ = _ := by rw [← Finset.mul_sum]; ring
private theorem zlM {α : Type*}
    (P : Finset α) (Q : Finset ℕ) :
    (∑ p : Q, (∑ _j ∈ P, 1 / (p.val : ℝ)) ^ 2) =
      (P.card : ℝ) ^ 2 * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
  classical
  rw [show (∑ p : Q, (∑ _j ∈ P, 1 / (p.val : ℝ)) ^ 2) =
    ∑ p ∈ Q, (∑ _j ∈ P, 1 / (p : ℝ)) ^ 2 from
      Finset.sum_coe_sort Q (fun p => (∑ _j ∈ P, 1 / (p : ℝ)) ^ 2), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_pow]
theorem zit {α : Type*} [DecidableEq α]
    (P : Finset α) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (hcard : ∀ p ∈ Q, P.card ≤ p)
    (F : (Q → P.powerset) → ℂ) {L : ℝ} (hL : 0 ≤ L) (hF : ∀ x, ‖F x‖ ≤ L) :
    ‖(∑ x, (zcR P (fun (p : Q) _ => 1 / (p.val : ℝ)) x : ℂ) * F x) -
      (∑ x, (zcB P (fun (p : Q) _ => 1 / (p.val : ℝ)) x : ℂ) * F x)‖ ≤
      2 * L * (P.card : ℝ) ^ 2 * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
  classical
  have hq (p : Q) (j : α) (_hj : j ∈ P) :
      0 ≤ 1 / (p.val : ℝ) ∧ 1 / (p.val : ℝ) ≤ 1 := by
    have hp := hQ p.val p.property
    have hp0 : (0 : ℝ) < p.val := by exact_mod_cast hp.pos
    have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast hp.one_le
    exact ⟨by positivity, (div_le_one hp0).mpr hp1⟩
  have hs (p : Q) : (∑ _j ∈ P, 1 / (p.val : ℝ)) ≤ 1 := by
    have hp0 : (0 : ℝ) < p.val := by exact_mod_cast (hQ p.val p.property).pos
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact (div_le_one hp0).mpr (by exact_mod_cast hcard p.val p.property)
  have h := ziu P (fun (p : Q) _ => 1 / (p.val : ℝ)) hq hs F hL hF
  rw [zlM] at h
  simpa only [mul_assoc] using h
noncomputable def zbn (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q
noncomputable def zaP {α : Type*} [DecidableEq α] (P : Finset α) :
    P.powerset ≃ (P → Bool) where
  toFun S i := decide (i.val ∈ S.val)
  invFun f := ⟨P.filter (fun i => ∃ hi : i ∈ P, f ⟨i, hi⟩ = true),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  left_inv S := by
    apply Subtype.ext
    ext i
    simp only [Finset.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, _, hi⟩
      exact hi
    · intro hi
      have hiP := Finset.mem_powerset.mp S.property hi
      exact ⟨hiP, hiP, hi⟩
  right_inv f := by
    funext i
    change decide (i.val ∈ P.filter (fun j => ∃ hj : j ∈ P, f ⟨j, hj⟩ = true)) = f i
    cases hf : f i <;> simp [Finset.mem_filter, i.property, hf]
theorem zdB {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (S : P.powerset) :
    zak (fun (i : P) => zbn (q i.val)) (zaP P S) =
      zac P q S.val := by
  classical
  have hp : zak (fun (i : P) => zbn (q i.val))
      (zaP P S) = ∏ i : P, if i.val ∈ S.val then q i.val else 1 - q i.val := by
    unfold zak
    apply Finset.prod_congr rfl
    intro i _
    simp [zbn, zaP]
  rw [hp, show (∏ i : P, if i.val ∈ S.val then q i.val else 1 - q i.val) =
    ∏ i ∈ P, if i ∈ S.val then q i else 1 - q i from
      Finset.prod_coe_sort P (fun i => if i ∈ S.val then q i else 1 - q i), Finset.prod_ite]
  have hs : P.filter (fun i => i ∈ S.val) = S.val := by
    ext i
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hi => Finset.mem_powerset.mp S.property hi)
  have hc : P.filter (fun i => i ∉ S.val) = P \ S.val := by
    ext i
    simp
  rw [hs, hc]
  rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def zcf {A B : Type*} [Fintype A]
    (a : A → ℝ) (f : A → B) (y : B) : ℝ := by
  classical
  exact ∑ x, if f x = y then a x else 0
theorem zkd {A B : Type*} [Fintype A] [Fintype B]
    (a : A → ℝ) (f : A → B) (F : B → ℂ) :
    (∑ y, (zcf a f y : ℂ) * F y) = ∑ x, (a x : ℂ) * F (f x) := by
  classical
  calc
    _ = ∑ y, ∑ x, if f x = y then (a x : ℂ) * F y else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [zcf, Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp
    _ = ∑ x, ∑ y, if f x = y then (a x : ℂ) * F y else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      simp
theorem zkb {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (a : ∀ i, A i → ℝ) (f : ∀ i, A i → B i) (y : ∀ i, B i) :
    zak (fun i => zcf (a i) (f i)) y =
      zcf (zak a) (fun x i => f i (x i)) y := by
  classical
  unfold zak zcf
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : (fun i => f i (x i)) = y
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro i _
    rw [if_pos (congrFun h i)]
  · rw [if_neg h]
    have hne : ∃ i, f i (x i) ≠ y i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
theorem zfq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (a : ∀ i, A i → ℝ) (f : ∀ i, A i → B i) (F : (∀ i, B i) → ℂ) :
    (∑ y, (zak (fun i => zcf (a i) (f i)) y : ℂ) * F y) =
      ∑ x, (zak a x : ℂ) * F (fun i => f i (x i)) := by
  simp_rw [zkb]
  exact zkd _ _ _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zex (Q : Finset ℕ) {N : ℕ} (hN : N ≠ 0)
    (hQ : ∀ q ∈ Q, N < q) : (∑ q ∈ Q, 1 / (q : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  let M := max N (Q.sup id)
  have hsub : Q ⊆ Ioc N M := by
    intro q hq
    exact mem_Ioc.mpr ⟨hQ q hq, (le_sup (f := id) hq).trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑ q ∈ Ioc N M, 1 / (q : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    _ ≤ 1 / (N : ℝ) - 1 / (M : ℝ) := by
      simpa only [one_div] using (sum_Ioc_inv_sq_le_sub (α := ℝ) hN (le_max_left _ _))
    _ ≤ _ := sub_le_self _ (by positivity)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zfO {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    |Real.log (1 - x) + x| ≤ 2 * x ^ 2 := by
  have habs : |x| < 1 := by rw [abs_of_nonneg hx]; linarith
  have h := Real.abs_log_sub_add_sum_range_le habs 1
  have hbase : |Real.log (1 - x) + x| ≤ x ^ 2 / (1 - x) := by
    simpa [abs_of_nonneg hx, add_comm] using h
  have hden : 0 < 1 - x := by linarith
  apply hbase.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]
theorem zkj {ι : Type*} (P : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ P, 0 ≤ x i ∧ x i ≤ 1 / 2) :
    |Real.log (∏ i ∈ P, (1 - x i)) + ∑ i ∈ P, x i| ≤ 2 * ∑ i ∈ P, (x i) ^ 2 := by
  rw [Real.log_prod (fun i hi => by linarith [(hx i hi).2]), ← sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ P, |Real.log (1 - x i) + x i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ P, 2 * (x i) ^ 2 := sum_le_sum fun i hi =>
      zfO (hx i hi).1 (hx i hi).2
    _ = _ := (mul_sum _ _ _).symm
theorem zlK (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) {N : ℕ} (hN : N ≠ 0)
    (hcut : ∀ p ∈ P, N < p) :
    |Real.log (∏ p ∈ P, (1 - z / (p : ℝ))) + z * ∑ p ∈ P, 1 / (p : ℝ)| ≤
      2 * z ^ 2 / (N : ℝ) := by
  have hx (p : ℕ) (hp : p ∈ P) : 0 ≤ z / (p : ℝ) ∧ z / (p : ℝ) ≤ 1 / 2 := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    exact ⟨div_nonneg hz hp0.le, (div_le_iff₀ hp0).mpr (by linarith)⟩
  have h := zkj P (fun p => z / (p : ℝ)) hx
  have heq : (∑ p ∈ P, (z / (p : ℝ)) ^ 2) = z ^ 2 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    simp only [div_pow, mul_one_div]
  rw [heq] at h
  have hlin : (∑ p ∈ P, z / (p : ℝ)) = z * ∑ p ∈ P, 1 / (p : ℝ) := by
    simp only [mul_sum, mul_one_div]
  rw [hlin] at h
  calc
    _ ≤ 2 * (z ^ 2 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2) := h
    _ ≤ 2 * (z ^ 2 * (1 / (N : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (zex P hN hcut) (sq_nonneg z))
        (by norm_num)
    _ = _ := by ring
theorem zfD {ι : Type*} (P : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ P, 0 ≤ x i ∧ x i ≤ 1 / 2) :
    (∏ i ∈ P, (1 - x i)⁻¹) ≤ Real.exp (2 * ∑ i ∈ P, x i) := by
  have hpoint (i : ι) (hi : i ∈ P) : (1 - x i)⁻¹ ≤ Real.exp (2 * x i) := by
    have hpos : 0 < 1 - x i := by linarith [(hx i hi).2]
    have herr := zfO (hx i hi).1 (hx i hi).2
    have hlog : Real.log ((1 - x i)⁻¹) ≤ 2 * x i := by
      rw [Real.log_inv]
      have hmul := mul_nonneg (hx i hi).1 (show 0 ≤ 1 - 2 * x i by linarith [(hx i hi).2])
      nlinarith [(abs_le.mp herr).1]
    calc
      _ = Real.exp (Real.log ((1 - x i)⁻¹)) := (Real.exp_log (inv_pos.mpr hpos)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hlog
  calc
    _ ≤ ∏ i ∈ P, Real.exp (2 * x i) := Finset.prod_le_prod
      (fun i hi => inv_nonneg.mpr (by linarith [(hx i hi).2])) hpoint
    _ = Real.exp (∑ i ∈ P, 2 * x i) := (Real.exp_sum P (fun i => 2 * x i)).symm
    _ = _ := by rw [← mul_sum]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def zaO (P : Finset ℕ) (z : ℝ) : ℝ :=
  ∏ p ∈ P, (1 - z / (p : ℝ))
theorem zgd
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : ℝ, 2 ≤ X → X ≤ Y →
      |(∑ p ∈ zaB Y X, 1 / (p : ℝ)) -
        (Real.log (Real.log Y) - Real.log (Real.log X))| ≤
        C / Real.log Y + C / Real.log X := by
  obtain ⟨M, C, hC, hbound⟩ := hM
  refine ⟨C, hC, fun X Y hX hXY => ?_⟩
  have hY : 2 ≤ Y := hX.trans hXY
  have h₁ : |zbY X - Real.log (Real.log X) - M| ≤ C / Real.log X := by
    simpa [zbY, zes] using hbound X hX
  have h₂ : |zbY Y - Real.log (Real.log Y) - M| ≤ C / Real.log Y := by
    simpa [zbY, zes] using hbound Y hY
  rw [zkO (by linarith) hXY]
  calc
    _ = |(zbY Y - Real.log (Real.log Y) - M) -
        (zbY X - Real.log (Real.log X) - M)| := by congr 1; ring
    _ ≤ |zbY Y - Real.log (Real.log Y) - M| +
        |zbY X - Real.log (Real.log X) - M| := abs_sub _ _
    _ ≤ _ := add_le_add h₂ h₁
theorem zlz
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (Y z : ℝ), 2 ≤ N → (N : ℝ) ≤ Y →
      0 ≤ z → z ≤ 1 →
      |Real.log (zaO (zaB Y N) z) +
        z * Real.log (Real.log Y / Real.log N)| ≤
        2 * z ^ 2 / (N : ℝ) + z * (C / Real.log Y + C / Real.log N) := by
  obtain ⟨C, hC, hinterval⟩ := zgd hM
  refine ⟨C, hC, fun N Y z hN hNY hz hz1 => ?_⟩
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hP : ∀ p ∈ zaB Y (N : ℝ), p.Prime := by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hcut : ∀ p ∈ zaB Y (N : ℝ), N < p := by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have h₁ := zlK (zaB Y N) hP hz hz1
    (show N ≠ 0 by omega) hcut
  have h₂ := hinterval (N : ℝ) Y hNreal hNY
  have hlog : Real.log (Real.log Y / Real.log N) =
      Real.log (Real.log Y) - Real.log (Real.log N) :=
    Real.log_div hlogY.ne' hlogN.ne'
  let S := ∑ p ∈ zaB Y (N : ℝ), 1 / (p : ℝ)
  change |Real.log (zaO (zaB Y N) z) + z * Real.log (Real.log Y / Real.log N)| ≤ _
  calc
    _ = |(Real.log (zaO (zaB Y N) z) + z * S) +
        z * (Real.log (Real.log Y / Real.log N) - S)| := by congr 1; ring
    _ ≤ |Real.log (zaO (zaB Y N) z) + z * S| +
        |z * (Real.log (Real.log Y / Real.log N) - S)| := abs_add_le _ _
    _ ≤ 2 * z ^ 2 / (N : ℝ) + z * (C / Real.log Y + C / Real.log N) := by
      apply add_le_add h₁
      rw [abs_mul, abs_of_nonneg hz, abs_sub_comm, hlog]
      exact mul_le_mul_of_nonneg_left h₂ hz
theorem zlA
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (N : ℕ → ℕ) (Y : ℕ → ℝ) (hN : Tendsto N atTop atTop)
    (hY : Tendsto Y atTop atTop) (hNY : ∀ᶠ B in atTop, (N B : ℝ) ≤ Y B)
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Tendsto (fun B => zaO (zaB (Y B) (N B)) z *
      (Real.log (Y B) / Real.log (N B)) ^ z) atTop (𝓝 1) := by
  obtain ⟨C, _, hbound⟩ := zlz hM
  have hNreal : Tendsto (fun B => (N B : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hlim : Tendsto (fun B => 2 * z ^ 2 / (N B : ℝ) +
      z * (C / Real.log (Y B) + C / Real.log (N B))) atTop (𝓝 0) := by
    have h₁ := (tendsto_const_nhds : Tendsto (fun _ : ℕ => 2 * z ^ 2) atTop (𝓝 (2 * z ^ 2))).div_atTop hNreal
    have h₂ := (tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).div_atTop
      (Real.tendsto_log_atTop.comp hY)
    have h₃ := (tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).div_atTop
      (Real.tendsto_log_atTop.comp hNreal)
    simpa using h₁.add ((h₂.add h₃).const_mul z)
  let E := fun B => Real.log (zaO (zaB (Y B) (N B)) z) +
    z * Real.log (Real.log (Y B) / Real.log (N B))
  have hE : Tendsto E atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
    filter_upwards [hN.eventually (eventually_ge_atTop 2), hNY] with B hNB hNYB
    simpa [E, Real.norm_eq_abs] using hbound (N B) (Y B) z hNB hNYB hz hz1
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hE
  have heq : (fun B => Real.exp (E B)) =ᶠ[atTop]
      (fun B => zaO (zaB (Y B) (N B)) z *
        (Real.log (Y B) / Real.log (N B)) ^ z) := by
    filter_upwards [hN.eventually (eventually_ge_atTop 2), hNY] with B hNB hNYB
    have hN2 : (2 : ℝ) ≤ N B := by exact_mod_cast hNB
    have hlogN : 0 < Real.log (N B) := Real.log_pos (by linarith)
    have hlogY : 0 < Real.log (Y B) := Real.log_pos (by linarith)
    have hprod : 0 < zaO (zaB (Y B) (N B)) z := by
      apply prod_pos
      intro p hp
      have hprime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
      have hfrac : z / (p : ℝ) < 1 := (div_lt_one hp0).mpr (by linarith)
      linarith
    dsimp [E]
    rw [Real.exp_add, Real.exp_log hprod,
      Real.rpow_def_of_pos (div_pos hlogY hlogN)]
    congr 1
    congr 1
    ring
  simpa using hexp.congr' heq
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zbJ (P : Finset ℕ) (q : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  (∏ p ∈ P, (1 - q p)) * ∏ p ∈ S, q p
theorem znu {P S : Finset ℕ} (q : ℕ → ℝ) (hS : S ⊆ P) :
    zbJ P q S = zac P q S * ∏ p ∈ S, (1 - q p) := by
  unfold zbJ zac
  rw [← prod_sdiff hS (f := fun p => 1 - q p)]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset ArithmeticFunction
theorem zga (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
  · exact fun p hp => (hS p hp).squarefree
theorem zdR (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    cardFactors (∏ p ∈ S, p) = S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
      have hpprime := hS p (mem_insert_self p S)
      have hrest : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
      rw [prod_insert hp, cardFactors_mul hpprime.ne_zero
        (prod_ne_zero_iff.mpr (fun q hq => (hrest q hq).ne_zero)),
        cardFactors_apply_prime hpprime, ih hrest, card_insert_of_notMem hp]
      omega
theorem znt {P S E : Finset ℕ} (z : ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hS : S ⊆ P) (hE : Disjoint S E) :
    zbJ P (fun p => z / p) S =
      zaO P z * zaJ E z (∏ p ∈ S, p) / (∏ p ∈ S, p : ℕ) := by
  have hSP : ∀ p ∈ S, p.Prime := fun p hp => hP p (hS hp)
  have hrough : zaJ E z (∏ p ∈ S, p) = z ^ S.card := by
    simp only [zaJ, ArithmeticFunction.coe_mk, Nat.primeFactors_prod hSP,
      hE, if_pos, zbt, zga S hSP,
      zdR S hSP]
  rw [hrough]
  simp only [zbJ, zaO, prod_div_distrib, prod_const, Nat.cast_prod]
  ring
noncomputable def zdX (P : Finset ℕ) (z : ℝ) (n : ℕ) : ℝ :=
  ∑ S ∈ P.powerset, if (∏ p ∈ S, p) = n then
    zbJ P (fun p => z / p) S else 0
theorem zgz {P S : Finset ℕ} (z : ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hS : S ⊆ P) :
    zdX P z (∏ p ∈ S, p) = zbJ P (fun p => z / p) S := by
  classical
  unfold zdX
  rw [sum_eq_single S]
  · simp
  · intro T hT hTS
    have hne : (∏ p ∈ T, p) ≠ ∏ p ∈ S, p :=
      fun heq => hTS (zeq hP (mem_powerset.mp hT) hS heq)
    simp [hne]
  · intro hn
    exact False.elim (hn (mem_powerset.mpr hS))
theorem znr {P : Finset ℕ} (z : ℝ) (n : ℕ)
    (hn : n ∉ P.powerset.image (fun S => ∏ p ∈ S, p)) :
    zdX P z n = 0 := by
  classical
  apply sum_eq_zero
  intro S hS
  have hne : (∏ p ∈ S, p) ≠ n := fun heq => hn (mem_image.mpr ⟨S, hS, heq⟩)
  simp [hne]
theorem zns {U : ℝ} {N n : ℕ}
    (hnU : (n : ℝ) ≤ U) (z : ℝ) :
    zdX (zaB U N) z n =
      zaO (zaB U N) z * zaJ (Nat.primesLE N) z n / n := by
  classical
  let P := zaB U N
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  by_cases hn : n ∈ P.powerset.image (fun S => ∏ p ∈ S, p)
  · obtain ⟨S, hSP, hSn⟩ := mem_image.mp hn
    have hS : S ⊆ P := mem_powerset.mp hSP
    have hd : Disjoint S (Nat.primesLE N) := by
      apply disjoint_left.mpr
      intro p hp hsmall
      have hgt : (N : ℝ) < p := (mem_filter.mp (hS hp)).2
      have hle : p ≤ N := (Nat.mem_primesLE.mp hsmall).1
      exact (not_lt_of_ge (by exact_mod_cast hle)) hgt
    rw [← hSn, zgz z hP hS]
    exact znt z hP hS hd
  · rw [znr z n hn]
    by_cases hd : Disjoint n.primeFactors (Nat.primesLE N)
    · by_cases hsq : Squarefree n
      · have hsub : n.primeFactors ⊆ P := by
          intro p hp
          have hpprime := Nat.prime_of_mem_primeFactors hp
          have hpn : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)
          have hpU : (p : ℝ) ≤ U := (by exact_mod_cast hpn : (p : ℝ) ≤ n).trans hnU
          have hpN : N < p := by
            by_contra hnot
            exact disjoint_left.mp hd hp (Nat.mem_primesLE.mpr ⟨by omega, hpprime⟩)
          exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpU, hpprime⟩, by exact_mod_cast hpN⟩
        exact False.elim (hn (mem_image.mpr ⟨n.primeFactors, mem_powerset.mpr hsub,
          Nat.prod_primeFactors_of_squarefree hsq⟩))
      · simp [zaJ, hd, zbt, hsq]
    · simp [zaJ, hd]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Asymptotics
open scoped Topology
def zab (B : ℕ) : ℕ := B ^ 1000
noncomputable def zbU (B : ℕ) : ℝ := Real.exp (4 * (B : ℝ))
noncomputable def zat (B : ℕ) : ℝ :=
  (B : ℝ) / (1000 * Real.log B)
noncomputable def zaa (B : ℕ) : Finset ℕ :=
  zaB (zbU B) (zab B)
theorem zeF : Tendsto zab atTop atTop :=
  tendsto_pow_atTop (by norm_num : (1000 : ℕ) ≠ 0)
theorem zgT : Tendsto zbU atTop atTop :=
  Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
theorem zgR :
    ∀ᶠ B in atTop, (zab B : ℝ) ≤ zbU B := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 1000 (by norm_num : (0 : ℝ) < 4)).def
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with B hB
  have hpow : (0 : ℝ) ≤ (B : ℝ) ^ 1000 := pow_nonneg (Nat.cast_nonneg B) _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hpow,
    abs_of_pos (Real.exp_pos _), one_mul, zab, zbU,
    Nat.cast_pow] using hB
theorem zcP {B : ℕ} (hB : 1 < B) : 0 < zat B := by
  have hBreal : (1 : ℝ) < B := by exact_mod_cast hB
  exact div_pos (by linarith) (mul_pos (by norm_num) (Real.log_pos hBreal))
theorem zeH : Tendsto zat atTop atTop := by
  have hlim : Tendsto (fun B : ℕ => 1000 * (Real.log B / (B : ℝ)))
      atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul 1000
  have hpos : ∀ᶠ B : ℕ in atTop, 0 < 1000 * (Real.log B / (B : ℝ)) := by
    filter_upwards [eventually_gt_atTop 1] with B hB
    have hBreal : (1 : ℝ) < B := by exact_mod_cast hB
    exact mul_pos (by norm_num) (div_pos (Real.log_pos hBreal) (by linarith))
  have hgt : Tendsto (fun B : ℕ => 1000 * (Real.log B / (B : ℝ)))
      atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hlim, hpos⟩
  convert! hgt.inv_tendsto_nhdsGT_zero using 1
  ext B
  simp only [zat, Pi.inv_apply, mul_inv_rev, inv_div]
  ring
theorem zgU (B : ℕ) :
    Real.log (zbU B) / Real.log (zab B) =
      4 * zat B := by
  simp only [zbU, Real.log_exp, zab, Nat.cast_pow,
    Real.log_pow, zat]
  ring
theorem zeI
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Tendsto (fun B => zaO (zaa B) z *
      zat B ^ z) atTop (𝓝 ((4 : ℝ) ^ (-z))) := by
  have h := zlA hM zab zbU
    zeF zgT zgR hz hz1
  simp_rw [zgU] at h
  have hdiv := h.div_const ((4 : ℝ) ^ z)
  have heq : (fun B => zaO (zaB (zbU B)
      (zab B)) z * (4 * zat B) ^ z / (4 : ℝ) ^ z)
      =ᶠ[atTop] (fun B => zaO (zaa B) z * zat B ^ z) := by
    filter_upwards [eventually_gt_atTop 1] with B hB
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (zcP hB).le]
    change _ = zaO (zaB (zbU B) (zab B)) z * _
    have hfour : (4 : ℝ) ^ z ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) z).ne'
    field_simp
  simpa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)] using hdiv.congr' heq
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zjc (E : Finset ℕ) (z : ℝ) (k n : ℕ) : ℝ :=
  zmU E z n / (n : ℝ) * (Real.log n) ^ k
noncomputable def zjb (E : Finset ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  ∑' n, zjc E z k n
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Set
noncomputable def zmG (a : ℝ) (k : ℕ) : ℝ :=
  (k.factorial : ℝ)⁻¹ *
    iteratedDerivWithin k (fun t : ℝ => (1 - t) ^ a) (Icc 0 (1 / 2)) 0
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zmA (c : ℕ → ℝ) (E : Finset ℕ) (z : ℝ) (ν : ℕ) : ℝ :=
  ∑ j ∈ range (ν + 1), c j * zmG (z - 1 - j) (ν - j) *
    zjb E z (ν - j)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem zbm (B : ℕ) : ∀ p ∈ zaa B, p.Prime := by
  intro p hp
  exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
theorem zdA {B : ℕ} (hB : 1 < B) :
    zat B * Real.log (zab B) = B := by
  have hBreal : (1 : ℝ) < B := by exact_mod_cast hB
  have hlog : Real.log B ≠ 0 := (Real.log_pos hBreal).ne'
  simp only [zat, zab, Nat.cast_pow, Real.log_pow]
  norm_num
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def zmB (c : ℕ → ℝ) (E : Finset ℕ)
    (z : ℝ) (H : ℕ) (L : ℝ) : ℝ :=
  ∑ j ∈ range (H + 1), zmA c E z j *
    (L ^ (z - 1 - j) + (z - 1 - j) * L ^ (z - 2 - j))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def zdn (hit retained : Bool) : ℝ :=
  if hit then zbn (1 / 2) retained else if retained then 0 else 1
theorem zjQ (q : ℝ) (b : Bool) :
    (∑ hit, zbn q hit * zdn hit b) = zbn (q / 2) b := by
  cases b <;> simp [zdn, zbn] <;> ring
noncomputable def zec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (x : ι → Bool) : ℝ := zak (fun i => zbn (q i)) x
noncomputable def zcF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → Bool) : ℝ := zak (fun i => zdn (x i)) y
theorem zjR {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (y : ι → Bool) :
    (∑ x, zec q x * zcF x y) =
      zec (fun i => q i / 2) y := by
  classical
  simp only [zec, zcF, zak, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i hit => zbn (q i) hit *
    zdn hit (y i))]
  simp_rw [zjQ]
noncomputable def zmm (Q : Finset ℕ) (y : Q → Bool) : ℕ :=
  ∏ p, if y p then p.val else 1
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
section
variable {C E A : Type*} [Fintype C] [Fintype E] [Fintype A] [DecidableEq A]
noncomputable def zlh (v : E → ℝ) (cell : E → Option A) (a : A) : ℝ :=
  ∑ e, if cell e = some a then v e else 0
end
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zmV {q : ℕ}
    (χ : DirichletCharacter ℂ q) (z Y : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊, (zbt z n : ℂ) * χ (n : ZMod q)
namespace PublishedInputs
def znH : Prop :=
  ∀ z : ℝ, z = 1 / 4 ∨ z = 1 / 2 →
    ∀ C D : ℝ, 0 < C → 0 ≤ D → ∃ K : ℝ, 0 ≤ K ∧
      ∀ Y : ℝ, 3 ≤ Y → ∀ q : ℕ, ∀ [NeZero q],
        (q : ℝ) ≤ (Real.log Y) ^ C →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ‖zmV χ z Y‖ ≤ K * Y * (Real.log Y) ^ (-D)
end PublishedInputs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def zkY {D : Type*} (B q : ℕ) (lower upper : D → ℝ)
    (n : ℕ) : Option (D × (ZMod q)ˣ) :=
  if hn : n.Coprime q then
    if hi : ∃ d, Real.log n / B ∈ Set.Ioc (lower d) (upper d) then
      some (hi.choose, ZMod.unitOfCoprime n hn)
    else none
  else none
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open MeasureTheory
open scoped NNReal
noncomputable def zaY (a b x : ℝ) : ℝ :=
  (min b (max a x) - a) / (b - a)
theorem zgW {a b : ℝ} (hab : a < b) (x : ℝ) :
    0 ≤ zaY a b x ∧ zaY a b x ≤ 1 := by
  have hlo : a ≤ min b (max a x) := le_min hab.le (le_max_left _ _)
  have hhi : min b (max a x) ≤ b := min_le_left _ _
  unfold zaY
  constructor
  · exact div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hab).le
  · apply (div_le_one (sub_pos.mpr hab)).mpr
    linarith
theorem zgZ {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    zaY a b x = 0 := by simp [zaY, max_eq_left hx, min_eq_right hab.le]
theorem zgY {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    zaY a b x = 1 := by
  rw [zaY, min_eq_left (hx.trans (le_max_right _ _))]
  exact div_self (sub_pos.mpr hab).ne'
theorem zgX {a b : ℝ} (hab : a < b) :
    LipschitzWith ⟨1 / (b - a), by positivity⟩ (zaY a b) := by
  have hclip := (LipschitzWith.id.const_max a).const_min b
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hc := hclip.dist_le_mul x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hc
  change |zaY a b x - zaY a b y| ≤ (1 / (b - a)) * |x - y|
  have heq : zaY a b x - zaY a b y =
      (min b (max a x) - min b (max a y)) / (b - a) := by unfold zaY; ring
  rw [heq, abs_div, abs_of_pos (sub_pos.mpr hab), one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hc (sub_pos.mpr hab).le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def zap (B : ℕ) : ℝ :=
  Real.log (zab B) * zat B ^ (1 / 2 : ℝ)
noncomputable def zal (B n : ℕ) : ℝ :=
  zap B * zaJ (Nat.primesLE (zab B)) (1 / 2) n
noncomputable def ziD (c : ℕ → ℝ) (H B : ℕ) (s : ℝ) : ℝ :=
  zap B * zmB c (Nat.primesLE (zab B)) (1 / 2) H (B * s)
theorem zbW (B : ℕ) : 0 ≤ zap B := by
  unfold zap
  exact mul_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg
    (div_nonneg (Nat.cast_nonneg B) (mul_nonneg (by norm_num) (Real.log_natCast_nonneg B))) _)
theorem zaN (B n : ℕ) : 0 ≤ zal B n := by
  have hs := zbW B
  unfold zal zaJ zbt
  simp only [ArithmeticFunction.coe_mk]
  split_ifs <;> positivity
theorem ziK : ∀ᶠ B : ℕ in atTop, zap B ≤ B := by
  filter_upwards [zeH.eventually_ge_atTop 1, eventually_gt_atTop 1] with B hR hB
  have hp : zat B ^ (1 / 2 : ℝ) ≤ zat B := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (1 / 2 : ℝ) ≤ 1))
  calc
    zap B ≤ Real.log (zab B) * zat B :=
      mul_le_mul_of_nonneg_left hp (Real.log_natCast_nonneg _)
    _ = B := by rw [mul_comm, zdA hB]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
def zbj (Z : ℕ) : Finset ℕ := (Nat.primesLE Z).filter (fun p => 6 ≤ p)
noncomputable def zaV (P p : ℕ) : ℝ := if p ≤ P then 0 else 1 / 2
noncomputable def zaU (P p : ℕ) : ℝ := (1 - zaV P p) / p
theorem zbe (P p : ℕ) :
    0 ≤ zaV P p ∧ zaV P p ≤ 1 := by
  unfold zaV
  split_ifs <;> norm_num
theorem zda (P p : ℕ) (hp : p.Prime) :
    0 ≤ zaU P p ∧ zaU P p ≤ 1 / (p : ℝ) ∧
      zaU P p ≤ 1 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hθ := zbe P p
  have hle : zaU P p ≤ 1 / (p : ℝ) := by
    unfold zaU
    exact div_le_div_of_nonneg_right (by linarith) hp0.le
  exact ⟨div_nonneg (by linarith) hp0.le, hle,
    hle.trans ((div_le_one hp0).mpr hp1)⟩
theorem zmE {P Z : ℕ} (hPZ : P ≤ Z) :
    (∑ p ∈ Nat.primesLE Z, zaU P p) = (1 / 2 : ℝ) *
      ((∑ p ∈ Nat.primesLE Z, 1 / (p : ℝ)) + (∑ p ∈ Nat.primesLE P, 1 / (p : ℝ))) := by
  classical
  have hfilter : (Nat.primesLE Z).filter (fun p => p ≤ P) = Nat.primesLE P := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_, hp⟩, hle⟩
      exact ⟨hle, hp⟩
    · rintro ⟨hle, hp⟩
      exact ⟨⟨hle.trans hPZ, hp⟩, hle⟩
  have heq (p : ℕ) : zaU P p = (1 / 2 : ℝ) * (1 / (p : ℝ)) +
      (1 / 2 : ℝ) * (if p ≤ P then 1 / (p : ℝ) else 0) := by
    unfold zaU zaV
    split_ifs <;> ring
  simp_rw [heq]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter, hfilter]
  ring
theorem zmD (P Z : ℕ) :
    (∑ p ∈ Nat.primesLE Z, zaU P p) ≤
      (∑ p ∈ zbj Z, zaU P p) + 6 := by
  classical
  let S := (Nat.primesLE Z).filter (fun p => ¬6 ≤ p)
  have hcard : S.card ≤ 6 := by
    apply le_trans (card_le_card (show S ⊆ range 6 from fun p hp =>
      mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp hp).2)))
    simp
  have hsum : (∑ p ∈ S, zaU P p) ≤ 6 := by
    calc
      _ ≤ ∑ _p ∈ S, (1 : ℝ) := sum_le_sum (fun p hp =>
        (zda P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
      _ = S.card := by simp
      _ ≤ 6 := by exact_mod_cast hcard
  have heq := sum_filter_add_sum_filter_not (Nat.primesLE Z) (fun p => 6 ≤ p)
    (zaU P)
  change (∑ p ∈ zbj Z, zaU P p) + (∑ p ∈ S, zaU P p) = _ at heq
  linarith
noncomputable def zbC (P Z : ℕ) : ℝ :=
  ∏ p ∈ zbj Z, (1 - zaU P p)
theorem zmC
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ P Z : ℕ, 2 ≤ P → P ≤ Z →
      zbC P Z ^ 2 * Real.log P * Real.log Z ≤ C := by
  obtain ⟨M, A, hA, hMertens⟩ := hM
  let K := M - A / Real.log 2
  have hlow (N : ℕ) (hN : 2 ≤ N) :
      Real.log (Real.log N) + K ≤ ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ) := by
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have h := (abs_le.mp (hMertens N hN2)).1
    rw [Nat.floor_natCast, ← zes] at h
    have hdiv := div_le_div_of_nonneg_left hA (Real.log_pos (by norm_num : (1 : ℝ) < 2))
      (Real.log_le_log (by norm_num) hN2)
    dsimp [K]
    linarith
  refine ⟨Real.exp (12 - 2 * K), Real.exp_pos _, ?_⟩
  intro P Z hP hPZ
  have hZ : 2 ≤ Z := hP.trans hPZ
  have hlP : 0 < Real.log P := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hlZ : 0 < Real.log Z := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
  let S := ∑ p ∈ zbj Z, zaU P p
  have hS : (1 / 2 : ℝ) * (Real.log (Real.log P) + Real.log (Real.log Z)) + K - 6 ≤ S := by
    have hrem := zmD P Z
    rw [zmE hPZ] at hrem
    dsimp [S]
    linarith [hlow P hP, hlow Z hZ]
  have hd0 : 0 ≤ zbC P Z := prod_nonneg (fun p hp =>
    sub_nonneg.mpr (zda P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
  have hd : zbC P Z ≤ Real.exp (-S) := by
    calc
      _ ≤ ∏ p ∈ zbj Z, Real.exp (-zaU P p) := Finset.prod_le_prod
        (fun p hp => sub_nonneg.mpr
          (zda P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
        (fun p _ => Real.one_sub_le_exp_neg _)
      _ = Real.exp (-S) := by rw [← Real.exp_sum, sum_neg_distrib]
  calc
    _ ≤ Real.exp (-S) ^ 2 * Real.log P * Real.log Z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hd0 hd 2) hlP.le) hlZ.le
    _ = Real.exp (-2 * S + Real.log (Real.log P) + Real.log (Real.log Z)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hlP, Real.exp_log hlZ]
      have he : Real.exp (-S) ^ 2 = Real.exp (-2 * S) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [he]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem ziM {B : ℕ} (hB : 1 < B) :
    zap B ^ 2 = (B : ℝ) * Real.log (zab B) := by
  have hR := zcP hB
  have hpow : (zat B ^ (1 / 2 : ℝ)) ^ 2 = zat B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    norm_num
  rw [zap, mul_pow, hpow]
  have hmul := zdA hB
  nlinarith
theorem zeu (P Z : ℕ) : 0 ≤ zbC P Z :=
  prod_nonneg (fun p hp => sub_nonneg.mpr
    (zda P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
theorem zfb
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B Z : ℕ, 1 < B → zab B ≤ Z →
      δ * B ≤ Real.log Z →
      zap B * zbC (zab B) Z ≤ C := by
  obtain ⟨K, hK, hbound⟩ := zmC hM
  refine ⟨Real.sqrt (K / δ), Real.sqrt_pos.mpr (div_pos hK hδ), ?_⟩
  intro B Z hB hPZ hlog
  have hP : 2 ≤ zab B := by
    exact one_lt_pow₀ hB (by decide : (1000 : ℕ) ≠ 0)
  have hb := hbound (zab B) Z hP hPZ
  have hδmul := mul_le_mul_of_nonneg_left hlog
    (mul_nonneg (sq_nonneg (zbC (zab B) Z))
      (Real.log_natCast_nonneg (zab B)))
  have hsq : (zap B * zbC (zab B) Z) ^ 2 ≤ K / δ := by
    apply (le_div_iff₀ hδ).mpr
    rw [mul_pow, ziM hB]
    nlinarith
  apply (sq_le_sq₀ (mul_nonneg (zbW B) (zeu _ _))
    (Real.sqrt_nonneg _)).mp
  rwa [Real.sq_sqrt (div_pos hK hδ).le]
noncomputable def zbs (c : ℝ) (B : ℕ) : ℕ := ⌊Real.exp (c * B)⌋₊
theorem zev {c : ℝ} (hc : 0 < c) :
    ∀ᶠ B : ℕ in atTop, 2 ≤ zbs c B ∧ zab B ≤ zbs c B ∧
      (c / 2) * B ≤ Real.log (zbs c B) ∧
      (zbs c B : ℝ) ≤ Real.exp (c * B) := by
  have hlarge : ∀ᶠ B : ℕ in atTop, 2 ≤ Real.exp ((c / 2) * B) :=
    (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith : 0 < c / 2))).eventually_ge_atTop 2
  have hpoly : ∀ᶠ B : ℕ in atTop, (B : ℝ) ^ 1000 ≤ Real.exp ((c / 2) * B) := by
    have h := (isLittleO_pow_exp_pos_mul_atTop 1000 (by linarith : 0 < c / 2)).def
      (by norm_num : (0 : ℝ) < 1)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with B hB
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ B) 1000),
      abs_of_pos (Real.exp_pos _), one_mul] using hB
  filter_upwards [hlarge, hpoly] with B hlargeB hpolyB
  have hfloor : Real.exp ((c / 2) * B) ≤ (zbs c B : ℝ) := by
    have heq : Real.exp (c * B) = Real.exp ((c / 2) * B) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h := Nat.lt_floor_add_one (Real.exp (c * B))
    change Real.exp (c * B) < (zbs c B : ℝ) + 1 at h
    rw [heq] at h
    nlinarith
  refine ⟨?_, ?_, ?_, Nat.floor_le (Real.exp_pos _).le⟩
  · exact_mod_cast hlargeB.trans hfloor
  · have h := hpolyB.trans hfloor
    exact_mod_cast h
  · have h := Real.log_le_log (Real.exp_pos ((c / 2) * B)) hfloor
    simpa only [Real.log_exp] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology BigOperators
noncomputable def zdu {q : ℕ} (f : ZMod q → ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.range N, f (n : ZMod q)) / N
noncomputable def zdv {q : ℕ} [NeZero q] (f : ZMod q → ℂ) : ℂ :=
  (∑ a : ZMod q, f a) / q
private def zmj (q : ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun i := (i.val : ZMod q)
  invFun a := ⟨a.val, ZMod.val_lt a⟩
  left_inv i := by ext; exact ZMod.val_natCast_of_lt i.isLt
  right_inv a := ZMod.natCast_zmod_val a
theorem zcZ {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ a : ZMod q, f a) = ∑ n ∈ Finset.range q, f (n : ZMod q) := by
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  exact Fintype.sum_equiv (zmj q) _ _ (fun _ => rfl)
theorem zlo {q : ℕ} (f : ZMod q → ℂ) (k r : ℕ) :
    (∑ n ∈ Finset.range (k * q + r), f (n : ZMod q)) =
      (k : ℂ) * (∑ n ∈ Finset.range q, f (n : ZMod q)) +
        ∑ n ∈ Finset.range r, f (n : ZMod q) := by
  have hshift (k n : ℕ) : f ((k * q + n : ℕ) : ZMod q) = f (n : ZMod q) := by
    simp
  have hblocks : ∀ k : ℕ, (∑ n ∈ Finset.range (k * q), f (n : ZMod q)) =
      (k : ℂ) * (∑ n ∈ Finset.range q, f (n : ZMod q)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
        Nat.cast_one]
      ring
  rw [Finset.sum_range_add, hblocks]
  simp only [hshift]
theorem zfT {q : ℕ} (f : ZMod q → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range N, f (n : ZMod q)) =
      (N / q : ℕ) * (∑ n ∈ Finset.range q, f (n : ZMod q)) +
        ∑ n ∈ Finset.range (N % q), f (n : ZMod q) := by
  have hsplit : N / q * q + N % q = N := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod N q
  simpa only [hsplit] using zlo f (N / q) (N % q)
private theorem zlq {q r : ℕ} (hq : 0 < q) (hr : r ≤ q)
    (F : ℕ → ℂ) {M : ℝ} (hF : ∀ i < q, ‖F i‖ ≤ M) :
    ‖(∑ i ∈ Finset.range r, F i) -
      ((r : ℂ) / q) * ∑ i ∈ Finset.range q, F i‖ ≤ q * M := by
  classical
  have hprefix : (∑ i ∈ Finset.range r, F i) =
      ∑ i ∈ Finset.range q, if i < r then F i else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  have hid : (∑ i ∈ Finset.range r, F i) -
      ((r : ℂ) / q) * ∑ i ∈ Finset.range q, F i =
      ∑ i ∈ Finset.range q, ((if i < r then (1 : ℂ) else 0) - (r : ℂ) / q) * F i := by
    rw [hprefix, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> ring
  rw [hid]
  refine (norm_sum_le _ _).trans ?_
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hquot0 : 0 ≤ (r : ℝ) / q := div_nonneg (Nat.cast_nonneg _) hqR.le
  have hquot1 : (r : ℝ) / q ≤ 1 := (div_le_one hqR).mpr (by exact_mod_cast hr)
  calc
    _ ≤ ∑ i ∈ Finset.range q, M := by
      apply Finset.sum_le_sum
      intro i hi
      have hcoef : ‖(if i < r then (1 : ℂ) else 0) - (r : ℂ) / q‖ ≤ 1 := by
        have hcast : (r : ℂ) / q = (((r : ℝ) / q : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast]
        split_ifs
        · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          linarith
        · simp only [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hquot0]
          exact hquot1
      rw [norm_mul]
      exact (mul_le_mul hcoef (hF i (Finset.mem_range.mp hi)) (norm_nonneg _) (by norm_num)).trans
        (by simp)
    _ = q * M := by simp
theorem zlk {q : ℕ} [NeZero q] (f : ZMod q → ℂ)
    {N : ℕ} (hN : 0 < N) :
    ‖zdu f N - zdv f‖ ≤ (q : ℝ) * ‖f‖ / N := by
  have hq : 0 < q := NeZero.pos q
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hid : zdu f N - zdv f =
      ((∑ i ∈ Finset.range (N % q), f (i : ZMod q)) -
        ((N % q : ℕ) : ℂ) / q * ∑ i ∈ Finset.range q, f (i : ZMod q)) / N := by
    unfold zdu zdv
    rw [zcZ, zfT]
    have hdecomp : (N : ℂ) = ((N / q : ℕ) : ℂ) * q + (N % q : ℕ) := by
      exact_mod_cast (by simpa only [Nat.mul_comm] using (Nat.div_add_mod N q).symm :
        N = N / q * q + N % q)
    field_simp
    linear_combination -(∑ i ∈ Finset.range q, f (i : ZMod q)) * hdecomp
  rw [hid, norm_div]
  have hprefix := zlq hq (Nat.mod_lt N hq).le
    (fun i => f (i : ZMod q)) (fun i _ => norm_le_pi_norm f _)
  have hnormN : ‖(N : ℂ)‖ = (N : ℝ) := by simp
  rw [hnormN]
  exact div_le_div_of_nonneg_right hprefix (Nat.cast_nonneg _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
private theorem zmb {q : ℕ} (f : ZMod q → ℝ) (N : ℕ) :
    (∑ n ∈ range N, f n) =
      (N / q : ℕ) * (∑ n ∈ range q, f n) + ∑ n ∈ range (N % q), f n := by
  have h := zfT (fun a => (f a : ℂ)) N
  exact_mod_cast h
theorem zfR {q : ℕ} (hq : 0 < q)
    (f : ZMod q → ℝ) (hf : ∀ a, 0 ≤ f a) (N : ℕ) :
    |(∑ n ∈ range N, f n) - (N : ℝ) / q * ∑ n ∈ range q, f n| ≤
      ∑ n ∈ range q, f n := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hr : N % q < q := Nat.mod_lt N hq
  have hrR : ((N % q : ℕ) : ℝ) ≤ q := by exact_mod_cast hr.le
  have hfull : 0 ≤ ∑ n ∈ range q, f n := sum_nonneg (fun n _ => hf n)
  have hpart : 0 ≤ ∑ n ∈ range (N % q), f n := sum_nonneg (fun n _ => hf n)
  have hle : (∑ n ∈ range (N % q), f n) ≤ ∑ n ∈ range q, f n :=
    sum_le_sum_of_subset_of_nonneg (range_mono hr.le) (fun n _ _ => hf n)
  have hcoef : 0 ≤ ((N % q : ℕ) : ℝ) / q := by positivity
  have hcoef1 : ((N % q : ℕ) : ℝ) / q ≤ 1 := (div_le_one hqR).mpr hrR
  have hdecomp : (N : ℝ) = (N / q : ℕ) * (q : ℝ) + (N % q : ℕ) := by
    exact_mod_cast (by simpa only [Nat.mul_comm] using (Nat.div_add_mod N q).symm : N = N / q * q + N % q)
  rw [zmb]
  have hid : (N / q : ℕ) * (∑ n ∈ range q, f n) + ∑ n ∈ range (N % q), f n -
      (N : ℝ) / q * ∑ n ∈ range q, f n =
      (∑ n ∈ range (N % q), f n) -
        ((N % q : ℕ) : ℝ) / q * ∑ n ∈ range q, f n := by
    rw [hdecomp]
    field_simp
    ring
  rw [hid, abs_le]
  constructor <;> nlinarith
theorem zlc {q : ℕ} (hq : 0 < q)
    (f : ZMod q → ℝ) (hf : ∀ a, 0 ≤ f a) {a b : ℕ} (hab : a ≤ b) :
    |(∑ n ∈ Ico a b, f n) - ((b : ℝ) - a) / q * ∑ n ∈ range q, f n| ≤
      2 * ∑ n ∈ range q, f n := by
  have ha := zfR hq f hf a
  have hb := zfR hq f hf b
  rw [sum_Ico_eq_sub (fun n : ℕ => f (n : ZMod q)) hab]
  calc
    _ = |((∑ n ∈ range b, f n) - (b : ℝ) / q * ∑ n ∈ range q, f n) -
        ((∑ n ∈ range a, f n) - (a : ℝ) / q * ∑ n ∈ range q, f n)| := by
      congr 1
      ring
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zjp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (hm : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => (m i).Coprime (m j)))
    (f : ∀ i, ZMod (m i) → ℝ) :
    (∑ n ∈ range (∏ i, m i), ∏ i, f i (n : ZMod (m i))) =
      ∏ i, ∑ a : ZMod (m i), f i a := by
  classical
  let : NeZero (∏ i, m i) := ⟨prod_ne_zero_iff.mpr (fun i _ => (hm i).ne')⟩
  let e := ZMod.prodEquivPi m hcop
  have hsum : (∑ a : ZMod (∏ i, m i), ∏ i, f i (e a i)) =
      ∏ i, ∑ b : ZMod (m i), f i b := by
    rw [Fintype.sum_equiv e.toEquiv (fun a => ∏ i, f i (e a i))
      (fun b => ∏ i, f i (b i)) (fun _ => rfl)]
    exact (Fintype.prod_sum f).symm
  have hperiod : (∑ a : ZMod (∏ i, m i), ∏ i, f i (e a i)) =
      ∑ n ∈ range (∏ i, m i), ∏ i, f i (n : ZMod (m i)) := by
    have h := zcZ (fun a : ZMod (∏ i, m i) =>
      ((∏ i, f i (e a i) : ℝ) : ℂ))
    have heval (n : ℕ) : e (n : ZMod (∏ i, m i)) = (n : ∀ i, ZMod (m i)) :=
      map_natCast e n
    simp only [heval, Pi.natCast_apply] at h
    exact_mod_cast h
  exact hperiod.symm.trans hsum
theorem zjr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => (m i).Coprime (m j)))
    (A : ∀ i, Finset (ZMod (m i))) :
    (∑ n ∈ range (∏ i, m i),
      if ∀ i, (n : ZMod (m i)) ∈ A i then (1 : ℝ) else 0) =
      ∏ i, ((A i).card : ℝ) := by
  classical
  have hind (n : ℕ) : (∏ i, if (n : ZMod (m i)) ∈ A i then (1 : ℝ) else 0) =
      if ∀ i, (n : ZMod (m i)) ∈ A i then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one (fun i _ => if_pos (h i))
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  simp_rw [← hind]
  let : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  rw [zjp m hm hcop (fun i a => if a ∈ A i then (1 : ℝ) else 0)]
  apply prod_congr rfl
  intro i _
  let : NeZero (m i) := ⟨(hm i).ne'⟩
  simp
theorem zjq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => (m i).Coprime (m j)))
    (A : ∀ i, Finset (ZMod (m i))) {a b : ℕ} (hab : a ≤ b) :
    |(∑ n ∈ Ico a b, if ∀ i, (n : ZMod (m i)) ∈ A i then (1 : ℝ) else 0) -
      ((b : ℝ) - a) * ∏ i, ((A i).card : ℝ) / (m i)| ≤
        2 * ∏ i, ((A i).card : ℝ) := by
  classical
  let : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  have hM : 0 < ∏ i, m i := prod_pos (fun i _ => hm i)
  let : NeZero (∏ i, m i) := ⟨hM.ne'⟩
  let e := ZMod.prodEquivPi m hcop
  let F := fun n : ZMod (∏ i, m i) => if ∀ i, e n i ∈ A i then (1 : ℝ) else 0
  have hF (n : ℕ) : F n = if ∀ i, (n : ZMod (m i)) ∈ A i then 1 else 0 := by
    have heval : e (n : ZMod (∏ i, m i)) = (n : ∀ i, ZMod (m i)) := map_natCast e n
    simp [F, heval]
  have hmass : (∑ n ∈ range (∏ i, m i), F n) = ∏ i, ((A i).card : ℝ) := by
    simp_rw [hF]
    exact zjr m hm hcop A
  have h := zlc hM F
    (fun n => by dsimp [F]; split_ifs <;> norm_num) hab
  rw [hmass] at h
  simp_rw [hF] at h
  convert! h using 1
  congr 2
  rw [prod_div_distrib, Nat.cast_prod]
  ring
theorem zlL (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (A : ∀ p : ℕ, Finset (ZMod p)) {a b : ℕ} (hab : a ≤ b) :
    |(∑ n ∈ Ico a b, if ∀ p ∈ P, (n : ZMod p) ∈ A p then (1 : ℝ) else 0) -
      ((b : ℝ) - a) * ∏ p ∈ P, ((A p).card : ℝ) / p| ≤
        2 * ∏ p ∈ P, ((A p).card : ℝ) := by
  have hcop : Pairwise (fun p q : P => (p : ℕ).Coprime (q : ℕ)) := by
    intro p q hpq
    exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  have h := zjq (fun p : P => (p : ℕ))
    (fun p => (hP p p.property).pos) hcop (fun p => A p) hab
  simpa only [P.prod_coe_sort (fun p : ℕ => ((A p).card : ℝ) / p),
    P.prod_coe_sort (fun p : ℕ => ((A p).card : ℝ)), Subtype.forall] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zaQ {ι : Type*} [DecidableEq ι]
    (S E : Finset ι) : ℝ := if Disjoint S E then 1 else 0
private theorem zhb {ι : Type*} [DecidableEq ι]
    (S E : Finset ι) : zaQ S E = ∏ i ∈ S, if i ∈ E then (0 : ℝ) else 1 := by
  classical
  by_cases h : Disjoint S E
  · rw [zaQ, if_pos h]
    symm
    apply prod_eq_one
    intro i hi
    have hn : i ∉ E := fun he => Finset.disjoint_left.mp h hi he
    simp [hn]
  · rw [zaQ, if_neg h]
    symm
    obtain ⟨i, hi, he⟩ := Finset.not_disjoint_iff.mp h
    exact prod_eq_zero hi (by simp [he])
theorem zeJ {ι : Type*} [DecidableEq ι]
    (P E : Finset ι) (hE : E ⊆ P) (θ : ι → ℝ) :
    (∑ S ∈ P.powerset, zac P (fun i => 1 - θ i) S * zaQ S E) =
      ∏ i ∈ E, θ i := by
  simp_rw [zhb]
  rw [zdC]
  calc
    (∏ i ∈ P, (1 - (1 - θ i) + (1 - θ i) * if i ∈ E then (0 : ℝ) else 1)) =
        ∏ i ∈ P, if i ∈ E then θ i else 1 := by
      apply prod_congr rfl
      intro i _
      split_ifs <;> ring
    _ = ∏ i ∈ E, θ i := by
      rw [← prod_subset hE]
      · apply prod_congr rfl
        intro i hi
        simp [hi]
      · intro i _ hi
        simp [hi]
theorem zlR {ι X : Type*} [DecidableEq ι] [Fintype X]
    (P : Finset ι) (E : X → Finset ι) (hE : ∀ x, E x ⊆ P)
    (w : X → ℝ) (θ : ι → ℝ) :
    (∑ S ∈ P.powerset, zac P (fun i => 1 - θ i) S *
      ∑ x, w x * zaQ S (E x)) = ∑ x, w x * ∏ i ∈ E x, θ i := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  calc
    (∑ S ∈ P.powerset, zac P (fun i => 1 - θ i) S *
        (w x * zaQ S (E x))) =
      w x * ∑ S ∈ P.powerset, zac P (fun i => 1 - θ i) S *
        zaQ S (E x) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro S _
      ring
    _ = _ := by rw [zeJ P (E x) (hE x)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zdV {X : Type*} [Fintype X]
    (E : X → Finset ℕ) (w : X → ℝ) (D : Finset ℕ) : ℝ :=
  ∑ x, if D ⊆ E x then w x else 0
noncomputable def zbD {X : Type*} [Fintype X]
    (E : X → Finset ℕ) (w : X → ℝ) (M : ℝ) (g : ℕ → ℝ)
    (D : Finset ℕ) : ℝ := zdV E w D - M * ∏ p ∈ D, g p
def zbL (P : Finset ℕ) (g : ℕ → ℝ) (κ A z : ℝ) : Prop :=
  ∀ y v : ℝ, 2 ≤ y → y ≤ v → v ≤ z →
    (∏ p ∈ P.filter (fun p : ℕ => y ≤ (p : ℝ) ∧ (p : ℝ) ≤ v), (1 - g p)⁻¹) ≤
      (Real.log v / Real.log y) ^ κ * Real.exp (A / Real.log y)
namespace PublishedInputs
def FordUpperSieveInput : Prop :=
  ∀ κ A : ℝ, 0 < κ → 0 ≤ A → ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [Fintype X] (P : Finset ℕ) (E : X → Finset ℕ)
      (w : X → ℝ) (M z : ℝ) (g : ℕ → ℝ),
      2 ≤ z → 0 ≤ M → (∀ x, 0 ≤ w x) →
      (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z) →
      (∀ p ∈ P, 0 ≤ g p ∧ g p < 1) →
      zbL P g κ A z →
      (∑ x, w x * zaQ P (E x)) ≤
        C * M * (∏ p ∈ P, (1 - g p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p : ℕ) ≤ z),
            |zbD E w M g D|
end PublishedInputs
theorem zbL.subset {P S : Finset ℕ} {g : ℕ → ℝ} {κ A z : ℝ}
    (hd : zbL P g κ A z) (hS : S ⊆ P)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) :
    zbL S g κ A z := by
  intro y v hy hyv hvz
  apply le_trans _ (hd y v hy hyv hvz)
  apply prod_le_prod_of_subset_of_one_le
  · intro p hp
    exact mem_filter.mpr ⟨hS (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  · intro p hp
    exact inv_nonneg.mpr (by linarith [(hg p (hS (mem_filter.mp hp).1)).2])
  · intro p hp _
    exact (one_le_inv₀ (by linarith [(hg p (mem_filter.mp hp).1).2])).mpr
      (by linarith [(hg p (mem_filter.mp hp).1).1])
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ziC
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : Finset ℕ) (y v : ℝ),
      (∀ p ∈ P, p.Prime) → 2 ≤ y → y ≤ v →
      (∑ p ∈ P.filter (fun p : ℕ => y ≤ (p : ℝ) ∧ (p : ℝ) ≤ v),
        1 / (p : ℝ)) ≤ Real.log (Real.log v / Real.log y) + K / Real.log y := by
  obtain ⟨C, hC, hbound⟩ := zgd hM
  refine ⟨2 * C + 1, by positivity, ?_⟩
  intro P y v hP hy hyv
  have hy0 : 0 ≤ y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hlv : 0 < Real.log v := Real.log_pos (by linarith)
  have hlogle : Real.log y ≤ Real.log v := Real.log_le_log (by linarith) hyv
  have hnle : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
  have hln : Real.log y ≤ (⌊y⌋₊ : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < y by linarith), Nat.lt_floor_add_one y]
  have hnpos : (0 : ℝ) < ⌊y⌋₊ := hly.trans_le hln
  have hnot : ⌊y⌋₊ ∉ zaB v y := by
    intro hn
    exact (not_lt_of_ge hnle) (mem_filter.mp hn).2
  have hsub : P.filter (fun p : ℕ => y ≤ (p : ℝ) ∧ (p : ℝ) ≤ v) ⊆
      insert ⌊y⌋₊ (zaB v y) := by
    intro p hp
    obtain ⟨hpP, hpy, hpv⟩ := mem_filter.mp hp
    by_cases hlt : y < (p : ℝ)
    · apply mem_insert_of_mem
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpv, hP p hpP⟩, hlt⟩
    · have heq : (p : ℝ) = y := le_antisymm (le_of_not_gt hlt) hpy
      apply mem_insert.mpr
      left
      rw [← heq, Nat.floor_natCast]
  calc
    _ ≤ ∑ p ∈ insert ⌊y⌋₊ (zaB v y), 1 / (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = 1 / (⌊y⌋₊ : ℝ) + ∑ p ∈ zaB v y, 1 / (p : ℝ) := sum_insert hnot
    _ ≤ 1 / Real.log y +
        ((Real.log (Real.log v) - Real.log (Real.log y)) +
          (C / Real.log v + C / Real.log y)) := by
      apply add_le_add
      · exact one_div_le_one_div_of_le hly hln
      · linarith [(abs_le.mp (hbound y v hy hyv)).2]
    _ ≤ Real.log (Real.log v / Real.log y) + (2 * C + 1) / Real.log y := by
      rw [Real.log_div hlv.ne' hly.ne']
      have hd := div_le_div_of_nonneg_left hC hly hlogle
      simp only [add_div, mul_div_assoc]
      linarith
theorem zmJ
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {k : ℝ} (hk : 0 < k) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (P : Finset ℕ) (g : ℕ → ℝ) (z : ℝ),
      (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 / 2 ∧ g p ≤ k / (p : ℝ)) →
      zbL P g (2 * k) A z := by
  obtain ⟨K, hK, hbound⟩ := ziC hM
  refine ⟨2 * k * K, by positivity, ?_⟩
  intro P g z hP hg y v hy hyv _
  let S := P.filter (fun p : ℕ => y ≤ (p : ℝ) ∧ (p : ℝ) ≤ v)
  have hsub : S ⊆ P := filter_subset _ _
  have hsum : (∑ p ∈ S, g p) ≤ k * ∑ p ∈ S, 1 / (p : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum (fun p hp => by simpa only [mul_one_div] using (hg p (hsub hp)).2.2)
  calc
    _ ≤ Real.exp (2 * ∑ p ∈ S, g p) :=
      zfD S g (fun p hp => ⟨(hg p (hsub hp)).1, (hg p (hsub hp)).2.1⟩)
    _ ≤ Real.exp (2 * k *
        (Real.log (Real.log v / Real.log y) + K / Real.log y)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (hbound P y v hP hy hyv) hk.le]
    _ = (Real.log v / Real.log y) ^ (2 * k) *
        Real.exp ((2 * k * K) / Real.log y) := by
      have hp : 0 < Real.log v / Real.log y :=
        div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))
      rw [Real.rpow_def_of_pos hp, ← Real.exp_add]
      congr 1
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zkn (hFord : PublishedInputs.FordUpperSieveInput)
    {κ A : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [Fintype X]
      (P : Finset ℕ) (E : X → Finset ℕ) (w : X → ℝ) (M z : ℝ)
      (g θ : ℕ → ℝ), 2 ≤ z → 0 ≤ M → (∀ x, 0 ≤ w x) →
      (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z) → (∀ x, E x ⊆ P) →
      (∀ p ∈ P, 0 ≤ g p ∧ g p < 1) →
      (∀ p ∈ P, 0 ≤ θ p ∧ θ p ≤ 1) → zbL P g κ A z →
      (∑ x, w x * ∏ p ∈ E x, θ p) ≤
        C * M * (∏ p ∈ P, (1 - g p + g p * θ p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p : ℕ) ≤ z),
            |zbD E w M g D| := by
  classical
  obtain ⟨C, hC, hbound⟩ := hFord κ A hκ hA
  refine ⟨C, hC, ?_⟩
  intro X _ P E w M z g θ hz hM hw hP hE hg hθ hd
  let R := ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p : ℕ) ≤ z),
    |zbD E w M g D|
  have hq : ∀ p ∈ P, 0 ≤ 1 - θ p ∧ 1 - θ p ≤ 1 := by
    intro p hp
    constructor <;> linarith [(hθ p hp).1, (hθ p hp).2]
  have hupper (S : Finset ℕ) (hS : S ⊆ P) :
      (∑ x, w x * zaQ S (E x)) ≤
        C * M * (∏ p ∈ S, (1 - g p)) + R := by
    apply (hbound X S E w M z g hz hM hw (fun p hp => hP p (hS hp))
      (fun p hp => hg p (hS hp)) (hd.subset hS hg)).trans
    apply add_le_add le_rfl
    apply sum_le_sum_of_subset_of_nonneg
    · intro D hD
      obtain ⟨hDS, hDz⟩ := mem_filter.mp hD
      exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hDS).trans hS), hDz⟩
    · intro D _ _
      exact abs_nonneg _
  calc
    _ = ∑ S ∈ P.powerset, zac P (fun p => 1 - θ p) S *
        ∑ x, w x * zaQ S (E x) :=
      (zlR P E hE w θ).symm
    _ ≤ ∑ S ∈ P.powerset, zac P (fun p => 1 - θ p) S *
        (C * M * (∏ p ∈ S, (1 - g p)) + R) := by
      apply sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_left (hupper S (mem_powerset.mp hS))
        (zcr (mem_powerset.mp hS) hq)
    _ = C * M * (∑ S ∈ P.powerset,
          zac P (fun p => 1 - θ p) S * ∏ p ∈ S, (1 - g p)) +
        R * (∑ S ∈ P.powerset, zac P (fun p => 1 - θ p) S) := by
      simp_rw [mul_add, sum_add_distrib, mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro S _ <;> ring
    _ = C * M * (∏ p ∈ P, (1 - g p + g p * θ p)) + R := by
      rw [zdC, zcQ, mul_one]
      congr 2
      apply prod_congr rfl
      intro p _
      ring
theorem znD
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {k : ℝ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [Fintype X]
      (P : Finset ℕ) (E : X → Finset ℕ) (w : X → ℝ) (M z : ℝ)
      (g θ : ℕ → ℝ), 2 ≤ z → 0 ≤ M → (∀ x, 0 ≤ w x) →
      (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z) → (∀ x, E x ⊆ P) →
      (∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 / 2 ∧ g p ≤ k / (p : ℝ)) →
      (∀ p ∈ P, 0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ x, w x * ∏ p ∈ E x, θ p) ≤
        C * M * (∏ p ∈ P, (1 - g p + g p * θ p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p : ℕ) ≤ z),
            |zbD E w M g D| := by
  obtain ⟨A, hA, hdim⟩ := zmJ hM hk
  obtain ⟨C, hC, hbound⟩ := zkn hFord
    (show 0 < 2 * k by positivity) hA
  refine ⟨C, hC, ?_⟩
  intro X _ P E w M z g θ hz hM hw hP hE hg hθ
  exact hbound X P E w M z g θ hz hM hw hP hE
    (fun p hp => ⟨(hg p hp).1, by linarith [(hg p hp).2.1]⟩) hθ
    (hdim P g z (fun p hp => (hP p hp).1) hg)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zlI (D : Finset ℕ)
    (hD : ∀ p ∈ D, p.Prime) (k : ℕ) :
    k ^ D.card ≤ (∏ p ∈ D, p) ^ k := by
  calc
    _ = ∏ _p ∈ D, k := by simp
    _ ≤ ∏ p ∈ D, p ^ k := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
      k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (hD p hp).two_le k))
    _ = _ := prod_pow D k id
theorem zmK (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (k N : ℕ) :
    (∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ N), k ^ D.card) ≤
      (N + 1) * N ^ k := by
  classical
  let S := P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ N)
  have hinj : Set.InjOn (fun D : Finset ℕ => ∏ p ∈ D, p) (↑S : Set (Finset ℕ)) := by
    intro D hD E hE heq
    exact zeq hP
      (mem_powerset.mp (mem_filter.mp hD).1)
      (mem_powerset.mp (mem_filter.mp hE).1) heq
  have hsub : S.image (fun D => ∏ p ∈ D, p) ⊆ range (N + 1) := by
    intro d hd
    obtain ⟨D, hD, rfl⟩ := mem_image.mp hd
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2)
  calc
    _ ≤ ∑ D ∈ S, (∏ p ∈ D, p) ^ k := by
      apply sum_le_sum
      intro D hD
      exact zlI D
        (fun p hp => hP p (mem_powerset.mp (mem_filter.mp hD).1 hp)) k
    _ = ∑ d ∈ S.image (fun D => ∏ p ∈ D, p), d ^ k := (sum_image (f := fun d : ℕ => d ^ k) hinj).symm
    _ ≤ ∑ d ∈ range (N + 1), d ^ k := sum_le_sum_of_subset hsub
    _ ≤ ∑ _d ∈ range (N + 1), N ^ k := by
      apply sum_le_sum
      intro d hd
      exact Nat.pow_le_pow_left (Nat.le_of_lt_succ (mem_range.mp hd)) k
    _ = _ := by simp
theorem zmL (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (r : ℕ → ℕ) (k N : ℕ) (hr : ∀ p ∈ P, r p ≤ k) :
    (∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ N), ∏ p ∈ D, r p) ≤
      (N + 1) * N ^ k := by
  apply le_trans _ (zmK P hP k N)
  apply sum_le_sum
  intro D hD
  calc
    _ ≤ ∏ _p ∈ D, k := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
      hr p (mem_powerset.mp (mem_filter.mp hD).1 hp))
    _ = _ := by simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zcl (P : Finset ℕ) (A : ∀ p : ℕ, Finset (ZMod p))
    (n : ℕ) : Finset ℕ := P.filter (fun p => (n : ZMod p) ∈ A p)
theorem zmw (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (A : ∀ p : ℕ, Finset (ZMod p)) {a b : ℕ} (hab : a ≤ b)
    {D : Finset ℕ} (hD : D ⊆ P) :
    |zbD (fun n : Ico a b => zcl P A n) (fun _ => 1)
      ((b : ℝ) - a) (fun p => ((A p).card : ℝ) / p) D| ≤
        2 * ∏ p ∈ D, ((A p).card : ℝ) := by
  classical
  have hcond (n : Ico a b) : D ⊆ zcl P A n ↔
      ∀ p ∈ D, (n.val : ZMod p) ∈ A p := by
    constructor
    · intro h p hp
      exact (mem_filter.mp (h hp)).2
    · intro h p hp
      exact mem_filter.mpr ⟨hD hp, h p hp⟩
  have hid : zbD (fun n : Ico a b => zcl P A n) (fun _ => 1)
      ((b : ℝ) - a) (fun p => ((A p).card : ℝ) / p) D =
      (∑ n ∈ Ico a b, if ∀ p ∈ D, (n : ZMod p) ∈ A p then (1 : ℝ) else 0) -
        ((b : ℝ) - a) * ∏ p ∈ D, ((A p).card : ℝ) / p := by
    unfold zbD zdV
    simp_rw [hcond]
    rw [(Ico a b).sum_coe_sort (fun n : ℕ =>
      if ∀ p ∈ D, (n : ZMod p) ∈ A p then (1 : ℝ) else 0)]
  rw [hid]
  exact zlL D (fun p hp => hP p (hD hp)) A hab
theorem znB (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {k : ℝ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (A : ∀ p : ℕ, Finset (ZMod p))
      (θ : ℕ → ℝ) (a b : ℕ) (z : ℝ), a ≤ b → 2 ≤ z →
      (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z ∧ 2 * k ≤ p) →
      (∀ p ∈ P, ((A p).card : ℝ) ≤ k) →
      (∀ p ∈ P, 0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ n ∈ Ico a b, ∏ p ∈ zcl P A n, θ p) ≤
        C * ((b : ℝ) - a) *
          (∏ p ∈ P, (1 - ((A p).card : ℝ) / p + ((A p).card : ℝ) / p * θ p)) +
        2 * ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p : ℕ) ≤ z),
          ∏ p ∈ D, ((A p).card : ℝ) := by
  classical
  obtain ⟨C, hC, hbound⟩ := znD hFord hM hk
  refine ⟨C, hC, ?_⟩
  intro P A θ a b z hab hz hP hA hθ
  let E := fun n : Ico a b => zcl P A n
  let g := fun p => ((A p).card : ℝ) / p
  have hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 / 2 ∧ g p ≤ k / (p : ℝ) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).1.pos
    dsimp [g]
    refine ⟨by positivity, ?_, div_le_div_of_nonneg_right (hA p hp) hp0.le⟩
    apply (div_le_iff₀ hp0).mpr
    linarith [(hP p hp).2.2, hA p hp]
  have h := hbound (Ico a b) P E (fun _ => 1) ((b : ℝ) - a) z g θ hz
    (sub_nonneg.mpr (by exact_mod_cast hab)) (by intros; norm_num)
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩)
    (fun n => filter_subset _ _) hg hθ
  simp only [one_mul] at h
  dsimp only [E, g] at h
  rw [(Ico a b).sum_coe_sort (fun n : ℕ => ∏ p ∈ zcl P A n, θ p)] at h
  apply h.trans
  apply add_le_add le_rfl
  rw [mul_sum]
  apply sum_le_sum
  intro D hD
  exact zmw P (fun p hp => (hP p hp).1) A hab
    (mem_powerset.mp (mem_filter.mp hD).1)
theorem znC
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (A : ∀ p : ℕ, Finset (ZMod p))
      (θ : ℕ → ℝ) (a b Z : ℕ), a ≤ b → 2 ≤ Z →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ 2 * k ≤ p) →
      (∀ p ∈ P, (A p).card ≤ k) →
      (∀ p ∈ P, 0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ n ∈ Ico a b, ∏ p ∈ zcl P A n, θ p) ≤
        C * ((b : ℝ) - a) *
          (∏ p ∈ P, (1 - ((A p).card : ℝ) / p + ((A p).card : ℝ) / p * θ p)) +
        2 * (Z + 1 : ℝ) * (Z : ℝ) ^ k := by
  obtain ⟨C, hC, hbound⟩ := znB hFord hM
    (show (0 : ℝ) < k by exact_mod_cast hk)
  refine ⟨C, hC, ?_⟩
  intro P A θ a b Z hab hZ hP hA hθ
  have h := hbound P A θ a b Z hab (by exact_mod_cast hZ)
    (fun p hp => ⟨(hP p hp).1, by exact_mod_cast (hP p hp).2.1,
      by exact_mod_cast (hP p hp).2.2⟩)
    (fun p hp => by exact_mod_cast hA p hp) hθ
  apply h.trans
  apply add_le_add le_rfl
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have heq : P.powerset.filter (fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ (Z : ℝ)) =
      P.powerset.filter (fun D => (∏ p ∈ D, p : ℕ) ≤ Z) := by
    ext D
    simp only [mem_filter, Nat.cast_le]
  rw [heq]
  exact_mod_cast zmL P (fun p hp => (hP p hp).1)
    (fun p => (A p).card) k Z hA
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zfp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (μ F : ∀ i, Ω i → ℝ) :
    (∑ ω, zak μ ω * ∏ i, F i (ω i)) =
      ∏ i, ∑ x, μ i x * F i x := by
  simp_rw [zak, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => μ i x * F i x)).symm
theorem zlQ
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (Ω : P → Type) [∀ p, Fintype (Ω p)]
      (μ : ∀ p, Ω p → ℝ) (A : ∀ p : P, Ω p → Finset (ZMod p.val))
      (a b Z : ℕ), a ≤ b → 2 ≤ Z →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ 2 * k ≤ p) →
      (∀ p x, 0 ≤ μ p x) → (∀ p, ∑ x, μ p x = 1) →
      (∀ p x, (A p x).card ≤ k) →
      (∑ n ∈ Ico a b, ∏ p : P, ∑ x, μ p x *
        (if (n : ZMod p.val) ∈ A p x then 0 else 1)) ≤
      C * ((b : ℝ) - a) * (∏ p : P, ∑ x, μ p x *
        (1 - ((A p x).card : ℝ) / p.val)) +
      2 * (Z + 1 : ℝ) * (Z : ℝ) ^ k := by
  classical
  obtain ⟨C, hC, hbound⟩ := znC hFord hM hk
  refine ⟨C, hC, ?_⟩
  intro P Ω _ μ A a b Z hab hZ hP hμ hμ1 hA
  let roots (ω : ∀ p, Ω p) (q : ℕ) : Finset (ZMod q) :=
    if hq : q ∈ P then A ⟨q, hq⟩ (ω ⟨q, hq⟩) else ∅
  have hroot (ω : ∀ p, Ω p) (p : P) : roots ω p.val = A p (ω p) := by
    simp [roots, p.property]
  have hprod (ω : ∀ p, Ω p) (n : ℕ) :
      (∏ p ∈ zcl P (roots ω) n, (0 : ℝ)) =
        ∏ p : P, if (n : ZMod p.val) ∈ A p (ω p) then 0 else 1 := by
    calc
      _ = ∏ p ∈ P, if (n : ZMod p) ∈ roots ω p then (0 : ℝ) else 1 := by
        simp only [zcl, prod_filter]
      _ = ∏ p : P, if (n : ZMod p.val) ∈ roots ω p.val then (0 : ℝ) else 1 :=
        (P.prod_coe_sort (fun p : ℕ => if (n : ZMod p) ∈ roots ω p then (0 : ℝ) else 1)).symm
      _ = _ := by simp_rw [hroot]
  have hpoint (ω : ∀ p, Ω p) :
      (∑ n ∈ Ico a b, ∏ p : P,
        if (n : ZMod p.val) ∈ A p (ω p) then (0 : ℝ) else 1) ≤
        C * ((b : ℝ) - a) *
          (∏ p : P, (1 - ((A p (ω p)).card : ℝ) / p.val)) +
        2 * (Z + 1 : ℝ) * (Z : ℝ) ^ k := by
    have h := hbound P (roots ω) (fun _ => 0) a b Z hab hZ hP
      (fun p hp => by simpa [roots, hp] using hA ⟨p, hp⟩ (ω ⟨p, hp⟩))
      (by intros; norm_num)
    simp_rw [hprod] at h
    simpa only [mul_zero, add_zero,
      ← P.prod_coe_sort (fun p : ℕ => 1 - ((roots ω p).card : ℝ) / p), hroot] using h
  calc
    _ = ∑ ω, zak μ ω * (∑ n ∈ Ico a b, ∏ p : P,
        if (n : ZMod p.val) ∈ A p (ω p) then (0 : ℝ) else 1) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro n _
      exact (zfp μ
        (fun p x => if (n : ZMod p.val) ∈ A p x then 0 else 1)).symm
    _ ≤ ∑ ω, zak μ ω *
        (C * ((b : ℝ) - a) * (∏ p : P, (1 - ((A p (ω p)).card : ℝ) / p.val)) +
          2 * (Z + 1 : ℝ) * (Z : ℝ) ^ k) := by
      apply sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (hpoint ω) (zka μ hμ ω)
    _ = _ := by
      simp_rw [mul_add, sum_add_distrib]
      have hfirst : (∑ ω, zak μ ω *
          (C * ((b : ℝ) - a) * ∏ p : P, (1 - ((A p (ω p)).card : ℝ) / p.val))) =
          C * ((b : ℝ) - a) * ∏ p : P, ∑ x, μ p x *
            (1 - ((A p x).card : ℝ) / p.val) := by
        rw [← zfp, mul_sum]
        apply sum_congr rfl
        intro ω _
        ring
      rw [hfirst, ← sum_mul, zfr μ hμ1, one_mul]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zeK {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (root : ι → α) (θ : ι → ℝ) (x : α) :
    (∑ S ∈ I.powerset, zac I (fun i => 1 - θ i) S *
      (if x ∈ S.image root then 0 else 1)) =
      ∏ i ∈ I.filter (fun i => root i = x), θ i := by
  classical
  let E := I.filter (fun i => root i = x)
  have hid (S : Finset ι) (hS : S ⊆ I) :
      zaQ S E = if x ∈ S.image root then 0 else 1 := by
    have hiff : Disjoint S E ↔ x ∉ S.image root := by
      constructor
      · intro h hx
        obtain ⟨i, hiS, hi⟩ := mem_image.mp hx
        exact disjoint_left.mp h hiS (mem_filter.mpr ⟨hS hiS, hi⟩)
      · intro h
        apply disjoint_left.mpr
        intro i hiS hiE
        exact h (mem_image.mpr ⟨i, hiS, (mem_filter.mp hiE).2⟩)
    unfold zaQ
    by_cases hx : x ∈ S.image root
    · have hn : ¬ Disjoint S E := fun h => (hiff.mp h) hx
      simp [hn, hx]
    · simp [hiff.mpr hx, hx]
  have h := zeJ I E (filter_subset _ _) θ
  apply Eq.trans _ h
  apply sum_congr rfl
  intro S hS
  rw [hid S (mem_powerset.mp hS)]
theorem zmz {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 0 < Fintype.card α) (T : Finset α) :
    (∑ x : α, (if x ∈ T then (0 : ℝ) else 1)) / Fintype.card α =
      1 - (T.card : ℝ) / Fintype.card α := by
  have hx (x : α) : (if x ∈ T then (0 : ℝ) else 1) =
      1 - (if x ∈ T then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  simp_rw [hx]
  rw [sum_sub_distrib]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one,
    sum_ite_mem, sum_const]
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast hα.ne'
  simp [sub_div, hcard]
theorem zhl {ι α : Type*} [DecidableEq ι]
    [Fintype α] [DecidableEq α] (hα : 0 < Fintype.card α)
    (I : Finset ι) (root : ι → α) (θ : ι → ℝ) :
    (∑ S ∈ I.powerset, zac I (fun i => 1 - θ i) S *
      (1 - ((S.image root).card : ℝ) / Fintype.card α)) =
      (∑ x : α, ∏ i ∈ I.filter (fun i => root i = x), θ i) / Fintype.card α := by
  simp_rw [← zmz hα, ← mul_div_assoc]
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact zeK I root θ x
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def zah {α : Type*} (t : ℝ) (a x : α) : ℝ :=
  if x = a then t else 1
open Classical in
theorem znf {α : Type*} [Fintype α] (t u : ℝ) (a b : α)
    (hab : a ≠ b) :
    ∑ x : α, zah t a x * zah u b x =
      (Fintype.card α : ℝ) - 2 + t + u := by
  have heq (x : α) : zah t a x * zah u b x =
      1 + (if x = a then t - 1 else 0) + (if x = b then u - 1 else 0) := by
    by_cases ha : x = a <;> by_cases hb : x = b
    · exact False.elim (hab (ha.symm.trans hb))
    all_goals simp [zah, ha, hb, hab, Ne.symm hab]
  simp_rw [heq]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zbB {α : Type*} (a x : α) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ zah t a x := by
  classical
  unfold zah
  split_ifs <;> positivity
theorem zdU {α : Type*} (a x : α) {t : ℝ} (ht : t ≤ 1) :
    zah t a x ≤ 1 := by
  classical
  unfold zah
  split_ifs <;> linarith
theorem zlg {x d : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    1 ≤ (1 - d * x) ^ 3 * (1 + 24 * x) := by
  have hdx : 0 ≤ d * x := mul_nonneg hd hx
  have hdxle : d * x ≤ x := mul_le_of_le_one_left hx hd1
  have hcube : (1 / 8 : ℝ) ≤ (1 - d * x) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (show (1 / 2 : ℝ) ≤ 1 - d * x by linarith) 3
    norm_num at h
    exact h
  have hbernoulli : 1 - 3 * x ≤ (1 - d * x) ^ 3 := by
    have hprod := mul_nonneg (sq_nonneg (d * x)) (show 0 ≤ 3 - d * x by linarith)
    nlinarith
  have hextra := mul_le_mul_of_nonneg_left hcube (show 0 ≤ 24 * x by positivity)
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zlE (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) (n : ℕ) :
    (∏ p ∈ D, p) ∣ n ↔ ∀ p ∈ D, p ∣ n := by
  refine ⟨fun h p hp => (dvd_prod_of_mem id hp).trans h, ?_⟩
  intro h
  by_cases hn : n = 0
  · simp [hn]
  have hsub : D ⊆ n.primeFactors := fun p hp => (hD p hp).mem_primeFactors (h p hp) hn
  exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)
open Classical in
theorem zjB (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (b : ℕ → ℝ) (n : ℕ) :
    (∏ p ∈ P, if p ∣ n then 1 + b p else 1) =
      ∑ D ∈ P.powerset, if (∏ p ∈ D, p) ∣ n then ∏ p ∈ D, b p else 0 := by
  have heq (p : ℕ) : (if p ∣ n then 1 + b p else 1) =
      1 + (if p ∣ n then b p else 0) := by split_ifs <;> simp
  simp_rw [heq]
  rw [prod_one_add]
  apply sum_congr rfl
  intro D hD
  rw [prod_ite_zero]
  simp only [zlE D (fun p hp => hP p (mem_powerset.mp hD hp))]
open Classical in
theorem zjC (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (b : ℕ → ℝ) (hb : ∀ p ∈ P, 0 ≤ b p) (U : ℕ) :
    (∑ n ∈ Ioc 0 U, ∏ p ∈ P, if p ∣ n then 1 + b p else 1) ≤
      (U : ℝ) * ∏ p ∈ P, (1 + b p / p) := by
  simp_rw [zjB P hP b]
  rw [sum_comm]
  calc
    _ = ∑ D ∈ P.powerset,
        ((U / (∏ p ∈ D, p) : ℕ) : ℝ) * ∏ p ∈ D, b p := by
      apply sum_congr rfl
      intro D _
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ D ∈ P.powerset, ((U : ℝ) / (∏ p ∈ D, p)) * ∏ p ∈ D, b p := by
      apply sum_le_sum
      intro D hD
      apply mul_le_mul_of_nonneg_right Nat.cast_div_le
      exact prod_nonneg (fun p hp => hb p (mem_powerset.mp hD hp))
    _ = (U : ℝ) * ∑ D ∈ P.powerset, ∏ p ∈ D, (b p / p) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro D _
      rw [prod_div_distrib, Nat.cast_prod]
      ring
    _ = _ := by rw [← prod_one_add]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zae (C : ℝ) (j : ℕ) : ℝ :=
  ∏ p ∈ j.primeFactors, (1 + C / p)
theorem zbH {C : ℝ} (hC : 0 ≤ C) (j : ℕ) :
    1 ≤ zae C j := by
  exact Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (div_nonneg hC (Nat.cast_nonneg p)))
theorem zfM {C : ℝ} (hC : 0 ≤ C) (r : ℕ)
    {p : ℕ} (hp : 1 ≤ p) :
    0 ≤ (1 + C / p) ^ r - 1 ∧
      (1 + C / p) ^ r - 1 ≤ ((r : ℝ) * C * (1 + C) ^ (r - 1)) / p := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hx : 1 ≤ 1 + C / p := le_add_of_nonneg_right (div_nonneg hC (Nat.cast_nonneg p))
  have hupper : 1 + C / p ≤ 1 + C := by
    linarith [div_le_self hC hp1]
  have hn : 0 ≤ (1 + C / p) ^ r - 1 := by
    exact sub_nonneg.mpr (one_le_pow₀ hx)
  refine ⟨hn, ?_⟩
  have h := abs_pow_sub_pow_le (1 + C / (p : ℝ)) 1 r
  simp only [one_pow, abs_of_nonneg hn, abs_of_nonneg (by positivity : 0 ≤ 1 + C / (p : ℝ)),
    abs_one, max_eq_left hx, add_sub_cancel_left, abs_of_nonneg (by positivity : 0 ≤ C / (p : ℝ))] at h
  calc
    _ ≤ C / (p : ℝ) * r * (1 + C / p) ^ (r - 1) := h
    _ ≤ C / (p : ℝ) * r * (1 + C) ^ (r - 1) := by gcongr
    _ = _ := by ring
open Classical in
theorem zgm {C : ℝ} (hC : 0 ≤ C) (r U : ℕ) :
    (∑ j ∈ Ioc 0 U, zae C j ^ r) ≤
      Real.exp ((r : ℝ) * C * (1 + C) ^ (r - 1)) * U := by
  let P := Nat.primesLE U
  let b := fun p : ℕ => (1 + C / (p : ℝ)) ^ r - 1
  let K := (r : ℝ) * C * (1 + C) ^ (r - 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hb (p : ℕ) (hp : p ∈ P) : 0 ≤ b p :=
    (zfM hC r (hP p hp).one_le).1
  have hbBound (p : ℕ) (hp : p ∈ P) : b p / p ≤ K / (p : ℝ) ^ 2 := by
    have h := div_le_div_of_nonneg_right
      (zfM hC r (hP p hp).one_le).2 (Nat.cast_nonneg p)
    simpa [b, K, div_div, pow_two] using h
  have hsum : (∑ p ∈ P, b p / p) ≤ K := by
    calc
      _ ≤ ∑ p ∈ P, K / (p : ℝ) ^ 2 := sum_le_sum hbBound
      _ = K * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by simp_rw [div_eq_mul_inv]; rw [mul_sum]; simp
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left
        (by
          simpa using zex P (by norm_num : (1 : ℕ) ≠ 0)
            (fun p hp => (hP p hp).one_lt)) hK
      _ = K := mul_one _
  have hprod : (∏ p ∈ P, (1 + b p / p)) ≤ Real.exp K := by
    calc
      _ ≤ ∏ p ∈ P, Real.exp (b p / p) := Finset.prod_le_prod
        (fun p hp => by have := hb p hp; positivity)
        (fun p _ => by simpa [add_comm] using Real.add_one_le_exp (b p / p))
      _ = Real.exp (∑ p ∈ P, b p / p) := (Real.exp_sum _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hsum
  have heq (j : ℕ) (hj : j ∈ Ioc 0 U) : zae C j ^ r =
      ∏ p ∈ P, if p ∣ j then 1 + b p else 1 := by
    have hj0 : j ≠ 0 := Nat.ne_of_gt (mem_Ioc.mp hj).1
    have hfac : j.primeFactors = P.filter (fun p => p ∣ j) := by
      ext p
      simp only [P, mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hd, _⟩
        exact ⟨⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hd).trans (mem_Ioc.mp hj).2, hp⟩, hd⟩
      · rintro ⟨⟨_, hp⟩, hd⟩
        exact ⟨hp, hd, hj0⟩
    rw [zae, hfac, ← prod_pow, prod_filter]
    apply prod_congr rfl
    intro p _
    simp [b]
  calc
    _ = ∑ j ∈ Ioc 0 U, ∏ p ∈ P, if p ∣ j then 1 + b p else 1 := sum_congr rfl heq
    _ ≤ (U : ℝ) * ∏ p ∈ P, (1 + b p / p) := zjC P hP b hb U
    _ ≤ (U : ℝ) * Real.exp K := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg U)
    _ = _ := by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zgf {p : ℕ} [NeZero p] (f : ZMod p → ℝ) :
    (∑ r : ZMod p, f r) = ∑ n ∈ range p, f n := by
  have h := zcZ (fun r => (f r : ℂ))
  exact_mod_cast h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zbS (P Z n : ℕ) : ℝ :=
  ∏ p ∈ zbj Z, zah (zaV P p) 0 (n : ZMod p)
theorem zdW (P Z n : ℕ) : 0 ≤ zbS P Z n :=
  prod_nonneg (fun p _ => zbB _ _ (zbe P p).1)
theorem zmF (P Z n : ℕ) :
    zaJ (Nat.primesLE P) (1 / 2) n ≤ zbS P Z n := by
  classical
  by_cases hd : Disjoint n.primeFactors (Nat.primesLE P)
  · by_cases hsq : Squarefree n
    · have hcard : ArithmeticFunction.cardFactors n = n.primeFactors.card := by
        calc
          _ = ArithmeticFunction.cardFactors (∏ p ∈ n.primeFactors, p) :=
            congrArg ArithmeticFunction.cardFactors (Nat.prod_primeFactors_of_squarefree hsq).symm
          _ = _ := zdR _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
      have heq (p : ℕ) (hp : p ∈ zbj Z) :
          zah (zaV P p) 0 (n : ZMod p) =
            if p ∣ n then (1 / 2 : ℝ) else 1 := by
        have hpprime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
        by_cases hpn : p ∣ n
        · have hpP : ¬ p ≤ P := by
            intro h
            exact disjoint_left.mp hd (hpprime.mem_primeFactors hpn hsq.ne_zero)
              (Nat.mem_primesLE.mpr ⟨h, hpprime⟩)
          simp [zah, ZMod.natCast_eq_zero_iff, hpn, zaV, hpP]
        · simp [zah, ZMod.natCast_eq_zero_iff, hpn]
      have hsub : (zbj Z).filter (fun p => p ∣ n) ⊆ n.primeFactors := by
        intro p hp
        have hmem := mem_filter.mp hp
        exact (Nat.mem_primesLE.mp (mem_filter.mp hmem.1).1).2.mem_primeFactors hmem.2 hsq.ne_zero
      have hsieve : zbS P Z n =
          (1 / 2 : ℝ) ^ ((zbj Z).filter (fun p => p ∣ n)).card := by
        unfold zbS
        simp_rw [prod_congr rfl heq, ← prod_filter]
        simp
      rw [zaJ, ArithmeticFunction.coe_mk, if_pos hd,
        zbt, ArithmeticFunction.coe_mk, if_pos hsq, hcard, hsieve]
      exact pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (card_le_card hsub)
    · simpa [zaJ, zbt, hd, hsq] using zdW P Z n
  · simpa [zaJ, hd] using zdW P Z n
theorem zdK (B Z n : ℕ) :
    zal B n ≤ zap B * zbS (zab B) Z n :=
  mul_le_mul_of_nonneg_left (zmF _ _ _) (zbW B)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def zca (B : ℕ) : ℝ := Real.log (zat B)
noncomputable def zdQ (B : ℕ) (g : ℝ) (S : Finset ℕ) : Finset ℕ :=
  if g < 1 then S.filter (fun p : ℕ => Real.log p ≤ (B : ℝ) ^ g) else S
noncomputable def zgc (B i : ℕ) : ℝ :=
  (2 : ℝ) ^ i * Real.log (zab B)
def zaL (B L : ℕ) (τ C : ℝ) (S : Finset ℕ) : Prop :=
  (∀ i ∈ Icc 1 L, (((i : ℝ) / L) / 2 - τ) * zca B ≤
      (zdQ B ((i : ℝ) / L) S).card ∧
    ((zdQ B ((i : ℝ) / L) S).card : ℝ) ≤
      (((i : ℝ) / L) / 2 + τ) * zca B) ∧
  (∀ i : ℕ, (2 / 5 : ℝ) * Real.log ((B : ℝ) / zgc B i) - C ≤
    ((S.filter (fun p : ℕ => zgc B i < Real.log p)).card : ℝ))
noncomputable def zaf (B n : ℕ) : Finset ℕ :=
  (zaa B).filter (fun p => p ∣ n)
noncomputable def zaT (B : ℕ) (S : Finset ℕ) : ℝ :=
  zat B ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ S.card
open Classical in
noncomputable def zaw (B L : ℕ) (τ C : ℝ) (S : Finset ℕ) : ℝ :=
  if zaL B L τ C S then zaT B S else 0
open Classical in
noncomputable def zaq (B L : ℕ) (τ C : ℝ) (n : ℕ) : ℝ :=
  if zaL B L τ C (zaf B n) then zal B n else 0
theorem zaL.total_lower {B L : ℕ} {τ C : ℝ} {S : Finset ℕ}
    (h : zaL B L τ C S) (hL : 1 ≤ L) :
    (1 / 2 - τ) * zca B ≤ (S.card : ℝ) := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  simpa only [div_self hL0, zdQ, lt_self_iff_false, ite_false] using
    (h.1 L (mem_Icc.mpr ⟨hL, le_rfl⟩)).1
theorem zgi {B : ℕ} {τ : ℝ} {S : Finset ℕ}
    (hB : 1 < B) (hS : (1 / 2 - τ) * zca B ≤ (S.card : ℝ)) :
    zaT B S ≤ zat B ^ zaz τ := by
  have hR := zcP hB
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have he : (1 / 2 : ℝ) ^ S.card = Real.exp (-Real.log 2 * (S.card : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), hlog]
  rw [zaT, he, Real.rpow_def_of_pos hR, ← Real.exp_add,
    Real.rpow_def_of_pos hR]
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_left hS (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  dsimp [zca, zaz, zdb] at *
  nlinarith
theorem zbR (B L : ℕ) (τ C : ℝ) (S : Finset ℕ) :
    0 ≤ zaw B L τ C S := by
  unfold zaw zaT
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (by unfold zat; positivity) _) (by positivity)
  · rfl
theorem zbQ (B L : ℕ) (τ C : ℝ) (n : ℕ) :
    0 ≤ zaq B L τ C n := by
  unfold zaq
  split_ifs
  · exact zaN _ _
  · rfl
theorem ziN {B n : ℕ} (hn : n ≠ 0) :
    zal B n ≤ Real.log (zab B) * zaT B (zaf B n) := by
  classical
  have hs0 : 0 ≤ zap B := zbW B
  have hright : 0 ≤ Real.log (zab B) * zaT B (zaf B n) := by
    exact mul_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (Real.rpow_nonneg (by unfold zat; positivity) _) (by positivity))
  by_cases hd : Disjoint n.primeFactors (Nat.primesLE (zab B))
  · by_cases hsq : Squarefree n
    · have hcard : ArithmeticFunction.cardFactors n = n.primeFactors.card := by
        calc
          _ = ArithmeticFunction.cardFactors (∏ p ∈ n.primeFactors, p) :=
            congrArg ArithmeticFunction.cardFactors (Nat.prod_primeFactors_of_squarefree hsq).symm
          _ = _ := zdR _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
      have hsub : zaf B n ⊆ n.primeFactors := by
        intro p hp
        obtain ⟨hpP, hpn⟩ := mem_filter.mp hp
        exact (Nat.mem_primesLE.mp (mem_filter.mp hpP).1).2.mem_primeFactors hpn hn
      have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (card_le_card hsub)
      simpa only [zal, zaJ, ArithmeticFunction.coe_mk,
        if_pos hd, zbt, if_pos hsq, hcard, zaT,
        zap, mul_assoc] using mul_le_mul_of_nonneg_left hpow hs0
    · simpa [zal, zaJ, zbt, hd, hsq] using hright
  · simpa [zal, zaJ, hd] using hright
theorem ziG {B n : ℕ} (hn : n ≠ 0) :
    zaf B n = n.primeFactors ∩ zaa B := by
  classical
  ext p
  simp only [zaf, mem_filter, mem_inter]
  constructor
  · rintro ⟨hp, hpn⟩
    exact ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.mem_primeFactors hpn hn, hp⟩
  · rintro ⟨hp, hP⟩
    exact ⟨hP, (Nat.mem_primeFactors.mp hp).2.1⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
@[simp] theorem ziP (B : ℕ) : zal B 0 = 0 := by
  simp [zal, zaJ, zbt]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zgk (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (S.card : ℝ) * Real.log 2 ≤ Real.log (∏ p ∈ S, p : ℕ) := by
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (hS p hp).ne_zero)]
  calc
    _ = ∑ _p ∈ S, Real.log 2 := by simp
    _ ≤ _ := sum_le_sum (fun p hp => Real.log_le_log (by norm_num)
      (by exact_mod_cast (hS p hp).two_le))
theorem zfC {P z : ℝ} (hP : 0 < P)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hcut : ∀ p ∈ S, P ≤ p) :
    (∏ p ∈ S, (1 - z / (p : ℝ))⁻¹) ≤ Real.exp (2 * (S.card : ℝ) / P) := by
  have hx (p : ℕ) (hp : p ∈ S) : 0 ≤ z / (p : ℝ) ∧ z / (p : ℝ) ≤ 1 / 2 := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hS p hp).pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    exact ⟨div_nonneg hz hp0.le, (div_le_iff₀ hp0).mpr (by linarith)⟩
  have hsum : (∑ p ∈ S, z / (p : ℝ)) ≤ (S.card : ℝ) / P := by
    calc
      _ ≤ ∑ _p ∈ S, 1 / P := sum_le_sum (fun p hp => by
        have hp0 : (0 : ℝ) < p := hP.trans_le (hcut p hp)
        exact (div_le_div_of_nonneg_right hz1 hp0.le).trans
          (one_div_le_one_div_of_le hP (hcut p hp)))
      _ = _ := by simp [div_eq_mul_inv]
  exact (zfD S (fun p => z / (p : ℝ)) hx).trans
    (Real.exp_le_exp.mpr (by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)))
theorem zhj {P S : Finset ℕ} (q : ℕ → ℝ)
    (hS : S ⊆ P) (hq : ∀ p ∈ S, 1 - q p ≠ 0) :
    zac P q S =
      zbJ P q S * ∏ p ∈ S, (1 - q p)⁻¹ := by
  rw [znu q hS, prod_inv_distrib, mul_assoc,
    mul_inv_cancel₀ (prod_ne_zero_iff.mpr hq), mul_one]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem ziL {B : ℕ} (hB : 1 < B) :
    zap B * zat B ^ (1 / 2 : ℝ) = B := by
  unfold zap
  rw [mul_assoc, ← Real.rpow_add (zcP hB)]
  norm_num only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  rw [mul_comm, zdA hB]
theorem zly
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop,
      zaO (zaa B) (1 / 2) ≤ C * zap B / B := by
  let C : ℝ := (4 : ℝ) ^ (-(1 / 2 : ℝ)) + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  have ht := zeI hM (z := 1 / 2) (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (Iio_mem_nhds (show (4 : ℝ) ^ (-(1 / 2 : ℝ)) < C by
      dsimp [C]; linarith)), eventually_gt_atTop 1] with B hQ hB
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (Nat.zero_lt_of_lt hB)
  apply (le_div_iff₀ hB0).mpr
  calc
    _ = (zaO (zaa B) (1 / 2) * zat B ^ (1 / 2 : ℝ)) *
        zap B := by rw [mul_right_comm, mul_assoc, ziL hB]
    _ ≤ C * zap B :=
      mul_le_mul_of_nonneg_right hQ.le (zbW B)
theorem zgV :
    ∀ᶠ B : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ zaa B →
      (∏ p ∈ S, p : ℕ) ≤ Real.exp ((16 / 5 : ℝ) * B) →
      (∏ p ∈ S, (1 - (1 / 2 : ℝ) / p)⁻¹) ≤ Real.exp 1 := by
  have ht : Tendsto (fun B : ℕ => (32 / (5 * Real.log 2)) *
      ((B : ℝ) / (zab B : ℝ))) atTop (𝓝 0) := by
    have hp := ((zfU (k := 1) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (32 / (5 * Real.log 2))
    simpa only [Function.comp_def, zab, Nat.cast_pow, pow_one, mul_zero] using hp
  filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop 1] with B hsmall hB
  intro S hS hn
  have hP : (0 : ℝ) < zab B := by
    exact_mod_cast (pow_pos (Nat.zero_lt_of_lt hB) 1000)
  have hprime : ∀ p ∈ S, p.Prime := by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp (hS hp)).1).2
  have hcut : ∀ p ∈ S, (zab B : ℝ) ≤ p := by
    intro p hp
    exact (mem_filter.mp (hS hp)).2.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : (S.card : ℝ) ≤ (16 / 5 : ℝ) * B / Real.log 2 := by
    apply (le_div_iff₀ hlog2).mpr
    refine (zgk S hprime).trans ?_
    have hn0 : (0 : ℝ) < (∏ p ∈ S, p : ℕ) := by
      exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
    simpa only [Real.log_exp] using Real.log_le_log hn0 hn
  apply (zfC hP (by norm_num) (by norm_num) S hprime hcut).trans
  apply Real.exp_le_exp.mpr
  calc
    2 * (S.card : ℝ) / zab B ≤
        2 * ((16 / 5 : ℝ) * B / Real.log 2) / zab B := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) hP.le
    _ = (32 / (5 * Real.log 2)) * ((B : ℝ) / (zab B : ℝ)) := by ring
    _ ≤ 1 := hsmall.le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def zbk {α : Type*} [DecidableEq α]
    (S T : Finset α) : ℝ := if T ⊆ S then (1 / 2 : ℝ)^S.card else 0
theorem zjS {α : Type*} [DecidableEq α]
    (P : Finset α) (S T : P.powerset) :
    zcF (zaP P S) (zaP P T) =
      zbk S.val T.val := by
  classical
  have heq : zcF (zaP P S) (zaP P T) =
      ∏ p ∈ P, if p ∈ S.val then (1 / 2 : ℝ) else if p ∈ T.val then 0 else 1 := by
    unfold zcF zak
    calc
      _ = ∏ p : P, if p.val ∈ S.val then (1 / 2 : ℝ) else if p.val ∈ T.val then 0 else 1 := by
        apply prod_congr rfl
        intro p _
        by_cases hs : p.val ∈ S.val <;> by_cases ht : p.val ∈ T.val <;>
          norm_num [zaP, zdn, zbn, hs, ht]
      _ = _ := prod_coe_sort P (fun p => if p ∈ S.val then (1 / 2 : ℝ) else if p ∈ T.val then 0 else 1)
  rw [heq]
  by_cases ht : T.val ⊆ S.val
  · rw [zbk, if_pos ht]
    have hp (p : α) : (if p ∈ S.val then (1 / 2 : ℝ) else if p ∈ T.val then 0 else 1) =
        if p ∈ S.val then (1 / 2 : ℝ) else 1 := by
      by_cases hs : p ∈ S.val
      · simp [hs]
      · have hn : p ∉ T.val := fun h => hs (ht h)
        simp [hs, hn]
    simp_rw [hp]
    rw [← prod_filter]
    have hf : P.filter (fun p => p ∈ S.val) = S.val := by
      ext p
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hp => (mem_powerset.mp S.property) hp)
    rw [hf, prod_const]
  · rw [zbk, if_neg ht]
    obtain ⟨p, hpT, hpS⟩ := not_subset.mp ht
    apply prod_eq_zero (mem_powerset.mp T.property hpT)
    simp only [hpT, hpS, ite_false, ite_true]
theorem zmY {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) {T : Finset α} (hT : T ⊆ P) :
    (∑ S ∈ P.powerset, zac P q S * zbk S T) =
      zac P (fun p => q p / 2) T := by
  classical
  let t : P.powerset := ⟨T, mem_powerset.mpr hT⟩
  have h := zjR (fun p : P => q p.val) (zaP P t)
  rw [← (zaP P).sum_comp] at h
  change (∑ s : P.powerset,
    zak (fun p : P => zbn (q p.val)) (zaP P s) *
      zcF (zaP P s) (zaP P t)) =
    zak (fun p : P => zbn (q p.val / 2)) (zaP P t) at h
  simp_rw [zdB, zjS] at h
  rw [zdB P (fun p => q p / 2) t] at h
  exact (sum_coe_sort P.powerset (fun S => zac P q S * zbk S T)).symm.trans h
theorem zmX {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (F : Finset α → ℝ) :
    (∑ S ∈ P.powerset, zac P q S *
      ∑ T ∈ P.powerset, zbk S T * F T) =
      ∑ T ∈ P.powerset, zac P (fun p => q p / 2) T * F T := by
  classical
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  rw [← sum_mul, zmY P q (mem_powerset.mp hT)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem zgg (B L : ℕ) (τ C : ℝ) (n : ℕ) :
    zaq B L τ C n ≤ zal B n := by
  unfold zaq
  split_ifs
  · exact le_rfl
  · exact zaN B n
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
open Classical in
theorem zfZ
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop, ∀ n : ℕ, 0 < n →
      (n : ℝ) ≤ Real.exp ((16 / 5 : ℝ) * B) →
      zbO (zaa B) (1 / 2) n ≤
        C * zal B n / ((B : ℝ) * n) := by
  obtain ⟨C, hC, hQ⟩ := zly hM
  refine ⟨Real.exp 1 * C, mul_pos (Real.exp_pos _) hC, ?_⟩
  filter_upwards [hQ, zgV, eventually_gt_atTop 1] with B hQB hodds hB
  intro n hn hsize
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 ≤ zaJ (Nat.primesLE (zab B)) (1 / 2) n := by
    unfold zaJ zbt
    simp only [ArithmeticFunction.coe_mk]
    split_ifs <;> positivity
  by_cases hs : n ∈ (zaa B).powerset.image (fun S => ∏ p ∈ S, p)
  · obtain ⟨S, hSP, hSn⟩ := mem_image.mp hs
    have hS : S ⊆ zaa B := mem_powerset.mp hSP
    have hprime : ∀ p ∈ zaa B, p.Prime := by
      intro p hp
      exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    have hnonzero : ∀ p ∈ S, 1 - (1 / 2 : ℝ) / p ≠ 0 := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p (hS hp)).two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hf : (1 / 2 : ℝ) / p < 1 := (div_lt_one hp0).mpr (by linarith)
      linarith
    have hmass : zbO (zaa B) (1 / 2) n =
        zbJ (zaa B) (fun p => (1 / 2 : ℝ) / p) S *
          ∏ p ∈ S, (1 - (1 / 2 : ℝ) / p)⁻¹ := by
      rw [← hSn, zlC (1 / 2) hprime hS,
        zhj _ hS hnonzero]
    have hnU : (n : ℝ) ≤ zbU B := by
      refine hsize.trans (Real.exp_le_exp.mpr ?_)
      nlinarith
    have hunc : zbJ (zaa B) (fun p => (1 / 2 : ℝ) / p) S =
        zaO (zaa B) (1 / 2) *
          zaJ (Nat.primesLE (zab B)) (1 / 2) n / n := by
      rw [← zgz (1 / 2) hprime hS, hSn]
      exact zns hnU (1 / 2)
    have hunc0 : 0 ≤ zbJ (zaa B) (fun p => (1 / 2 : ℝ) / p) S := by
      unfold zbJ
      apply mul_nonneg
      · apply prod_nonneg
        intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
        have hf : (1 / 2 : ℝ) / p ≤ 1 := (div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith)
        linarith
      · exact prod_nonneg (fun p _ => div_nonneg (by norm_num) (Nat.cast_nonneg p))
    rw [hmass]
    calc
      _ ≤ zbJ (zaa B) (fun p => (1 / 2 : ℝ) / p) S * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (hodds S hS (by simpa only [hSn] using hsize)) hunc0
      _ = Real.exp 1 * zaO (zaa B) (1 / 2) *
          zaJ (Nat.primesLE (zab B)) (1 / 2) n / n := by rw [hunc]; ring
      _ ≤ Real.exp 1 * (C * zap B / B) *
          zaJ (Nat.primesLE (zab B)) (1 / 2) n / n :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQB (Real.exp_pos _).le) hr) hn0.le
      _ = _ := by unfold zal; ring
  · rw [zlD (1 / 2) n hs]
    exact div_nonneg (mul_nonneg (mul_pos (Real.exp_pos _) hC).le (zaN B n))
      (mul_nonneg hB0.le hn0.le)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
def ziE (T k : ℕ) : Finset (ℕ × ℕ) :=
  (Ico (T * 2^k) (4 * T * 2^k)) ×ˢ (Ico (2^k) (2 * 2^k))
def zeZ (B T : ℕ) : Finset (ℕ × ℕ) :=
  (Ico B (4 * B)).biUnion (ziE T)
open Classical in
noncomputable def zcN (B T : ℕ) : Finset (ℕ × ℕ) :=
  (zeZ B T).filter fun ac =>
    Real.exp (B : ℝ) ≤ ac.2 ∧ (ac.2 : ℝ) ≤ Real.exp (2 * B) ∧
      T * ac.2 ≤ ac.1 ∧ ac.1 < 2 * T * ac.2
theorem zfQ (k : ℕ) :
    ((2^k : ℕ) : ℝ) = Real.exp ((k : ℝ) * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_cast
theorem ziF {B T a c : ℕ} (hB : 0 < B)
    (hcl : Real.exp (B : ℝ) ≤ c) (hcu : (c : ℝ) ≤ Real.exp (2 * B))
    (ha : T * c ≤ a) (ha' : a < 2 * T * c) :
    (a, c) ∈ zeZ B T := by
  have hc0 : 0 < c := by exact_mod_cast (Real.exp_pos (B : ℝ)).trans_le hcl
  have hcne : c ≠ 0 := Nat.ne_of_gt hc0
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hlo : B ≤ Nat.log 2 c := by
    apply (Nat.le_log_iff_pow_le (by norm_num) hcne).mpr
    have hpow : ((2^B : ℕ) : ℝ) ≤ c := by
      rw [zfQ]
      apply le_trans (Real.exp_le_exp.mpr _) hcl
      nlinarith only [Real.log_two_lt_d9]
    exact_mod_cast hpow
  have hhi : Nat.log 2 c < 4 * B := by
    apply (Nat.log_lt_iff_lt_pow (by norm_num) hcne).mpr
    have hpow : (c : ℝ) < ((2^(4 * B) : ℕ) : ℝ) := by
      rw [zfQ]
      apply lt_of_le_of_lt hcu
      apply Real.exp_lt_exp.mpr
      push_cast
      nlinarith only [Real.log_two_gt_d9, hB0]
    exact_mod_cast hpow
  have hcp := Nat.pow_log_le_self 2 hcne
  have hcp' := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) c
  rw [pow_succ, mul_comm _ 2] at hcp'
  apply mem_biUnion.mpr
  refine ⟨Nat.log 2 c, mem_Ico.mpr ⟨hlo, hhi⟩, ?_⟩
  apply mem_product.mpr
  constructor
  · apply mem_Ico.mpr
    constructor
    · exact (Nat.mul_le_mul_left T hcp).trans ha
    · have hh := Nat.mul_le_mul_left (2 * T) hcp'.le
      nlinarith only [ha', hh]
  · exact mem_Ico.mpr ⟨hcp, hcp'⟩
theorem zfP {B T a c : ℕ} (hB : 0 < B) :
    (a, c) ∈ zcN B T ↔
      Real.exp (B : ℝ) ≤ c ∧ (c : ℝ) ≤ Real.exp (2 * B) ∧
        T * c ≤ a ∧ a < 2 * T * c := by
  classical
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    exact mem_filter.mpr ⟨ziF hB h.1 h.2.1 h.2.2.1 h.2.2.2, h⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zeb {B : ℕ} {A : Finset ℕ}
    (hA : A ⊆ zaa B) : Disjoint A (Nat.primesLE (zab B)) := by
  apply disjoint_left.mpr
  intro p hp hsmall
  have hp0 : zab B < p := by exact_mod_cast (mem_filter.mp (hA hp)).2
  exact (not_lt_of_ge (Nat.mem_primesLE.mp hsmall).1) hp0
theorem ziI {B : ℕ} {A : Finset ℕ}
    (hA : A ⊆ zaa B) : zaf B (∏ p ∈ A, p) = A := by
  have hp : ∀ p ∈ A, p.Prime := fun p hp => zbm B p (hA hp)
  have hn : (∏ p ∈ A, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  rw [ziG hn, Nat.primeFactors_prod hp, inter_eq_left.mpr hA]
theorem ziO {B : ℕ} {A : Finset ℕ}
    (hA : A ⊆ zaa B) :
    zal B (∏ p ∈ A, p) = Real.log (zab B) * zaT B A := by
  have hp : ∀ p ∈ A, p.Prime := fun p hp => zbm B p (hA hp)
  simp only [zal, zap, zaT,
    zaJ, ArithmeticFunction.coe_mk, Nat.primeFactors_prod hp,
    zeb hA, ite_true, zbt,
    zga A hp, zdR A hp]
  ring
open Classical in
theorem zmc {B L : ℕ} {τ C : ℝ} {A : Finset ℕ}
    (hA : A ⊆ zaa B) :
    zaq B L τ C (∏ p ∈ A, p) =
      Real.log (zab B) * zaw B L τ C A := by
  rw [zaq, ziI hA]
  by_cases hr : zaL B L τ C A <;>
    simp only [zaw, hr, ite_true, ite_false, mul_zero]
  exact ziO hA
open Classical in
theorem zgh {B L : ℕ} {τ C : ℝ} {S A : Finset ℕ}
    (hB : 1 < B) (hS : S ⊆ zaa B) (hA : A ⊆ S) :
    zaq B L τ C (∏ p ∈ A, p) * zaw B L τ C (S \ A) =
      (B : ℝ) * zbk S A *
        (if zaL B L τ C A ∧ zaL B L τ C (S \ A) then 1 else 0) := by
  rw [zmc (hA.trans hS)]
  have he := zjT hA (Real.log (zab B)) (zat B)
    (zcP hB).le
  have he' : (Real.log (zab B) * zaT B A) *
      zaT B (S \ A) = (B : ℝ) * zbk S A := by
    unfold zaT zbk
    rw [if_pos hA, ← Real.sqrt_eq_rpow]
    calc
      _ = Real.log (zab B) * zat B * (1 / 2 : ℝ)^S.card := by
        convert! he using 1; ring
      _ = _ := by rw [mul_comm (Real.log _) _, zdA hB]
  by_cases ha : zaL B L τ C A <;>
    by_cases hr : zaL B L τ C (S \ A)
  all_goals simp only [zaw, ha, hr, and_self, and_false, false_and,
    ite_true, ite_false, mul_zero, zero_mul, mul_one]
  exact he'
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zbT (B L : ℕ) (τ C : ℝ) (n : ℕ) : ℝ :=
  zaw B L τ C (zaf B n)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zaX (B : ℕ) : ℕ :=
  (∏ p ∈ zaa B, p)^2
theorem zgS (B : ℕ) : 0 < zaX B := by
  unfold zaX
  exact pow_pos (prod_pos (fun p hp => (zbm B p hp).pos)) _
instance (B : ℕ) : NeZero (zaX B) :=
  ⟨(zgS B).ne'⟩
theorem zeG {B p : ℕ} {A : Finset ℕ}
    (hp : p ∈ zaa B) (hA : A ⊆ zaa B) :
    (∏ p ∈ A, p) * p ∣ zaX B := by
  unfold zaX
  rw [pow_two]
  exact Nat.mul_dvd_mul (prod_dvd_prod_of_subset A (zaa B) id hA)
    (dvd_prod_of_mem id hp)
theorem ziJ {B n m : ℕ} {A : Finset ℕ}
    (h : n ≡ m [MOD zaX B]) (hA : A ⊆ zaa B)
    (ha : (∏ p ∈ A, p) ∣ n) (hb : (∏ p ∈ A, p) ∣ m) :
    zaf B (n / (∏ p ∈ A, p)) =
      zaf B (m / (∏ p ∈ A, p)) := by
  ext p
  simp only [zaf, mem_filter]
  constructor
  · rintro ⟨hp, hn⟩
    refine ⟨hp, (Nat.dvd_div_iff_mul_dvd hb).mpr ?_⟩
    exact (h.dvd_iff (zeG hp hA)).mp
      ((Nat.dvd_div_iff_mul_dvd ha).mp hn)
  · rintro ⟨hp, hm⟩
    refine ⟨hp, (Nat.dvd_div_iff_mul_dvd ha).mpr ?_⟩
    exact (h.dvd_iff (zeG hp hA)).mpr
      ((Nat.dvd_div_iff_mul_dvd hb).mp hm)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zfj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)]
    (hcop : Pairwise (fun i j => (m i).Coprime (m j)))
    (F : (∀ i, ZMod (m i)) → ℝ) :
    (∑ n ∈ range (∏ i, m i), F (fun i => (n : ZMod (m i)))) / (∏ i, (m i : ℝ)) =
      ∑ x, zak (fun i (_ : ZMod (m i)) => 1 / (m i : ℝ)) x * F x := by
  classical
  let : NeZero (∏ i, m i) := ⟨prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (m i))⟩
  let e := ZMod.prodEquivPi m hcop
  have heval (n : ℕ) : e (n : ZMod (∏ i, m i)) = (n : ∀ i, ZMod (m i)) := map_natCast e n
  have hr := zcZ (fun a : ZMod (∏ i, m i) => (F (e a) : ℂ))
  simp only [heval] at hr
  have hr' : (∑ a : ZMod (∏ i, m i), F (e a)) =
      ∑ n ∈ range (∏ i, m i), F (fun i => (n : ZMod (m i))) := by exact_mod_cast hr
  have hs : (∑ a : ZMod (∏ i, m i), F (e a)) = ∑ x, F x :=
    e.toEquiv.sum_comp F
  rw [← hr', hs, sum_div]
  apply sum_congr rfl
  intro x _
  simp only [zak, prod_div_distrib, prod_const_one]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zaC : ContDiffBump (11/8 : ℝ) where
  rIn := 1/8
  rOut := 1/4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
theorem zba (x : ℝ) : 0 ≤ zaC x ∧ zaC x ≤ 1 :=
  ⟨zaC.nonneg, zaC.le_one⟩
theorem zdY {x : ℝ} (hx : x ≤ 1 ∨ 2 ≤ x) : zaC x = 0 := by
  apply zaC.zero_of_le_dist
  change (1/4 : ℝ) ≤ dist x (11/8 : ℝ)
  rw [Real.dist_eq]
  rcases hx with h | h
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith
theorem zeB {x : ℝ} (hx : zaC x ≠ 0) : 1 < x ∧ x < 2 := by
  constructor
  · by_contra h
    exact hx (zdY (Or.inl (le_of_not_gt h)))
  · by_contra h
    exact hx (zdY (Or.inr (le_of_not_gt h)))
noncomputable def zgE (B T a c : ℕ) : ℝ :=
  zaC (Real.log c / B) * zaC ((a : ℝ) / ((T : ℝ)*c))
open Classical in
theorem zeC {B T : ℕ} (hB : 0 < B) (hT : 0 < T)
    (a c : ℕ) (h : (a,c) ∉ zcN B T) :
    zgE B T a c = 0 := by
  by_contra hn
  have hs := mul_ne_zero_iff.mp hn
  obtain ⟨hcl,hcu⟩ := zeB hs.1
  obtain ⟨hal,hau⟩ := zeB hs.2
  have hc : 0 < c := by
    by_contra hc
    have hz : c = 0 := by omega
    subst c
    norm_num at hcl
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hTC0 := mul_pos hT0 hc0
  apply h
  apply (zfP hB).mpr
  have hcl' : (B : ℝ) < Real.log c := by
    have hh := (lt_div_iff₀ hB0).mp hcl
    simpa only [one_mul] using hh
  have hcu' := (div_lt_iff₀ hB0).mp hcu
  have hal' := (lt_div_iff₀ hTC0).mp hal
  have hau' := (div_lt_iff₀ hTC0).mp hau
  refine ⟨?_,?_,?_,?_⟩
  · exact (Real.exp_le_exp.mpr hcl'.le).trans_eq (Real.exp_log hc0)
  · exact (Real.exp_log hc0).symm.trans_le (Real.exp_le_exp.mpr hcu'.le)
  · exact_mod_cast (by simpa only [one_mul] using hal'.le : (T : ℝ)*c ≤ a)
  · have hh : (a : ℝ) < (2*T*c : ℕ) := by push_cast; nlinarith only [hau']
    exact_mod_cast hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman.PublishedInputs
open Filter MeasureTheory
open scoped Topology
noncomputable def zlw (f : ArithmeticFunction ℂ) (X t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
    (1 - (f p * Complex.exp (-((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)).re) /
      (p : ℝ)
end JointDickman.PublishedInputs
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def primeBin (x : ℝ) (J k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc ⌊x ^ ((k : ℝ) / J)⌋₊ ⌊x ^ (((k : ℝ) + 1) / J)⌋₊).filter Nat.Prime
def binCount (E : Finset ℕ) (n : ℕ) : ℕ := ∑ p ∈ E, n.factorization p
section Labels
variable {ι R : Type*} [Fintype ι] [CommMonoidWithZero R]
noncomputable def binLabel (E : ι → Finset ℕ) (z : ι → R) : ArithmeticFunction R :=
  ⟨fun n => if n = 0 then 0 else ∏ i, z i ^ binCount (E i) n, by simp⟩
theorem zhn {n : ℕ} (hn : n ≠ 0) (E : ι → Finset ℕ) (z : ι → R) :
    binLabel E z n = ∏ i, z i ^ binCount (E i) n := by simp [binLabel, hn]
end Labels
section Bounds
variable {ι : Type*} [Fintype ι] (E : ι → Finset ℕ)
theorem zld (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    {n : ℕ} (hn : n ≠ 0) : ‖binLabel E z n‖ = 1 := by
  simp [zhn hn, norm_prod, norm_pow, hz]
theorem zle (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (n : ℕ) :
    ‖binLabel E z n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  exact (zld E z hz hn).le
theorem zfS (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (n : ℕ) : ‖binLabel E z n - μ‖ ≤ 2 := by
  calc
    _ ≤ ‖binLabel E z n‖ + ‖μ‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (zle E z hz n) hμ
    _ = 2 := by norm_num
end Bounds
section Interpolation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end Interpolation
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem zmf {τ ε : ℝ} (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop,
      zat B ^ zaz τ ≤ (B : ℝ) ^ zaz τ ∧
      Real.log (zab B) * zat B ^ zaz τ ≤
        (B : ℝ) ^ (zaz τ + ε) := by
  have hh : 0 ≤ zaz τ := by
    have h := zgA hτ
    have hz : zaz 0 = zdb := by simp [zaz]
    rw [hz] at h
    exact znx.le.trans h
  have hlim : Tendsto (fun B : ℕ => 1000 * (Real.log B / (B : ℝ) ^ ε)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop |>.const_mul 1000
  have hloglarge : ∀ᶠ B : ℕ in atTop, 1 ≤ Real.log (zab B) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp zeF)).eventually_ge_atTop 1
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    hloglarge, eventually_gt_atTop 1] with B hsmall hlog hB
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hR0 := (zcP hB).le
  have hr : zat B = (B : ℝ) / Real.log (zab B) := by
    simp [zat, zab, Nat.cast_pow, Real.log_pow]
  have hRB : zat B ≤ B := by
    rw [hr]
    exact div_le_self hB0.le hlog
  have hpow := Real.rpow_le_rpow hR0 hRB hh
  refine ⟨hpow, ?_⟩
  have hlogsmall : Real.log (zab B) ≤ (B : ℝ) ^ ε := by
    have h := (div_le_one (Real.rpow_pos_of_pos hB0 ε)).mp
      (show (1000 * Real.log B) / (B : ℝ) ^ ε ≤ 1 by simpa only [mul_div_assoc] using hsmall)
    simpa only [zab, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using h
  calc
    _ ≤ (B : ℝ) ^ ε * (B : ℝ) ^ zaz τ :=
      mul_le_mul hlogsmall hpow (Real.rpow_nonneg hR0 _) (by positivity)
    _ = _ := by rw [← Real.rpow_add hB0]; congr 1; ring
theorem zmh {L : ℕ} (hL : 1 ≤ L) {τ ε : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ C : ℝ,
      (∀ S : Finset ℕ, zaw B L τ C S ≤ (B : ℝ) ^ (zaz τ + ε)) ∧
      (∀ n : ℕ, zaq B L τ C n ≤ (B : ℝ) ^ (zaz τ + ε)) := by
  filter_upwards [zmf hτ hε, eventually_gt_atTop 1] with B hcap hB
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  intro C
  constructor
  · intro S
    unfold zaw
    split_ifs with hreg
    · have hbase := zgi hB (hreg.total_lower hL)
      have he : (B : ℝ) ^ zaz τ ≤ (B : ℝ) ^ (zaz τ + ε) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ B)) (by linarith)
      exact hbase.trans (hcap.1.trans he)
    · positivity
  · intro n
    unfold zaq
    split_ifs with hreg
    · by_cases hn : n = 0
      · subst n
        simp [zal, zaJ, zbt]
        positivity
      · calc
          _ ≤ Real.log (zab B) * zaT B (zaf B n) :=
            ziN hn
          _ ≤ Real.log (zab B) * zat B ^ zaz τ :=
            mul_le_mul_of_nonneg_left (zgi hB (hreg.total_lower hL))
              (Real.log_natCast_nonneg _)
          _ ≤ _ := hcap.2
    · positivity
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
noncomputable def zag (B : ℕ) : ℕ := ⌊(B : ℝ) ^ (8/25 : ℝ)⌋₊
theorem zcO : ∀ᶠ B : ℕ in atTop,
    0 < zag B ∧
      (B : ℝ) ^ (8/25 : ℝ) / 2 ≤ zag B ∧
      (zag B : ℝ) ≤ (B : ℝ) ^ (8/25 : ℝ) := by
  have hp := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 8/25)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [hp.eventually_ge_atTop 2] with B hB
  change 2 ≤ (B : ℝ) ^ (8/25 : ℝ) at hB
  have hl := Nat.lt_floor_add_one ((B : ℝ) ^ (8/25 : ℝ))
  have hpos : 0 < zag B := by
    apply Nat.floor_pos.mpr
    linarith
  exact ⟨hpos,by dsimp [zag]; linarith,
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩
theorem zgD : ∀ᶠ B : ℕ in atTop,
    0 < zag B ∧
      (zag B : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) := by
  have hlim := ((isLittleO_rpow_exp_pos_mul_atTop (8/25 : ℝ)
    (by norm_num : (0 : ℝ) < 1/10)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  filter_upwards [zcO,
    hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with B hB he
  refine ⟨hB.1, hB.2.2.trans ?_⟩
  exact (div_le_one (Real.exp_pos _)).mp he
theorem zlp {r : ℝ} (hr : r < 8/25) :
    Tendsto (fun B : ℕ => (B : ℝ)^r / zag B) atTop (nhds 0) := by
  have hp := (zfV hr).comp tendsto_natCast_atTop_atTop
  have hu : ∀ᶠ B : ℕ in atTop,
      (B : ℝ)^r / zag B ≤ 2*((B : ℝ)^r / (B : ℝ)^(8/25 : ℝ)) := by
    filter_upwards [zcO,eventually_gt_atTop 0] with B hB hB0
    have hpow : 0 < (B : ℝ)^(8/25 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hB0) _
    have hT : (0 : ℝ) < zag B := by exact_mod_cast hB.1
    apply (div_le_iff₀ hT).mpr
    have hnon := Real.rpow_nonneg (Nat.cast_nonneg B) r
    calc
      _ = 2*((B : ℝ)^r / (B : ℝ)^(8/25 : ℝ)) * ((B : ℝ)^(8/25 : ℝ)/2) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hB.2.1 (by positivity)
  apply squeeze_zero' (Eventually.of_forall fun B => div_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)) hu
  simpa using hp.const_mul 2
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def zbM (B c : ℕ) : ℝ :=
  zaC (Real.log c / B)
noncomputable def zbh (T a c : ℕ) : ℝ :=
  zaC ((a : ℝ) / ((T : ℝ)*c))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem zjz {a b c j m z : ℤ}
    (hcoeff : a - b = j * c) (hquot : c * z = a * m + 1) :
    c * (z - j * m) = b * m + 1 ∧
      b * z + j = a * (z - j * m) := by
  constructor
  · linear_combination hquot + m * hcoeff
  · linear_combination -z * hcoeff - j * hquot
theorem zjA {a b c j z : ℤ}
    (hcoeff : a - b = j * c) (hcop : IsCoprime a j) :
    (∃ m : ℤ, c * z = a * m + 1) ↔ a ∣ b * z + j := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨z - j * m, (zjz hcoeff hm).2⟩
  · rintro ⟨k, hk⟩
    have hdiv : a ∣ j * (c * z - 1) := by
      refine ⟨z - k, ?_⟩
      linear_combination -z * hcoeff - hk
    obtain ⟨m, hm⟩ := hcop.dvd_of_dvd_mul_left hdiv
    exact ⟨m, by linarith⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zlb {a b c n : ℕ} {j : ℤ}
    (ha : 0 < a) (hc : 0 < c) (hn : 0 < n) (hb : b ∣ n)
    (he : (a : ℤ)-b = j*c) (hcop : a.Coprime j.natAbs)
    (hdiv : (a : ℤ) ∣ (n : ℤ)+j) :
    ∃! m : ℕ, c*(n/b) = a*m+1 := by
  have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hb hn
  have hnb : b*(n/b) = n := Nat.mul_div_cancel' hb
  have hcop' : IsCoprime (a : ℤ) j := by
    have h := hcop.isCoprime
    exact h.of_isCoprime_of_dvd_right Int.dvd_natAbs_self
  have hd' : (a : ℤ) ∣ (b : ℤ)*((n/b : ℕ) : ℤ)+j := by
    have hid : (b : ℤ)*((n/b : ℕ) : ℤ) = n := by exact_mod_cast hnb
    rwa [hid]
  obtain ⟨m,hm⟩ := (zjA he hcop').mpr hd'
  have hnq : 0 < n/b := Nat.div_pos (Nat.le_of_dvd hn hb) hb0
  have hmul : 0 ≤ (a : ℤ)*m := by
    have hcz : (1 : ℤ) ≤ (c : ℤ)*((n/b : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_pos hc hnq
    linarith
  have hm0 : 0 ≤ m := nonneg_of_mul_nonneg_right hmul (by exact_mod_cast ha)
  refine ⟨m.toNat,?_,?_⟩
  · have heq : (c : ℤ)*((n/b : ℕ) : ℤ) = (a : ℤ)*(m.toNat : ℤ)+1 := by
      simpa only [Int.toNat_of_nonneg hm0] using hm
    exact_mod_cast heq
  · intro m' hm'
    apply Nat.eq_of_mul_eq_mul_left ha
    have hmnat : c*(n/b) = a*m.toNat+1 := by
      have heq : (c : ℤ)*((n/b : ℕ) : ℤ) = (a : ℤ)*(m.toNat : ℤ)+1 := by
        simpa only [Int.toNat_of_nonneg hm0] using hm
      exact_mod_cast heq
    omega
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zbb (a b c n : ℕ) : ℕ := (c*(n/b)-1)/a
noncomputable def zjw (a b c N : ℕ) : Finset ℕ :=
  (range N).filter (fun m => a*m < N ∧ b*m < N ∧ c ∣ a*m+1 ∧ c ∣ b*m+1)
noncomputable def zek (a b c N : ℕ) (j : ℤ) : Finset ℕ :=
  (Icc 1 (b*N)).filter (fun n => b ∣ n ∧ (a : ℤ) ∣ (n : ℤ)+j ∧
    a*zbb a b c n < N ∧ b*zbb a b c n < N)
theorem zjv {a b c n m : ℕ} (ha : 0 < a)
    (h : c*(n/b) = a*m+1) : zbb a b c n = m := by
  unfold zbb
  rw [h,Nat.add_sub_cancel,Nat.mul_div_cancel_left m ha]
theorem zjx {a b c N : ℕ} {j : ℤ}
    (ha : 0 < a) (hc : 0 < c) (he : (a : ℤ)-b = j*c)
    (hcop : a.Coprime j.natAbs) {n : ℕ} (hn : n ∈ zek a b c N j) :
    zbb a b c n ∈ zjw a b c N ∧
      b*((a*zbb a b c n+1)/c) = n := by
  classical
  obtain ⟨hnrange,hbn,hd,ham,hbm⟩ := mem_filter.mp hn
  have hn0 : 0 < n := (mem_Icc.mp hnrange).1
  obtain ⟨m,hm,_⟩ := zlb ha hc hn0 hbn he hcop hd
  have hinv : zbb a b c n = m := zjv ha hm
  have hca : c ∣ a*m+1 := by rw [← hm]; exact dvd_mul_right c (n/b)
  have hcb : c ∣ b*m+1 := by
    have hdiff : (c : ℤ) ∣ (a : ℤ)-b := ⟨j,by simpa only [mul_comm] using he⟩
    have hx : (c : ℤ) ∣ (a : ℤ)*m+1 := by exact_mod_cast hca
    have hy := dvd_sub hx (dvd_mul_of_dvd_left hdiff (m : ℤ))
    have hz : (a : ℤ)*m+1-((a : ℤ)-b)*m = (b : ℤ)*m+1 := by ring
    rw [hz] at hy
    exact_mod_cast hy
  have hmN : m < N := by
    rw [hinv] at ham
    exact (Nat.le_mul_of_pos_left m ha).trans_lt ham
  rw [hinv]
  refine ⟨mem_filter.mpr ⟨mem_range.mpr hmN,?_,?_,?_,?_⟩,?_⟩
  · simpa only [hinv] using ham
  · simpa only [hinv] using hbm
  · simpa only [hinv] using hca
  · simpa only [hinv] using hcb
  · rw [← hm,Nat.mul_div_cancel_left _ hc]
    exact Nat.mul_div_cancel' hbn
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zdc (B L : ℕ) (τ C : ℝ)
    (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (a b c : ℕ) (j : ℤ) (n : ℕ) : ℝ :=
  (u c * zaq B L τ C c *
    zbT B L τ C (zbb a b c n)) *
  (zaq B L τ C a * zbT B L τ C (n/b) * v a c) *
  (zaq B L τ C b *
    zbT B L τ C (((n : ℤ)+j).toNat/a) * v b c)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zaL.total_upper {B L : ℕ} {τ C : ℝ} {S : Finset ℕ}
    (h : zaL B L τ C S) (hL : 1 ≤ L) :
    (S.card : ℝ) ≤ (1/2+τ)*zca B := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  simpa only [div_self hL0,zdQ,lt_self_iff_false,ite_false] using
    (h.1 L (mem_Icc.mpr ⟨hL,le_rfl⟩)).2
theorem zmg {B L : ℕ} {τ C : ℝ} {S R : Finset ℕ}
    (hS : zaL B L τ C S) (hR : zaL B L τ C R) (hL : 1 ≤ L) :
    ((S ∪ R).card : ℝ) ≤ (1+2*τ)*zca B := by
  have hcard : ((S ∪ R).card : ℝ) ≤ (S.card : ℝ)+(R.card : ℝ) := by
    exact_mod_cast card_union_le S R
  have hs := hS.total_upper hL
  have hr := hR.total_upper hL
  nlinarith only [hcard,hs,hr]
theorem zme {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ zaK) :
    ∀ᶠ B : ℕ in atTop, ∀ C : ℝ, ∀ S R : Finset ℕ,
      zaL B L τ C S → zaL B L τ C R →
        2^(S ∪ R).card ≤ B := by
  have hlog2 := Real.log_two_lt_d9
  have hlog20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc0 : 0 ≤ (1+2*τ)*Real.log 2 := mul_nonneg (by linarith) hlog20
  have hc1 : (1+2*τ)*Real.log 2 ≤ 1 := by
    have ht : τ ≤ 1/1000 := hτsmall
    have hm := mul_le_mul_of_nonneg_right ht hlog20
    nlinarith
  filter_upwards [zeH.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_gt_atTop 1] with B hR hlog hB
  intro C S R hS hSR
  change 1 ≤ Real.log (B : ℝ) at hlog
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB.le
  have hRB : zat B ≤ (B : ℝ) := by
    unfold zat
    apply div_le_self hB0.le
    linarith only [hlog]
  have hcount := zmg hS hSR hL
  have hp : (2 : ℝ)^(S ∪ R).card ≤ (B : ℝ) := by
    calc
      _ = Real.exp (Real.log 2*((S ∪ R).card : ℝ)) := by
        rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num)]
      _ ≤ Real.exp (Real.log 2*((1+2*τ)*zca B)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcount hlog20)
      _ = (zat B)^((1+2*τ)*Real.log 2) := by
        rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hR)]
        unfold zca
        congr 1
        ring
      _ ≤ (B : ℝ)^((1+2*τ)*Real.log 2) :=
        Real.rpow_le_rpow (by linarith only [hR]) hRB hc0
      _ ≤ (B : ℝ)^((1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hB1 hc1
      _ = _ := Real.rpow_one _
  exact_mod_cast hp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zdl (D A E : Finset ℕ) : ℤ :=
  (((∏ p ∈ A, p : ℕ) : ℤ)-(∏ p ∈ E, p : ℕ))/(∏ p ∈ D, p : ℕ)
abbrev zgB (T : ℕ) (D A E : Finset ℕ) : Prop :=
  A ≠ E ∧ zdl D A E ≠ 0 ∧ (zdl D A E).natAbs < T ∧
    ((∏ p ∈ A, p : ℕ) : ℤ)-(∏ p ∈ E, p : ℕ) = zdl D A E*(∏ p ∈ D, p : ℕ) ∧
    (∏ p ∈ A, p).Coprime (zdl D A E).natAbs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
abbrev zbK := Finset ℕ × (Finset ℕ × Finset ℕ)
open Classical in
noncomputable def zbZ (B T : ℕ) : Finset zbK :=
  ((zaa B).powerset ×ˢ
    ((zaa B).powerset ×ˢ (zaa B).powerset)).filter
      (fun i => zgB T i.1 i.2.1 i.2.2)
noncomputable def zaW (B N : ℕ) : ℕ :=
  (∏ p ∈ zaa B, p)*N
noncomputable def zch (i : zbK) : ℤ :=
  zdl i.1 i.2.1 i.2.2
noncomputable def zdq (N : ℕ) (i : zbK) : Finset ℕ :=
  zek (∏ p ∈ i.2.1, p) (∏ p ∈ i.2.2, p) (∏ p ∈ i.1, p) N (zch i)
noncomputable def zcv (B L : ℕ) (τ C : ℝ) (T : ℕ)
    (i : zbK) (n : ℕ) : ℝ :=
  zdc B L τ C (zbM B) (zbh T)
    (∏ p ∈ i.2.1, p) (∏ p ∈ i.2.2, p) (∏ p ∈ i.1, p) (zch i) n
open Classical in
noncomputable def zbg (B L : ℕ) (τ C : ℝ) (T N : ℕ)
    (j : ℤ) (n : ℕ) : ℝ :=
  ∑ i ∈ zbZ B T,
    if zch i = j ∧ n ∈ zdq N i then zcv B L τ C T i n else 0
theorem zkt {B T N : ℕ} {i : zbK}
    (hi : i ∈ zbZ B T) :
    zdq N i ⊆ Icc 1 (zaW B N) := by
  classical
  intro n hn
  have hE := mem_powerset.mp (mem_product.mp (mem_product.mp (mem_filter.mp hi).1).2).2
  have hb : (∏ p ∈ i.2.2, p) ∣ ∏ p ∈ zaa B, p :=
    prod_dvd_prod_of_subset _ _ id hE
  have hp : 0 < ∏ p ∈ zaa B, p :=
    prod_pos (fun p hp => (zbm B p hp).pos)
  have hb_le := Nat.le_of_dvd hp hb
  have hn' := mem_Icc.mp (mem_filter.mp hn).1
  exact mem_Icc.mpr ⟨hn'.1,hn'.2.trans (Nat.mul_le_mul_right N hb_le)⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zgM (B L : ℕ) (τ C : ℝ)
    (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (hu : ∀ c, 0 ≤ u c)
    (hv : ∀ a c, 0 ≤ v a c) (a b c : ℕ) (j : ℤ) (n : ℕ) :
    0 ≤ zdc B L τ C u v a b c j n := by
  have hA (d l : ℕ) : 0 ≤ zaq B L τ C d *
      zbT B L τ C l * v d c :=
    mul_nonneg (mul_nonneg (zbQ B L τ C d)
      (zbR B L τ C _)) (hv d c)
  have hC : 0 ≤ u c * zaq B L τ C c *
      zbT B L τ C (zbb a b c n) :=
    mul_nonneg (mul_nonneg (hu c) (zbQ B L τ C c))
      (zbR B L τ C _)
  exact mul_nonneg (mul_nonneg hC (hA a (n/b))) (hA b (((n : ℤ)+j).toNat/a))
theorem zlU (B L : ℕ) (τ C : ℝ)
    (T N : ℕ) (j : ℤ) (n : ℕ) : 0 ≤ zbg B L τ C T N j n := by
  classical
  apply sum_nonneg
  intro i _
  split_ifs
  · exact zgM B L τ C (zbM B)
      (zbh T) (fun _ => (zba _).1)
      (fun _ _ => (zba _).1) _ _ _ _ _
  · rfl
theorem zlT (B L : ℕ) (τ C : ℝ)
    (T N : ℕ) (j : ℤ) (n : ℕ) (hj : T ≤ j.natAbs) :
    zbg B L τ C T N j n = 0 := by
  classical
  apply sum_eq_zero
  intro i hi
  have hlt := (mem_filter.mp hi).2.2.2.1
  have hn : ¬ (zch i = j ∧ n ∈ zdq N i) := by
    intro h
    change (zch i).natAbs < T at hlt
    rw [h.1] at hlt
    omega
  exact if_neg hn
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem zgn {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ zaK) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (a b c : ℕ) (S₀ S₁ S₂ : Finset ℕ),
      (zaq B L τ C a * zaw B L τ C S₀ *
        (zaq B L τ C b * zaw B L τ C S₁) *
        (zaq B L τ C c * zaw B L τ C S₂))/(B : ℝ) ≤
          (B : ℝ)^(-(7/100 : ℝ)) := by
  let ε := (1-6*zaz τ-(7/100 : ℝ))/12
  have hm := (zny hτsmall).2.1
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hexp : 6*(zaz τ+ε)-1 ≤ -(7/100 : ℝ) := by dsimp [ε]; linarith
  filter_upwards [zmh hL hτ hε,eventually_gt_atTop 1] with B hcap hB
  intro C a b c S₀ S₁ S₂
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB.le
  let Q := (B : ℝ)^(zaz τ+ε)
  have hQ : 0 ≤ Q := Real.rpow_nonneg (Nat.cast_nonneg B) _
  have hpair (n : ℕ) (S : Finset ℕ) :
      zaq B L τ C n * zaw B L τ C S ≤ Q*Q :=
    mul_le_mul ((hcap C).2 n) ((hcap C).1 S)
      (zbR B L τ C S) hQ
  have hprod : zaq B L τ C a * zaw B L τ C S₀ *
      (zaq B L τ C b * zaw B L τ C S₁) *
      (zaq B L τ C c * zaw B L τ C S₂) ≤ Q^6 := by
    have h := mul_le_mul (mul_le_mul (hpair a S₀) (hpair b S₁)
      (mul_nonneg (zbQ B L τ C b)
        (zbR B L τ C S₁)) (mul_nonneg hQ hQ)) (hpair c S₂)
      (mul_nonneg (zbQ B L τ C c)
        (zbR B L τ C S₂)) (by positivity)
    convert! h using 1; ring
  calc
    _ ≤ Q^6/(B : ℝ) := div_le_div_of_nonneg_right hprod hBpos.le
    _ = (B : ℝ)^(6*(zaz τ+ε)-1) := by
      dsimp [Q]
      rw [Real.rpow_sub hBpos,Real.rpow_one,
        show 6*(zaz τ+ε) = (zaz τ+ε)*(6 : ℝ) by ring,
        Real.rpow_mul hBpos.le]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hB1 hexp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
noncomputable def zao (B L : ℕ) (τ C : ℝ) (S : Finset ℕ) : Finset (Finset ℕ) :=
  S.powerset.filter (fun A => zaL B L τ C A ∧ zaL B L τ C (S \ A))
theorem zcw {B L : ℕ} {τ C : ℝ} {S A : Finset ℕ} :
    A ∈ zao B L τ C S ↔
      A ⊆ S ∧ zaL B L τ C A ∧ zaL B L τ C (S \ A) := by
  classical
  simp [zao]
theorem zjM {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ zaK) :
    ∀ᶠ B : ℕ in atTop, ∀ C : ℝ, ∀ S : Finset ℕ,
      (zao B L τ C S).card ≤ B := by
  classical
  filter_upwards [zme hL hτ hτsmall] with B hB
  intro C S
  by_cases hn : (zao B L τ C S).Nonempty
  · obtain ⟨A,hA⟩ := hn
    obtain ⟨hAS,hreg,hrem⟩ := zcw.mp hA
    have hcount := hB C A (S \ A) hreg hrem
    have he : A ∪ (S \ A) = S := union_sdiff_of_subset hAS
    rw [he] at hcount
    exact (card_le_card (filter_subset _ _)).trans (by simpa only [card_powerset] using hcount)
  · simp only [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le B
abbrev zad (M : ℕ) := (Fin M × Fin M) × (Finset ℕ × Finset ℕ)
noncomputable def zau {M : ℕ} (e : zad M) : ℕ := ∏ p ∈ e.2.1, p
noncomputable def zbf {M : ℕ} (e : zad M) : ℕ := ∏ p ∈ e.2.2, p
def zct {M : ℕ} (e : zad M) : ℕ := e.1.2.val-e.1.1.val
noncomputable def zam {M : ℕ} (e : zad M) : ℕ :=
  (zbf e-zau e)/zct e
open Classical in
noncomputable def zdd (B L M : ℕ) (τ C : ℝ) (S : Fin M → Finset ℕ) :
    Finset (zad M) :=
  (univ : Finset (Fin M × Fin M)).biUnion (fun ik =>
    ((zao B L τ C (S ik.1)).product (zao B L τ C (S ik.2))).image
      (fun ab => (ik,ab)))
def zcn {M : ℕ} (B L T H : ℕ) (τ C : ℝ)
    (e : zad M) : Prop :=
  e.1.1 < e.1.2 ∧ H < zct e ∧ zct e < T ∧
  0 < zam e ∧
  zbf e = zau e+zct e*zam e ∧
  (zau e).Coprime (zbf e) ∧
  (zau e).Coprime (zam e) ∧
  (zbf e).Coprime (zam e) ∧
  zam e = ∏ p ∈ zaf B (zam e), p ∧
  zaL B L τ C (zaf B (zam e)) ∧
  (B : ℝ) ≤ Real.log (zam e) ∧
  Real.log (zam e) ≤ 2*B ∧
  T*zam e ≤ zau e ∧ zau e ≤ 2*T*zam e ∧
  T*zam e ≤ zbf e ∧ zbf e ≤ 2*T*zam e
open Classical in
noncomputable def zav (B L T H M : ℕ) (τ C : ℝ) (S : Fin M → Finset ℕ) :
    Finset (zad M) :=
  (zdd B L M τ C S).filter (zcn B L T H τ C)
theorem zho {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ zaK) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (M : ℕ) (S : Fin M → Finset ℕ),
      (zdd B L M τ C S).card ≤ M^2*B^2 := by
  classical
  filter_upwards [zjM hL hτ hτsmall] with B hB
  intro C M S
  unfold zdd
  calc
    _ ≤ ∑ ik : Fin M × Fin M,
        (((zao B L τ C (S ik.1)).product
          (zao B L τ C (S ik.2))).image (fun ab => (ik,ab))).card := card_biUnion_le
    _ ≤ ∑ _ik : Fin M × Fin M, B*B := by
      apply sum_le_sum
      intro ik _
      exact card_image_le.trans (by
        rw [Finset.product_eq_sprod,Finset.card_product]
        exact Nat.mul_le_mul (hB C (S ik.1)) (hB C (S ik.2)))
    _ = _ := by simp [pow_two,mul_assoc]
theorem zhp {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ zaK) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ) (S : Fin M → Finset ℕ),
      (zav B L T H M τ C S).card ≤ M^2*B^2 := by
  classical
  filter_upwards [zho hL hτ hτsmall] with B hB
  intro C T H M S
  exact (card_le_card (filter_subset _ _)).trans (hB C M S)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem zla {B L M : ℕ} {τ C : ℝ} {S : Fin M → Finset ℕ}
    {e : zad M} :
    e ∈ zdd B L M τ C S ↔
      e.2.1 ∈ zao B L τ C (S e.1.1) ∧
      e.2.2 ∈ zao B L τ C (S e.1.2) := by
  unfold zdd
  constructor
  · intro h
    obtain ⟨ik,_,h⟩ := mem_biUnion.mp h
    obtain ⟨ab,hab,he⟩ := mem_image.mp h
    subst e
    simpa only [Finset.product_eq_sprod,mem_product] using hab
  · rintro ⟨hlo,hhi⟩
    apply mem_biUnion.mpr
    refine ⟨e.1,mem_univ _,mem_image.mpr ⟨e.2,?_,by cases e; rfl⟩⟩
    simpa only [Finset.product_eq_sprod,mem_product] using And.intro hlo hhi
open Classical in
theorem zcW {B L T H M : ℕ} {τ C : ℝ} {S : Fin M → Finset ℕ}
    {e : zad M} :
    e ∈ zav B L T H M τ C S ↔
      (e.2.1 ∈ zao B L τ C (S e.1.1) ∧
        e.2.2 ∈ zao B L τ C (S e.1.2)) ∧
      zcn B L T H τ C e := by
  simp only [zav,mem_filter,zla]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem zkH {p : ℕ} (hp : p.Prime) {d : ℝ}
    (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    ((1 - d / p)⁻¹) ^ 2 ≤ 1 + 24 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hx : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  have hs0 : 0 < 1 - d / (p : ℝ) := by
    have : d / (p : ℝ) ≤ 1 / 2 := (div_le_iff₀ hp0).mpr (by linarith)
    linarith
  have hs1 : 1 - d / (p : ℝ) ≤ 1 := sub_le_self _ (div_nonneg hd hp0.le)
  have hcube : 1 ≤ (1 - d / (p : ℝ)) ^ 3 * (1 + 24 / (p : ℝ)) := by
    simpa only [div_eq_mul_inv, one_mul] using
      zlg (by positivity : (0 : ℝ) ≤ 1 / p) hx hd hd1
  have hsquare : (1 - d / (p : ℝ)) ^ 3 ≤ (1 - d / (p : ℝ)) ^ 2 := by
    exact pow_le_pow_of_le_one hs0.le hs1 (by norm_num)
  have hsq : 1 ≤ (1 - d / (p : ℝ)) ^ 2 * (1 + 24 / (p : ℝ)) :=
    hcube.trans (mul_le_mul_of_nonneg_right hsquare (by positivity))
  rw [inv_pow]
  exact (inv_le_iff_one_le_mul₀ (sq_pos_of_pos hs0)).mpr (by simpa only [mul_comm] using hsq)
open Classical in
theorem zjs (P : Finset ℕ) (a b : ℕ → Prop) (f : ℕ → ℝ)
    (hf : ∀ p ∈ P, 0 < f p ∧ f p ≤ 1) :
    (∏ p ∈ P.filter (fun p => ¬a p ∧ ¬b p), f p) ^ 2 ≤
      (∏ p ∈ P, f p) ^ 2 * (∏ p ∈ P.filter a, (f p)⁻¹) ^ 2 *
        (∏ p ∈ P.filter b, (f p)⁻¹) ^ 2 := by
  rw [← prod_pow, prod_filter]
  have hlocal (p : ℕ) (hp : p ∈ P) :
      (if ¬a p ∧ ¬b p then f p ^ 2 else 1) ≤
        f p ^ 2 * (if a p then (f p)⁻¹ ^ 2 else 1) * (if b p then (f p)⁻¹ ^ 2 else 1) := by
    have heq : f p ^ 2 * (f p)⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (hf p hp).1.ne', one_pow]
    have hinv : 1 ≤ (f p)⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ (hf p hp).1).mpr (hf p hp).2)
    by_cases ha : a p <;> by_cases hb : b p <;>
      simp only [ha, hb, not_true_eq_false, not_false_eq_true, and_self, and_false,
        false_and, ite_true, ite_false, mul_one, heq, one_mul] <;>
      first | exact hinv | exact le_rfl
  calc
    _ ≤ ∏ p ∈ P, f p ^ 2 * (if a p then (f p)⁻¹ ^ 2 else 1) *
        (if b p then (f p)⁻¹ ^ 2 else 1) := by
      apply Finset.prod_le_prod
      · intro p _
        split_ifs <;> positivity
      · exact hlocal
    _ = _ := by
      simp only [prod_mul_distrib, ← prod_pow, ← prod_filter]
open Classical in
theorem zjt (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (d : ℕ → ℝ) (hd : ∀ p ∈ P, 0 ≤ d p ∧ d p ≤ 1) {j : ℕ} (hj : j ≠ 0) :
    (∏ p ∈ P.filter (fun p => p ∣ j), (1 - d p / p)⁻¹) ^ 2 ≤ zae 24 j := by
  rw [← prod_pow]
  calc
    _ ≤ ∏ p ∈ P.filter (fun p => p ∣ j), (1 + 24 / (p : ℝ)) := by
      apply Finset.prod_le_prod (fun _ _ => sq_nonneg _)
      intro p hp
      exact zkH (hP p (mem_filter.mp hp).1)
        (hd p (mem_filter.mp hp).1).1 (hd p (mem_filter.mp hp).1).2
    _ ≤ _ := by
      apply prod_le_prod_of_subset_of_one_le
      · intro p hp
        exact (hP p (mem_filter.mp hp).1).mem_primeFactors (mem_filter.mp hp).2 hj
      · intros; positivity
      · intro p _ _
        exact le_add_of_nonneg_right (by positivity)
theorem zkP (κ : ℝ) :
    ∀ᶠ B : ℕ in atTop, ∀ (b : ℕ) (S : Finset ℕ), b ≠ 0 →
      (b : ℝ) ≤ Real.exp (κ * B) → S ⊆ b.primeFactors →
      (∀ p ∈ S, zab B ≤ p) →
      (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) ^ 2 ≤ Real.exp 1 := by
  have hlim : Tendsto (fun B : ℕ => (4 * κ / Real.log 2) *
      ((B : ℝ) / (zab B : ℝ))) atTop (𝓝 0) := by
    have h := ((zfU (k := 1) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (4 * κ / Real.log 2)
    simpa only [Function.comp_def, zab, Nat.cast_pow, pow_one, mul_zero] using h
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop 1] with B hsmall hB
  intro b S hb hbsize hS hcut
  have hP0 : (0 : ℝ) < zab B := by exact_mod_cast pow_pos (Nat.zero_lt_of_lt hB) 1000
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
  have hprod : (∏ p ∈ S, p) ∣ b :=
    (prod_dvd_prod_of_subset _ _ id hS).trans (Nat.prod_primeFactors_dvd b)
  have hcard : (S.card : ℝ) * Real.log 2 ≤ κ * B := by
    refine (zgk S hprime).trans ?_
    have hle : (∏ p ∈ S, p : ℕ) ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hprod
    have hp0 : (0 : ℝ) < (∏ p ∈ S, p : ℕ) := by exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
    have hle' : (∏ p ∈ S, p : ℕ) ≤ (b : ℝ) := by exact_mod_cast hle
    have hbpos : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
    exact (Real.log_le_log hp0 hle').trans
      (by simpa only [Real.log_exp] using Real.log_le_log hbpos hbsize)
  have hinv := zfC hP0 (by norm_num : (0 : ℝ) ≤ 1)
    le_rfl S hprime (fun p hp => by exact_mod_cast hcut p hp)
  have hs0 : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := by
    apply prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
    have hinvp : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    exact inv_nonneg.mpr (by linarith)
  calc
    _ ≤ (Real.exp (2 * (S.card : ℝ) / zab B)) ^ 2 := pow_le_pow_left₀ hs0 hinv 2
    _ = Real.exp (4 * (S.card : ℝ) / zab B) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hcard' := (le_div_iff₀ hlog2).mpr hcard
      have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard' (by norm_num : (0 : ℝ) ≤ 4)) hP0.le
      apply h.trans
      calc
        _ = (4 * κ / Real.log 2) * ((B : ℝ) / (zab B : ℝ)) := by ring
        _ ≤ 1 := hsmall
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zcz {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {p : ℕ} (root : ι → ZMod p) (r : ZMod p) : Finset ι :=
  I.filter (fun i => root i = r)
theorem zmu {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {p : ℕ} (root : ι → ZMod p) (hinj : Set.InjOn root I)
    {i : ι} (hi : i ∈ I) : zcz I root (root i) = {i} := by
  classical
  ext j
  simp only [zcz, mem_filter, mem_singleton]
  constructor
  · rintro ⟨hj,he⟩
    exact hinj hj hi he
  · rintro rfl
    exact ⟨hi,rfl⟩
theorem zmv {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {p : ℕ} (root : ι → ZMod p) (hinj : Set.InjOn root I)
    (F : Finset ι → ℝ) (r : ZMod p) :
    F (zcz I root r) = F ∅+
      ∑ i ∈ I, if root i = r then F {i}-F ∅ else 0 := by
  classical
  by_cases h : ∃ i ∈ I, root i = r
  · obtain ⟨i,hi,rfl⟩ := h
    rw [zmu I root hinj hi]
    have he (j : ι) (hj : j ∈ I) :
        (if root j = root i then F {j}-F ∅ else 0) =
          if j = i then F {j}-F ∅ else 0 := by
      have hh : root j = root i ↔ j = i := ⟨hinj hj hi, fun h => congrArg root h⟩
      simp only [hh]
    rw [sum_congr rfl he]
    simp [hi]
  · have hh (i : ι) (hi : i ∈ I) : root i ≠ r := fun he => h ⟨i,hi,he⟩
    have hzero : zcz I root r = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact hh
    rw [hzero]
    have hs : (∑ i ∈ I, if root i = r then F {i}-F ∅ else 0) = 0 :=
      sum_eq_zero (fun i hi => if_neg (hh i hi))
    rw [hs,add_zero]
theorem ziA {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (q : ι → ℝ) (F : Finset ι → ℝ) :
    (∑ S ∈ I.powerset, zaD I q S * F S) =
      (1-∑ i ∈ I, q i)*F ∅+∑ i ∈ I, q i*F {i} := by
  classical
  unfold zaD
  simp only [add_mul, sum_add_distrib, sum_mul, ite_mul, zero_mul]
  congr 1
  · simp
  · rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    simp [mem_powerset, singleton_subset_iff, hi]
theorem zmy {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {p : ℕ} [NeZero p] (root : ι → ZMod p)
    (hinj : Set.InjOn root I) (F : Finset ι → ℝ) :
    (∑ r : ZMod p, F (zcz I root r))/(p : ℝ) =
      ∑ S ∈ I.powerset, zaD I (fun _ => 1/(p : ℝ)) S * F S := by
  classical
  simp_rw [zmv I root hinj F]
  rw [sum_add_distrib, sum_comm, ziA]
  have he (i : ι) : (∑ r : ZMod p, if root i = r then F {i}-F ∅ else 0) =
      F {i}-F ∅ := by simp [eq_comm]
  simp_rw [he]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, sum_sub_distrib,
    ← mul_sum]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  field_simp
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zet {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {p : ℕ} (root : ι → ZMod p) (r : ZMod p) : I.powerset :=
  ⟨zcz I root r, mem_powerset.mpr (filter_subset _ _)⟩
theorem zmx {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {p : ℕ} [NeZero p] (root : ι → ZMod p)
    (hinj : Set.InjOn root I) :
    zcf (fun (_ : ZMod p) => 1/(p : ℝ)) (zet I root) =
      fun S => zaD I (fun _ => 1/(p : ℝ)) S.val := by
  classical
  funext S
  have h := zmy I root hinj
    (fun R => if R = S.val then (1 : ℝ) else 0)
  have hr : (∑ R ∈ I.powerset, zaD I (fun _ => 1/(p : ℝ)) R *
      (if R = S.val then (1 : ℝ) else 0)) =
      zaD I (fun _ => 1/(p : ℝ)) S.val := by
    simp only [mul_ite, mul_one, mul_zero]
    exact sum_ite_eq' I.powerset S.val _ |>.trans (if_pos S.property)
  rw [hr] at h
  simpa only [zcf, zet, Subtype.ext_iff, sum_div,
    ite_div, zero_div] using h
noncomputable def zde (M p : ℕ) (i : Fin M) : ZMod p :=
  -((i.val+1 : ℕ) : ZMod p)
theorem zhw (M p : ℕ) (hp : M < p) :
    Function.Injective (zde M p) := by
  intro i k hik
  have hcast : ((i.val+1 : ℕ) : ZMod p) = ((k.val+1 : ℕ) : ZMod p) :=
    neg_injective hik
  have hv := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  apply Fin.ext
  omega
noncomputable def zbV (M p : ℕ) (r : ZMod p) : (univ : Finset (Fin M)).powerset :=
  zet univ (zde M p) r
theorem zhv (M p n : ℕ) (i : Fin M) :
    i ∈ (zbV M p (n : ZMod p)).val ↔ p ∣ n+(i.val+1) := by
  change (i ∈ zcz univ (zde M p) (n : ZMod p)) ↔ _
  unfold zcz
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, zde]
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_one]
  constructor
  · intro h
    rw [← h]
    ring
  · intro h
    exact (eq_neg_of_add_eq_zero_left h).symm
theorem zeM (M p : ℕ) [NeZero p] (hp : M < p) :
    zcf (fun (_ : ZMod p) => 1/(p : ℝ)) (zbV M p) =
      fun S => zaD univ (fun _ : Fin M => 1/(p : ℝ)) S.val :=
  zmx univ (zde M p)
    (fun _ _ _ _ h => zhw M p hp h)
end JointDickman
end OAI

namespace OAI
open scoped BigOperators ComplexConjugate
namespace JointDickman
def cutSign (b : Bool) : ℝ := if b then 1 else -1
theorem zgC (b : Bool) : |cutSign b| = 1 := by
  cases b <;> norm_num [cutSign]
theorem zfL {ι : Type*} [Fintype ι] (a : ι → ℝ) (C : ℝ)
    (hsign : ∀ s : ι → Bool, |∑ i, a i * cutSign (s i)| ≤ C)
    (f : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) : |∑ i, a i * f i| ≤ C := by
  classical
  let s : ι → Bool := fun i => decide (0 ≤ a i)
  have heq : (∑ i, a i * cutSign (s i)) = ∑ i, |a i| := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ a i
    · simp [s, cutSign, hi, abs_of_nonneg hi]
    · simp [s, cutSign, hi, abs_of_neg (lt_of_not_ge hi)]
  have hsum : (∑ i, |a i|) ≤ C := by
    have h := hsign s
    rw [heq, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h
    exact h
  calc
    |∑ i, a i * f i| ≤ ∑ i, |a i * f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |a i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)).trans_eq (mul_one _)
    _ ≤ C := hsum
noncomputable def zas {ι : Type*} [Fintype ι]
    (K : ι → ι → ℝ) (f g : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, K i j * f i * g j
noncomputable def zan {ι : Type*} [Fintype ι]
    (K : ι → ι → ℝ) (z : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, (K i j : ℂ) * conj (z i) * z j
theorem zlX {ι : Type*} [Fintype ι]
    (K : ι → ι → ℝ) (C : ℝ)
    (hcut : ∀ s t : ι → Bool,
      |zas K (fun i => cutSign (s i)) (fun j => cutSign (t j))| ≤ C)
    (f g : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |zas K f g| ≤ C := by
  have hrow (u v : ι → ℝ) :
      zas K u v = ∑ i, (∑ j, K i j * v j) * u i := by
    simp only [zas, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hcol (u v : ι → ℝ) :
      zas K u v = ∑ j, (∑ i, K i j * u i) * v j := by
    simp only [zas, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hs (s : ι → Bool) : |zas K (fun i => cutSign (s i)) g| ≤ C := by
    rw [hcol]
    apply zfL _ C _ g hg
    intro t
    rw [← hcol]
    exact hcut s t
  rw [hrow]
  apply zfL _ C _ f hf
  intro s
  rw [← hrow]
  exact hs s
theorem zlY {ι : Type*} [Fintype ι]
    (K : ι → ι → ℝ) (f g : ι → ℝ) :
    zas K f g =
      4 * zas K (fun i => f i / 2) (fun i => g i / 2) := by
  simp only [zas, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem zdS {ι : Type*} [Fintype ι]
    (K : ι → ι → ℝ) (C : ℝ)
    (hcut : ∀ f g : ι → ℝ, (∀ i, |f i| ≤ 1) → (∀ i, |g i| ≤ 1) →
      |zas K f g| ≤ C)
    (f g : ι → ℝ) (hf : ∀ i, |f i| ≤ 2) (hg : ∀ i, |g i| ≤ 2) :
    |zas K f g| ≤ 4 * C := by
  rw [zlY, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply hcut
  · intro i
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hf i]
  · intro i
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hg i]
theorem ziY {ι : Type*} [Fintype ι]
    (K : ι → ι → ℝ) (z : ι → ℂ) :
    (zan K z).re =
      zas K (fun i => (z i).re) (fun i => (z i).re) +
      zas K (fun i => (z i).im) (fun i => (z i).im) := by
  simp [zan, zas, Complex.mul_re, Complex.mul_im,
    Finset.sum_add_distrib]
theorem ziW {ι : Type*} [Fintype ι]
    (K : ι → ι → ℝ) (z : ι → ℂ) :
    (zan K z).im =
      zas K (fun i => (z i).re) (fun i => (z i).im) -
      zas K (fun i => (z i).im) (fun i => (z i).re) := by
  simp [zan, zas, Complex.mul_re, Complex.mul_im,
    Finset.sum_add_distrib, sub_eq_add_neg]
theorem ziX {ι : Type*} [Fintype ι]
    (K : ι → ι → ℝ) (C : ℝ)
    (hcut : ∀ f g : ι → ℝ, (∀ i, |f i| ≤ 1) → (∀ i, |g i| ≤ 1) →
      |zas K f g| ≤ C)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 2) :
    ‖zan K z‖ ≤ 16 * C := by
  have hre (i : ι) : |(z i).re| ≤ 2 := (Complex.abs_re_le_norm _).trans (hz i)
  have him (i : ι) : |(z i).im| ≤ 2 := (Complex.abs_im_le_norm _).trans (hz i)
  have hrr := zdS K C hcut _ _ hre hre
  have hii := zdS K C hcut _ _ him him
  have hri := zdS K C hcut _ _ hre him
  have hir := zdS K C hcut _ _ him hre
  calc
    ‖zan K z‖ ≤ |(zan K z).re| + |(zan K z).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 16 * C := by
      rw [ziY, ziW]
      have ha := abs_add_le
        (zas K (fun i => (z i).re) (fun i => (z i).re))
        (zas K (fun i => (z i).im) (fun i => (z i).im))
      have hb := abs_sub
        (zas K (fun i => (z i).re) (fun i => (z i).im))
        (zas K (fun i => (z i).im) (fun i => (z i).re))
      linarith
end JointDickman
end OAI

namespace OAI
open Finset
open scoped BigOperators
namespace JointDickman
section Extension
variable {ι A : Type*} [Fintype ι] [DecidableEq A]
end Extension
section FiniteProbability
variable {Ω : Type*} [Fintype Ω]
noncomputable def zai (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ x, w x * f x
noncomputable def zjX (w : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  by classical exact ∑ x, if E x then w x else 0
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
end FiniteProbability
namespace PublishedInputs
noncomputable def zaM {ι A : Type*} [Fintype ι]
    (p : ι → A → ℝ) (x : ι → A) : ℝ := ∏ i, p i (x i)
def znF (ι A : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] : Prop :=
  ∀ (p : ι → A → ℝ), (∀ i a, 0 ≤ p i a) → (∀ i, ∑ a, p i a = 1) →
    ∀ (f : (ι → A) → ℝ) (c : ℝ), 0 ≤ c →
      (∀ x y, |f x - f y| ≤ c * hammingDist x y) →
      ∀ a : ℝ, 0 < a →
        zjX (zaM p)
          (fun x => a < f x - zai (zaM p) f) ≤
          Real.exp (-2 * a ^ 2 / ((Fintype.card ι : ℝ) * c ^ 2))
end PublishedInputs
section TailBound
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
end TailBound
section SparseKernel
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : Type*} [DecidableEq A]
end SparseKernel
end JointDickman
end OAI

namespace OAI
open Finset
open scoped BigOperators
open JointDickman.PublishedInputs
namespace JointDickman
section Expectation
variable {Ω : Type*} [Fintype Ω]
theorem zfn (w : Ω → ℝ) (hw : (∑ x, w x) = 1) (c : ℝ) :
    zai w (fun _ => c) = c := by
  rw [zai, ← sum_mul, hw, one_mul]
theorem zem {J : Type*} [Fintype J] (w : Ω → ℝ) (f : J → Ω → ℝ) :
    zai w (fun x => ∑ j, f j x) = ∑ j, zai w (f j) := by
  simp only [zai, mul_sum]
  exact sum_comm
theorem zdo (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    {f g : Ω → ℝ} (hfg : ∀ x, f x ≤ g x) : zai w f ≤ zai w g := by
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (hw x)
end Expectation
section IndependentSites
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
theorem zmS (p f : ι → A → ℝ) :
    zai (zaM p) (fun x => ∏ i, f i (x i)) =
      ∏ i, zai (p i) (f i) := by
  simp only [zai, zaM, ← prod_mul_distrib]
  simpa using (prod_univ_sum (fun _ : ι => (univ : Finset A))
    (fun i a => p i a * f i a)).symm
theorem zmR (p : ι → A → ℝ)
    (hpone : ∀ i, ∑ a, p i a = 1) (i : ι) (f : A → ℝ) :
    zai (zaM p) (fun x => f (x i)) = zai (p i) f := by
  classical
  let g : ι → A → ℝ := fun j a => if j = i then f a else 1
  have hl (x : ι → A) : (∏ j, g j (x j)) = f (x i) := by simp [g]
  have hr : (∏ j, zai (p j) (g j)) = zai (p i) f := by
    rw [prod_eq_single i]
    · simp [g]
    · intro j _ hji
      simp [g, hji, zai, hpone]
    · simp
  simpa only [hl, hr] using zmS p g
end IndependentSites
section ConditionalSite
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
def zbz (k : ι) (a : A) (x : {i : ι // i ≠ k} → A) (i : ι) : A :=
  if h : i = k then a else x ⟨i, h⟩
omit [Fintype ι] [Fintype A] in
@[simp] theorem znK (k : ι) (a : A) (x : {i : ι // i ≠ k} → A) :
    zbz k a x k = a := by simp [zbz]
omit [Fintype ι] [Fintype A] in
@[simp] theorem znJ (k : ι) (a : A) (x : {i : ι // i ≠ k} → A)
    (i : {i : ι // i ≠ k}) : zbz k a x i = x i := by simp [zbz, i.property]
omit [Fintype ι] [Fintype A] in
theorem zkE (k : ι) (x : ι → A) :
    zbz k (x k) (fun i => x i) = x := by
  funext i
  by_cases hi : i = k <;> simp [zbz, hi]
omit [Fintype A] in
theorem zmP (p : ι → A → ℝ) (k : ι) (a : A)
    (x : {i : ι // i ≠ k} → A) :
    zaM p (zbz k a x) =
      p k a * zaM (fun i : {i : ι // i ≠ k} => p i) x := by
  unfold zaM
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ k]
  simp
theorem zmQ (p : ι → A → ℝ) (k : ι) (F : (ι → A) → ℝ) :
    zai (zaM p) F =
      zai (p k) (fun a =>
        zai (zaM (fun i : {i : ι // i ≠ k} => p i))
          (fun x => F (zbz k a x))) := by
  classical
  unfold zai
  calc
    _ = ∑ z : A × ({i : ι // i ≠ k} → A),
        zaM p (zbz k z.1 z.2) * F (zbz k z.1 z.2) := by
      refine Fintype.sum_equiv (Equiv.funSplitAt k A) _ _ ?_
      intro x
      change zaM p x * F x =
        zaM p (zbz k (x k) (fun i => x i)) *
          F (zbz k (x k) (fun i => x i))
      rw [zkE]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [zmP, mul_sum, mul_assoc]
theorem zmT (p : ι → A → ℝ)
    (hpone : ∀ i, ∑ a, p i a = 1) {k j : ι} (hkj : k ≠ j) (F : A → A → ℝ) :
    zai (zaM p) (fun x => F (x k) (x j)) =
      zai (p k) (fun a => zai (p j) (F a)) := by
  rw [zmQ p k]
  congr 1
  funext a
  have hj : j ≠ k := hkj.symm
  have hh := zmR
    (fun i : {i : ι // i ≠ k} => p i) (fun i => hpone i) ⟨j, hj⟩ (F a)
  simpa [zbz, hj] using hh
end ConditionalSite
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zng {α : Type*} [DecidableEq α] (S T : Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ S ∪ T, f x) ≤ (∑ x ∈ S, f x)+(∑ x ∈ T, f x) := by
  have h := sum_union_inter (s₁ := S) (s₂ := T) (f := f)
  have hi : 0 ≤ ∑ x ∈ S ∩ T, f x := sum_nonneg (fun x _ => hf x)
  linarith only [h,hi]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem zhk {α : Type*} [DecidableEq α]
    (P A : Finset α) (q : α → ℝ) (hA : A ⊆ P) :
    (∑ S ∈ P.powerset, if A ⊆ S then zac P q S else 0) =
      ∏ p ∈ A, q p := by
  have hm {S : Finset α} (hS : S ⊆ P) (hAS : A ⊆ S) :
      zac P q S =
        (∏ p ∈ A, q p)*zac (P \ A) q (S \ A) := by
    have he : (P \ A) \ (S \ A) = P \ S := by
      ext p
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hp, ha⟩, hs⟩
        exact ⟨hp, fun h => hs ⟨h,ha⟩⟩
      · rintro ⟨hp, hs⟩
        exact ⟨⟨hp, fun h => hs (hAS h)⟩, fun h => hs h.1⟩
    unfold zac
    rw [he, ← prod_sdiff hAS]
    ring
  calc
    _ = ∑ S ∈ P.powerset.filter (fun S => A ⊆ S), zac P q S := by
      rw [sum_filter]
    _ = ∑ T ∈ (P \ A).powerset, (∏ p ∈ A, q p)*zac (P \ A) q T := by
      apply sum_bij (fun S _ => S \ A)
      · intro S hS
        apply mem_powerset.mpr
        intro p hp
        exact Finset.mem_sdiff.mpr ⟨(mem_powerset.mp (mem_filter.mp hS).1)
          (Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hp).2⟩
      · intro S hS T hT he
        have hAS := (mem_filter.mp hS).2
        have hAT := (mem_filter.mp hT).2
        have hs := sdiff_union_of_subset hAS
        have ht := sdiff_union_of_subset hAT
        rw [he] at hs
        exact hs.symm.trans ht
      · intro T hT
        have ht := mem_powerset.mp hT
        refine ⟨A ∪ T, mem_filter.mpr ⟨mem_powerset.mpr (union_subset hA (ht.trans sdiff_subset)),
          subset_union_left⟩, ?_⟩
        ext p
        have hp : p ∈ T → p ∉ A := fun h => (Finset.mem_sdiff.mp (ht h)).2
        simp only [Finset.mem_sdiff, mem_union]
        tauto
      · intro S hS
        exact hm (mem_powerset.mp (mem_filter.mp hS).1) (mem_filter.mp hS).2
    _ = _ := by rw [← mul_sum,zcQ,mul_one]
end JointDickman
end OAI

namespace OAI
open Finset
open scoped BigOperators
open JointDickman.PublishedInputs
namespace JointDickman
section ProbabilityTransfer
variable {Ω : Type*} [Fintype Ω]
theorem zfo (w f : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ zai w f :=
  sum_nonneg fun x _ => mul_nonneg (hw x) (hf x)
end ProbabilityTransfer
section CutFamily
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def zcI (K : ι → ι → ℝ) : ℝ :=
  (univ : Finset ((ι → Bool) × (ι → Bool))).sup' univ_nonempty
    (fun st => |zas K (fun i => cutSign (st.1 i)) (fun j => cutSign (st.2 j))|)
theorem zfF (K : ι → ι → ℝ) (C : ℝ)
    (hC : ∀ s t : ι → Bool,
      |zas K (fun i => cutSign (s i)) (fun j => cutSign (t j))| ≤ C) :
    zcI K ≤ C := by
  apply Finset.sup'_le
  intro st _
  exact hC st.1 st.2
theorem zkK (K : ι → ι → ℝ) :
    zcI K ≤ ∑ i, ∑ j, |K i j| := by
  apply zfF
  intro s t
  unfold zas
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp [abs_mul, zgC]
noncomputable def zaE (K : ι → ι → ℝ) : ℝ :=
  zcI K / Fintype.card ι
noncomputable def zcj (K : ι → ι → ℝ) : ℝ :=
  (∑ i, ∑ j, |K i j|) / Fintype.card ι
theorem zfG (K : ι → ι → ℝ) :
    zaE K ≤ zcj K :=
  div_le_div_of_nonneg_right (zkK K) (Nat.cast_nonneg _)
end CutFamily
section RandomMatrix
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
end RandomMatrix
section KernelMoments
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
end KernelMoments
section SiteKernel
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype A]
def zdT (E : ι → ι → A → A → ℝ) (x : ι → A) (i j : ι) : ℝ :=
  E i j (x i) (x j)
end SiteKernel
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zlZ {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : ι → κ → κ → ℝ) (f g : κ → ℝ) :
    zas (fun i k => ∑ e, K e i k) f g = ∑ e, zas (K e) f g := by
  unfold zas
  simp only [sum_mul]
  calc
    _ = ∑ i, ∑ e, ∑ k, K e i k*f i*g k := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by rw [sum_comm]
noncomputable def zaR {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (row col : ι → κ) (v : ι → ℝ) (i k : κ) : ℝ :=
  ∑ e, ((if i = row e then if k = col e then v e else 0 else 0)+
    (if i = col e then if k = row e then v e else 0 else 0))
theorem zig {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (row col : ι → κ) (v : ι → ℝ) (f g : κ → ℝ) :
    zas (zaR row col v) f g =
      ∑ e, v e*(f (row e)*g (col e)+f (col e)*g (row e)) := by
  unfold zaR
  rw [zlZ]
  apply sum_congr rfl
  intro e _
  simp [zas,add_mul,ite_mul,sum_add_distrib]; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open PublishedInputs
open scoped Topology
noncomputable def zbx {M : ℕ} (B L : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : zad M → ℝ)
    (e : zad M) (R : Finset ℕ) : ℝ :=
  (zaq B L τ C (zau e) *
    zaw B L τ C (S e.1.1 \ e.2.1) *
    (zaq B L τ C (zbf e) *
      zaw B L τ C (S e.1.2 \ e.2.2)) *
    (zaq B L τ C (zam e) *
      zaw B L τ C R))/(B : ℝ) * χ e
noncomputable def zax (B : ℕ) (R : (zaa B).powerset) : ℝ :=
  zac (zaa B) (fun p => 1/(p : ℝ)) R.val
theorem zcG (B : ℕ) (R : (zaa B).powerset) :
    0 ≤ zax B R := by
  apply zcr (mem_powerset.mp R.property)
  intro p hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (zbm B p hp).one_le
  exact ⟨by positivity, (div_le_one (by linarith : (0 : ℝ) < p)).mpr hp1⟩
theorem zfw (B : ℕ) : (∑ R, zax B R) = 1 := by
  exact (sum_coe_sort _ _).trans (zcQ _ _)
theorem zeh {M : ℕ} (B L : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : zad M → ℝ)
    (hχ : ∀ e, 0 ≤ χ e) (e : zad M) (R : Finset ℕ) :
    0 ≤ zbx B L τ C S χ e R := by
  unfold zbx
  exact mul_nonneg (div_nonneg
    (mul_nonneg
      (mul_nonneg (mul_nonneg (zbQ _ _ _ _ _)
        (zbR _ _ _ _ _))
        (mul_nonneg (zbQ _ _ _ _ _)
          (zbR _ _ _ _ _)))
      (mul_nonneg (zbQ _ _ _ _ _)
        (zbR _ _ _ _ _))) (Nat.cast_nonneg B)) (hχ e)
theorem zil {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ zaK) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (M : ℕ) (S : Fin M → Finset ℕ)
      (χ : zad M → ℝ), (∀ e, χ e ≤ 1) →
      ∀ (e : zad M) (R : Finset ℕ),
        zbx B L τ C S χ e R ≤ (B : ℝ)^(-(7/100 : ℝ)) := by
  filter_upwards [zgn hL hτ hτsmall] with B hB
  intro C M S χ hχ e R
  have hn := zeh B L τ C S (fun _ => 1) (by simp) e R
  have he : zbx B L τ C S χ e R =
      zbx B L τ C S (fun _ => 1) e R * χ e := by
    simp only [zbx,mul_one]
  rw [he]
  exact (mul_le_of_le_one_right hn (hχ e)).trans
    (by simpa only [zbx,mul_one] using
      hB C (zau e) (zbf e) (zam e)
          (S e.1.1 \ e.2.1) (S e.1.2 \ e.2.2) R)
noncomputable def zar {M : ℕ} (B L : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : zad M → ℝ)
    (e : zad M) : ℝ :=
  zai (zax B)
    (fun R => zbx B L τ C S χ e R.val)
noncomputable def zaj (B L T H M : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : zad M → ℝ) : Fin M → Fin M → ℝ :=
  zaR (fun e : zav B L T H M τ C S => e.val.1.1)
    (fun e => e.val.1.2) (fun e => zar B L τ C S χ e.val)
noncomputable def zkA (B L T H M : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : zad M → ℝ)
    (R : zav B L T H M τ C S → (zaa B).powerset) :
    Fin M → Fin M → ℝ :=
  zaR (fun e : zav B L T H M τ C S => e.val.1.1)
    (fun e => e.val.1.2) (fun e => zbx B L τ C S χ e.val (R e).val)
theorem zii {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (row col : ι → κ) (v w : ι → ℝ) (i k : κ) :
    zaR row col (fun e => v e-w e) i k =
      zaR row col v i k-zaR row col w i k := by
  unfold zaR
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  split_ifs <;> ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zee (M : ℕ) (P : Finset ℕ) (n : ℕ) :
    P → (univ : Finset (Fin M)).powerset :=
  fun p => zbV M p.val (n : ZMod p.val)
theorem zeO (M : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, M < p)
    (F : (P → (univ : Finset (Fin M)).powerset) → ℝ) :
    (∑ n ∈ range (∏ p ∈ P, p), F (zee M P n))/
        (∏ p ∈ P, (p : ℝ)) =
      ∑ x, zcR univ (fun p : P => fun _ : Fin M => 1/(p.val : ℝ)) x * F x := by
  classical
  let : ∀ p : P, NeZero p.val := fun p => ⟨(hP p.val p.property).ne_zero⟩
  have hcop : Pairwise (fun p q : P => p.val.Coprime q.val) := by
    intro p q hpq
    exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  have hc := zfj (fun p : P => p.val) hcop
    (fun x => F (fun p => zbV M p.val (x p)))
  have hp := zfq
    (fun (p : P) (_ : ZMod p.val) => 1/(p.val : ℝ))
    (fun p : P => zbV M p.val) (fun x => (F x : ℂ))
  simp only [zeM M _ (hlarge _ (Subtype.property _))] at hp
  have hp' : (∑ x, zcR univ
      (fun p : P => fun _ : Fin M => 1/(p.val : ℝ)) x * F x) =
      ∑ x, zak (fun (p : P) (_ : ZMod p.val) => 1/(p.val : ℝ)) x *
        F (fun p => zbV M p.val (x p)) := by
    exact_mod_cast hp
  rw [P.prod_coe_sort (fun p : ℕ => p), P.prod_coe_sort (fun p : ℕ => (p : ℝ))] at hc
  exact hc.trans hp'.symm
theorem zhA (M : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, M < p)
    (F : (P → (univ : Finset (Fin M)).powerset) → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hF : ∀ x, |F x| ≤ L) :
    |(∑ n ∈ range (∏ p ∈ P, p), F (zee M P n))/
        (∏ p ∈ P, (p : ℝ)) -
      ∑ x, zcB univ (fun p : P => fun _ : Fin M => 1/(p.val : ℝ)) x * F x| ≤
        2*L*(M : ℝ)^2*(∑ p ∈ P, 1/(p : ℝ)^2) := by
  have hcard : ∀ p ∈ P, (univ : Finset (Fin M)).card ≤ p := by
    intro p hp
    simpa using (hlarge p hp).le
  have h := zit (univ : Finset (Fin M)) P hP hcard
    (fun x => (F x : ℂ)) hL
    (fun x => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hF x)
  rw [zeO M P hP hlarge F]
  simpa only [← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, card_univ, Fintype.card_fin] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zbP {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (P : Finset ℕ) : (P → I.powerset) ≃ (I → P.powerset) :=
  (Equiv.piCongrRight (fun _ : P => zaP I)).trans
    ((Equiv.piComm (fun (_ : P) (_ : I) => Bool)).trans
      (Equiv.piCongrRight (fun _ : I => (zaP P).symm)))
theorem zgb {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (P : Finset ℕ) (x : P → I.powerset) (i : I) (p : P) :
    zaP P (zbP I P x i) p = zaP I (x p) i := by
  simp [zbP]
  rfl
theorem zlH {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (P : Finset ℕ) (x : P → I.powerset) (i : I) (p : P) :
    p.val ∈ (zbP I P x i).val ↔ i.val ∈ (x p).val := by
  have h := zgb I P x i p
  by_cases hp : p.val ∈ (zbP I P x i).val <;>
    by_cases hi : i.val ∈ (x p).val <;> simp_all [zaP]
theorem zlG {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (P : Finset ℕ) (q : ℕ → ℝ) (x : P → I.powerset) :
    zcB I (fun p : P => fun _ => q p.val) x =
      zak (fun _ : I => fun S : P.powerset => zac P q S.val)
        (zbP I P x) := by
  classical
  have hl (p : P) : zac I (fun _ : ι => q p.val) (x p).val =
      ∏ i : I, zbn (q p.val) (zaP I (x p) i) :=
    (zdB I (fun _ : ι => q p.val) (x p)).symm
  have hr (i : I) : zac P q (zbP I P x i).val =
      ∏ p : P, zbn (q p.val) (zaP I (x p) i) := by
    rw [← zdB P q (zbP I P x i)]
    simp only [zak,zgb]
  change (∏ p : P, zac I (fun _ : ι => q p.val) (x p).val) =
    ∏ i : I, zac P q (zbP I P x i).val
  simp_rw [hl,hr]
  exact prod_comm
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
abbrev zbl (B M : ℕ) := zaa B → (univ : Finset (Fin M)).powerset
noncomputable def zck {B M : ℕ} (H : zbl B M)
    (i : Fin M) : Finset ℕ :=
  (zbP univ (zaa B) H ⟨i,mem_univ _⟩).val
theorem zlB {B M : ℕ} (H : zbl B M)
    (p : zaa B) (i : Fin M) :
    p.val ∈ zck H i ↔ i ∈ (H p).val :=
  zlH univ (zaa B) H ⟨i,mem_univ _⟩ p
noncomputable def zbu (B M u : ℕ) : zbl B M :=
  fun p => zbV M p.val (u : ZMod p.val)
theorem zfY (B M u : ℕ) (i : Fin M) :
    zck (zbu B M u) i =
      zaf B (u+(i.val+1)) := by
  ext p
  by_cases hp : p ∈ zaa B
  · have hs := zlB (zbu B M u) ⟨p,hp⟩ i
    rw [hs]
    change i ∈ (zbV M p (u : ZMod p)).val ↔ _
    rw [zhv]
    simp [zaf,hp]
  · have hs : p ∉ zck (zbu B M u) i := by
      intro h
      exact hp (mem_powerset.mp
        (zbP univ (zaa B) (zbu B M u)
          ⟨i,mem_univ _⟩).property h)
    simp [hs,zaf,hp]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs Classical
noncomputable def zcY (B : ℕ) [∀ p : zaa B, NeZero p.val]
    (t : ∀ p : zaa B, ZMod p.val) : ℝ :=
  zak (fun (p : zaa B) (_ : ZMod p.val) => 1/(p.val : ℝ)) t
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zbA (p : ℕ) (x : ZMod (p^2)) : ZMod p × ZMod p :=
  ((x.val : ZMod p), (x.val/p : ZMod p))
noncomputable def zds (p : ℕ) (x : ZMod p × ZMod p) : ZMod (p^2) :=
  (x.1.val+p*x.2.val : ℕ)
theorem zfX {p : ℕ} [NeZero p] (x : ZMod p × ZMod p) :
    zbA p (zds p x) = x := by
  have hp : 0 < p := NeZero.pos p
  have hb : x.1.val+p*x.2.val < p^2 := by
    have h1 := x.1.val_lt
    have h2 := x.2.val_lt
    nlinarith
  unfold zbA zds
  rw [ZMod.val_natCast_of_lt hb]
  apply Prod.ext
  · simp
  · rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt x.1.val_lt, zero_add]
    exact ZMod.natCast_zmod_val _
theorem zkI {p : ℕ} [NeZero p] (x : ZMod (p^2)) :
    zds p (zbA p x) = x := by
  have hp : 0 < p := NeZero.pos p
  have hq : x.val/p < p := (Nat.div_lt_iff_lt_mul hp).mpr (by
    simpa only [pow_two] using x.val_lt)
  unfold zds zbA
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hq, Nat.mod_add_div]
  exact ZMod.natCast_zmod_val _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem zlv {p : ℕ} [NeZero p] (u : ℕ) :
    (zbA p (u : ZMod (p^2))).1 = (u : ZMod p) := by
  change (((u : ZMod (p^2)).val : ℕ) : ZMod p) = (u : ZMod p)
  rw [ZMod.val_natCast,← ZMod.natCast_mod _ p,← ZMod.natCast_mod u p]
  congr 1
  exact Nat.mod_mod_of_dvd u (dvd_pow_self _ (by omega : 2 ≠ 0))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def zdz (B u : ℕ) : ∀ p : zaa B, ZMod p.val :=
  fun p => (zbA p.val (u : ZMod (p.val^2))).1
noncomputable def zgN (B u : ℕ) : ∀ p : zaa B, ZMod p.val :=
  fun p => (zbA p.val (u : ZMod (p.val^2))).2
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zdZ (A : ℕ) :
    ∀ᶠ B : ℕ in atTop, A*zag B ≤ B^2 := by
  filter_upwards [zcO,eventually_ge_atTop A,
    eventually_ge_atTop 1] with B hT hA hB
  have hBreal : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hpow : (B : ℝ)^(8/25 : ℝ) ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le hBreal (show (8/25 : ℝ) ≤ 1 by norm_num)
  have hTB : zag B ≤ B := by exact_mod_cast hT.2.2.trans hpow
  calc
    _ ≤ B*B := Nat.mul_le_mul hA hTB
    _ = _ := by ring
theorem zhy {B M : ℕ} (hB : 1 < B) (hM : M ≤ B^2)
    {C : ℝ} (hC : 0 ≤ C) :
    2*(C*(B : ℝ)^10)*(M : ℝ)^2*(∑ p ∈ zaa B, 1/(p : ℝ)^2) ≤
      2*C/(B : ℝ) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have ht := zex (zaa B)
    (show zab B ≠ 0 from pow_ne_zero _ (by omega)) (by
      intro p hp
      exact_mod_cast (mem_filter.mp hp).2)
  have hpow : (B : ℝ)^15 ≤ (zab B : ℝ) := by
    simp only [zab,Nat.cast_pow]
    exact pow_le_pow_right₀ hB1 (by norm_num : 15 ≤ 1000)
  have ht' := ht.trans (one_div_le_one_div_of_le (pow_pos hB0 15) hpow)
  have hMreal : (M : ℝ) ≤ (B : ℝ)^2 := by exact_mod_cast hM
  calc
    _ ≤ 2*(C*(B : ℝ)^10)*((B : ℝ)^2)^2*(1/(B : ℝ)^15) := by gcongr
    _ = _ := by field_simp
theorem zhz {B M : ℕ} (hB : 1 < B) (hM : M ≤ B^2)
    (F : (zaa B → (univ : Finset (Fin M)).powerset) → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hF : ∀ x, |F x| ≤ C*(B : ℝ)^10) :
    |(∑ n ∈ range (∏ p ∈ zaa B, p), F (zee M (zaa B) n))/
        (∏ p ∈ zaa B, (p : ℝ)) -
      ∑ x, zcB univ
        (fun p : zaa B => fun _ : Fin M => 1/(p.val : ℝ)) x * F x| ≤
      2*C/(B : ℝ) := by
  have hP : ∀ p ∈ zaa B, p.Prime := by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hlarge : ∀ p ∈ zaa B, M < p := by
    intro p hp
    have hp' : (zab B : ℝ) < p := (mem_filter.mp hp).2
    have hcut : B^2 ≤ zab B := by
      change B^2 ≤ B^1000
      exact pow_le_pow_right₀ (Nat.le_of_lt hB) (by decide : 2 ≤ 1000)
    have hpi : zab B < p := by exact_mod_cast hp'
    exact (hM.trans hcut).trans_lt hpi
  exact (zhA M (zaa B) hP hlarge F
    (by positivity) hF).trans (zhy hB hM hC)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def zcC {M : ℕ} (w : ℕ → ℝ) (v : ℕ → ℕ → ℝ)
    (e : zad M) : ℝ :=
  w (zam e)*v (zbf e) (zam e)*
    v (zau e) (zam e)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zjy {a b c T N : ℕ} {j : ℤ}
    (ha : 0 < a) (hc : 0 < c) (he : (a : ℤ)-b = j*c)
    (hcop : a.Coprime j.natAbs) (hbT : b < 2*(T*c))
    {n : ℕ} (hn : n ∈ zek a b c N j) : n < 2*T*N := by
  obtain ⟨hm,hback⟩ := zjx ha hc he hcop hn
  obtain ⟨hmN,ham,_,hca,_⟩ := mem_filter.mp hm
  have hN : 0 < N := Nat.pos_of_ne_zero (by intro h; simp [h] at hmN)
  have hcn : c*n = b*(a*zbb a b c n+1) := by
    calc
      c*n = c*(b*((a*zbb a b c n+1)/c)) :=
        congrArg (fun x : ℕ => c*x) hback.symm
      _ = b*(c*((a*zbb a b c n+1)/c)) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' hca]
  have h1 : c*n ≤ b*N := by rw [hcn]; exact Nat.mul_le_mul_left b (by omega)
  have h2 : b*N < (2*(T*c))*N := Nat.mul_lt_mul_of_pos_right hbT hN
  have hh : c*n < c*(2*T*N) := by nlinarith [h1.trans_lt h2]
  exact Nat.lt_of_mul_lt_mul_left hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def zfv (i : zbK) : ℕ × ℕ :=
  (∏ p ∈ i.2.2, p, ∏ p ∈ i.1, p)
open Classical in
noncomputable def znl (B T : ℕ) (j : ℤ) : Finset zbK :=
  (zbZ B T).filter (fun i => zch i = j ∧
    (∏ p ∈ i.2.1, p, ∏ p ∈ i.1, p) ∈ zcN B T ∧
    zfv i ∈ zcN B T)
theorem zku {B T : ℕ} {i : zbK}
    (hi : i ∈ zbZ B T) :
    i.1 ⊆ zaa B ∧ i.2.1 ⊆ zaa B ∧ i.2.2 ⊆ zaa B := by
  classical
  have h := mem_product.mp (mem_filter.mp hi).1
  exact ⟨mem_powerset.mp h.1, mem_powerset.mp (mem_product.mp h.2).1,
    mem_powerset.mp (mem_product.mp h.2).2⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zkr {B L T : ℕ} (hB : 0 < B) (hT : 0 < T)
    (τ C : ℝ) {i : zbK} {j : ℤ}
    (hi : i ∈ zbZ B T) (hlag : zch i = j)
    {n : ℕ} (hw : zcv B L τ C T i n ≠ 0) :
    i ∈ znl B T j := by
  classical
  let a := ∏ p ∈ i.2.1, p
  let b := ∏ p ∈ i.2.2, p
  let c := ∏ p ∈ i.1, p
  have hzero (hu : zbM B c = 0) : False := by
    apply hw
    simp only [zcv, zdc]
    change (zbM B c * _ * _) * _ * _ = 0
    rw [hu, zero_mul, zero_mul, zero_mul, zero_mul]
  have hza (hu : zbh T a c = 0) : False := by
    apply hw
    simp only [zcv, zdc]
    change _ * (_ * _ * zbh T a c) * _ = 0
    rw [hu, mul_zero, mul_zero, zero_mul]
  have hzb (hu : zbh T b c = 0) : False := by
    apply hw
    simp only [zcv, zdc]
    change _ * (_ * _ * zbh T b c) = 0
    rw [hu, mul_zero, mul_zero]
  have hpa : (a,c) ∈ zcN B T := by
    by_contra hn
    have hs := zeC hB hT a c hn
    exact (mul_ne_zero hzero hza) hs
  have hpb : (b,c) ∈ zcN B T := by
    by_contra hn
    have hs := zeC hB hT b c hn
    exact (mul_ne_zero hzero hzb) hs
  exact mem_filter.mpr ⟨hi,hlag,hpa,hpb⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zlt (P : Finset ℕ)
    [∀ p : P, NeZero p.val] :
    (∀ p : P, ZMod (p.val^2)) ≃ ((∀ p : P, ZMod p.val) × (∀ p : P, ZMod p.val)) where
  toFun x := (fun p => (zbA p.val (x p)).1, fun p => (zbA p.val (x p)).2)
  invFun x := fun p => zds p.val (x.1 p,x.2 p)
  left_inv x := by funext p; exact zkI (x p)
  right_inv x := by
    apply Prod.ext <;> funext p
    · exact congrArg Prod.fst (zfX (x.1 p,x.2 p))
    · exact congrArg Prod.snd (zfX (x.1 p,x.2 p))
theorem zlO (P : Finset ℕ) [∀ p : P, NeZero p.val]
    (hP : ∀ p ∈ P, p.Prime)
    (F : (∀ p : P, ZMod p.val) → (∀ p : P, ZMod p.val) → ℝ) :
    (∑ n ∈ range (∏ p ∈ P, p^2),
      F (fun p => (zbA p.val (n : ZMod (p.val^2))).1)
        (fun p => (zbA p.val (n : ZMod (p.val^2))).2)) /
      (∏ p ∈ P, (p : ℝ)^2) =
    (∑ r, ∑ t, F r t) / (∏ p ∈ P, (p : ℝ)^2) := by
  classical
  have hcop : Pairwise (fun p q : P => (p.val^2).Coprime (q.val^2)) := by
    intro p q hpq
    exact ((Nat.coprime_primes (hP p.val p.property) (hP q.val q.property)).mpr
      (fun h => hpq (Subtype.ext h))).pow _ _
  let G := fun x : ∀ p : P, ZMod (p.val^2) =>
    F (fun p => (zbA p.val (x p)).1) (fun p => (zbA p.val (x p)).2)
  have h := zfj (fun p : P => p.val^2) hcop G
  rw [P.prod_coe_sort (fun p : ℕ => p^2)] at h
  have hd : (∏ p : P, ((p.val^2 : ℕ) : ℝ)) = ∏ p ∈ P, (p : ℝ)^2 := by
    simp only [Nat.cast_pow]
    exact prod_coe_sort P (fun p : ℕ => (p : ℝ)^2)
  rw [hd] at h
  have hw (x : ∀ p : P, ZMod (p.val^2)) :
      zak (fun p : P => fun _ : ZMod (p.val^2) => 1/((p.val^2 : ℕ) : ℝ)) x =
        1/(∏ p ∈ P, (p : ℝ)^2) := by
    simp only [zak,prod_div_distrib,prod_const_one,hd]
  simp_rw [hw,one_div_mul_eq_div] at h
  rw [← sum_div] at h
  have hs : (∑ x, G x) = ∑ r, ∑ t, F r t := by
    have he := (zlt P).sum_comp (fun x => F x.1 x.2)
    exact he.trans (Fintype.sum_prod_type _)
  exact h.trans (congrArg (fun x => x/(∏ p ∈ P, (p : ℝ)^2)) hs)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs Classical
theorem znv (p : ℕ) [NeZero p] :
    (∑ _ : ZMod p, (1 : ℝ)/p) = 1 := by
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp
theorem zlu (B : ℕ) [∀ p : zaa B, NeZero p.val] :
    (∑ r, zcY B r) = 1 :=
  zfr _ (fun p => znv p.val)
noncomputable def zdw {B M : ℕ}
    (r : ∀ p : zaa B, ZMod p.val) : zbl B M :=
  fun p => zbV M p.val (r p)
theorem zmk (B M u : ℕ) :
    zdw (M := M) (zdz B u) = zbu B M u := by
  funext p
  let : NeZero p.val := ⟨(zbm B p.val p.property).ne_zero⟩
  simp only [zdw,zdz,zlv,zbu]
theorem zlN (B : ℕ) [∀ p : zaa B, NeZero p.val]
    (F : (∀ p : zaa B, ZMod p.val) →
      (∀ p : zaa B, ZMod p.val) → ℝ) :
    (∑ u ∈ range (∏ p ∈ zaa B, p^2),
      F (zdz B u) (zgN B u)) /
        (∏ p ∈ zaa B, (p : ℝ)^2) =
      zai (zcY B)
        (fun r => zai (zcY B) (F r)) := by
  trans (∑ r, ∑ t, F r t)/(∏ p ∈ zaa B, (p : ℝ)^2)
  · exact zlO (zaa B) (zbm B) F
  · have hw (r : ∀ p : zaa B, ZMod p.val) :
        zcY B r = 1/(∏ p ∈ zaa B, (p : ℝ)) := by
      simp only [zcY,zak,prod_div_distrib,prod_const_one]
      rw [(zaa B).prod_coe_sort]
    have hsq : (∏ p ∈ zaa B, (p : ℝ)^2) =
        (∏ p ∈ zaa B, (p : ℝ))^2 := prod_pow _ _ _
    simp only [zai,hw,hsq]
    simp_rw [mul_sum,one_div_mul_eq_div,div_div]
    rw [sum_div]
    apply sum_congr rfl
    intro r _
    rw [sum_div]
    congr 1
    funext t
    ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical PublishedInputs
noncomputable def znw (α β : Type*) [Fintype α] :
    (↥(univ : Finset α) → β) ≃ (α → β) where
  toFun f a := f ⟨a,mem_univ a⟩
  invFun f a := f a.val
  left_inv f := by funext a; rfl
  right_inv f := rfl
noncomputable def zbv (B M : ℕ) :
    zbl B M ≃ (Fin M → (zaa B).powerset) :=
  (zbP (univ : Finset (Fin M)) (zaa B)).trans
    (znw (Fin M) ((zaa B).powerset))
theorem zhu {B M : ℕ} (H : zbl B M) (i : Fin M) :
    (zbv B M H i).val = zck H i := rfl
theorem zhs {B M : ℕ} (H : zbl B M) :
    zcB univ
      (fun p : zaa B => fun _ : Fin M => 1/(p.val : ℝ)) H =
    zaM (fun _ : Fin M => zax B) (zbv B M H) := by
  rw [zlG univ (zaa B) (fun p : ℕ => 1/(p : ℝ)) H]
  change (∏ i : (univ : Finset (Fin M)),
    zax B (zbv B M H i.val)) =
      ∏ i : Fin M, zax B (zbv B M H i)
  exact (univ : Finset (Fin M)).prod_coe_sort
    (fun i => zax B (zbv B M H i))
theorem zht {B M : ℕ}
    (F : (Fin M → (zaa B).powerset) → ℝ) :
    (∑ H : zbl B M, zcB univ
      (fun p : zaa B => fun _ : Fin M => 1/(p.val : ℝ)) H *
        F (zbv B M H)) =
      zai (zaM (fun _ : Fin M => zax B)) F := by
  simp only [zhs]
  exact (zbv B M).sum_comp
    (fun S => zaM (fun _ : Fin M => zax B) S * F S)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs Classical
noncomputable def zcp (B : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ u ∈ range (∏ p ∈ zaa B, p^2), f u)/
    (∏ p ∈ zaa B, (p : ℝ)^2)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs Classical
theorem zml {B M : ℕ}
    [∀ p : zaa B, NeZero p.val]
    (hsize : ∀ p ∈ zaa B, M < p) (F : zbl B M → ℝ) :
    zai (zcY B) (fun r => F (zdw r)) =
      ∑ S : zbl B M, zcR univ
        (fun p : zaa B => fun _ : Fin M => 1/(p.val : ℝ)) S * F S := by
  have ht := zfq
    (fun (p : zaa B) (_ : ZMod p.val) => 1/(p.val : ℝ))
    (fun p : zaa B => zbV M p.val) (fun S => (F S : ℂ))
  simp only [zeM M _ (hsize _ (Subtype.property _))] at ht
  exact_mod_cast ht.symm
theorem zgP {B M : ℕ}
    (hsize : ∀ p ∈ zaa B, M < p) (F : zbl B M → ℝ) :
    zcp B (fun u => F (zbu B M u)) =
      ∑ S : zbl B M, zcR univ
        (fun p : zaa B => fun _ : Fin M => 1/(p.val : ℝ)) S * F S := by
  let : ∀ p : zaa B, NeZero p.val :=
    fun p => ⟨(zbm B p.val p.property).ne_zero⟩
  have hh := zlN B (fun r _ => F (zdw r))
  change zcp B (fun u => F (zdw (zdz B u))) = _ at hh
  simp only [zmk,zfn _ (zlu B)] at hh
  exact hh.trans (zml hsize F)
theorem zgO {B M : ℕ}
    (hB : 1 < B) (hM : M ≤ B^2) (hsize : ∀ p ∈ zaa B, M < p)
    (F : zbl B M → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ S, |F S| ≤ C*(B : ℝ)^10) :
    |zcp B (fun u => F (zbu B M u))-
      zai (zaM (fun _ : Fin M => zax B))
        (fun S => F ((zbv B M).symm S))| ≤ 2*C/(B : ℝ) := by
  have hc := zhz hB hM F hC hF
  rw [zeO M (zaa B) (zbm B) hsize] at hc
  rw [← zgP hsize F] at hc
  have ht := zht (fun S => F ((zbv B M).symm S))
  simp only [Equiv.symm_apply_apply] at ht
  rwa [ht] at hc
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zhx {B M p : ℕ} (hB : 2 ≤ B) (hM : M ≤ B^2)
    (hp : p ∈ zaa B) : M < p ∧ 2*M ≤ p := by
  have hcut : zab B < p := by exact_mod_cast (mem_filter.mp hp).2
  have hpow : 2*M ≤ zab B := by
    change 2*M ≤ B^1000
    have hmul : B*B^2 = B^3 := by rw [pow_succ]; exact Nat.mul_comm _ _
    have hpower : B^3 ≤ B^1000 :=
      pow_le_pow_right₀ (show 1 ≤ B from Nat.le_trans (by decide : 1 ≤ 2) hB)
        (show (3 : ℕ) ≤ 1000 by decide)
    exact (Nat.mul_le_mul_left 2 hM).trans
      ((Nat.mul_le_mul_right (B^2) hB).trans (hmul.le.trans hpower))
  exact ⟨by omega,(hpow.trans hcut.le)⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open PublishedInputs
open scoped Topology
theorem zeT {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (row col : ι → κ) (v : ι → ℝ) (hv : ∀ e, 0 ≤ v e) (i k : κ) :
    0 ≤ zaR row col v i k := by
  apply sum_nonneg
  intro e _
  apply add_nonneg <;> split_ifs <;> first | exact hv e | exact le_rfl
theorem zdF {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (row col : ι → κ) (v : ι → ℝ) :
    (∑ i, ∑ k, zaR row col v i k) = 2*∑ e, v e := by
  have h := zig row col v (fun _ => 1) (fun _ => 1)
  simp only [zas,mul_one,one_add_one_eq_two] at h
  rw [← sum_mul] at h
  exact h.trans (mul_comm _ _)
theorem zeS {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (row col : ι → κ) (v : ι → ℝ) (hv : ∀ e, 0 ≤ v e ∧ v e ≤ 1) :
    (∑ i, ∑ k, |zaR row col v i k|) ≤ 2*(Fintype.card ι : ℝ) := by
  simp_rw [abs_of_nonneg (zeT row col v (fun e => (hv e).1) _ _)]
  rw [zdF]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (sum_le_sum (fun e _ => (hv e).2)).trans_eq (by simp)
theorem zdi {M : ℕ} (B L : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : zad M → ℝ)
    (hχ : ∀ e, 0 ≤ χ e) (e : zad M) :
    0 ≤ zar B L τ C S χ e := by
  exact zfo _ _ (zcG B)
    (fun R => zeh B L τ C S χ hχ e R.val)
theorem zir {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ zaK) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (M : ℕ) (S : Fin M → Finset ℕ)
      (χ : zad M → ℝ), (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      (∀ e R, zbx B L τ C S χ e R ≤ 1) ∧
      (∀ e, zar B L τ C S χ e ≤ 1) := by
  filter_upwards [zil hL hτ hτsmall,eventually_ge_atTop 1] with B hB hB1
  intro C M S χ hχ
  have hw (e : zad M) (R : Finset ℕ) :
      zbx B L τ C S χ e R ≤ 1 :=
    (hB C M S χ (fun e => (hχ e).2) e R).trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hB1) (by norm_num))
  refine ⟨hw,?_⟩
  intro e
  exact (zdo _ (zcG B)
    (fun R => hw e R.val)).trans_eq (by
      simp only [zai,mul_one,zfw])
theorem zeV {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ zaK) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ) (S : Fin M → Finset ℕ)
      (χ : zad M → ℝ), (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      (∑ i, ∑ k, |zaj B L T H M τ C S χ i k|) ≤
        2*(M : ℝ)^2*(B : ℝ)^2 ∧
      ∀ R, (∑ i, ∑ k, |zkA B L T H M τ C S χ R i k|) ≤
        2*(M : ℝ)^2*(B : ℝ)^2 := by
  filter_upwards [zhp hL hτ hτsmall,
    zir hL hτ hτsmall] with B hcard hweight
  intro C T H M S χ hχ
  have hcount : (Fintype.card (zav B L T H M τ C S) : ℝ) ≤ (M : ℝ)^2*(B : ℝ)^2 := by
    simpa only [Fintype.card_coe,Nat.cast_mul,Nat.cast_pow] using
      (show ((zav B L T H M τ C S).card : ℝ) ≤ (M^2*B^2 : ℕ) by
        exact_mod_cast hcard C T H M S)
  have hb := hweight C M S χ hχ
  constructor
  · exact (zeS
      (fun e : zav B L T H M τ C S => e.val.1.1)
      (fun e : zav B L T H M τ C S => e.val.1.2)
      (fun e : zav B L T H M τ C S => zar B L τ C S χ e.val)
      (fun e =>
      ⟨zdi B L τ C S χ (fun e => (hχ e).1) e.val,hb.2 e.val⟩)).trans
      (by nlinarith only [hcount])
  · intro R
    exact (zeS
      (fun e : zav B L T H M τ C S => e.val.1.1)
      (fun e : zav B L T H M τ C S => e.val.1.2)
      (fun e : zav B L T H M τ C S => zbx B L τ C S χ e.val (R e).val)
      (fun e =>
      ⟨zeh B L τ C S χ (fun e => (hχ e).1) e.val (R e).val,
        hb.1 e.val (R e).val⟩)).trans (by nlinarith only [hcount])
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open PublishedInputs
open scoped Topology
noncomputable def zaH (B L : ℕ) (τ C : ℝ) : ℝ :=
  zai (zax B)
    (fun R => zaw B L τ C R.val)
theorem zmd (B L : ℕ) (τ C : ℝ) (S : Finset ℕ) :
    zaw B L τ C S ≤ zaT B S := by
  unfold zaw
  split_ifs
  · exact le_rfl
  · unfold zaT
    exact mul_nonneg (Real.rpow_nonneg (by unfold zat; positivity) _) (by positivity)
theorem zkD (B : ℕ) :
    zai (zax B) (fun R => zaT B R.val) =
      zat B^(1/2 : ℝ)*zaO (zaa B) (1/2) := by
  have he := zdC (zaa B)
    (fun p => 1/(p : ℝ)) (fun _ => (1/2 : ℝ))
  simp only [prod_const] at he
  have hlocal (p : ℕ) : 1-1/(p : ℝ)+1/(p : ℝ)*(1/2) = 1-(1/2)/(p : ℝ) := by ring
  simp_rw [hlocal] at he
  unfold zai zax
  change (∑ x : (zaa B).powerset,
    (fun R : Finset ℕ => zac (zaa B) (fun p => 1/(p : ℝ)) R *
      zaT B R) x.val) = _
  calc
    _ = ∑ R ∈ (zaa B).powerset,
        zac (zaa B) (fun p => 1/(p : ℝ)) R*zaT B R :=
      Finset.sum_coe_sort _ _
    _ = zat B^(1/2 : ℝ)*
        ∑ R ∈ (zaa B).powerset,
          zac (zaa B) (fun p => 1/(p : ℝ)) R*(1/2 : ℝ)^R.card := by
      rw [mul_sum]
      apply sum_congr rfl
      intro R _
      unfold zaT
      ring
    _ = _ := by rw [he]; rfl
theorem zcU (B L : ℕ) (τ C : ℝ) :
    0 ≤ zaH B L τ C :=
  zfo _ _ (zcG B)
    (fun R => zbR B L τ C R.val)
theorem zfx (hM : PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L : ℕ) (τ C : ℝ),
      zaH B L τ C ≤ K := by
  let K : ℝ := (4 : ℝ)^(-(1/2 : ℝ))+1
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  have ht := zeI hM (z := 1/2) (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (Iio_mem_nhds (show (4 : ℝ)^(-(1/2 : ℝ)) < K by
    dsimp [K]; linarith))] with B hB
  intro L τ C
  calc
    _ ≤ zai (zax B) (fun R => zaT B R.val) :=
      zdo _ (zcG B)
        (fun R => zmd B L τ C R.val)
    _ = zat B^(1/2 : ℝ)*zaO (zaa B) (1/2) :=
      zkD B
    _ ≤ K := by simpa only [mul_comm] using hB.le
theorem zdh {M : ℕ} (B L : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : zad M → ℝ)
    (e : zad M) :
    zar B L τ C S χ e =
      (zaq B L τ C (zau e)*
        zaw B L τ C (S e.1.1 \ e.2.1)*
        (zaq B L τ C (zbf e)*
          zaw B L τ C (S e.1.2 \ e.2.2))*
        zaq B L τ C (zam e))/(B : ℝ)*χ e*
          zaH B L τ C := by
  unfold zar zaH zai zbx
  rw [mul_sum]
  apply sum_congr rfl
  intro R _
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem zis {M : ℕ} (B L T H : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (w : zad M → ℝ) (i k : Fin M) :
    (∑ e ∈ zav B L T H M τ C S,
      if e.1 = (i,k) then w e else 0) =
      ∑ A ∈ zao B L τ C (S i),
        ∑ D ∈ zao B L τ C (S k),
          if zcn B L T H τ C ((i,k),(A,D))
          then w ((i,k),(A,D)) else 0 := by
  rw [← sum_filter]
  let J := ((zao B L τ C (S i)).product
    (zao B L τ C (S k))).filter
      (fun ab => zcn B L T H τ C ((i,k),ab))
  have heq : (∑ e ∈ (zav B L T H M τ C S).filter (fun e => e.1 = (i,k)), w e) =
      ∑ ab ∈ J, w ((i,k),ab) := by
    apply sum_bij (fun e _ => e.2)
    · intro e he
      obtain ⟨he,hpair⟩ := mem_filter.mp he
      obtain ⟨hs,ha⟩ := zcW.mp he
      apply mem_filter.mpr
      constructor
      · simp only [Finset.product_eq_sprod,mem_product]
        simpa only [hpair] using hs
      · have heq : e = ((i,k),e.2) := Prod.ext hpair rfl
        exact heq ▸ ha
    · intro e he f hf hef
      have hepair := (mem_filter.mp he).2
      have hfpair := (mem_filter.mp hf).2
      exact Prod.ext (hepair.trans hfpair.symm) hef
    · intro ab hab
      obtain ⟨hs,ha⟩ := mem_filter.mp hab
      refine ⟨((i,k),ab),?_,rfl⟩
      apply mem_filter.mpr
      refine ⟨zcW.mpr ⟨?_,ha⟩,rfl⟩
      simpa only [Finset.product_eq_sprod,mem_product] using hs
    · intro e he
      exact congrArg w (Prod.ext (mem_filter.mp he).2 rfl)
  rw [heq]
  dsimp [J]
  rw [sum_filter,sum_product]
open Classical in
theorem zdt {M : ℕ} (B L T H : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : zad M → ℝ) (i k : Fin M) (hik : i < k) :
    zaj B L T H M τ C S χ i k =
      ∑ A ∈ zao B L τ C (S i),
        ∑ D ∈ zao B L τ C (S k),
          if zcn B L T H τ C ((i,k),(A,D))
          then zar B L τ C S χ ((i,k),(A,D)) else 0 := by
  classical
  rw [← zis B L T H τ C S (zar B L τ C S χ) i k]
  unfold zaj zaR
  change (∑ e : zav B L T H M τ C S,
    (fun e : zad M =>
      (if i = e.1.1 then if k = e.1.2 then zar B L τ C S χ e else 0 else 0)+
      (if i = e.1.2 then if k = e.1.1 then zar B L τ C S χ e else 0 else 0)) e.val) = _
  trans ∑ e ∈ zav B L T H M τ C S,
    ((if i = e.1.1 then if k = e.1.2 then zar B L τ C S χ e else 0 else 0)+
      (if i = e.1.2 then if k = e.1.1 then zar B L τ C S χ e else 0 else 0))
  · exact sum_coe_sort (zav B L T H M τ C S)
      (fun (e : zad M) =>
        (if i = e.1.1 then if k = e.1.2 then zar B L τ C S χ e else 0 else 0)+
        (if i = e.1.2 then if k = e.1.1 then zar B L τ C S χ e else 0 else 0))
  · apply sum_congr rfl
    intro e he
    have heord := (zcW.mp he).2.1
    have hback : ¬(i = e.1.2 ∧ k = e.1.1) := by
      rintro ⟨hi,hk⟩
      rw [← hi,← hk] at heord
      exact (not_lt_of_ge hik.le) heord
    have hpair : e.1 = (i,k) ↔ i = e.1.1 ∧ k = e.1.2 := by
      simp only [Prod.ext_iff]
      exact and_congr eq_comm eq_comm
    by_cases hi : i = e.1.1 <;> by_cases hk : k = e.1.2 <;>
      by_cases hi' : i = e.1.2 <;> by_cases hk' : k = e.1.1 <;>
      simp_all only [ite_true,ite_false,add_zero,not_true_eq_false,and_self,
        and_false,false_and,not_false_eq_true]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def zcg (Z j b : ℕ) : Finset ℕ :=
  (zbj Z).filter (fun p => ¬p ∣ j ∧ ¬p ∣ b)
theorem zfu (κ : ℝ) :
    ∀ᶠ B : ℕ in atTop, ∀ Z j b : ℕ, j ≠ 0 → b ≠ 0 →
      (b : ℝ) ≤ Real.exp (κ * B) → Disjoint b.primeFactors (Nat.primesLE (zab B)) →
      (∏ p ∈ zcg Z j b, (1 - zaU (zab B) p)) ^ 2 ≤
        zbC (zab B) Z ^ 2 * zae 24 j * Real.exp 1 := by
  classical
  filter_upwards [zkP κ] with B hlarge
  intro Z j b hj hb hbsize hbrough
  let P := zbj Z
  let d := fun p => 1 - zaV (zab B) p
  let f := fun p => 1 - zaU (zab B) p
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hd (p : ℕ) (_hp : p ∈ P) : 0 ≤ d p ∧ d p ≤ 1 := by
    have h := zbe (zab B) p
    dsimp [d]
    constructor <;> linarith
  have hf (p : ℕ) (hp : p ∈ P) : 0 < f p ∧ f p ≤ 1 := by
    have h := zda (zab B) p (hP p hp)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hinv : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    dsimp [f]
    constructor <;> linarith
  have hjfactor : (∏ p ∈ P.filter (fun p => p ∣ j), (f p)⁻¹) ^ 2 ≤ zae 24 j :=
    zjt P hP d hd hj
  let S := P.filter (fun p => p ∣ b)
  have hS : S ⊆ b.primeFactors := fun p hp =>
    (hP p (mem_filter.mp hp).1).mem_primeFactors (mem_filter.mp hp).2 hb
  have hcut (p : ℕ) (hp : p ∈ S) : zab B ≤ p := by
    by_contra h
    have hpP : p ∈ Nat.primesLE (zab B) :=
      Nat.mem_primesLE.mpr ⟨Nat.le_of_lt (Nat.lt_of_not_ge h), hP p (mem_filter.mp hp).1⟩
    exact disjoint_left.mp hbrough (hS hp) hpP
  have hinv := hlarge b S hb hbsize hS hcut
  have hbprod : (∏ p ∈ S, (f p)⁻¹) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := by
    apply Finset.prod_le_prod
    · intro p hp
      exact inv_nonneg.mpr (hf p (mem_filter.mp hp).1).1.le
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p (mem_filter.mp hp).1).two_le
      have hinvp : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      apply (inv_le_inv₀ (hf p (mem_filter.mp hp).1).1 (by linarith : 0 < 1 - 1 / (p : ℝ))).mpr
      have h := (zda (zab B) p (hP p (mem_filter.mp hp).1)).2.1
      dsimp [f]
      linarith
  have hbfactor : (∏ p ∈ S, (f p)⁻¹) ^ 2 ≤ Real.exp 1 :=
    (pow_le_pow_left₀ (prod_nonneg (fun p hp => inv_nonneg.mpr (hf p (mem_filter.mp hp).1).1.le)) hbprod 2).trans hinv
  have hdelete := zjs P (fun p => p ∣ j) (fun p => p ∣ b) f hf
  have hpost : (∏ p ∈ P, f p) ^ 2 * (∏ p ∈ P.filter (fun p => p ∣ j), (f p)⁻¹) ^ 2 *
      (∏ p ∈ S, (f p)⁻¹) ^ 2 ≤
      zbC (zab B) Z ^ 2 * zae 24 j * Real.exp 1 := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hjfactor (sq_nonneg _)
    · exact hbfactor
    · exact sq_nonneg _
    · exact mul_nonneg (sq_nonneg _) (zero_le_one.trans (zbH (by norm_num) j))
  have hdelete' : (∏ p ∈ zcg Z j b, f p) ^ 2 ≤
      (∏ p ∈ P, f p) ^ 2 * (∏ p ∈ P.filter (fun p => p ∣ j), (f p)⁻¹) ^ 2 *
        (∏ p ∈ S, (f p)⁻¹) ^ 2 := by
    convert! hdelete using 1 <;> simp only [zcg, P, S] <;> congr!
  exact hdelete'.trans hpost
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zbd {k p : ℕ}
    (root : Fin k → ZMod p) (θ : Fin k → ℝ) (r : ZMod p) : ℝ :=
  ∏ i ∈ univ.filter (fun i => root i = r), θ i
theorem zfs
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ)
      (root : ∀ p : P, Fin k → ZMod p.val) (θ : P → Fin k → ℝ)
      (a b Z : ℕ), a ≤ b → 2 ≤ Z →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ 2 * k ≤ p) →
      (∀ p i, 0 ≤ θ p i ∧ θ p i ≤ 1) →
      (∑ n ∈ Ico a b, ∏ p : P, zbd (root p) (θ p) (n : ZMod p.val)) ≤
      C * ((b : ℝ) - a) *
        (∏ p : P, (∑ r ∈ range p.val,
          zbd (root p) (θ p) (r : ZMod p.val)) / p.val) +
        2 * (Z + 1 : ℝ) * (Z : ℝ) ^ k := by
  classical
  obtain ⟨C, hC, hbound⟩ := zlQ hFord hM hk
  refine ⟨C, hC, ?_⟩
  intro P root θ a b Z hab hZ hP hθ
  let I : Finset (Fin k) := univ
  let Ω := {S : Finset (Fin k) // S ∈ I.powerset}
  let μ (p : P) (S : Ω) := zac I (fun i => 1 - θ p i) S.val
  let A (p : P) (S : Ω) := S.val.image (root p)
  have hμ (p : P) (S : Ω) : 0 ≤ μ p S :=
    zcr (mem_powerset.mp S.property) (by
      intro i _
      constructor <;> linarith [(hθ p i).1, (hθ p i).2])
  have hμ1 (p : P) : ∑ S : Ω, μ p S = 1 := by
    rw [I.powerset.sum_coe_sort (fun S => zac I (fun i => 1 - θ p i) S)]
    exact zcQ I _
  have hA (p : P) (S : Ω) : (A p S).card ≤ k := by
    calc
      _ ≤ S.val.card := card_image_le
      _ ≤ I.card := card_le_card (mem_powerset.mp S.property)
      _ = k := by simp [I]
  have hpoint (p : P) (n : ℕ) :
      (∑ S : Ω, μ p S * (if (n : ZMod p.val) ∈ A p S then 0 else 1)) =
        zbd (root p) (θ p) (n : ZMod p.val) := by
    change (∑ S : Ω, zac I (fun i => 1 - θ p i) S.val *
      (if (n : ZMod p.val) ∈ S.val.image (root p) then 0 else 1)) = _
    rw [I.powerset.sum_coe_sort (fun S => zac I (fun i => 1 - θ p i) S *
      (if (n : ZMod p.val) ∈ S.image (root p) then 0 else 1))]
    exact zeK I (root p) (θ p) n
  have hdensity (p : P) :
      (∑ S : Ω, μ p S * (1 - ((A p S).card : ℝ) / p.val)) =
        (∑ r ∈ range p.val, zbd (root p) (θ p) (r : ZMod p.val)) / p.val := by
    let : NeZero p.val := ⟨(hP p.val p.property).1.ne_zero⟩
    have h := zhl (show 0 < Fintype.card (ZMod p.val) by
      rw [ZMod.card]; exact (hP p.val p.property).1.pos) I (root p) (θ p)
    simp only [ZMod.card] at h
    change (∑ S : Ω, zac I (fun i => 1 - θ p i) S.val *
      (1 - ((S.val.image (root p)).card : ℝ) / p.val)) = _
    rw [I.powerset.sum_coe_sort (fun S => zac I (fun i => 1 - θ p i) S *
      (1 - ((S.image (root p)).card : ℝ) / p.val)), h]
    congr 1
    have hp := zcZ (fun r : ZMod p.val =>
      (zbd (root p) (θ p) r : ℂ))
    exact_mod_cast hp
  have h := hbound P (fun _ => Ω) μ A a b Z hab hZ hP hμ hμ1 hA
  simpa only [hpoint, hdensity] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zgw {p : ℕ} [NeZero p]
    (t : ℝ) (a b : ZMod p) (hab : a ≠ b) :
    (∑ x : ZMod p, zah t a x * zah t b x) / p ≤
      (1 - (1 - t) / p) ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  rw [znf t t a b hab, ZMod.card]
  have heq : (1 - (1 - t) / (p : ℝ)) ^ 2 - ((p : ℝ) - 2 + t + t) / p =
      ((1 - t) / p) ^ 2 := by field_simp; ring
  nlinarith [sq_nonneg ((1 - t) / (p : ℝ))]
theorem zez {p : ℕ} [Fact p.Prime] (b j x : ZMod p) (hj : j ≠ 0) :
    b + j * x = 0 ↔ x = -b / j := by
  rw [eq_div_iff hj]
  constructor <;> intro h <;> linear_combination h
open Classical in
theorem zdN {p : ℕ} (a b x : ZMod p) (t : ℝ) :
    zbd ![a, b] (fun _ => t) x = zah t a x * zah t b x := by
  unfold zbd
  rw [prod_filter, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zah]
  apply congrArg₂ (fun u v : ℝ => u * v)
  · exact @ite_cond_congr ℝ (a = x) (x = a) _ (Classical.propDecidable (x = a)) t 1 (propext eq_comm)
  · exact @ite_cond_congr ℝ (b = x) (x = b) _ (Classical.propDecidable (x = b)) t 1 (propext eq_comm)
theorem zno
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (θ : ℕ → ℝ) (j b u v Z : ℕ),
      u ≤ v → 2 ≤ Z →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ 4 ≤ p ∧ ¬ p ∣ j ∧ ¬ p ∣ b) →
      (∀ p ∈ P, 0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ n ∈ Ico u v, ∏ p ∈ P,
        zah (θ p) 0 (n : ZMod p) *
          zah (θ p) 0 ((b : ZMod p) + j * n)) ≤
        C * ((v : ℝ) - u) * (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 2 +
          2 * (Z + 1 : ℝ) * (Z : ℝ) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := zfs hFord hM (by norm_num : 0 < (2 : ℕ))
  refine ⟨C, hC, ?_⟩
  intro P θ j b u v Z huv hZ hP hθ
  classical
  let : ∀ p : P, Fact p.val.Prime := fun p => ⟨(hP p.val p.property).1⟩
  let root : (p : P) → Fin 2 → ZMod p.val := fun p => ![0, -(b : ZMod p.val) / (j : ZMod p.val)]
  let t : P → Fin 2 → ℝ := fun p _ => θ p.val
  have hroot (p : P) : (0 : ZMod p.val) ≠ -(b : ZMod p.val) / (j : ZMod p.val) := by
    let : Fact p.val.Prime := ⟨(hP p.val p.property).1⟩
    have hb : (b : ZMod p.val) ≠ 0 := by simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using (hP p.val p.property).2.2.2.2
    have hj : (j : ZMod p.val) ≠ 0 := by simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using (hP p.val p.property).2.2.2.1
    exact (div_ne_zero (neg_ne_zero.mpr hb) hj).symm
  have heq (p : P) (x : ZMod p.val) : zbd (root p) (t p) x =
      zah (θ p.val) 0 x * zah (θ p.val) 0 ((b : ZMod p.val) + j * x) := by
    let : Fact p.val.Prime := ⟨(hP p.val p.property).1⟩
    have hj : (j : ZMod p.val) ≠ 0 := by simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using (hP p.val p.property).2.2.2.1
    change zbd ![0, -(b : ZMod p.val) / (j : ZMod p.val)] (fun _ => θ p.val) x = _
    rw [zdN]
    congr 1
    by_cases hx : x = -(b : ZMod p.val) / (j : ZMod p.val)
    · simp [zah, zez _ _ _ hj, hx]
    · simp [zah, zez _ _ _ hj, hx]
  have hmean (p : P) : (∑ x ∈ range p.val, zbd (root p) (t p) (x : ZMod p.val)) / p.val ≤
      (1 - (1 - θ p.val) / p.val) ^ 2 := by
    let : Fact p.val.Prime := ⟨(hP p.val p.property).1⟩
    have h := zgw (θ p.val) (0 : ZMod p.val)
      (-(b : ZMod p.val) / (j : ZMod p.val)) (hroot p)
    rw [zgf] at h
    have hpoint (x : ZMod p.val) : zbd (root p) (t p) x =
        zah (θ p.val) 0 x * zah (θ p.val) (-(b : ZMod p.val) / (j : ZMod p.val)) x := by
      exact zdN _ _ _ _
    simpa only [hpoint] using h
  have hh := hbound P root t u v Z huv hZ
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1, (hP p hp).2.2.1⟩)
    (fun p _ => hθ p.val p.property)
  simp_rw [heq] at hh
  have hprod : (∏ p : P, (∑ x ∈ range p.val, zbd (root p) (t p) (x : ZMod p.val)) / p.val) ≤
      (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 2 := by
    calc
      _ ≤ ∏ p : P, (1 - (1 - θ p.val) / p.val) ^ 2 := Finset.prod_le_prod
        (fun p _ => div_nonneg (sum_nonneg (fun x _ => by
          rw [heq]
          exact mul_nonneg (zbB _ _ (hθ p.val p.property).1)
            (zbB _ _ (hθ p.val p.property).1))) (Nat.cast_nonneg _))
        (fun p _ => hmean p)
      _ = _ := by rw [prod_pow, P.prod_coe_sort (fun p : ℕ => (1 - (1 - θ p) / p))]
  have hweight (n : ℕ) : (∏ p : P, zah (θ p.val) 0 (n : ZMod p.val) *
      zah (θ p.val) 0 ((b : ZMod p.val) + j * n)) =
      ∏ p ∈ P, zah (θ p) 0 (n : ZMod p) * zah (θ p) 0 ((b : ZMod p) + j * n) :=
    P.prod_coe_sort (fun p : ℕ => zah (θ p) 0 (n : ZMod p) *
      zah (θ p) 0 ((b : ZMod p) + j * n))
  simp_rw [hweight] at hh
  simp_rw [heq] at hprod
  refine hh.trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left hprod (mul_nonneg hC.le (sub_nonneg.mpr (by exact_mod_cast huv)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ziQ (B Z b j n : ℕ) :
    zal B n * zal B (b + j * n) ≤ zap B ^ 2 *
      ∏ p ∈ zcg Z j b, zah (zaV (zab B) p) 0 (n : ZMod p) *
        zah (zaV (zab B) p) 0 ((b : ZMod p) + j * n) := by
  classical
  let f := fun p => zah (zaV (zab B) p) 0 (n : ZMod p) *
    zah (zaV (zab B) p) 0 ((b : ZMod p) + j * n)
  have hf0 (p : ℕ) : 0 ≤ f p := mul_nonneg
    (zbB _ _ (zbe (zab B) p).1)
    (zbB _ _ (zbe (zab B) p).1)
  have hf1 (p : ℕ) : f p ≤ 1 := by
    have h := mul_le_mul (zdU (0 : ZMod p) n (zbe (zab B) p).2)
      (zdU (0 : ZMod p) ((b : ZMod p) + j * n) (zbe (zab B) p).2)
      (zbB _ _ (zbe (zab B) p).1) zero_le_one
    simpa only [mul_one] using h
  have hprod : (∏ p ∈ zbj Z, f p) ≤ ∏ p ∈ zcg Z j b, f p :=
    prod_le_prod_of_subset_of_le_one (filter_subset _ _) (fun p _ => hf0 p) (fun p _ _ => hf1 p)
  calc
    _ ≤ (zap B * zbS (zab B) Z n) *
        (zap B * zbS (zab B) Z (b + j * n)) :=
      mul_le_mul (zdK B Z n) (zdK B Z (b + j * n))
        (zaN _ _) (mul_nonneg (zbW _) (zdW _ _ _))
    _ = zap B ^ 2 * ∏ p ∈ zbj Z, f p := by
      simp only [zbS, f, prod_mul_distrib, Nat.cast_add, Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem zfa {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ B : ℕ in atTop, ∀ L : ℝ, Real.exp (δ * B) ≤ L →
      zap B ^ 2 *
        (2 * (zbs (δ / 8) B + 1 : ℝ) * (zbs (δ / 8) B : ℝ) ^ 2) ≤ L := by
  have hlim : Tendsto (fun B : ℕ => 4 * ((B : ℝ) ^ 2 /
      Real.exp ((5 * δ / 8) * B))) atTop (𝓝 0) := by
    have h := (isLittleO_pow_exp_pos_mul_atTop 2 (by linarith : 0 < 5 * δ / 8)).tendsto_div_nhds_zero
    simpa only [Function.comp_def, mul_zero] using
      (h.comp tendsto_natCast_atTop_atTop).const_mul 4
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    ziK, zev (by linarith : 0 < δ / 8)]
    with B hsmall hscale hcut
  intro L hL
  have hF : 1 ≤ Real.exp ((δ / 8) * B) := by
    have hZ1 : (1 : ℝ) ≤ zbs (δ / 8) B := by exact_mod_cast (show 1 ≤ zbs (δ / 8) B by omega)
    exact hZ1.trans hcut.2.2.2
  have hZ0 : (0 : ℝ) ≤ zbs (δ / 8) B := Nat.cast_nonneg _
  have hZF : (zbs (δ / 8) B : ℝ) + 1 ≤ 2 * Real.exp ((δ / 8) * B) := by linarith [hcut.2.2.2]
  have heq : Real.exp ((δ / 8) * B) ^ 3 * Real.exp ((5 * δ / 8) * B) = Real.exp (δ * B) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (B : ℝ) ^ 2 * (2 * (2 * Real.exp ((δ / 8) * B)) * Real.exp ((δ / 8) * B) ^ 2) := by
      apply mul_le_mul (pow_le_pow_left₀ (zbW B) hscale 2)
      · gcongr
        exact hcut.2.2.2
      · positivity
      · positivity
    _ = (4 * ((B : ℝ) ^ 2 / Real.exp ((5 * δ / 8) * B))) * Real.exp (δ * B) := by
      rw [← heq]
      field_simp
      ring
    _ ≤ 1 * Real.exp (δ * B) := mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
    _ ≤ L := by simpa only [one_mul] using hL
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem ziS
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {δ : ℝ} (hδ : 0 < δ) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop, ∀ j b u v : ℕ,
      j ≠ 0 → b ≠ 0 → (b : ℝ) ≤ Real.exp (κ * B) →
      Disjoint b.primeFactors (Nat.primesLE (zab B)) →
      u ≤ v → Real.exp (δ * B) ≤ (v : ℝ) - u →
      (∑ n ∈ Ico u v, zal B n * zal B (b + j * n)) ≤
        C * ((v : ℝ) - u) * zae 24 j := by
  classical
  obtain ⟨C, hC, hsieve⟩ := zno hFord hM
  obtain ⟨M, hM0, hnorm⟩ := zfb hM
    (by linarith : 0 < (δ / 8) / 2)
  refine ⟨C * M ^ 2 * Real.exp 1 + 1, by positivity, ?_⟩
  filter_upwards [zev (by linarith : 0 < δ / 8),
    zfu κ, zfa hδ,
    eventually_gt_atTop 1] with B hcut hgood herror hB
  intro j b u v hj hb hbsize hbrough huv hL
  let Z := zbs (δ / 8) B
  let P := zcg Z j b
  let θ := zaV (zab B)
  have hP (p : ℕ) (hp : p ∈ P) :
      p.Prime ∧ p ≤ Z ∧ 4 ≤ p ∧ ¬p ∣ j ∧ ¬p ∣ b := by
    obtain ⟨hpS, hpj, hpb⟩ := mem_filter.mp hp
    obtain ⟨hpZ, hp6⟩ := mem_filter.mp hpS
    obtain ⟨hpZ, hpp⟩ := Nat.mem_primesLE.mp hpZ
    exact ⟨hpp, hpZ, by omega, hpj, hpb⟩
  have hs := hsieve P θ j b u v Z huv hcut.1 hP (fun p _ => zbe _ p)
  have hg := hgood Z j b hj hb hbsize hbrough
  have hn := hnorm B Z hB hcut.2.1 hcut.2.2.1
  have hL0 : 0 ≤ (v : ℝ) - u := sub_nonneg.mpr (by exact_mod_cast huv)
  have hS0 : 0 ≤ zae 24 j := zero_le_one.trans (zbH (by norm_num) j)
  have hscaled : zap B ^ 2 * (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 2 ≤
      M ^ 2 * zae 24 j * Real.exp 1 := by
    calc
      _ ≤ zap B ^ 2 *
          (zbC (zab B) Z ^ 2 * zae 24 j * Real.exp 1) :=
        mul_le_mul_of_nonneg_left hg (sq_nonneg _)
      _ = (zap B * zbC (zab B) Z) ^ 2 *
          zae 24 j * Real.exp 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (zbW B) (zeu _ _)) hn 2) hS0)
        (Real.exp_pos _).le
  have herr := herror ((v : ℝ) - u) hL
  calc
    _ ≤ ∑ n ∈ Ico u v, zap B ^ 2 *
        ∏ p ∈ P, zah (θ p) 0 (n : ZMod p) *
          zah (θ p) 0 ((b : ZMod p) + j * n) :=
      sum_le_sum (fun n _ => ziQ B Z b j n)
    _ = zap B ^ 2 * (∑ n ∈ Ico u v,
        ∏ p ∈ P, zah (θ p) 0 (n : ZMod p) *
          zah (θ p) 0 ((b : ZMod p) + j * n)) := by rw [mul_sum]
    _ ≤ zap B ^ 2 *
        (C * ((v : ℝ) - u) * (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 2 +
          2 * (Z + 1 : ℝ) * (Z : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ ≤ C * ((v : ℝ) - u) * (M ^ 2 * zae 24 j * Real.exp 1) + ((v : ℝ) - u) := by
      rw [mul_add]
      apply add_le_add (b := C * ((v : ℝ) - u) * (M ^ 2 * zae 24 j * Real.exp 1)) ?_ herr
      calc
        _ = C * ((v : ℝ) - u) * (zap B ^ 2 * (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hscaled (mul_nonneg hC.le hL0)
    _ ≤ C * ((v : ℝ) - u) * (M ^ 2 * zae 24 j * Real.exp 1) +
        ((v : ℝ) - u) * zae 24 j :=
      add_le_add le_rfl (le_mul_of_one_le_right hL0 (zbH (by norm_num) j))
    _ = _ := by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem znn
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) (κ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T q j b : ℕ,
      0 < T → Real.exp (δ*B) ≤ (q : ℝ) → T*q ≤ b → j ≠ 0 →
      (b : ℝ) ≤ Real.exp (κ*B) →
      Disjoint b.primeFactors (Nat.primesLE (zab B)) →
      (∑ c ∈ Ico q (4*q),
        (zal B c*zal B (b+j*c))/(b+j*c : ℕ)) ≤
          K/(T : ℝ)*zae 24 j := by
  obtain ⟨K,hK,hbound⟩ := ziS hFord hM hδ κ
  refine ⟨3*K,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro T q j b hT hq hTb hj hbsize hbrough
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hqr : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) hq
  have hq0 : 0 < q := by exact_mod_cast hqr
  have hb : b ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.mul_pos hT hq0) hTb)
  have hlen : Real.exp (δ*B) ≤ (4*q : ℕ)-(q : ℝ) := by
    push_cast
    linarith
  have hsum := hB j b q (4*q) hj hb hbsize hbrough (by omega) hlen
  have hden0 : (0 : ℝ) < (T : ℝ)*q := mul_pos hTr hqr
  calc
    _ ≤ (∑ c ∈ Ico q (4*q), zal B c*zal B (b+j*c))/((T : ℝ)*q) := by
      rw [sum_div]
      apply sum_le_sum
      intro c _
      have hden : (T : ℝ)*q ≤ (b+j*c : ℕ) := by
        exact_mod_cast hTb.trans (Nat.le_add_right b (j*c))
      exact div_le_div_of_nonneg_left
        (mul_nonneg (zaN _ _) (zaN _ _)) hden0 hden
    _ ≤ (K*((4*q : ℕ)-(q : ℝ))*zae 24 j)/((T : ℝ)*q) :=
      div_le_div_of_nonneg_right hsum hden0.le
    _ = _ := by
      push_cast
      field_simp
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
noncomputable def zdm (B b j q : ℕ) : ℝ :=
  ∑ c ∈ Ico q (4*q), if (b+j*c : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) then
    zbO (zaa B) (1/2) (b+j*c)*zal B c else 0
theorem zjG
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) (κ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T q j b : ℕ,
      0 < T → Real.exp (δ*B) ≤ (q : ℝ) → T*q ≤ b → j ≠ 0 →
      (b : ℝ) ≤ Real.exp (κ*B) →
      Disjoint b.primeFactors (Nat.primesLE (zab B)) →
      zdm B b j q ≤ K/((B : ℝ)*T)*zae 24 j := by
  obtain ⟨K,hK,harmonic⟩ := znn hFord hM hδ κ
  obtain ⟨D,hD,hdom⟩ := zfZ hM
  refine ⟨D*K,by positivity,?_⟩
  filter_upwards [harmonic,hdom,eventually_gt_atTop 0] with B hB hmass hB0
  intro T q j b hT hq hTb hj hbsize hbrough
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB0
  have hqr : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) hq
  have hq0 : 0 < q := by exact_mod_cast hqr
  have hb : 0 < b := lt_of_lt_of_le (Nat.mul_pos hT hq0) hTb
  have hs := hB T q j b hT hq hTb hj hbsize hbrough
  have hpoint (c : ℕ) : (if (b+j*c : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) then
      zbO (zaa B) (1/2) (b+j*c)*zal B c else 0) ≤
      D/(B : ℝ)*(zal B c*zal B (b+j*c)/(b+j*c : ℕ)) := by
    split_ifs with ha
    · have hh := mul_le_mul_of_nonneg_right (hmass (b+j*c)
        (lt_of_lt_of_le hb (Nat.le_add_right _ _)) ha) (zaN B c)
      exact hh.trans_eq (by ring)
    · exact mul_nonneg (div_nonneg hD.le hBr.le)
        (div_nonneg (mul_nonneg (zaN B c) (zaN B (b+j*c)))
          (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ c ∈ Ico q (4*q), D/(B : ℝ)*
        (zal B c*zal B (b+j*c)/(b+j*c : ℕ)) :=
      sum_le_sum (fun c _ => hpoint c)
    _ = D/(B : ℝ)*(∑ c ∈ Ico q (4*q),
        zal B c*zal B (b+j*c)/(b+j*c : ℕ)) := (mul_sum _ _ _).symm
    _ ≤ D/(B : ℝ)*(K/(T : ℝ)*zae 24 j) :=
      mul_le_mul_of_nonneg_left hs (div_nonneg hD.le hBr.le)
    _ = _ := by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem zjO {B L : ℕ} {τ C : ℝ} (hB : 1 < B)
    (S : Finset ℕ) (hS : S ⊆ zaa B) (F : Finset ℕ → ℝ)
    (hF : ∀ A ⊆ zaa B, 0 ≤ F A) :
    (∑ A ∈ zao B L τ C S,
      zaq B L τ C (∏ p ∈ A, p)*
        zaw B L τ C (S \ A)*F A) ≤
      (B : ℝ)*∑ A ∈ (zaa B).powerset, zbk S A*F A := by
  have hsub : zao B L τ C S ⊆ (zaa B).powerset := by
    intro A hA
    exact mem_powerset.mpr ((zcw.mp hA).1.trans hS)
  calc
    _ = (B : ℝ)*∑ A ∈ zao B L τ C S, zbk S A*F A := by
      rw [mul_sum]
      apply sum_congr rfl
      intro A hA
      obtain ⟨hAS,hreg,hrem⟩ := zcw.mp hA
      rw [zgh hB hS hAS]
      simp only [hreg,hrem,and_self,ite_true,mul_one,mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B)
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro A hA _
      apply mul_nonneg _ (hF A (mem_powerset.mp hA))
      unfold zbk
      split_ifs <;> positivity
open Classical in
theorem zfy {B L : ℕ} {τ C : ℝ} (hB : 1 < B)
    (F : Finset ℕ → ℝ) (hF : ∀ A ⊆ zaa B, 0 ≤ F A) :
    (∑ S ∈ (zaa B).powerset,
      zac (zaa B) (fun p => 1/(p : ℝ)) S*
      ∑ A ∈ zao B L τ C S,
        zaq B L τ C (∏ p ∈ A, p)*
          zaw B L τ C (S \ A)*F A) ≤
      (B : ℝ)*∑ A ∈ (zaa B).powerset,
        zac (zaa B) (fun p => (1/2 : ℝ)/p) A*F A := by
  have hprob (p : ℕ) (hp : p ∈ zaa B) :
      0 ≤ 1/(p : ℝ) ∧ 1/(p : ℝ) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (zbm B p hp).one_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr h1⟩
  calc
    _ ≤ ∑ S ∈ (zaa B).powerset,
        zac (zaa B) (fun p => 1/(p : ℝ)) S*
        ((B : ℝ)*∑ A ∈ (zaa B).powerset, zbk S A*F A) := by
      apply sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_left
        (zjO hB S (mem_powerset.mp hS) F hF)
        (zcr (mem_powerset.mp hS) hprob)
    _ = (B : ℝ)*∑ S ∈ (zaa B).powerset,
        zac (zaa B) (fun p => 1/(p : ℝ)) S*
        ∑ A ∈ (zaa B).powerset, zbk S A*F A := by
      rw [mul_sum]
      apply sum_congr rfl
      intro S _
      ring
    _ = _ := by
      rw [zmX]
      have hq : (fun p : ℕ => (1/(p : ℝ))/2) = (fun p : ℕ => (1/2 : ℝ)/p) := by
        funext p
        ring
      rw [hq]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def zcE (B b j q a : ℕ) : ℝ :=
  ∑ c ∈ Ico q (4*q), if a = b+j*c ∧ (a : ℝ) ≤ Real.exp ((16/5 : ℝ)*B)
    then zal B c else 0
theorem zfl (B b j q a : ℕ) :
    0 ≤ zcE B b j q a := by
  apply sum_nonneg
  intro c _
  split_ifs
  · exact zaN B c
  · rfl
theorem zjH {B b j q a c : ℕ}
    (hc : c ∈ Ico q (4*q)) (ha : a = b+j*c)
    (hsize : (a : ℝ) ≤ Real.exp ((16/5 : ℝ)*B)) :
    zal B c ≤ zcE B b j q a := by
  classical
  calc
    _ = (if a = b+j*c ∧ (a : ℝ) ≤ Real.exp ((16/5 : ℝ)*B)
        then zal B c else 0) := by rw [if_pos ⟨ha,hsize⟩]
    _ ≤ _ := single_le_sum (f := fun d => if a = b+j*d ∧ (a : ℝ) ≤ Real.exp ((16/5 : ℝ)*B) then zal B d else 0) (fun d _ => by split_ifs; exact zaN B d; rfl) hc
theorem zjI (B b j q : ℕ) :
    (∑ A ∈ (zaa B).powerset,
      zac (zaa B) (fun p => (1/2 : ℝ)/p) A*
        zcE B b j q (∏ p ∈ A, p)) =
      zdm B b j q := by
  classical
  unfold zcE zdm
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  by_cases hs : (b+j*c : ℕ) ≤ Real.exp ((16/5 : ℝ)*B)
  · simp only [hs,ite_true]
    unfold zbO
    rw [sum_mul]
    apply sum_congr rfl
    intro A _
    by_cases ha : (∏ p ∈ A, p) = b+j*c
    · rw [ha]
      simp only [eq_self,true_and,hs,ite_true]
    · simp only [ha,false_and,ite_false,mul_zero,zero_mul]
  · rw [if_neg hs]
    apply sum_eq_zero
    intro A _
    by_cases ha : (∏ p ∈ A, p) = b+j*c
    · rw [ha]
      simp only [eq_self,true_and,hs,ite_false,mul_zero]
    · simp only [ha,false_and,ite_false,mul_zero]
theorem zkB {B L : ℕ} {τ C : ℝ}
    (hB : 1 < B) (b j q : ℕ) :
    (∑ S ∈ (zaa B).powerset,
      zac (zaa B) (fun p => 1/(p : ℝ)) S*
      ∑ A ∈ zao B L τ C S,
        zaq B L τ C (∏ p ∈ A, p)*
          zaw B L τ C (S \ A)*
            zcE B b j q (∏ p ∈ A, p)) ≤
      (B : ℝ)*zdm B b j q := by
  simpa only [zjI] using
    zfy (L := L) (τ := τ) (C := C) hB
      (fun A => zcE B b j q (∏ p ∈ A, p))
      (fun A _ => zfl B b j q _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zbr (T b : ℕ) : ℕ := ⌈(b : ℝ)/(2*T)⌉₊
def zco (B T b : ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧ (B : ℝ) ≤ Real.log c ∧ Real.log c ≤ 2*B ∧
    T*c ≤ b ∧ b ≤ 2*T*c
theorem zdM {B T b c : ℕ} (hB : 2 ≤ B) (hT : 0 < T)
    (hc : 0 < c) (hlog : (B : ℝ) ≤ Real.log c)
    (hlo : T*c ≤ b) (hhi : b ≤ 2*T*c) :
    Real.exp ((1/2 : ℝ)*B) ≤ (zbr T b : ℝ) ∧
      c ∈ Ico (zbr T b) (4*zbr T b) ∧
      T*zbr T b ≤ b := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hlo' : (T : ℝ)*c ≤ b := by exact_mod_cast hlo
  have hhi' : (b : ℝ) ≤ 2*T*c := by exact_mod_cast hhi
  have hqc : zbr T b ≤ c := by
    apply Nat.ceil_le.mpr
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2*T)).mpr (by nlinarith)
  have hbq : (b : ℝ) ≤ (zbr T b : ℝ)*(2*T) := by
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2*T)).mp (Nat.le_ceil _)
  have hcq : (c : ℝ) ≤ 2*(zbr T b : ℝ) := by nlinarith
  have hq0 : (0 : ℝ) < zbr T b := by nlinarith
  have hclt : c < 4*zbr T b := by exact_mod_cast (by nlinarith : (c : ℝ) < 4*(zbr T b : ℝ))
  have hexp : Real.exp (B : ℝ) ≤ c := (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hcr)
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have he2 : (2 : ℝ) ≤ Real.exp ((1/2 : ℝ)*B) := by
    have hh := Real.add_one_le_exp ((1/2 : ℝ)*B)
    linarith
  have he : Real.exp (B : ℝ) = Real.exp ((1/2 : ℝ)*B)^2 := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  refine ⟨?_,mem_Ico.mpr ⟨hqc,hclt⟩,(Nat.mul_le_mul_left T hqc).trans hlo⟩
  rw [he] at hexp
  nlinarith
theorem zdL {B T b : ℕ} (hB : 10 ≤ B)
    (hT : (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B))
    (hw : zco B T b) :
    (b : ℝ) ≤ Real.exp ((16/5 : ℝ)*B) := by
  obtain ⟨c,hc,_,hcsize,_,hbc⟩ := hw
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hce : (c : ℝ) ≤ Real.exp (2*B) := by
    rw [← Real.exp_log hcr]
    exact Real.exp_le_exp.mpr hcsize
  have hB' : (10 : ℝ) ≤ B := by exact_mod_cast hB
  have he2 : (2 : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) := by
    have hh := Real.add_one_le_exp ((1/10 : ℝ)*B)
    linarith
  calc
    (b : ℝ) ≤ 2*(T : ℝ)*c := by exact_mod_cast hbc
    _ ≤ Real.exp ((1/10 : ℝ)*B)*Real.exp ((1/10 : ℝ)*B)*Real.exp (2*B) := by
      exact mul_le_mul (mul_le_mul he2 hT (Nat.cast_nonneg T) (Real.exp_pos _).le)
        hce (Nat.cast_nonneg c) (by positivity)
    _ = Real.exp ((11/5 : ℝ)*B) := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ B from Nat.cast_nonneg B])
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
noncomputable def zbI (B T b j a : ℕ) : ℝ :=
  if zco B T b then
    zcE B b j (zbr T b) a else 0
theorem znk (B T b j a : ℕ) :
    0 ≤ zbI B T b j a := by
  unfold zbI
  split_ifs
  · exact zfl _ _ _ _ _
  · rfl
theorem zni {B T b j a c : ℕ}
    (hB : 10 ≤ B) (hT : 0 < T) (hTs : (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B))
    (hc : 0 < c) (hlog : (B : ℝ) ≤ Real.log c) (hlog' : Real.log c ≤ 2*B)
    (hlo : T*c ≤ b) (hhi : b ≤ 2*T*c) (ha : a = b+j*c)
    (hasize : a ≤ 2*T*c) :
    zal B c ≤ zbI B T b j a := by
  have hw : zco B T b := ⟨c,hc,hlog,hlog',hlo,hhi⟩
  have hwa : zco B T a :=
    ⟨c,hc,hlog,hlog',by omega,hasize⟩
  rw [zbI,if_pos hw]
  exact zjH (zdM (by omega) hT hc hlog hlo hhi).2.1
    ha (zdL hB hTs hwa)
theorem znj
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T b j : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → j ≠ 0 →
      Disjoint b.primeFactors (Nat.primesLE (zab B)) →
      (∑ S ∈ (zaa B).powerset,
        zac (zaa B) (fun p => 1/(p : ℝ)) S*
        ∑ A ∈ zao B L τ C S,
          zaq B L τ C (∏ p ∈ A, p)*
            zaw B L τ C (S \ A)*
              zbI B T b j (∏ p ∈ A, p)) ≤
        K/(T : ℝ)*zae 24 j := by
  classical
  obtain ⟨K,hK,hbound⟩ := zjG hFord hM
    (show (0 : ℝ) < 1/2 by norm_num) (16/5)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 10] with B hmass hB
  intro L T b j τ C hT hTs hj hbrough
  by_cases hw : zco B T b
  · have hwcopy := hw
    obtain ⟨c,hc,hlog,_,hlo,hhi⟩ := hwcopy
    have hscale := zdM (by omega) hT hc hlog hlo hhi
    have hbsize := zdL hB hTs hw
    simp only [zbI,hw,ite_true]
    calc
      _ ≤ (B : ℝ)*zdm B b j (zbr T b) :=
        zkB (by omega) b j _
      _ ≤ (B : ℝ)*(K/((B : ℝ)*T)*zae 24 j) :=
        mul_le_mul_of_nonneg_left
          (hmass T _ j b hT hscale.1 hscale.2.2 hj hbsize hbrough) (Nat.cast_nonneg B)
      _ = _ := by
        have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
        field_simp
  · simp only [zbI,hw,ite_false,mul_zero,sum_const_zero]
    exact mul_nonneg (div_nonneg hK.le (Nat.cast_nonneg T))
      ((zbH (by norm_num) j).trans' zero_le_one)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def zaA (B L : ℕ) (τ C : ℝ) (S A : Finset ℕ) : ℝ :=
  zaq B L τ C (∏ p ∈ A, p)*zaw B L τ C (S \ A)
theorem zbX (B L : ℕ) (τ C : ℝ) (S A : Finset ℕ) :
    0 ≤ zaA B L τ C S A :=
  mul_nonneg (zbQ _ _ _ _ _) (zbR _ _ _ _ _)
theorem zfm {B L : ℕ} {τ C : ℝ} (hB : 1 < B)
    {S : Finset ℕ} (hS : S ⊆ zaa B) :
    (∑ A ∈ zao B L τ C S, zaA B L τ C S A) ≤ B := by
  classical
  have he (A : Finset ℕ) (hA : A ∈ zao B L τ C S) :
      zaA B L τ C S A = (B : ℝ)*(1/2 : ℝ)^S.card := by
    obtain ⟨hAS,hr,hrem⟩ := zcw.mp hA
    unfold zaA
    rw [zgh hB hS hAS]
    simp only [hr,hrem,and_self,ite_true,mul_one,zbk,hAS]
  have hcard : ((zao B L τ C S).card : ℝ) ≤ (2 : ℝ)^S.card := by
    exact_mod_cast (show (zao B L τ C S).card ≤ 2^S.card from by
      simpa only [card_powerset] using
        card_le_card (show zao B L τ C S ⊆ S.powerset from filter_subset _ _))
  have hp : (2 : ℝ)^S.card*(1/2 : ℝ)^S.card = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = ((zao B L τ C S).card : ℝ)*((B : ℝ)*(1/2 : ℝ)^S.card) := by
      rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
    _ ≤ (2 : ℝ)^S.card*((B : ℝ)*(1/2 : ℝ)^S.card) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by nlinarith [hp]
noncomputable def zcu (B L T j : ℕ) (τ C : ℝ) (S R : Finset ℕ) : ℝ :=
  zaH B L τ C/(B : ℝ)*
    ∑ A ∈ zao B L τ C S, zaA B L τ C S A*
      ∑ D ∈ zao B L τ C R, zaA B L τ C R D*
        zbI B T (∏ p ∈ A, p) j (∏ p ∈ D, p)
theorem zjK
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T j : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → j ≠ 0 →
      ∀ S ⊆ zaa B,
      zai (zax B)
        (fun R => zcu B L T j τ C S R.val) ≤
          K/(T : ℝ)*zae 24 j := by
  classical
  obtain ⟨D,hD,hsecond⟩ := znj hFord hM
  obtain ⟨K,hK,hroot⟩ := zfx hM
  refine ⟨K*D,by positivity,?_⟩
  filter_upwards [hsecond,hroot,eventually_gt_atTop 1] with B hsecond hroot hB
  intro L T j τ C hT hTs hj S hS
  have hm := zcU B L τ C
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hD0 : 0 ≤ D/(T : ℝ)*zae 24 j :=
    mul_nonneg (div_nonneg hD.le (Nat.cast_nonneg T))
      (zero_le_one.trans (zbH (by norm_num) j))
  have hfixed (A : Finset ℕ) (hA : A ∈ zao B L τ C S) :
      (∑ R ∈ (zaa B).powerset,
        zac (zaa B) (fun p => 1/(p : ℝ)) R*
        ∑ E ∈ zao B L τ C R, zaA B L τ C R E*
          zbI B T (∏ p ∈ A, p) j (∏ p ∈ E, p)) ≤
      D/(T : ℝ)*zae 24 j := by
    have hAsub := (zcw.mp hA).1.trans hS
    have hr : Disjoint (∏ p ∈ A, p).primeFactors (Nat.primesLE (zab B)) := by
      rw [Nat.primeFactors_prod (fun p hp => zbm B p (hAsub hp))]
      exact zeb hAsub
    exact hsecond L T _ j τ C hT hTs hj hr
  have he : zai (zax B)
      (fun R => zcu B L T j τ C S R.val) =
      zaH B L τ C/(B : ℝ)*
      ∑ A ∈ zao B L τ C S, zaA B L τ C S A*
        ∑ R ∈ (zaa B).powerset,
          zac (zaa B) (fun p => 1/(p : ℝ)) R*
          ∑ E ∈ zao B L τ C R, zaA B L τ C R E*
            zbI B T (∏ p ∈ A, p) j (∏ p ∈ E, p) := by
    unfold zai zax
    change (∑ R : (zaa B).powerset,
      (fun R : Finset ℕ => zac (zaa B) (fun p => 1/(p : ℝ)) R*
        zcu B L T j τ C S R) R.val) = _
    calc
      _ = ∑ R ∈ (zaa B).powerset,
          zac (zaa B) (fun p => 1/(p : ℝ)) R*
            zcu B L T j τ C S R := sum_coe_sort _ _
      _ = _ := by
        unfold zcu
        simp_rw [mul_left_comm (zac _ _ _) (zaH _ _ _ _/(B : ℝ)),← mul_sum]
        congr 1
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro A _
        apply sum_congr rfl
        intro R _
        apply sum_congr rfl
        intro E _
        ring
  rw [he]
  calc
    _ ≤ zaH B L τ C/(B : ℝ)*
        ∑ A ∈ zao B L τ C S, zaA B L τ C S A*
          (D/(T : ℝ)*zae 24 j) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hm hBpos.le)
      exact sum_le_sum (fun A hA => mul_le_mul_of_nonneg_left (hfixed A hA)
        (zbX _ _ _ _ _ _))
    _ = zaH B L τ C/(B : ℝ)*
        ((∑ A ∈ zao B L τ C S, zaA B L τ C S A)*
          (D/(T : ℝ)*zae 24 j)) := by rw [sum_mul]
    _ ≤ zaH B L τ C/(B : ℝ)*
        ((B : ℝ)*(D/(T : ℝ)*zae 24 j)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (zfm hB hS) hD0) (div_nonneg hm hBpos.le)
    _ = zaH B L τ C*(D/(T : ℝ)*zae 24 j) := by field_simp
    _ ≤ K*(D/(T : ℝ)*zae 24 j) := mul_le_mul_of_nonneg_right (hroot L τ C) hD0
    _ = _ := by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zij {M B L T H : ℕ} {τ C : ℝ}
    (S : Fin M → Finset ℕ) (χ : zad M → ℝ)
    (hB : 10 ≤ B) (hT : 0 < T) (hTs : (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B))
    {e : zad M} (he : zcn B L T H τ C e)
    (hχ : χ e ≤ 1) :
    zar B L τ C S χ e ≤
      zaH B L τ C/(B : ℝ)*
        (zaA B L τ C (S e.1.1) e.2.1*
          (zaA B L τ C (S e.1.2) e.2.2*
            zbI B T (zau e) (zct e) (zbf e))) := by
  obtain ⟨_,_,_,hc,hrel,_,_,_,_,_,hclo,hchi,hblo,hbhi,_,hahi⟩ := he
  have ht := (zgg B L τ C (zam e)).trans
    (zni hB hT hTs hc hclo hchi hblo hbhi hrel hahi)
  let d := zaH B L τ C/(B : ℝ)*
    (zaA B L τ C (S e.1.1) e.2.1*
      zaA B L τ C (S e.1.2) e.2.2)
  have hd : 0 ≤ d := mul_nonneg
    (div_nonneg (zcU _ _ _ _) (Nat.cast_nonneg B))
    (mul_nonneg (zbX _ _ _ _ _ _) (zbX _ _ _ _ _ _))
  have hreg := zbQ B L τ C (zam e)
  calc
    _ = (d*zaq B L τ C (zam e))*χ e := by
      rw [zdh]
      dsimp [d,zaA,zau,zbf]
      ring
    _ ≤ d*zaq B L τ C (zam e) :=
      mul_le_of_le_one_right (mul_nonneg hd hreg) hχ
    _ ≤ d*zbI B T (zau e) (zct e) (zbf e) :=
      mul_le_mul_of_nonneg_left ht hd
    _ = _ := by dsimp [d]; ring
theorem zkT {M B L T H : ℕ} {τ C : ℝ}
    (S : Fin M → Finset ℕ) (χ : zad M → ℝ)
    (hB : 10 ≤ B) (hT : 0 < T) (hTs : (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B))
    (hχ : ∀ e, χ e ≤ 1) (i k : Fin M) (hik : i < k) :
    zaj B L T H M τ C S χ i k ≤
      zcu B L T (k.val-i.val) τ C (S i) (S k) := by
  classical
  rw [zdt B L T H τ C S χ i k hik]
  unfold zcu
  simp_rw [mul_sum]
  apply sum_le_sum
  intro A _
  apply sum_le_sum
  intro D _
  split_ifs with he
  · exact zij S χ hB hT hTs he (hχ _)
  · exact mul_nonneg
      (div_nonneg (zcU _ _ _ _) (Nat.cast_nonneg B))
      (mul_nonneg (zbX _ _ _ _ _ _)
        (mul_nonneg (zbX _ _ _ _ _ _)
          (znk _ _ _ _ _)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology
theorem zkR
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T H M : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      ∀ (S : Fin M → Finset ℕ) (χ : zad M → ℝ),
      (∀ e, χ e ≤ 1) → ∀ i k : Fin M, i < k → S i ⊆ zaa B →
      zai (zax B)
        (fun R => zaj B L T H M τ C (Function.update S k R.val) χ i k) ≤
          K/(T : ℝ)*zae 24 (k.val-i.val) := by
  classical
  obtain ⟨K,hK,hbound⟩ := zjK hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 10] with B hbound hB
  intro L T H M τ C hT hTs S χ hχ i k hik hSi
  have hik' : i ≠ k := ne_of_lt hik
  have hi : i.val < k.val := hik
  calc
    _ ≤ zai (zax B)
        (fun R => zcu B L T (k.val-i.val) τ C (S i) R.val) := by
      apply zdo _ (zcG B)
      intro R
      simpa only [Function.update_of_ne hik',Function.update_self] using
        zkT (L := L) (H := H) (τ := τ) (C := C) (Function.update S k R.val) χ hB hT hTs hχ i k hik
    _ ≤ _ := hbound L T _ τ C hT hTs (by omega) (S i) hSi
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem zko {M : ℕ} (i : Fin M) (T : ℕ) :
    (∑ k : Fin M, if i < k ∧ k.val-i.val < T then zae 24 (k.val-i.val) else 0) ≤
      Real.exp 24*(T : ℝ) := by
  let I : Finset (Fin M) := univ.filter (fun k => i < k ∧ k.val-i.val < T)
  have hinj : Set.InjOn (fun k : Fin M => k.val-i.val) I := by
    intro k hk l hl he
    have hk' : i.val < k.val := (mem_filter.mp hk).2.1
    have hl' : i.val < l.val := (mem_filter.mp hl).2.1
    apply Fin.ext
    dsimp only at he
    omega
  have hsub : I.image (fun k => k.val-i.val) ⊆ Ioc 0 T := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    have hk := (mem_filter.mp hk).2
    have hik : i.val < k.val := hk.1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ k ∈ I, zae 24 (k.val-i.val) := (sum_filter _ _).symm
    _ = ∑ j ∈ I.image (fun k => k.val-i.val), zae 24 j := (sum_image hinj).symm
    _ ≤ ∑ j ∈ Ioc 0 T, zae 24 j := sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => zero_le_one.trans (zbH (by norm_num) j))
    _ ≤ _ := by
      simpa only [pow_one,Nat.cast_one,Nat.sub_self,pow_zero,one_mul,mul_one] using
        zgm (by norm_num : (0 : ℝ) ≤ 24) 1 T
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology
theorem zfI {B L T H M : ℕ} {τ C : ℝ}
    (S : Fin M → Finset ℕ) (χ : zad M → ℝ) (i k : Fin M)
    (hik : i < k) (hlag : T ≤ k.val-i.val) :
    zaj B L T H M τ C S χ i k = 0 := by
  classical
  rw [zdt B L T H τ C S χ i k hik]
  apply sum_eq_zero
  intro A _
  apply sum_eq_zero
  intro D _
  have hn : ¬ zcn B L T H τ C ((i,k),(A,D)) := by
    intro he
    have ht := he.2.2.1
    change k.val-i.val < T at ht
    omega
  exact if_neg hn
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem ziH {B n m : ℕ}
    (h : n ≡ m [MOD zaX B]) :
    zaf B n = zaf B m := by
  simpa only [prod_empty,Nat.div_one] using
    ziJ (A := ∅) h (empty_subset _) (one_dvd n) (one_dvd m)
theorem zeN {B M u v : ℕ}
    (h : u ≡ v [MOD zaX B]) :
    (fun i : Fin M => zaf B (u+(i.val+1))) =
      (fun i : Fin M => zaf B (v+(i.val+1))) := by
  funext i
  exact ziH (h.add_right _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def zbN {M : ℕ} (B T N u : ℕ)
    (e : zad M) : ℝ :=
  if zam e*(u+(e.1.1.val+1)) < zau e*(N+1) then
    zcC (zbM B) (zbh T) e else 0
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zaG (δ s x : ℝ) : ℝ := zaY s (s+δ) x
theorem zjg {δ : ℝ} (hδ : 0 < δ) (s x : ℝ) :
    0 ≤ zaG δ s x ∧ zaG δ s x ≤ 1 :=
  zgW (by linarith) x
theorem zei {δ s x : ℝ} (hδ : 0 < δ) (hx : x ≤ s) :
    zaG δ s x = 0 := zgZ (by linarith) hx
theorem zjh {δ s x : ℝ} (hδ : 0 < δ) (hx : s+δ ≤ x) :
    zaG δ s x = 1 := zgY (by linarith) hx
open Classical in
theorem zji {δ : ℝ} (hδ : 0 < δ) (s x : ℝ) :
    0 ≤ (if s < x then (1 : ℝ) else 0)-zaG δ s x ∧
      (if s < x then (1 : ℝ) else 0)-zaG δ s x ≤
        (if s < x ∧ x < s+δ then (1 : ℝ) else 0) := by
  by_cases hx : s < x
  · rw [if_pos hx]
    by_cases hhi : x < s+δ
    · rw [if_pos ⟨hx,hhi⟩]
      have hh := zjg hδ s x
      constructor <;> linarith
    · rw [if_neg (fun hh => hhi hh.2),zjh hδ (le_of_not_gt hhi)]
      norm_num
  · rw [if_neg hx,if_neg (fun hh => hx hh.1),
      zei hδ (le_of_not_gt hx)]
    norm_num
open Classical in
theorem zjV {B T N u M : ℕ} (hT : 0 < T)
    (e : zad M) (hc : 0 < zam e) :
    zbN B T N u e =
      (if ((u+(e.1.1.val+1) : ℕ) : ℝ)/((T : ℝ)*(N+1)) <
          (zau e : ℝ)/((T : ℝ)*zam e) then
        zcC (zbM B) (zbh T) e else 0) := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hcr : (0 : ℝ) < zam e := by exact_mod_cast hc
  have hden : (0 : ℝ) < (T : ℝ)*(N+1) := by positivity
  have he : (zam e*(u+(e.1.1.val+1)) < zau e*(N+1)) ↔
      ((u+(e.1.1.val+1) : ℕ) : ℝ)/((T : ℝ)*(N+1)) <
        (zau e : ℝ)/((T : ℝ)*zam e) := by
    rw [div_lt_div_iff₀ hden (mul_pos hTr hcr)]
    constructor
    · intro h
      have hh : (zam e : ℝ)*(u+(e.1.1.val+1)) < (zau e : ℝ)*(N+1) := by
        exact_mod_cast h
      have hm := mul_lt_mul_of_pos_left hh hTr
      convert! hm using 1 <;> push_cast <;> ring
    · intro h
      have hm : (T : ℝ)*((zam e : ℝ)*(u+(e.1.1.val+1))) <
          (T : ℝ)*((zau e : ℝ)*(N+1)) := by convert! h using 1 <;> push_cast <;> ring
      have hh := (mul_lt_mul_iff_right₀ hTr).mp hm
      exact_mod_cast hh
  unfold zbN
  by_cases h : zam e*(u+(e.1.1.val+1)) < zau e*(N+1)
  · rw [if_pos h,if_pos (he.mp h)]
  · rw [if_neg h,if_neg (fun hh => h (he.mpr hh))]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def zlj {A : Type*} [DecidableEq A]
    (Q : Finset ℕ) (cell : ℕ → Option A) (x : Q → Bool) (a : A) : ℝ :=
  zlh (zcF x) (fun y => cell (zmm Q y)) a
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def zbq (m₁ B : ℕ) : ℕ :=
  m₁ * ⌈((5 / 2 : ℝ) * (B : ℝ) ^ (11 / 10 : ℝ)) / m₁⌉₊
noncomputable def zdJ (n : ℕ) : ℝ := (5 / 2 : ℝ) / n
noncomputable def zdI (n : ℕ) (i : Fin n) : ℝ :=
  1 / 2 + (i.val : ℝ) * zdJ n
noncomputable def zeY (n : ℕ) (i : Fin n) : ℝ :=
  1 / 2 + ((i.val : ℝ) + 1) * zdJ n
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def zdk (m B : ℕ) : ℕ :=
  ⌈((5 / 2 : ℝ) * (B : ℝ) ^ (11 / 10 : ℝ)) / m⌉₊
noncomputable def zkx (m k : ℕ) (a : Fin m × Fin k) : ℝ :=
  zdI (m * k) (finProdFinEquiv a)
noncomputable def zky (m k : ℕ) (a : Fin m × Fin k) : ℝ :=
  zeY (m * k) (finProdFinEquiv a)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def zkz (n : ℕ) (l u : ℝ) : Finset (Fin n) :=
  univ.filter (fun i => zdI n i ≤ u ∧ l ≤ zeY n i)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zbp (S : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ D ∈ S.powerset.filter (fun D => D.card ≤ m), (-1 : ℝ)^D.card
theorem zhV (S : Finset ℕ) (m : ℕ) :
    zbp S m = ∑ k ∈ range (m+1), (-1 : ℝ)^k*(S.card.choose k) := by
  classical
  have hf := sum_fiberwise_of_maps_to (g := Finset.card)
    (s := S.powerset.filter (fun D => D.card ≤ m)) (t := range (m+1))
    (fun D hD => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2))
    (fun D => (-1 : ℝ)^D.card)
  rw [zbp, ← hf]
  apply sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
  have he : (S.powerset.filter (fun D => D.card ≤ m)).filter (fun D => D.card = k) =
      S.powersetCard k := by
    ext D
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    constructor
    · rintro ⟨⟨hDS,_⟩,hDk⟩
      exact ⟨hDS,hDk⟩
    · rintro ⟨hDS,hDk⟩
      exact ⟨⟨hDS,hDk.trans_le hkm⟩,hDk⟩
  rw [he]
  trans ∑ _D ∈ S.powersetCard k, (-1 : ℝ)^k
  · apply sum_congr rfl
    intro D hD
    rw [(mem_powersetCard.mp hD).2]
  · simp [mul_comm]
theorem zeg (S : Finset ℕ) (r : ℕ) :
    zbp S (2*r) = if S = ∅ then 1 else ((S.card-1).choose (2*r) : ℝ) := by
  classical
  rw [zhV]
  by_cases hS : S = ∅
  · subst S
    rw [if_pos rfl, sum_eq_single 0]
    · simp
    · intro k _ hk
      simp only [card_empty]
      rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
      simp
    · simp
  · rw [if_neg hS]
    have hs : S.card = (S.card-1)+1 := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr hS); omega
    have h := Int.alternating_sum_range_choose_eq_choose (n := S.card-1) (m := 2*r)
    have hr : (-1 : ℤ)^(2*r) = 1 := by simp [pow_mul]
    rw [← hs,hr,one_mul] at h
    exact_mod_cast h
theorem zeR (S : Finset ℕ) (r : ℕ) : 0 ≤ zbp S (2*r) := by
  rw [zeg]
  split_ifs <;> positivity
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zhW (S : Finset ℕ) (r : ℕ) :
    zbp S (2*r) ≤ (if S = ∅ then 1 else 0) + (4 : ℝ)^S.card/(4 : ℝ)^r := by
  classical
  rw [zeg]
  by_cases hS : S = ∅
  · simp only [hS, ite_true, card_empty, pow_zero]
    have h : 0 ≤ (1 : ℝ)/4^r := by positivity
    linarith
  · simp only [hS, ite_false, zero_add]
    by_cases hcard : S.card ≤ 2*r
    · have hlt : S.card-1 < 2*r := by
        have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hS)
        omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
      positivity
    · have hcr : 2*r ≤ S.card := by omega
      have hchoose : ((S.card-1).choose (2*r) : ℝ) ≤ (2 : ℝ)^(S.card-1) := by
        exact_mod_cast Nat.choose_le_two_pow (S.card-1) (2*r)
      apply hchoose.trans
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4^r)).mpr
      calc
        (2 : ℝ)^(S.card-1)*4^r = 2^(S.card-1+2*r) := by
          rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add]
        _ ≤ 2^(2*S.card) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4^S.card := by rw [show (4 : ℝ) = 2^2 by norm_num, pow_mul]
noncomputable def brunMean (P : Finset ℕ) (g : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ E ∈ P.powerset, zac P g E * zbp E (2*r)
theorem zhL (P : Finset ℕ) (g : ℕ → ℝ) (r : ℕ)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1) {B : ℝ} (hB : ∑ p ∈ P, g p ≤ B) :
    brunMean P g r ≤ (∏ p ∈ P, (1-g p)) + Real.exp (3*B)/(4 : ℝ)^r := by
  classical
  have he : (∑ E ∈ P.powerset, zac P g E * (if E = ∅ then 1 else 0)) =
      ∏ p ∈ P, (1-g p) := by
    rw [sum_eq_single ∅]
    · simp [zac]
    · intro E _ hE
      simp [hE]
    · simp
  have hm : (∑ E ∈ P.powerset, zac P g E * (4 : ℝ)^E.card) =
      ∏ p ∈ P, (1+3*g p) := by
    simpa only [prod_const, show ∀ p, 1-g p+g p*4 = 1+3*g p by intro p; ring] using
      zdC P g (fun _ => 4)
  have hp : (∏ p ∈ P, (1+3*g p)) ≤ Real.exp (3*B) := by
    calc
      _ ≤ ∏ p ∈ P, Real.exp (3*g p) := Finset.prod_le_prod
        (fun p hp => by linarith [(hg p hp).1])
        (fun p _ => by simpa only [add_comm] using Real.add_one_le_exp (3*g p))
      _ = Real.exp (3*∑ p ∈ P, g p) := by rw [mul_sum, Real.exp_sum]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ ∑ E ∈ P.powerset, zac P g E *
        ((if E = ∅ then 1 else 0)+(4 : ℝ)^E.card/(4 : ℝ)^r) := by
      apply sum_le_sum
      intro E hE
      exact mul_le_mul_of_nonneg_left (zhW E r)
        (zcr (mem_powerset.mp hE) hg)
    _ = (∏ p ∈ P, (1-g p)) + (∏ p ∈ P, (1+3*g p))/(4 : ℝ)^r := by
      simp only [mul_add, ← mul_div_assoc, sum_add_distrib, ← sum_div, he, hm]
    _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right hp (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) r))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zeQ (P E : Finset ℕ) (m : ℕ) :
    zbp (P ∩ E) m = ∑ D ∈ P.powerset.filter (fun D => D.card ≤ m),
      if D ⊆ E then (-1 : ℝ)^D.card else 0 := by
  classical
  rw [zbp, ← sum_filter]
  apply sum_congr
  · ext D
    simp only [mem_filter, mem_powerset, subset_inter_iff]
    tauto
  · intros; rfl
theorem zhK (P : Finset ℕ) (g : ℕ → ℝ) (r : ℕ) :
    brunMean P g r = ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2*r),
      (-1 : ℝ)^D.card * ∏ p ∈ D, g p := by
  classical
  have he (E : Finset ℕ) (hE : E ∈ P.powerset) : E = P ∩ E := by
    symm
    exact inter_eq_right.mpr (mem_powerset.mp hE)
  have hexp (E : Finset ℕ) (hE : E ∈ P.powerset) : zbp E (2*r) =
      ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2*r),
        if D ⊆ E then (-1 : ℝ)^D.card else 0 :=
    (congrArg (fun T => zbp T (2*r)) (he E hE)).trans (zeQ P E (2*r))
  unfold brunMean
  rw [sum_congr rfl (fun E hE => congrArg (fun t => zac P g E*t) (hexp E hE))]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  calc
    _ = (-1 : ℝ)^D.card * ∑ E ∈ P.powerset,
        if D ⊆ E then zac P g E else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro E _
      split_ifs <;> ring
    _ = _ := by rw [zhk P D g (mem_powerset.mp (mem_filter.mp hD).1)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zbw {ι : Type*} [Fintype ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) : Finset (ι → Finset ℕ) := by
  classical
  exact Fintype.piFinset (fun i => (P i).powerset.filter (fun D => D.card ≤ 2*r i))
noncomputable def zaF {ι : Type*} [Fintype ι] (D : ι → Finset ℕ) : Finset ℕ :=
  univ.biUnion D
noncomputable def zcd {ι : Type*} [Fintype ι] (D : ι → Finset ℕ) : ℝ :=
  ∏ i, (-1 : ℝ)^(D i).card
theorem zdf {ι : Type*} [Fintype ι] (P : ι → Finset ℕ) (r : ι → ℕ)
    (D : ι → Finset ℕ) : D ∈ zbw P r ↔ ∀ i, D i ⊆ P i ∧ (D i).card ≤ 2*r i := by
  classical
  simp only [zbw, Fintype.mem_piFinset, mem_filter, mem_powerset]
theorem zhD {ι : Type*} [Fintype ι] (D : ι → Finset ℕ) : |zcd D| = 1 := by
  simp [zcd, abs_prod, abs_pow]
theorem zeP {ι : Type*} [Fintype ι] (P D : ι → Finset ℕ)
    (hP : Pairwise (fun i j => Disjoint (P i) (P j))) (hD : ∀ i, D i ⊆ P i) (i : ι) :
    zaF D ∩ P i = D i := by
  classical
  ext p
  simp only [mem_inter]
  constructor
  · rintro ⟨hp,hpi⟩
    obtain ⟨j,_,hpj⟩ := mem_biUnion.mp hp
    by_cases hji : j = i
    · simpa [hji] using hpj
    · exact False.elim (disjoint_left.mp (hP hji) (hD j hpj) hpi)
  · intro hp
    exact ⟨mem_biUnion.mpr ⟨i,mem_univ i,hp⟩,hD i hp⟩
theorem zhE {ι : Type*} [Fintype ι] (P : ι → Finset ℕ) (r : ι → ℕ)
    (hP : Pairwise (fun i j => Disjoint (P i) (P j))) :
    Set.InjOn zaF (zbw P r : Set (ι → Finset ℕ)) := by
  intro D hD F hF he
  funext i
  rw [← zeP P D hP (fun i => (zdf P r D).mp hD i |>.1),
    ← zeP P F hP (fun i => (zdf P r F).mp hF i |>.1), he]
theorem zhJ {ι : Type*} [Fintype ι] (P : ι → Finset ℕ) (r : ι → ℕ)
    (E : Finset ℕ) : zaQ (zaF P) E ≤
      ∏ i, zbp (P i ∩ E) (2*r i) := by
  classical
  by_cases hd : Disjoint (zaF P) E
  · have he (i : ι) : P i ∩ E = ∅ := by
      apply disjoint_iff_inter_eq_empty.mp
      apply disjoint_left.mpr
      intro p hp hpe
      exact disjoint_left.mp hd (mem_biUnion.mpr ⟨i,mem_univ i,hp⟩) hpe
    simp [zaQ,hd,he,zeg]
  · simp only [zaQ,hd,ite_false]
    exact prod_nonneg (fun i _ => zeR _ _)
theorem zhF {ι : Type*} [Fintype ι] (P : ι → Finset ℕ) (r : ι → ℕ)
    (E : Finset ℕ) :
    (∏ i, zbp (P i ∩ E) (2*r i)) =
      ∑ D ∈ zbw P r, if zaF D ⊆ E then zcd D else 0 := by
  classical
  simp_rw [zeQ]
  rw [prod_univ_sum]
  unfold zbw
  apply sum_congr rfl
  intro D _
  rw [Fintype.prod_ite_zero]
  have he : (∀ i, D i ⊆ E) ↔ zaF D ⊆ E := by
    simp only [zaF, biUnion_subset, mem_univ, forall_true_left]
  simp only [he,zcd]
theorem zhG {ι : Type*} [Fintype ι] (P : ι → Finset ℕ) (r : ι → ℕ)
    (hP : Pairwise (fun i j => Disjoint (P i) (P j))) (g : ℕ → ℝ) :
    (∑ D ∈ zbw P r, zcd D * ∏ p ∈ zaF D, g p) =
      ∏ i, brunMean (P i) g (r i) := by
  classical
  simp_rw [zhK]
  rw [prod_univ_sum]
  unfold zbw
  apply sum_congr rfl
  intro D hD
  have hDP (i : ι) : D i ⊆ P i := ((zdf P r D).mp hD i).1
  have hd : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint D := by
    intro i _ j _ hij
    exact (hP hij).mono (hDP i) (hDP j)
  rw [zaF, prod_biUnion hd, zcd, ← prod_mul_distrib]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zha {P Q E : Finset ℕ} (hQP : Q ⊆ P) :
    zaQ P E ≤ zaQ Q E := by
  classical
  by_cases h : Disjoint P E
  · simp [zaQ,h,h.mono_left hQP]
  · simp only [zaQ,h,ite_false]
    split_ifs <;> norm_num
theorem zhI {X ι : Type*} [Fintype X] [Fintype ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (E : X → Finset ℕ) (w : X → ℝ) :
    (∑ x, w x * ∏ i, zbp (P i ∩ E x) (2*r i)) =
      ∑ D ∈ zbw P r, zcd D * zdV E w (zaF D) := by
  classical
  simp_rw [zhF,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [zdV,mul_sum]
  apply sum_congr rfl
  intro x _
  split_ifs <;> ring
theorem zhH {X ι : Type*} [Fintype X] [Fintype ι]
    (Q : Finset ℕ) (P : ι → Finset ℕ) (r : ι → ℕ)
    (hP : Pairwise (fun i j => Disjoint (P i) (P j))) (hPQ : ∀ i, P i ⊆ Q)
    (E : X → Finset ℕ) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (M z : ℝ) (g : ℕ → ℝ)
    (hcut : ∀ D ∈ zbw P r, (∏ p ∈ zaF D, p : ℕ) ≤ z) :
    (∑ x, w x * zaQ Q (E x)) ≤
      M*(∏ i, brunMean (P i) g (r i)) +
      ∑ D ∈ Q.powerset.filter (fun D => (∏ p ∈ D, p : ℕ) ≤ z), |zbD E w M g D| := by
  classical
  have hUQ : zaF P ⊆ Q := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact hPQ i hi
  calc
    _ ≤ ∑ x, w x * ∏ i, zbp (P i ∩ E x) (2*r i) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      exact (zha hUQ).trans (zhJ P r (E x))
    _ = M*(∏ i, brunMean (P i) g (r i)) +
        ∑ D ∈ zbw P r, zcd D*zbD E w M g (zaF D) := by
      rw [zhI, ← zhG P r hP, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro D _
      rw [zbD]
      ring
    _ ≤ M*(∏ i, brunMean (P i) g (r i)) +
        ∑ D ∈ zbw P r, |zbD E w M g (zaF D)| := by
      apply add_le_add le_rfl
      apply sum_le_sum
      intro D _
      calc
        _ ≤ |zcd D*zbD E w M g (zaF D)| := le_abs_self _
        _ = _ := by rw [abs_mul,zhD,one_mul]
    _ ≤ _ := by
      apply add_le_add le_rfl
      refine le_trans (b := ∑ D ∈ (zbw P r).image zaF,
        |zbD E w M g D|) ?_ ?_
      · rw [Finset.sum_image (zhE P r hP)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro F hF
        obtain ⟨D,hD,rfl⟩ := mem_image.mp hF
        apply mem_filter.mpr
        refine ⟨mem_powerset.mpr ?_,hcut D hD⟩
        intro p hp
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
        exact hPQ i (((zdf P r D).mp hD i).1 hi)
      · intro D _ _
        exact abs_nonneg _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zna (P : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) :
    (∑ p ∈ P, g p) ≤ Real.log (∏ p ∈ P, (1-g p)⁻¹) := by
  rw [Real.log_prod (fun p hp => inv_ne_zero (by linarith [(hg p hp).2]))]
  apply sum_le_sum
  intro p hp
  rw [Real.log_inv]
  have h := Real.log_le_sub_one_of_pos (show 0 < 1-g p by linarith [(hg p hp).2])
  linarith
theorem zhM (P : Finset ℕ) (g : ℕ → ℝ) (r : ℕ)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1) : 0 ≤ brunMean P g r := by
  classical
  apply sum_nonneg
  intro E hE
  exact mul_nonneg (zcr (mem_powerset.mp hE) hg)
    (zeR E r)
theorem zhN (P : Finset ℕ) (g : ℕ → ℝ) (r : ℕ)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) {B : ℝ}
    (hB : (∏ p ∈ P, (1-g p)⁻¹) ≤ Real.exp B) :
    brunMean P g r ≤ (∏ p ∈ P, (1-g p)) * (1+Real.exp (4*B)/(4:ℝ)^r) := by
  have hpos : 0 < ∏ p ∈ P, (1-g p) := prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hsum : (∑ p ∈ P, g p) ≤ B := by
    apply (zna P g hg).trans
    exact (Real.log_le_log (prod_pos (fun p hp => inv_pos.mpr (by linarith [(hg p hp).2]))) hB).trans_eq (Real.log_exp B)
  have hmul : 1 ≤ (∏ p ∈ P, (1-g p))*Real.exp B := by
    rw [prod_inv_distrib] at hB
    have h := mul_le_mul_of_nonneg_left hB hpos.le
    rwa [mul_inv_cancel₀ hpos.ne'] at h
  have he : Real.exp (3*B) ≤ (∏ p ∈ P, (1-g p))*Real.exp (4*B) := by
    have h := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (3*B)).le
    rw [show 4*B = B+3*B by ring, Real.exp_add]
    nlinarith
  calc
    _ ≤ (∏ p ∈ P, (1-g p)) + Real.exp (3*B)/(4:ℝ)^r :=
      zhL P g r (fun p hp => ⟨(hg p hp).1,(hg p hp).2.le⟩) hsum
    _ ≤ (∏ p ∈ P, (1-g p)) + ((∏ p ∈ P, (1-g p))*Real.exp (4*B))/(4:ℝ)^r :=
      add_le_add le_rfl (div_le_div_of_nonneg_right he (by positivity))
    _ = _ := by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zid (N : ℕ) :
    (∑ j ∈ range N, ((j:ℝ)+1)/(2:ℝ)^j) = 4-2*((N:ℝ)+2)/(2:ℝ)^N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    push_cast
    field_simp
    ring
theorem zie (N : ℕ) :
    (∑ j ∈ range N, ((j:ℝ)+1)/(2:ℝ)^j) ≤ 4 := by
  rw [zid]
  have : 0 ≤ 2*((N:ℝ)+2)/(2:ℝ)^N := by positivity
  linarith
theorem zia (N : ℕ) :
    (∑ j ∈ range N, 1/(4:ℝ)^(j+1)) = (1-1/(4:ℝ)^N)/3 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    field_simp
    ring
theorem zic (N : ℕ) : (∑ j ∈ range N, 1/(4:ℝ)^(j+1)) ≤ 1 := by
  rw [zia]
  have : 0 ≤ 1/(4:ℝ)^N := by positivity
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zhZ {ι : Type*} [Fintype ι] (e : ι → ℝ)
    (he : ∀ i, 0 ≤ e i) : (∏ i, (1+e i)) ≤ Real.exp (∑ i, e i) := by
  calc
    _ ≤ ∏ i, Real.exp (e i) := Finset.prod_le_prod (fun i _ => by linarith [he i])
      (fun i _ => by simpa only [add_comm] using Real.add_one_le_exp (e i))
    _ = _ := (Real.exp_sum _ _).symm
theorem zib (N : ℕ) : (∑ i : Fin N, 1/(4:ℝ)^(i.val+1)) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => 1/(4:ℝ)^(j+1)) N]
  exact zic N
theorem zhY (N : ℕ) (B : ℝ) :
    (∏ i : Fin N, (1+Real.exp (4*B)/(4:ℝ)^(i.val+1))) ≤ Real.exp (Real.exp (4*B)) := by
  have hs : (∑ i : Fin N, Real.exp (4*B)/(4:ℝ)^(i.val+1)) ≤ Real.exp (4*B) := by
    calc
      _ = Real.exp (4*B)*(∑ i : Fin N, 1/(4:ℝ)^(i.val+1)) := by rw [mul_sum]; simp only [mul_one_div]
      _ ≤ _ := mul_le_of_le_one_right (Real.exp_pos _).le (zib N)
  exact (zhZ (fun i : Fin N => Real.exp (4*B)/(4:ℝ)^(i.val+1))
    (fun i => by positivity)).trans (Real.exp_le_exp.mpr hs)
theorem zhX {ι : Type*} [Fintype ι]
    (P : ι → Finset ℕ) (g : ℕ → ℝ) (hg : ∀ i p, p ∈ P i → g p ≤ 1) :
    0 ≤ ∏ i, ∏ p ∈ P i, (1-g p) := by
  apply prod_nonneg
  intro i _
  exact prod_nonneg (fun p hp => sub_nonneg.mpr (hg i p hp))
theorem zhC {ι : Type*} [Fintype ι]
    (P : ι → Finset ℕ) (g : ℕ → ℝ) (r : ι → ℕ) {B : ℝ}
    (hg : ∀ i p, p ∈ P i → 0 ≤ g p ∧ g p < 1)
    (hB : ∀ i, (∏ p ∈ P i, (1-g p)⁻¹) ≤ Real.exp B) :
    (∏ i, brunMean (P i) g (r i)) ≤
      (∏ i, ∏ p ∈ P i, (1-g p)) * ∏ i, (1+Real.exp (4*B)/(4:ℝ)^(r i)) := by
  rw [← prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _
    exact zhM (P i) g (r i) (fun p hp => ⟨(hg i p hp).1,(hg i p hp).2.le⟩)
  · intro i _
    exact zhN (P i) g (r i) (hg i) (hB i)
theorem zhB (N : ℕ) (P : Fin N → Finset ℕ) (g : ℕ → ℝ) {B : ℝ}
    (hg : ∀ i p, p ∈ P i → 0 ≤ g p ∧ g p < 1)
    (hB : ∀ i, (∏ p ∈ P i, (1-g p)⁻¹) ≤ Real.exp B) :
    (∏ i, brunMean (P i) g (i.val+1)) ≤
      (∏ i, ∏ p ∈ P i, (1-g p))*Real.exp (Real.exp (4*B)) := by
  exact (zhC P g (fun i => i.val+1) hg hB).trans
    (mul_le_mul_of_nonneg_left (zhY N B)
      (zhX P g (fun i p hp => (hg i p hp).2.le)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zgl {P Q : Finset ℕ} {g : ℕ → ℝ} {κ A z a b R : ℝ}
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hp : ∀ p ∈ P, 0 < (p:ℝ)) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hd : zbL P g κ A z) (hQP : Q ⊆ P)
    (ha : Real.log 2 ≤ a) (hab : a ≤ b) (hbz : b ≤ Real.log z) (hz : 0 < z)
    (hQ : ∀ p ∈ Q, a ≤ Real.log p ∧ Real.log p ≤ b)
    (hR : 0 < R) (hba : b ≤ R*a) :
    (∏ p ∈ Q, (1-g p)⁻¹) ≤ Real.exp (κ*Real.log R+A/Real.log 2) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha0 : 0 < a := h2.trans_le ha
  have hsub : Q ⊆ P.filter (fun p : ℕ => Real.exp a ≤ (p:ℝ) ∧ (p:ℝ) ≤ Real.exp b) := by
    intro p hq
    refine mem_filter.mpr ⟨hQP hq,?_,?_⟩
    · exact (Real.exp_le_exp.mpr (hQ p hq).1).trans_eq (Real.exp_log (hp p (hQP hq)))
    · exact (Real.exp_log (hp p (hQP hq))).symm.trans_le (Real.exp_le_exp.mpr (hQ p hq).2)
  calc
    _ ≤ ∏ p ∈ P.filter (fun p : ℕ => Real.exp a ≤ (p:ℝ) ∧ (p:ℝ) ≤ Real.exp b), (1-g p)⁻¹ := by
      apply prod_le_prod_of_subset_of_one_le hsub
      · intro p hq
        exact inv_nonneg.mpr (by linarith [(hg p (hQP hq)).2])
      · intro p hq _
        exact (one_le_inv₀ (by linarith [(hg p (mem_filter.mp hq).1).2])).mpr
          (by linarith [(hg p (mem_filter.mp hq).1).1])
    _ ≤ (Real.log (Real.exp b)/Real.log (Real.exp a))^κ *
        Real.exp (A/Real.log (Real.exp a)) := by
      apply hd
      · calc (2:ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
             _ ≤ _ := Real.exp_le_exp.mpr ha
      · exact Real.exp_le_exp.mpr hab
      · exact (Real.exp_le_exp.mpr hbz).trans_eq (Real.exp_log hz)
    _ ≤ R^κ * Real.exp (A/Real.log 2) := by
      simp only [Real.log_exp]
      apply mul_le_mul
      · exact Real.rpow_le_rpow (div_nonneg (ha0.le.trans hab) ha0.le)
          ((div_le_iff₀ ha0).mpr hba) hκ
      · exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hA h2 ha)
      · exact (Real.exp_pos _).le
      · exact Real.rpow_nonneg hR.le κ
    _ = _ := by rw [Real.rpow_def_of_pos hR, ← Real.exp_add]; congr 1; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zbo (P : Finset ℕ) (L : ℝ) (j : ℕ) : Finset ℕ :=
  P.filter (fun p => L/(2:ℝ)^(j+1) < Real.log p ∧ Real.log p ≤ L/(2:ℝ)^j)
theorem zdD (P : Finset ℕ) (L : ℝ) (j : ℕ) : zbo P L j ⊆ P :=
  filter_subset _ _
theorem zdg {L : ℝ} (hL : 0 ≤ L) {i j : ℕ} (hij : i ≤ j) :
    L/(2:ℝ)^j ≤ L/(2:ℝ)^i := by
  exact div_le_div_of_nonneg_left hL (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij)
theorem zhO (P : Finset ℕ) {L : ℝ} (hL : 0 ≤ L) :
    Pairwise (fun i j : ℕ => Disjoint (zbo P L i) (zbo P L j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi := (mem_filter.mp hpi).2
  have hj := (mem_filter.mp hpj).2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (not_lt_of_ge (hj.2.trans (zdg hL hlt))) hi.1
  · exact (not_lt_of_ge (hi.2.trans (zdg hL hgt))) hj.1
theorem zef (P : Finset ℕ) {L : ℝ} (hL : 0 ≤ L) (N : ℕ) :
    Pairwise (fun i j : Fin N => Disjoint (zbo P L i.val) (zbo P L j.val)) := by
  intro i j hij
  exact zhO P hL (fun h => hij (Fin.ext h))
theorem zhT (P : Finset ℕ) {L : ℝ} (hL : 0 ≤ L) (N : ℕ)
    (hN : ∀ p ∈ P, L/(2:ℝ)^N < Real.log p) :
    zaF (fun j : Fin N => zbo P L j.val) =
      P.filter (fun p : ℕ => Real.log p ≤ L) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    obtain ⟨hp,hlo,hhi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hp,hhi.trans (by simpa using zdg hL (Nat.zero_le i.val))⟩
  · intro hp
    obtain ⟨hp,hpL⟩ := mem_filter.mp hp
    have hex : ∃ n : ℕ, L/(2:ℝ)^n < Real.log p := ⟨N,hN p hp⟩
    let n := Nat.find hex
    have hn : L/(2:ℝ)^n < Real.log p := Nat.find_spec hex
    have hnN : n ≤ N := Nat.find_min' hex (hN p hp)
    have hn0 : n ≠ 0 := by
      intro he
      simp only [he,pow_zero,div_one] at hn
      exact (not_lt_of_ge hpL) hn
    have hj : n-1 < N := by omega
    have hjp : Real.log p ≤ L/(2:ℝ)^(n-1) := by
      exact le_of_not_gt (Nat.find_min hex (show n-1 < n by omega))
    apply mem_biUnion.mpr
    refine ⟨⟨n-1,hj⟩,mem_univ _,mem_filter.mpr ⟨hp,?_,hjp⟩⟩
    simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0)] using hn
theorem zjP (L : ℝ) : ∃ N : ℕ, L/(2:ℝ)^N < Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (L/Real.log 2) (by norm_num : (1:ℝ)<2)
  refine ⟨N,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  exact (div_lt_iff₀ hlog).mp hN |>.trans_eq (mul_comm _ _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zer {p : ℕ} (hp : p.Prime) : Real.log 2 ≤ Real.log p :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
theorem zhP {P : Finset ℕ} {g : ℕ → ℝ} {κ A z L : ℝ}
    (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hd : zbL P g κ A z) (hz : 2 ≤ z) (hL : 0 ≤ L) (hLz : L ≤ Real.log z)
    (j : ℕ) :
    (∏ p ∈ zbo P L j, (1-g p)⁻¹) ≤ Real.exp (κ*Real.log 2+A/Real.log 2) := by
  let a := max (Real.log 2) (L/(2:ℝ)^(j+1))
  let b := max (Real.log 2) (L/(2:ℝ)^j)
  have ha0 : 0 ≤ a := (Real.log_pos (by norm_num : (1:ℝ)<2)).le.trans (le_max_left _ _)
  have hb : b ≤ Real.log z := max_le
    (Real.log_le_log (by norm_num) hz)
    ((zdg hL (Nat.zero_le j)).trans (by simpa using hLz))
  have hba : b ≤ 2*a := by
    apply max_le
    · have := le_max_left (Real.log 2) (L/(2:ℝ)^(j+1))
      dsimp [a] at ha0 ⊢
      linarith
    · have hh : L/(2:ℝ)^j = 2*(L/(2:ℝ)^(j+1)) := by rw [pow_succ]; field_simp
      rw [hh]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  apply zgl hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd (zdD P L j) (le_max_left _ _)
    (max_le_max le_rfl (zdg hL (Nat.le_succ j))) hb (by linarith) _ (by norm_num) hba
  intro p hp
  have hh := mem_filter.mp hp
  exact ⟨max_le (zer (hP p hh.1).1) hh.2.1.le,hh.2.2.trans (le_max_right _ _)⟩
theorem zhU {P : Finset ℕ} {g : ℕ → ℝ} {κ A z : ℝ}
    (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hd : zbL P g κ A z) (hz : 2 ≤ z) :
    (∏ p ∈ P \ P.filter (fun p : ℕ => Real.log p ≤ Real.log z/8), (1-g p)⁻¹) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2) := by
  have hz0 : 0 < z := by linarith
  have hlz : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  apply zgl (a := max (Real.log 2) (Real.log z/8)) (b := Real.log z) (R := 8)
    hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd sdiff_subset (le_max_left _ _)
    (max_le (Real.log_le_log (by norm_num) hz) (by linarith)) le_rfl hz0 _ (by norm_num) _
  · intro p hp
    have hh := Finset.mem_sdiff.mp hp
    have hlo : Real.log z/8 ≤ Real.log p := by
      have hn : ¬ Real.log p ≤ Real.log z/8 := fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩)
      linarith
    exact ⟨max_le (zer (hP p hh.1).1) hlo,
      Real.log_le_log (by exact_mod_cast (hP p hh.1).1.pos) (hP p hh.1).2⟩
  · have hh := le_max_right (Real.log 2) (Real.log z/8)
    linarith
theorem zmM {P Q : Finset ℕ} {g : ℕ → ℝ} {C : ℝ}
    (hQP : Q ⊆ P) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hC : (∏ p ∈ P \ Q, (1-g p)⁻¹) ≤ C) :
    (∏ p ∈ Q, (1-g p)) ≤ C*(∏ p ∈ P, (1-g p)) := by
  have hpos : 0 < ∏ p ∈ P, (1-g p) := prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hne : (∏ p ∈ P \ Q, (1-g p)) ≠ 0 :=
    (prod_pos (fun p hp => by linarith [(hg p (Finset.mem_sdiff.mp hp).1).2])).ne'
  have heq : (∏ p ∈ P, (1-g p))*(∏ p ∈ P \ Q, (1-g p)⁻¹) = ∏ p ∈ Q, (1-g p) := by
    rw [prod_inv_distrib, ← prod_sdiff hQP]
    field_simp
  calc
    _ = (∏ p ∈ P, (1-g p))*(∏ p ∈ P \ Q, (1-g p)⁻¹) := heq.symm
    _ ≤ (∏ p ∈ P, (1-g p))*C := mul_le_mul_of_nonneg_left hC hpos.le
    _ = _ := mul_comm _ _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zhQ (P : Finset ℕ) {L z : ℝ} (hL : 0 ≤ L)
    (hscale : 8*L ≤ Real.log z) (hz : 0 < z) (hp : ∀ p ∈ P, 0 < (p:ℝ)) (N : ℕ)
    (D : Fin N → Finset ℕ)
    (hD : D ∈ zbw (fun j : Fin N => zbo P L j.val) (fun j => j.val+1)) :
    (∏ p ∈ zaF D, p : ℕ) ≤ z := by
  classical
  have hchoice := (zdf _ _ D).mp hD
  have hd : (↑(univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint D := by
    intro i _ j _ hij
    exact (zef P hL N hij).mono (hchoice i).1 (hchoice j).1
  have hDP (p : ℕ) (hpu : p ∈ zaF D) : p ∈ P := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hpu
    exact zdD P L i.val ((hchoice i).1 hi)
  have hpos : 0 < (∏ p ∈ zaF D, (p:ℝ)) := prod_pos (fun p hpu => hp p (hDP p hpu))
  have heq : ((∏ p ∈ zaF D, p : ℕ):ℝ) = ∏ p ∈ zaF D, (p:ℝ) := by simp only [Nat.cast_prod]
  rw [heq]
  apply (Real.log_le_log_iff hpos hz).mp
  calc
    _ = ∑ i : Fin N, ∑ p ∈ D i, Real.log p := by
      rw [Real.log_prod (fun p hpu => (hp p (hDP p hpu)).ne'),zaF,sum_biUnion hd]
    _ ≤ ∑ i : Fin N, (2*((i.val:ℝ)+1))*(L/(2:ℝ)^i.val) := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ _p ∈ D i, L/(2:ℝ)^i.val := by
          apply sum_le_sum
          intro p hpi
          exact (mem_filter.mp ((hchoice i).1 hpi)).2.2
        _ = (D i).card*(L/(2:ℝ)^i.val) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (hchoice i).2) (by positivity)
    _ = 2*L*(∑ j ∈ range N, ((j:ℝ)+1)/(2:ℝ)^j) := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (2*((i:ℝ)+1))*(L/(2:ℝ)^i)) N,mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ 2*L*4 := mul_le_mul_of_nonneg_left (zie N) (by positivity)
    _ ≤ Real.log z := by linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zdE (κ A : ℝ) : ℝ :=
  Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2)) + (κ*Real.log 8+A/Real.log 2))
theorem zhS {P : Finset ℕ} {g : ℕ → ℝ} {κ A z : ℝ}
    (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hd : zbL P g κ A z) (hz : 2 ≤ z) (N : ℕ)
    (hN : ∀ p ∈ P, (Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i : Fin N, ∏ p ∈ zbo P (Real.log z/8) i.val, (1-g p)) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p ∈ P, (1-g p)) := by
  have hL : 0 ≤ Real.log z/8 := div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have hdj : (↑(univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
      (fun i : Fin N => zbo P (Real.log z/8) i.val) := by
    intro i _ j _ hij
    exact zef P hL N hij
  rw [← prod_biUnion hdj]
  change (∏ p ∈ zaF (fun i : Fin N => zbo P (Real.log z/8) i.val), (1-g p)) ≤ _
  rw [zhT P hL N hN]
  exact zmM (filter_subset _ _) hg (zhU hP hg hκ hA hd hz)
theorem zhR {P : Finset ℕ} {g : ℕ → ℝ} {κ A z : ℝ}
    (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hd : zbL P g κ A z) (hz : 2 ≤ z) (N : ℕ)
    (hN : ∀ p ∈ P, (Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i : Fin N, brunMean (zbo P (Real.log z/8) i.val) g (i.val+1)) ≤
      zdE κ A*(∏ p ∈ P, (1-g p)) := by
  have hlog : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  have hL : 0 ≤ Real.log z/8 := by positivity
  have hLz : Real.log z/8 ≤ Real.log z := by linarith
  calc
    _ ≤ (∏ i : Fin N, ∏ p ∈ zbo P (Real.log z/8) i.val, (1-g p))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))) := by
      apply zhB
      · intro i p hp
        exact hg p (zdD _ _ _ hp)
      · intro i
        exact zhP hP hg hκ hA hd hz hL hLz i.val
    _ ≤ (Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p ∈ P, (1-g p)))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))) :=
      mul_le_mul_of_nonneg_right (zhS hP hg hκ hA hd hz N hN) (Real.exp_pos _).le
    _ = _ := by
      conv_rhs => rw [zdE,Real.exp_add]
      ring
theorem zkm : PublishedInputs.FordUpperSieveInput := by
  intro κ A hκ hA
  refine ⟨zdE κ A,Real.exp_pos _,?_⟩
  intro X _ P E w M z g hz hM hw hP hg hd
  have hlog : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  have hL : 0 ≤ Real.log z/8 := by positivity
  obtain ⟨N,hN⟩ := zjP (Real.log z/8)
  have hNP : ∀ p ∈ P, (Real.log z/8)/(2:ℝ)^N < Real.log p :=
    fun p hp => hN.trans_le (zer (hP p hp).1)
  have hpop := zhH P (fun i : Fin N => zbo P (Real.log z/8) i.val)
    (fun i => i.val+1) (zef P hL N)
    (fun i => zdD _ _ _) E w hw M z g
    (fun D hD => zhQ P hL (by linarith) (by linarith)
      (fun p hp => by exact_mod_cast (hP p hp).1.pos) N D hD)
  apply hpop.trans
  apply add_le_add _ le_rfl
  calc
    _ ≤ M*(zdE κ A*(∏ p ∈ P, (1-g p))) :=
      mul_le_mul_of_nonneg_left (zhR hP hg hκ.le hA hd hz N hNP) hM
    _ = _ := by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zlJ (N : ℕ) :
    (Icc 2 N).filter Nat.Prime = (Ioc 0 N).filter Nat.Prime := by
  ext p
  simp only [mem_filter,mem_Icc,mem_Ioc]
  constructor
  · rintro ⟨⟨hp,hN⟩,hprime⟩
    exact ⟨⟨by omega,hN⟩,hprime⟩
  · rintro ⟨⟨_,hN⟩,hprime⟩
    exact ⟨⟨hprime.two_le,hN⟩,hprime⟩
theorem zlF : PublishedInputs.PrimeReciprocalMertensInput := by
  refine ⟨Erdos970.Mertens.M,Real.log 4 + 6 + Erdos970.Mertens.E₁,?_,?_⟩
  · have hE := Erdos970.Mertens.E₁.nonneg
    positivity
  · intro x hx
    rw [zlJ]
    exact Erdos970.Mertens.E₂p.abs_le hx
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
def znm (A : Type*) : A × (ZMod 1)ˣ ≃ A where
  toFun := Prod.fst
  invFun a := (a, 1)
  left_inv a := by cases a with | mk a r => exact Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
noncomputable def zkZ {A : Type*} [DecidableEq A]
    (B : ℕ) (lower upper : A → ℝ) (n : ℕ) : Option A :=
  (zkY B 1 lower upper n).map (znm A)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def zft (m B : ℕ) (t L U : ℝ) (k : ℤ) :
    Finset (Fin (zbq m B)) :=
  zkz (zbq m B) (((k : ℝ)*t+L)/B) (((k : ℝ)*t+U)/B)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology ArithmeticFunction.Moebius
noncomputable def zmO (j q : ℕ) : ℝ :=
  if q.Coprime j then (μ q : ℝ)/(q.totient : ℝ)^2 else 0
noncomputable def zcm (j : ℕ) : ℝ :=
  (j : ℝ)/j.totient * ∑' q, zmO j q
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
noncomputable def zeX (m B : ℕ) :
    Fin m × Fin (zdk m B) ≃ Fin (zbq m B) := finProdFinEquiv
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
noncomputable def zkp (m B : ℕ) (t L U : ℝ) (S : Finset ℤ)
    (V : ℤ → Fin (zbq m B) → Fin (zbq m B) → ℝ)
    (i j : Fin (zbq m B)) : ℝ :=
  (B : ℝ)*∑ k ∈ S, if i ∈ zft m B t L U k ∧
    j ∈ zft m B t L U k then V k i j else 0
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology SchwartzMap
noncomputable def zjL (m B : ℕ) (t β : ℝ) (d : ℤ → ℝ)
    (w₁ w₂ w : ℝ → ℝ) (k : ℤ) (i j : Fin (zbq m B)) : ℝ :=
  let zi := Real.exp ((B : ℝ)*zdI (zbq m B) i)/Real.exp ((k : ℝ)*t)
  let zj := Real.exp ((B : ℝ)*zdI (zbq m B) j)/Real.exp ((k : ℝ)*t)
  d k*w₁ zi*w₂ zj*w (β*zi-β*zj)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zlx (m B : ℕ) (x : zaa B → Bool)
    (a : Fin m × Fin (zdk m B)) : ℝ :=
  zlj (zaa B)
    (zkZ B (zkx m (zdk m B))
      (zky m (zdk m B))) x a
noncomputable def zfW (m B : ℕ) (d : Fin m)
    (x : zaa B → Bool) : ℝ :=
  (∑ r : Fin (zdk m B), zlx m B x (d,r))/zdJ m
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zkw {D R : Type*} [Fintype R]
    (δ : ℝ) (K : D × R → D × R → ℝ) (d e : D) : ℝ :=
  δ^2*∑ r, ∑ s, K (d,r) (e,s)
noncomputable def zlr (m B : ℕ)
    (K : Fin (zbq m B) → Fin (zbq m B) → ℝ) :
    Fin m → Fin m → ℝ :=
  zkw (zdJ (zbq m B))
    (fun a b => K (zeX m B a) (zeX m B b))
noncomputable def zls (m B : ℕ)
    (K : Fin (zbq m B) → Fin (zbq m B) → ℝ)
    (x y : zaa B → Bool) : ℝ :=
  ∑ d, ∑ e, zlr m B K d e*
    zfW m B d x*zfW m B e y
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open scoped SchwartzMap
noncomputable def zgy : ContDiffBump (9/4 : ℝ) where
  rIn := 7/4
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
noncomputable def zey (n : ℕ) : 𝓢(ℝ,ℝ) :=
  (zgy.hasCompactSupport.mul_left (f := fun x : ℝ => x^n)).toSchwartzMap
    ((contDiff_id.pow n).mul zgy.contDiff)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology SchwartzMap
noncomputable def znA (P : MvPolynomial (Fin 4) ℝ)
    (d : Fin 4 →₀ ℕ) (m B j : ℕ) (c : ℕ → ℝ) (H : ℕ)
    (T t : ℝ) (S : Finset ℤ) (s r : ℤ → ℝ) :
    (zaa B → Bool) → (zaa B → Bool) → ℝ :=
  zls m B
    (zkp m B t (Real.log (1/4)) (Real.log (17/4)) S
      (zjL m B t (T/j)
        (fun k => (r k*(P.coeff d*(s k)^(d 3)))*
          ziD c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B))
        (zey (d 0)) (zey (d 1)) (zey (d 2))))
noncomputable def znz (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B j : ℕ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (H : (Fin 4 →₀ ℕ) → ℕ) (T t : ℝ) (S : Finset ℤ) (s r : ℤ → ℝ)
    (x y : zaa B → Bool) : ℝ :=
  ∑ d ∈ P.support, znA P d (m d) B j (c d) (H d) T t S s r x y
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zjD (L U : ℕ) : Finset ℤ :=
  (Ico L U).image (fun k => ((k+1 : ℕ) : ℤ))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zjE (B : ℕ) (T : ℝ) : ℕ :=
  ⌊((B : ℝ)+Real.log T)/Real.log 2⌋₊-1
noncomputable def zjF (B : ℕ) (T : ℝ) : ℕ :=
  ⌈(2*(B : ℝ)+Real.log T)/Real.log 2⌉₊+1
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def zfg (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B j : ℕ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (H : (Fin 4 →₀ ℕ) → ℕ) (T σ : ℝ) :
    (zaa B → Bool) → (zaa B → Bool) → ℝ :=
  znz P m B j c H T (Real.log 2)
    (zjD (zjE B T) (zjF B T))
    (fun _ => σ)
    (fun k => zaC (Real.log (Real.exp ((k : ℝ)*Real.log 2)/T)/B))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zeA {p : ℕ} [Fact p.Prime] (b j x : ZMod p) (hj : j ≠ 0) :
    b-j*x = 0 ↔ x = b/j := by
  rw [eq_div_iff hj]
  constructor <;> intro h <;> linear_combination -h
theorem znp
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (θ : ℕ → ℝ) (j b u v Z : ℕ),
      u ≤ v → 2 ≤ Z →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ 4 ≤ p ∧ ¬ p ∣ j ∧ ¬ p ∣ b) →
      (∀ p ∈ P, 0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ n ∈ Ico u v, ∏ p ∈ P,
        zah (θ p) 0 (n : ZMod p) *
          zah (θ p) 0 ((b : ZMod p) - j * n)) ≤
        C * ((v : ℝ) - u) * (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 2 +
          2 * (Z + 1 : ℝ) * (Z : ℝ) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := zfs hFord hM (by norm_num : 0 < (2 : ℕ))
  refine ⟨C, hC, ?_⟩
  intro P θ j b u v Z huv hZ hP hθ
  classical
  let : ∀ p : P, Fact p.val.Prime := fun p => ⟨(hP p.val p.property).1⟩
  let root : (p : P) → Fin 2 → ZMod p.val := fun p => ![0, (b : ZMod p.val) / (j : ZMod p.val)]
  let t : P → Fin 2 → ℝ := fun p _ => θ p.val
  have hroot (p : P) : (0 : ZMod p.val) ≠ (b : ZMod p.val) / (j : ZMod p.val) := by
    let : Fact p.val.Prime := ⟨(hP p.val p.property).1⟩
    have hb : (b : ZMod p.val) ≠ 0 := by simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using (hP p.val p.property).2.2.2.2
    have hj : (j : ZMod p.val) ≠ 0 := by simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using (hP p.val p.property).2.2.2.1
    exact (div_ne_zero hb hj).symm
  have heq (p : P) (x : ZMod p.val) : zbd (root p) (t p) x =
      zah (θ p.val) 0 x * zah (θ p.val) 0 ((b : ZMod p.val) - j * x) := by
    let : Fact p.val.Prime := ⟨(hP p.val p.property).1⟩
    have hj : (j : ZMod p.val) ≠ 0 := by simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using (hP p.val p.property).2.2.2.1
    change zbd ![0, (b : ZMod p.val) / (j : ZMod p.val)] (fun _ => θ p.val) x = _
    rw [zdN]
    congr 1
    by_cases hx : x = (b : ZMod p.val) / (j : ZMod p.val)
    · simp [zah, zeA _ _ _ hj, hx]
    · simp [zah, zeA _ _ _ hj, hx]
  have hmean (p : P) : (∑ x ∈ range p.val, zbd (root p) (t p) (x : ZMod p.val)) / p.val ≤
      (1 - (1 - θ p.val) / p.val) ^ 2 := by
    let : Fact p.val.Prime := ⟨(hP p.val p.property).1⟩
    have h := zgw (θ p.val) (0 : ZMod p.val)
      ((b : ZMod p.val) / (j : ZMod p.val)) (hroot p)
    rw [zgf] at h
    have hpoint (x : ZMod p.val) : zbd (root p) (t p) x =
        zah (θ p.val) 0 x * zah (θ p.val) ((b : ZMod p.val) / (j : ZMod p.val)) x := by
      exact zdN _ _ _ _
    simpa only [hpoint] using h
  have hh := hbound P root t u v Z huv hZ
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1, (hP p hp).2.2.1⟩)
    (fun p _ => hθ p.val p.property)
  simp_rw [heq] at hh
  have hprod : (∏ p : P, (∑ x ∈ range p.val, zbd (root p) (t p) (x : ZMod p.val)) / p.val) ≤
      (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 2 := by
    calc
      _ ≤ ∏ p : P, (1 - (1 - θ p.val) / p.val) ^ 2 := Finset.prod_le_prod
        (fun p _ => div_nonneg (sum_nonneg (fun x _ => by
          rw [heq]
          exact mul_nonneg (zbB _ _ (hθ p.val p.property).1)
            (zbB _ _ (hθ p.val p.property).1))) (Nat.cast_nonneg _))
        (fun p _ => hmean p)
      _ = _ := by rw [prod_pow, P.prod_coe_sort (fun p : ℕ => (1 - (1 - θ p) / p))]
  have hweight (n : ℕ) : (∏ p : P, zah (θ p.val) 0 (n : ZMod p.val) *
      zah (θ p.val) 0 ((b : ZMod p.val) - j * n)) =
      ∏ p ∈ P, zah (θ p) 0 (n : ZMod p) * zah (θ p) 0 ((b : ZMod p) - j * n) :=
    P.prod_coe_sort (fun p : ℕ => zah (θ p) 0 (n : ZMod p) *
      zah (θ p) 0 ((b : ZMod p) - j * n))
  simp_rw [hweight] at hh
  simp_rw [heq] at hprod
  refine hh.trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left hprod (mul_nonneg hC.le (sub_nonneg.mpr (by exact_mod_cast huv)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ziR (B Z b j n : ℕ) :
    zal B n * zal B (b - j * n) ≤ zap B ^ 2 *
      ∏ p ∈ zcg Z j b, zah (zaV (zab B) p) 0 (n : ZMod p) *
        zah (zaV (zab B) p) 0 ((b : ZMod p) - j * n) := by
  classical
  by_cases hn : j*n ≤ b
  ·
      let f := fun p => zah (zaV (zab B) p) 0 (n : ZMod p) *
        zah (zaV (zab B) p) 0 ((b : ZMod p) - j * n)
      have hf0 (p : ℕ) : 0 ≤ f p := mul_nonneg
        (zbB _ _ (zbe (zab B) p).1)
        (zbB _ _ (zbe (zab B) p).1)
      have hf1 (p : ℕ) : f p ≤ 1 := by
        have h := mul_le_mul (zdU (0 : ZMod p) n (zbe (zab B) p).2)
          (zdU (0 : ZMod p) ((b : ZMod p) - j * n) (zbe (zab B) p).2)
          (zbB _ _ (zbe (zab B) p).1) zero_le_one
        simpa only [mul_one] using h
      have hprod : (∏ p ∈ zbj Z, f p) ≤ ∏ p ∈ zcg Z j b, f p :=
        prod_le_prod_of_subset_of_le_one (filter_subset _ _) (fun p _ => hf0 p) (fun p _ _ => hf1 p)
      calc
        _ ≤ (zap B * zbS (zab B) Z n) *
            (zap B * zbS (zab B) Z (b - j * n)) :=
          mul_le_mul (zdK B Z n) (zdK B Z (b - j * n))
            (zaN _ _) (mul_nonneg (zbW _) (zdW _ _ _))
        _ = zap B ^ 2 * ∏ p ∈ zbj Z, f p := by
          simp only [zbS, f, prod_mul_distrib, Nat.cast_sub hn, Nat.cast_mul]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
  · rw [Nat.sub_eq_zero_of_le (by omega : b ≤ j*n),ziP,mul_zero]
    apply mul_nonneg (sq_nonneg _)
    exact prod_nonneg (fun p _ => mul_nonneg
      (zbB _ _ (zbe _ p).1)
      (zbB _ _ (zbe _ p).1))
theorem ziT
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {δ : ℝ} (hδ : 0 < δ) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop, ∀ j b u v : ℕ,
      j ≠ 0 → b ≠ 0 → (b : ℝ) ≤ Real.exp (κ * B) →
      Disjoint b.primeFactors (Nat.primesLE (zab B)) →
      u ≤ v → Real.exp (δ * B) ≤ (v : ℝ) - u →
      (∑ n ∈ Ico u v, zal B n * zal B (b - j * n)) ≤
        C * ((v : ℝ) - u) * zae 24 j := by
  classical
  obtain ⟨C, hC, hsieve⟩ := znp hFord hM
  obtain ⟨M, hM0, hnorm⟩ := zfb hM
    (by linarith : 0 < (δ / 8) / 2)
  refine ⟨C * M ^ 2 * Real.exp 1 + 1, by positivity, ?_⟩
  filter_upwards [zev (by linarith : 0 < δ / 8),
    zfu κ, zfa hδ,
    eventually_gt_atTop 1] with B hcut hgood herror hB
  intro j b u v hj hb hbsize hbrough huv hL
  let Z := zbs (δ / 8) B
  let P := zcg Z j b
  let θ := zaV (zab B)
  have hP (p : ℕ) (hp : p ∈ P) :
      p.Prime ∧ p ≤ Z ∧ 4 ≤ p ∧ ¬p ∣ j ∧ ¬p ∣ b := by
    obtain ⟨hpS, hpj, hpb⟩ := mem_filter.mp hp
    obtain ⟨hpZ, hp6⟩ := mem_filter.mp hpS
    obtain ⟨hpZ, hpp⟩ := Nat.mem_primesLE.mp hpZ
    exact ⟨hpp, hpZ, by omega, hpj, hpb⟩
  have hs := hsieve P θ j b u v Z huv hcut.1 hP (fun p _ => zbe _ p)
  have hg := hgood Z j b hj hb hbsize hbrough
  have hn := hnorm B Z hB hcut.2.1 hcut.2.2.1
  have hL0 : 0 ≤ (v : ℝ) - u := sub_nonneg.mpr (by exact_mod_cast huv)
  have hS0 : 0 ≤ zae 24 j := zero_le_one.trans (zbH (by norm_num) j)
  have hscaled : zap B ^ 2 * (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 2 ≤
      M ^ 2 * zae 24 j * Real.exp 1 := by
    calc
      _ ≤ zap B ^ 2 *
          (zbC (zab B) Z ^ 2 * zae 24 j * Real.exp 1) :=
        mul_le_mul_of_nonneg_left hg (sq_nonneg _)
      _ = (zap B * zbC (zab B) Z) ^ 2 *
          zae 24 j * Real.exp 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (zbW B) (zeu _ _)) hn 2) hS0)
        (Real.exp_pos _).le
  have herr := herror ((v : ℝ) - u) hL
  calc
    _ ≤ ∑ n ∈ Ico u v, zap B ^ 2 *
        ∏ p ∈ P, zah (θ p) 0 (n : ZMod p) *
          zah (θ p) 0 ((b : ZMod p) - j * n) :=
      sum_le_sum (fun n _ => ziR B Z b j n)
    _ = zap B ^ 2 * (∑ n ∈ Ico u v,
        ∏ p ∈ P, zah (θ p) 0 (n : ZMod p) *
          zah (θ p) 0 ((b : ZMod p) - j * n)) := by rw [mul_sum]
    _ ≤ zap B ^ 2 *
        (C * ((v : ℝ) - u) * (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 2 +
          2 * (Z + 1 : ℝ) * (Z : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ ≤ C * ((v : ℝ) - u) * (M ^ 2 * zae 24 j * Real.exp 1) + ((v : ℝ) - u) := by
      rw [mul_add]
      apply add_le_add (b := C * ((v : ℝ) - u) * (M ^ 2 * zae 24 j * Real.exp 1)) ?_ herr
      calc
        _ = C * ((v : ℝ) - u) * (zap B ^ 2 * (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hscaled (mul_nonneg hC.le hL0)
    _ ≤ C * ((v : ℝ) - u) * (M ^ 2 * zae 24 j * Real.exp 1) +
        ((v : ℝ) - u) * zae 24 j :=
      add_le_add le_rfl (le_mul_of_one_le_right hL0 (zbH (by norm_num) j))
    _ = _ := by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem znq
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) (κ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T q j b : ℕ,
      0 < T → Real.exp (δ*B) ≤ (q : ℝ) → T*q ≤ b → j ≠ 0 →
      (b : ℝ) ≤ Real.exp (κ*B) →
      Disjoint b.primeFactors (Nat.primesLE (zab B)) →
      (∑ c ∈ Ico q (4*q), if T*q ≤ b-j*c then
        (zal B c*zal B (b-j*c))/(b-j*c : ℕ) else 0) ≤
          K/(T : ℝ)*zae 24 j := by
  obtain ⟨K,hK,hbound⟩ := ziT hFord hM hδ κ
  refine ⟨3*K,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro T q j b hT hq hTb hj hbsize hbrough
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hqr : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) hq
  have hq0 : 0 < q := by exact_mod_cast hqr
  have hb : b ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.mul_pos hT hq0) hTb)
  have hlen : Real.exp (δ*B) ≤ (4*q : ℕ)-(q : ℝ) := by push_cast; linarith
  have hsum := hB j b q (4*q) hj hb hbsize hbrough (by omega) hlen
  have hden0 : (0 : ℝ) < (T : ℝ)*q := mul_pos hTr hqr
  calc
    _ ≤ (∑ c ∈ Ico q (4*q), zal B c*zal B (b-j*c))/((T : ℝ)*q) := by
      rw [sum_div]
      apply sum_le_sum
      intro c _
      split_ifs with hc
      · have hden : (T : ℝ)*q ≤ (b-j*c : ℕ) := by exact_mod_cast hc
        exact div_le_div_of_nonneg_left
          (mul_nonneg (zaN _ _) (zaN _ _)) hden0 hden
      · exact div_nonneg (mul_nonneg (zaN _ _)
          (zaN _ _)) hden0.le
    _ ≤ (K*((4*q : ℕ)-(q : ℝ))*zae 24 j)/((T : ℝ)*q) :=
      div_le_div_of_nonneg_right hsum hden0.le
    _ = _ := by push_cast; field_simp; ring
noncomputable def zdx (B T b j q : ℕ) : ℝ :=
  ∑ c ∈ Ico q (4*q), if T*q ≤ b-j*c ∧ (b-j*c : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) then
    zbO (zaa B) (1/2) (b-j*c)*zal B c else 0
theorem zmn
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) (κ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T q j b : ℕ,
      0 < T → Real.exp (δ*B) ≤ (q : ℝ) → T*q ≤ b → j ≠ 0 →
      (b : ℝ) ≤ Real.exp (κ*B) →
      Disjoint b.primeFactors (Nat.primesLE (zab B)) →
      zdx B T b j q ≤ K/((B : ℝ)*T)*zae 24 j := by
  obtain ⟨K,hK,harmonic⟩ := znq hFord hM hδ κ
  obtain ⟨D,hD,hdom⟩ := zfZ hM
  refine ⟨D*K,by positivity,?_⟩
  filter_upwards [harmonic,hdom,eventually_gt_atTop 0] with B hB hmass hB0
  intro T q j b hT hq hTb hj hbsize hbrough
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB0
  have hq0 : 0 < q := by exact_mod_cast lt_of_lt_of_le (Real.exp_pos _) hq
  have hs := hB T q j b hT hq hTb hj hbsize hbrough
  have hpoint (c : ℕ) : (if T*q ≤ b-j*c ∧ (b-j*c : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) then
      zbO (zaa B) (1/2) (b-j*c)*zal B c else 0) ≤
      D/(B : ℝ)*(if T*q ≤ b-j*c then
        zal B c*zal B (b-j*c)/(b-j*c : ℕ) else 0) := by
    by_cases hc : T*q ≤ b-j*c
    · by_cases ha : (b-j*c : ℕ) ≤ Real.exp ((16/5 : ℝ)*B)
      · simp only [hc,ha,and_self,ite_true]
        have hh := mul_le_mul_of_nonneg_right (hmass (b-j*c)
          (lt_of_lt_of_le (Nat.mul_pos hT hq0) hc) ha) (zaN B c)
        exact hh.trans_eq (by ring)
      · simp only [hc,ha,and_false,ite_false,ite_true]
        exact mul_nonneg (div_nonneg hD.le hBr.le)
          (div_nonneg (mul_nonneg (zaN _ _) (zaN _ _))
            (Nat.cast_nonneg _))
    · simp only [hc,false_and,ite_false,mul_zero,le_refl]
  calc
    _ ≤ ∑ c ∈ Ico q (4*q), D/(B : ℝ)*(if T*q ≤ b-j*c then
        zal B c*zal B (b-j*c)/(b-j*c : ℕ) else 0) :=
      sum_le_sum (fun c _ => hpoint c)
    _ = D/(B : ℝ)*(∑ c ∈ Ico q (4*q), if T*q ≤ b-j*c then
        zal B c*zal B (b-j*c)/(b-j*c : ℕ) else 0) := (mul_sum _ _ _).symm
    _ ≤ D/(B : ℝ)*(K/(T : ℝ)*zae 24 j) :=
      mul_le_mul_of_nonneg_left hs (div_nonneg hD.le hBr.le)
    _ = _ := by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def zcx (B T b j q a : ℕ) : ℝ :=
  ∑ c ∈ Ico q (4*q), if a = b-j*c ∧ T*q ≤ a ∧ (a : ℝ) ≤ Real.exp ((16/5 : ℝ)*B)
    then zal B c else 0
theorem zgj (B T b j q a : ℕ) :
    0 ≤ zcx B T b j q a := by
  apply sum_nonneg
  intro c _
  split_ifs
  · exact zaN _ _
  · rfl
theorem zmo {B T b j q a c : ℕ}
    (hc : c ∈ Ico q (4*q)) (ha : a = b-j*c) (hmin : T*q ≤ a)
    (hsize : (a : ℝ) ≤ Real.exp ((16/5 : ℝ)*B)) :
    zal B c ≤ zcx B T b j q a := by
  unfold zcx
  have h := single_le_sum (s := Ico q (4*q))
    (f := fun d => if a = b-j*d ∧ T*q ≤ a ∧ (a : ℝ) ≤ Real.exp ((16/5 : ℝ)*B)
      then zal B d else 0)
    (fun d _ => by split_ifs; exact zaN _ _; rfl) hc
  rw [if_pos ⟨ha, hmin, hsize⟩] at h
  exact h
theorem zmp (B T b j q : ℕ) :
    (∑ A ∈ (zaa B).powerset,
      zac (zaa B) (fun p => (1/2 : ℝ)/p) A*
        zcx B T b j q (∏ p ∈ A, p)) =
      zdx B T b j q := by
  unfold zcx zdx
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  by_cases hs : T*q ≤ b-j*c ∧ (b-j*c : ℕ) ≤ Real.exp ((16/5 : ℝ)*B)
  · rw [if_pos hs]
    unfold zbO
    rw [sum_mul]
    apply sum_congr rfl
    intro A _
    by_cases ha : (∏ p ∈ A, p) = b-j*c
    · rw [ha]
      simp only [eq_self,true_and,hs,ite_true]
    · simp only [ha,false_and,ite_false,mul_zero,zero_mul]
  · rw [if_neg hs]
    apply sum_eq_zero
    intro A _
    by_cases ha : (∏ p ∈ A, p) = b-j*c
    · rw [ha]
      simp only [eq_self,true_and,hs,ite_false,mul_zero]
    · simp only [ha,false_and,ite_false,mul_zero]
theorem zkC {B L : ℕ} {τ C : ℝ}
    (hB : 1 < B) (T b j q : ℕ) :
    (∑ S ∈ (zaa B).powerset,
      zac (zaa B) (fun p => 1/(p : ℝ)) S*
      ∑ A ∈ zao B L τ C S,
        zaq B L τ C (∏ p ∈ A, p)*
          zaw B L τ C (S \ A)*
            zcx B T b j q (∏ p ∈ A, p)) ≤
      (B : ℝ)*zdx B T b j q := by
  simpa only [zmp] using
    zfy (L := L) (τ := τ) (C := C) hB
      (fun A => zcx B T b j q (∏ p ∈ A, p))
      (fun A _ => zgj B T b j q _)
noncomputable def zbG (B T b j a : ℕ) : ℝ :=
  if zco B T b then
    zcx B T b j (zbr T b) a else 0
theorem zmt (B T b j a : ℕ) :
    0 ≤ zbG B T b j a := by
  unfold zbG
  split_ifs
  · exact zgj _ _ _ _ _ _
  · rfl
theorem zmr {B T b j a c : ℕ}
    (hB : 10 ≤ B) (hT : 0 < T) (hTs : (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B))
    (hc : 0 < c) (hlog : (B : ℝ) ≤ Real.log c) (hlog' : Real.log c ≤ 2*B)
    (hlo : T*c ≤ b) (hhi : b ≤ 2*T*c) (ha : b = a+j*c) (hsmall : T*c ≤ a) :
    zal B c ≤ zbG B T b j a := by
  have hw : zco B T b := ⟨c,hc,hlog,hlog',hlo,hhi⟩
  have hscale := zdM (by omega) hT hc hlog hlo hhi
  unfold zbG
  rw [if_pos hw]
  apply zmo hscale.2.1
  · omega
  · exact (Nat.mul_le_mul_left T (mem_Ico.mp hscale.2.1).1).trans hsmall
  · have hab : (a : ℝ) ≤ b := by exact_mod_cast (by omega : a ≤ b)
    exact hab.trans (zdL hB hTs hw)
theorem zms
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T b j : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → j ≠ 0 →
      Disjoint b.primeFactors (Nat.primesLE (zab B)) →
      (∑ S ∈ (zaa B).powerset,
        zac (zaa B) (fun p => 1/(p : ℝ)) S*
        ∑ A ∈ zao B L τ C S,
          zaq B L τ C (∏ p ∈ A, p)*
            zaw B L τ C (S \ A)*
              zbG B T b j (∏ p ∈ A, p)) ≤
        K/(T : ℝ)*zae 24 j := by
  obtain ⟨K,hK,hbound⟩ := zmn hFord hM
    (show (0 : ℝ) < 1/2 by norm_num) (16/5)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 10] with B hmass hB
  intro L T b j τ C hT hTs hj hbrough
  by_cases hw : zco B T b
  · have hwcopy := hw
    obtain ⟨c,hc,hlog,_,hlo,hhi⟩ := hwcopy
    have hscale := zdM (by omega) hT hc hlog hlo hhi
    have hbsize := zdL hB hTs hw
    simp only [zbG,hw,ite_true]
    calc
      _ ≤ (B : ℝ)*zdx B T b j (zbr T b) :=
        zkC (by omega) T b j _
      _ ≤ (B : ℝ)*(K/((B : ℝ)*T)*zae 24 j) :=
        mul_le_mul_of_nonneg_left
          (hmass T _ j b hT hscale.1 hscale.2.2 hj hbsize hbrough) (Nat.cast_nonneg B)
      _ = _ := by
        have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
        field_simp
  · simp only [zbG,hw,ite_false,mul_zero,sum_const_zero]
    exact mul_nonneg (div_nonneg hK.le (Nat.cast_nonneg T))
      ((zbH (by norm_num) j).trans' zero_le_one)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def zcy (B L T j : ℕ) (τ C : ℝ) (S R : Finset ℕ) : ℝ :=
  zaH B L τ C/(B : ℝ)*
    ∑ A ∈ zao B L τ C S, zaA B L τ C S A*
      ∑ D ∈ zao B L τ C R, zaA B L τ C R D*
        zbG B T (∏ p ∈ A, p) j (∏ p ∈ D, p)
theorem zmq
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T j : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → j ≠ 0 →
      ∀ S ⊆ zaa B,
      zai (zax B)
        (fun R => zcy B L T j τ C S R.val) ≤
          K/(T : ℝ)*zae 24 j := by
  classical
  obtain ⟨D,hD,hsecond⟩ := zms hFord hM
  obtain ⟨K,hK,hroot⟩ := zfx hM
  refine ⟨K*D,by positivity,?_⟩
  filter_upwards [hsecond,hroot,eventually_gt_atTop 1] with B hsecond hroot hB
  intro L T j τ C hT hTs hj S hS
  have hm := zcU B L τ C
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hD0 : 0 ≤ D/(T : ℝ)*zae 24 j :=
    mul_nonneg (div_nonneg hD.le (Nat.cast_nonneg T))
      (zero_le_one.trans (zbH (by norm_num) j))
  have hfixed (A : Finset ℕ) (hA : A ∈ zao B L τ C S) :
      (∑ R ∈ (zaa B).powerset,
        zac (zaa B) (fun p => 1/(p : ℝ)) R*
        ∑ E ∈ zao B L τ C R, zaA B L τ C R E*
          zbG B T (∏ p ∈ A, p) j (∏ p ∈ E, p)) ≤
      D/(T : ℝ)*zae 24 j := by
    have hAsub := (zcw.mp hA).1.trans hS
    have hr : Disjoint (∏ p ∈ A, p).primeFactors (Nat.primesLE (zab B)) := by
      rw [Nat.primeFactors_prod (fun p hp => zbm B p (hAsub hp))]
      exact zeb hAsub
    exact hsecond L T _ j τ C hT hTs hj hr
  have he : zai (zax B)
      (fun R => zcy B L T j τ C S R.val) =
      zaH B L τ C/(B : ℝ)*
      ∑ A ∈ zao B L τ C S, zaA B L τ C S A*
        ∑ R ∈ (zaa B).powerset,
          zac (zaa B) (fun p => 1/(p : ℝ)) R*
          ∑ E ∈ zao B L τ C R, zaA B L τ C R E*
            zbG B T (∏ p ∈ A, p) j (∏ p ∈ E, p) := by
    unfold zai zax
    change (∑ R : (zaa B).powerset,
      (fun R : Finset ℕ => zac (zaa B) (fun p => 1/(p : ℝ)) R*
        zcy B L T j τ C S R) R.val) = _
    calc
      _ = ∑ R ∈ (zaa B).powerset,
          zac (zaa B) (fun p => 1/(p : ℝ)) R*
            zcy B L T j τ C S R := sum_coe_sort _ _
      _ = _ := by
        unfold zcy
        simp_rw [mul_left_comm (zac _ _ _) (zaH _ _ _ _/(B : ℝ)),← mul_sum]
        congr 1
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro A _
        apply sum_congr rfl
        intro R _
        apply sum_congr rfl
        intro E _
        ring
  rw [he]
  calc
    _ ≤ zaH B L τ C/(B : ℝ)*
        ∑ A ∈ zao B L τ C S, zaA B L τ C S A*
          (D/(T : ℝ)*zae 24 j) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hm hBpos.le)
      exact sum_le_sum (fun A hA => mul_le_mul_of_nonneg_left (hfixed A hA)
        (zbX _ _ _ _ _ _))
    _ = zaH B L τ C/(B : ℝ)*
        ((∑ A ∈ zao B L τ C S, zaA B L τ C S A)*
          (D/(T : ℝ)*zae 24 j)) := by rw [sum_mul]
    _ ≤ zaH B L τ C/(B : ℝ)*
        ((B : ℝ)*(D/(T : ℝ)*zae 24 j)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (zfm hB hS) hD0) (div_nonneg hm hBpos.le)
    _ = zaH B L τ C*(D/(T : ℝ)*zae 24 j) := by field_simp
    _ ≤ K*(D/(T : ℝ)*zae 24 j) := mul_le_mul_of_nonneg_right (hroot L τ C) hD0
    _ = _ := by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zik {M B L T H : ℕ} {τ C : ℝ}
    (S : Fin M → Finset ℕ) (χ : zad M → ℝ)
    (hB : 10 ≤ B) (hT : 0 < T) (hTs : (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B))
    {e : zad M} (he : zcn B L T H τ C e)
    (hχ : χ e ≤ 1) :
    zar B L τ C S χ e ≤
      zaH B L τ C/(B : ℝ)*
        (zaA B L τ C (S e.1.2) e.2.2*
          (zaA B L τ C (S e.1.1) e.2.1*
            zbG B T (zbf e) (zct e) (zau e))) := by
  obtain ⟨_,_,_,hc,hrel,_,_,_,_,_,hclo,hchi,hblo,_,halo,hahi⟩ := he
  have ht := (zgg B L τ C (zam e)).trans
    (zmr hB hT hTs hc hclo hchi halo hahi hrel hblo)
  let d := zaH B L τ C/(B : ℝ)*
    (zaA B L τ C (S e.1.1) e.2.1*
      zaA B L τ C (S e.1.2) e.2.2)
  have hd : 0 ≤ d := mul_nonneg
    (div_nonneg (zcU _ _ _ _) (Nat.cast_nonneg B))
    (mul_nonneg (zbX _ _ _ _ _ _) (zbX _ _ _ _ _ _))
  have hreg := zbQ B L τ C (zam e)
  calc
    _ = (d*zaq B L τ C (zam e))*χ e := by
      rw [zdh]
      dsimp [d,zaA,zau,zbf]
      ring
    _ ≤ d*zaq B L τ C (zam e) :=
      mul_le_of_le_one_right (mul_nonneg hd hreg) hχ
    _ ≤ d*zbG B T (zbf e) (zct e) (zau e) :=
      mul_le_mul_of_nonneg_left ht hd
    _ = _ := by dsimp [d]; ring
theorem zkS {M B L T H : ℕ} {τ C : ℝ}
    (S : Fin M → Finset ℕ) (χ : zad M → ℝ)
    (hB : 10 ≤ B) (hT : 0 < T) (hTs : (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B))
    (hχ : ∀ e, χ e ≤ 1) (i k : Fin M) (hik : i < k) :
    zaj B L T H M τ C S χ i k ≤
      zcy B L T (k.val-i.val) τ C (S k) (S i) := by
  classical
  rw [zdt B L T H τ C S χ i k hik]
  unfold zcy
  rw [sum_comm]
  simp_rw [mul_sum]
  apply sum_le_sum
  intro A _
  apply sum_le_sum
  intro D _
  split_ifs with he
  · exact zik S χ hB hT hTs he (hχ _)
  · exact mul_nonneg
      (div_nonneg (zcU _ _ _ _) (Nat.cast_nonneg B))
      (mul_nonneg (zbX _ _ _ _ _ _)
        (mul_nonneg (zbX _ _ _ _ _ _)
          (zmt _ _ _ _ _)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology
theorem zkW
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T H M : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      ∀ (S : Fin M → Finset ℕ) (χ : zad M → ℝ),
      (∀ e, χ e ≤ 1) → ∀ i k : Fin M, i < k → S k ⊆ zaa B →
      zai (zax B)
        (fun R => zaj B L T H M τ C (Function.update S i R.val) χ i k) ≤
          K/(T : ℝ)*zae 24 (k.val-i.val) := by
  classical
  obtain ⟨K,hK,hbound⟩ := zmq hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 10] with B hbound hB
  intro L T H M τ C hT hTs S χ hχ i k hik hSk
  have hik' : k ≠ i := (ne_of_lt hik).symm
  have hi : i.val < k.val := hik
  calc
    _ ≤ zai (zax B)
        (fun R => zcy B L T (k.val-i.val) τ C (S k) R.val) := by
      apply zdo _ (zcG B)
      intro R
      simpa only [Function.update_of_ne hik',Function.update_self] using
        zkS (L := L) (H := H) (τ := τ) (C := C) (Function.update S i R.val) χ hB hT hTs hχ i k hik
    _ ≤ _ := hbound L T _ τ C hT hTs (by omega) (S k) hSk
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem zdO (B L T H M : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : zad M → ℝ) (i k : Fin M) :
    zaj B L T H M τ C S χ i k =
      zaj B L T H M τ C S χ k i := by
  unfold zaj zaR
  apply sum_congr rfl
  intro e _
  dsimp only
  split_ifs <;> simp_all
theorem zeo (B L T H M : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : zad M → ℝ) (i : Fin M) :
    zaj B L T H M τ C S χ i i = 0 := by
  unfold zaj zaR
  apply sum_eq_zero
  intro e _
  have hord := (zcW.mp e.property).2.1
  dsimp only
  by_cases hi : i = e.val.1.1 <;> by_cases hk : i = e.val.1.2
  · have hh : e.val.1.1 = e.val.1.2 := hi.symm.trans hk
    rw [hh] at hord
    exact False.elim (lt_irrefl _ hord)
  all_goals simp [hi,hk,ne_of_lt hord,Ne.symm (ne_of_lt hord)]
theorem zkV (B L T H M : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : zad M → ℝ)
    (hχ : ∀ e, 0 ≤ χ e) (i k : Fin M) :
    0 ≤ zaj B L T H M τ C S χ i k := by
  unfold zaj
  apply zeT
  intro e
  exact zdi B L τ C S χ hχ e.val
theorem zfJ {B L T H M : ℕ} {τ C : ℝ}
    (S R : Fin M → Finset ℕ) (χ : zad M → ℝ)
    (i k : Fin M) (hi : S i = R i) (hk : S k = R k) :
    zaj B L T H M τ C S χ i k =
      zaj B L T H M τ C R χ i k := by
  have hf (i k : Fin M) (hik : i < k) (hi : S i = R i) (hk : S k = R k) :
      zaj B L T H M τ C S χ i k =
        zaj B L T H M τ C R χ i k := by
    rw [zdt B L T H τ C S χ i k hik,
      zdt B L T H τ C R χ i k hik]
    simp_rw [zdh]
    rw [hi,hk]
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact hf i k hik hi hk
  · rw [zeo,zeo]
  · rw [zdO B L T H M τ C S χ,
      zdO B L T H M τ C R χ]
    exact hf k i hki hk hi
noncomputable def zbF (B L T H M : ℕ) (τ C : ℝ)
    (χ : zad M → ℝ) (i k : Fin M) (a b : Finset ℕ) : ℝ :=
  zaj B L T H M τ C (Function.update (fun _ => a) k b) χ i k
theorem zio (B L T H M : ℕ) (τ C : ℝ)
    (χ : zad M → ℝ) (S : Fin M → Finset ℕ) (i k : Fin M) :
    zbF B L T H M τ C χ i k (S i) (S k) =
      zaj B L T H M τ C S χ i k := by
  apply zfJ
  · by_cases h : i = k <;> simp [h]
  · simp
theorem zdj (B L T H M : ℕ) (τ C : ℝ)
    (χ : zad M → ℝ) (i : Fin M) (a b : Finset ℕ) :
    zbF B L T H M τ C χ i i a b = 0 :=
  zeo _ _ _ _ _ _ _ _ _ _
theorem zip (B L T H M : ℕ) (τ C : ℝ)
    (χ : zad M → ℝ) (i k : Fin M) (a b : Finset ℕ) :
    zbF B L T H M τ C χ i k a b =
      zbF B L T H M τ C χ k i b a := by
  by_cases h : i = k
  · subst k
    rw [zdj,zdj]
  · unfold zbF
    rw [zdO]
    apply zfJ <;> simp [h,Ne.symm h]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zaS {M : ℕ} (B T : ℕ) (δ σ : ℝ)
    (e : zad M) : ℝ :=
  zcC (zbM B) (zbh T) e*
    zaG δ σ ((zau e : ℝ)/(T*zam e))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def zgo (B : ℕ)
    (K : (zaa B → Bool) → (zaa B → Bool) → ℝ)
    (S R : Finset ℕ) : ℝ :=
  K (fun p => decide (p.val ∈ S)) (fun p => decide (p.val ∈ R))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zfe (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L j : ℕ) (τ C : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (H : (Fin 4 →₀ ℕ) → ℕ) (T σ : ℝ)
    (S R : Finset ℕ) : ℝ :=
  (zaH B L τ C*(zcm j/(j : ℝ)))*
    zgo B (fun x y => zfg P m B j c H T σ y x) S R
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem zim
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T H M : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      ∀ χ : zad M → ℝ, (∀ e, χ e ≤ 1) →
      ∀ i k : Fin M, i ≠ k → ∀ a ⊆ zaa B,
      zai (zax B)
        (fun R => zbF B L T H M τ C χ i k a R.val) ≤
          K/(T : ℝ)*zae 24 (Nat.dist i.val k.val) := by
  obtain ⟨K₁,hK₁,hf⟩ := zkR hFord hM
  obtain ⟨K₂,hK₂,hr⟩ := zkW hFord hM
  refine ⟨K₁+K₂,add_pos hK₁ hK₂,?_⟩
  filter_upwards [hf,hr] with B hf hr
  intro L T H M τ C hT hTs χ hχ i k hik a ha
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hs : 0 ≤ zae 24 (Nat.dist i.val k.val) :=
    zero_le_one.trans (zbH (by norm_num) _)
  rcases lt_or_gt_of_ne hik with hik | hki
  · have hh := hf L T H M τ C hT hTs (fun _ => a) χ hχ i k hik ha
    change zai (zax B)
      (fun R => zbF B L T H M τ C χ i k a R.val) ≤ _ at hh
    rw [Nat.dist_eq_sub_of_le hik.le]
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · apply div_le_div_of_nonneg_right _ hTr.le
      linarith
    · simpa only [Nat.dist_eq_sub_of_le hik.le] using hs
  · have hh := hr L T H M τ C hT hTs (fun _ => a) χ hχ k i hki ha
    have he : (fun R : (zaa B).powerset =>
        zbF B L T H M τ C χ i k a R.val) =
        (fun R => zaj B L T H M τ C
          (Function.update (fun _ => a) k R.val) χ k i) := by
      funext R
      exact zdO _ _ _ _ _ _ _ _ _ _ _
    rw [he,Nat.dist_eq_sub_of_le_right hki.le]
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · apply div_le_div_of_nonneg_right _ hTr.le
      linarith
    · simpa only [Nat.dist_eq_sub_of_le_right hki.le] using hs
theorem ziq {B L T H M : ℕ} {τ C : ℝ}
    (χ : zad M → ℝ) (i k : Fin M) (a b : Finset ℕ)
    (hfar : T ≤ Nat.dist i.val k.val) :
    zbF B L T H M τ C χ i k a b = 0 := by
  rcases lt_trichotomy i k with hik | rfl | hki
  · rw [Nat.dist_eq_sub_of_le hik.le] at hfar
    exact zfI _ _ _ _ hik hfar
  · exact zdj _ _ _ _ _ _ _ _ _ _ _
  · rw [zip]
    rw [Nat.dist_eq_sub_of_le_right hki.le] at hfar
    exact zfI _ _ _ _ hki hfar
theorem zhc {M : ℕ} (i : Fin M) (T : ℕ) :
    (∑ k : Fin M, if k < i ∧ i.val-k.val < T then zae 24 (i.val-k.val) else 0) ≤
      Real.exp 24*(T : ℝ) := by
  let I : Finset (Fin M) := univ.filter (fun k => k < i ∧ i.val-k.val < T)
  have hinj : Set.InjOn (fun k : Fin M => i.val-k.val) I := by
    intro k hk l hl he
    have hk' : k.val < i.val := (mem_filter.mp hk).2.1
    have hl' : l.val < i.val := (mem_filter.mp hl).2.1
    apply Fin.ext
    dsimp only at he
    omega
  have hsub : I.image (fun k => i.val-k.val) ⊆ Ioc 0 T := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    have hk := (mem_filter.mp hk).2
    have hik : k.val < i.val := hk.1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ k ∈ I, zae 24 (i.val-k.val) := (sum_filter _ _).symm
    _ = ∑ j ∈ I.image (fun k => i.val-k.val), zae 24 j := (sum_image hinj).symm
    _ ≤ ∑ j ∈ Ioc 0 T, zae 24 j := sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => zero_le_one.trans (zbH (by norm_num) j))
    _ ≤ _ := by
      simpa only [pow_one,Nat.cast_one,Nat.sub_self,pow_zero,one_mul,mul_one] using
        zgm (by norm_num : (0 : ℝ) ≤ 24) 1 T
theorem zju {M : ℕ} (i : Fin M) (T : ℕ) :
    (∑ k : Fin M, if i ≠ k ∧ Nat.dist i.val k.val < T then
      zae 24 (Nat.dist i.val k.val) else 0) ≤ 2*Real.exp 24*(T : ℝ) := by
  have he (k : Fin M) :
      (if i ≠ k ∧ Nat.dist i.val k.val < T then zae 24 (Nat.dist i.val k.val) else 0) =
      (if i < k ∧ k.val-i.val < T then zae 24 (k.val-i.val) else 0) +
      (if k < i ∧ i.val-k.val < T then zae 24 (i.val-k.val) else 0) := by
    rcases lt_trichotomy i k with h | rfl | h
    · simp [h,ne_of_lt h,not_lt_of_ge h.le,Nat.dist_eq_sub_of_le h.le]
    · simp
    · simp [h,Ne.symm (ne_of_lt h),not_lt_of_ge h.le,Nat.dist_eq_sub_of_le_right h.le]
  simp_rw [he]
  rw [sum_add_distrib]
  have hf := zko i T
  have hb := zhc i T
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def zfi (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M : ℕ) (τ C : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ)
    (i k : Fin M) (a b : (zaa B).powerset) : ℝ :=
  if i < k then
    if H < k.val-i.val ∧ k.val-i.val < T then
      zfe P m B L (k.val-i.val) τ C c D T σ a.val b.val else 0
  else if k < i then
    if H < i.val-k.val ∧ i.val-k.val < T then
      zfe P m B L (i.val-k.val) τ C c D T σ b.val a.val else 0
  else 0
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zea : ∀ᶠ B : ℕ in atTop,
    0 < zag B ∧
    (zag B : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) ∧
    zag B ≤ zab B ∧
    (zag B : ℝ) ≤ (B : ℝ)^2 ∧
    Real.log (zag B) ≤ (B : ℝ)/10 ∧
    (B : ℝ)^(32/100 : ℝ)/2 ≤ zag B := by
  filter_upwards [zgD,zcO,
    zdZ 1,eventually_ge_atTop 1] with B hv hc hs hB
  have hs' : zag B ≤ B^2 := by simpa using hs
  have hcut : B^2 ≤ zab B :=
    pow_le_pow_right₀ hB (by norm_num : 2 ≤ 1000)
  refine ⟨hv.1,hv.2,hs'.trans hcut,by exact_mod_cast hs',?_,?_⟩
  · have hlog := Real.log_le_log (by exact_mod_cast hv.1) hv.2
    rw [Real.log_exp] at hlog
    convert! hlog using 1
    ring
  · convert! hc.2.1 using 1
    norm_num
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem zin
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T H M : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      ∀ χ : zad M → ℝ, (∀ e, χ e ≤ 1) →
      ∀ i : Fin M, ∀ a ⊆ zaa B,
      (∑ k : Fin M, zai (zax B)
        (fun R => zbF B L T H M τ C χ i k a R.val)) ≤ K := by
  obtain ⟨K,hK,hbound⟩ := zim hFord hM
  refine ⟨2*K*Real.exp 24,by positivity,?_⟩
  filter_upwards [hbound] with B hbound
  intro L T H M τ C hT hTs χ hχ i a ha
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  calc
    _ ≤ ∑ k : Fin M, if i ≠ k ∧ Nat.dist i.val k.val < T then
        K/(T : ℝ)*zae 24 (Nat.dist i.val k.val) else 0 := by
      apply sum_le_sum
      intro k _
      by_cases hik : i = k
      · subst k
        simp only [zdj,zai,mul_zero,sum_const_zero,
          ne_eq,not_true_eq_false,false_and,ite_false,le_refl]
      · by_cases hfar : T ≤ Nat.dist i.val k.val
        · simp only [ziq χ i k a _ hfar,zai,
            mul_zero,sum_const_zero,not_lt.mpr hfar,and_false,ite_false,le_refl]
        · rw [if_pos ⟨hik,Nat.lt_of_not_ge hfar⟩]
          exact hbound L T H M τ C hT hTs χ hχ i k hik a ha
    _ = K/(T : ℝ)*(∑ k : Fin M, if i ≠ k ∧ Nat.dist i.val k.val < T then
        zae 24 (Nat.dist i.val k.val) else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      split_ifs <;> simp only [mul_zero]
    _ ≤ K/(T : ℝ)*(2*Real.exp 24*T) :=
      mul_le_mul_of_nonneg_left (zju i T) (div_nonneg hK.le hTr.le)
    _ = _ := by field_simp
noncomputable def zcJ (B L T H M : ℕ) (τ C : ℝ)
    (χ : zad M → ℝ) (i k : Fin M)
    (a b : (zaa B).powerset) : ℝ :=
  zbF B L T H M τ C χ i k a.val b.val
theorem zfK (B L T H M : ℕ) (τ C : ℝ)
    (χ : zad M → ℝ)
    (S : Fin M → (zaa B).powerset) (i k : Fin M) :
    zdT (zcJ B L T H M τ C χ) S i k =
      zaj B L T H M τ C (fun i => (S i).val) χ i k :=
  zio B L T H M τ C χ (fun i => (S i).val) i k
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical PublishedInputs
noncomputable def zjk (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M : ℕ) (τ C w : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ)
    (i k : Fin M) (a b : (zaa B).powerset) : ℝ :=
  zcJ B L T H M τ C (zaS B T w σ) i k a b-
    zfi P m B L T H M τ C c D σ i k a b
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def zff (F : ℕ → ℝ)
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
    (B L j : ℕ) (τ C : ℝ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D : (Fin 4 →₀ ℕ) → ℕ) (T σ : ℝ) (S R : Finset ℕ) : ℝ :=
  (zaH B L τ C*(F j/(j : ℝ)))*
    zgo B (fun x y => zfg P m B j c D T σ y x) S R
noncomputable def zjl (F : ℕ → ℝ)
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
    (B L T H M : ℕ) (τ C : ℝ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ)
    (i k : Fin M) (a b : (zaa B).powerset) : ℝ :=
  if i < k then
    if H < k.val-i.val ∧ k.val-i.val < T then
      zff F P m B L (k.val-i.val) τ C c D T σ a.val b.val else 0
  else if k < i then
    if H < i.val-k.val ∧ i.val-k.val < T then
      zff F P m B L (i.val-k.val) τ C c D T σ b.val a.val else 0
  else 0
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem zfE {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → ι → ℝ) (s t : ι → Bool) :
    |zas K (fun i => cutSign (s i)) (fun i => cutSign (t i))| ≤ zcI K :=
  le_sup' (fun st : (ι → Bool) × (ι → Bool) =>
    |zas K (fun i => cutSign (st.1 i)) (fun i => cutSign (st.2 i))|) (mem_univ (s,t))
theorem zkL {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K L : ι → ι → ℝ) :
    zaE (fun i k => K i k+L i k) ≤ zaE K+zaE L := by
  unfold zaE
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply zfF
  intro s t
  have he : zas (fun i k => K i k+L i k) (fun i => cutSign (s i)) (fun i => cutSign (t i)) =
      zas K (fun i => cutSign (s i)) (fun i => cutSign (t i))+
        zas L (fun i => cutSign (s i)) (fun i => cutSign (t i)) := by
    simp [zas,add_mul,sum_add_distrib]
  rw [he]
  exact (abs_add_le _ _).trans
    (add_le_add (zfE K s t) (zfE L s t))
theorem zen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K A L : ι → ι → ℝ) :
    zaE (fun i k => K i k-L i k) ≤
      zaE (fun i k => K i k-A i k)+zaE (fun i k => A i k-L i k) := by
  convert! zkL (fun i k => K i k-A i k) (fun i k => A i k-L i k) using 1
  congr 1
  funext i k
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem zkJ {M : ℕ} (hM : 0 < M)
    (K : Fin M → Fin M → ℝ) {C : ℝ} (hentry : ∀ i k, |K i k| ≤ C) :
    zcj K ≤ (M : ℝ)*C := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  unfold zcj
  simp only [Fintype.card_fin]
  apply (div_le_iff₀ hMr).mpr
  exact (sum_le_sum (fun i _ => sum_le_sum (fun k _ => hentry i k))).trans_eq (by simp; ring)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem zge {q : ℕ} [NeZero q]
    (f : ZMod q → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ a, |f a| ≤ C) (N : ℕ) :
    |(∑ n ∈ range N, f n) - (N : ℝ)*((∑ a, f a)/(q : ℝ))| ≤ (q : ℝ)*C := by
  by_cases hN : N = 0
  · simp only [hN,range_zero,sum_empty,Nat.cast_zero,zero_mul,sub_self,abs_zero]
    positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  let fc : ZMod q → ℂ := fun a => f a
  have hfc : ‖fc‖ ≤ C := (pi_norm_le_iff_of_nonneg hC).mpr (fun a => by
    simpa only [fc,Complex.norm_real,Real.norm_eq_abs] using hf a)
  have herr := zlk fc (Nat.pos_of_ne_zero hN)
  have heq : zdu fc N-zdv fc =
      (((∑ n ∈ range N, f n)/(N : ℝ)-(∑ a, f a)/(q : ℝ) : ℝ) : ℂ) := by
    simp [zdu,zdv,fc]
  rw [heq,Complex.norm_real,Real.norm_eq_abs] at herr
  have hh := mul_le_mul_of_nonneg_right herr hNr.le
  have halg : |(∑ n ∈ range N, f n)-(N : ℝ)*((∑ a, f a)/(q : ℝ))| =
      |(∑ n ∈ range N, f n)/(N : ℝ)-(∑ a, f a)/(q : ℝ)| * (N : ℝ) := by
    calc
      _ = |((∑ n ∈ range N, f n)/(N : ℝ)-(∑ a, f a)/(q : ℝ))*(N : ℝ)| := by
        congr 1
        field_simp
      _ = _ := by rw [abs_mul,abs_of_pos hNr]
  rw [halg]
  calc
    _ ≤ ((q : ℝ)*‖fc‖/(N : ℝ))*(N : ℝ) := hh
    _ = (q : ℝ)*‖fc‖ := div_mul_cancel₀ _ hNr.ne'
    _ ≤ (q : ℝ)*C := mul_le_mul_of_nonneg_left hfc (Nat.cast_nonneg q)
theorem zma {q : ℕ} [NeZero q]
    (f : ZMod q → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ a, |f a| ≤ C)
    {a b : ℕ} (hab : a ≤ b) :
    |(∑ n ∈ Ico a b, f n) - ((b-a : ℕ) : ℝ)*((∑ x, f x)/(q : ℝ))| ≤ 2*q*C := by
  have ha := zge f hC hf a
  have hb := zge f hC hf b
  rw [sum_Ico_eq_sub _ hab,Nat.cast_sub hab]
  calc
    _ = |((∑ n ∈ range b, f n)-(b : ℝ)*((∑ x, f x)/(q : ℝ)))-
        ((∑ n ∈ range a, f n)-(a : ℝ)*((∑ x, f x)/(q : ℝ)))| := by congr 1; ring
    _ ≤ |(∑ n ∈ range b, f n)-(b : ℝ)*((∑ x, f x)/(q : ℝ))|+
        |(∑ n ∈ range a, f n)-(a : ℝ)*((∑ x, f x)/(q : ℝ))| := abs_sub _ _
    _ ≤ (q : ℝ)*C+(q : ℝ)*C := add_le_add hb ha
    _ = _ := by ring
theorem zkk (S : Finset ℕ)
    (hc : ∀ a ∈ S, ∀ b ∈ S, ∀ n, a ≤ n → n ≤ b → n ∈ S) :
    ∃ a b, a ≤ b ∧ S = Ico a b := by
  by_cases hs : S.Nonempty
  · refine ⟨S.min' hs,S.max' hs+1,?_,?_⟩
    · exact (min'_le S _ (max'_mem S hs)).trans (Nat.le_succ _)
    · ext n
      constructor
      · intro hn
        exact mem_Ico.mpr ⟨min'_le S n hn,Nat.lt_succ_of_le (le_max' S n hn)⟩
      · intro hn
        obtain ⟨hlo,hhi⟩ := mem_Ico.mp hn
        exact hc _ (min'_mem S hs) _ (max'_mem S hs) n hlo (Nat.le_of_lt_succ hhi)
  · exact ⟨0,0,le_rfl,by simp [not_nonempty_iff_eq_empty.mp hs]⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
theorem zll {q : ℕ} [NeZero q]
    (f : ZMod q → ℝ) {A d δ : ℝ} (hA : 0 ≤ A) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ A)
    (hd : 0 < d) (hδ : 0 < δ) (offset x : ℝ) (K : ℕ) :
    (∑ u ∈ range K, if x-δ < ((u : ℝ)+offset)/d ∧ ((u : ℝ)+offset)/d < x then f u else 0) ≤
      (d*δ+1)*((∑ r, f r)/(q : ℝ))+2*q*A := by
  let S := (range K).filter (fun u : ℕ =>
    x-δ < ((u : ℝ)+offset)/d ∧ ((u : ℝ)+offset)/d < x)
  have heq : (∑ u ∈ range K, if x-δ < ((u : ℝ)+offset)/d ∧ ((u : ℝ)+offset)/d < x then f u else 0) =
      ∑ u ∈ S, f u := by rw [sum_filter]
  rw [heq]
  have hconv : ∀ a ∈ S, ∀ b ∈ S, ∀ n, a ≤ n → n ≤ b → n ∈ S := by
    intro a ha b hb n han hnb
    obtain ⟨_,ha⟩ := mem_filter.mp ha
    obtain ⟨hbK,hb⟩ := mem_filter.mp hb
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (hnb.trans_lt (mem_range.mp hbK)),?_⟩
    have han' : (a : ℝ) ≤ n := by exact_mod_cast han
    have hnb' : (n : ℝ) ≤ b := by exact_mod_cast hnb
    exact ⟨ha.1.trans_le (div_le_div_of_nonneg_right (by linarith) hd.le),
      (div_le_div_of_nonneg_right (by linarith) hd.le).trans_lt hb.2⟩
  obtain ⟨lo,hi,hle,hS⟩ := zkk S hconv
  have hcard : ((hi-lo : ℕ) : ℝ) ≤ d*δ+1 := by
    by_cases he : lo = hi
    · subst hi
      simp only [Nat.sub_self,Nat.cast_zero]
      positivity
    · have hlt : lo < hi := lt_of_le_of_ne hle he
      have hlo : lo ∈ S := by rw [hS]; exact mem_Ico.mpr ⟨le_rfl,hlt⟩
      have hhi : hi-1 ∈ S := by rw [hS]; exact mem_Ico.mpr ⟨by omega,by omega⟩
      have hl := (mem_filter.mp hlo).2.1
      have hu := (mem_filter.mp hhi).2.2
      have hl' := (lt_div_iff₀ hd).mp hl
      have hu' := (div_lt_iff₀ hd).mp hu
      have hh : (0 : ℕ) < hi := by omega
      rw [Nat.cast_sub hle,Nat.cast_sub hh, Nat.cast_one] at *
      nlinarith
  rw [hS]
  have hm : 0 ≤ (∑ r, f r)/(q : ℝ) := div_nonneg (sum_nonneg (fun r _ => (hf r).1)) (Nat.cast_nonneg _)
  have he := (le_abs_self _).trans (zma f hA
    (fun r => by rw [abs_of_nonneg (hf r).1]; exact (hf r).2) hle)
  have hc := mul_le_mul_of_nonneg_right hcard hm
  linarith
open Classical in
theorem zlm {q : ℕ} [NeZero q]
    (f : ZMod q → ℝ) {A d δ : ℝ} (hA : 0 ≤ A) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ A)
    (hd : 0 < d) (hδ : 0 < δ) (offset x : ℝ) (K : ℕ) :
    (∑ u ∈ range K, f u*|(if ((u : ℝ)+offset)/d < x then (1 : ℝ) else 0)-
      zaG δ (((u : ℝ)+offset)/d) x|) ≤
      (d*δ+1)*((∑ r, f r)/(q : ℝ))+2*q*A := by
  apply le_trans _ (zll f hA hf hd hδ offset x K)
  apply sum_le_sum
  intro u _
  obtain ⟨hpos,herr⟩ := zji hδ (((u : ℝ)+offset)/d) x
  rw [abs_of_nonneg hpos]
  by_cases h : x-δ < ((u : ℝ)+offset)/d ∧ ((u : ℝ)+offset)/d < x
  · rw [if_pos h]
    have hh : ((u : ℝ)+offset)/d < x ∧ x < ((u : ℝ)+offset)/d+δ := by
      constructor <;> linarith [h.1,h.2]
    rw [if_pos hh] at herr
    exact (mul_le_mul_of_nonneg_left herr (hf u).1).trans_eq (mul_one _)
  · rw [if_neg h]
    have hh : ¬ (((u : ℝ)+offset)/d < x ∧ x < ((u : ℝ)+offset)/d+δ) := by
      intro hh
      exact h ⟨by linarith [hh.2],hh.1⟩
    rw [if_neg hh] at herr
    exact (mul_le_mul_of_nonneg_left herr (hf u).1).trans_eq (mul_zero _)
open Classical in
theorem zln {q : ℕ} [NeZero q]
    (f : ZMod q → ℝ) {A δ : ℝ} (hA : 0 ≤ A) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ A)
    (hδ : 0 < δ) {T : ℕ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (offset x : ℝ) (K : ℕ),
      (∑ u ∈ range K, f u*|(if ((u : ℝ)+offset)/((T : ℝ)*(N+1)) < x then (1 : ℝ) else 0)-
        zaG δ (((u : ℝ)+offset)/((T : ℝ)*(N+1))) x|)/(N : ℝ) <
          (T : ℝ)*δ*((∑ r, f r)/(q : ℝ))+ε := by
  let μ := (∑ r, f r)/(q : ℝ)
  let C := ((T : ℝ)*δ+1)*μ+2*q*A
  have hlim : Tendsto (fun N : ℕ => C/(N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  filter_upwards [hlim.eventually (Iio_mem_nhds hε),eventually_gt_atTop 0] with N hN hN0
  intro offset x K
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hh := zlm f hA hf
    (show (0 : ℝ) < (T : ℝ)*(N+1) by positivity) hδ offset x K
  calc
    _ ≤ ((((T : ℝ)*(N+1))*δ+1)*μ+2*q*A)/(N : ℝ) :=
      div_le_div_of_nonneg_right hh hNr.le
    _ = (T : ℝ)*δ*μ+C/(N : ℝ) := by dsimp [C]; field_simp; ring
    _ < _ := by linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zay {M : ℕ} (B T : ℕ) (e : zad M) : ℝ :=
  zcC (zbM B) (zbh T) e
theorem zcL {M : ℕ} (B T : ℕ) (e : zad M) :
    0 ≤ zay B T e := by
  change 0 ≤ zaC _*zaC _*zaC _
  exact mul_nonneg (mul_nonneg zaC.nonneg zaC.nonneg) zaC.nonneg
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem zfh (δ s x : ℝ) :
    zaG δ s x = zaY 0 δ (x-s) := by
  have he : min (s+δ) (max s x)-s = min δ (max 0 (x-s)) := by
    rw [← min_sub_sub_right,← max_sub_sub_right]
    simp
  unfold zaG zaY
  rw [he]
  simp
theorem zjj {δ : ℝ} (hδ : 0 < δ) (s t x : ℝ) :
    |zaG δ s x-zaG δ t x| ≤ |s-t|/δ := by
  rw [zfh,zfh]
  have he := (zgX (a := 0) hδ).dist_le_mul (x-s) (x-t)
  simp only [Real.dist_eq] at he
  change |zaY 0 δ (x-s)-zaY 0 δ (x-t)| ≤
    (1/(δ-0))*|(x-s)-(x-t)| at he
  simp only [sub_zero] at he
  have hs : (x-s)-(x-t) = -(s-t) := by ring
  simpa only [hs,abs_neg,one_div_mul_eq_div] using he
theorem zjf {δ : ℝ} (hδ : 0 < δ) {T M : ℕ}
    (hT : 0 < T) (N u : ℕ) (i : Fin M) (x : ℝ) :
    |zaG δ (((u+(i.val+1) : ℕ) : ℝ)/((T : ℝ)*(N+1))) x-
      zaG δ ((u : ℝ)/((T : ℝ)*(N+1))) x| ≤
      (M : ℝ)/((T : ℝ)*(N+1)*δ) := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hd : (0 : ℝ) < (T : ℝ)*(N+1) := by positivity
  have hi : ((i.val+1 : ℕ) : ℝ) ≤ M := by exact_mod_cast i.isLt
  have he : (((u+(i.val+1) : ℕ) : ℝ)/((T : ℝ)*(N+1)))-
      ((u : ℝ)/((T : ℝ)*(N+1))) = ((i.val+1 : ℕ) : ℝ)/((T : ℝ)*(N+1)) := by
    push_cast
    ring
  apply (zjj hδ _ _ x).trans
  rw [he,abs_of_nonneg (by positivity),div_div]
  exact div_le_div_of_nonneg_right hi (by positivity)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zby {M : ℕ} (B T N u : ℕ) (δ : ℝ)
    (e : zad M) : ℝ :=
  zaS B T δ (((u+(e.1.1.val+1) : ℕ) : ℝ)/((T : ℝ)*(N+1))) e
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def zcX (B M : ℕ) : Finset (zad M) :=
  univ ×ˢ ((zaa B).powerset ×ˢ (zaa B).powerset)
theorem zeL {B L T H M : ℕ} {τ C : ℝ}
    {S : Fin M → Finset ℕ} (hS : ∀ i, S i ⊆ zaa B) :
    zav B L T H M τ C S ⊆ zcX B M := by
  intro e he
  have hs := (zcW.mp he).1
  exact mem_product.mpr ⟨mem_univ _,mem_product.mpr
    ⟨mem_powerset.mpr ((zcw.mp hs.1).1.trans (hS _)),
      mem_powerset.mpr ((zcw.mp hs.2).1.trans (hS _))⟩⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
noncomputable def zaZ (B L T H M : ℕ) (τ C : ℝ)
    (e : zad M) (u : ℕ) : ℝ :=
  if e ∈ zav B L T H M τ C (fun i => zaf B (u+(i.val+1))) then
    zar B L τ C (fun i => zaf B (u+(i.val+1)))
      (zay B T) e else 0
theorem zhe (B L T H M : ℕ) (τ C : ℝ)
    (e : zad M) (u : ℕ) : 0 ≤ zaZ B L T H M τ C e u := by
  unfold zaZ
  split_ifs
  · exact zdi B L τ C _ _ (zcL B T) e
  · exact le_rfl
theorem zhd {B L T H M u v : ℕ} {τ C : ℝ}
    (h : u ≡ v [MOD zaX B]) (e : zad M) :
    zaZ B L T H M τ C e u = zaZ B L T H M τ C e v := by
  have he := zeN (M := M) h
  unfold zaZ
  rw [he]
noncomputable def zcK (B L T H M : ℕ) (τ C : ℝ)
    (e : zad M) (r : ZMod (zaX B)) : ℝ :=
  zaZ B L T H M τ C e r.val
theorem zmi (B L T H M : ℕ) (τ C : ℝ)
    (e : zad M) (u : ℕ) :
    zcK B L T H M τ C e u = zaZ B L T H M τ C e u := by
  unfold zcK
  rw [ZMod.val_natCast]
  exact zhd (Nat.mod_modEq u _) e
open Classical in
theorem zhf {B L T H M : ℕ} {τ C δ : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (e : zad M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ K : ℕ,
      (∑ u ∈ range K, zaZ B L T H M τ C e u*
        |(if ((u : ℝ)+(e.1.1.val+1))/((T : ℝ)*(N+1)) <
            (zau e : ℝ)/(T*zam e) then 1 else 0)-
          zaG δ (((u : ℝ)+(e.1.1.val+1))/((T : ℝ)*(N+1)))
            ((zau e : ℝ)/(T*zam e))|)/(N : ℝ) <
        (T : ℝ)*δ*((∑ r, zcK B L T H M τ C e r)/(zaX B : ℝ))+ε := by
  let f := zcK B L T H M τ C e
  have hf : ∀ r, 0 ≤ f r := fun r => zhe B L T H M τ C e r.val
  have hA : 0 ≤ ∑ r, f r := sum_nonneg (fun r _ => hf r)
  have hb : ∀ r, 0 ≤ f r ∧ f r ≤ ∑ r, f r := fun r =>
    ⟨hf r,single_le_sum (fun r _ => hf r) (mem_univ r)⟩
  filter_upwards [zln f hA hb hδ hT hε] with N hN
  intro K
  simpa only [f,zmi] using
    hN (e.1.1.val+1) ((zau e : ℝ)/(T*zam e)) K
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zif {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (row col : ι → κ) (v : ι → ℝ) (i k : κ) :
    |zaR row col v i k| ≤ zaR row col (fun e => |v e|) i k := by
  unfold zaR
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro e _
  split_ifs <;> simp_all
  exact abs_add_le _ _
theorem zih {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (row col : ι → κ) (v w : ι → ℝ) :
    zaE (fun i k => zaR row col v i k-zaR row col w i k) ≤
      (2*∑ e, |v e-w e|)/(Fintype.card κ : ℝ) := by
  apply (zfG _).trans
  unfold zcj
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp_rw [← zii]
  calc
    _ ≤ ∑ i, ∑ k, zaR row col (fun e => |v e-w e|) i k :=
      sum_le_sum (fun i _ => sum_le_sum (fun k _ => zif row col _ i k))
    _ = _ := zdF row col _
theorem zfH (B L T H M : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ ψ : zad M → ℝ) :
    zaE (fun i k => zaj B L T H M τ C S χ i k-
      zaj B L T H M τ C S ψ i k) ≤
        (2*∑ e : zav B L T H M τ C S,
          |zar B L τ C S χ e.val-zar B L τ C S ψ e.val|)/(M : ℝ) := by
  unfold zaj
  simpa only [Fintype.card_fin] using zih
    (fun e : zav B L T H M τ C S => e.val.1.1) (fun e => e.val.1.2)
    (fun e => zar B L τ C S χ e.val) (fun e => zar B L τ C S ψ e.val)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zdG {M : ℕ} (B L : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : zad M → ℝ) (e : zad M) :
    zar B L τ C S χ e =
      zar B L τ C S (fun _ => 1) e*χ e := by
  rw [zdh,zdh]
  ring
theorem zeU {M : ℕ} (B L : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ ψ : zad M → ℝ) (e : zad M) :
    |zar B L τ C S χ e-zar B L τ C S ψ e| =
      zar B L τ C S (fun _ => 1) e*|χ e-ψ e| := by
  rw [zdG B L τ C S χ e,
    zdG B L τ C S ψ e,← mul_sub,abs_mul,
    abs_of_nonneg (zdi B L τ C S (fun _ => 1) (fun _ => zero_le_one) e)]
open Classical in
theorem zkg {B L T H M N u : ℕ} {τ C δ : ℝ}
    (hT : 0 < T) (e : zad M)
    (he : e ∈ zav B L T H M τ C (fun i => zaf B (u+(i.val+1)))) :
    |zar B L τ C (fun i => zaf B (u+(i.val+1)))
        (zbN B T N u) e-
      zar B L τ C (fun i => zaf B (u+(i.val+1)))
        (zby B T N u δ) e| =
    zaZ B L T H M τ C e u*
      |(if ((u : ℝ)+(e.1.1.val+1))/((T : ℝ)*(N+1)) <
          (zau e : ℝ)/(T*zam e) then 1 else 0)-
        zaG δ (((u : ℝ)+(e.1.1.val+1))/((T : ℝ)*(N+1)))
          ((zau e : ℝ)/(T*zam e))| := by
  have hc := (zcW.mp he).2.2.2.2.1
  rw [zeU,zaZ,if_pos he,
    zdG B L τ C _ (zay B T) e,
    zjV hT e hc]
  unfold zby zaS
  let s := (((u+(e.1.1.val+1) : ℕ) : ℝ)/((T : ℝ)*(N+1)))
  let x := (zau e : ℝ)/(T*zam e)
  have hs : s = ((u : ℝ)+(e.1.1.val+1))/((T : ℝ)*(N+1)) := by dsimp [s]; push_cast; rfl
  have hd : (if s < x then zay B T e else 0)-
      zay B T e*zaG δ s x =
      zay B T e*((if s < x then 1 else 0)-zaG δ s x) := by
    split_ifs <;> ring
  change _*|(if s < x then zay B T e else 0)-
    zay B T e*zaG δ s x| = _
  rw [hd,abs_mul,abs_of_nonneg (zcL B T e),hs]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
noncomputable def zcS (B L T H M N u : ℕ) (τ C δ : ℝ) : ℝ :=
  ∑ e ∈ zcX B M, zaZ B L T H M τ C e u*
    |(if ((u : ℝ)+(e.1.1.val+1))/((T : ℝ)*(N+1)) <
        (zau e : ℝ)/(T*zam e) then 1 else 0)-
      zaG δ (((u : ℝ)+(e.1.1.val+1))/((T : ℝ)*(N+1)))
        ((zau e : ℝ)/(T*zam e))|
noncomputable def zcb (B L T H M : ℕ) (τ C : ℝ) : ℝ :=
  ∑ e ∈ zcX B M,
    (∑ r, zcK B L T H M τ C e r)/(zaX B : ℝ)
open Classical in
theorem zjJ {B L T H M : ℕ} {τ C δ : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ K : ℕ,
      (∑ u ∈ range K, zcS B L T H M N u τ C δ)/(N : ℝ) <
        (T : ℝ)*δ*zcb B L T H M τ C+ε := by
  let I := zcX B M
  let e0 := ε/((I.card : ℝ)+1)
  have he0 : 0 < e0 := div_pos hε (by positivity)
  have hb (e : zad M) :=
    zhf (B := B) (L := L) (H := H) (τ := τ) (C := C) hT hδ e he0
  filter_upwards [(eventually_all_finset I).mpr (fun e _ => hb e)] with N hN
  intro K
  unfold zcS
  rw [sum_comm,sum_div]
  calc
    _ ≤ ∑ e ∈ I, ((T : ℝ)*δ*
        ((∑ r, zcK B L T H M τ C e r)/(zaX B : ℝ))+e0) :=
      sum_le_sum (fun e he => (hN e he K).le)
    _ = (T : ℝ)*δ*zcb B L T H M τ C+(I.card : ℝ)*e0 := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      simp only [zcb,I,mul_sum]
    _ < _ := by
      have hc : (I.card : ℝ)*e0 < ε := by
        dsimp [e0]
        rw [← mul_div_assoc]
        apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (I.card : ℝ)+1)).mpr
        nlinarith
      linarith
open Classical in
theorem zke {B L T H M N u : ℕ} {τ C δ : ℝ}
    (hT : 0 < T) :
    zaE (fun i k =>
      zaj B L T H M τ C (fun j => zaf B (u+(j.val+1)))
        (zbN B T N u) i k-
      zaj B L T H M τ C (fun j => zaf B (u+(j.val+1)))
        (zby B T N u δ) i k) ≤
      (2*zcS B L T H M N u τ C δ)/(M : ℝ) := by
  apply (zfH B L T H M τ C _ _ _).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  rw [sum_coe_sort (zav B L T H M τ C
    (fun j => zaf B (u+(j.val+1))))
    (fun e => |zar B L τ C
      (fun j => zaf B (u+(j.val+1))) (zbN B T N u) e-
      zar B L τ C
      (fun j => zaf B (u+(j.val+1))) (zby B T N u δ) e|)]
  let S := fun j : Fin M => zaf B (u+(j.val+1))
  have hsub := zeL (B := B) (L := L) (T := T) (H := H)
    (τ := τ) (C := C) (S := S) (fun _ => filter_subset _ _)
  calc
    _ = ∑ e ∈ zav B L T H M τ C S,
        zaZ B L T H M τ C e u*
          |(if ((u : ℝ)+(e.1.1.val+1))/((T : ℝ)*(N+1)) <
              (zau e : ℝ)/(T*zam e) then 1 else 0)-
            zaG δ (((u : ℝ)+(e.1.1.val+1))/((T : ℝ)*(N+1)))
              ((zau e : ℝ)/(T*zam e))| := by
      apply sum_congr rfl
      intro e he
      exact zkg hT e he
    _ = zcS B L T H M N u τ C δ := by
      unfold zcS
      apply sum_subset hsub
      intro e _ he
      dsimp only [S] at he
      simp only [zaZ,if_neg he,zero_mul]
    _ ≤ _ := le_rfl
open Classical in
theorem zkf {B L T H M : ℕ} {τ C δ : ℝ}
    (hT : 0 < T) (hM : 0 < M) (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ K : ℕ,
      (∑ u ∈ range K, zaE (fun i k =>
        zaj B L T H M τ C (fun j => zaf B (u+(j.val+1)))
          (zbN B T N u) i k-
        zaj B L T H M τ C (fun j => zaf B (u+(j.val+1)))
          (zby B T N u δ) i k))/(N : ℝ) <
        (2*(T : ℝ)*δ/(M : ℝ))*zcb B L T H M τ C+ε := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  filter_upwards [zjJ (B := B) (L := L) (H := H) (M := M)
    (τ := τ) (C := C) hT hδ (mul_pos hε (div_pos hMr (by norm_num : (0 : ℝ) < 2)))] with N hN
  intro K
  have hh := mul_lt_mul_of_pos_left (hN K) (div_pos (by norm_num : (0 : ℝ) < 2) hMr)
  calc
    _ ≤ (2/(M : ℝ))*((∑ u ∈ range K, zcS B L T H M N u τ C δ)/(N : ℝ)) := by
      have hh := sum_le_sum (fun u (_ : u ∈ range K) =>
        zke (B := B) (L := L) (H := H) (M := M) (N := N)
          (u := u) (τ := τ) (C := C) (δ := δ) hT)
      apply (div_le_div_of_nonneg_right hh (Nat.cast_nonneg N)).trans_eq
      simp only [div_eq_mul_inv,mul_sum,sum_mul]
      apply sum_congr rfl
      intro u _
      ring
    _ < _ := by
      convert! hh using 1
      field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology
theorem zhg (B L T H M u : ℕ) (τ C : ℝ) :
    (∑ e ∈ zcX B M, zaZ B L T H M τ C e u) =
      (∑ i, ∑ k, zaj B L T H M τ C
        (fun j => zaf B (u+(j.val+1))) (zay B T) i k)/2 := by
  let S := fun j : Fin M => zaf B (u+(j.val+1))
  have hs : (∑ e ∈ zcX B M, zaZ B L T H M τ C e u) =
      ∑ e ∈ zav B L T H M τ C S,
        zar B L τ C S (zay B T) e := by
    symm
    calc
      _ = ∑ e ∈ zav B L T H M τ C S,
          zaZ B L T H M τ C e u := by
        apply sum_congr rfl
        intro e he
        dsimp only [S] at he ⊢
        simp only [zaZ,he,ite_true]
      _ = _ := by
        apply sum_subset (zeL (fun _ => filter_subset _ _))
        intro e _ he
        change e ∉ zav B L T H M τ C S at he
        dsimp only [S] at he
        simp only [zaZ,he,ite_false]
  rw [hs]
  have ht := zdF
    (fun e : zav B L T H M τ C S => e.val.1.1)
    (fun e => e.val.1.2)
    (fun e => zar B L τ C S (zay B T) e.val)
  change (∑ e ∈ zav B L T H M τ C S,
    zar B L τ C S (zay B T) e) = _
  rw [sum_coe_sort (zav B L T H M τ C S)
    (fun e => zar B L τ C S (zay B T) e)] at ht
  change (∑ i, ∑ k, zaj B L T H M τ C S (zay B T) i k) = _ at ht
  rw [ht]
  ring
theorem zhi (B L T H M : ℕ) (τ C : ℝ) :
    zcb B L T H M τ C =
      zcp B (fun u => (∑ i, ∑ k,
        zaj B L T H M τ C
          (fun j => zaf B (u+(j.val+1))) (zay B T) i k)/2) := by
  unfold zcb
  rw [← sum_div,sum_comm]
  simp_rw [zcK,zhg]
  have hs := zcZ (q := zaX B) (fun r =>
    (((∑ i, ∑ k, zaj B L T H M τ C
      (fun j => zaf B (r.val+(j.val+1))) (zay B T) i k)/2 : ℝ) : ℂ))
  have hs' : (∑ r : ZMod (zaX B), (∑ i, ∑ k,
      zaj B L T H M τ C
        (fun j => zaf B (r.val+(j.val+1))) (zay B T) i k)/2) =
      ∑ u ∈ range (zaX B), (∑ i, ∑ k,
      zaj B L T H M τ C
        (fun j => zaf B (u+(j.val+1))) (zay B T) i k)/2 := by
    simp only [ZMod.val_natCast] at hs
    have hp (u : ℕ) : (fun j : Fin M => zaf B
        (u % zaX B+(j.val+1))) =
        (fun j => zaf B (u+(j.val+1))) :=
      zeN (Nat.mod_modEq u _)
    simp only [hp] at hs
    exact_mod_cast hs
  rw [hs']
  simp only [zcp,zaX,Nat.cast_prod,Nat.cast_pow,← prod_pow]
theorem zkU {B L T H M : ℕ} {τ C K : ℝ}
    (χ : zad M → ℝ)
    (hrow : ∀ (i : Fin M) (a : (zaa B).powerset),
      (∑ k : Fin M, zai (zax B)
        (fun R => zbF B L T H M τ C χ i k a.val R.val)) ≤ K) :
    zai (zaM (fun _ : Fin M => zax B))
      (fun S => ∑ i, ∑ k, zaj B L T H M τ C (fun j => (S j).val) χ i k) ≤
      (M : ℝ)*K := by
  let p := fun _ : Fin M => zax B
  have hp : ∀ i, ∑ a, p i a = 1 := fun _ => zfw B
  simp_rw [← zfK,zdT]
  rw [zem]
  calc
    _ ≤ ∑ _i : Fin M, K := by
      apply sum_le_sum
      intro i _
      rw [zem]
      change (∑ k : Fin M, zai (zaM p)
        (fun S => zcJ B L T H M τ C χ i k (S i) (S k))) ≤ K
      have he (k : Fin M) : zai (zaM p)
          (fun S => zcJ B L T H M τ C χ i k (S i) (S k)) =
          zai (p i) (fun a => zai (p k)
            (fun b => zcJ B L T H M τ C χ i k a b)) := by
        by_cases hik : i = k
        · subst k
          simp only [zcJ,zdj,zai,mul_zero,sum_const_zero]
        · exact zmT p hp hik _
      simp_rw [he]
      rw [← zem]
      exact (zdo (p i) (zcG B) (hrow i)).trans_eq
        (zfn (p i) (hp i) K)
    _ = _ := by simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology
theorem zhh
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hMertens : PublishedInputs.PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 1 ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) (hτsmall : τ ≤ zaK) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (T H M : ℕ) (C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → 0 < M → M ≤ B^2 →
      zcb B L T H M τ C ≤ K*(M : ℝ) := by
  obtain ⟨K,hK,hrow⟩ := zin hFord hMertens
  refine ⟨K+4,by positivity,?_⟩
  filter_upwards [hrow,zeV hL hτ hτsmall,eventually_ge_atTop 2]
    with B hrow hmass hB
  intro T H M C hT hTs hM hM2
  let χ : zad M → ℝ := zay B T
  have hχ : ∀ e, 0 ≤ χ e ∧ χ e ≤ 1 := by
    intro e
    refine ⟨zcL B T e,?_⟩
    change zaC _*zaC _*zaC _ ≤ 1
    exact (mul_le_mul
      (mul_le_mul (zba _).2 (zba _).2
        (zba _).1 (by norm_num))
      (zba _).2 (zba _).1 (by norm_num)).trans_eq
      (by norm_num)
  let F (S : zbl B M) : ℝ :=
    ∑ i, ∑ k, zaj B L T H M τ C (zck S) χ i k
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hF : ∀ S, |F S| ≤ 2*(B : ℝ)^10 := by
    intro S
    calc
      _ ≤ ∑ i : Fin M, ∑ k : Fin M,
          |zaj B L T H M τ C (zck S) χ i k| :=
        (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _))
      _ ≤ 2*(M : ℝ)^2*(B : ℝ)^2 := (hmass C T H M (zck S) χ hχ).1
      _ ≤ 2*((B : ℝ)^2)^2*(B : ℝ)^2 := by
        gcongr
        exact_mod_cast hM2
      _ = 2*(B : ℝ)^6 := by ring
      _ ≤ 2*(B : ℝ)^10 := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hB1 (by norm_num : 6 ≤ 10)) (by norm_num)
  have hsize : ∀ p ∈ zaa B, M < p :=
    fun p hp => (zhx hB hM2 hp).1
  have hc := zgO (by omega : 1 < B) hM2 hsize
    F (by norm_num : (0 : ℝ) ≤ 2) hF
  have he : zai (zaM (fun _ : Fin M => zax B))
      (fun S => F ((zbv B M).symm S)) ≤ (M : ℝ)*K := by
    have hv (S : Fin M → (zaa B).powerset) :
        zck ((zbv B M).symm S) = (fun j => (S j).val) := by
      funext j
      rw [← zhu,Equiv.apply_symm_apply]
    simp_rw [F,hv]
    exact zkU χ (fun i a =>
      hrow L T H M τ C hT hTs χ (fun e => (hχ e).2) i a.val (mem_powerset.mp a.property))
  have ha : zcp B (fun u => F (zbu B M u)) ≤
      (M : ℝ)*K+4/(B : ℝ) := by
    have hh := (le_abs_self _).trans hc
    linarith
  have hb : zcb B L T H M τ C =
      zcp B (fun u => F (zbu B M u))/2 := by
    rw [zhi]
    have hv (u : ℕ) : zck (zbu B M u) =
        (fun j => zaf B (u+(j.val+1))) :=
      funext (zfY B M u)
    simp only [F,hv,χ,zcp,div_eq_mul_inv,mul_sum,mul_comm,mul_left_comm]
  rw [hb]
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hfrac : 4/(B : ℝ) ≤ 4 := div_le_self (by norm_num) hB1
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem zkQ {B L T H M : ℕ} {τ C : ℝ}
    (S : Fin M → Finset ℕ) (χ : zad M → ℝ) (hχ : ∀ e, 0 ≤ χ e) :
    zcj (zaj B L T H M τ C S χ) =
      (2*∑ e : zav B L T H M τ C S,
        zar B L τ C S χ e.val)/(M : ℝ) := by
  unfold zcj
  simp only [abs_of_nonneg (zkV B L T H M τ C S χ hχ _ _),
    Fintype.card_fin]
  exact congrArg (fun x : ℝ => x/(M : ℝ)) (zdF _ _ _)
theorem zjN {B L T H M N u : ℕ} {τ C δ : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (S : Fin M → Finset ℕ) :
    zaE (fun i k =>
      zaj B L T H M τ C S (zby B T N u δ) i k-
      zaj B L T H M τ C S
        (zaS B T δ ((u : ℝ)/((T : ℝ)*(N+1)))) i k) ≤
      ((M : ℝ)/((T : ℝ)*(N+1)*δ))*
        zcj (zaj B L T H M τ C S (zay B T)) := by
  let r : ℝ := (M : ℝ)/((T : ℝ)*(N+1)*δ)
  have hw (e : zad M) :
      |zar B L τ C S (zby B T N u δ) e-
        zar B L τ C S
          (zaS B T δ ((u : ℝ)/((T : ℝ)*(N+1)))) e| ≤
        r*zar B L τ C S (zay B T) e := by
    rw [zeU]
    have hf : |zby B T N u δ e-
        zaS B T δ ((u : ℝ)/((T : ℝ)*(N+1))) e| ≤
        zay B T e*r := by
      change |zay B T e*zaG δ _ _-
        zay B T e*zaG δ _ _| ≤ _
      rw [← mul_sub,abs_mul,abs_of_nonneg (zcL B T e)]
      exact mul_le_mul_of_nonneg_left
        (zjf hδ hT N u e.1.1 _) (zcL B T e)
    exact (mul_le_mul_of_nonneg_left hf
      (zdi B L τ C S (fun _ => 1) (fun _ => zero_le_one) e)).trans_eq (by
        rw [zdG B L τ C S (zay B T) e]
        ring)
  calc
    _ ≤ (2*∑ e : zav B L T H M τ C S,
        |zar B L τ C S (zby B T N u δ) e.val-
          zar B L τ C S
            (zaS B T δ ((u : ℝ)/((T : ℝ)*(N+1)))) e.val|)/(M : ℝ) :=
      zfH _ _ _ _ _ _ _ _ _ _
    _ ≤ (2*∑ e : zav B L T H M τ C S,
        r*zar B L τ C S (zay B T) e.val)/(M : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left (sum_le_sum (fun e _ => hw e.val)) (by norm_num)
    _ = _ := by
      rw [zkQ S _ (zcL B T),← mul_sum]
      dsimp only [r]
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def zcD (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M : ℕ) (τ C w : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ) (u : ℕ) : ℝ :=
  zaE (zdT (zjk P m B L T H M τ C w c D σ)
    (zbv B M (zbu B M u)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
noncomputable def zej (B : ℕ) : ℕ := ⌊(B : ℝ)^(1/10 : ℝ)⌋₊
theorem zjn : Tendsto zej atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).comp
    tendsto_natCast_atTop_atTop)
theorem zjm :
    Tendsto (fun B => (zej B : ℝ)/(zag B : ℝ))
      atTop (𝓝 0) := by
  apply squeeze_zero (fun B => by positivity)
    (fun B => div_le_div_of_nonneg_right
      (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg B) _)) (Nat.cast_nonneg _))
    (zlp (by norm_num : (1/10 : ℝ) < 8/25))
theorem zjo {A : ℕ} (hA : 0 < A) : ∀ᶠ B : ℕ in atTop,
    (1/(2*(A : ℝ)))*zag B ≤ ((zag B/A : ℕ) : ℝ) ∧
      zag B ≤ A*zag B ∧
      ((A : ℝ)/2)*(B : ℝ)^(0.32 : ℝ) ≤ A*zag B ∧
      (A*zag B : ℕ) ≤ (A : ℝ)*(B : ℝ)^(0.32 : ℝ) ∧
      A*zag B ≤ B^2 := by
  have ht : Tendsto zag atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 8/25)).comp
      tendsto_natCast_atTop_atTop)
  filter_upwards [zcO,ht.eventually_ge_atTop (2*A),
    zdZ A] with B hT hlarge hsquare
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hlarge' : 2*(A : ℝ) ≤ zag B := by exact_mod_cast hlarge
  have hdiv : (zag B : ℝ)/(2*(A : ℝ)) ≤ (zag B/A : ℕ) := by
    have hfloor : (zag B : ℝ) < ((zag B/A : ℕ) : ℝ)*A+A := by
      have hh := Nat.lt_mul_div_succ (zag B) hA
      have hh' : (zag B : ℝ) < (A : ℝ)*((zag B/A : ℕ)+1) := by exact_mod_cast hh
      nlinarith
    apply (div_le_iff₀ (by positivity : 0 < 2*(A : ℝ))).mpr
    nlinarith
  refine ⟨?_,?_,?_,?_,hsquare⟩
  · simpa only [one_div_mul_eq_div] using hdiv
  · nlinarith
  · have hh := mul_le_mul_of_nonneg_left hT.2.1 hAr.le
    convert! hh using 1
    · norm_num; ring
  · have hh := mul_le_mul_of_nonneg_left hT.2.2 hAr.le
    convert! hh using 1 <;> norm_num
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def zbi (T N u : ℕ) : ℝ :=
  min 3 ((u : ℝ)/((T : ℝ)*(N+1)))
theorem zje (T N u : ℕ) :
    |zbi T N u| ≤ 3 := by
  rw [abs_of_nonneg (le_min (by norm_num) (by positivity))]
  exact min_le_left _ _
theorem zlP {M T : ℕ} {w : ℝ} (_hT : 0 < T)
    (hw : 0 < w) (B N u : ℕ) (e : zad M) :
    zaS B T w (zbi T N u) e =
      zaS B T w ((u : ℝ)/((T : ℝ)*(N+1))) e := by
  let s := (u : ℝ)/((T : ℝ)*(N+1))
  by_cases hs : s ≤ 3
  · change zaS B T w (min 3 s) e = zaS B T w s e
    rw [min_eq_right hs]
  · have hs3 : 3 < s := lt_of_not_ge hs
    change zcC _ _ e * _ = zcC _ _ e * _
    by_cases he : zaC ((zau e : ℝ)/(T*zam e)) = 0
    · simp [zcC,zbh,he]
    · have hx : (zau e : ℝ)/(T*zam e) ≤ 2 := by
        by_contra hn
        apply he
        exact zdY (Or.inr (le_of_lt (lt_of_not_ge hn)))
      have hmin : zbi T N u = 3 := min_eq_left hs3.le
      rw [hmin,zei hw (by linarith),zei hw (by linarith)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Classical
noncomputable def ziB {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else χ (n : ZMod q),by simp⟩
namespace PublishedInputs
end PublishedInputs
open Filter PublishedInputs
open scoped Topology
def znE : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ R : ℝ, ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, |t| ≤ X →
      R ≤ zlw (ziB χ) X t
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def zdH (J : ℕ) (ζ : Fin (J-1) → ℂ) (μ : ℂ)
    (A x : ℝ) : ℂ :=
  (∑ n ∈ Ioc 0 ⌊A*x⌋₊,
    (binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ n-μ))/(A*x : ℂ)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology
noncomputable def zce (F : ℕ → ℝ) (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M u : ℕ) (τ C : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ)
    (i k : Fin M) : ℝ :=
  zjl F P m B L T H M τ C c D σ i k
    ⟨zaf B (u+(i.val+1)),by simp [zaf]⟩
    ⟨zaf B (u+(k.val+1)),by simp [zaf]⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zaI (H : ℕ) : Finset ℤ := (Icc (-(H : ℤ)) H).erase 0
theorem zep {H : ℕ} {j : ℤ} :
    j ∈ zaI H ↔ j ≠ 0 ∧ j.natAbs ≤ H := by
  simp only [zaI, mem_erase, mem_Icc]
  constructor
  · rintro ⟨hj,hl,hu⟩
    refine ⟨hj,?_⟩
    have h : |j| ≤ (H : ℤ) := abs_le.mpr ⟨hl,hu⟩
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  · rintro ⟨hj,h⟩
    have h' : |j| ≤ (H : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast h
    exact ⟨hj,(abs_le.mp h').1,(abs_le.mp h').2⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zed (M : ℕ) (j : ℤ) : Finset ℤ :=
  (Icc 1 (M : ℤ)).filter (fun i => i+j ∈ Icc 1 (M : ℤ))
noncomputable def zcs (M V : ℕ) : Finset ℤ := Icc (1-(M : ℤ)) V
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zmZ (M : ℕ) (J : Finset ℤ) (K : ℤ → ℤ → ℝ) :
    (∑ j ∈ J, ∑ i ∈ zed M j, K j i) =
      ∑ i ∈ Icc 1 (M : ℤ), ∑ k ∈ Icc 1 (M : ℤ),
        if k-i ∈ J then K (k-i) i else 0 := by
  classical
  simp only [zed, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, ← sum_filter]
  apply sum_bij (fun j _ => i+j)
  · intro j hj
    have h := mem_filter.mp hj
    exact mem_filter.mpr ⟨h.2,by simpa using h.1⟩
  · intro a _ b _ hab
    omega
  · intro k hk
    have h := mem_filter.mp hk
    refine ⟨k-i, mem_filter.mpr ⟨h.2,?_⟩,?_⟩
    · simpa only [add_sub_cancel] using h.1
    · simp
  · intro j _
    simp
noncomputable def zel (M V : ℕ) (J : Finset ℤ)
    (K : ℤ → ℤ → ℝ) : ℝ :=
  (∑ s ∈ zcs M V, ∑ j ∈ J, ∑ i ∈ zed M j,
    if s+i ∈ Icc 1 (V : ℤ) then K j (s+i) else 0)/(M : ℝ)
theorem zjU (M V : ℕ) (J : Finset ℤ)
    (K : ℤ → ℤ → ℝ) :
    zel M V J K =
      (∑ s ∈ zcs M V, ∑ i ∈ Icc 1 (M : ℤ), ∑ k ∈ Icc 1 (M : ℤ),
        if k-i ∈ J ∧ s+i ∈ Icc 1 (V : ℤ) then K (k-i) (s+i) else 0)/(M : ℝ) := by
  unfold zel
  congr 1
  apply sum_congr rfl
  intro s _
  rw [zmZ]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  by_cases h : k-i ∈ J <;> simp [h]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zcq (B L : ℕ) (τ C : ℝ)
    (T N : ℕ) (F : ℕ → ℂ) (j n : ℤ) : ℝ :=
  (zbg B L τ C T N j n.toNat *
    (star (F n.toNat)*F ((n.toNat : ℤ)+j).toNat).re)/((B : ℝ)*T*N)
noncomputable def zcA (B L : ℕ) (τ C : ℝ)
    (T N H M : ℕ) (F : ℕ → ℂ) : ℝ :=
  zel M (zaW B N)
    (zaI T \ zaI H)
    (zcq B L τ C T N F)
theorem zgH (B L : ℕ) (τ C : ℝ)
    (T N H M : ℕ) (F : ℕ → ℂ) :
    zcA B L τ C T N H M F =
      (∑ s ∈ zcs M (zaW B N),
        ∑ i ∈ Icc 1 (M : ℤ), ∑ k ∈ Icc 1 (M : ℤ),
          if k-i ∈ zaI T \ zaI H ∧
              s+i ∈ Icc 1 (zaW B N : ℤ) then
            zcq B L τ C T N F (k-i) (s+i) else 0)/(M : ℝ) := by
  exact zjU ..
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
def zhq (M : ℕ) : Fin M ≃ (Icc (1 : ℤ) M) where
  toFun i := ⟨(i.val : ℤ)+1, mem_Icc.mpr ⟨by omega,by have h := i.isLt; omega⟩⟩
  invFun i := ⟨(i.val-1).toNat,by have h := mem_Icc.mp i.property; omega⟩
  left_inv i := by apply Fin.ext; simp
  right_inv i := by apply Subtype.ext; have h := mem_Icc.mp i.property; dsimp; omega
theorem zgp (M : ℕ) (f : ℤ → ℝ) :
    (∑ i : Fin M, f ((i.val : ℤ)+1)) = ∑ i ∈ Icc (1 : ℤ) M, f i := by
  calc
    _ = ∑ i : (Icc (1 : ℤ) M), f i.val := (zhq M).sum_comp (fun i => f i.val)
    _ = _ := sum_coe_sort _ _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zbE (B L : ℕ) (τ C : ℝ)
    (T N H M : ℕ) (s : ℤ) (i k : Fin M) : ℝ :=
  let j := ((k.val : ℤ)+1)-((i.val : ℤ)+1)
  let n := s+((i.val : ℤ)+1)
  if j ∈ zaI T \ zaI H ∧
      n ∈ Icc 1 (zaW B N : ℤ) then
    zbg B L τ C T N j n.toNat/((B : ℝ)*T*N)
  else 0
noncomputable def zcc (M : ℕ) (s : ℤ) (F : ℕ → ℂ) (i : Fin M) : ℂ :=
  F (s+((i.val : ℤ)+1)).toNat
theorem ziZ {ι : Type*} [Fintype ι]
    (K : ι → ι → ℝ) (z : ι → ℂ) :
    (zan K z).re = ∑ i, ∑ k, K i k*(star (z i)*z k).re := by
  simp [zan, mul_assoc]
theorem zgI (B L : ℕ) (τ C : ℝ)
    (T N H M : ℕ) (s : ℤ) (F : ℕ → ℂ) :
    (zan (zbE B L τ C T N H M s) (zcc M s F)).re =
      ∑ i ∈ Icc 1 (M : ℤ), ∑ k ∈ Icc 1 (M : ℤ),
        if k-i ∈ zaI T \ zaI H ∧
            s+i ∈ Icc 1 (zaW B N : ℤ) then
          zcq B L τ C T N F (k-i) (s+i) else 0 := by
  rw [ziZ]
  have hp (i k : Fin M) :
      zbE B L τ C T N H M s i k *
          (star (zcc M s F i)*zcc M s F k).re =
        if ((k.val : ℤ)+1)-((i.val : ℤ)+1) ∈ zaI T \ zaI H ∧
            s+((i.val : ℤ)+1) ∈ Icc 1 (zaW B N : ℤ) then
          zcq B L τ C T N F
            (((k.val : ℤ)+1)-((i.val : ℤ)+1)) (s+((i.val : ℤ)+1)) else 0 := by
    unfold zbE zcc
    dsimp only
    split_ifs with h
    · have hn : 0 ≤ s+((i.val : ℤ)+1) := le_trans (by norm_num) (mem_Icc.mp h.2).1
      have he : ((s+((i.val : ℤ)+1)).toNat : ℤ)+
          (((k.val : ℤ)+1)-((i.val : ℤ)+1)) = s+((k.val : ℤ)+1) := by
        rw [Int.toNat_of_nonneg hn]
        ring
      unfold zcq
      rw [he]
      ring
    · simp
  simp_rw [hp]
  calc
    _ = ∑ i : Fin M, ∑ k ∈ Icc 1 (M : ℤ),
        if k-((i.val : ℤ)+1) ∈ zaI T \ zaI H ∧
            s+((i.val : ℤ)+1) ∈ Icc 1 (zaW B N : ℤ) then
          zcq B L τ C T N F
            (k-((i.val : ℤ)+1)) (s+((i.val : ℤ)+1)) else 0 := by
      apply sum_congr rfl
      intro i _
      exact zgp M (fun k : ℤ =>
        if k-((i.val : ℤ)+1) ∈ zaI T \ zaI H ∧
            s+((i.val : ℤ)+1) ∈ Icc 1 (zaW B N : ℤ) then
          zcq B L τ C T N F
            (k-((i.val : ℤ)+1)) (s+((i.val : ℤ)+1)) else 0)
    _ = _ := zgp M (fun i : ℤ => ∑ k ∈ Icc 1 (M : ℤ),
      if k-i ∈ zaI T \ zaI H ∧
          s+i ∈ Icc 1 (zaW B N : ℤ) then
        zcq B L τ C T N F (k-i) (s+i) else 0)
theorem zgF (B L : ℕ) (τ C : ℝ)
    (T N H M : ℕ) (F : ℕ → ℂ) :
    zcA B L τ C T N H M F =
      (∑ s ∈ zcs M (zaW B N),
        (zan (zbE B L τ C T N H M s)
          (zcc M s F)).re)/(M : ℝ) := by
  rw [zgH]
  simp_rw [zgI]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ziU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → ι → ℝ) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 2) :
    ‖zan K z‖ ≤ 16*zcI K := by
  classical
  apply ziX K (zcI K) _ z hz
  intro f g hf hg
  apply zlX K (zcI K) _ f g hf hg
  intro s t
  exact le_sup' (fun st : (ι → Bool) × (ι → Bool) =>
    |zas K (fun i => cutSign (st.1 i)) (fun j => cutSign (st.2 j))|)
    (mem_univ (s,t))
theorem zfd (M : ℕ) (K : Fin M → Fin M → ℝ)
    (z : Fin M → ℂ) (hz : ∀ i, ‖z i‖ ≤ 2) :
    |(zan K z).re|/(M : ℝ) ≤ 16*zaE K := by
  have h := (Complex.abs_re_le_norm (zan K z)).trans
    (ziU K z hz)
  have hd := div_le_div_of_nonneg_right h (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
  simpa only [zaE,Fintype.card_fin,mul_div_assoc] using hd
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem zja {ι : Type*} [Fintype ι]
    (K J : ι → ι → ℝ) (z : ι → ℂ) :
    zan (fun i k => K i k-J i k) z = zan K z-zan J z := by
  simp only [zan,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
theorem zlf {M : ℕ} (hM : 0 < M)
    (K J : Fin M → Fin M → ℝ) (z : Fin M → ℂ) (hz : ∀ i, ‖z i‖ ≤ 2) :
    |(zan K z).re|/(M : ℝ) ≤ |(zan J z).re|/(M : ℝ)+
      16*zaE (fun i k => K i k-J i k) := by
  have h := zfd M (fun i k => K i k-J i k) z hz
  rw [zja,Complex.sub_re] at h
  have ht : |(zan K z).re| ≤
      |(zan K z).re-(zan J z).re|+|(zan J z).re| := by
    simpa only [sub_add_cancel] using abs_add_le
      ((zan K z).re-(zan J z).re) (zan J z).re
  apply (div_le_div_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ M)).trans
  rw [add_div]
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
theorem zli {B L T H M : ℕ} {τ C δ A : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (hM : 0 < M) (hA : 0 ≤ A)
    (hbound : ∀ S : Fin M → Finset ℕ,
      (∑ i, ∑ k, |zaj B L T H M τ C S (zay B T) i k|) ≤ A)
    (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ K : ℕ, K ≤ J*N →
      (∑ u ∈ range K, zaE (fun i k =>
        zaj B L T H M τ C (fun j => zaf B (u+(j.val+1)))
          (zby B T N u δ) i k-
        zaj B L T H M τ C (fun j => zaf B (u+(j.val+1)))
          (zaS B T δ ((u : ℝ)/((T : ℝ)*(N+1)))) i k))/(N : ℝ) < ε := by
  let c := (J : ℝ)*A/((T : ℝ)*δ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hlim := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) c
  filter_upwards [hlim.eventually (Iio_mem_nhds hε),eventually_gt_atTop 0] with N hN hN0
  intro K hK
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hbound' (u : ℕ) : zaE (fun i k =>
        zaj B L T H M τ C (fun j => zaf B (u+(j.val+1)))
          (zby B T N u δ) i k-
        zaj B L T H M τ C (fun j => zaf B (u+(j.val+1)))
          (zaS B T δ ((u : ℝ)/((T : ℝ)*(N+1)))) i k) ≤
      A/((T : ℝ)*(N+1)*δ) := by
    apply (zjN hT hδ _).trans
    have h := div_le_div_of_nonneg_right (hbound (fun j => zaf B (u+(j.val+1)))) hMr.le
    have h' : zcj (zaj B L T H M τ C
      (fun j => zaf B (u+(j.val+1))) (zay B T)) ≤ A/(M : ℝ) := by
      simpa only [zcj,Fintype.card_fin] using h
    apply (mul_le_mul_of_nonneg_left h' (by positivity :
      (0 : ℝ) ≤ (M : ℝ)/((T : ℝ)*(N+1)*δ))).trans_eq
    field_simp
  calc
    _ ≤ ((K : ℝ)*(A/((T : ℝ)*(N+1)*δ)))/(N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hNr.le
      exact (sum_le_sum (fun u _ => hbound' u)).trans_eq (by simp)
    _ ≤ (((J : ℝ)*N)*(A/((T : ℝ)*(N+1)*δ)))/(N : ℝ) := by
      gcongr
      exact_mod_cast hK
    _ = c/((N : ℝ)+1) := by dsimp [c]; field_simp
    _ ≤ c/(N : ℝ) := div_le_div_of_nonneg_left hc hNr (by linarith)
    _ < ε := hN
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def zdp (B L T H M N u : ℕ) (τ C δ : ℝ) : ℝ :=
  zaE (fun i k =>
    zaj B L T H M τ C (fun j => zaf B (u+(j.val+1)))
      (zbN B T N u) i k-
    zaj B L T H M τ C (fun j => zaf B (u+(j.val+1)))
      (zaS B T δ ((u : ℝ)/((T : ℝ)*(N+1)))) i k)
theorem zkl
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hMertens : PublishedInputs.PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 1 ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) (hτsmall : τ ≤ zaK) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ B : ℕ in atTop, ∀ (T H M : ℕ) (C δ : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → 0 < M → M ≤ B^2 → 0 < δ →
      ∀ (J : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ K : ℕ, K ≤ J*N →
        (∑ u ∈ range K, zdp B L T H M N u τ C δ)/(N : ℝ) <
          A*(T : ℝ)*δ+ε := by
  obtain ⟨A,hA,hmean⟩ := zhh hFord hMertens hL hτ hτsmall
  refine ⟨2*A,by positivity,?_⟩
  filter_upwards [hmean,zeV hL hτ hτsmall] with B hb hm
  intro T H M C δ hT hTs hM hM2 hδ J ε hε
  have hχ : ∀ e : zad M,
      0 ≤ zay B T e ∧ zay B T e ≤ 1 := by
    intro e
    refine ⟨zcL B T e,?_⟩
    change zaC _*zaC _*zaC _ ≤ 1
    exact (mul_le_mul
      (mul_le_mul (zba _).2 (zba _).2
        (zba _).1 (by norm_num))
      (zba _).2 (zba _).1 (by norm_num)).trans_eq
      (by norm_num)
  have hhalf : 0 < ε/2 := by linarith
  filter_upwards [zkf (B := B) (L := L) (H := H)
      (τ := τ) (C := C) hT hM hδ hhalf,
    zli hT hδ hM
      (by positivity : (0 : ℝ) ≤ 2*(M : ℝ)^2*(B : ℝ)^2)
      (fun S => (hm C T H M S (zay B T) hχ).1) J hhalf] with N hn ho
  intro K hK
  have ht : (∑ u ∈ range K, zdp B L T H M N u τ C δ)/(N : ℝ) ≤
      (∑ u ∈ range K, zaE (fun i k =>
        zaj B L T H M τ C (fun j => zaf B (u+(j.val+1)))
          (zbN B T N u) i k-
        zaj B L T H M τ C (fun j => zaf B (u+(j.val+1)))
          (zby B T N u δ) i k))/(N : ℝ)+
      (∑ u ∈ range K, zaE (fun i k =>
        zaj B L T H M τ C (fun j => zaf B (u+(j.val+1)))
          (zby B T N u δ) i k-
        zaj B L T H M τ C (fun j => zaf B (u+(j.val+1)))
          (zaS B T δ ((u : ℝ)/((T : ℝ)*(N+1)))) i k))/(N : ℝ) := by
    rw [← add_div,← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact sum_le_sum (fun _ _ => zen _ _ _)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hbase : (2*(T : ℝ)*δ/(M : ℝ))*zcb B L T H M τ C ≤
      2*A*(T : ℝ)*δ := by
    apply (mul_le_mul_of_nonneg_left (hb T H M C hT hTs hM hM2) (by positivity)).trans_eq
    field_simp
  have hnK := hn K
  have hoK := ho K hK
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem zkq {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ zaK) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T n : ℕ) (g : zbK),
      zcv B L τ C T g n/(B : ℝ) ≤ 1 := by
  filter_upwards [zgn hL hτ hτsmall,eventually_ge_atTop 1] with B hB hB1
  intro C T n g
  let a := ∏ p ∈ g.2.1, p
  let b := ∏ p ∈ g.2.2, p
  let c := ∏ p ∈ g.1, p
  let j := zch g
  let W := fun d m => zaq B L τ C d*zbT B L τ C m
  have hW d m : 0 ≤ W d m := mul_nonneg (zbQ _ _ _ _ _)
    (zbR _ _ _ _ _)
  have hc : zbM B c*W c (zbb a b c n) ≤
      W c (zbb a b c n) :=
    mul_le_of_le_one_left (hW _ _) (zba _).2
  have ha : W a (n/b)*zbh T a c ≤ W a (n/b) :=
    mul_le_of_le_one_right (hW _ _) (zba _).2
  have hb : W b (((n : ℤ)+j).toNat/a)*zbh T b c ≤ W b (((n : ℤ)+j).toNat/a) :=
    mul_le_of_le_one_right (hW _ _) (zba _).2
  have hp : zcv B L τ C T g n ≤
      W c (zbb a b c n)*W a (n/b)*W b (((n : ℤ)+j).toNat/a) := by
    change (zbM B c*zaq B L τ C c*
      zbT B L τ C (zbb a b c n))*
      (W a (n/b)*zbh T a c)*
      (W b (((n : ℤ)+j).toNat/a)*zbh T b c) ≤ _
    rw [mul_assoc (zbM B c)]
    exact mul_le_mul (mul_le_mul hc ha (mul_nonneg (hW _ _) (zba _).1)
      (hW _ _)) hb (mul_nonneg (hW _ _) (zba _).1)
        (mul_nonneg (hW _ _) (hW _ _))
  calc
    _ ≤ (W c (zbb a b c n)*W a (n/b)*W b (((n : ℤ)+j).toNat/a))/(B : ℝ) :=
      div_le_div_of_nonneg_right hp (Nat.cast_nonneg B)
    _ ≤ (B : ℝ)^(-(7/100 : ℝ)) := hB C c a b _ _ _
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hB1) (by norm_num)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def zbc (B L T H M N u : ℕ) (τ C : ℝ) (i k : Fin M) : ℝ :=
  if H < ((k.val : ℤ)-i.val).natAbs then
    zbg B L τ C T N ((k.val : ℤ)-i.val) (u+(i.val+1))/(B : ℝ)
  else 0
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def zcT (B L T H M N u : ℕ) (τ C : ℝ) : ℝ :=
  zaE (fun i k => zbc B L T H M N u τ C i k-
    zaj B L T H M τ C (fun i => zaf B (u+(i.val+1)))
      (zbN B T N u) i k)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem zjd
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
    (B L T H M u : ℕ) (τ C w σ : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) :
    zcD P m B L T H M τ C w c D σ u =
      zaE (fun i k =>
        zaj B L T H M τ C
          (fun j => zaf B (u+(j.val+1))) (zaS B T w σ) i k-
        zce zcm P m B L T H M u τ C c D σ i k) := by
  let S : Fin M → (zaa B).powerset := fun i =>
    ⟨zaf B (u+(i.val+1)),by simp [zaf]⟩
  have hS : zbv B M (zbu B M u) = S := by
    funext i
    apply Subtype.ext
    exact zfY B M u i
  unfold zcD
  rw [hS]
  apply congrArg zaE
  funext i k
  change zdT (zcJ B L T H M τ C (zaS B T w σ)) S i k-
      zfi P m B L T H M τ C c D σ i k (S i) (S k) = _
  rw [zfK]
  rfl
theorem zki
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
    (B L T H M N u : ℕ) (τ C w : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ)
    (hT : 0 < T) (hM : 0 < M) (hw : 0 < w)
    (z : Fin M → ℂ) (hz : ∀ i, ‖z i‖ ≤ 2) :
    |(zan (zbc B L T H M N u τ C) z).re|/(M : ℝ) ≤
      |(zan (zce zcm P m B L T H M u τ C c D
        (zbi T N u)) z).re|/(M : ℝ)+
      16*(zcT B L T H M N u τ C+
        zdp B L T H M N u τ C w+
        zcD P m B L T H M τ C w c D (zbi T N u) u) := by
  apply (zlf hM (zbc B L T H M N u τ C)
    (zce zcm P m B L T H M u τ C c D
      (zbi T N u)) z hz).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hh := (zen
    (zbc B L T H M N u τ C)
    (zaj B L T H M τ C (fun j => zaf B (u+(j.val+1)))
      (zbN B T N u))
    (zce zcm P m B L T H M u τ C c D
      (zbi T N u)))
  have hr := zen
    (zaj B L T H M τ C (fun j => zaf B (u+(j.val+1)))
      (zbN B T N u))
    (zaj B L T H M τ C (fun j => zaf B (u+(j.val+1)))
      (zaS B T w (zbi T N u)))
    (zce zcm P m B L T H M u τ C c D
      (zbi T N u))
  have he : zaS (M := M) B T w (zbi T N u) =
      zaS B T w ((u : ℝ)/((T : ℝ)*(N+1))) :=
    funext (zlP hT hw B N u)
  rw [← zjd] at hr
  rw [he] at hr
  simpa only [zcT,zdp,add_assoc] using
    hh.trans (add_le_add le_rfl hr)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem zhr (M V K : ℕ) (f : ℤ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ s, 0 ≤ f s) (hleft : ∀ s < 0, f s ≤ D)
    (hsupport : ∀ s : ℤ, (K : ℤ) ≤ s → f s = 0) :
    (∑ s ∈ zcs M V, f s) ≤ (M : ℝ)*D+∑ u ∈ range K, f (u : ℤ) := by
  let U := Ico (1-(M : ℤ)) 0 ∪ (range K).image (fun u : ℕ => (u : ℤ))
  have heq : (∑ s ∈ zcs M V ∩ U, f s) = ∑ s ∈ zcs M V, f s := by
    apply sum_subset inter_subset_left
    intro s hs hn
    have hs' := mem_Icc.mp hs
    have hsu : s ∉ U := by intro hu; exact hn (mem_inter.mpr ⟨hs,hu⟩)
    apply hsupport
    by_contra hk
    have hk' : s < (K : ℤ) := lt_of_not_ge hk
    apply hsu
    by_cases hz : s < 0
    · exact mem_union_left _ (mem_Ico.mpr ⟨hs'.1,hz⟩)
    · apply mem_union_right
      apply mem_image.mpr
      refine ⟨s.toNat,mem_range.mpr ?_,?_⟩
      · omega
      · exact Int.toNat_of_nonneg (le_of_not_gt hz)
  rw [← heq]
  calc
    _ ≤ ∑ s ∈ U, f s := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun s _ _ => hf s)
    _ ≤ (∑ s ∈ Ico (1-(M : ℤ)) 0, f s)+∑ s ∈ (range K).image (fun u : ℕ => (u : ℤ)), f s :=
      zng _ _ f hf
    _ ≤ (M : ℝ)*D+∑ u ∈ range K, f (u : ℤ) := by
      apply add_le_add
      · calc
          _ ≤ ((Ico (1-(M : ℤ)) 0).card : ℝ)*D :=
            (sum_le_sum (fun s hs => hleft s (mem_Ico.mp hs).2)).trans_eq (by simp)
          _ ≤ (M : ℝ)*D := by
            apply mul_le_mul_of_nonneg_right _ hD
            exact_mod_cast (show (Ico (1-(M : ℤ)) 0).card ≤ M by rw [Int.card_Ico]; omega)
      · rw [sum_image]
        intro a _ b _ hab
        exact Int.ofNat_injective hab
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem zlV {B L T N n : ℕ} {τ C : ℝ} {j : ℤ}
    (hn : n ∉ Icc 1 (zaW B N)) :
    zbg B L τ C T N j n = 0 := by
  unfold zbg
  apply sum_eq_zero
  intro g hg
  have hh : ¬ (zch g = j ∧ n ∈ zdq N g) :=
    fun h => hn (zkt hg h.2)
  exact if_neg hh
theorem zgL (B L T H M N u : ℕ) (τ C : ℝ) (i k : Fin M) :
    zbE B L τ C T N H M (u : ℤ) i k =
      zbc B L T H M N u τ C i k/((T : ℝ)*N) := by
  have hj : ((k.val : ℤ)+1)-((i.val : ℤ)+1) = (k.val : ℤ)-i.val := by ring
  have hn : (u : ℤ)+((i.val : ℤ)+1) = ((u+(i.val+1) : ℕ) : ℤ) := by push_cast; ring
  unfold zbE zbc
  dsimp only
  rw [hj,hn,Int.toNat_natCast]
  let j : ℤ := (k.val : ℤ)-i.val
  let n := u+(i.val+1)
  change (if j ∈ zaI T \ zaI H ∧
      (n : ℤ) ∈ Icc 1 (zaW B N : ℤ)
    then zbg B L τ C T N j n/((B : ℝ)*T*N) else 0) =
      (if H < j.natAbs then zbg B L τ C T N j n/(B : ℝ) else 0)/((T : ℝ)*N)
  by_cases hlag : j ∈ zaI T \ zaI H
  · have hspec : (j ≠ 0 ∧ j.natAbs ≤ T) ∧ ¬ (j ≠ 0 ∧ j.natAbs ≤ H) := by
      simpa only [Finset.mem_sdiff,zep] using hlag
    have hH : H < j.natAbs := by omega
    by_cases hv : (n : ℤ) ∈ Icc 1 (zaW B N : ℤ)
    · rw [if_pos ⟨hlag,hv⟩,if_pos hH,div_div]
      congr 1
      ring
    · have hvn : n ∉ Icc 1 (zaW B N) := by
        intro h
        apply hv
        exact mem_Icc.mpr ⟨by exact_mod_cast (mem_Icc.mp h).1,by exact_mod_cast (mem_Icc.mp h).2⟩
      rw [if_neg (fun h => hv h.2),if_pos hH,zlV hvn]
      simp only [zero_div]
  · have hcond : ¬ (j ∈ zaI T \ zaI H ∧
        (n : ℤ) ∈ Icc 1 (zaW B N : ℤ)) := fun h => hlag h.1
    rw [if_neg hcond]
    by_cases hH : H < j.natAbs
    · have hj0 : j ≠ 0 := by intro hz; simp [hz] at hH
      have hlarge : T ≤ j.natAbs := by
        by_contra hh
        apply hlag
        exact Finset.mem_sdiff.mpr ⟨zep.mpr ⟨hj0,by omega⟩,
          fun h => (Nat.not_le_of_lt hH) (zep.mp h).2⟩
      rw [if_pos hH,zlT B L τ C T N j n hlarge]
      simp only [zero_div]
    · simp only [hH,ite_false,zero_div]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem zks {B L T N n : ℕ} {τ C : ℝ}
    (hB : 0 < B) (hT : 0 < T) {g : zbK}
    (hg : g ∈ zbZ B T) (he : n ∈ zdq N g)
    (hw : zcv B L τ C T g n ≠ 0) : n < 2*T*N := by
  have hs := zkr hB hT τ C hg rfl hw
  have hsub := zku hg
  have ha : 0 < ∏ p ∈ g.2.1, p := prod_pos (fun p hp => (zbm B p (hsub.2.1 hp)).pos)
  have hc : 0 < ∏ p ∈ g.1, p := prod_pos (fun p hp => (zbm B p (hsub.1 hp)).pos)
  have hrel := (mem_filter.mp hg).2
  have hb := ((zfP hB).mp (mem_filter.mp hs).2.2.2).2.2.2
  exact zjy ha hc hrel.2.2.2.1 hrel.2.2.2.2
    (by simpa only [zfv,mul_assoc] using hb) he
theorem zlS {B L T N n : ℕ} {τ C : ℝ}
    (hB : 0 < B) (hT : 0 < T) (j : ℤ) (hn : 2*T*N ≤ n) :
    zbg B L τ C T N j n = 0 := by
  unfold zbg
  apply sum_eq_zero
  intro g hg
  split_ifs with hh
  · by_contra hw
    exact (not_lt_of_ge hn) (zks hB hT hg hh.2 hw)
  · rfl
theorem zjW {B L T H M N u : ℕ} {τ C : ℝ}
    (hB : 0 < B) (hT : 0 < T) (hu : 2*T*N ≤ u) :
    zbc B L T H M N u τ C = fun _ _ => 0 := by
  funext i k
  unfold zbc
  split_ifs
  · rw [zlS hB hT _ (by omega),zero_div]
  · rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem zlW {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ zaK) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T N : ℕ) (j : ℤ) (n : ℕ),
      zbg B L τ C T N j n/(B : ℝ) ≤ (zbZ B T).card := by
  filter_upwards [zkq hL hτ hτsmall] with B hb
  intro C T N j n
  unfold zbg
  rw [sum_div]
  calc
    _ ≤ ∑ _g ∈ zbZ B T, (1 : ℝ) := by
      apply sum_le_sum
      intro g _
      split_ifs
      · exact hb C T n g
      · simp
    _ = _ := by simp
theorem zgK {B L T N H M : ℕ} {τ C R : ℝ}
    (hR : 0 ≤ R)
    (hraw : ∀ j n, zbg B L τ C T N j n/(B : ℝ) ≤ R)
    (s : ℤ) (i k : Fin M) :
    |zbE B L τ C T N H M s i k| ≤ R/((T : ℝ)*N) := by
  unfold zbE
  dsimp only
  split_ifs
  · have hp := zlU B L τ C T N
      (((k.val : ℤ)+1)-((i.val : ℤ)+1)) (s+((i.val : ℤ)+1)).toNat
    rw [abs_of_nonneg (div_nonneg hp (by positivity)),
      show (B : ℝ)*T*N = (B : ℝ)*((T : ℝ)*N) by ring,← div_div]
    exact div_le_div_of_nonneg_right (hraw _ _) (by positivity)
  · simp only [abs_zero]
    positivity
theorem zgJ {B L T N H M : ℕ} {τ C R : ℝ}
    (hM : 0 < M) (hR : 0 ≤ R)
    (hraw : ∀ j n, zbg B L τ C T N j n/(B : ℝ) ≤ R)
    (s : ℤ) (F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 2) :
    |(zan (zbE B L τ C T N H M s) (zcc M s F)).re|/(M : ℝ) ≤
      16*(M : ℝ)*(R/((T : ℝ)*N)) := by
  apply (zfd M _ _ (fun i => hF _)).trans
  have hc := zkJ hM (zbE B L τ C T N H M s)
    (zgK hR hraw s)
  exact (mul_le_mul_of_nonneg_left ((zfG _).trans hc)
    (by norm_num : (0 : ℝ) ≤ 16)).trans_eq (by ring)
theorem ziV {ι : Type*} [Fintype ι]
    (K : ι → ι → ℝ) (z : ι → ℂ) (c : ℝ) :
    zan (fun i k => K i k/c) z = zan K z/(c : ℂ) := by
  simp only [zan,Complex.ofReal_div,div_mul_eq_mul_div,sum_div]
theorem zeE (B L T H M N u : ℕ) (τ C : ℝ) (F : ℕ → ℂ) :
    (zan (zbE B L τ C T N H M (u : ℤ))
      (zcc M (u : ℤ) F)).re =
    (zan (zbc B L T H M N u τ C) (fun i => F (u+(i.val+1)))).re/
      ((T : ℝ)*N) := by
  have hmat := funext (fun i => funext (fun k => zgL B L T H M N u τ C i k))
  have hz : zcc M (u : ℤ) F = fun i => F (u+(i.val+1)) := by
    funext i
    apply congrArg F
    omega
  rw [hmat,hz,ziV]
  generalize zan (zbc B L T H M N u τ C) (fun i => F (u+(i.val+1))) = z
  change (z/(((T : ℝ)*N : ℝ) : ℂ)).re = z.re/((T : ℝ)*N)
  rw [Complex.div_ofReal_re]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem zgG {B L T H M N : ℕ} {τ C R : ℝ}
    (hB : 0 < B) (hT : 0 < T) (hM : 0 < M) (hR : 0 ≤ R)
    (hraw : ∀ j n, zbg B L τ C T N j n/(B : ℝ) ≤ R)
    (F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 2) :
    |zcA B L τ C T N H M F| ≤
      16*(M : ℝ)^2*R/((T : ℝ)*N)+
      (∑ u ∈ range (2*T*N),
        |(zan (zbc B L T H M N u τ C)
          (fun i => F (u+(i.val+1)))).re|/(M : ℝ))/((T : ℝ)*N) := by
  let f := fun s : ℤ =>
    |(zan (zbE B L τ C T N H M s) (zcc M s F)).re|/(M : ℝ)
  have hf : ∀ s, 0 ≤ f s := fun s => div_nonneg (abs_nonneg _) (Nat.cast_nonneg M)
  have hs : ∀ s : ℤ, (2*T*N : ℕ) ≤ s → f s = 0 := by
    intro s hs
    have hs0 : 0 ≤ s := (by positivity : (0 : ℤ) ≤ (2*T*N : ℕ)).trans hs
    have he : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs0
    have hn : 2*T*N ≤ s.toNat := by omega
    dsimp only [f]
    rw [← he,zeE,
      zjW hB hT hn]
    simp [zan]
  have hsum := zhr M (zaW B N) (2*T*N) f
    (show 0 ≤ 16*(M : ℝ)*(R/((T : ℝ)*N)) by positivity) hf
    (fun s _ => zgJ hM hR hraw s F hF) hs
  have hstart : |zcA B L τ C T N H M F| ≤
      ∑ s ∈ zcs M (zaW B N), f s := by
    rw [zgF]
    simp only [abs_div,abs_of_nonneg (show (0 : ℝ) ≤ M from Nat.cast_nonneg M)]
    exact (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg M)).trans_eq (sum_div _ _ _)
  apply hstart.trans (hsum.trans_eq ?_)
  have hpoint (u : ℕ) : f (u : ℤ) =
      (|(zan (zbc B L T H M N u τ C)
          (fun i => F (u+(i.val+1)))).re|/(M : ℝ))/((T : ℝ)*N) := by
    dsimp only [f]
    rw [zeE,abs_div,abs_of_nonneg (by positivity : 0 ≤ (T : ℝ)*N)]
    ring
  simp_rw [hpoint]
  rw [← sum_div]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem zkh
    (hFord : FordUpperSieveInput) (hM : PrimeReciprocalMertensInput)
    (finite_graph_arithmetic_fluctuation : ∀ {L : ℕ} (hL : 1 ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) (hτsmall : τ ≤ zaK),
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ),
        0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → T ≤ zab B →
        0 < M → M ≤ B^2 → (M : ℝ) ≤ Real.exp B →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ N : ℕ,
          (∑ u ∈ range K, zcT B L T H M N u τ C)/(K : ℝ) < E B+ε)
    (counting_sampling_actual_scale : ∀ {L A : ℕ} {cap : ℝ} (hL : 10000 ≤ L) (hA : 0 < A) (hcap : 0 < cap),
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ cap ∧ τ ≤ zaK ∧
      ∀ w ε : ℝ, 0 < w → 0 < ε →
      ∃ P : MvPolynomial (Fin 4) ℝ, ∃ c : (Fin 4 →₀ ℕ) → ℕ → ℝ,
      (∀ d, c d 0 = zdy (1/2) ∧ 0 < c d 0) ∧
      ∃ D m : (Fin 4 →₀ ℕ) → ℕ, (∀ d, 0 < m d) ∧
      ∃ Cmin Kerror : ℝ, 0 ≤ Cmin ∧ 0 ≤ Kerror ∧
      ∀ᶠ B : ℕ in atTop, ∀ C : ℝ, Cmin ≤ C →
      ∀ J : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
        (∑ u ∈ range (J*N), zcD P m B L (zag B)
          (zag B/A) (A*zag B) τ C w c D
          (zbi (zag B) N u) u)/(N : ℝ) <
          (J : ℝ)*(ε+Kerror/(B : ℝ))+δ)
    (counting_model_prefix_mean_proved : ∀ {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (zdH J ζ μ D) atTop (𝓝 0))
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d, 0 < m d)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (hc : ∀ d, c d 0 = zdy (1/2)) (D : (Fin 4 →₀ ℕ) → ℕ)
    {η K : ℝ} (hη : 0 < η) (hK : 0 < K)
    (scale : ℕ → ℝ) (T H R M : ℕ → ℕ) (L : ℕ) (τ C : ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hR : Tendsto R atTop atTop)
    (hRT : Tendsto (fun B => (R B : ℝ)/(T B : ℝ)) atTop (𝓝 0))
    (hvalid : ∀ᶠ B in atTop, 0 < T B ∧ Real.log (T B) ≤ (B : ℝ)/10 ∧ η*T B ≤ H B)
    (hMpos : ∀ᶠ B in atTop, 0 < M B),
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      ∀ (σ : ℕ → ℝ), (∀ u, |σ u| ≤ 3) →
      let z := fun k => binLabel (fun j : Fin (J-1) => primeBin (scale n) J (j.val+1)) ζ k-μ
      (∑ u ∈ range ⌊K*T B*scale n⌋₊,
        |(zan (zce zcm P m B L
          (T B) (H B) (M B) u τ C c D (σ u))
          (fun i => z (u+(i.val+1)))).re|/(M B : ℝ))/(T B*scale n) < ε)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (zdH J ζ μ D) atTop (𝓝 0))
    {A L : ℕ} {cap : ℝ} (hA : 0 < A) (hL : 10000 ≤ L) (hcap : 0 < cap) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ cap ∧ τ ≤ zaK ∧
    ∀ ε : ℝ, 0 < ε → ∃ Cmin : ℝ, 0 ≤ Cmin ∧ ∀ C : ℝ, Cmin ≤ C →
    ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      let T := zag B
      let z := fun n => binLabel (fun j : Fin (J-1) => primeBin (N : ℝ) J (j.val+1)) ζ n-μ
      (∑ u ∈ range (4*T*N), |(zan
        (zbc B L T (T/A) (A*T) N u τ C) (fun i => z (u+(i.val+1)))).re|/(A*T : ℕ)) /
          ((T : ℝ)*N) < ε := by
  obtain ⟨τ,hτ,hτcap,hτsmall,hsample⟩ := counting_sampling_actual_scale hL hA hcap
  obtain ⟨E,hE,hfluct⟩ := finite_graph_arithmetic_fluctuation (by omega : 1 ≤ L) hτ.le hτsmall
  obtain ⟨a,ha,hramp⟩ := zkl hFord hM (by omega : 1 ≤ L) hτ.le hτsmall
  refine ⟨τ,hτ,hτcap,hτsmall,?_⟩
  intro ε hε
  let d := ε/1024
  have hd : 0 < d := by dsimp [d]; positivity
  let w := d/(a+1)
  have hw : 0 < w := by dsimp [w]; positivity
  have haw : a*w ≤ d := by
    apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : a ≤ a+1) hw.le).trans_eq
    dsimp [w]
    field_simp
  obtain ⟨P,c,hc,D,m,hm,Cmin,Kerror,hCmin,hKerror,hs⟩ := hsample w d hw hd
  refine ⟨Cmin,hCmin,?_⟩
  intro C hC
  have hvalid : ∀ᶠ B : ℕ in atTop, 0 < zag B ∧
      Real.log (zag B : ℝ) ≤ (B : ℝ)/10 ∧
      (1/(2*(A : ℝ)))*zag B ≤ ((zag B/A : ℕ) : ℝ) := by
    filter_upwards [zea,zjo hA] with B ht hb
    exact ⟨ht.1,ht.2.2.2.2.1,hb.1⟩
  have hMp : ∀ᶠ B : ℕ in atTop, 0 < A*zag B :=
    (zea).mono fun _ h => Nat.mul_pos hA h.1
  have hmodel := counting_model_prefix_mean_proved hJ ζ hζ μ hμ hmean
    P m hm c (fun d => (hc d).1) D (by positivity : 0 < 1/(2*(A : ℝ))) (by norm_num : (0 : ℝ) < 4)
    (fun N : ℕ => (N : ℝ)) zag (fun B => zag B/A)
    zej (fun B => A*zag B) L τ C
    tendsto_natCast_atTop_atTop zjn zjm
    hvalid hMp d hd
  have hKlim := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) Kerror
  filter_upwards [hs,hfluct,hramp,hmodel,zea,
    zdZ A,hMp,
    hE.eventually (Iio_mem_nhds hd),hKlim.eventually (Iio_mem_nhds hd),
    (show ∀ᶠ B : ℕ in atTop, (B : ℝ)^2 ≤ Real.exp B from by
      have hh := ((isLittleO_rpow_exp_pos_mul_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
      filter_upwards [hh.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with B hb
      have hb' : (B : ℝ)^2/Real.exp B ≤ 1 := by simpa only [Function.comp_apply,one_mul,Real.rpow_two] using hb
      exact (div_le_one (Real.exp_pos (B : ℝ))).mp hb')] with B hs hf hr hmod ht hM2 hM0 he hk hMexp
  let T := zag B
  have hT : 0 < T := ht.1
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hMb : ((A*T : ℕ) : ℝ) ≤ Real.exp B := (by exact_mod_cast hM2 : ((A*T : ℕ) : ℝ) ≤ (B : ℝ)^2).trans hMexp
  have hfl := hf C T (T/A) (A*T) hT ht.2.1 ht.2.2.1 hM0 hM2 hMb d hd
  have hfl' := (tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N (by omega : 0 < 4*T)) tendsto_id).eventually hfl
  filter_upwards [hs C hC (4*T) d hd,hr T (T/A) (A*T) C w hT ht.2.1 hM0 hM2 hw (4*T) d hd,
    hmod,hfl',eventually_gt_atTop 0] with N hsampleN hrampN hmodelN hflN hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hTN : 0 < (T : ℝ)*N := mul_pos hTr hNr
  let z := fun n => binLabel (fun j : Fin (J-1) => primeBin (N : ℝ) J (j.val+1)) ζ n-μ
  let S := range (4*T*N)
  let f := fun u => zcT B L T (T/A) (A*T) N u τ C
  let r := fun u => zdp B L T (T/A) (A*T) N u τ C w
  let s := fun u => zcD P m B L T (T/A) (A*T) τ C w c D
    (zbi T N u) u
  let q := fun u => |(zan (zce zcm P m B L T (T/A) (A*T) u τ C c D
    (zbi T N u)) (fun i => z (u+(i.val+1)))).re|/((A*T : ℕ) : ℝ)
  have hfmean : (∑ u ∈ S, f u)/((T : ℝ)*N) < 8*d := by
    have hh := hflN N
    have heq : (∑ u ∈ S, f u)/((T : ℝ)*N) = 4*((∑ u ∈ S, f u)/((4*T*N : ℕ) : ℝ)) := by
      push_cast
      field_simp
    rw [heq]
    exact (mul_lt_mul_of_pos_left hh (by norm_num : (0 : ℝ) < 4)).trans_le (by linarith)
  have hrmean : (∑ u ∈ S, r u)/((T : ℝ)*N) < 2*d := by
    have hh := hrampN (4*T*N) le_rfl
    rw [show (∑ u ∈ S, r u)/((T : ℝ)*N) = ((∑ u ∈ S, r u)/(N : ℝ))/(T : ℝ) by ring]
    apply (div_lt_iff₀ hTr).mpr
    have hawT := mul_le_mul_of_nonneg_right haw hTr.le
    have hdT := mul_le_mul_of_nonneg_left hT1 hd.le
    change (∑ u ∈ S, r u)/(N : ℝ) < a*(T : ℝ)*w+d at hh
    nlinarith
  have hsmean : (∑ u ∈ S, s u)/((T : ℝ)*N) < 9*d := by
    rw [show (∑ u ∈ S, s u)/((T : ℝ)*N) = ((∑ u ∈ S, s u)/(N : ℝ))/(T : ℝ) by ring]
    apply (div_lt_iff₀ hTr).mpr
    have hh := mul_lt_mul_of_pos_left hk (mul_pos (by norm_num : (0 : ℝ) < 4) hTr)
    have hdT := mul_le_mul_of_nonneg_left hT1 hd.le
    change (∑ u ∈ S, s u)/(N : ℝ) < ((4*T : ℕ) : ℝ)*(d+Kerror/(B : ℝ))+d at hsampleN
    push_cast at hsampleN
    nlinarith
  have hqmean : (∑ u ∈ S, q u)/((T : ℝ)*N) < d := by
    have hh := hmodelN (zbi T N) (zje T N)
    have hfloor : ⌊(4 : ℝ)*T*N⌋₊ = 4*T*N := by
      have heq : (4 : ℝ)*T*N = ((4*T*N : ℕ) : ℝ) := by push_cast; ring
      rw [heq,Nat.floor_natCast]
    change (∑ u ∈ range ⌊(4 : ℝ)*T*N⌋₊, q u)/((T : ℝ)*N) < d at hh
    rwa [hfloor] at hh
  have hpoint (u : ℕ) := zki P m B L T (T/A) (A*T) N u τ C w c D
    hT hM0 hw (fun i => z (u+(i.val+1))) (fun i => zfS _ ζ hζ μ hμ _)
  have hsum := div_le_div_of_nonneg_right (sum_le_sum (fun u (_ : u ∈ S) => hpoint u)) hTN.le
  have hsum' : (∑ u ∈ S, |(zan (zbc B L T (T/A) (A*T) N u τ C)
      (fun i => z (u+(i.val+1)))).re|/((A*T : ℕ) : ℝ))/((T : ℝ)*N) ≤
      (∑ u ∈ S, q u)/((T : ℝ)*N)+16*((∑ u ∈ S, f u)/((T : ℝ)*N)+
        (∑ u ∈ S, r u)/((T : ℝ)*N)+(∑ u ∈ S, s u)/((T : ℝ)*N)) := by
    change (∑ u ∈ S, |(zan (zbc B L T (T/A) (A*T) N u τ C)
      (fun i => z (u+(i.val+1)))).re|/((A*T : ℕ) : ℝ))/((T : ℝ)*N) ≤
      (∑ u ∈ S, (q u+16*(f u+r u+s u)))/((T : ℝ)*N) at hsum
    apply hsum.trans_eq
    rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib]
    ring
  change _ < ε
  have hdε : 305*d < ε := by dsimp [d]; linarith
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem zgQ
    (hFord : FordUpperSieveInput) (hM : PrimeReciprocalMertensInput)
    (finite_graph_arithmetic_fluctuation : ∀ {L : ℕ} (hL : 1 ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) (hτsmall : τ ≤ zaK),
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ),
        0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → T ≤ zab B →
        0 < M → M ≤ B^2 → (M : ℝ) ≤ Real.exp B →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ N : ℕ,
          (∑ u ∈ range K, zcT B L T H M N u τ C)/(K : ℝ) < E B+ε)
    (counting_sampling_actual_scale : ∀ {L A : ℕ} {cap : ℝ} (hL : 10000 ≤ L) (hA : 0 < A) (hcap : 0 < cap),
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ cap ∧ τ ≤ zaK ∧
      ∀ w ε : ℝ, 0 < w → 0 < ε →
      ∃ P : MvPolynomial (Fin 4) ℝ, ∃ c : (Fin 4 →₀ ℕ) → ℕ → ℝ,
      (∀ d, c d 0 = zdy (1/2) ∧ 0 < c d 0) ∧
      ∃ D m : (Fin 4 →₀ ℕ) → ℕ, (∀ d, 0 < m d) ∧
      ∃ Cmin Kerror : ℝ, 0 ≤ Cmin ∧ 0 ≤ Kerror ∧
      ∀ᶠ B : ℕ in atTop, ∀ C : ℝ, Cmin ≤ C →
      ∀ J : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
        (∑ u ∈ range (J*N), zcD P m B L (zag B)
          (zag B/A) (A*zag B) τ C w c D
          (zbi (zag B) N u) u)/(N : ℝ) <
          (J : ℝ)*(ε+Kerror/(B : ℝ))+δ)
    (counting_model_prefix_mean_proved : ∀ {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (zdH J ζ μ D) atTop (𝓝 0))
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d, 0 < m d)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (hc : ∀ d, c d 0 = zdy (1/2)) (D : (Fin 4 →₀ ℕ) → ℕ)
    {η K : ℝ} (hη : 0 < η) (hK : 0 < K)
    (scale : ℕ → ℝ) (T H R M : ℕ → ℕ) (L : ℕ) (τ C : ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hR : Tendsto R atTop atTop)
    (hRT : Tendsto (fun B => (R B : ℝ)/(T B : ℝ)) atTop (𝓝 0))
    (hvalid : ∀ᶠ B in atTop, 0 < T B ∧ Real.log (T B) ≤ (B : ℝ)/10 ∧ η*T B ≤ H B)
    (hMpos : ∀ᶠ B in atTop, 0 < M B),
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      ∀ (σ : ℕ → ℝ), (∀ u, |σ u| ≤ 3) →
      let z := fun k => binLabel (fun j : Fin (J-1) => primeBin (scale n) J (j.val+1)) ζ k-μ
      (∑ u ∈ range ⌊K*T B*scale n⌋₊,
        |(zan (zce zcm P m B L
          (T B) (H B) (M B) u τ C c D (σ u))
          (fun i => z (u+(i.val+1)))).re|/(M B : ℝ))/(T B*scale n) < ε)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (zdH J ζ μ D) atTop (𝓝 0))
    {A L : ℕ} {cap : ℝ} (hA : 0 < A) (hL : 10000 ≤ L) (hcap : 0 < cap) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ cap ∧ τ ≤ zaK ∧
    ∀ ε : ℝ, 0 < ε → ∃ Cmin : ℝ, 0 ≤ Cmin ∧ ∀ C : ℝ, Cmin ≤ C →
    ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      let T := zag B
      |zcA B L τ C T N (T/A) (A*T)
        (fun n => binLabel (fun j : Fin (J-1) => primeBin (N : ℝ) J (j.val+1)) ζ n-μ)| < ε := by
  obtain ⟨τ,hτ,hτcap,hτsmall,hfinite⟩ := zkh hFord hM
    finite_graph_arithmetic_fluctuation counting_sampling_actual_scale counting_model_prefix_mean_proved
    hJ ζ hζ μ hμ hmean hA hL hcap
  refine ⟨τ,hτ,hτcap,hτsmall,?_⟩
  intro ε hε
  obtain ⟨Cmin,hCmin,hbound⟩ := hfinite (ε/2) (half_pos hε)
  refine ⟨Cmin,hCmin,?_⟩
  intro C hC
  filter_upwards [hbound C hC,zlW (by omega : 1 ≤ L) hτ.le hτsmall,
    zcO,eventually_gt_atTop 0] with B hb hraw hT hB
  let T := zag B
  let M := A*T
  let R : ℝ := (zbZ B T).card
  have hM0 : 0 < M := Nat.mul_pos hA hT.1
  have hbd := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (16*(M : ℝ)^2*R/(T : ℝ))).eventually
    (Iio_mem_nhds (half_pos hε))
  filter_upwards [hb,hbd] with N hN hboundary
  let z := fun n => binLabel (fun j : Fin (J-1) => primeBin (N : ℝ) J (j.val+1)) ζ n-μ
  have hz : ∀ n, ‖z n‖ ≤ 2 := fun n => zfS _ ζ hζ μ hμ n
  have hp := zgG (H := T/A) hB hT.1 hM0 (show 0 ≤ R from Nat.cast_nonneg _)
    (hraw C T N) z hz
  have hsub : (∑ u ∈ range (2*T*N), |(zan (zbc B L T (T/A) M N u τ C)
      (fun i => z (u+(i.val+1)))).re|/(M : ℝ))/((T : ℝ)*N) ≤
      (∑ u ∈ range (4*T*N), |(zan (zbc B L T (T/A) M N u τ C)
      (fun i => z (u+(i.val+1)))).re|/(M : ℝ))/((T : ℝ)*N) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mul_le_mul_right N (Nat.mul_le_mul_right T (by decide : 2 ≤ 4))))
    intro u _ _
    positivity
  have he : 16*(M : ℝ)^2*R/((T : ℝ)*N) = (16*(M : ℝ)^2*R/(T : ℝ))/(N : ℝ) := by ring
  rw [he] at hp
  change _ < ε/2 at hN
  change _ < ε/2 at hboundary
  change _ < ε
  linarith
end JointDickman
end OAI

open Filter Topology Finset OAI.JointDickman OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1 OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H3_R1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem zmH : cutModel.choose = zcD := cutModel.choose_spec
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem zkM : arithmeticModel.choose = zce :=
  arithmeticModel.choose_spec
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem zkX : latentError.choose = zcT :=
  latentError.choose_spec
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
open ArithmeticFunction (cardFactors) in
open scoped Classical in
open Real in
private theorem zkv (B N A : ℕ) (t C : ℝ) (f : ℕ → ℂ) :
    graphMean.choose B t C N A f =
    zcA B 10000 t C (zag B) N
      (zag B/A) (A*zag B) f := by
  rw [graphMean.choose_spec]
  change
    let T:=⌊(B:ℝ)^(8/25:ℝ)⌋₊;let M:=A*T;let y:=B^1000
    let r:=(B:ℝ)/(1000*log B)
    let P:=(Nat.primesLE ⌊exp (4*(B:ℝ))⌋₊).filter fun p:ℕ↦(y:ℝ)<p
    let V:=(∏p∈P,p)*N;let S:=fun n:ℕ↦P.filter fun p↦p∣n
    let e:=fun i:ℕ↦(2:ℝ)^i*log y
    let R:=fun n:ℕ↦(∀i∈Icc 1 (10000:ℕ),let g:=(i:ℝ)/(10000:ℕ);let u:ℝ:=(if g<1 then (S n).filter fun p:ℕ↦log p≤(B:ℝ)^g else S n).card;(g/2-t)*log r≤u∧u≤(g/2+t)*log r)∧∀i,2/5*log (B/e i)-C≤(((S n).filter fun p:ℕ↦e i<log p).card:ℝ)
    let w:=fun n:ℕ↦if R n then r^(1/2:ℝ)*(1/2)^(S n).card else 0
    let v:=fun n:ℕ↦if R n then log y*r^(1/2:ℝ)*(if Disjoint n.primeFactors (Nat.primesLE y)then if Squarefree n then (1/2:ℝ)^cardFactors n else 0 else 0)else 0
    let h:ContDiffBump (11/8:ℝ):=⟨1/8,1/4,by norm_num,by norm_num⟩
    let U:=P.powerset;let p:=fun z:Finset ℕ↦∏i∈z,i
    let d:=fun z:Finset ℕ×Finset ℕ×Finset ℕ↦((p z.2.1:ℤ)-p z.2.2)/p z.1
    let G:=(U×ˢ U×ˢ U).filter fun z↦z.2.1≠z.2.2∧d z≠0∧(d z).natAbs<T∧(p z.2.1:ℤ)-p z.2.2=d z*p z.1∧(p z.2.1).Coprime (d z).natAbs
    let J:=fun x:ℕ↦(Icc (-(x:ℤ)) x).erase 0
    (∑s∈Icc (1-(M:ℤ)) V,∑j∈J T \ J (T/A),∑i∈(Icc 1 (M:ℤ)).filter (fun i↦i+j∈Icc 1 (M:ℤ)),if s+i∈Icc 1 (V:ℤ)then let n:=(s+i).toNat;(∑z∈G,let a:=p z.2.1;let b:=p z.2.2;let c:=p z.1;let m:=(c*(n/b)-1)/a;if d z=j∧n∈((Icc 1 (b*N)).filter fun x↦let l:=(c*(x/b)-1)/a;b∣x∧(a:ℤ)∣(x:ℤ)+d z∧a*l<N∧b*l<N) then h (log c/B)*v c*w m*(v a*w (n/b)*h (a/((T:ℝ)*c)))*(v b*w (((n:ℤ)+d z).toNat/a)*h (b/((T:ℝ)*c)))else 0)*(star (f n)*f ((n:ℤ)+j).toNat).re/((B:ℝ)*T*N)else 0)/(M:ℝ) =
       zcA B 10000 t C (zag B) N
         (zag B/A) (A*zag B) f
  intro T M y r P V S e good w v h U p d G J
  have hw : w = zbT B 10000 t C := by
    funext n
    have hg : good n ↔ zaL B 10000 t C (zaf B n) := by rfl
    by_cases hn : good n
    · simp only [w, zbT, zaw, if_pos hn, if_pos (hg.mp hn)] <;> rfl
    · simp only [w, zbT, zaw, if_neg hn, if_neg (mt hg.mpr hn)]
  have hv : v = zaq B 10000 t C := by
    funext n
    have hg : good n ↔ zaL B 10000 t C (zaf B n) := by rfl
    by_cases hn : good n
    · simp only [v, zaq, if_pos hn, if_pos (hg.mp hn)] <;> rfl
    · simp only [v, zaq, if_neg hn, if_neg (mt hg.mpr hn)]
  rw [hw,hv]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem OMA.solution : OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro fl hs hm
  rw [zkX] at fl
  rw [zmH, leading.choose_spec] at hs
  rw [zkM, leading.choose_spec, center.choose_spec, energy.choose_spec,
      series.choose_spec, bin.choose_spec] at hm
  intro J hJ D L w hw u hu hcenter A hA
  obtain ⟨t,ht,ht',_,h⟩ :=
    zgQ zkm zlF
      (fun {l} hl {t} ht ht' => fl l hl t ht ht')
      (fun {l a b} => hs l a b)
      (fun {j} hj z hz μ hμ hmean P m hm' c hc s {η K} =>
        hm j hj z hz μ hμ hmean P m hm' c hc s η K)
      hJ w hw u hu hcenter hA (le_refl 10000) (by norm_num : (0:ℝ)<1/1000)
  refine ⟨t,ht,ht',?_⟩
  intro e he
  obtain ⟨c,_,hc⟩ := h e he
  filter_upwards [eventually_ge_atTop c] with C hC
  filter_upwards [hc C hC] with B hB
  filter_upwards [hB] with N hN
  rw [zkv]
  exact lt_of_le_of_lt (le_abs_self _) hN
