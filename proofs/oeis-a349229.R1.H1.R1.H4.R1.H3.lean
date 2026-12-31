import OMAReductions.R_oeis_a349229_R1_H1_R1_H4_R1
import Mathlib
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
section
open Finset Filter
open scoped Classical ComplexConjugate Topology
open Asymptotics HurwitzZeta
open scoped Real
def DiskBounds : Prop :=
  ∀ B R U:ℝ,1< B→0< U→U< R→R<1→∀ f:ℂ→ℂ,
  (∀ z∈Metric.closedBall (0:ℂ) 1,AnalyticAt ℂ f z)→f 0=1→
  let S:={z|z∈Metric.closedBall (0:ℂ) U ∧ f z=0}
  ∀ h:S.Finite,∀ g:ℂ→ℂ→ℂ,(∀ w∈S,AnalyticAt ℂ (g w) w ∧ g w w≠0 ∧ ∀ᶠ z in 𝓝 w,f z=(z-w)^(analyticOrderAt f w).toNat*g w z)→
  (∀ z:ℂ,‖z‖≤ R→‖f z‖≤ B)→
  (∑ w∈h.toFinset,((analyticOrderAt f w).toNat:ℝ))≤1/Real.log (R/U)*Real.log B ∧
  ∀ a b:ℝ,0< a→a< b→b< U→∀ z∈Metric.closedBall (0:ℂ) a \ S,
  ‖deriv f z/f z-∑ w∈h.toFinset,(analyticOrderAt f w).toNat/(z-w)‖≤
  (16*b^2/(b-a)^3+1/((R^2/U-U)*Real.log (R/U)))*Real.log B
def AtTwo : Prop :=
  let L:=Real.log
  let E:=Real.exp
  let D (s:ℂ):=deriv riemannZeta s/riemannZeta s
  ∃ C:ℝ,1< C ∧ ∀ t:ℝ,2< |t|→∀ d:ℝ,0< d ∧ d<1→(-D (1+d+(2*(t:ℝ))*Complex.I)).re≤ C*L (|t|+2)
def Theta5 : Prop :=
  let L:=Real.log
  let E:=Real.exp
  ∃ c C:ℝ,0< c ∧ 0≤ C ∧ ∀ (o:Bool) (x:ℝ),2≤ x→
  |(∑ p∈Icc 0 ⌊x⌋₊,@ite ℝ (p.Prime ∧ (if o then p%5=1 else p%5≠1)) (Classical.propDecidable _) (L p) 0)-(if o then 1/4 else 3/4)*x|≤ C*x*E (-c*Real.sqrt (L x))
end
namespace OAI
open scoped BigOperators
namespace TPC
noncomputable def liouville (n : ℕ) : ℂ := ArithmeticFunction.liouville n
end TPC
end OAI
namespace OAI
namespace TPC
open scoped ComplexConjugate
open Filter Finset
def primesUpTo (N : ℕ) : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
noncomputable def squaredDistance (f g : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo N, (1 - (f p * conj (g p)).re) / (p : ℝ)
noncomputable def characterTwist {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)
lemma QaK {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (n : ℕ) : ‖characterTwist χ t n‖ ≤ 1 := by
  simpa only [characterTwist, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] using
    χ.norm_le_one (n : ZMod q)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def sievePrimesUpTo (y : ℝ) : Finset ℕ := (Iic ⌊y⌋₊).filter Nat.Prime
def Qcq : Prop :=
  ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
    |(∑ p ∈ sievePrimesUpTo y, 1 / (p : ℝ)) - Real.log (Real.log y)| ≤ C
lemma Qfu (y : ℝ) (p : ℕ) (hp : p ∈ sievePrimesUpTo y) :
    Nat.Prime p := (mem_filter.mp hp).2
lemma Qft (y : ℝ) (hy : 0 ≤ y) (p : ℕ)
    (hp : p ∈ sievePrimesUpTo y) : (p : ℝ) ≤ y := by
  exact (Nat.le_floor_iff hy).mp (mem_Iic.mp (mem_filter.mp hp).1)
end TPC
end OAI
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
lemma Qa6 {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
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
lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]
theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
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
    convert! MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]
theorem Qcl {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]
noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x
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
    Qcl ▸ sum_log_ge hx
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
    rw [Finset.sum_add_distrib, Qcl]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring
noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
theorem Qcm (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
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
private lemma Qbo :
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
private lemma QaV :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)
private lemma Qbv :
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
private lemma Qco :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp
private lemma Qbs :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' Qbv QaV Qco
private lemma QcQ :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' Qbv QaV Qco]
  ring_nf
private lemma Qfy :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact Qbo.summable_of_integrableOn_Ioi_zero Qbs QaV
private lemma Qfv :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact Qbo.tsum_add_one_le_integral Qbs QaV
  _ = _ := by
    exact QcQ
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
    · exact Qfy.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [Qfv]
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
theorem Qcn {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]
theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ Qcn  hx⟩
lemma Qbk {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [Qa6 hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa
private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← Qbk (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← Qbk (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← Qbk (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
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
private theorem QaT {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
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
private theorem QaO {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (QaT c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field
lemma QcR {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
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
      exact deriv_log_log (by linarith)
lemma QcS {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)
private theorem Qbr {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (QaT c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp
section
open MeasureTheory Set
namespace LogZetaInteg
private noncomputable def c (d : ℕ) : ℝ := Λ d / (d * Real.log d)
private noncomputable def f (s : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
    c d * (Set.Ici (d:ℝ)).indicator (fun x => x ^ (-s)) x
end LogZetaInteg
end
section
open MeasureTheory Set
end
noncomputable def M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)
noncomputable abbrev E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M
theorem Qfw (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p = log (log x) + M + E₂p x := by
    ring
theorem E₂p.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← Qa6 (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, Qa6 (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [Qcm]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [Qa6 (Nat.le_floor (by grind)) (by simp), ← sum_filter, Qcm]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [QcR hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (QaO (by rfl)) (QaO hx)]
      ring
  · exact QcS hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact QaO (x := 2) (by rfl)|>.mono (by grind) (by rfl)
theorem E₂p.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂p.eq hx, abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (QaT (-2 - E₁) hx)
            (QaO hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := Qbr (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (QaO hx)
            (QaT (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := Qbr (log 4 + 4) hx
    grw [this]
    grind
theorem Qfx : ∃ C, ∀ x, 2 ≤ x →
    |∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ) / p - log (log x)| ≤ C := by
    use |M| + (log 4 + 6 + E₁) / log 2
    intro x hx
    rw [Qfw]
    calc
      _ = |M + E₂p x| := by ring_nf
      _ ≤ |M| + (log 4 + 6 + E₁) / log x := by grw [abs_add_le, E₂p.abs_le hx]
      _ ≤ _ := by
        gcongr
        have : 0 < log 4 := by apply log_pos; norm_num
        linarith [E₁.nonneg]
end Mertens
end Erdos970
namespace OAI
namespace TPC
open Finset
lemma Qck (x : ℝ) :
    sievePrimesUpTo x = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
  ext p
  simp only [sievePrimesUpTo, mem_filter, mem_Iic, mem_Ioc]
  constructor
  · rintro ⟨hp, hprime⟩
    exact ⟨⟨hprime.pos, hp⟩, hprime⟩
  · rintro ⟨⟨_, hp⟩, hprime⟩
    exact ⟨hp, hprime⟩
theorem Qfo : Qcq := by
  obtain ⟨C, hC⟩ := Erdos970.Mertens.Qfx
  refine ⟨C, fun x hx => ?_⟩
  rw [Qck]
  exact hC x hx
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qa5 (N : ℕ) : sievePrimesUpTo (N : ℝ) = primesUpTo N := by
  ext p
  simp only [sievePrimesUpTo, primesUpTo, mem_filter, mem_Iic, Nat.floor_natCast,
    mem_range, Nat.lt_succ_iff]
lemma QeU (N : ℕ) :
    (∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 2 := by
  have hs : primesUpTo N ⊆ Ioo 0 (N + 1) := by
    intro p hp
    exact mem_Ioo.mpr ⟨(mem_filter.mp hp).2.pos, mem_range.mp (mem_filter.mp hp).1⟩
  calc
    _ ≤ ∑ n ∈ Ioo 0 (N + 1), ((n : ℝ) ^ 2)⁻¹ := by
      simp only [one_div]
      exact sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ ≤ 2 := by simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def mrtPrimeBand (P Q : ℝ) : Finset ℕ :=
  sievePrimesUpTo Q \ sievePrimesUpTo P
lemma Qcg {P Q : ℝ} (hPQ : P ≤ Q) :
    sievePrimesUpTo P ⊆ sievePrimesUpTo Q := by
  intro p hp
  rcases mem_filter.mp hp with ⟨hp, hprime⟩
  exact mem_filter.mpr ⟨mem_Iic.mpr ((mem_Iic.mp hp).trans (Nat.floor_mono hPQ)), hprime⟩
lemma QaQ {P Q : ℝ} {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : p.Prime :=
  Qfu Q p (mem_sdiff.mp hp).1
lemma Qdt {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : P < p ∧ (p : ℝ) ≤ Q := by
  have hpQ := (mem_sdiff.mp hp).1
  have hpP := (mem_sdiff.mp hp).2
  refine ⟨?_, Qft Q hQ p hpQ⟩
  by_contra hnot
  have hple : (p : ℝ) ≤ P := le_of_not_gt hnot
  exact hpP (mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hP).mpr hple),
    QaQ hp⟩)
lemma Qdu {P Q : ℝ} (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) =
      (∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) -
        ∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ) := by
  exact sum_sdiff_eq_sub (f := fun p : ℕ => (1 : ℝ) / p) (Qcg hPQ)
theorem Qb6 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
      |(∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) -
        (Real.log (Real.log Q) - Real.log (Real.log P))| ≤ C := by
  obtain ⟨C, hC⟩ := Qfo
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 2 (by norm_num))
  refine ⟨2 * C, by positivity, ?_⟩
  intro P Q hP hPQ
  rw [Qdu hPQ]
  have hQ := hP.trans hPQ
  have he : (∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) -
      (∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ)) -
      (Real.log (Real.log Q) - Real.log (Real.log P)) =
      ((∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) - Real.log (Real.log Q)) -
      ((∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ)) - Real.log (Real.log P)) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith [hC Q hQ, hC P hP])
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def Qaw (a : ℝ) (X : ℕ) : Finset ℕ :=
  mrtPrimeBand (Real.exp ((Real.log (X:ℝ))^a)) X
theorem Qca :
    ∃ C : ℝ, 0≤ C ∧ ∀ a : ℝ, 0≤ a → a≤1 → ∀ X : ℕ,
      1≤ Real.log (X:ℝ) →
      (1-a)*Real.log (Real.log (X:ℝ))-C ≤
        ∑ p ∈ Qaw a X, 1/(p:ℝ) := by
  obtain ⟨C,hC,hm⟩ := Qb6
  refine ⟨C,hC,?_⟩
  intro a ha ha1 X hL
  have hL0 : 0< Real.log (X:ℝ) := by linarith
  have hX0 : (0:ℝ)< X :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg X)).mp hL0)
  have hpow : 1≤(Real.log (X:ℝ))^a := Real.one_le_rpow hL ha
  have hP : 2≤ Real.exp ((Real.log (X:ℝ))^a) := by
    linarith [Real.add_one_le_exp ((Real.log (X:ℝ))^a)]
  have hPX : Real.exp ((Real.log (X:ℝ))^a) ≤ (X:ℝ) := by
    calc
      _ ≤ Real.exp (Real.log (X:ℝ)) := Real.exp_le_exp.mpr
        (Real.rpow_le_self_of_one_le hL ha1)
      _ = _ := Real.exp_log hX0
  have hh := (abs_le.mp (hm _ _ hP hPX)).1
  rw [Real.log_exp,Real.log_rpow hL0] at hh
  change (1-a)*Real.log (Real.log (X:ℝ))-C ≤
    ∑ p ∈ mrtPrimeBand (Real.exp ((Real.log (X:ℝ))^a)) X, 1/(p:ℝ)
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped ComplexConjugate Classical
lemma Qey {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  simp [liouville,ArithmeticFunction.liouville_apply hp.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp]
lemma QeV (S : Finset ℕ) (g : ℕ → ℂ) :
    (∑ p ∈ S, (1+(g p).re)/(p:ℝ)) =
      (∑ p ∈ S, 1/(p:ℝ))+(∑ p ∈ S, g p/((p:ℝ):ℂ)).re := by
  simp only [Complex.re_sum,Complex.div_ofReal_re,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  ring
lemma Qew (g : ℕ → ℂ) (N : ℕ) :
    squaredDistance liouville g N =
      ∑ p ∈ primesUpTo N, (1+(g p).re)/(p:ℝ) := by
  unfold squaredDistance
  apply sum_congr rfl
  intro p hp
  rw [Qey (mem_filter.mp hp).2]
  simp
lemma Qeu {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (N : ℕ) (P : ℝ) :
    (∑ p ∈ mrtPrimeBand P N, 1/(p:ℝ))+
      (∑ p ∈ mrtPrimeBand P N, characterTwist χ t p/((p:ℝ):ℂ)).re ≤
        squaredDistance liouville (characterTwist χ t) N := by
  rw [Qew,← QeV]
  apply sum_le_sum_of_subset_of_nonneg
  · rw [mrtPrimeBand,Qa5]
    exact sdiff_subset
  · intro p _ _
    apply div_nonneg _ (Nat.cast_nonneg p)
    have hr := (abs_le.mp ((Complex.abs_re_le_norm (characterTwist χ t p)).trans
      (QaK χ t p))).1
    linarith
noncomputable def Qap (X : ℕ) : Finset ℕ :=
  Qaw (3/4) X
theorem Qez :
    ∃ C : ℝ, 0≤ C ∧ ∀ X : ℕ, 1≤ Real.log (X:ℝ) →
      (1/4:ℝ)*Real.log (Real.log (X:ℝ))-C ≤
        ∑ p ∈ Qap X, 1/(p:ℝ) := by
  obtain ⟨C,hC,hm⟩ := Qca
  refine ⟨C,hC,?_⟩
  intro X hL
  simpa only [Qap,show (1-(3/4:ℝ))=1/4 by norm_num] using
    hm (3/4) (by norm_num) (by norm_num) X hL
theorem Qev (K : ℝ)
    (htail : ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0< q →
      (q:ℝ)≤(Real.log (X:ℝ))^(1/125:ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t|≤ X →
        -K ≤ (∑ p ∈ Qap X,
          characterTwist χ t p/((p:ℝ):ℂ)).re) :
    ∃ K' : ℝ, 0≤ K' ∧ ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0< q →
      (q:ℝ)≤(Real.log (X:ℝ))^(1/125:ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t|≤ X →
        (1/10:ℝ)*Real.log (Real.log (X:ℝ))-K' ≤
          squaredDistance liouville (characterTwist χ t) X := by
  obtain ⟨C,hC,hm⟩ := Qez
  have hlog : Tendsto (fun X:ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C+|K|,by positivity,?_⟩
  filter_upwards [htail,hlog.eventually (eventually_ge_atTop (1:ℝ))]
    with X ht hL
  intro q hq hqX χ t htx
  have hb := Qeu χ t X
    (Real.exp ((Real.log (X:ℝ))^(3/4:ℝ)))
  change (∑ p ∈ Qap X, 1/(p:ℝ))+
    (∑ p ∈ Qap X, characterTwist χ t p/((p:ℝ):ℂ)).re ≤ _ at hb
  have hp := ht q hq hqX χ t htx
  have hh := hm X hL
  have hLL : 0≤ Real.log (Real.log (X:ℝ)) := Real.log_nonneg hL
  linarith [le_abs_self K]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped ComplexConjugate Classical
lemma QeC {z : ℂ} (hz : ‖z‖≤1/2) :
    |Real.log ‖(1-z)⁻¹‖-z.re| ≤ ‖z‖^2 := by
  have hz1 : ‖z‖<1 := by linarith
  have hi : (1-‖z‖)⁻¹≤2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : 0<1-‖z‖)).mpr
    linarith
  have hr : ‖Complex.log (1-z)⁻¹-z‖≤‖z‖^2 := by
    apply (Complex.norm_log_one_sub_inv_sub_self_le hz1).trans
    calc
      _ ≤ ‖z‖^2*2/2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hi (sq_nonneg _)) (by norm_num)
      _ = _ := by ring
  have hh := (Complex.abs_re_le_norm (Complex.log (1-z)⁻¹-z)).trans hr
  simpa only [Complex.sub_re,Complex.log_re] using hh
noncomputable def Qay {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (S : Finset ℕ) : ℂ :=
  ∏ p ∈ S, (1-characterTwist χ t p/(p:ℂ))⁻¹
theorem QbM {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (N : ℕ) (S : Finset ℕ) (hS : S⊆primesUpTo N) :
    |Real.log ‖Qay χ t S‖-
      (∑ p ∈ S, characterTwist χ t p/(p:ℂ)).re| ≤ 2 := by
  let z := fun p : ℕ => characterTwist χ t p/(p:ℂ)
  have hz (p : ℕ) (hp : p∈S) : ‖z p‖≤1/(p:ℝ) := by
    dsimp only [z]
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (QaK χ t p) (Nat.cast_nonneg p)
  have hhalf (p : ℕ) (hp : p∈S) : ‖z p‖≤1/2 := by
    have hp2 : (2:ℝ)≤ p := by exact_mod_cast (mem_filter.mp (hS hp)).2.two_le
    exact (hz p hp).trans (one_div_le_one_div_of_le (by norm_num) hp2)
  have hne (p : ℕ) (hp : p∈S) : 1-z p≠0 := by
    intro he
    have he' : z p=1 := (sub_eq_zero.mp he).symm
    have hh := hhalf p hp
    rw [he',norm_one] at hh
    norm_num at hh
  have hlog : Real.log ‖Qay χ t S‖ =
      ∑ p ∈ S, Real.log ‖(1-z p)⁻¹‖ := by
    unfold Qay
    rw [norm_prod]
    exact Real.log_prod (fun p hp => norm_ne_zero_iff.mpr (inv_ne_zero (hne p hp)))
  have hsq : (∑ p ∈ S, ‖z p‖^2) ≤ 2 := by
    calc
      _ ≤ ∑ p ∈ S, 1/(p:ℝ)^2 := by
        apply sum_le_sum
        intro p hp
        calc
          _ ≤ (1/(p:ℝ))^2 := pow_le_pow_left₀ (norm_nonneg _) (hz p hp) 2
          _ = _ := by rw [div_pow,one_pow]
      _ ≤ ∑ p ∈ primesUpTo N, 1/(p:ℝ)^2 :=
        sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)
      _ ≤ 2 := QeU N
  rw [hlog,Complex.re_sum]
  change |(∑ p ∈ S, Real.log ‖(1-z p)⁻¹‖)-(∑ p ∈ S, (z p).re)|≤2
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun p hp => QeC (hhalf p hp))).trans hsq)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qag : ℝ := Real.log 4 + 4
lemma QaN : 0 ≤ Qag := by
  unfold Qag
  positivity
lemma Qa7 {x : ℝ} (hx : 1 ≤ x) :
    |(∑ p ∈ sievePrimesUpTo x, Real.log (p : ℝ) / p) - Real.log x| ≤
      Qag := by
  rw [Qck]
  exact Erdos970.Mertens.Qcn hx
lemma QcE {P Q : ℝ} (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) =
      (∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) -
        ∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p := by
  exact sum_sdiff_eq_sub (f := fun p : ℕ => Real.log (p : ℝ) / p)
    (Qcg hPQ)
lemma QcG {P Q : ℝ} (hP : 1 ≤ P) (hPQ : P ≤ Q) :
    |(∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) -
        (Real.log Q - Real.log P)| ≤ 2 * Qag := by
  rw [QcE hPQ]
  have he : (∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) -
      (∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p) -
      (Real.log Q - Real.log P) =
      ((∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) - Real.log Q) -
      ((∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p) - Real.log P) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by
    linarith [Qa7 hP, Qa7 (hP.trans hPQ)])
lemma QcK {x : ℝ} (hx : 1 ≤ x) :
    (∑ p ∈ sievePrimesUpTo x, Real.log (p : ℝ) / p) ≤
      Real.log x + Qag := by
  linarith [(abs_le.mp (Qa7 hx)).2]
lemma QcF {P Q : ℝ} (hP : 1 ≤ P) (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) ≤
      Real.log Q - Real.log P + 2 * Qag := by
  linarith [(abs_le.mp (QcG hP hPQ)).2]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical ComplexConjugate
lemma QeD {a b : ℝ} (ha : 1/2≤ a) (hb : 1/2≤ b) :
    |Real.log a-Real.log b|≤2*|a-b| := by
  have ha0 : 0< a := by linarith
  have hb0 : 0< b := by linarith
  have upper {x y : ℝ} (hx : 0< x) (hy : 1/2≤ y) :
      Real.log x-Real.log y≤2*|x-y| := by
    have hy0 : 0< y := by linarith
    calc
      _ = Real.log (x/y) := (Real.log_div (ne_of_gt hx) (ne_of_gt hy0)).symm
      _ ≤ x/y-1 := Real.log_le_sub_one_of_pos (div_pos hx hy0)
      _ = (x-y)/y := by field_simp
      _ ≤ |x-y|/y := div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt hy0)
      _ ≤ 2*|x-y| := (div_le_iff₀ hy0).mpr (by nlinarith [abs_nonneg (x-y)])
  apply abs_le.mpr
  constructor
  · have hh := upper hb0 ha
    rw [abs_sub_comm b a] at hh
    linarith
  · exact upper ha0 hb
lemma Qb1 {z w : ℂ}
    (hz : ‖z‖≤1/2) (hw : ‖w‖≤1/2) :
    |Real.log ‖(1-z)⁻¹‖-Real.log ‖(1-w)⁻¹‖|≤2*‖z-w‖ := by
  have hza : 1/2≤‖(1:ℂ)-z‖ := by
    have hh := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at hh
    linarith
  have hwa : 1/2≤‖(1:ℂ)-w‖ := by
    have hh := norm_sub_norm_le (1:ℂ) w
    rw [norm_one] at hh
    linarith
  have hn : |‖(1:ℂ)-z‖-‖(1:ℂ)-w‖|≤‖z-w‖ := by
    have hh := abs_norm_sub_norm_le ((1:ℂ)-z) ((1:ℂ)-w)
    rw [show (1-z)-(1-w)=w-z by ring, norm_sub_rev w z] at hh
    exact hh
  calc
    _ = |Real.log ‖(1:ℂ)-z‖-Real.log ‖(1:ℂ)-w‖| := by
      rw [norm_inv,norm_inv,Real.log_inv,Real.log_inv,neg_sub_neg,abs_sub_comm]
    _ ≤ 2*|‖(1:ℂ)-z‖-‖(1:ℂ)-w‖| := QeD hza hwa
    _ ≤ 2*‖z-w‖ := mul_le_mul_of_nonneg_left hn (by norm_num)
noncomputable def Qau {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t δ : ℝ) (S : Finset ℕ) : ℂ :=
  ∏ p ∈ S, (1-(characterTwist χ t p/(p:ℂ))*
    (Real.exp (-δ*Real.log (p:ℝ)):ℂ))⁻¹
lemma QdK {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {δ : ℝ} (hδ : 0≤δ) {p : ℕ} (hp : p.Prime) :
    |Real.log ‖(1-characterTwist χ t p/(p:ℂ))⁻¹‖-
      Real.log ‖(1-(characterTwist χ t p/(p:ℂ))*
        (Real.exp (-δ*Real.log (p:ℝ)):ℂ))⁻¹‖| ≤
          2*δ*(Real.log (p:ℝ)/(p:ℝ)) := by
  let z : ℂ := characterTwist χ t p/(p:ℂ)
  let r : ℝ := Real.exp (-δ*Real.log (p:ℝ))
  have hp0 : (0:ℝ)< p := by exact_mod_cast hp.pos
  have hp2 : (2:ℝ)≤ p := by exact_mod_cast hp.two_le
  have hl : 0≤ Real.log (p:ℝ) := Real.log_nonneg (by linarith)
  have hr0 : 0≤ r := (Real.exp_pos _).le
  have hr1 : r≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hr : 1-r≤δ*Real.log (p:ℝ) := by
    have hh := Real.add_one_le_exp (-δ*Real.log (p:ℝ))
    dsimp only [r]
    linarith
  have hz : ‖z‖≤1/(p:ℝ) := by
    dsimp only [z]
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (QaK χ t p) hp0.le
  have hz2 : ‖z‖≤1/2 := hz.trans (one_div_le_one_div_of_le (by norm_num) hp2)
  have hzr : ‖z*(r:ℂ)‖≤1/2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr0]
    exact (mul_le_of_le_one_right (norm_nonneg z) hr1).trans hz2
  have hd : ‖z-z*(r:ℂ)‖≤δ*(Real.log (p:ℝ)/(p:ℝ)) := by
    calc
      _ = ‖z‖*(1-r) := by
        rw [show z-z*(r:ℂ)=z*(1-(r:ℂ)) by ring, norm_mul,
          ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr1)]
      _ ≤ (1/(p:ℝ))*(δ*Real.log (p:ℝ)) :=
        mul_le_mul hz hr (sub_nonneg.mpr hr1) (by positivity)
      _ = _ := by ring
  exact (Qb1 hz2 hzr).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ)≤2))
theorem QdJ {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {δ : ℝ} (hδ : 0≤δ) (X : ℕ) (S : Finset ℕ)
    (hS : S⊆primesUpTo X) :
    |Real.log ‖Qay χ t S‖-
      Real.log ‖Qau χ t δ S‖| ≤
        2*δ*(∑ p ∈ S, Real.log (p:ℝ)/(p:ℝ)) := by
  have hp (p : ℕ) (hh : p∈S) : p.Prime := (mem_filter.mp (hS hh)).2
  have hz (p : ℕ) (hh : p∈S) : ‖characterTwist χ t p/(p:ℂ)‖≤1/2 := by
    rw [norm_div,Complex.norm_natCast]
    have h2 : (2:ℝ)≤ p := by exact_mod_cast (hp p hh).two_le
    exact (div_le_div_of_nonneg_right (QaK χ t p)
      (Nat.cast_nonneg p)).trans (one_div_le_one_div_of_le (by norm_num) h2)
  have hr (p : ℕ) (hh : p∈S) :
      0≤ Real.exp (-δ*Real.log (p:ℝ)) ∧ Real.exp (-δ*Real.log (p:ℝ))≤1 := by
    refine ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr ?_⟩
    have h1 : (1:ℝ)≤ p := by exact_mod_cast (hp p hh).one_le
    nlinarith [Real.log_nonneg h1]
  have hne {z : ℂ} (hh : ‖z‖≤1/2) : 1-z≠0 := by
    intro he
    have he' : z=1 := (sub_eq_zero.mp he).symm
    rw [he',norm_one] at hh
    norm_num at hh
  have hns (p : ℕ) (hh : p∈S) :
      1-(characterTwist χ t p/(p:ℂ))*(Real.exp (-δ*Real.log (p:ℝ)):ℂ)≠0 := by
    apply hne
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hr p hh).1]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hr p hh).2).trans (hz p hh)
  have hlog1 : Real.log ‖Qay χ t S‖ =
      ∑ p ∈ S, Real.log ‖(1-characterTwist χ t p/(p:ℂ))⁻¹‖ := by
    rw [Qay,norm_prod]
    exact Real.log_prod (fun p hh => norm_ne_zero_iff.mpr (inv_ne_zero (hne (hz p hh))))
  have hlog2 : Real.log ‖Qau χ t δ S‖ =
      ∑ p ∈ S, Real.log ‖(1-(characterTwist χ t p/(p:ℂ))*
        (Real.exp (-δ*Real.log (p:ℝ)):ℂ))⁻¹‖ := by
    rw [Qau,norm_prod]
    exact Real.log_prod (fun p hh => norm_ne_zero_iff.mpr (inv_ne_zero (hns p hh)))
  rw [hlog1,hlog2,← sum_sub_distrib,Finset.mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun p hh => QdK χ t hδ (hp p hh)))
theorem QdI {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {X : ℕ}
    (hX : 1≤ Real.log (X:ℝ)) (S : Finset ℕ) (hS : S⊆primesUpTo X) :
    |Real.log ‖Qay χ t S‖-
      Real.log ‖Qau χ t (1/Real.log (X:ℝ)) S‖| ≤
        2+2*Qag := by
  have hl0 : 0< Real.log (X:ℝ) := by linarith
  have hX1 : (1:ℝ)≤ X := by
    by_contra hh
    have hh' : (X:ℝ)<1 := lt_of_not_ge hh
    have hnatlt : X<1 := by exact_mod_cast hh'
    have hnat : X=0 := by omega
    norm_num [hnat] at hX
  have hs : (∑ p ∈ S, Real.log (p:ℝ)/(p:ℝ))≤
      Real.log (X:ℝ)+Qag := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg hS ?_)
    · simpa only [Qa5] using QcK hX1
    · intro p hp _
      have hp1 : (1:ℝ)≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_le
      exact div_nonneg (Real.log_nonneg hp1) (Nat.cast_nonneg p)
  calc
    _ ≤ 2*(1/Real.log (X:ℝ))*(∑ p ∈ S, Real.log (p:ℝ)/(p:ℝ)) :=
      QdJ χ t (by positivity) X S hS
    _ ≤ 2*(1/Real.log (X:ℝ))*(Real.log (X:ℝ)+Qag) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 2+2*Qag/Real.log (X:ℝ) := by
      field_simp [ne_of_gt hl0]
    _ ≤ 2+2*Qag := by
      have hh := div_le_self
        (mul_nonneg (by norm_num : (0:ℝ)≤2) QaN) hX
      linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qd8 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t eps : ℝ) {p : ℕ} (hp : p≠0) :
    χ p*(p:ℂ)^(-(1+(eps:ℂ)-(t:ℂ)*Complex.I)) =
      (characterTwist χ t p/(p:ℂ))*(Real.exp (-eps*Real.log (p:ℝ)):ℂ) := by
  have hpC : (p:ℂ)≠0 := by exact_mod_cast hp
  have he : -(1+(eps:ℂ)-(t:ℂ)*Complex.I) =
      -1+(-(eps:ℂ)+(t:ℂ)*Complex.I) := by ring
  rw [he,Complex.cpow_add _ _ hpC,Complex.cpow_neg_one,
    Complex.cpow_def_of_ne_zero hpC,← Complex.natCast_log]
  have hs : (Real.log (p:ℝ):ℂ)*(-(eps:ℂ)+(t:ℂ)*Complex.I) =
      (-eps*Real.log (p:ℝ):ℝ)+((t*Real.log (p:ℝ):ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [hs,Complex.exp_add,← Complex.ofReal_exp]
  unfold characterTwist
  ring
theorem Qd7 {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {eps : ℝ} (heps : 0< eps) :
    Tendsto (fun N : ℕ => Qau χ t eps (primesUpTo N)) atTop
      (nhds (LSeries (fun n : ℕ => (χ n : ℂ)) (1+(eps:ℂ)-(t:ℂ)*Complex.I))) := by
  have hs : 1<(1+(eps:ℂ)-(t:ℂ)*Complex.I).re := by
    simpa using heps
  have hh := χ.LSeries_eulerProduct hs
  have hN : Tendsto (fun N : ℕ => N+1) atTop atTop := tendsto_add_atTop_nat 1
  convert! hh.comp hN using 1
  funext N
  change (∏ p ∈ primesUpTo N,
    (1-(characterTwist χ t p/(p:ℂ))*(Real.exp (-eps*Real.log (p:ℝ)):ℂ))⁻¹) = _
  change _ = ∏ p ∈ primesUpTo N,
    (1-χ p*(p:ℂ)^(-(1+(eps:ℂ)-(t:ℂ)*Complex.I)))⁻¹
  apply prod_congr rfl
  intro p hp
  rw [Qd8 χ t eps (mem_filter.mp hp).2.ne_zero]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qeq (S : Finset ℕ) :
    (∑ k ∈ S, Real.exp (-(k:ℝ)))≤2 := by
  let r : ℝ := Real.exp (-1)
  have hr0 : 0≤ r := (Real.exp_pos _).le
  have hr1 : r<1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hr2 : r≤1/2 := by
    dsimp only [r]
    rw [Real.exp_neg,inv_eq_one_div]
    exact (div_le_iff₀ (Real.exp_pos 1)).mpr (by linarith [Real.add_one_le_exp 1])
  have he (k : ℕ) : Real.exp (-(k:ℝ))=r^k := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  calc
    _ ≤ ∑' k : ℕ, r^k :=
      (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum S (by intros; positivity)
    _ = (1-r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
    _ ≤ 2 := by
      rw [inv_eq_one_div]
      exact (div_le_iff₀ (by linarith : 0<1-r)).mpr (by linarith)
theorem Qd6 {X : ℕ} (hX : 1≤ Real.log (X:ℝ))
    (S : Finset ℕ) (hS : ∀ p∈S, p.Prime ∧ X< p) :
    (∑ p ∈ S, Real.exp (-Real.log (p:ℝ)/Real.log (X:ℝ))/(p:ℝ)) ≤
      4+4*Qag := by
  let L : ℝ := Real.log (X:ℝ)
  let bin : ℕ → ℕ := fun p => ⌊Real.log (p:ℝ)/L⌋₊
  let K := S.image bin
  have hL : 1≤ L := hX
  have hL0 : 0< L := by linarith
  have hC : 0≤ Qag := QaN
  have hpdata (p : ℕ) (hp : p∈S) :
      0<(p:ℝ) ∧ L< Real.log (p:ℝ) ∧
      (bin p:ℝ)*L≤ Real.log (p:ℝ) ∧
      Real.log (p:ℝ)<((bin p:ℝ)+1)*L ∧ 1≤ bin p := by
    have hp0 : (0:ℝ)< p := by exact_mod_cast (hS p hp).1.pos
    have hXp : (X:ℝ)< p := by exact_mod_cast (hS p hp).2
    have hX0 : (0:ℝ)< X := by
      by_contra hh
      have hx : X=0 := by exact_mod_cast (le_antisymm (le_of_not_gt hh) (Nat.cast_nonneg X))
      norm_num [hx] at hX
    have hlog : L< Real.log (p:ℝ) := Real.strictMonoOn_log hX0 hp0 hXp
    have hratio : 1< Real.log (p:ℝ)/L := (lt_div_iff₀ hL0).mpr (by simpa using hlog)
    have hlo := Nat.floor_le (show 0≤ Real.log (p:ℝ)/L by linarith)
    have hhi := Nat.lt_floor_add_one (Real.log (p:ℝ)/L)
    refine ⟨hp0,hlog,?_,?_,?_⟩
    · exact (le_div_iff₀ hL0).mp hlo
    · exact (div_lt_iff₀ hL0).mp hhi
    · exact (Nat.one_le_floor_iff _).mpr hratio.le
  have hbin (k : ℕ) (hk : k∈K) :
      (∑ p ∈ S.filter (fun p => bin p=k), Real.log (p:ℝ)/(p:ℝ))≤
        2*L+2*Qag := by
    obtain ⟨p,hp,hpk⟩ := mem_image.mp hk
    have hk1 : (1:ℝ)≤ k := by exact_mod_cast (hpk ▸ (hpdata p hp).2.2.2.2)
    have ha : 1≤ Real.exp (((k:ℝ)-1)*L) :=
      Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) hL0.le)
    have hab : Real.exp (((k:ℝ)-1)*L)≤ Real.exp (((k:ℝ)+1)*L) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hsub : S.filter (fun p => bin p=k) ⊆
        mrtPrimeBand (Real.exp (((k:ℝ)-1)*L)) (Real.exp (((k:ℝ)+1)*L)) := by
      intro p hp
      obtain ⟨hp,hpk⟩ := mem_filter.mp hp
      obtain ⟨hp0,_,hlo,hhi,_⟩ := hpdata p hp
      rw [hpk] at hlo hhi
      have hlow : Real.exp (((k:ℝ)-1)*L)<(p:ℝ) := by
        rw [← Real.exp_log hp0]
        exact Real.exp_lt_exp.mpr (by nlinarith)
      have hupp : (p:ℝ)≤ Real.exp (((k:ℝ)+1)*L) := by
        rw [← Real.exp_log hp0]
        exact Real.exp_le_exp.mpr hhi.le
      apply mem_sdiff.mpr
      constructor
      · exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff (Real.exp_pos _).le).mpr hupp),
          (hS p hp).1⟩
      · intro hh
        have hh' := (Nat.le_floor_iff (Real.exp_pos _).le).mp
          (mem_Iic.mp (mem_filter.mp hh).1)
        linarith
    calc
      _ ≤ ∑ p ∈ mrtPrimeBand (Real.exp (((k:ℝ)-1)*L))
          (Real.exp (((k:ℝ)+1)*L)), Real.log (p:ℝ)/(p:ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (by
          intro p hp _
          have hp1 : (1:ℝ)≤ p := by exact_mod_cast (QaQ hp).one_le
          exact div_nonneg (Real.log_nonneg hp1) (Nat.cast_nonneg p))
      _ ≤ _ := by
        have hh := QcF ha hab
        rw [Real.log_exp,Real.log_exp] at hh
        nlinarith
  have hterm (p : ℕ) (hp : p∈S) :
      Real.exp (-Real.log (p:ℝ)/L)/(p:ℝ)≤
        (Real.exp (-(bin p:ℝ))/L)*(Real.log (p:ℝ)/(p:ℝ)) := by
    obtain ⟨hp0,hlog,hlo,_,_⟩ := hpdata p hp
    have he : Real.exp (-Real.log (p:ℝ)/L)≤ Real.exp (-(bin p:ℝ)) := by
      apply Real.exp_le_exp.mpr
      exact (div_le_iff₀ hL0).mpr (by nlinarith)
    have hr : 1≤ Real.log (p:ℝ)/L :=
      (le_div_iff₀ hL0).mpr (by simpa only [one_mul] using hlog.le)
    calc
      _ ≤ Real.exp (-(bin p:ℝ))/(p:ℝ) := div_le_div_of_nonneg_right he hp0.le
      _ ≤ (Real.exp (-(bin p:ℝ))/(p:ℝ))*(Real.log (p:ℝ)/L) :=
        le_mul_of_one_le_right (by positivity) hr
      _ = _ := by ring
  have hmap : ∀p∈S,bin p∈K := fun p hp => mem_image.mpr ⟨p,hp,rfl⟩
  calc
    _ ≤ ∑ p ∈ S, (Real.exp (-(bin p:ℝ))/L)*(Real.log (p:ℝ)/(p:ℝ)) :=
      sum_le_sum hterm
    _ = ∑ k ∈ K, (Real.exp (-(k:ℝ))/L)*
        ∑ p ∈ S.filter (fun p => bin p=k), Real.log (p:ℝ)/(p:ℝ) := by
      rw [← sum_fiberwise_of_maps_to hmap]
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]
    _ ≤ ∑ k ∈ K, (Real.exp (-(k:ℝ))/L)*(2*L+2*Qag) :=
      sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hbin k hk) (by positivity))
    _ = ((2*L+2*Qag)/L)*∑ k ∈ K, Real.exp (-(k:ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ ≤ ((2*L+2*Qag)/L)*2 :=
      mul_le_mul_of_nonneg_left (Qeq K) (by positivity)
    _ ≤ 4+4*Qag := by
      have hh : 2*L+2*Qag≤
          (2+2*Qag)*L := by
        nlinarith [QaN]
      have hd := (div_le_iff₀ hL0).mpr hh
      nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma QbW {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {eps : ℝ} (heps : 0≤ eps) {p : ℕ} (hp : p.Prime) :
    ‖(characterTwist χ t p/(p:ℂ))*(Real.exp (-eps*Real.log (p:ℝ)):ℂ)‖≤1/2 := by
  have hp2 : (2:ℝ)≤ p := by exact_mod_cast hp.two_le
  have hn : ‖characterTwist χ t p/(p:ℂ)‖≤1/2 := by
    rw [norm_div,Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right (QaK χ t p)
      (Nat.cast_nonneg p)).trans (one_div_le_one_div_of_le (by norm_num) hp2)
  have he : Real.exp (-eps*Real.log (p:ℝ))≤1 := by
    apply Real.exp_le_one_iff.mpr
    have hl := Real.log_nonneg (show (1:ℝ)≤ p by linarith)
    nlinarith
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (norm_nonneg _) he).trans hn
lemma QbV {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {eps : ℝ} (heps : 0≤ eps) (S : Finset ℕ) (hS : ∀p∈S,p.Prime) :
    Real.log ‖Qau χ t eps S‖ =
      ∑ p ∈ S, Real.log ‖(1-(characterTwist χ t p/(p:ℂ))*
        (Real.exp (-eps*Real.log (p:ℝ)):ℂ))⁻¹‖ := by
  rw [Qau,norm_prod]
  apply Real.log_prod
  intro p hp
  apply norm_ne_zero_iff.mpr
  apply inv_ne_zero
  intro he
  have hz := QbW χ t heps (hS p hp)
  rw [show (characterTwist χ t p/(p:ℂ))*
    (Real.exp (-eps*Real.log (p:ℝ)):ℂ)=1 from (sub_eq_zero.mp he).symm,norm_one] at hz
  norm_num at hz
lemma Qea {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {eps : ℝ} (heps : 0≤ eps) {p : ℕ} (hp : p.Prime) :
    |Real.log ‖(1-(characterTwist χ t p/(p:ℂ))*
      (Real.exp (-eps*Real.log (p:ℝ)):ℂ))⁻¹‖| ≤
        2*Real.exp (-eps*Real.log (p:ℝ))/(p:ℝ) := by
  have hh := Qb1 (QbW χ t heps hp)
    (show ‖(0:ℂ)‖≤1/2 by norm_num)
  simp only [sub_zero,inv_one,norm_one,Real.log_one] at hh
  have hb : ‖characterTwist χ t p/(p:ℂ)‖≤1/(p:ℝ) := by
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (QaK χ t p) (Nat.cast_nonneg p)
  have hn : ‖(characterTwist χ t p/(p:ℂ))*
      (Real.exp (-eps*Real.log (p:ℝ)):ℂ)‖≤
      Real.exp (-eps*Real.log (p:ℝ))/(p:ℝ) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    convert! mul_le_mul_of_nonneg_right hb (Real.exp_pos (-eps*Real.log (p:ℝ))).le using 1
    ring
  apply hh.trans
  calc
    _ ≤ 2*(Real.exp (-eps*Real.log (p:ℝ))/(p:ℝ)) :=
      mul_le_mul_of_nonneg_left hn (by norm_num)
    _ = _ := by ring
lemma Qd9 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {X Y : ℕ} (hX : 1≤ Real.log (X:ℝ)) (hXY : X≤ Y) :
    |Real.log ‖Qau χ t (1/Real.log (X:ℝ)) (primesUpTo Y)‖-
      Real.log ‖Qau χ t (1/Real.log (X:ℝ)) (primesUpTo X)‖| ≤
        8+8*Qag := by
  have heps : 0≤1/Real.log (X:ℝ) := by positivity
  have hsub : primesUpTo X⊆primesUpTo Y := by
    intro p hp
    obtain ⟨hp,hprime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hp).trans_le (by omega)),hprime⟩
  let S := primesUpTo Y \ primesUpTo X
  have hS : ∀p∈S,p.Prime ∧ X< p := by
    intro p hp
    obtain ⟨hy,hx⟩ := mem_sdiff.mp hp
    have hprime := (mem_filter.mp hy).2
    refine ⟨hprime,?_⟩
    by_contra hh
    exact hx (mem_filter.mpr ⟨mem_range.mpr (by omega),hprime⟩)
  rw [QbV χ t heps (primesUpTo Y) (fun p hp => (mem_filter.mp hp).2),
    QbV χ t heps (primesUpTo X) (fun p hp => (mem_filter.mp hp).2),
    ← sum_sdiff_eq_sub hsub]
  calc
    _ ≤ ∑ p ∈ S, |Real.log ‖(1-(characterTwist χ t p/(p:ℂ))*
        (Real.exp (-(1/Real.log (X:ℝ))*Real.log (p:ℝ)):ℂ))⁻¹‖| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, 2*Real.exp (-(1/Real.log (X:ℝ))*Real.log (p:ℝ))/(p:ℝ) :=
      sum_le_sum (fun p hp => Qea χ t heps (hS p hp).1)
    _ = 2*∑ p ∈ S, Real.exp (-Real.log (p:ℝ)/Real.log (X:ℝ))/(p:ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      rw [show -(1/Real.log (X:ℝ))*Real.log (p:ℝ)=
        -Real.log (p:ℝ)/Real.log (X:ℝ) by ring]
      ring
    _ ≤ 8+8*Qag := by
      have hh := Qd6 hX S hS
      nlinarith
theorem QdH {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {X : ℕ} (hX : 1≤ Real.log (X:ℝ)) :
    |Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I)‖-
      Real.log ‖Qau χ t (1/Real.log (X:ℝ)) (primesUpTo X)‖| ≤
        8+8*Qag := by
  have heps : 0<1/Real.log (X:ℝ) := by positivity
  have hs : 1<(1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I).re := by
    simp only [Complex.sub_re,Complex.add_re,Complex.one_re,Complex.ofReal_re,
      Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero]
    linarith
  have hn := χ.LSeries_ne_zero_of_one_lt_re hs
  have ht := Qd7 χ t heps
  have hlog := (Real.continuousAt_log (norm_ne_zero_iff.mpr hn)).tendsto.comp ht.norm
  apply le_of_tendsto ((hlog.sub tendsto_const_nhds).abs)
  filter_upwards [eventually_ge_atTop X] with Y hXY
  exact Qd9 χ t hX hXY
theorem QbL {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {X : ℕ} (hX : 1≤ Real.log (X:ℝ)) :
    |Real.log ‖Qay χ t (primesUpTo X)‖-
      Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I)‖| ≤
        10+10*Qag := by
  have hshift := QdI χ t hX (primesUpTo X) Subset.rfl
  have htail := QdH χ t hX
  have hh := abs_sub_le (Real.log ‖Qay χ t (primesUpTo X)‖)
    (Real.log ‖Qau χ t (1/Real.log (X:ℝ)) (primesUpTo X)‖)
    (Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I)‖)
  rw [abs_sub_comm] at htail
  linarith
theorem QbS {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {Y X : ℕ}
    (hY : 1≤ Real.log (Y:ℝ)) (hX : 1≤ Real.log (X:ℝ)) (hYX : Y≤ X) :
    |(∑ p ∈ primesUpTo X \ primesUpTo Y, characterTwist χ t p/(p:ℂ)).re-
      (Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I)‖-
        Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (Y:ℝ):ℝ)-(t:ℂ)*Complex.I)‖)| ≤
        24+20*Qag := by
  have hsub : primesUpTo Y⊆primesUpTo X := by
    intro p hp
    obtain ⟨hp,hprime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hp).trans_le (by omega)),hprime⟩
  rw [sum_sdiff_eq_sub hsub,Complex.sub_re]
  have hEX := abs_le.mp (QbM χ t X (primesUpTo X) Subset.rfl)
  have hEY := abs_le.mp (QbM χ t Y (primesUpTo Y) Subset.rfl)
  have hLX := abs_le.mp (QbL χ t hX)
  have hLY := abs_le.mp (QbL χ t hY)
  apply abs_le.mpr
  constructor <;> linarith [hEX.1,hEX.2,hEY.1,hEY.2,hLX.1,hLX.2,hLY.1,hLY.2]
end TPC
end OAI
namespace OAI
namespace TPC
open Set
open scoped Classical
lemma Qer {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hne : f x≠0) :
    HasDerivAt (fun y => Real.log ‖f y‖) (f'/f x).re x := by
  have hre : HasDerivAt (fun y => (f y).re) f'.re x := by
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
  have him : HasDerivAt (fun y => (f y).im) f'.im x := by
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf
  have hsq : HasDerivAt (fun y => Complex.normSq (f y))
      ((f'.re*(f x).re+(f x).re*f'.re)+(f'.im*(f x).im+(f x).im*f'.im)) x := by
    simpa only [Complex.normSq_apply, Pi.mul_apply, Pi.add_apply] using!
      (hre.mul hre).add (him.mul him)
  have hsq0 : Complex.normSq (f x)≠0 := by
    exact fun h => hne (Complex.normSq_eq_zero.mp h)
  have hh := (hsq.log hsq0).div_const 2
  have he : (fun y => Real.log (Complex.normSq (f y))/2) =
      (fun y => Real.log ‖f y‖) := by
    funext y
    rw [Complex.normSq_eq_norm_sq,Real.log_pow]
    ring
  rw [he] at hh
  convert! hh using 1
  rw [Complex.div_re]
  ring
lemma QeE {f f' : ℝ → ℂ} {a b K : ℝ}
    (hab : a≤ b) (hf : ∀x∈Icc a b,HasDerivAt f (f' x) x)
    (hne : ∀x∈Icc a b,f x≠0)
    (hbound : ∀x∈Ico a b,‖f' x/f x‖≤ K) :
    |Real.log ‖f b‖-Real.log ‖f a‖|≤ K*(b-a) := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun x => Real.log ‖f x‖)
    (f' := fun x => (f' x/f x).re)
    (fun x hx => (Qer (hf x hx) (hne x hx)).hasDerivWithinAt)
    (fun x hx => (by
      simpa only [Real.norm_eq_abs] using
        (Complex.abs_re_le_norm (f' x/f x)).trans (hbound x hx))) b (right_mem_Icc.mpr hab)
  simpa only [Real.norm_eq_abs] using hh
lemma QdG {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hq : 0< q) (t : ℝ) {σ : ℝ} (hσ : 1<σ) :
    HasDerivAt (fun x : ℝ => LSeries (fun n : ℕ => (χ n : ℂ)) ((x:ℂ)-(t:ℂ)*Complex.I))
      (deriv (LSeries (fun n : ℕ => (χ n : ℂ))) ((σ:ℂ)-(t:ℂ)*Complex.I)) σ := by
  have hs : 1<((σ:ℂ)-(t:ℂ)*Complex.I).re := by simpa using hσ
  have hconv : LSeries.abscissaOfAbsConv (fun n : ℕ => (χ n : ℂ))<((σ:ℂ)-(t:ℂ)*Complex.I).re := by
    rw [χ.absicssaOfAbsConv_eq_one (Nat.ne_of_gt hq)]
    exact_mod_cast hs
  have hc := (LSeries_hasDerivAt hconv).differentiableAt.hasDerivAt
  have hh := hc.comp (σ:ℂ) ((hasDerivAt_id (σ:ℂ)).sub_const ((t:ℂ)*Complex.I))
  simpa only [mul_one, Function.comp_apply, id_eq] using! hh.comp_ofReal
theorem QbK {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hq : 0< q) (t : ℝ) {Y X : ℕ} (hY : 1≤ Real.log (Y:ℝ)) (hYX : Y≤ X)
    {K : ℝ} (hK : 0≤ K)
    (hbound : ∀ σ ∈ Ico (1+1/Real.log (X:ℝ)) (1+1/Real.log (Y:ℝ)),
      ‖logDeriv (LSeries (fun n : ℕ => (χ n : ℂ))) ((σ:ℂ)-(t:ℂ)*Complex.I)‖≤ K*Real.log (Y:ℝ)) :
    |Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I)‖-
      Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (Y:ℝ):ℝ)-(t:ℂ)*Complex.I)‖|≤ K := by
  have hY0 : (0:ℝ)< Y :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg Y)).mp (by linarith))
  have hYXr : (Y:ℝ)≤ X := by exact_mod_cast hYX
  have hlog : Real.log (Y:ℝ)≤ Real.log (X:ℝ) := Real.log_le_log hY0 hYXr
  have hX : 1≤ Real.log (X:ℝ) := hY.trans hlog
  have hLY : 0< Real.log (Y:ℝ) := by linarith
  have hLX : 0< Real.log (X:ℝ) := by linarith
  let a := 1+1/Real.log (X:ℝ)
  let b := 1+1/Real.log (Y:ℝ)
  have hab : a≤ b := add_le_add_right (one_div_le_one_div_of_le hLY hlog) 1
  have ha : 1< a := by dsimp only [a]; linarith [one_div_pos.mpr hLX]
  have hf : ∀σ∈Icc a b,HasDerivAt
      (fun x : ℝ => LSeries (fun n : ℕ => (χ n : ℂ)) ((x:ℂ)-(t:ℂ)*Complex.I))
      (deriv (LSeries (fun n : ℕ => (χ n : ℂ))) ((σ:ℂ)-(t:ℂ)*Complex.I)) σ :=
    fun σ hσ => QdG χ hq t (ha.trans_le hσ.1)
  have hne : ∀σ∈Icc a b,LSeries (fun n : ℕ => (χ n : ℂ)) ((σ:ℂ)-(t:ℂ)*Complex.I)≠0 := by
    intro σ hσ
    apply χ.LSeries_ne_zero_of_one_lt_re
    simpa using ha.trans_le hσ.1
  have hbnd : ∀σ∈Ico a b,
      ‖deriv (LSeries (fun n : ℕ => (χ n : ℂ))) ((σ:ℂ)-(t:ℂ)*Complex.I)/
        LSeries (fun n : ℕ => (χ n : ℂ)) ((σ:ℂ)-(t:ℂ)*Complex.I)‖≤ K*Real.log (Y:ℝ) := by
    intro σ hσ
    exact hbound σ hσ
  have hh := QeE hab hf hne hbnd
  have hwidth : b-a≤1/Real.log (Y:ℝ) := by
    dsimp only [a,b]
    linarith [one_div_pos.mpr hLX]
  have hcost : (K*Real.log (Y:ℝ))*(b-a)≤ K := by
    calc
      _ ≤ (K*Real.log (Y:ℝ))*(1/Real.log (Y:ℝ)) :=
        mul_le_mul_of_nonneg_left hwidth (mul_nonneg hK hLY.le)
      _ = K := by field_simp
  have hh' := hh.trans hcost
  rw [abs_sub_comm] at hh'
  simpa only [a,b,Complex.ofReal_add,Complex.ofReal_one] using hh'
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter Asymptotics MeasureTheory
open scoped Classical Topology
lemma QbU {q : ℕ} (χ : DirichletCharacter ℂ q) (k n : ℕ) :
    χ ((q*k+n:ℕ):ZMod q)=χ (n:ZMod q) := by
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]
lemma Qd0 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) :
    (∑ n∈range q,χ (n:ZMod q))=0 := by
  have hs := χ.sum_eq_zero_of_ne_one hχ
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    calc
      _ = ∑ n : Fin (q+1),χ (n.val:ZMod (q+1)) :=
        (Fin.sum_univ_eq_sum_range (fun n : ℕ => χ (n:ZMod (q+1))) (q+1)).symm
      _ = ∑ n : ZMod (q+1),χ n := by
        apply sum_congr rfl
        intro n _
        exact congrArg χ (ZMod.natCast_zmod_val (n := q+1) n)
      _ = 0 := hs
lemma QdL {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (k : ℕ) :
    (∑ n∈range (q*k),χ (n:ZMod q))=0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add,ih,zero_add]
    simp_rw [QbU]
    exact Qd0 χ hχ
lemma Qd5 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (N : ℕ) :
    (∑ n∈range N,χ (n:ZMod q))=∑ n∈range (N%q),χ (n:ZMod q) := by
  have hN : N=q*(N/q)+N%q := by
    simpa only [Nat.mul_comm] using (Nat.div_add_mod N q).symm
  conv_lhs => rw [hN,sum_range_add,QdL χ hχ,zero_add]
  exact sum_congr rfl (fun n _ => QbU χ (N/q) n)
theorem Qd4 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (N : ℕ) :
    ‖∑ n∈range N,χ (n:ZMod q)‖≤(q:ℝ) := by
  rw [Qd5 χ hχ]
  calc
    _ ≤ ∑ n∈range (N%q),‖χ (n:ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈range (N%q),(1:ℝ) := sum_le_sum (fun n _ => χ.norm_le_one _)
    _ = (N%q:ℕ) := by simp
    _ ≤ (q:ℝ) := by exact_mod_cast (Nat.mod_lt N (NeZero.pos q)).le
lemma QdA {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (N : ℕ) :
    (∑ n∈Icc 1 N,χ (n:ZMod q))=∑ n∈range (N+1),χ (n:ZMod q) := by
  have hq : q≠1 := by
    intro hq
    subst q
    apply hχ
    ext n
    have hn : n=(1:ZMod 1) := Subsingleton.elim _ _
    simp [hn]
  let : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq
  rw [Nat.range_succ_eq_Icc_zero]
  have hset : Icc 1 N=Ioc 0 N := by ext n; simp; omega
  rw [hset,←add_sum_Ioc_eq_sum_Icc (Nat.zero_le N),Nat.cast_zero,
    MulChar.map_zero χ,zero_add]
theorem Qa1 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (N : ℕ) :
    ‖∑ n∈Icc 1 N,χ (n:ZMod q)‖≤(q:ℝ) := by
  rw [QdA χ hχ]
  exact Qd4 χ hχ (N+1)
lemma QbX {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) :
    (fun N : ℕ => ∑ n∈Icc 1 N,χ (n:ZMod q)) =O[atTop]
      (fun N : ℕ => (N:ℝ)^(0:ℝ)) := by
  refine isBigO_iff.mpr ⟨(q:ℝ),Eventually.of_forall (fun N => ?_)⟩
  simpa only [Real.rpow_zero,norm_one,mul_one] using Qa1 χ hχ N
theorem QdC {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) {s : ℂ} (hs : 1< s.re) :
    DirichletCharacter.LFunction χ s =
      s*∫ t in Set.Ioi (1:ℝ),
        (∑ n∈Icc 1 ⌊t⌋₊,χ (n:ZMod q))*(t:ℂ)^(-(s+1)) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact LSeries_eq_mul_integral (fun n => χ (n:ZMod q)) (by norm_num : (0:ℝ)≤0)
    (by linarith : (0:ℝ)< s.re) (χ.LSeriesSummable_of_one_lt_re hs)
    (QbX χ hχ)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology
variable {q : ℕ} [NeZero q]
noncomputable def QaP (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊t⌋₊, χ (n : ZMod q)
noncomputable def QaA (χ : DirichletCharacter ℂ q) (s : ℂ) (t : ℝ) : ℂ :=
  QaP χ t * (t : ℂ) ^ (-(s + 1))
noncomputable def Qas (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  s * ∫ t in Set.Ioi (1 : ℝ), QaA χ s t
omit [NeZero q] in
lemma Qde (χ : DirichletCharacter ℂ q) :
    Measurable (QaP χ) := by
  exact (measurable_from_nat (f := fun N => ∑ n ∈ Icc 1 N, χ (n : ZMod q))).comp
    Nat.measurable_floor
lemma mrtCharacterSummatory_norm (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    ‖QaP χ t‖ ≤ (q : ℝ) :=
  Qa1 χ hχ ⌊t⌋₊
lemma Qdb (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (s : ℂ) {t : ℝ} (ht : 1 < t) :
    ‖QaA χ s t‖ ≤ (q : ℝ) * t ^ (-(s.re + 1)) := by
  rw [QaA, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), Complex.neg_re,
    Complex.add_re, Complex.one_re]
  exact mul_le_mul_of_nonneg_right (mrtCharacterSummatory_norm χ hχ t)
    (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
lemma Qda (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Set.Ioi (1 : ℝ), QaA χ s t‖ ≤ (q : ℝ) / s.re := by
  have hexp : -(s.re + 1) < -1 := by linarith
  calc
    _ ≤ ∫ t in Set.Ioi (1 : ℝ), (q : ℝ) * t ^ (-(s.re + 1)) := by
      apply norm_integral_le_of_norm_le
        ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul (q : ℝ))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Qdb χ hχ s ht
    _ = (q : ℝ) / s.re := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow]
      field_simp [ne_of_gt hs]
      ring
theorem Qc9 (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖Qas χ s‖ ≤ (q : ℝ) * ‖s‖ / s.re := by
  rw [Qas, norm_mul]
  calc
    _ ≤ ‖s‖ * ((q : ℝ) / s.re) :=
      mul_le_mul_of_nonneg_left (Qda χ hχ hs) (norm_nonneg s)
    _ = _ := by ring
theorem Qc7 (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    Qas χ s = DirichletCharacter.LFunction χ s :=
  (QdC χ hχ hs).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Filter MeasureTheory Asymptotics
open scoped BigOperators Classical Topology
variable {q : ℕ} [NeZero q]
noncomputable def Qam (χ : DirichletCharacter ℂ q) : ℝ → ℂ :=
  (Set.Ioi (1 : ℝ)).indicator (QaP χ)
omit [NeZero q] in
lemma Qc5 (χ : DirichletCharacter ℂ q) :
    Measurable (Qam χ) :=
  (Qde χ).indicator measurableSet_Ioi
lemma Qbw (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    ‖Qam χ t‖ ≤ (q : ℝ) := by
  by_cases ht : 1 < t
  · simpa only [Qam, Set.mem_Ioi, Set.indicator_apply, if_pos ht] using
      mrtCharacterSummatory_norm χ hχ t
  · simp only [Qam, Set.mem_Ioi, Set.indicator_apply, if_neg ht, norm_zero]
    exact Nat.cast_nonneg q
lemma Qc4 (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    LocallyIntegrableOn (Qam χ) (Set.Ioi (0 : ℝ)) := by
  refine (locallyIntegrableOn_const (s := Set.Ioi (0 : ℝ)) (q : ℝ)).mono
    (Qc5 χ).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by simpa using Qbw χ hχ t
lemma Qc2 (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    Qam χ =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
  refine IsBigO.of_bound (q : ℝ) (Eventually.of_forall fun t => ?_)
  simpa only [neg_zero, Real.rpow_zero, norm_one, mul_one] using Qbw χ hχ t
omit [NeZero q] in
lemma Qc3 (χ : DirichletCharacter ℂ q) (b : ℝ) :
    Qam χ =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-b)) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [(eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with t ht
  have hnot : t ∉ Set.Ioi (1 : ℝ) := by change ¬1 < t; linarith
  simp only [Qam, Set.indicator_of_notMem hnot, norm_zero, zero_mul, le_refl]
omit [NeZero q] in
lemma Qc8 (χ : DirichletCharacter ℂ q) (s : ℂ) :
    Qas χ s = s * mellin (Qam χ) (-s) := by
  unfold Qas mellin
  congr 1
  have heq : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • Qam χ t) =
      (Set.Ioi (1 : ℝ)).indicator (QaA χ s) := by
    funext t
    by_cases ht : 1 < t
    · simp only [Qam, Set.indicator_apply, Set.mem_Ioi, if_pos ht,
        smul_eq_mul, QaA]
      rw [show -s - 1 = -(s + 1) by ring, mul_comm]
    · have hn : t ∉ Set.Ioi (1 : ℝ) := ht
      simp only [Qam, Set.indicator_of_notMem hn, smul_zero]
  rw [heq, setIntegral_indicator measurableSet_Ioi]
  rw [Set.inter_eq_right.mpr (show Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) from
    fun t ht => lt_trans (show (0 : ℝ) < 1 from zero_lt_one) ht)]
theorem Qc6 (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (Qas χ) s := by
  have hm : DifferentiableAt ℂ (mellin (Qam χ)) (-s) := by
    apply mellin_differentiableAt_of_isBigO_rpow
      (Qc4 χ hχ) (Qc2 χ hχ)
      (b := -s.re - 1)
    · simpa only [Complex.neg_re] using neg_neg_of_pos hs
    · exact Qc3 χ _
    · simp only [Complex.neg_re]
      linarith
  have heq : Qas χ = fun z => z * mellin (Qam χ) (-z) :=
    funext (Qc8 χ)
  rw [heq]
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)
theorem Qbx (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    Qas χ s = DirichletCharacter.LFunction χ s := by
  let U : Set ℂ := {z | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd ho
  have hG : AnalyticOnNhd ℂ (Qas χ) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    exact (Qc6 χ hχ hz).differentiableWithinAt
  have heq : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] Qas χ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 1 < (2 : ℂ).re by norm_num)] with z hz
    exact (Qc7 χ hχ hz).symm
  exact (hF.eqOn_of_preconnected_of_eventuallyEq hG hc.isPreconnected
    (show (2 : ℂ) ∈ U by change 0 < (2 : ℂ).re; norm_num) heq hs).symm
theorem QdF (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (q : ℝ) * ‖s‖ / s.re := by
  rw [← Qbx χ hχ hs]
  exact Qc9 χ hχ hs
theorem QbJ (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (2 * q : ℝ) * ‖s‖ := by
  have hs0 : 0 < s.re := by linarith
  calc
    _ ≤ (q : ℝ) * ‖s‖ / s.re := QdF χ hχ hs0
    _ ≤ (q : ℝ) * ‖s‖ / (1/2) :=
      div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg q) (norm_nonneg s))
        (by norm_num) hs
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Complex ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius
variable {q : ℕ} [NeZero q]
noncomputable def Qab : ℝ :=
  1 + ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖
lemma Qby : 0 < Qab := by
  unfold Qab
  have : 0 ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖ :=
    tsum_nonneg fun _ => norm_nonneg _
  linarith
omit [NeZero q] in
lemma QbE (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ (n : ZMod q) * ((μ n : ℤ) : ℂ)‖ ≤ 1 := by
  rw [norm_mul]
  have hμ : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (show |μ n| ≤ 1 from abs_moebius_le_one)
  exact (mul_le_mul (χ.norm_le_one _) hμ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
omit [NeZero q] in
lemma Qdh (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s.re = 2) :
    ‖LSeries (fun n => χ (n : ZMod q) * ((μ n : ℤ) : ℂ)) s‖ ≤
      Qab := by
  have hσ : 1 < s.re := by rw [hs]; norm_num
  have hm := χ.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hσ)
  have hbase : Summable (fun n : ℕ => ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖) :=
    (LSeriesSummable_one_iff.mpr (by norm_num : 1 < (2 : ℂ).re)).norm
  calc
    _ ≤ ∑' n : ℕ, ‖LSeries.term (fun n => χ (n : ZMod q) * ((μ n : ℤ) : ℂ)) s n‖ :=
      norm_tsum_le_tsum_norm hm.norm
    _ ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖ := by
      apply Summable.tsum_le_tsum (fun n => ?_) hm.norm hbase
      simp only [LSeries.norm_term_eq, hs, Complex.re_ofNat, Pi.one_apply, norm_one]
      split_ifs with hn
      · rfl
      · exact div_le_div_of_nonneg_right (QbE χ n)
          (Real.rpow_nonneg n.cast_nonneg _)
    _ ≤ Qab := by unfold Qab; linarith
theorem Qdf (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s.re = 2) :
    ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ Qab := by
  have hσ : 1 < s.re := by rw [hs]; norm_num
  have heq := DirichletCharacter.LSeries.mul_mu_eq_one χ hσ
  have hn := χ.LSeries_ne_zero_of_one_lt_re hσ
  have hi : (LSeries (fun n => χ (n : ZMod q)) s)⁻¹ =
      LSeries (fun n => χ (n : ZMod q) * ((μ n : ℤ) : ℂ)) s := by
    apply (mul_left_cancel₀ hn)
    simpa only [mul_inv_cancel₀ hn, Pi.mul_def] using heq.symm
  rw [DirichletCharacter.LFunction_eq_LSeries χ hσ, hi]
  exact Qdh χ hs
noncomputable def Qac (χ : DirichletCharacter ℂ q) (t : ℝ)
    (z : ℂ) : ℂ :=
  DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z) /
    DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ))
lemma QaY (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Qac χ t 0 = 1 := by
  simp only [Qac, mul_zero, add_zero]
  exact div_self (χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
    intro h; have := congrArg Complex.re h; norm_num at this)) (by norm_num))
lemma QaX (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) :
    Differentiable ℂ (Qac χ t) := by
  unfold Qac
  have ha : Differentiable ℂ (fun z : ℂ => (2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z) := by
    fun_prop
  exact ((DirichletCharacter.differentiable_LFunction hχ).comp ha).div_const _
lemma Qbz (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Qac χ t z‖ ≤
      (2 * q : ℝ) * Qab * (|t| + 4) := by
  have hC : 0 ≤ Qab := Qby.le
  let s : ℂ := (2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z
  have hr : -(1 : ℝ) ≤ z.re := by
    have h := (abs_re_le_norm z).trans hz
    exact (abs_le.mp h).1
  have hs : (1 / 2 : ℝ) ≤ s.re := by
    norm_num [s, Complex.mul_re]
    linarith
  have hsbound : ‖s‖ ≤ |t| + 4 := by
    calc
      ‖s‖ ≤ ‖(2 : ℂ) + Complex.I * (t : ℂ)‖ + ‖(3 / 2 : ℂ) * z‖ := norm_add_le _ _
      _ ≤ (‖(2 : ℂ)‖ + ‖Complex.I * (t : ℂ)‖) + ‖(3 / 2 : ℂ) * z‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ = 2 + |t| + (3 / 2 : ℝ) * ‖z‖ := by
        norm_num [norm_mul]
      _ ≤ |t| + 4 := by linarith
  have hn := QbJ χ hχ hs
  have hi := Qdf χ (s := (2 : ℂ) + Complex.I * (t : ℂ))
    (by simp)
  unfold Qac
  rw [div_eq_mul_inv, norm_mul]
  calc
    _ ≤ ((2 * q : ℝ) * ‖s‖) * Qab :=
      mul_le_mul hn hi (norm_nonneg _) (by positivity)
    _ = ((2 * q : ℝ) * Qab) * ‖s‖ := by ring
    _ ≤ ((2 * q : ℝ) * Qab) * (|t| + 4) :=
      mul_le_mul_of_nonneg_left hsbound (by positivity)
end TPC
end OAI
namespace Erdos970
def ballDR (R : ℝ) : Set ℂ := Metric.ball (0 : ℂ) R
lemma lem_ballDR (R : ℝ) (hR : R > 0) : closure (ballDR R) = Metric.closedBall (0 : ℂ) R := by
  unfold ballDR
  exact closure_ball 0 (ne_of_gt hR)
lemma lem_DRcompact (R : ℝ) (hR : R > 0) : IsCompact (closure (ballDR R)) := by
  rw [lem_ballDR R hR]
  apply Metric.isCompact_of_isClosed_isBounded
  · exact Metric.isClosed_closedBall
  · exact Metric.isBounded_closedBall
open Complex MeasureTheory intervalIntegral
open scoped Interval
open Filter Topology
open Classical
open scoped Topology
end Erdos970
namespace Erdos970
lemma DRinD1 (R : ℝ) (_hR : 0 < R) (hR' : R < 1) :
    Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) 1 := by
  exact Metric.closedBall_subset_ball hR'
def zerosetKfR (R : ℝ) (_hR : 0 < R) (f : ℂ → ℂ) : Set ℂ :=
  {ρ : ℂ | ρ ∈ Metric.closedBall (0 : ℂ) R ∧ f ρ = 0}
lemma lemKinDR (R : ℝ) (hR : 0 < R) (f : ℂ → ℂ) :
    zerosetKfR R hR f ⊆ Metric.closedBall (0 : ℂ) R := by
  intro ρ hρ
  rw [zerosetKfR] at hρ
  exact hρ.1
lemma lemKRinK1 (R : ℝ) (hR : 0 < R) (hR' : R < 1) (f : ℂ → ℂ) :
    zerosetKfR R hR f ⊆ {ρ : ℂ | ρ ∈ Metric.ball (0 : ℂ) 1 ∧ f ρ = 0} := by
  intro ρ hρ
  simp only [zerosetKfR, Set.mem_ofPred_eq] at hρ ⊢
  constructor
  · exact DRinD1 R hR hR' hρ.1
  · exact hρ.2
lemma QcT {D : Set ℂ} (hD : IsCompact D) {Z : Set ℂ} (hZ_inf : Z.Infinite) (hZ_sub_D : Z ⊆ D) :
    ∃ ρ₀ ∈ D, AccPt ρ₀ (Filter.principal Z) :=
  Set.Infinite.exists_accPt_of_subset_isCompact hZ_inf hD hZ_sub_D
lemma QcY (R : ℝ) (hR : 0 < R) (f : ℂ → ℂ) (h_Kf_inf : Set.Infinite (zerosetKfR R hR f)) :
    ∃ ρ₀ ∈ Metric.closedBall (0 : ℂ) R, AccPt ρ₀ (Filter.principal (zerosetKfR R hR f)) := by
  apply QcT
  ·                                                
    rw [← lem_ballDR R hR]
    exact lem_DRcompact R hR
  · exact h_Kf_inf
  · exact lemKinDR R hR f
open Filter Metric Set Bornology Function
lemma QcV (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (ρ₀ : ℂ) (hρ₀_in_D1 : ρ₀ ∈ Metric.ball (0 : ℂ) 1)
    (h_acc : AccPt ρ₀ (Filter.principal ({ρ : ℂ | ρ ∈ Metric.ball (0 : ℂ) 1 ∧ f ρ = 0}))) :
    EqOn f 0 (Metric.ball (0 : ℂ) 1) := by
  have h_subset : Metric.ball (0 : ℂ) 1 ⊆ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall
  have hf_open : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) := AnalyticOnNhd.mono hf h_subset
  have h_conn : IsConnected (Metric.ball (0 : ℂ) 1) := Metric.isConnected_ball (by norm_num : (0 : ℝ) < 1)
  have h_preconn : IsPreconnected (Metric.ball (0 : ℂ) 1) := h_conn.isPreconnected
  have h_zeros_subset : {ρ : ℂ | ρ ∈ Metric.ball (0 : ℂ) 1 ∧ f ρ = 0} ⊆ {z | f z = 0} := by
    intro z hz
    exact hz.2
  have h_acc_zero : AccPt ρ₀ (Filter.principal ({z | f z = 0})) := by
    exact AccPt.mono h_acc (principal_mono.2 h_zeros_subset)
  have h_closure : ρ₀ ∈ closure ({z | f z = 0} \ {ρ₀}) := by
    have h_cluster : ClusterPt ρ₀ (Filter.principal ({z | f z = 0} \ {ρ₀})) :=
      (accPt_principal_iff_clusterPt).mp h_acc_zero
    exact (mem_closure_iff_clusterPt).2 h_cluster
  exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_mem_closure hf_open h_preconn hρ₀_in_D1 h_closure
lemma QcX (R : ℝ) (hR : 0 < R) (hR' : R < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (ρ₀ : ℂ) (hρ₀_in_DR : ρ₀ ∈ Metric.closedBall (0 : ℂ) R)
    (h_acc : AccPt ρ₀ (Filter.principal ({ρ : ℂ | ρ ∈ Metric.ball (0 : ℂ) 1 ∧ f ρ = 0}))) :
    EqOn f 0 (Metric.ball (0 : ℂ) 1) := by
  have hρ₀_in_D1 : ρ₀ ∈ Metric.ball (0 : ℂ) 1 := DRinD1 R hR hR' hρ₀_in_DR
  exact QcV f hf ρ₀ hρ₀_in_D1 h_acc
lemma QcW (R : ℝ) (hR : 0 < R) (hR' : R < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (h_exists_rho0 : ∃ ρ₀ ∈ Metric.closedBall (0 : ℂ) R, AccPt ρ₀ (Filter.principal (zerosetKfR R hR f))) :
    EqOn f 0 (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨ρ₀, hρ₀_in_R, h_acc⟩ := h_exists_rho0
  apply QcX R hR hR' f hf ρ₀ hρ₀_in_R
  exact AccPt.mono h_acc (principal_mono.2 (lemKRinK1 R hR hR' f))
lemma QcU (R : ℝ) (hR : 0 < R) (hR' : R < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (h_Kf_inf : Set.Infinite (zerosetKfR R hR f)) :
    EqOn f 0 (Metric.ball (0 : ℂ) 1) := by
  have h_exists_rho0 := QcY R hR f h_Kf_inf
  exact QcW R hR hR' f hf h_exists_rho0
lemma Qbt (R : ℝ) (hR : 0 < R) (hR' : R < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (h_exists_nonzero : ∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) :
    Set.Finite (zerosetKfR R hR f) := by
  by_contra h_not_finite
  have h_Kf_inf : Set.Infinite (zerosetKfR R hR f) := h_not_finite
  have h_eq_zero := QcU R hR hR' f hf h_Kf_inf
  obtain ⟨z, hz_in_ball, hz_nonzero⟩ := h_exists_nonzero
  have h_f_z_zero : f z = 0 := h_eq_zero hz_in_ball
  exact hz_nonzero h_f_z_zero
open Classical
lemma lem_frho_zero (R R1 : ℝ)
    (hR1_pos : 0 < R1)
    (_hR1_lt_R : R1 < R)
    (f : ℂ → ℂ)
    (_h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (ρ : ℂ) (h_rho_in_KfR1 : ρ ∈ zerosetKfR R1 (by linarith) f) :
    f ρ = 0 := h_rho_in_KfR1.2
lemma QaU (R R1 : ℝ) (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R) (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (hR_lt_1 : R < 1) :
    ∀ (ρ : ℂ) (_h_rho_in_KfR1 : ρ ∈ zerosetKfR R1 (by linarith) f),
    analyticOrderAt f ρ ≠ ⊤ := by
  intro ρ h_rho_in_KfR1
  have hρ_closed_R1 : ρ ∈ Metric.closedBall (0 : ℂ) R1 := h_rho_in_KfR1.1
  have hR1_le_R : R1 ≤ R := by linarith
  have hR1_lt_one : R1 < 1 := by linarith
  have hρ_ball1 : ρ ∈ Metric.ball (0 : ℂ) 1 := by
    have hdist_le : dist ρ (0 : ℂ) ≤ R1 := (Metric.mem_closedBall.mp hρ_closed_R1)
    have hdist_lt : dist ρ (0 : ℂ) < 1 := by linarith
    simpa [Metric.mem_ball] using hdist_lt
  have hf_at_ρ : AnalyticAt ℂ f ρ := by
    have hsubset : Metric.closedBall (0 : ℂ) R1 ⊆ Metric.closedBall (0 : ℂ) 1 :=
      Metric.closedBall_subset_closedBall (le_of_lt hR1_lt_one)
    have hρ_closed1 : ρ ∈ Metric.closedBall (0 : ℂ) 1 := hsubset hρ_closed_R1
    exact h_f_analytic ρ hρ_closed1
  by_contra htop
  have h_eventually_zero : ∀ᶠ z in nhds ρ, f z = 0 := by
    have h_equiv : (analyticOrderAt f ρ = ⊤ ↔ ∀ᶠ z in nhds ρ, f z = 0) := by
      simp [analyticOrderAt, hf_at_ρ]
    exact h_equiv.mp (by simpa using htop)
  have hf_on_ball : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hz' : z ∈ Metric.closedBall (0 : ℂ) 1 :=
      (Metric.ball_subset_closedBall : Metric.ball (0 : ℂ) 1 ⊆ Metric.closedBall (0 : ℂ) 1) hz
    exact h_f_analytic z hz'
  have h_preconn : IsPreconnected (Metric.ball (0 : ℂ) 1) :=
    (Metric.isConnected_ball (by exact (zero_lt_one : (0 : ℝ) < 1))).isPreconnected
  have h_eqOn_zero : Set.EqOn f 0 (Metric.ball (0 : ℂ) 1) :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hf_on_ball h_preconn hρ_ball1
      h_eventually_zero
  have h0_in_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simp [Metric.mem_ball]
  have : f 0 = 0 := by
    have h := h_eqOn_zero h0_in_ball
    simpa [Pi.zero_apply] using h
  exact h_f_nonzero_at_zero this
lemma Qcs (f : ℂ → ℂ) (z : ℂ) (hf : AnalyticAt ℂ f z) (hz : f z = 0) (hfinite : analyticOrderAt f z ≠ ⊤) : analyticOrderAt f z ≥ 1 := by
  have h_order_ne_zero : analyticOrderAt f z ≠ 0 := by
    intro h_order_zero
    have h_f_ne_zero : f z ≠ 0 := by
      rw [← AnalyticAt.analyticOrderAt_eq_zero hf]
      exact h_order_zero
    exact h_f_ne_zero hz
  cases' h : analyticOrderAt f z with n
  ·                                 
    rw [h] at hfinite
    exact False.elim (hfinite rfl)
  ·                                                 
    rw [h] at h_order_ne_zero
    have n_ne_zero : n ≠ 0 := by
      intro n_zero
      rw [n_zero, Nat.cast_zero] at h_order_ne_zero
      exact h_order_ne_zero rfl
    have n_ge_one : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr n_ne_zero
    exact Nat.cast_le.mpr n_ge_one
lemma lem_m_rho_ge_1 (R R1 : ℝ) (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R) (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (hR_lt_1 : R < 1) :
    ∀ (ρ : ℂ) (_h_rho_in_KfR1 : ρ ∈ zerosetKfR R1 (by linarith) f),
    analyticOrderAt f ρ ≥ 1 := by
  intro ρ h_rho_in_KfR1
  have h_f_rho_zero : f ρ = 0 := lem_frho_zero R R1 hR1_pos hR1_lt_R f h_f_analytic ρ h_rho_in_KfR1
  have h_order_finite : analyticOrderAt f ρ ≠ ⊤ := QaU R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero hR_lt_1 ρ h_rho_in_KfR1
  have h_f_analytic_at_rho : AnalyticAt ℂ f ρ := by
    apply h_f_analytic
    have h_R1_lt_1 : R1 < 1 := by linarith
    have h_rho_in_R1 : ρ ∈ Metric.closedBall 0 R1 := h_rho_in_KfR1.1
    exact Metric.closedBall_subset_closedBall (le_of_lt h_R1_lt_1) h_rho_in_R1
  exact Qcs f ρ h_f_analytic_at_rho h_f_rho_zero h_order_finite
lemma Qa8 (R R1 : ℝ) (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ) (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (σ : ℂ) (hσ : σ ∈ zerosetKfR R1 (by linarith) f) :
    ∃ h_σ : ℂ → ℂ, AnalyticAt ℂ h_σ σ ∧ h_σ σ ≠ 0 ∧
    ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ z := by
  classical
  have hσ_closed_R1 : σ ∈ Metric.closedBall (0 : ℂ) R1 := hσ.1
  have hR1_le_R : R1 ≤ R := by linarith
  have hR1_lt_one : R1 < 1 := by linarith
  have hσ_closed1 : σ ∈ Metric.closedBall (0 : ℂ) 1 :=
    (Metric.closedBall_subset_closedBall (le_of_lt hR1_lt_one)) hσ_closed_R1
  have hfσ : AnalyticAt ℂ f σ := h_f_analytic σ hσ_closed1
  have h_order_finite : analyticOrderAt f σ ≠ ⊤ :=
    QaU R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero hR_lt_1 σ hσ
  rcases (hfσ.analyticOrderAt_ne_top).mp h_order_finite with ⟨g, hgσ, hgσ_ne, h_eq⟩
  have h_eq' : ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * g z := by
    refine h_eq.mono ?_
    intro z hz
    simpa [smul_eq_mul, analyticOrderNatAt] using hz
  exact ⟨g, hgσ, hgσ_ne, h_eq'⟩
lemma Qbu [Fact DiskBounds] (B R R1 : ℝ) (hB : 1 < B)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (hf0_eq_one : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (hf_le_B : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B)
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z) :
    (∑ ρ ∈ h_finite_zeros.toFinset, ((analyticOrderAt f ρ).toNat : ℝ)) ≤ (1/Real.log (R/R1)) * Real.log B := by
  exact ((Fact.out (p := DiskBounds)) B R R1 hB hR1_pos hR1_lt_R hR_lt_1 f
    h_f_analytic hf0_eq_one h_finite_zeros h_σ h_σ_spec hf_le_B).1
variable {R R1 r B : ℝ} {f : ℂ → ℂ} {h_σ : ℂ → (ℂ → ℂ)}
variable (hr_pos : 0 < r) (hr_lt_R1 : r < R1) (hR1_lt_R : R1 < R) (hR_lt_1 : R < 1)
variable (hR1_pos : 0 < R1)
variable (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
variable (h_f_zero : f 0 = 1)
variable (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
variable (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
lemma final_ineq1 [Fact DiskBounds]
    (B : ℝ) (hB : 1 < B) (r1 r R R1 : ℝ) (hr1pos : 0 < r1) (hr1_lt_r : r1 < r) (hr_lt_R1 : r < R1)
    (hR1_lt_R : R1 < R) (hR : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (h_f_bounded : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f z‖ ≤ B) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1 \ zerosetKfR R1 (by linarith) f,
    ‖(deriv f z / f z) - ∑ ρ ∈ h_finite_zeros.toFinset,
                 (analyticOrderAt f ρ).toNat / (z - ρ)‖ ≤
    (16 * r^2 / ((r - r1)^3) +
    1 / ((R^2 / R1 - R1) * Real.log (R / R1))) * Real.log B := by
  exact ((Fact.out (p := DiskBounds)) B R R1 hB (by linarith) hR1_lt_R hR f
    h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec
    (fun z hz => h_f_bounded z (by simpa using hz))).2 r1 r hr1pos hr1_lt_r hr_lt_R1
end Erdos970
namespace OAI
namespace TPC
open Complex Filter
open scoped BigOperators Classical Topology
variable {q : ℕ} [NeZero q]
noncomputable def Qao (χ : DirichletCharacter ℂ q) (t : ℝ) : Set ℂ :=
  Erdos970.zerosetKfR (7 / 8) (by norm_num) (Qac χ t)
lemma Qat (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) : (Qao χ t).Finite := by
  apply Erdos970.Qbt (7 / 8) (by norm_num) (by norm_num)
    (Qac χ t)
  · intro z _
    exact (QaX χ hχ t).analyticAt z
  · refine ⟨0, by simp, ?_⟩
    rw [QaY]
    exact one_ne_zero
noncomputable def Qad : ℝ :=
  16 * (4 / 5 : ℝ) ^ 2 / ((4 / 5 : ℝ) - 3 / 4) ^ 3 +
    1 / (((15 / 16 : ℝ) ^ 2 / (7 / 8) - 7 / 8) * Real.log ((15 / 16 : ℝ) / (7 / 8)))
theorem Qa9 [Fact DiskBounds] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 3 / 4)
    (hn : Qac χ t z ≠ 0) :
    ‖deriv (Qac χ t) z / Qac χ t z -
      ∑ ρ ∈ (Qat χ hχ t).toFinset,
        (analyticOrderAt (Qac χ t) ρ).toNat / (z - ρ)‖ ≤
      Qad *
        Real.log ((2 * q : ℝ) * Qab * (|t| + 4)) := by
  let f := Qac χ t
  have hf : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f w := by
    intro w _
    exact (QaX χ hχ t).analyticAt w
  have hf0 : f 0 = 1 := QaY χ t
  have hfin : (Erdos970.zerosetKfR (7 / 8) (by norm_num) f).Finite :=
    Qat χ hχ t
  have hfactor : ∀ ρ : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      (ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f →
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g w) := by
    intro ρ
    by_cases hρ : ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f
    · obtain ⟨g, hg, hgne, heq⟩ := Erdos970.Qa8
        (15 / 16) (7 / 8) (by norm_num) (by norm_num) (by norm_num) f hf
        (by rw [hf0]; exact one_ne_zero) ρ hρ
      exact ⟨g, hg, hgne, fun _ => heq⟩
    · exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, fun h => (hρ h).elim⟩
  let g : ℂ → ℂ → ℂ := fun ρ => Classical.choose (hfactor ρ)
  have hg : ∀ ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f,
      AnalyticAt ℂ (g ρ) ρ ∧ g ρ ρ ≠ 0 ∧
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g ρ w := by
    intro ρ hρ
    exact ⟨(Classical.choose_spec (hfactor ρ)).1,
      (Classical.choose_spec (hfactor ρ)).2.1,
      (Classical.choose_spec (hfactor ρ)).2.2 hρ⟩
  have hK : 1 ≤ Qab := by
    unfold Qab
    have hsum : 0 ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖ :=
      tsum_nonneg fun _ => norm_nonneg _
    linarith
  have hB : 1 < (2 * q : ℝ) * Qab * (|t| + 4) := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hscale : 1 ≤ (2 * q : ℝ) * Qab := by nlinarith
    have hm := le_mul_of_one_le_left (show 0 ≤ |t|+4 by positivity) hscale
    linarith [abs_nonneg t]
  have hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) (15 / 16 : ℝ),
      ‖f w‖ ≤ (2 * q : ℝ) * Qab * (|t| + 4) := by
    intro w hw
    apply Qbz χ hχ t
    have hw' : ‖w‖ ≤ 15 / 16 := by simpa using hw
    linarith
  have hz' : z ∈ Metric.closedBall (0 : ℂ) (3 / 4 : ℝ) \
      Erdos970.zerosetKfR (7 / 8) (by norm_num) f := by
    refine ⟨by simpa using hz, ?_⟩
    intro h
    exact hn h.2
  exact Erdos970.final_ineq1 ((2 * q : ℝ) * Qab * (|t| + 4)) hB
    (3 / 4) (4 / 5) (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    f hf hf0 hfin hg hbound z hz'
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset
open scoped BigOperators Classical
variable {q : ℕ} [NeZero q]
noncomputable def Qaf (t : ℝ) (z : ℂ) : ℂ :=
  (2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z
noncomputable def Qah (σ : ℝ) : ℂ :=
  (((2 / 3 : ℝ) * (σ - 2) : ℝ) : ℂ)
lemma QaE (σ t : ℝ) :
    Qaf t (Qah σ) =
      (σ : ℂ) + Complex.I * (t : ℂ) := by
  unfold Qaf Qah
  push_cast
  ring
lemma Qdc (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) (z : ℂ) :
    deriv (Qac χ t) z =
      (deriv (DirichletCharacter.LFunction χ) (Qaf t z) * (3 / 2 : ℂ)) /
        DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ)) := by
  have ha : HasDerivAt (Qaf t) (3 / 2 : ℂ) z := by
    exact (hasDerivAt_const_mul (3 / 2 : ℂ)).const_add
      ((2 : ℂ) + Complex.I * (t : ℂ))
  exact (((DirichletCharacter.differentiable_LFunction hχ _).hasDerivAt.comp z ha).div_const
    (DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ)))).deriv
lemma Qba (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) (z : ℂ)
    (hn : DirichletCharacter.LFunction χ (Qaf t z) ≠ 0) :
    deriv (Qac χ t) z / Qac χ t z =
      (3 / 2 : ℂ) *
        (deriv (DirichletCharacter.LFunction χ) (Qaf t z) /
          DirichletCharacter.LFunction χ (Qaf t z)) := by
  have hc : DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ)) ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num)
  rw [Qdc χ hχ]
  change (_ / _) / (DirichletCharacter.LFunction χ (Qaf t z) / _) = _
  field_simp [hn, hc]
lemma QbA (χ : DirichletCharacter ℂ q)
    (t : ℝ) {ρ : ℂ} (hρ : ρ ∈ Qao χ t) :
    DirichletCharacter.LFunction χ (Qaf t ρ) = 0 := by
  have hzero : Qac χ t ρ = 0 := hρ.2
  have hc : DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ)) ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
      intro h; have := congrArg Complex.re h; norm_num at this)) (by norm_num)
  exact (div_eq_zero_iff.mp hzero).resolve_right hc
lemma Qdd (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) {ρ : ℂ} (hρ : ρ ∈ Qao χ t) :
    ρ.re < -(2 / 3 : ℝ) := by
  by_contra! h
  have hs : 1 ≤ (Qaf t ρ).re := by
    norm_num [Qaf, Complex.mul_re]
    linarith
  exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs
    (QbA χ t hρ)
lemma QbB {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    ‖Qah σ‖ ≤ 3 / 4 := by
  rw [Qah, Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;> linarith
lemma QbG (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) {σ : ℝ} (hσ : 1 < σ)
    {ρ : ℂ} (hρ : ρ ∈ Qao χ t) :
    0 ≤ (((analyticOrderAt (Qac χ t) ρ).toNat : ℂ) /
      (Qah σ - ρ)).re := by
  have hr := Qdd χ hχ t hρ
  have hd : 0 ≤ (Qah σ - ρ).re := by
    simp only [Complex.sub_re, Qah, Complex.ofReal_re]
    linarith
  rw [Complex.div_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) (Complex.normSq_nonneg _)
theorem Qdk [Fact DiskBounds] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        (2 / 3 : ℝ) * Qad *
          Real.log ((2 * q : ℝ) * Qab * (|t| + 4)) := by
  let z := Qah σ
  have hp : DirichletCharacter.LFunction χ (Qaf t z) ≠ 0 := by
    rw [QaE]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using hσ.le)
  have hn : Qac χ t z ≠ 0 := by
    exact div_ne_zero hp (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num))
  have he := Qa9 χ hχ t (QbB hσ hσ2) hn
  have hre := (Complex.abs_re_le_norm _).trans he
  have hs : 0 ≤ ∑ ρ ∈ (Qat χ hχ t).toFinset,
      (((analyticOrderAt (Qac χ t) ρ).toNat : ℂ) / (z - ρ)).re := by
    apply sum_nonneg
    intro ρ hρ
    exact QbG χ hχ t hσ
      ((Qat χ hχ t).mem_toFinset.mp hρ)
  rw [Complex.sub_re, Complex.re_sum] at hre
  have hlow := (abs_le.mp hre).1
  rw [Qba χ hχ t z hp, QaE] at hlow
  norm_num [Complex.mul_re] at hlow
  simp only [neg_div, Complex.neg_re]
  nlinarith
lemma Qdr (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) {ρ : ℂ} (hρ : ρ ∈ Qao χ t) :
    1 ≤ (analyticOrderAt (Qac χ t) ρ).toNat := by
  have hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (Qac χ t) z := by
    intro z _
    exact (QaX χ hχ t).analyticAt z
  have hf0 : Qac χ t 0 ≠ 0 := by
    rw [QaY]
    exact one_ne_zero
  have hfinite := Erdos970.QaU (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (Qac χ t) hf hf0
    (by norm_num) ρ hρ
  have hpos := Erdos970.lem_m_rho_ge_1 (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (Qac χ t) hf hf0
    (by norm_num) ρ hρ
  simpa using ENat.toNat_le_toNat hpos hfinite
lemma Qdo (χ : DirichletCharacter ℂ q)
    (t : ℝ) {β : ℝ} (hβ : 3 / 4 ≤ β) (hβ1 : β ≤ 1)
    (hzero : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    Qah β ∈ Qao χ t := by
  have hn : ‖Qah β‖ ≤ 7 / 8 := by
    rw [Qah, Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith
  refine ⟨by simpa using hn, ?_⟩
  change DirichletCharacter.LFunction χ
    (Qaf t (Qah β)) / _ = 0
  rw [QaE, hzero, zero_div]
lemma Qds (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (t : ℝ) {σ β : ℝ} (hσ : 1 < σ) (hβ : 3 / 4 ≤ β) (hβ1 : β ≤ 1)
    (hzero : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    (3 / 2 : ℝ) / (σ - β) ≤
      ∑ ρ ∈ (Qat χ hχ t).toFinset,
        (((analyticOrderAt (Qac χ t) ρ).toNat : ℂ) /
          (Qah σ - ρ)).re := by
  let w := Qah β
  have hw := Qdo χ t hβ hβ1 hzero
  have hm := Qdr χ hχ t hw
  have hd0 : 0 < σ - β := by linarith
  have hd : 0 < (2 / 3 : ℝ) * (σ - β) := mul_pos (by norm_num) hd0
  have hdiff : Qah σ - w =
      (((2 / 3 : ℝ) * (σ - β) : ℝ) : ℂ) := by
    dsimp [w, Qah]
    push_cast
    ring
  have hterm : (3 / 2 : ℝ) / (σ - β) ≤
      (((analyticOrderAt (Qac χ t) w).toNat : ℂ) /
        (Qah σ - w)).re := by
    rw [hdiff]
    change (3 / 2 : ℝ) / (σ - β) ≤
      ((((analyticOrderAt (Qac χ t) w).toNat : ℝ) : ℂ) /
        (((2 / 3 : ℝ) * (σ - β) : ℝ) : ℂ)).re
    rw [← Complex.ofReal_div, Complex.ofReal_re]
    calc
      _ = 1 / ((2 / 3 : ℝ) * (σ - β)) := by field_simp [ne_of_gt hd0]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hm) hd.le
  exact hterm.trans (single_le_sum
    (fun ρ hρ => QbG χ hχ t hσ
      ((Qat χ hχ t).mem_toFinset.mp hρ))
    ((Qat χ hχ t).mem_toFinset.mpr hw))
theorem Qdl [Fact DiskBounds] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) {σ β : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2)
    (hβ : 3 / 4 ≤ β) (hβ1 : β ≤ 1)
    (hzero : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        (2 / 3 : ℝ) * Qad *
          Real.log ((2 * q : ℝ) * Qab * (|t| + 4)) - 1 / (σ - β) := by
  let z := Qah σ
  have hp : DirichletCharacter.LFunction χ (Qaf t z) ≠ 0 := by
    rw [QaE]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using hσ.le)
  have hn : Qac χ t z ≠ 0 :=
    div_ne_zero hp (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num))
  have he := Qa9 χ hχ t (QbB hσ hσ2) hn
  have hre := (Complex.abs_re_le_norm _).trans he
  have hs := Qds χ hχ t hσ hβ hβ1 hzero
  have hfrac : (3 / 2 : ℝ) / (σ - β) = (3 / 2 : ℝ) * (1 / (σ - β)) := by ring
  rw [hfrac] at hs
  rw [Complex.sub_re, Complex.re_sum] at hre
  have hlow := (abs_le.mp hre).1
  rw [Qba χ hχ t z hp, QaE] at hlow
  norm_num [Complex.mul_re] at hlow
  simp only [neg_div, Complex.neg_re]
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
noncomputable def Qaa (q : ℕ) (t : ℝ) : ℝ :=
  Real.log ((q:ℝ)*(|t|+2))
lemma QaI (q : ℕ) [NeZero q] (t : ℝ) :
    Qaa q t=Real.log (q:ℝ)+Real.log (|t|+2) := by
  exact Real.log_mul (by exact_mod_cast NeZero.ne q) (by positivity)
lemma QaH (q : ℕ) [NeZero q] (t : ℝ) :
    Real.log (|t|+2) ≤ Qaa q t := by
  rw [QaI]
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  linarith [Real.log_nonneg hq]
lemma QaC (q : ℕ) [NeZero q] (t : ℝ) :
    0 < Qaa q t :=
  (Real.log_pos (by linarith [abs_nonneg t] : 1 < |t|+2)).trans_le
    (QaH q t)
lemma QbR (q : ℕ) [NeZero q] (t : ℝ) :
    Real.log (q:ℝ) ≤ Qaa q t := by
  rw [QaI]
  linarith [Real.log_nonneg (show 1 ≤ |t|+2 by linarith [abs_nonneg t])]
lemma QbN (q : ℕ) [NeZero q] (t : ℝ) :
    Qaa q (2*t) ≤ 2*Qaa q t := by
  have hq : 0 ≤ Real.log (q:ℝ) :=
    Real.log_nonneg (by exact_mod_cast NeZero.pos q)
  have hd : Real.log (|2*t|+2) ≤ 2*Real.log (|t|+2) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _  ≤  Real.log ((|t|+2)^2) := by
        apply Real.log_le_log (by positivity)
        nlinarith [abs_nonneg t,sq_nonneg (|t|)]
      _ = _ := by rw [Real.log_pow]; norm_num
  rw [QaI,QaI]
  linarith
lemma QaB : 0 < Qad := by
  have hl : 0 < Real.log ((15/16:ℝ)/(7/8)) := Real.log_pos (by norm_num)
  unfold Qad
  positivity
lemma QbQ (q : ℕ) [NeZero q] (t : ℝ) :
    Real.log ((2*q:ℝ)*Qab*(|t|+4)) ≤
      (Real.log (4*Qab)/Real.log 2+1)*Qaa q t := by
  have hK : 1 ≤ Qab := by
    unfold Qab
    exact le_add_of_nonneg_right (tsum_nonneg (fun _ => norm_nonneg _))
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hA : 0 < 4*Qab := by positivity
  have hlogA : 0 ≤ Real.log (4*Qab) :=
    Real.log_nonneg (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH : Real.log 2 ≤ Qaa q t :=
    (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])).trans
      (QaH q t)
  have hr : Real.log (4*Qab) ≤
      (Real.log (4*Qab)/Real.log 2)*Qaa q t := by
    calc
      _ = (Real.log (4*Qab)/Real.log 2)*Real.log 2 :=
        (div_mul_cancel₀ _ hlog2.ne').symm
      _  ≤  _ := mul_le_mul_of_nonneg_left hH (div_nonneg hlogA hlog2.le)
  have hc : (2*q:ℝ)*Qab*(|t|+4) ≤
      (4*Qab)*((q:ℝ)*(|t|+2)) := by
    calc
      _ = ((q:ℝ)*Qab)*(2*(|t|+4)) := by ring
      _  ≤  ((q:ℝ)*Qab)*(4*(|t|+2)) :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg t]) (by positivity)
      _ = _ := by ring
  calc
    _  ≤  Real.log ((4*Qab)*((q:ℝ)*(|t|+2))) :=
      Real.log_le_log (by positivity) hc
    _ = Real.log (4*Qab)+Qaa q t :=
      Real.log_mul hA.ne' (by positivity)
    _  ≤  _ := by nlinarith
theorem Qa2 [Fact DiskBounds] : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ t σ : ℝ, 1 < σ → σ ≤ 2 →
      (-deriv (DirichletCharacter.LFunction χ) ((σ:ℂ)+Complex.I*(t:ℂ))/
        DirichletCharacter.LFunction χ ((σ:ℂ)+Complex.I*(t:ℂ))).re ≤
          C*Qaa q t ∧
      ∀ β : ℝ, 3/4 ≤ β → β ≤ 1 →
        DirichletCharacter.LFunction χ ((β:ℂ)+Complex.I*(t:ℂ))=0 →
        (-deriv (DirichletCharacter.LFunction χ) ((σ:ℂ)+Complex.I*(t:ℂ))/
          DirichletCharacter.LFunction χ ((σ:ℂ)+Complex.I*(t:ℂ))).re ≤
            C*Qaa q t-1/(σ-β) := by
  let C := (2/3:ℝ)*Qad*
    (Real.log (4*Qab)/Real.log 2+1)
  have hC : 0 < C := by
    have hD := QaB
    have hK := Qby
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hK1 : 1 ≤ Qab := by
      unfold Qab
      exact le_add_of_nonneg_right (tsum_nonneg (fun _ => norm_nonneg _))
    have hlogK : 0 ≤ Real.log (4*Qab) :=
      Real.log_nonneg (by linarith)
    dsimp only [C]
    positivity
  refine ⟨C,hC,?_⟩
  intro q _ χ hχ t σ hσ hσ2
  have hE : (2/3:ℝ)*Qad*
      Real.log ((2*q:ℝ)*Qab*(|t|+4)) ≤ C*Qaa q t := by
    dsimp only [C]
    calc
      _  ≤  ((2/3:ℝ)*Qad)*
          ((Real.log (4*Qab)/Real.log 2+1)*Qaa q t) :=
        mul_le_mul_of_nonneg_left (QbQ q t)
          (mul_nonneg (by norm_num) QaB.le)
      _ = _ := by ring
  refine ⟨(Qdk χ hχ t hσ hσ2).trans hE,?_⟩
  intro β hβ hβ1 hzero
  exact (Qdl χ hχ t hσ hσ2 hβ hβ1 hzero).trans
    (sub_le_sub_right hE _)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Filter
open scoped BigOperators Classical Topology
variable {q : ℕ} [NeZero q]
theorem QdY [Fact DiskBounds] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) :
    (∑ ρ ∈ (Qat χ hχ t).toFinset,
      ((analyticOrderAt (Qac χ t) ρ).toNat : ℝ)) ≤
        (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) *
          Real.log ((2 * q : ℝ) * Qab * (|t| + 4)) := by
  let f := Qac χ t
  have hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z := by
    intro z _
    exact (QaX χ hχ t).analyticAt z
  have hf0 : f 0 = 1 := QaY χ t
  have hfactor : ∀ ρ : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      (ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f →
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g w) := by
    intro ρ
    by_cases hρ : ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f
    · obtain ⟨g, hg, hgne, heq⟩ := Erdos970.Qa8
        (15 / 16) (7 / 8) (by norm_num) (by norm_num) (by norm_num) f hf
        (by rw [hf0]; exact one_ne_zero) ρ hρ
      exact ⟨g, hg, hgne, fun _ => heq⟩
    · exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, fun h => (hρ h).elim⟩
  let g : ℂ → ℂ → ℂ := fun ρ => Classical.choose (hfactor ρ)
  have hg : ∀ ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f,
      AnalyticAt ℂ (g ρ) ρ ∧ g ρ ρ ≠ 0 ∧
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g ρ w := by
    intro ρ hρ
    exact ⟨(Classical.choose_spec (hfactor ρ)).1,
      (Classical.choose_spec (hfactor ρ)).2.1,
      (Classical.choose_spec (hfactor ρ)).2.2 hρ⟩
  have hK : 1 ≤ Qab := by
    unfold Qab
    exact le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)
  have hB : 1 < (2 * q : ℝ) * Qab * (|t| + 4) := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hscale : 1 ≤ (2 * q : ℝ) * Qab := by nlinarith
    have hm := le_mul_of_one_le_left (show 0 ≤ |t|+4 by positivity) hscale
    linarith [abs_nonneg t]
  exact Erdos970.Qbu
    ((2 * q : ℝ) * Qab * (|t| + 4)) (15 / 16) (7 / 8) hB
    (by norm_num) (by norm_num) (by norm_num) f hf
    (by rw [hf0]; exact one_ne_zero) hf0 (Qat χ hχ t) g
    (fun z hz => Qbz χ hχ t (hz.trans (by norm_num))) hg
theorem QdX [Fact DiskBounds] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 3 / 4)
    (hn : Qac χ t z ≠ 0) {η : ℝ} (hη : 0 < η)
    (hd : ∀ ρ ∈ Qao χ t, η ≤ ‖z - ρ‖) :
    ‖deriv (Qac χ t) z / Qac χ t z‖ ≤
      (Qad +
        (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) / η) *
          Real.log ((2 * q : ℝ) * Qab * (|t| + 4)) := by
  let S := (Qat χ hχ t).toFinset
  let m : ℂ → ℕ := fun ρ => (analyticOrderAt (Qac χ t) ρ).toNat
  have hsum : ‖∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)‖ ≤ (∑ ρ ∈ S, (m ρ : ℝ)) / η := by
    calc
      _ ≤ ∑ ρ ∈ S, ‖(m ρ : ℂ) / (z - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, (m ρ : ℝ) / η := by
        apply Finset.sum_le_sum
        intro ρ hρ
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hη
          (hd ρ ((Qat χ hχ t).mem_toFinset.mp hρ))
      _ = _ := by rw [Finset.sum_div]
  have hcount := div_le_div_of_nonneg_right (QdY χ hχ t) hη.le
  have herr := Qa9 χ hχ t hz hn
  have htri := norm_add_le
    (deriv (Qac χ t) z / Qac χ t z -
      ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))
    (∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))
  rw [sub_add_cancel] at htri
  calc
    _ ≤ Qad *
        Real.log ((2 * q : ℝ) * Qab * (|t| + 4)) +
          ((1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) *
            Real.log ((2 * q : ℝ) * Qab * (|t| + 4))) / η := by
      exact htri.trans (add_le_add herr (hsum.trans hcount))
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Filter
open scoped BigOperators Classical Topology
noncomputable def mrtDiskZeros (f : ℂ → ℂ) : Set ℂ :=
  Erdos970.zerosetKfR (7 / 8) (by norm_num) f
lemma Qav (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) : (mrtDiskZeros f).Finite := by
  apply Erdos970.Qbt (7 / 8) (by norm_num) (by norm_num) f hf
  exact ⟨0, by simp, by rw [h0]; exact one_ne_zero⟩
private lemma QbZ (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) :
    ∃ g : ℂ → ℂ → ℂ, ∀ ρ ∈ mrtDiskZeros f,
      AnalyticAt ℂ (g ρ) ρ ∧ g ρ ρ ≠ 0 ∧
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g ρ w := by
  have hfactor : ∀ ρ : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      (ρ ∈ mrtDiskZeros f →
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g w) := by
    intro ρ
    by_cases hρ : ρ ∈ mrtDiskZeros f
    · obtain ⟨g, hg, hgne, heq⟩ := Erdos970.Qa8
        (15 / 16) (7 / 8) (by norm_num) (by norm_num) (by norm_num) f hf
        (by rw [h0]; exact one_ne_zero) ρ hρ
      exact ⟨g, hg, hgne, fun _ => heq⟩
    · exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, fun h => (hρ h).elim⟩
  exact ⟨fun ρ => Classical.choose (hfactor ρ), fun ρ hρ =>
    ⟨(Classical.choose_spec (hfactor ρ)).1,
      (Classical.choose_spec (hfactor ρ)).2.1,
      (Classical.choose_spec (hfactor ρ)).2.2 hρ⟩⟩
theorem Qbf [Fact DiskBounds] (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16), ‖f z‖ ≤ Real.exp B)
    {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) (hn : f z ≠ 0) :
    ‖deriv f z / f z -
      ∑ ρ ∈ (Qav f hf h0).toFinset,
        (analyticOrderAt f ρ).toNat / (z - ρ)‖ ≤
      Qad * B := by
  obtain ⟨g, hg⟩ := QbZ f hf h0
  have hz' : z ∈ Metric.closedBall (0 : ℂ) (3 / 4 : ℝ) \
      Erdos970.zerosetKfR (7 / 8) (by norm_num) f :=
    ⟨by simpa using hz, fun h => hn h.2⟩
  have h := Erdos970.final_ineq1 (Real.exp B) (Real.one_lt_exp_iff.mpr hB)
    (3 / 4) (4 / 5) (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    f hf h0 (Qav f hf h0) hg hbound z hz'
  simpa only [mrtDiskZeros, Real.log_exp, Qad] using h
theorem Qen [Fact DiskBounds] (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16), ‖f z‖ ≤ Real.exp B) :
    (∑ ρ ∈ (Qav f hf h0).toFinset,
      ((analyticOrderAt f ρ).toNat : ℝ)) ≤
      (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) * B := by
  obtain ⟨g, hg⟩ := QbZ f hf h0
  have h := Erdos970.Qbu (Real.exp B) (15 / 16) (7 / 8)
    (Real.one_lt_exp_iff.mpr hB) (by norm_num) (by norm_num) (by norm_num) f hf
    (by rw [h0]; exact one_ne_zero) h0 (Qav f hf h0) g (fun z hz => hbound z (by simpa using hz)) hg
  simpa only [mrtDiskZeros, Real.log_exp] using h
theorem Qem [Fact DiskBounds] (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16), ‖f z‖ ≤ Real.exp B)
    {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) (hn : f z ≠ 0)
    {η : ℝ} (hη : 0 < η)
    (hd : ∀ ρ ∈ mrtDiskZeros f, η ≤ ‖z - ρ‖) :
    ‖deriv f z / f z‖ ≤
      (Qad +
        (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) / η) * B := by
  let S := (Qav f hf h0).toFinset
  let m : ℂ → ℕ := fun ρ => (analyticOrderAt f ρ).toNat
  have hs : ‖∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)‖ ≤ (∑ ρ ∈ S, (m ρ : ℝ)) / η := by
    calc
      _ ≤ ∑ ρ ∈ S, ‖(m ρ : ℂ) / (z - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, (m ρ : ℝ) / η := by
        apply Finset.sum_le_sum
        intro ρ hρ
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hη
          (hd ρ ((Qav f hf h0).mem_toFinset.mp hρ))
      _ = _ := by rw [Finset.sum_div]
  have hc := div_le_div_of_nonneg_right (Qen f hf h0 hB hbound) hη.le
  have he := Qbf f hf h0 hB hbound hz hn
  have ht := norm_add_le
    (deriv f z / f z - ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))
    (∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))
  rw [sub_add_cancel] at ht
  calc
    _ ≤ Qad * B +
        ((1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) * B) / η :=
      ht.trans (add_le_add he (hs.trans hc))
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Filter
open scoped BigOperators Classical Topology
variable {q : ℕ} [NeZero q]
noncomputable def mrtMovingPoint (r t : ℝ) (z : ℂ) : ℂ :=
  ((1 + 2 * r : ℝ) : ℂ) + Complex.I * (t : ℂ) + ((3 * r : ℝ) : ℂ) * z
noncomputable def Qae (χ : DirichletCharacter ℂ q) (r t : ℝ)
    (z : ℂ) : ℂ :=
  DirichletCharacter.LFunction χ (mrtMovingPoint r t z) /
    DirichletCharacter.LFunction χ (mrtMovingPoint r t 0)
lemma Qbi {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : mrtMovingPoint r t z ≠ 1 := by
  intro he
  have him := congrArg Complex.im he
  have him' : t + 3 * r * z.im = 0 := by
    simpa [mrtMovingPoint, Complex.mul_im] using him
  have hzi := (Complex.abs_im_le_norm z).trans hz
  have heq : t = -(3 * r * z.im) := by linarith
  rw [heq, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 3 * r)] at ht
  nlinarith
lemma QaL (χ : DirichletCharacter ℂ q)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    DirichletCharacter.LFunction χ (mrtMovingPoint r t 0) ≠ 0 := by
  apply χ.LFunction_ne_zero_of_one_le_re
  · right
    intro h
    have hh := congrArg Complex.re h
    simp [mrtMovingPoint] at hh
    linarith
  · simp [mrtMovingPoint]
    linarith
lemma QaS (χ : DirichletCharacter ℂ q)
    {r : ℝ} (hr : 0 < r) (t : ℝ) : Qae χ r t 0 = 1 :=
  div_self (QaL χ hr t)
lemma QaR (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ (Qae χ r t) z := by
  intro z hz
  have hn := Qbi hr ht (by simpa using hz)
  have hd : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) := by
    intro w hw
    exact (χ.differentiableAt_LFunction w (Or.inl hw)).differentiableWithinAt
  have ha := hd.analyticAt (isOpen_compl_singleton.mem_nhds hn)
  have hp : AnalyticAt ℂ (mrtMovingPoint r t) z := by
    apply Differentiable.analyticAt
    unfold mrtMovingPoint
    fun_prop
  exact (ha.comp hp).div_const
lemma Qb2 (χ : DirichletCharacter ℂ q)
    {r t A V B : ℝ}
    (hA : 0 ≤ A)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖DirichletCharacter.LFunction χ (mrtMovingPoint r t z)‖ ≤ A)
    (hi : ‖(DirichletCharacter.LFunction χ (mrtMovingPoint r t 0))⁻¹‖ ≤ V)
    (hB : A * V ≤ Real.exp B) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖Qae χ r t z‖ ≤ Real.exp B := by
  intro z hz
  unfold Qae
  rw [div_eq_mul_inv, norm_mul]
  exact (mul_le_mul (hg z hz) hi (norm_nonneg _) hA).trans hB
lemma QeG (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    deriv (Qae χ r t) z =
      (deriv (DirichletCharacter.LFunction χ) (mrtMovingPoint r t z) *
        ((3 * r : ℝ) : ℂ)) /
        DirichletCharacter.LFunction χ (mrtMovingPoint r t 0) := by
  have hp : HasDerivAt (mrtMovingPoint r t) ((3 * r : ℝ) : ℂ) z := by
    exact (hasDerivAt_const_mul ((3 * r : ℝ) : ℂ)).const_add
      (((1 + 2 * r : ℝ) : ℂ) + Complex.I * (t : ℂ))
  have hn := Qbi hr ht hz
  exact (((χ.differentiableAt_LFunction _ (Or.inl hn)).hasDerivAt.comp z hp).div_const
    (DirichletCharacter.LFunction χ (mrtMovingPoint r t 0))).deriv
lemma Qbh (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|)
    {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t z) ≠ 0) :
    deriv (Qae χ r t) z / Qae χ r t z =
      ((3 * r : ℝ) : ℂ) *
        (deriv (DirichletCharacter.LFunction χ) (mrtMovingPoint r t z) /
          DirichletCharacter.LFunction χ (mrtMovingPoint r t z)) := by
  rw [QeG χ hr ht hz]
  unfold Qae
  field_simp [hn, QaL χ hr t]
theorem QeK [Fact DiskBounds] (χ : DirichletCharacter ℂ q)
    {r t B η : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hB : 0 < B)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖Qae χ r t z‖ ≤ Real.exp B)
    {z : ℂ} (hz : ‖z‖ ≤ 3 / 4)
    (hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t z) ≠ 0)
    (hη : 0 < η)
    (hd : ∀ ρ ∈ mrtDiskZeros (Qae χ r t), η ≤ ‖z - ρ‖) :
    ‖deriv (DirichletCharacter.LFunction χ) (mrtMovingPoint r t z) /
      DirichletCharacter.LFunction χ (mrtMovingPoint r t z)‖ ≤
      ((Qad +
        (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) / η) * B) / (3 * r) := by
  have hf := QaR χ hr ht
  have h0 := QaS χ hr t
  have hfn : Qae χ r t z ≠ 0 :=
    div_ne_zero hn (QaL χ hr t)
  have hh := Qem _ hf h0 hB hg hz hfn hη hd
  rw [Qbh χ hr ht (hz.trans (by norm_num)) hn, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 3 * r)] at hh
  exact (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr (by nlinarith only [hh])
end TPC
end OAI
namespace OAI
namespace TPC
open Complex ArithmeticFunction Filter
open scoped BigOperators Classical Topology ArithmeticFunction.Moebius
variable {q : ℕ} [NeZero q]
lemma QdP (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤
      ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := by
  have hm := χ.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hb : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) := by
    have hh := (LSeriesSummable_one_iff.mpr
      (show 1 < (s.re : ℂ).re by simpa using hs)).norm
    convert! hh using 1
    funext n
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · simp [hn, Real.zero_rpow (show s.re ≠ 0 by linarith)]
    · simp [hn]
  have heq := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hne := χ.LSeries_ne_zero_of_one_lt_re hs
  have hi : (LSeries (fun n => χ (n : ZMod q)) s)⁻¹ =
      LSeries (fun n => χ (n : ZMod q) * ((μ n : ℤ) : ℂ)) s := by
    apply mul_left_cancel₀ hne
    simpa only [mul_inv_cancel₀ hne, Pi.mul_def] using heq.symm
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs, hi]
  calc
    _ ≤ ∑' n : ℕ, ‖LSeries.term
        (fun n => χ (n : ZMod q) * ((μ n : ℤ) : ℂ)) s n‖ :=
      norm_tsum_le_tsum_norm hm.norm
    _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := by
      apply Summable.tsum_le_tsum (fun n => ?_) hm.norm hb
      rw [LSeries.norm_term_eq]
      split_ifs with hn
      · exact div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      · exact div_le_div_of_nonneg_right (QbE χ n)
          (Real.rpow_nonneg n.cast_nonneg _)
theorem QeH : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
    ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ (q : ℕ) [NeZero q],
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        ‖(DirichletCharacter.LFunction χ (mrtMovingPoint r t 0))⁻¹‖ ≤ 1 / r := by
  have he := tendsto_sub_mul_tsum_nat_rpow.eventually
    (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  obtain ⟨ε, hε, hlocal⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨min (ε / 4) (1 / 4), lt_min (by positivity) (by norm_num), min_le_right _ _, ?_⟩
  intro r hr hrr q _ χ t
  have hrε : r ≤ ε / 4 := hrr.trans (min_le_left _ _)
  have hnear : (1 + 2 * r : ℝ) ∈ Metric.ball 1 ε := by
    rw [Metric.mem_ball, Real.dist_eq, show 1 + 2 * r - 1 = 2 * r by ring,
      abs_of_pos (by positivity : 0 < 2 * r)]
    linarith
  have hright : 1 + 2 * r ∈ Set.Ioi (1 : ℝ) := by simp; linarith
  have ht := hlocal ⟨hnear, hright⟩
  have hs : 1 < (mrtMovingPoint r t 0).re := by simp [mrtMovingPoint]; linarith
  have hb := QdP χ hs
  have hre : (mrtMovingPoint r t 0).re = 1 + 2 * r := by simp [mrtMovingPoint]
  rw [hre] at hb
  apply hb.trans
  apply (le_div_iff₀ hr).mpr
  change (1 + 2 * r - 1) * (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + 2 * r)) < 2 at ht
  have ht' : 2 * r * (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + 2 * r)) < 2 := by
    simpa only [show 1 + 2 * r - 1 = 2 * r by ring] using ht
  nlinarith only [ht']
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset HurwitzZeta
open scoped Classical
noncomputable def mrtVKLog (t : ℝ) : ℝ := Real.log (|t| + 3)
noncomputable def mrtVKRadius (t : ℝ) : ℝ := (mrtVKLog t) ^ (-(2 / 3 : ℝ))
noncomputable def QaF (a : ℝ) (s : ℂ) : ℂ :=
  if a = 0 then 0 else (a : ℂ) ^ (-s)
def Qal : Prop :=
  ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ t : ℝ, T ≤ |t| →
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ s : ℂ,
      1 - mrtVKRadius t ≤ s.re → s.re ≤ 1 + 5 * mrtVKRadius t →
      |s.im - t| ≤ 3 * mrtVKRadius t →
        ‖hurwitzZeta (a : UnitAddCircle) s - QaF a s‖ ≤ (mrtVKLog t) ^ C
lemma Qes {q : ℕ} [NeZero q] (j : ZMod q)
    {s : ℂ} (hs : s.re ≤ 2) :
    ‖QaF ((j.val : ℝ) / q) s‖ ≤ (q : ℝ) ^ 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have ha : (j.val : ℝ) / q ≤ 1 := by
    exact (div_le_one hq).mpr (by exact_mod_cast (ZMod.val_lt j).le)
  by_cases hj : j.val = 0
  · simp [QaF, hj]
  have hjp : (0 : ℝ) < j.val := by exact_mod_cast Nat.pos_of_ne_zero hj
  have ha0 : 0 < (j.val : ℝ) / q := div_pos hjp hq
  have hlo : 1 / (q : ℝ) ≤ (j.val : ℝ) / q :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj) hq.le
  rw [QaF, if_neg ha0.ne', Complex.norm_cpow_eq_rpow_re_of_pos ha0,
    Complex.neg_re]
  calc
    _ ≤ ((j.val : ℝ) / q) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ha0 ha (by linarith)
    _ ≤ (1 / (q : ℝ)) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by norm_num)
    _ = (q : ℝ) ^ 2 := by norm_num [Real.rpow_neg (by positivity : 0 ≤ 1 / (q : ℝ)),
      Real.rpow_two, one_div]
theorem QdZ {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} {A : ℝ}
    (hσ : 0 ≤ s.re) (hσ2 : s.re ≤ 2)
    (hh : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      ‖hurwitzZeta (a : UnitAddCircle) s - QaF a s‖ ≤ A) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (q : ℝ) * ((q : ℝ) ^ 2 + A) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hb (j : ZMod q) :
      ‖hurwitzZeta (ZMod.toAddCircle j) s‖ ≤ (q : ℝ) ^ 2 + A := by
    have ha : (j.val : ℝ) / q ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < q)).mpr
        (by exact_mod_cast (ZMod.val_lt j).le)⟩
    have he := norm_add_le
      (hurwitzZeta (((j.val : ℝ) / (q : ℝ)) : UnitAddCircle) s -
        QaF ((j.val : ℝ) / q) s)
      (QaF ((j.val : ℝ) / q) s)
    rw [sub_add_cancel] at he
    rw [ZMod.toAddCircle_apply]
    exact he.trans (by linarith [hh _ ha, Qes j hσ2])
  have hpow : ‖(q : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos
      (by positivity : (0 : ℝ) < q), Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hq (by linarith)
  unfold DirichletCharacter.LFunction ZMod.LFunction
  rw [norm_mul]
  calc
    _ ≤ 1 * ‖∑ j : ZMod q, χ j * hurwitzZeta (ZMod.toAddCircle j) s‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ ∑ j : ZMod q, ‖χ j * hurwitzZeta (ZMod.toAddCircle j) s‖ := by
      simpa only [one_mul] using norm_sum_le (Finset.univ) _
    _ ≤ ∑ _j : ZMod q, ((q : ℝ) ^ 2 + A) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      calc
        _ ≤ 1 * ((q : ℝ) ^ 2 + A) := mul_le_mul (χ.norm_le_one _) (hb j)
          (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    _ = (q : ℝ) * ((q : ℝ) ^ 2 + A) := by simp [mul_add]
lemma Qb3 {r t : ℝ} (hr : 0 ≤ r)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - r ≤ (mrtMovingPoint r t z).re ∧
      (mrtMovingPoint r t z).re ≤ 1 + 5 * r ∧
      |(mrtMovingPoint r t z).im - t| ≤ 3 * r := by
  have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have him := (Complex.abs_im_le_norm z).trans hz
  simp only [mrtMovingPoint, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero,
    Complex.add_im, Complex.mul_im, zero_add]
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [add_sub_cancel_left, add_zero, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * r)]
  nlinarith
end TPC
end OAI
namespace Erdos970
open _root_.Complex BigOperators Nat Classical Real Topology Filter
open _root_.Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}
abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s
theorem Qbp [CompleteSpace E]
    {s : Set ℂ} {c : ℂ} (hc : s ∈ nhds c)
    (hd : HolomorphicOn f (s \ {c}))
    (hb : BddAbove (norm ∘ f '' (s \ {c}))) :
    ∃ (g : ℂ → E),
      HolomorphicOn g s ∧ Set.EqOn f g (s \ {c}) :=
  ⟨Function.update f c (limUnder (𝓝[{c}ᶜ] c) f),
    differentiableOn_update_limUnder_of_bddAbove hc hd hb,
    fun z hz ↦ if h : z = c then (hz.2 h).elim
      else by simp [h]⟩
lemma Qbn {f : ℂ → ℂ} {p : ℂ}
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p, BddAbove (norm ∘ f '' (U \ {p})) := by
  simp only [isBigO_iff, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary, mul_one] at f_near_p
  obtain ⟨c, hc⟩ := f_near_p
  dsimp [Filter.Eventually, nhdsWithin] at hc
  rw [mem_inf_principal'] at hc
  obtain ⟨U, hU, ⟨U_is_open, p_in_U⟩⟩ := mem_nhds_iff.mp hc
  use U
  constructor
  · exact IsOpen.mem_nhds U_is_open p_in_U
  · refine bddAbove_def.mpr ?_
    use c
    intro y hy
    simp only [Function.comp_apply, mem_image, Set.mem_sdiff, mem_singleton_iff] at hy
    obtain ⟨x, ⟨x_in_U, x_not_p⟩, fxy⟩ := hy
    rw [← fxy]
    simpa [x_not_p] using hU x_in_U
end Erdos970
namespace Erdos970
open _root_.Complex Topology Filter Interval _root_.Set Asymptotics
theorem Qcr {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (hU : U ∈ 𝓝 p)
    (hf : HolomorphicOn f (U \ {p}))
    {A : ℂ}
    (h_limit : Tendsto (fun s ↦ (s - p) * f s) (𝓝[≠] p) (𝓝 A)) :
    ∃ V ∈ 𝓝 p,
    BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (V \ {p})) := by
  have h_event : ∀ᶠ s in 𝓝[≠] p, ‖(s - p) * f s - A‖ < 1 := by
    simp_rw [← dist_eq_norm_sub]
    exact h_limit.eventually (Metric.ball_mem_nhds _ (by norm_num))
  have h_event_nhds :
      ∀ᶠ s in 𝓝 p, s ≠ p → ‖(s - p) * f s - A‖ < 1 := by
    exact (eventually_nhdsWithin_iff).1 h_event
  rcases (eventually_nhds_iff.1 h_event_nhds) with ⟨V₀, hV₀_mem, hV₀_prop⟩
  have h_bound :
      ∀ s, s ∈ V₀ \ {p} → ‖(s - p) * f s‖ ≤ ‖A‖ + 1 := by
    intro s hs
    rcases hs with ⟨hV₀, hsne⟩
    calc ‖(s - p) * f s‖ = ‖((s - p) * f s - A) + A‖ := by
          ring_nf
        _ ≤ ‖(s - p) * f s - A‖ + ‖A‖ := norm_add_le ((s - p) * f s - A) A
        _ ≤ 1 + ‖A‖ := add_le_add_left (le_of_lt (hV₀_mem s hV₀ hsne)) ‖A‖
        _ = ‖A‖ + 1 := add_comm 1 ‖A‖
  have h_bdd :
      BddAbove (norm ∘ (fun s ↦ (s - p) * f s) '' (V₀ \ {p})) := by
    refine ⟨‖A‖ + 1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact h_bound s hs
  set W : Set ℂ := V₀ ∩ U with hW_def
  have hW_mem : (W : Set ℂ) ∈ 𝓝 p := inter_mem (IsOpen.mem_nhds hV₀_prop.1 hV₀_prop.2) hU
  have h_subset_V₀ : (W \ {p}) ⊆ (V₀ \ {p}) := by
    intro z hz; exact ⟨hz.1.1, hz.2⟩
  have h_prod_holo : HolomorphicOn (fun z ↦ (z - p) * f z) (W \ {p}) := by
    have h_id : HolomorphicOn (fun z : ℂ ↦ z - p) (W \ {p}) :=
      Differentiable.differentiableOn (Differentiable.sub_const differentiable_fun_id p)
    have hfW : HolomorphicOn f (W \ {p}) := by
      apply hf.mono
      exact Set.sdiff_subset_sdiff_left inter_subset_right
    simpa using! h_id.mul hfW
  have h_bdd_W : BddAbove (norm ∘ (fun s ↦ (s - p) * f s) '' (W \ {p})) :=
    h_bdd.mono (image_mono h_subset_V₀)
  obtain ⟨g, hg_holo, hg_eq⟩ :=
    Qbp hW_mem h_prod_holo h_bdd_W
  have h_event_eq :
      (fun z ↦ g z) =ᶠ[𝓝[≠] p] fun z ↦ (z - p) * f z := by
    have hW_diff_mem : (W \ {p} : Set ℂ) ∈ 𝓝[≠] p :=
      sdiff_mem_nhdsWithin_compl hW_mem {p}
    exact (hg_eq.eventuallyEq_of_mem hW_diff_mem).symm
  have h_tendsto_gA : Tendsto g (𝓝[≠] p) (𝓝 A) :=
      h_limit.congr' (id (EventuallyEq.symm h_event_eq))
  have hpW : p ∈ W := by
    exact mem_of_mem_nhds hW_mem
  have h_cont_g : ContinuousAt g p := by
    apply (hg_holo.continuousOn.continuousWithinAt hpW).continuousAt hW_mem
  have h_tendsto_gp : Tendsto g (𝓝[≠] p) (𝓝 (g p)) :=
    h_cont_g.tendsto.mono_left inf_le_left
  have g_p_eq : g p = A :=
    tendsto_nhds_unique' (NormedField.nhdsNE_neBot p) h_tendsto_gp h_tendsto_gA
  let q : ℂ → ℂ := fun z ↦ (g z - A) / (z - p)
  have h_deriv : HasDerivAt g (deriv g p) p := by
    exact DifferentiableOn.hasDerivAt hg_holo hW_mem
  have h_q_limit : Tendsto q (𝓝[≠] p) (𝓝 (deriv g p)) := by
    rw [hasDerivAt_iff_tendsto_slope] at h_deriv
    unfold slope at h_deriv
    simp only [vsub_eq_sub, smul_eq_mul, inv_mul_eq_div, g_p_eq] at h_deriv
    exact h_deriv
  have h_event_q : ∀ᶠ z in 𝓝[≠] p, ‖q z - deriv g p‖ < 1 := by
    simp_rw [← dist_eq_norm_sub]
    exact h_q_limit.eventually (Metric.ball_mem_nhds _ (by norm_num))
  have h_event_q_nhds : ∀ᶠ z in 𝓝 p, z ≠ p → ‖q z - deriv g p‖ < 1 := by
    simpa using (eventually_nhdsWithin_iff).1 h_event_q
  rcases (eventually_nhds_iff.1 h_event_q_nhds) with
    ⟨V₁, hV₁_mem, hV₁_prop⟩
  have h_q_bound :
      ∀ z, z ∈ V₁ \ {p} → ‖q z‖ ≤ ‖deriv g p‖ + 1 := by
    intro z hz
    rcases hz with ⟨hV₁, hz_ne⟩
    calc ‖q z‖ = ‖(q z - deriv g p) + (deriv g p)‖ := by
          ring_nf
        _ ≤ ‖q z - deriv g p‖ + ‖deriv g p‖ := norm_add_le (q z - deriv g p) (deriv g p)
        _ ≤ 1 + ‖deriv g p‖  := add_le_add_left (le_of_lt (hV₁_mem z hV₁ hz_ne)) ‖deriv g p‖
        _ = ‖deriv g p‖ + 1 := add_comm 1 ‖deriv g p‖
  have h_eq_diff :
      EqOn (fun z ↦ f z - A * (z - p)⁻¹) q (W \ {p}) := by
    intro z hz
    simp only
    have hz_ne : (z - p) ≠ 0 := sub_ne_zero.mpr hz.2
    have hgz : g z = (z - p) * f z := by
      exact id (EqOn.symm hg_eq) hz
    simp only [hgz, q]
    field_simp
  apply Qbn
  rw [isBigO_iff]
  use ‖deriv g p‖ + 1
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [IsOpen.mem_nhds hV₁_prop.1 hV₁_prop.2, hW_mem] with z hV₁ hW z_ne_p
  specialize h_eq_diff ⟨ hW, z_ne_p⟩
  simp only [Pi.sub_apply, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary,
    mul_one] at h_eq_diff ⊢
  rw [h_eq_diff]
  exact h_q_bound _ ⟨hV₁, z_ne_p⟩
theorem Qfs :
    ∃ U ∈ 𝓝 1, BddAbove (norm ∘ (riemannZeta - (fun s ↦ (s - 1)⁻¹)) '' (U \ {1})) := by
  have zeta_holc : HolomorphicOn riemannZeta (univ \ {1}) := by
    intro y hy
    exact DifferentiableAt.differentiableWithinAt <| differentiableAt_riemannZeta hy.2
  convert! Qcr univ_mem zeta_holc riemannZeta_residue_one using 6
  simp
theorem Qcv (f g : ℂ → ℂ) (U : Set ℂ) (p : ℂ)
    (hU_open : IsOpen U)
    (h_eq : EqOn f g (U \ {p})) :
    EqOn (deriv f) (deriv g) (U \ {p}) := by
  intro x hx
  apply EventuallyEq.deriv_eq
  filter_upwards [IsOpen.mem_nhds (hU_open.sdiff isClosed_singleton) hx] with t ht using h_eq ht
theorem Qct
    (f : ℂ → ℂ) {U : Set ℂ} {p : ℂ} (hU : IsOpen U) (hp : p ∈ U) (hf : HolomorphicOn f U) :
    (deriv f) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  have U_in_filter : U ∈ 𝓝 p := by
    exact IsOpen.mem_nhds hU hp
  have T := (analyticOn_iff_differentiableOn hU).mpr hf
  have T2 : ContDiffOn ℂ 1 f U :=
      DifferentiableOn.contDiffOn hf hU
  have T3 : ContinuousOn (fun x ↦ ((deriv f) x)) U := by
    apply T2.continuousOn_deriv_of_isOpen hU (by simp)
  have T4 := T3.continuousAt U_in_filter
  have T5 : (deriv f) =O[𝓝 p] (1 : ℂ → ℂ) :=
    T4.norm.isBoundedUnder_le.isBigO_one ℂ
  exact Asymptotics.IsBigO.mono T5 inf_le_left
theorem Qcx {g : ℂ → ℂ} (A p x : ℂ) (hg : DifferentiableAt ℂ g x) :
    deriv ((fun _ ↦ A) + g * fun s ↦ s - p) x = deriv g x * (x - p) + g x := by
  rw [deriv_add (by fun_prop) (by fun_prop), deriv_const, deriv_mul hg (by fun_prop)]
  simp
lemma deriv_inv_sub {x p : ℂ} (hp : x ≠ p) :
  deriv (fun z => (z - p)⁻¹) x =  -((x - p) ^ 2)⁻¹ := by
  rw [deriv_fun_inv'' (by fun_prop) (by grind)]
  simp
  field
theorem Qcw (f : ℂ → ℂ) (A x p : ℂ)
    (hf : DifferentiableAt ℂ f x) (hp : x ≠ p) :
    deriv (f  - (fun z ↦ A * (z - p)⁻¹)) x = deriv f x + A * ((x - p) ^ 2)⁻¹ := by
  have h1 : DifferentiableAt ℂ (fun z => (z - p)⁻¹) x := by
    fun_prop (disch := grind)
  rw [deriv_sub hf (h1.const_mul A), deriv_const_mul A h1, deriv_inv_sub hp]
  ring
theorem Qfn {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    ∃ V ∈ 𝓝 p, IsOpen V ∧ ∀ s ∈ V \ {p}, f s ≠ 0 := by
  have h_decomp : ∀ s, f s = (f s - A * (s - p)⁻¹) + A * (s - p)⁻¹ := by
    intro s
    ring
  obtain ⟨M, hM⟩ := f_near_p
  have A_norm_pos : 0 < ‖A‖ := norm_pos_iff.mpr A_ne_zero
  let δ := ‖A‖ / (‖M‖ + 1)
  have δ_pos : 0 < δ := by
    refine div_pos A_norm_pos (add_pos_of_nonneg_of_pos (norm_nonneg M) one_pos)
  obtain ⟨V, hV_open, hV_mem, hV_sub⟩ : ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∩ Metric.ball p δ := by
    obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := mem_nhds_iff.mp U_in_nhds
    let V := W ∩ Metric.ball p δ
    have VNp : V ∈ 𝓝 p := (𝓝 p).inter_mem (IsOpen.mem_nhds hW_open hW_mem)
      (Metric.ball_mem_nhds p δ_pos)
    exact ⟨V, IsOpen.inter hW_open Metric.isOpen_ball, mem_of_mem_nhds VNp,
      inter_subset_inter_left _ hW_sub⟩
  use V, mem_nhds_iff.mpr ⟨V, subset_refl V, hV_open, hV_mem⟩, hV_open
  intro s hs
  have hs_in_U : s ∈ U := hV_sub hs.1 |>.1
  have hs_near_p : dist s p < δ := hV_sub hs.1 |>.2
  have hs_ne_p : s ≠ p := hs.2
  rw [h_decomp s]
  have bound_first : ‖f s - A * (s - p)⁻¹‖ ≤ M := by
    apply hM
    exact ⟨s, ⟨hs_in_U, hs_ne_p⟩, rfl⟩
  have large_second : ‖M‖ + 1 < ‖A * (s - p)⁻¹‖ := by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv]
    rw [lt_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs_ne_p))]
    rw [mul_comm, ← lt_div_iff₀ (add_pos_of_nonneg_of_pos (norm_nonneg M) one_pos)]
    rw [dist_eq_norm_sub] at hs_near_p
    exact hs_near_p
  by_contra h_zero
  rw [add_eq_zero_iff_eq_neg] at h_zero
  rw [h_zero, norm_neg] at bound_first
  have : ‖M‖ + 1 < ‖M‖ := (lt_of_lt_of_le (lt_of_lt_of_le large_second bound_first)
    (Real.le_norm_self M))
  norm_num at this
theorem QcZ {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (U_is_open : IsOpen U)
    (non_zero : ∀ x ∈ U \ {p}, f x ≠ 0)
    (holc : HolomorphicOn f (U \ {p}))
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    (deriv f * f⁻¹ + (fun s ↦ (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  have simpleHolo : HolomorphicOn (fun s ↦ A / (s - p)) (U \ {p}) := by
    apply DifferentiableOn.mono (t := {p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      · exact fun x hx => by rw [sub_ne_zero]; exact hx
    · rintro s ⟨_, hs⟩ ; exact hs
  have f_minus_pole_is_holomorphic : HolomorphicOn (f - (fun s ↦ A * (s - p)⁻¹)) (U \ {p}) := by
    exact (DifferentiableOn.sub_iff_right holc).mpr simpleHolo
  let ⟨g, ⟨g_is_holomorphic, g_is_f_minus_pole⟩⟩ := Qbp
    U_in_nhds f_minus_pole_is_holomorphic f_near_p
  let h := (fun _ ↦ A) + g * (fun (s : ℂ) ↦ (s - p))
  have linear_is_holomorphic : HolomorphicOn (fun (s : ℂ ) ↦ (s - p)) U := by
    exact DifferentiableOn.sub_const differentiableOn_id p
  have h_is_holomorphic : HolomorphicOn h U := by
    have T := DifferentiableOn.mul g_is_holomorphic linear_is_holomorphic
    exact DifferentiableOn.const_add A T
  have h_continuous : ContinuousOn h U :=
    by exact DifferentiableOn.continuousOn h_is_holomorphic
  have deriv_h_identity : ∀x ∈ (U \ {p}), (deriv h) x = f x + (deriv f x) * (x - p) := by
    intro x x_in_u_not_p
    have x_in_u : x ∈ U := by exact Set.mem_of_mem_sdiff x_in_u_not_p
    have x_not_p : x ≠ p := by
      exact ((Set.mem_sdiff x).mp x_in_u_not_p).2
    have weird : U ∈ 𝓝 x := by
      exact IsOpen.mem_nhds (U_is_open) (x_in_u)
    rw [Qcx, ← g_is_f_minus_pole x_in_u_not_p,
      ← Qcv _ _ U p U_is_open g_is_f_minus_pole x_in_u_not_p,
      Qcw]
    · simp only [Pi.sub_apply]
      have := sub_ne_zero_of_ne x_not_p
      field_simp
      ring
    · apply holc.differentiableAt
      exact Filter.inter_mem weird <| compl_singleton_mem_nhds x_not_p
    · exact x_not_p
    · exact g_is_holomorphic.differentiableAt weird
  have h_identity : ∀x ∈ (U \ {p}), h x = (f x) * (x - p)  := by
    intro x x_in_u_not_p
    have hyp_x_not_p : x ≠ p := by
      exact ((Set.mem_sdiff x).mp x_in_u_not_p).2
    simp only [h, Pi.add_apply, Pi.mul_apply]
    rw [← g_is_f_minus_pole x_in_u_not_p]
    simp only [Pi.sub_apply]
    field [sub_ne_zero.mpr hyp_x_not_p]
  have log_deriv_f_plus_pole_equal_log_deriv_h :
      EqOn (deriv f * f⁻¹ + fun s ↦ (s - p)⁻¹) ((deriv h) * h⁻¹) (U \ {p}) := by
    simp only [Set.mem_sdiff, mem_singleton_iff, ne_eq, and_imp, Function.comp_apply, Pi.sub_apply,
      DifferentiableOn.sub_iff_right, differentiableOn_const, DifferentiableOn.fun_sub_iff_left,
      holc] at *
    intro x hyp_x
    have x_not_p : x ≠ p := by
      exact ((Set.mem_sdiff x).mp hyp_x).2
    have x_in_u : x ∈ U := by exact Set.mem_of_mem_sdiff hyp_x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply]
    rw [deriv_h_identity _ x_in_u x_not_p, h_identity _ x_in_u x_not_p]
    field [sub_ne_zero.mpr x_not_p, non_zero x (x_in_u) x_not_p]
  have h_inv_bounded :
      h⁻¹ =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
    have : ContinuousAt h⁻¹ p := by
      apply ContinuousOn.continuousAt h_continuous U_in_nhds |>.inv₀
      simp [h, A_ne_zero]
    exact Asymptotics.IsBigO.mono (this.norm.isBoundedUnder_le.isBigO_one ℂ) inf_le_left
  have h_deriv_bounded :
        (deriv h) =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
          Qct h U_is_open
            (by exact mem_of_mem_nhds U_in_nhds) h_is_holomorphic
  have h_log_deriv_bounded :
    ((deriv h) * h⁻¹) =O[𝓝[≠] p] (1 : ℂ → ℂ)  := by
      have T := Asymptotics.IsBigO.mul h_deriv_bounded h_inv_bounded
      exact IsBigO.of_const_mul_right T
  have u_not_p_in_filter : U \ {p} ∈ 𝓝[≠] p := by
    exact sdiff_mem_nhdsWithin_compl U_in_nhds {p}
  have T := Set.EqOn.eventuallyEq_of_mem log_deriv_f_plus_pole_equal_log_deriv_h u_not_p_in_filter
  exact EventuallyEq.trans_isBigO T h_log_deriv_bounded
theorem logDerivResidue {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (non_zero : ∀ x ∈ U \ {p}, f x ≠ 0)
    (holc : HolomorphicOn f (U \ {p}))
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    (deriv f * f⁻¹ + (fun s ↦ (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
    by
      let ⟨U', ⟨a,b,c⟩⟩ := mem_nhds_iff.mp U_in_nhds
      have W : (U' \ {p}) ⊆ U' := by
        exact Set.sdiff_subset
      have T : (U' \ {p}) ⊆ (U \ {p}) := by
        exact Set.sdiff_subset_sdiff a (subset_refl _)
      refine QcZ b ?_ ?_ (IsOpen.mem_nhds b c) A_ne_zero ?_
      · intro x hyp_x
        exact non_zero x <| T hyp_x
      · exact DifferentiableOn.mono holc T
      · exact (f_near_p.mono (image_mono (Set.sdiff_subset_sdiff a (subset_refl _))))
lemma Qcp {f : ℂ → ℂ} {p : ℂ}
    {U : Set ℂ} (hU : U ∈ 𝓝 p) (bdd : BddAbove (norm ∘ f '' (U \ {p}))) :
    f =O[𝓝[≠] p] (1 : ℂ → ℂ)  := by
  dsimp [BddAbove, upperBounds] at bdd
  rcases bdd with ⟨C, hC⟩
  have h : ∀ x ∈ U \ {p}, ‖f x‖ ≤ C := by
    intro x hx
    have fx_is_norm : ‖f x‖ ∈ norm ∘ f ''(U \ {p}) := by
      exact ⟨x, hx, rfl⟩
    exact hC fx_is_norm
  rw [Asymptotics.isBigO_iff]
  use C
  rw [eventually_nhdsWithin_iff]
  simp only [Set.mem_sdiff, mem_singleton_iff, and_imp, mem_compl_iff, Pi.one_apply, one_mem,
    CStarRing.norm_of_mem_unitary, mul_one] at h ⊢
  filter_upwards [hU] using h
theorem Qc0 {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (non_zero : ∀ x ∈ U \ {p}, f x ≠ 0)
    (holc : HolomorphicOn f (U \ {p}))
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    ∃ V ∈ 𝓝 p, BddAbove (norm ∘ (deriv f * f⁻¹ + (fun s ↦ (s - p)⁻¹)) '' (V \ {p})) := by
  apply Qbn
  exact logDerivResidue non_zero holc U_in_nhds A_ne_zero f_near_p
theorem Qfr :
    ∃ U ∈ 𝓝 1, BddAbove (norm ∘ (-(deriv riemannZeta / riemannZeta) - (fun s ↦ (s - 1)⁻¹)) '' (U \ {1})) := by
  obtain ⟨U,U_in_nhds, hU⟩ := Qfs
  have hU' : BddAbove (norm ∘ (riemannZeta - fun s ↦ 1 * (s - 1)⁻¹) '' (U \ {1})) := by
    simp only [Function.comp_apply, Pi.sub_apply, one_mul] at hU ⊢
    exact hU
  obtain ⟨V,V_in_nhds, V_is_open, hV⟩ := Qfn U_in_nhds one_ne_zero hU'
  let W := V ∩ interior U
  have hW : ∀ s ∈ W \ {1}, riemannZeta s ≠ 0 := by
    intro s hs
    have s_in_V_diff : s ∈ V \ {1} := ⟨hs.1.1, hs.2⟩
    exact hV s s_in_V_diff
  have ζ_holc: HolomorphicOn riemannZeta (W \ {1}) := by
    intro y hy
    simp only [Set.mem_sdiff, mem_singleton_iff] at hy
    refine DifferentiableAt.differentiableWithinAt ?_
    apply differentiableAt_riemannZeta hy.2
  have W_in_nhds : W ∈ 𝓝 1 := by
    refine inter_mem V_in_nhds ?_
    exact interior_mem_nhds.mpr U_in_nhds
  have := Qc0 hW ζ_holc W_in_nhds one_ne_zero
  have HW : BddAbove (norm ∘ (riemannZeta - fun s ↦ (s - 1)⁻¹) '' (W \ {1})) := by
    obtain ⟨c, hc⟩ := bddAbove_def.mp hU
    apply bddAbove_def.mpr
    use c
    rintro y ⟨x, x_in_W, fxy⟩
    apply hc
    exact ⟨x, ⟨interior_subset x_in_W.1.2, x_in_W.2⟩, fxy⟩
  simp only [one_mul] at this
  have aux: ∀ a, ‖-(deriv riemannZeta a / riemannZeta a) - (a - 1)⁻¹‖ = ‖(deriv riemannZeta a / riemannZeta a) + (a - 1)⁻¹‖ := by
    intro a
    calc ‖-(deriv riemannZeta a / riemannZeta a) - (a - 1)⁻¹‖
         = ‖-((deriv riemannZeta a / riemannZeta a) + (a - 1)⁻¹)‖ := by ring_nf
       _ = ‖(deriv riemannZeta a / riemannZeta a) + (a - 1)⁻¹‖ := by rw [norm_neg]
  simp only [Function.comp_apply, Pi.sub_apply] at hU
  simp only [Function.comp_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, aux]
  apply this HW
theorem Qcj :
    (-deriv riemannZeta / riemannZeta - fun z ↦ (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
  obtain ⟨U, hU, bdd⟩ := Qfr
  convert! Qcp hU bdd using 2
  rw [neg_div]
open ArithmeticFunction (vonMangoldt)
end Erdos970
namespace OAI
namespace TPC
open Complex
open scoped Classical
noncomputable def mrtVKWeight (q : ℕ) (t : ℝ) : ℝ :=
  1 + Real.log (q : ℝ) + Real.log (mrtVKLog t)
lemma QeI {x H C : ℝ} (hx : 1 ≤ x) (hH : 1 ≤ H) (hC : 0 < C) :
    x * (x ^ 2 + H ^ C) * H ^ (2 / 3 : ℝ) ≤
      Real.exp ((C + 4) * (1 + Real.log x + Real.log H)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hHC : 1 ≤ H ^ C := Real.one_le_rpow hH hC.le
  have hx3 : x ≤ x ^ 3 := by
    have hm := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x * (x + 1) by positivity)
    nlinarith only [hm]
  have hx30 : 0 ≤ x ^ 3 := pow_nonneg hx0.le _
  have ha : x * (x ^ 2 + H ^ C) ≤ 2 * x ^ 3 * H ^ C := by
    have ha1 := mul_le_mul_of_nonneg_left hHC hx30
    have ha2 := mul_le_mul_of_nonneg_right hx3 (Real.rpow_nonneg hH0.le C)
    nlinarith only [ha1, ha2]
  have hxpow : x ^ 3 ≤ x ^ (C + 4) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith
  have hHpow : H ^ (C + 2 / 3) ≤ H ^ (C + 4) :=
    Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  have hE : 2 ≤ Real.exp (C + 4) := by linarith [Real.add_one_le_exp (C + 4)]
  have he : Real.exp ((C + 4) * (1 + Real.log x + Real.log H)) =
      Real.exp (C + 4) * x ^ (C + 4) * H ^ (C + 4) := by
    rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hH0,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (2 * x ^ 3 * H ^ C) * H ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hH0.le _)
    _ = 2 * x ^ 3 * H ^ (C + 2 / 3) := by rw [Real.rpow_add hH0]; ring
    _ ≤ Real.exp (C + 4) * x ^ (C + 4) * H ^ (C + 4) := by
      exact mul_le_mul (mul_le_mul hE hxpow hx30 (Real.exp_nonneg _)) hHpow
        (Real.rpow_nonneg hH0.le _) (by positivity)
    _ = _ := he.symm
lemma Qa0 {q : ℕ} [NeZero q] {t : ℝ} (hH : 1 ≤ mrtVKLog t) :
    1 ≤ mrtVKWeight q t := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  unfold mrtVKWeight
  linarith [Real.log_nonneg hq, Real.log_nonneg hH]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
open scoped Classical
lemma mrt_VKLog_pos (t : ℝ) : 0 < mrtVKLog t :=
  Real.log_pos (by linarith [abs_nonneg t])
lemma QbH (t : ℝ) : mrtVKLog t ≤ mrtVKLog (2 * t) := by
  apply Real.log_le_log (by positivity : 0 < |t| + 3)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_nonneg t]
lemma QbI (t : ℝ) : mrtVKRadius (2 * t) ≤ mrtVKRadius t := by
  exact Real.rpow_le_rpow_of_nonpos (mrt_VKLog_pos t) (QbH t) (by norm_num)
lemma QeP {r R v t : ℝ} (hr : 0 ≤ r) (hR : r ≤ R)
    (hshift : 3 * r + |v - t| ≤ 3 * R) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - R ≤ (mrtMovingPoint r v z).re ∧
      (mrtMovingPoint r v z).re ≤ 1 + 5 * R ∧
      |(mrtMovingPoint r v z).im - t| ≤ 3 * R := by
  have hreg := Qb3 (t := v) hr hz
  refine ⟨by linarith [hreg.1], by linarith [hreg.2.1], ?_⟩
  calc
    _ = |((mrtMovingPoint r v z).im - v) + (v - t)| := by congr 1; ring
    _ ≤ |(mrtMovingPoint r v z).im - v| + |v - t| := abs_add_le _ _
    _ ≤ 3 * r + |v - t| := add_le_add_left hreg.2.2 _
    _ ≤ _ := hshift
theorem Qal.local_disks (h : Qal) :
    ∃ D T r₀ : ℝ, 1 ≤ D ∧ 0 < T ∧ 0 < r₀ ∧ r₀ ≤ 1 / 5 ∧
      ∀ t : ℝ, T ≤ |t| → 1 ≤ mrtVKLog (2 * t) →
        mrtVKRadius (2 * t) / 16 ≤ r₀ →
        ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
        ∀ v : ℝ, |v - t| ≤ 3 * (mrtVKRadius (2 * t) / 16) →
          (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
            ‖Qae χ (mrtVKRadius (2 * t) / 16) v z‖ ≤
              Real.exp (D * mrtVKWeight q (2 * t))) ∧
          (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
            ‖Qae (χ ^ 2) (mrtVKRadius (2 * t) / 16) (2 * v) z‖ ≤
              Real.exp (D * mrtVKWeight q (2 * t))) := by
  obtain ⟨C, T, hC, hT, hg⟩ := h
  obtain ⟨r₀, hr₀, _, hi⟩ := QeH
  have hl16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  refine ⟨C + 4 + Real.log 16, T, min r₀ (1 / 5), by linarith, hT,
    lt_min hr₀ (by norm_num), min_le_right _ _, ?_⟩
  intro t ht hH hr q _ χ v hv
  let H := mrtVKLog (2 * t)
  let r := mrtVKRadius (2 * t) / 16
  let A := (q : ℝ) * ((q : ℝ) ^ 2 + H ^ C)
  have hH0 : 0 < H := mrt_VKLog_pos (2 * t)
  have hrp : 0 < r := div_pos (Real.rpow_pos_of_pos hH0 _) (by norm_num)
  have hrsmall : r ≤ 1 / 5 := hr.trans (min_le_right _ _)
  have hrR2 : r ≤ mrtVKRadius (2 * t) := by
    have hR : 0 < mrtVKRadius (2 * t) := Real.rpow_pos_of_pos hH0 _
    dsimp [r]
    linarith
  have hrR : r ≤ mrtVKRadius t := hrR2.trans (QbI t)
  have ht2 : T ≤ |2 * t| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg t]
  have hraw (ψ : DirichletCharacter ℂ q) (w u : ℝ)
      (hu : T ≤ |u|) (hru : r ≤ mrtVKRadius u)
      (hshift : 3 * r + |w - u| ≤ 3 * mrtVKRadius u)
      (hHu : mrtVKLog u ≤ H) :
      ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
        ‖DirichletCharacter.LFunction ψ (mrtMovingPoint r w z)‖ ≤ A := by
    intro z hz
    have hzn : ‖z‖ ≤ 1 := by
      have hh : ‖z‖ ≤ 15 / 16 := by simpa using hz
      linarith
    have hreg := QeP hrp.le hru hshift hzn
    have hown := Qb3 (t := w) hrp.le hzn
    apply QdZ ψ (by linarith [hown.1])
      (by linarith [hown.2.1])
    intro a ha
    exact (hg u hu a ha _ hreg.1 hreg.2.1 hreg.2.2).trans
      (Real.rpow_le_rpow (mrt_VKLog_pos u).le hHu hC.le)
  have hraw1 := hraw χ v t ht hrR (by
    change |v - t| ≤ 3 * r at hv
    have hRR := QbI t
    have heR : 16 * r = mrtVKRadius (2 * t) := by dsimp [r]; ring
    nlinarith) (QbH t)
  have hshift2 : 3 * r + |2 * v - 2 * t| ≤ 3 * mrtVKRadius (2 * t) := by
    have he : 2 * v - 2 * t = 2 * (v - t) := by ring
    rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    change |v - t| ≤ 3 * r at hv
    have heR : 16 * r = mrtVKRadius (2 * t) := by dsimp [r]; ring
    nlinarith
  have hraw2 := hraw (χ ^ 2) (2 * v) (2 * t) ht2 hrR2 hshift2 le_rfl
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hw : 1 ≤ mrtVKWeight q (2 * t) := Qa0 hH
  have hbudget := QeI hq hH hC
  have hrinv : r⁻¹ = 16 * H ^ (2 / 3 : ℝ) := by
    change (mrtVKRadius (2 * t) / 16)⁻¹ = _
    rw [inv_div, div_eq_mul_inv, mrtVKRadius, Real.rpow_neg hH0.le, inv_inv]
  have hprod : A * (1 / r) ≤
      Real.exp ((C + 4 + Real.log 16) * mrtVKWeight q (2 * t)) := by
    rw [one_div, hrinv]
    calc
      _ = 16 * ((q : ℝ) * ((q : ℝ) ^ 2 + H ^ C) * H ^ (2 / 3 : ℝ)) := by dsimp [A]; ring
      _ ≤ 16 * Real.exp ((C + 4) * mrtVKWeight q (2 * t)) := by
        exact mul_le_mul_of_nonneg_left hbudget (by norm_num)
      _ = Real.exp (Real.log 16 + (C + 4) * mrtVKWeight q (2 * t)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 16)]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hl16 (sub_nonneg.mpr hw)])
  constructor
  · exact Qb2 χ (by dsimp [A]; positivity) hraw1
      (hi r hrp (hr.trans (min_le_left _ _)) q χ v) hprod
  · exact Qb2 (χ ^ 2) (by dsimp [A]; positivity) hraw2
      (hi r hrp (hr.trans (min_le_left _ _)) q (χ ^ 2) (2 * v)) hprod
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset
open scoped BigOperators Classical
variable {q : ℕ} [NeZero q]
noncomputable def Qai (r σ : ℝ) : ℂ :=
  (((σ - 1 - 2 * r) / (3 * r) : ℝ) : ℂ)
lemma QaJ {r : ℝ} (hr : 0 < r) (t σ : ℝ) :
    mrtMovingPoint r t (Qai r σ) = (σ : ℂ) + Complex.I * (t : ℂ) := by
  unfold mrtMovingPoint Qai
  push_cast
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp [hrC]
  ring
lemma Qa4 {r σ : ℝ} (hr : 0 < r)
    (hσ : 1 - r / 4 ≤ σ) (hσ2 : σ ≤ 1 + r) :
    ‖Qai r σ‖ ≤ 3 / 4 := by
  rw [Qai, Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr
    nlinarith
  · apply (div_le_iff₀ (by positivity : 0 < 3 * r)).mpr
    nlinarith
lemma Qb4 (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) {ρ : ℂ}
    (hρ : ρ ∈ mrtDiskZeros (Qae χ r t)) :
    DirichletCharacter.LFunction χ (mrtMovingPoint r t ρ) = 0 := by
  exact (div_eq_zero_iff.mp hρ.2).resolve_right (QaL χ hr t)
lemma QeR (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) {ρ : ℂ}
    (hρ : ρ ∈ mrtDiskZeros (Qae χ r t)) : ρ.re < -(2 / 3 : ℝ) := by
  have hρn : ‖ρ‖ ≤ 7 / 8 := by simpa using hρ.1
  have hn := Qbi hr ht (hρn.trans (by norm_num))
  have hzero := Qb4 χ hr hρ
  by_contra! hh
  have hσ : 1 ≤ (mrtMovingPoint r t ρ).re := by
    simp only [mrtMovingPoint, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
    nlinarith
  exact χ.LFunction_ne_zero_of_one_le_re (Or.inr hn) hσ hzero
lemma Qb5 (χ : DirichletCharacter ℂ q)
    {r t σ : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hσ : 1 < σ)
    {ρ : ℂ} (hρ : ρ ∈ mrtDiskZeros (Qae χ r t)) :
    0 ≤ (((analyticOrderAt (Qae χ r t) ρ).toNat : ℂ) /
      (Qai r σ - ρ)).re := by
  have hh := QeR χ hr ht hρ
  have hd : 0 ≤ (Qai r σ - ρ).re := by
    simp only [Complex.sub_re, Qai, Complex.ofReal_re]
    have hfrac : -(2 / 3 : ℝ) ≤ (σ - 1 - 2 * r) / (3 * r) := by
      apply (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr
      nlinarith
    linarith
  rw [Complex.div_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) (Complex.normSq_nonneg _)
theorem QeL [Fact DiskBounds] (χ : DirichletCharacter ℂ q)
    {r t B σ : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hB : 0 < B)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖Qae χ r t z‖ ≤ Real.exp B)
    (hσ : 1 < σ) (hσ2 : σ ≤ 1 + r) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        Qad * B / (3 * r) := by
  let f := Qae χ r t
  have hf := QaR χ hr ht
  have h0 := QaS χ hr t
  have hz := Qa4 hr (by linarith) hσ2
  have hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t (Qai r σ)) ≠ 0 := by
    rw [QaJ hr]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
      intro he; have hre := congrArg Complex.re he; simp at hre; linarith)) (by simpa using hσ.le)
  have hfn : f (Qai r σ) ≠ 0 :=
    div_ne_zero hn (QaL χ hr t)
  have he := Qbf f hf h0 hB hg hz hfn
  have hlow := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1
  have hs : 0 ≤ ∑ ρ ∈ (Qav f hf h0).toFinset,
      (((analyticOrderAt f ρ).toNat : ℂ) / (Qai r σ - ρ)).re := by
    apply sum_nonneg
    intro ρ hρ
    exact Qb5 χ hr ht hσ
      ((Qav f hf h0).mem_toFinset.mp hρ)
  rw [Complex.sub_re, Complex.re_sum] at hlow
  rw [Qbh χ hr ht (hz.trans (by norm_num)) hn,
    QaJ hr] at hlow
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hlow
  simp only [neg_div, Complex.neg_re]
  apply (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr
  nlinarith only [hlow, hs]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset
open scoped BigOperators Classical
lemma Qeo (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) {ρ : ℂ} (hρ : ρ ∈ mrtDiskZeros f) :
    1 ≤ (analyticOrderAt f ρ).toNat := by
  have hfinite := Erdos970.QaU (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) f hf (by rw [h0]; exact one_ne_zero)
    (by norm_num) ρ hρ
  have hpos := Erdos970.lem_m_rho_ge_1 (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) f hf (by rw [h0]; exact one_ne_zero)
    (by norm_num) ρ hρ
  simpa using ENat.toNat_le_toNat hpos hfinite
variable {q : ℕ} [NeZero q]
lemma QeN (χ : DirichletCharacter ℂ q)
    {r t β : ℝ} (hr : 0 < r) (hβ : 1 - r / 4 ≤ β) (hβ1 : β ≤ 1)
    (hz : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    Qai r β ∈ mrtDiskZeros (Qae χ r t) := by
  refine ⟨?_, ?_⟩
  · have hn := Qa4 hr hβ (show β ≤ 1 + r by linarith)
    simpa using hn.trans (by norm_num : (3 / 4 : ℝ) ≤ 7 / 8)
  · change DirichletCharacter.LFunction χ
      (mrtMovingPoint r t (Qai r β)) / _ = 0
    rw [QaJ hr, hz, zero_div]
lemma QeO (χ : DirichletCharacter ℂ q)
    {r t σ β : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hσ : 1 < σ)
    (hβ : 1 - r / 4 ≤ β) (hβ1 : β ≤ 1)
    (hz : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    (3 * r) / (σ - β) ≤
      ∑ ρ ∈ (Qav (Qae χ r t)
        (QaR χ hr ht) (QaS χ hr t)).toFinset,
        (((analyticOrderAt (Qae χ r t) ρ).toNat : ℂ) /
          (Qai r σ - ρ)).re := by
  let f := Qae χ r t
  have hf := QaR χ hr ht
  have h0 := QaS χ hr t
  let w := Qai r β
  have hw : w ∈ mrtDiskZeros f := QeN χ hr hβ hβ1 hz
  have hm := Qeo f hf h0 hw
  have hd : 0 < σ - β := by linarith
  have h3 : 0 < 3 * r := by positivity
  have hdiff : Qai r σ - w = (((σ - β) / (3 * r) : ℝ) : ℂ) := by
    dsimp [w, Qai]
    push_cast
    ring
  have hterm : (3 * r) / (σ - β) ≤
      (((analyticOrderAt f w).toNat : ℂ) / (Qai r σ - w)).re := by
    rw [hdiff]
    change (3 * r) / (σ - β) ≤
      ((((analyticOrderAt f w).toNat : ℝ) : ℂ) / (((σ - β) / (3 * r) : ℝ) : ℂ)).re
    rw [← Complex.ofReal_div, Complex.ofReal_re]
    calc
      _ = 1 / ((σ - β) / (3 * r)) := by field_simp [hr.ne', hd.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hm) (div_pos hd h3).le
  exact hterm.trans (single_le_sum
    (fun ρ hρ => Qb5 χ hr ht hσ
      ((Qav f hf h0).mem_toFinset.mp hρ))
    ((Qav f hf h0).mem_toFinset.mpr hw))
theorem QeM [Fact DiskBounds] (χ : DirichletCharacter ℂ q)
    {r t B σ β : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hB : 0 < B)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖Qae χ r t z‖ ≤ Real.exp B)
    (hσ : 1 < σ) (hσ2 : σ ≤ 1 + r)
    (hβ : 1 - r / 4 ≤ β) (hβ1 : β ≤ 1)
    (hz : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        Qad * B / (3 * r) - 1 / (σ - β) := by
  let f := Qae χ r t
  have hf := QaR χ hr ht
  have h0 := QaS χ hr t
  have hzn := Qa4 hr (by linarith) hσ2
  have hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t (Qai r σ)) ≠ 0 := by
    rw [QaJ hr]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
      intro he; have hre := congrArg Complex.re he; simp at hre; linarith)) (by simpa using hσ.le)
  have hfn : f (Qai r σ) ≠ 0 :=
    div_ne_zero hn (QaL χ hr t)
  have he := Qbf f hf h0 hB hg hzn hfn
  have hlow := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1
  have hs := QeO χ hr ht hσ hβ hβ1 hz
  rw [Complex.sub_re, Complex.re_sum] at hlow
  rw [Qbh χ hr ht (hzn.trans (by norm_num)) hn,
    QaJ hr] at hlow
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hlow
  simp only [neg_div, Complex.neg_re]
  have h3 : 0 < 3 * r := by positivity
  have hdist : σ - β ≠ 0 := ne_of_gt (by linarith)
  have heq : Qad * B / (3 * r) - 1 / (σ - β) =
      (Qad * B - (3 * r) / (σ - β)) / (3 * r) := by
    field_simp [hr.ne', hdist]
  rw [heq]
  apply (le_div_iff₀ h3).mpr
  nlinarith only [hlow, hs]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset Filter
open scoped Classical Topology
noncomputable def Qar (p : ℕ) (s : ℂ) : ℂ :=
  1-(p:ℂ)^(-s)
lemma Qcb {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 1≤ s.re) : ‖(p:ℂ)^(-s)‖≤1/(p:ℝ) := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos,Complex.neg_re]
  calc
    _ ≤ (p:ℝ)^(-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hp.one_le) (by linarith)
    _ = _ := by rw [Real.rpow_neg_one,one_div]
lemma Qcd {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 1≤ s.re) : (1/2:ℝ)≤‖Qar p s‖ := by
  have hh := norm_sub_norm_le (1:ℂ) ((p:ℂ)^(-s))
  have hb := Qcb hp hs
  have hi : 1/(p:ℝ)≤1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)
  simp only [norm_one] at hh
  change _≤‖1-(p:ℂ)^(-s)‖
  linarith
lemma QeX {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 1≤ s.re) : Qar p s≠0 := by
  have hh := Qcd hp hs
  intro he
  rw [he,norm_zero] at hh
  norm_num at hh
lemma Qcc {p : ℕ} (hp : p≠0) (s : ℂ) :
    HasDerivAt (Qar p) ((p:ℂ)^(-s)*Complex.log p) s := by
  have hpC : (p:ℂ)≠0 := by exact_mod_cast hp
  have hh := (hasDerivAt_id s).neg.const_cpow (c := (p:ℂ)) (Or.inl hpC)
  change HasDerivAt (fun z => 1-(p:ℂ)^(-z)) _ s
  convert! hh.const_sub (1:ℂ) using 1 <;> simp
lemma QeW {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 1≤ s.re) :
    ‖logDeriv (Qar p) s‖≤ Real.log (p:ℝ) := by
  have hl : 0≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hlog : ‖Complex.log (p:ℂ)‖=Real.log (p:ℝ) := by
    rw [← Complex.ofReal_natCast,←Complex.ofReal_log (Nat.cast_nonneg p),
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl]
  have hd := Qcd hp hs
  have hn := Qcb hp hs
  have hi : 1/(p:ℝ)≤‖Qar p s‖ :=
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)).trans hd
  rw [logDeriv_apply,(Qcc hp.ne_zero s).deriv,
    norm_div,norm_mul,hlog]
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hd)).mpr
  calc
    _ ≤ (1/(p:ℝ))*Real.log (p:ℝ) := mul_le_mul_of_nonneg_right hn hl
    _ ≤ ‖Qar p s‖*Real.log (p:ℝ) :=
      mul_le_mul_of_nonneg_right hi hl
    _ = _ := by ring
lemma QeT {q : ℕ} (hq : q≠0) :
    (∑ p∈q.primeFactors,Real.log (p:ℝ))≤ Real.log (q:ℝ) := by
  have hp (p : ℕ) (hp : p∈q.primeFactors) : (0:ℝ)< p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hprod : (0:ℝ)<∏ p∈q.primeFactors,(p:ℝ) := prod_pos hp
  have hle : (∏ p∈q.primeFactors,(p:ℝ))≤(q:ℝ) := by
    have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) q.prod_primeFactors_dvd
    simpa only [Nat.cast_prod] using
      (Nat.cast_le.mpr hh : ((∏ p∈q.primeFactors,p : ℕ):ℝ)≤(q:ℝ))
  rw [← Real.log_prod (fun p hp' => (hp p hp').ne')]
  exact Real.log_le_log hprod hle
theorem QeY {q : ℕ} [NeZero q] {s : ℂ} (hs : 1< s.re) :
    logDeriv (DirichletCharacter.LFunction (1:DirichletCharacter ℂ q)) s =
      (∑ p∈q.primeFactors,logDeriv (Qar p) s)+
        logDeriv riemannZeta s := by
  let e : ℂ→ℂ := fun z => ∏ p∈q.primeFactors,Qar p z
  have he (p : ℕ) (hp : p∈q.primeFactors) : Qar p s≠0 :=
    QeX (Nat.prime_of_mem_primeFactors hp) hs.le
  have hd (p : ℕ) (hp : p∈q.primeFactors) :
      DifferentiableAt ℂ (Qar p) s :=
    (Qcc (Nat.prime_of_mem_primeFactors hp).ne_zero s).differentiableAt
  have hene : e s≠0 := prod_ne_zero_iff.mpr he
  have hed : DifferentiableAt ℂ e s := DifferentiableAt.fun_finsetProd hd
  have hs1 : s≠1 := by intro h; rw [h] at hs; norm_num at hs
  have heq : DirichletCharacter.LFunction (1:DirichletCharacter ℂ q) =ᶠ[𝓝 s]
      fun z => e z*riemannZeta z := by
    filter_upwards [eventually_ne_nhds hs1] with z hz
    exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz
  have hh := (logDeriv_congr_nhds heq).self_of_nhds
  rw [logDeriv_mul s hene (riemannZeta_ne_zero_of_one_le_re hs.le)
    hed (differentiableAt_riemannZeta hs1)] at hh
  have hprod : logDeriv e s=∑ p∈q.primeFactors,logDeriv (Qar p) s :=
    logDeriv_prod he hd
  rw [hprod] at hh
  exact hh
theorem QeZ {q : ℕ} [NeZero q]
    {s : ℂ} (hs : 1< s.re) :
    ‖logDeriv (DirichletCharacter.LFunction (1:DirichletCharacter ℂ q)) s-
      logDeriv riemannZeta s‖≤ Real.log (q:ℝ) := by
  rw [QeY hs,add_sub_cancel_right]
  calc
    _ ≤ ∑ p∈q.primeFactors,‖logDeriv (Qar p) s‖ := norm_sum_le _ _
    _ ≤ ∑ p∈q.primeFactors,Real.log (p:ℝ) :=
      sum_le_sum (fun p hp => QeW
        (Nat.prime_of_mem_primeFactors hp) hs.le)
    _ ≤ _ := QeT (NeZero.ne q)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex ArithmeticFunction
open scoped BigOperators Classical
variable {q : ℕ}
noncomputable def QaD (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)
lemma Qdp {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have hn : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := sq_le_sq₀ (norm_nonneg z) zero_le_one |>.mpr hz
    simpa only [Complex.sq_norm, Complex.normSq_apply, ← sq, one_pow] using this
  have hs := sq_nonneg (z.re + 1)
  simp only [pow_two, Complex.mul_re]
  nlinarith
lemma Qdm (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp
lemma Qdq (χ : DirichletCharacter ℂ q)
    (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ‖χ (n : ZMod q) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤ 1 := by
  rw [norm_mul, Qdm n hn t, mul_one]
  exact χ.norm_le_one _
lemma Qdn (σ : ℝ) (n : ℕ) (hn : n ≠ 0) :
    LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n =
      ((vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
    ← Complex.ofReal_neg, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow n.cast_nonneg, Complex.ofReal_mul]
lemma QbD (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) (n : ℕ) (hn : n ≠ 0) :
    LSeries.term (QaD χ) ((σ : ℂ) + Complex.I * (t : ℂ)) n =
      ((vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        (χ (n : ZMod q) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, neg_add,
    Complex.cpow_add _ _ (by exact_mod_cast hn)]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow n.cast_nonneg]
  simp only [QaD, Complex.ofReal_mul]
  ring
lemma Qdg (χ : DirichletCharacter ℂ q) (n : ℕ) (t : ℝ) :
    (χ ^ 2) (n : ZMod q) * (n : ℂ) ^ (-(Complex.I * ((2 * t : ℝ) : ℂ))) =
      (χ (n : ZMod q) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ 2 := by
  rw [χ.pow_apply' (by decide : 2 ≠ 0)]
  rw [show -(Complex.I * ((2 * t : ℝ) : ℂ)) =
      (2 : ℕ) * (-(Complex.I * (t : ℂ))) by push_cast; ring,
    Complex.cpow_nat_mul, mul_pow]
lemma Qdj (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n).re +
      4 * (LSeries.term (QaD χ)
        ((σ : ℂ) + Complex.I * (t : ℂ)) n).re +
      (LSeries.term (QaD (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero, Complex.zero_re, mul_zero, add_zero, le_refl]
  rw [Qdn σ n hn,
    QbD χ σ t n hn,
    QbD (χ ^ 2) σ (2 * t) n hn,
    Qdg]
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hpoly := Qdp (Qdq χ n hn t)
  simp only [Complex.mul_re] at hpoly
  have ha : 0 ≤ vonMangoldt n * (n : ℝ) ^ (-σ) :=
    mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg n.cast_nonneg _)
  nlinarith [mul_nonneg ha hpoly]
theorem Qdi (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (LSeries (fun m => (vonMangoldt m : ℂ)) (σ : ℂ)).re +
      4 * (LSeries (QaD χ) ((σ : ℂ) + Complex.I * (t : ℂ))).re +
      (LSeries (QaD (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))).re := by
  have hs0 : 1 < (σ : ℂ).re := hσ
  have hs1 : 1 < ((σ : ℂ) + Complex.I * (t : ℂ)).re := by simpa using hσ
  have hs2 : 1 < ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)).re := by simpa using hσ
  have h0 := Complex.hasSum_re (LSeriesSummable_vonMangoldt hs0).LSeriesHasSum
  have h1 := Complex.hasSum_re (χ.LSeriesSummable_twist_vonMangoldt hs1).LSeriesHasSum
  have h2 := Complex.hasSum_re ((χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2).LSeriesHasSum
  exact (((h0.mul_left 3).add (h1.mul_left 4)).add h2).nonneg
    (Qdj χ σ t)
lemma QbF [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (QaD χ) s =
      -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s := by
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact χ.LSeries_twist_vonMangoldt_eq hs
theorem QaZ [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
      4 * (-deriv (DirichletCharacter.LFunction χ)
        ((σ : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re +
      (-deriv (DirichletCharacter.LFunction (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) /
        DirichletCharacter.LFunction (χ ^ 2)
          ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))).re := by
  have h := Qdi χ hσ t
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσ,
    QbF χ (by simpa using hσ),
    QbF (χ ^ 2) (by simpa using hσ)] at h
  exact h
end TPC
end OAI
namespace Erdos970
open scoped BigOperators Topology
open Real _root_.Set Filter Topology MeasureTheory
open scoped BigOperators Topology
open Metric _root_.Set Filter Asymptotics BigOperators
noncomputable def logDerivZeta (s : ℂ) : ℂ := deriv riemannZeta s / riemannZeta s
end Erdos970
namespace Erdos970
open _root_.Complex Topology Filter Interval _root_.Set Asymptotics
lemma Z0bound_aux :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (fun (delta : ℝ) => -(deriv riemannZeta / riemannZeta) ((1 : ℂ) + delta) - (1 / (delta : ℂ))) (fun _ => (1 : ℂ)) := by
  let F := fun s : ℂ => -(deriv riemannZeta / riemannZeta) s - (s - 1)⁻¹
  have h_F_bigO : F =O[𝓝[≠] 1] (1 : ℂ → ℂ) := by
    have h_fun_eq : F = (-deriv riemannZeta / riemannZeta - fun z ↦ (z - 1)⁻¹) := by
      ext s
      simp only [F, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, neg_div]
    rw [h_fun_eq]
    exact Qcj
  let u := fun (delta : ℝ) => (1 : ℂ) + delta
  have h_tendsto : Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (𝓝[≠] 1) := by
    apply tendsto_inf.mpr
    constructor
    ·                                     
      have h_cont : Continuous u := continuous_const.add continuous_ofReal
      have h_tendsto_nhds : Tendsto u (𝓝 0) (𝓝 (u 0)) := h_cont.continuousAt.tendsto
      simp only [u, Complex.ofReal_zero, add_zero] at h_tendsto_nhds
      exact h_tendsto_nhds.mono_left nhdsWithin_le_nhds
    ·                                                  
      simp
      filter_upwards [self_mem_nhdsWithin] with delta h_delta_pos
      simp only [u]
      refine add_ne_left.mpr ?_
      rw [Complex.ofReal_ne_zero]
      exact ne_of_gt h_delta_pos
  have h_comp := h_F_bigO.comp_tendsto h_tendsto
  convert! h_comp using 1
  ext delta
  simp only [F, u, Function.comp_apply, Pi.div_apply]
  rw [inv_eq_one_div]
  aesop
  all_goals rfl
lemma Z0bound :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (fun (delta : ℝ) => -logDerivZeta ((1 : ℂ) + delta) - (1 / (delta : ℂ))) (fun _ => (1 : ℂ)) := Z0bound_aux
end Erdos970
namespace Erdos970
lemma lem_Z2bound [Fact AtTwo] :
  ∃ C > 1,
     ∀ t : ℝ, 2 < |t| →
      ∀ δ, 0 < δ ∧ δ < 1 →
        (-(logDerivZeta ((1 : ℂ) + (δ : ℝ) + (2 * (t : ℝ)) * Complex.I))).re
          ≤ C * Real.log (abs t + 2) := Fact.out (p := AtTwo)
lemma Z0boundRe :
Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (fun (delta : ℝ) => (- (logDerivZeta ((1 : ℂ) + delta))).re - (1 / delta)) (fun _ => (1 : ℝ)) := by
  have h := Z0bound
  have h_eq : (fun (delta : ℝ) => (- (logDerivZeta ((1 : ℂ) + delta))).re - (1 / delta)) =
              (fun (delta : ℝ) => (-logDerivZeta ((1 : ℂ) + delta) - (1 / (delta : ℂ))).re) := by
    ext delta
    rw [Complex.sub_re, Complex.neg_re]
    have : (1 / (delta : ℂ)).re = 1 / delta := by
      rw [Complex.div_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im]
      simp [Complex.normSq_ofReal]
    rw [this]
  rw [h_eq]
  rw [Asymptotics.isBigO_iff] at h ⊢
  obtain ⟨c, hc⟩ := h
  use c
  filter_upwards [hc] with delta h_delta
  have : ‖(1 : ℂ)‖ = (1 : ℝ) := by simp
  rw [this] at h_delta
  have : ‖(1 : ℝ)‖ = (1 : ℝ) := by simp
  rw [this]
  exact le_trans (Complex.abs_re_le_norm _) h_delta
lemma Qbl : ∃ δ0 > 0, ∃ C0 ≥ 0, ∀ δ : ℝ, 0 < δ → δ < δ0 → (- (logDerivZeta ((1 : ℂ) + δ))).re ≤ 1 / δ + C0 := by
  let f : ℝ → ℝ := fun δ => (- (logDerivZeta ((1 : ℂ) + δ))).re - (1 / δ)
  have hO := Z0boundRe
  rcases (Asymptotics.isBigO_iff).1 hO with ⟨c, hc⟩
  have h1norm : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), ‖f δ‖ ≤ c := by
    have : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), ‖f δ‖ ≤ c * ‖(1 : ℝ)‖ := hc
    refine this.mono ?_
    intro δ hδ
    simpa using (by simpa using hδ)
  rcases (Filter.eventually_iff_exists_mem).1 h1norm with ⟨S, hS_in, hS_bound⟩
  rcases (mem_nhdsGT_iff_exists_Ioc_subset).1 hS_in with ⟨δ0, hδ0pos, hIoc_sub_S⟩
  refine ⟨δ0, hδ0pos, max c 0, le_max_right _ _, ?_⟩
  intro δ hδpos hδlt
  have hδ_in_S : δ ∈ S := hIoc_sub_S ⟨hδpos, le_of_lt hδlt⟩
  have hnorm_le_c : ‖f δ‖ ≤ c := hS_bound δ hδ_in_S
  have hnorm_le_C0 : ‖f δ‖ ≤ max c 0 := le_trans hnorm_le_c (le_max_left _ _)
  have h_upper : f δ ≤ max c 0 := by
    have : |f δ| ≤ max c 0 := by simpa [Real.norm_eq_abs] using hnorm_le_C0
    exact (abs_le.mp this).2
  have := (sub_le_iff_le_add).1 h_upper
  simpa [f, add_comm] using this
open _root_.Set Function Filter _root_.Complex _root_.Real
end Erdos970
namespace OAI
namespace TPC
open Complex
open scoped Classical
lemma QbT {q : ℕ} [NeZero q]
    {s : ℂ} (hs : 1 < s.re) :
    (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s).re ≤
        (-deriv riemannZeta s / riemannZeta s).re + Real.log (q : ℝ) := by
  have h := (Complex.abs_re_le_norm _).trans (QeZ (q := q) hs)
  rw [Complex.sub_re] at h
  have := (abs_le.mp h).1
  simp only [logDeriv_apply] at this
  simp only [neg_div, Complex.neg_re]
  linarith
lemma Qed [Fact AtTwo] [Fact DiskBounds] : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q) (t delta : ℝ),
      2 < |t| → 0 < delta → delta < 1 →
      (-deriv (DirichletCharacter.LFunction (χ ^ 2))
          ((1 + delta : ℝ) + Complex.I * ((2 * t : ℝ) : ℂ)) /
        DirichletCharacter.LFunction (χ ^ 2)
          ((1 + delta : ℝ) + Complex.I * ((2 * t : ℝ) : ℂ))).re ≤
            C * Qaa q t := by
  obtain ⟨C, hC, hchar⟩ := Qa2
  obtain ⟨Z, hZ, hzeta⟩ := Erdos970.lem_Z2bound
  have hZ0 : 0 < Z := zero_lt_one.trans hZ
  refine ⟨2 * C + Z + 1, by linarith, ?_⟩
  intro q _ χ t delta ht hd hd1
  have hH : 0 < Qaa q t := QaC q t
  by_cases hχ : χ ^ 2 = 1
  · rw [hχ]
    let s : ℂ := ((1 + delta : ℝ) : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)
    have hs : 1 < s.re := by dsimp [s]; norm_num; linarith
    have hp := QbT (q := q) hs
    have hz := hzeta t ht delta ⟨hd, hd1⟩
    have hpoint : s = (1 : ℂ) + (delta : ℂ) + 2 * (t : ℂ) * Complex.I := by
      dsimp [s]
      push_cast
      ring
    simp only [Erdos970.logDerivZeta, ← neg_div] at hz
    rw [← hpoint] at hz
    have hz' := mul_le_mul_of_nonneg_left (QaH q t) hZ0.le
    have hq := QbR q t
    change _ ≤ (2 * C + Z + 1) * Qaa q t
    linarith [mul_pos hC hH]
  · have hc := (hchar q (χ ^ 2) hχ (2 * t) (1 + delta)
      (by linarith) (by linarith)).1
    have hm := mul_le_mul_of_nonneg_left (QbN q t) hC.le
    linarith [mul_pos hZ0 hH]
lemma Qa3 {D H delta eps : ℝ}
    (hD : 0 < D) (hH : 0 < H) (hd : delta = 1 / (10 * D * H))
    (he : 0 ≤ eps) (heu : eps ≤ delta / 4) :
    3 / delta + D * H - 4 / (delta + eps) < 0 := by
  have hdp : 0 < delta := by rw [hd]; positivity
  have hde : 0 < delta + eps := by linarith
  have hinv : 16 / (5 * delta) ≤ 4 / (delta + eps) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 5 * delta) hde).mpr
    nlinarith
  have heq : 3 / delta + D * H - 16 / (5 * delta) = -(D * H) := by
    rw [hd]
    field_simp [hD.ne', hH.ne']
    ring
  have hle : 3 / delta + D * H - 4 / (delta + eps) ≤
      3 / delta + D * H - 16 / (5 * delta) := by linarith
  rw [heq] at hle
  exact hle.trans_lt (neg_neg_of_pos (mul_pos hD hH))
theorem QdV [Fact AtTwo] [Fact DiskBounds] : ∃ c : ℝ, 0 < c ∧
    ∃ T : ℝ, 2 < T ∧ ∀ (q : ℕ) [NeZero q],
    ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (t beta : ℝ), T ≤ |t| →
      1 - c / Qaa q t ≤ beta →
      DirichletCharacter.LFunction χ ((beta : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨C, hC, hchar⟩ := Qa2
  obtain ⟨S, hS, hsquare⟩ := Qed
  obtain ⟨delta0, hd0, Z, hZ, hzeta⟩ := Erdos970.Qbl
  let D := 3 * Z + 4 * C + S + 1
  have hD1 : 1 ≤ D := by dsimp [D]; linarith
  have hD : 0 < D := zero_lt_one.trans_le hD1
  let b := 1 / (10 * D)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbsmall : b ≤ 1 / 10 := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity : 0 < 10 * D)).mpr
    linarith
  let T := Real.exp (1 + b / delta0) + 3
  have hT : 2 < T := by dsimp [T]; linarith [Real.exp_pos (1 + b / delta0)]
  refine ⟨b / 4, by positivity, T, hT, ?_⟩
  intro q _ χ hχ t beta ht hbeta hzero
  have ht2 : 2 < |t| := hT.trans_le ht
  let H := Qaa q t
  have hHlarge : 1 + b / delta0 < H := by
    apply lt_of_lt_of_le _ (QaH q t)
    apply (Real.lt_log_iff_exp_lt (by positivity : 0 < |t| + 2)).mpr
    dsimp [T] at ht
    linarith
  have hH1 : 1 < H := by have := div_pos hb hd0; linarith
  have hH : 0 < H := zero_lt_one.trans hH1
  let delta := b / H
  have hd : 0 < delta := div_pos hb hH
  have hdsmall : delta ≤ b := by
    apply (div_le_iff₀ hH).mpr
    nlinarith
  have hd1 : delta < 1 := by linarith
  have hdelta0 : delta < delta0 := by
    apply (div_lt_iff₀ hH).mpr
    have hm := (div_lt_iff₀ hd0).mp (show b / delta0 < H by linarith)
    simpa only [mul_comm] using hm
  have hbeta1 : beta < 1 := by
    by_contra! h
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using h) hzero
  let eps := 1 - beta
  have he : 0 ≤ eps := by dsimp [eps]; linarith
  have heu : eps ≤ delta / 4 := by
    change 1 - (b / 4) / H ≤ beta at hbeta
    have heq : (b / 4) / H = (b / H) / 4 := by ring
    rw [heq] at hbeta
    dsimp only [eps, delta]
    linarith
  have hbetalow : 3 / 4 ≤ beta := by dsimp [eps] at heu; linarith
  have hc := (hchar q χ hχ t (1 + delta) (by linarith) (by linarith)).2
    beta hbetalow hbeta1.le hzero
  have hs := hsquare q χ t delta ht2 hd hd1
  have hz := hzeta delta hd hdelta0
  have hp := QaZ χ (σ := 1 + delta) (by linarith) t
  have hpoint : ((1 + delta : ℝ) : ℂ) = (1 : ℂ) + (delta : ℂ) := by push_cast; rfl
  simp only [Erdos970.logDerivZeta, ← neg_div] at hz
  rw [← hpoint] at hz
  have hdist : 1 + delta - beta = delta + eps := by dsimp [eps]; ring
  rw [hdist] at hc
  have hcost : 3 * Z + (4 * C + S) * H ≤ D * H := by
    dsimp [D]
    nlinarith [mul_nonneg hZ (show 0 ≤ H - 1 by linarith)]
  have hpos : 0 ≤ 3 / delta + D * H - 4 / (delta + eps) := by
    have hm := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 3))
        (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4))) hs
    have hexp : 3 * (1 / delta + Z) +
        4 * (C * Qaa q t - 1 / (delta + eps)) +
        S * Qaa q t =
        3 / delta + (3 * Z + (4 * C + S) * H) - 4 / (delta + eps) := by
      dsimp only [H]
      ring
    rw [hexp] at hm
    have hh := hp.trans hm
    linarith only [hh, hcost]
  have hdeq : delta = 1 / (10 * D * H) := by
    change (1 / (10 * D)) / H = 1 / (10 * D * H)
    field_simp
  exact (not_lt_of_ge hpos) (Qa3 hD hH hdeq he heu)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
open scoped Classical
theorem QeQ [Fact DiskBounds] : ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
    ∀ (r t B β : ℝ), 0 < r → r ≤ r₀ → 3 * r < |t| → 1 ≤ B →
      (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
        ‖Qae χ r t z‖ ≤ Real.exp B) →
      (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
        ‖Qae (χ ^ 2) r (2 * t) z‖ ≤ Real.exp B) →
      1 - c * r / B ≤ β →
        DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨δ₀, hδ₀, Z, hZ, hzeta⟩ := Erdos970.Qbl
  let D := 3 * Z + (5 / 3 : ℝ) * Qad + 2
  have hC := QaB
  have hD1 : 1 < D := by dsimp [D]; nlinarith
  have hD : 0 < D := zero_lt_one.trans hD1
  refine ⟨1 / (40 * D), min δ₀ 1, by positivity, lt_min hδ₀ zero_lt_one, ?_⟩
  intro q _ χ r t B β hr hrr ht hB hg hg2 hβ hz
  have hr1 : r ≤ 1 := hrr.trans (min_le_right _ _)
  have hrδ : r ≤ δ₀ := hrr.trans (min_le_left _ _)
  have hBp : 0 < B := zero_lt_one.trans_le hB
  let δ := r / (10 * D * B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ ≤ r / 10 := by
    dsimp [δ]
    apply (div_le_div_iff₀ (by positivity : 0 < 10 * D * B) (by norm_num : (0 : ℝ) < 10)).mpr
    have hDB : 1 ≤ D * B := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hD1.le) (sub_nonneg.mpr hB)]
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hDB)]
  have hδsmall : δ < δ₀ := by linarith
  have hδ1 : δ < 1 := by linarith
  have ht2 : 3 * r < |2 * t| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg t]
  have hβ1 : β < 1 := by
    by_contra! h
    have hn : (β : ℂ) + Complex.I * (t : ℂ) ≠ 1 := by
      intro he
      have him := congrArg Complex.im he
      simp at him
      have htp : 0 < |t| := by linarith
      simp [him] at htp
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr hn) (by simpa using h) hz
  let ε := 1 - β
  have hε : 0 ≤ ε := by dsimp [ε]; linarith
  have heq : (1 / (40 * D)) * r / B = δ / 4 := by dsimp [δ]; field_simp; ring
  rw [heq] at hβ
  have hεu : ε ≤ δ / 4 := by dsimp [ε]; linarith
  have hβr : 1 - r / 4 ≤ β := by linarith
  have hc := QeM χ hr ht hBp hg
    (σ := 1 + δ) (by linarith) (by linarith) hβr hβ1.le hz
  have hs := QeL (χ ^ 2) hr ht2 hBp hg2
    (σ := 1 + δ) (by linarith) (by linarith)
  have hz0 := hzeta δ hδ hδsmall
  have hp := QaZ χ (σ := 1 + δ) (by linarith) t
  have hpoint : ((1 + δ : ℝ) : ℂ) = (1 : ℂ) + (δ : ℂ) := by push_cast; rfl
  simp only [Erdos970.logDerivZeta, ← neg_div] at hz0
  rw [← hpoint] at hz0
  have hdist : 1 + δ - β = δ + ε := by dsimp [ε]; ring
  rw [hdist] at hc
  have hBr : 1 ≤ B / r := (le_div_iff₀ hr).mpr (by linarith)
  have hcost : 3 * Z + 5 * (Qad * B / (3 * r)) ≤
      D * (B / r) := by
    have hZbr := mul_le_mul_of_nonneg_left hBr (show 0 ≤ 3 * Z by positivity)
    have hid : 5 * (Qad * B / (3 * r)) =
        ((5 / 3 : ℝ) * Qad) * (B / r) := by ring
    rw [hid]
    dsimp [D]
    nlinarith [div_nonneg hBp.le hr.le]
  have hpos : 0 ≤ 3 / δ + D * (B / r) - 4 / (δ + ε) := by
    have hm := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hz0 (by norm_num : (0 : ℝ) ≤ 3))
        (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4))) hs
    have he : 3 * (1 / δ + Z) +
        4 * (Qad * B / (3 * r) - 1 / (δ + ε)) +
        Qad * B / (3 * r) =
        3 / δ + (3 * Z + 5 * (Qad * B / (3 * r))) -
          4 / (δ + ε) := by ring
    rw [he] at hm
    linarith only [hp.trans hm, hcost]
  have hδeq : δ = 1 / (10 * D * (B / r)) := by dsimp [δ]; field_simp
  exact (not_lt_of_ge hpos)
    (Qa3 hD (div_pos hBp hr) hδeq hε hεu)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
open scoped BigOperators Classical
theorem QeJ [Fact DiskBounds] : ∃ K r₀ : ℝ, 0 < K ∧ 0 < r₀ ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
    ∀ (r t B σ : ℝ), 0 < r → r ≤ r₀ → 6 * r < |t| → 1 ≤ B →
      (∀ v : ℝ, |v - t| ≤ 3 * r →
        (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
          ‖Qae χ r v z‖ ≤ Real.exp B) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
          ‖Qae (χ ^ 2) r (2 * v) z‖ ≤ Real.exp B)) →
      1 < σ → σ ≤ 1 + r →
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ K * B ^ 2 / r := by
  obtain ⟨c, r₀, hc, hr₀, hstrip⟩ := QeQ
  let P := 1 / Real.log ((15 / 16 : ℝ) / (7 / 8))
  have hP : 0 < P := by dsimp [P]; exact one_div_pos.mpr (Real.log_pos (by norm_num))
  let K := Qad / 3 + P / c
  have hK : 0 < K := by
    dsimp [K]
    exact add_pos (div_pos QaB (by norm_num)) (div_pos hP hc)
  refine ⟨K, r₀, hK, hr₀, ?_⟩
  intro q _ χ r t B σ hr hrr ht hB hg hσ hσ2
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have ht3 : 3 * r < |t| := by linarith
  have hlocal := hg t (by simpa using (show 0 ≤ 3 * r by positivity))
  have hz := Qa4 hr (by linarith) hσ2
  have hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t (Qai r σ)) ≠ 0 := by
    rw [QaJ hr]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
      intro he; have hre := congrArg Complex.re he; simp at hre; linarith)) (by simpa using hσ.le)
  have hsep : ∀ ρ ∈ mrtDiskZeros (Qae χ r t),
      c / (3 * B) ≤ ‖Qai r σ - ρ‖ := by
    intro ρ hρ
    have hρn : ‖ρ‖ ≤ 7 / 8 := by simpa using hρ.1
    let v := (mrtMovingPoint r t ρ).im
    have hv : |v - t| ≤ 3 * r := by
      have hi := (Complex.abs_im_le_norm ρ).trans (hρn.trans (by norm_num : (7 / 8 : ℝ) ≤ 1))
      have he : v - t = 3 * r * ρ.im := by
        dsimp [v, mrtMovingPoint]
        simp only [Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, mul_zero, zero_add, add_zero]
        ring
      rw [he, abs_mul, abs_of_pos (by positivity : 0 < 3 * r)]
      nlinarith
    have hvt : 3 * r < |v| := by
      have hh := abs_add_le (t - v) v
      rw [sub_add_cancel, abs_sub_comm] at hh
      linarith
    have hβ : (mrtMovingPoint r t ρ).re < 1 - c * r / B := by
      by_contra! hh
      have he : (((mrtMovingPoint r t ρ).re : ℝ) : ℂ) + Complex.I * (v : ℂ) =
          mrtMovingPoint r t ρ := by dsimp [v]; apply Complex.ext <;> simp
      apply hstrip q χ r v B (mrtMovingPoint r t ρ).re hr hrr hvt hB
        (hg v hv).1 (hg v hv).2 hh
      rw [he]
      exact Qb4 χ hr hρ
    have hgap : c * r / B ≤ σ - (mrtMovingPoint r t ρ).re := by linarith
    have hre : (Qai r σ - ρ).re =
        (σ - (mrtMovingPoint r t ρ).re) / (3 * r) := by
      simp only [Complex.sub_re, Qai, Complex.ofReal_re, mrtMovingPoint,
        Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero]
      field_simp
      ring
    calc
      _ = (c * r / B) / (3 * r) := by field_simp
      _ ≤ (σ - (mrtMovingPoint r t ρ).re) / (3 * r) :=
        div_le_div_of_nonneg_right hgap (by positivity)
      _ = (Qai r σ - ρ).re := hre.symm
      _ ≤ |(Qai r σ - ρ).re| := le_abs_self _
      _ ≤ _ := Complex.abs_re_le_norm _
  have hh := QeK χ hr ht3 hBp hlocal.1 hz hn
    (show 0 < c / (3 * B) by positivity) hsep
  rw [QaJ hr] at hh
  apply hh.trans
  change ((Qad + P / (c / (3 * B))) * B) / (3 * r) ≤ _
  have hmul : Qad * B ≤ Qad * B ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith : B ≤ B ^ 2) QaB.le
  have heq : P / (c / (3 * B)) = 3 * P * B / c := by field_simp
  rw [heq]
  have halg : (Qad + 3 * P * B / c) * B / (3 * r) =
      (Qad * B / 3 + (P / c) * B ^ 2) / r := by ring
  rw [halg]
  apply div_le_div_of_nonneg_right _ hr.le
  dsimp [K]
  nlinarith only [hmul]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Filter
open scoped Classical Topology
theorem Qal.logderiv [Fact DiskBounds] (h : Qal) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ (q : ℕ) [NeZero q],
      ∀ (χ : DirichletCharacter ℂ q) (t σ : ℝ), T ≤ |t| →
      1 < σ → σ ≤ 1 + mrtVKRadius (2 * t) / 16 →
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
            C * (mrtVKWeight q (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) := by
  obtain ⟨D, T, r₁, hD, hT, hr₁, _, hg⟩ := h.local_disks
  obtain ⟨K, r₂, hK, hr₂, hb⟩ := QeJ
  have hrzero : Tendsto (fun x : ℝ => x ^ (-(2 / 3 : ℝ)) / 16) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).div_const 16
  have hrsmall := hrzero.eventually (gt_mem_nhds (lt_min hr₁ hr₂))
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp hrsmall
  let T₀ := max T (max 7 (Real.exp (max H₀ 1)))
  have hT₀ : 0 < T₀ := hT.trans_le (le_max_left _ _)
  refine ⟨16 * K * D ^ 2, T₀, by positivity, hT₀, ?_⟩
  intro q _ χ t σ ht hσ hσr
  have htT : T ≤ |t| := (le_max_left _ _).trans ht
  have ht7 : 7 ≤ |t| := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htE : Real.exp (max H₀ 1) ≤ |t| :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hHmax : max H₀ 1 ≤ mrtVKLog (2 * t) := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < |2 * t| + 3)).mpr
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hH : 1 ≤ mrtVKLog (2 * t) := (le_max_right _ _).trans hHmax
  have hsmall := hH₀ _ ((le_max_left _ _).trans hHmax)
  have hr1 : mrtVKRadius (2 * t) / 16 ≤ r₁ := (le_of_lt hsmall).trans (min_le_left _ _)
  have hr2 : mrtVKRadius (2 * t) / 16 ≤ r₂ := (le_of_lt hsmall).trans (min_le_right _ _)
  let r := mrtVKRadius (2 * t) / 16
  have hH0 : 0 < mrtVKLog (2 * t) := mrt_VKLog_pos (2 * t)
  have hr : 0 < r := div_pos (Real.rpow_pos_of_pos hH0 _) (by norm_num)
  have hrle : r ≤ 1 / 16 := by
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 16)
    exact Real.rpow_le_one_of_one_le_of_nonpos hH (by norm_num)
  have hheight : 6 * r < |t| := by linarith
  have hw : 1 ≤ mrtVKWeight q (2 * t) := Qa0 hH
  have hbudget : 1 ≤ D * mrtVKWeight q (2 * t) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hw)]
  have hgrowth := hg t htT hH hr1 q χ
  have hh := hb q χ r t (D * mrtVKWeight q (2 * t)) σ hr hr2 hheight hbudget
    hgrowth hσ hσr
  have hrinv : r⁻¹ = 16 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) := by
    dsimp [r]
    rw [inv_div, div_eq_mul_inv, mrtVKRadius, Real.rpow_neg hH0.le, inv_inv]
  calc
    _ ≤ K * (D * mrtVKWeight q (2 * t)) ^ 2 / r := hh
    _ = _ := by rw [div_eq_mul_inv, hrinv]; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Set
open scoped Classical
theorem Qal.prime_tail [Fact DiskBounds] (h : Qal) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
    ∀ (t : ℝ) (Y X : ℕ), 1 ≤ Real.log (Y : ℝ) → Y ≤ X → T ≤ |t| →
      1 / Real.log (Y : ℝ) ≤ mrtVKRadius (2 * t) / 16 →
      (mrtVKWeight q (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) ≤ Real.log (Y : ℝ) →
      |(∑ p ∈ primesUpTo X \ primesUpTo Y, characterTwist χ t p / (p : ℂ)).re| ≤ C := by
  obtain ⟨C, T, hC, hT, hbound⟩ := h.logderiv
  refine ⟨24 + 20 * Qag + C, T,
    by linarith [QaN], hT, ?_⟩
  intro q _ χ t Y X hY hYX ht hwidth hcost
  have hYpos : (0 : ℝ) < Y :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg Y)).mp (by linarith))
  have hlog : Real.log (Y : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hYpos (by exact_mod_cast hYX)
  have hX : 1 ≤ Real.log (X : ℝ) := hY.trans hlog
  have hLX : 0 < Real.log (X : ℝ) := by linarith
  have hHneg : mrtVKLog (2 * -t) = mrtVKLog (2 * t) := by
    unfold mrtVKLog
    rw [mul_neg, abs_neg]
  have hRneg : mrtVKRadius (2 * -t) = mrtVKRadius (2 * t) := by
    unfold mrtVKRadius
    rw [hHneg]
  have hWneg : mrtVKWeight q (2 * -t) = mrtVKWeight q (2 * t) := by
    unfold mrtVKWeight
    rw [hHneg]
  have hb : ∀ sigma ∈ Ico (1 + 1 / Real.log (X : ℝ)) (1 + 1 / Real.log (Y : ℝ)),
      ‖logDeriv (LSeries (fun n : ℕ => (χ n : ℂ))) ((sigma : ℂ) - (t : ℂ) * Complex.I)‖ ≤ C * Real.log (Y : ℝ) := by
    intro sigma hsigma
    have hσ : 1 < sigma := by linarith [one_div_pos.mpr hLX, hsigma.1]
    have hσr : sigma ≤ 1 + mrtVKRadius (2 * -t) / 16 := by
      rw [hRneg]
      linarith [hsigma.2]
    have hh := hbound q χ (-t) sigma (by simpa using ht) hσ hσr
    rw [hHneg, hWneg] at hh
    have hpoint : (sigma : ℂ) + Complex.I * ((-t : ℝ) : ℂ) =
        (sigma : ℂ) - (t : ℂ) * Complex.I := by push_cast; ring
    rw [hpoint] at hh
    have hs : 1 < ((sigma : ℂ) - (t : ℂ) * Complex.I).re := by simpa using hσ
    rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs] at hh
    apply hh.trans
    calc
      _ = C * ((mrtVKWeight q (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcost hC.le
  have hr := QbK χ (NeZero.pos q) t hY hYX hC.le hb
  have he := QbS χ t hY hX hYX
  have ht := abs_add_le
    ((∑ p ∈ primesUpTo X \ primesUpTo Y, characterTwist χ t p / (p : ℂ)).re -
      (Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1 + (1 / Real.log (X : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖ -
        Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1 + (1 / Real.log (Y : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖))
    (Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1 + (1 / Real.log (X : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖ -
      Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1 + (1 / Real.log (Y : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖)
  rw [sub_add_cancel] at ht
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset ArithmeticFunction
open scoped Classical ComplexOrder
lemma Qbc {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ.zetaMul n = ∑ d ∈ n.divisors, χ (d : ZMod q) := by
  rw [DirichletCharacter.zetaMul, coe_zeta_mul_apply]
  apply sum_congr rfl
  intro d hd
  simp only [toArithmeticFunction, coe_mk,
    (Nat.pos_of_mem_divisors hd).ne', ↓reduceIte]
lemma Qe5 {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    (1 : ℂ) ≤ χ.zetaMul (p ^ (2 * k)) := by
  rw [Qbc, Nat.sum_divisors_prime_pow hp]
  simp only [Nat.cast_pow, map_pow]
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ p with h | h | h
  · simp [h]
  · simp only [h, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
  · simp [h, neg_one_geom_sum]
theorem Qfb {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (n : ℕ) (hn : n ≠ 0) :
    (1 : ℂ) ≤ χ.zetaMul (n ^ 2) := by
  have hall : ∀ n : ℕ, n ≠ 0 → (1 : ℂ) ≤ χ.zetaMul (n ^ 2) := by
    apply Nat.recOnPrimeCoprime
    · simp
    · intro p k hp _
      rw [← pow_mul, Nat.mul_comm k 2]
      exact Qe5 χ hχ hp k
    · intro a b _ _ hab ha hb hne
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hne
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hne
      rw [mul_pow, χ.isMultiplicative_zetaMul.map_mul_of_coprime (hab.pow 2 2)]
      exact one_le_mul_of_one_le_of_one_le (ha ha0) (hb hb0)
  exact hall n hn
lemma Qe2 {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (n : ℕ) :
    0 ≤ (χ.zetaMul n).re :=
  (Complex.nonneg_iff.mp (DirichletCharacter.zetaMul_nonneg hχ n)).1
lemma Qfc {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (n : ℕ) (hn : n ≠ 0) :
    1 ≤ (χ.zetaMul (n ^ 2)).re :=
  (Complex.le_def.mp (Qfb χ hχ n hn)).1
lemma Qej {q : ℕ}
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ.zetaMul n‖ ≤ n := by
  rw [Qbc]
  calc
    _ ≤ ∑ d ∈ n.divisors, ‖χ (d : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := sum_le_sum (fun d _ => χ.norm_le_one _)
    _ = (n.divisors.card : ℝ) := by simp
    _ ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical Topology
lemma QbP {q : ℕ} (χ : DirichletCharacter ℂ q)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun p : ℕ+ × ℕ+ => χ (p.1 : ZMod q) * (r : ℂ) ^ (p.1 * p.2 : ℕ)) := by
  have hr : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  have hs : Summable (fun p : ℕ+ × ℕ+ => r ^ (p.1 * p.2 : ℕ)) := by
    simpa only [pow_zero, one_mul] using summable_prod_mul_pow (𝕜 := ℝ) 0 hr
  apply hs.of_norm_bounded
  intro p
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  exact mul_le_of_le_one_left (pow_nonneg hr0 _) (χ.norm_le_one _)
lemma QbO {q : ℕ} (χ : DirichletCharacter ℂ q)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ+) :
    (∑' m : ℕ+, χ (d : ZMod q) * (r : ℂ) ^ (d * m : ℕ)) =
      χ (d : ZMod q) * (r : ℂ) ^ (d : ℕ) / (1 - (r : ℂ) ^ (d : ℕ)) := by
  have hr : ‖(r : ℂ) ^ (d : ℕ)‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact pow_lt_one₀ hr0 hr1 d.pos.ne'
  have hi : (∑' m : ℕ+, (r : ℂ) ^ (d * m : ℕ)) =
      (r : ℂ) ^ (d : ℕ) / (1 - (r : ℂ) ^ (d : ℕ)) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun m => (r : ℂ) ^ ((d : ℕ) * m))]
    simp_rw [Nat.mul_succ, pow_add, pow_mul]
    rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hr]
    ring
  rw [tsum_mul_left, hi]
  ring
lemma QdR {q : ℕ} (χ : DirichletCharacter ℂ q)
    (r : ℝ) (n : ℕ+) :
    (∑ p : Nat.divisorsAntidiagonal (n : ℕ),
      χ (p.val.1 : ZMod q) * (r : ℂ) ^ (p.val.1 * p.val.2)) =
      χ.zetaMul n * (r : ℂ) ^ (n : ℕ) := by
  rw [Qbc, sum_mul]
  simp only [Finset.univ_eq_attach]
  rw [(n : ℕ).divisorsAntidiagonal.sum_attach
    (fun p => χ (p.1 : ZMod q) * (r : ℂ) ^ (p.1 * p.2))]
  rw [Nat.sum_divisorsAntidiagonal
    (fun d m => χ (d : ZMod q) * (r : ℂ) ^ (d * m))]
  apply sum_congr rfl
  intro d hd
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
theorem QdQ {q : ℕ} (χ : DirichletCharacter ℂ q)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ+, χ.zetaMul n * (r : ℂ) ^ (n : ℕ)) =
      ∑' d : ℕ+, χ (d : ZMod q) * (r : ℂ) ^ (d : ℕ) /
        (1 - (r : ℂ) ^ (d : ℕ)) := by
  let g : ℕ+ × ℕ+ → ℂ := fun p =>
    χ (p.1 : ZMod q) * (r : ℂ) ^ (p.1 * p.2 : ℕ)
  have hg : Summable g := QbP χ hr0 hr1
  have hsig := (sigmaAntidiagonalEquivProd.summable_iff).mpr hg
  calc
    _ = ∑' n : ℕ+, ∑' p : Nat.divisorsAntidiagonal (n : ℕ),
        χ (p.val.1 : ZMod q) * (r : ℂ) ^ (p.val.1 * p.val.2) := by
      apply tsum_congr
      intro n
      rw [tsum_fintype, QdR]
    _ = ∑' p : ℕ+ × ℕ+, g p := by
      change (∑' n : ℕ+, ∑' p : Nat.divisorsAntidiagonal (n : ℕ),
        (g ∘ sigmaAntidiagonalEquivProd) ⟨n, p⟩) = _
      rw [← hsig.tsum_sigma]
      exact sigmaAntidiagonalEquivProd.tsum_eq g
    _ = ∑' d : ℕ+, ∑' m : ℕ+, χ (d : ZMod q) * (r : ℂ) ^ (d * m : ℕ) :=
      hg.tsum_prod
    _ = _ := tsum_congr (QbO χ hr0 hr1)
theorem Qbb {q : ℕ} (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => χ.zetaMul n * (Real.exp (-t * n) : ℂ)) := by
  have hs := Real.summable_pow_mul_exp_neg_nat_mul 1 ht
  apply hs.of_norm_bounded
  intro n
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_nonneg _), pow_one]
  exact mul_le_mul_of_nonneg_right (Qej χ n)
    (Real.exp_nonneg _)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter MeasureTheory Asymptotics
open scoped Classical Topology
variable {q : ℕ} [NeZero q]
lemma QbY (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    χ (0 : ZMod q) = 0 := by
  have hq : q ≠ 1 := by
    intro hq
    subst q
    apply hχ
    ext n
    have hn : n = (1 : ZMod 1) := Subsingleton.elim _ _
    simp [hn]
  let : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq
  exact MulChar.map_zero χ
lemma QdB (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (N : ℕ) :
    (∑ n ∈ Icc 0 N, χ (n : ZMod q)) = ∑ n ∈ Icc 1 N, χ (n : ZMod q) := by
  rw [← insert_Icc_add_one_left_eq_Icc N.zero_le, sum_insert (by simp),
    Nat.cast_zero, QbY χ hχ, zero_add, zero_add]
theorem QdN (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, χ (n : ZMod q) / (n : ℂ))
      atTop (𝓝 (DirichletCharacter.LFunction χ 1)) := by
  let c : ℕ → ℂ := fun n => χ (n : ZMod q)
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (-1 : ℂ)
  have hc : c 0 = 0 := by simpa only [c, Nat.cast_zero] using QbY χ hχ
  have hsum (N : ℕ) : (∑ n ∈ Icc 0 N, c n) = ∑ n ∈ Icc 1 N, χ (n : ZMod q) :=
    QdB χ hχ N
  have hdiff (t : ℝ) (ht : t ∈ Set.Ici (1 : ℝ)) : DifferentiableAt ℝ f t :=
    differentiableAt_id.ofReal_cpow_const (zero_lt_one.trans_le ht).ne' (by norm_num)
  have hint : LocallyIntegrableOn (deriv f) (Set.Ici (1 : ℝ)) :=
    (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_Ioi_deriv_ofReal_cpow zero_lt_one (by norm_num : (-1 : ℂ).re < 0))).locallyIntegrableOn
  have hlim : Tendsto (fun N : ℕ => f N * ∑ n ∈ Icc 0 N, c n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun N : ℕ => (q : ℝ) * (N : ℝ)⁻¹)
    · intro N
      dsimp only [f]
      rw [norm_mul, hsum, Complex.cpow_neg_one, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)]
      calc
        _ ≤ (N : ℝ)⁻¹ * q := mul_le_mul_of_nonneg_left
          (Qa1 χ hχ N) (inv_nonneg.mpr (Nat.cast_nonneg N))
        _ = _ := mul_comm _ _
    · simpa using Tendsto.const_mul (q : ℝ)
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hO : (fun N : ℕ => ∑ n ∈ Icc 0 N, c n) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (0 : ℝ)) := by
    simpa only [hsum] using QbX χ hχ
  have hderiv : (fun t : ℝ => deriv f t * ∑ n ∈ Icc 0 ⌊t⌋₊, c n) =O[atTop]
      (fun t : ℝ => t ^ (-2 : ℝ)) := by
    refine IsBigO.mul_atTop_rpow_of_isBigO_rpow (-2) 0 (-2) ?_ ?_ (by norm_num)
    · have hh := isBigO_deriv_ofReal_cpow_const_atTop (-1 : ℂ)
      norm_num only [Complex.neg_re, Complex.one_re] at hh
      simpa only [f] using! hh
    · simpa only [Real.rpow_zero, Function.comp_apply] using!
        hO.comp_tendsto tendsto_nat_floor_atTop
  have ht := tendsto_sum_mul_atTop_nhds_one_sub_integral₀ c hc hdiff hint hlim hderiv
    (integrableAtFilter_rpow_atTop_iff.mpr (by norm_num : (-2 : ℝ) < -1))
  have he : (0 : ℂ) - ∫ t in Set.Ioi (1 : ℝ), deriv f t * ∑ n ∈ Icc 0 ⌊t⌋₊, c n =
      DirichletCharacter.LFunction χ 1 := by
    rw [zero_sub, ← integral_neg,
      ← Qbx χ hχ (by norm_num : 0 < (1 : ℂ).re)]
    simp only [Qas, one_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change -(deriv f t * ∑ n ∈ Icc 0 ⌊t⌋₊, c n) = QaA χ 1 t
    rw [show deriv f t = (-1 : ℂ) * (t : ℂ) ^ (-2 : ℂ) by
      have hh := Complex.deriv_ofReal_cpow_const
        (zero_lt_one.trans ht).ne' (by norm_num : (-1 : ℂ) ≠ 0)
      norm_num only at hh
      exact hh, hsum]
    simp only [QaA, QaP]
    norm_num
    ring
  rw [he] at ht
  convert! ht using 1
  funext N
  have hz : (f 0) * c 0 = 0 := by rw [hc, mul_zero]
  rw [← insert_Icc_add_one_left_eq_Icc N.zero_le, sum_insert (by simp), Nat.cast_zero, hz, zero_add,
    zero_add]
  apply sum_congr rfl
  intro n _
  simp [f, c, Complex.cpow_neg_one, div_eq_mul_inv, mul_comm]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter Set
open scoped Classical Topology
noncomputable def Qaz (u : ℝ) : ℝ :=
  u⁻¹ - (Real.exp u - 1)⁻¹
lemma Qe9 {u : ℝ} (hu : 0 < u) :
    0 ≤ Qaz u := by
  have he : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  exact sub_nonneg.mpr (by simpa only [one_div] using one_div_le_one_div_of_le hu he)
lemma mrt_quadratic_remainder_le_one {u : ℝ} (hu : 0 < u) :
    Qaz u ≤ 1 := by
  have he : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  have hprod : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  rw [hprod] at hm
  unfold Qaz
  rw [inv_eq_one_div, inv_eq_one_div]
  apply (sub_le_iff_le_add).mpr
  have hh : 1 + 1 / (Real.exp u - 1) = Real.exp u / (Real.exp u - 1) := by
    field_simp
    ring
  rw [hh]
  apply (div_le_div_iff₀ hu he).mpr
  nlinarith
lemma Qe3 {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 * Real.exp u ≤ (Real.exp u - 1) ^ 2 := by
  let E := Real.exp (u / 2)
  have hE : 0 < E := Real.exp_pos _
  have hs := mul_le_mul_of_nonneg_right
    (Real.self_le_sinh_iff.mpr (show 0 ≤ u / 2 by positivity)) hE.le
  have he2 : E ^ 2 = Real.exp u := by
    dsimp only [E]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hei : Real.exp (-(u / 2)) * E = 1 := by
    dsimp only [E]
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Real.sinh_eq] at hs
  have hlin : u * E ≤ Real.exp u - 1 := by
    dsimp only [E] at hs
    change Real.exp (u / 2) ^ 2 = _ at he2
    change Real.exp (-(u / 2)) * Real.exp (u / 2) = 1 at hei
    dsimp only [E]
    nlinarith only [hs, he2, hei]
  have hsq := (sq_le_sq₀ (mul_nonneg hu hE.le)
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hu))).mpr hlin
  rwa [mul_pow, he2] at hsq
lemma Qcf {u : ℝ} (hu : 0 < u) :
    HasDerivAt Qaz
      (Real.exp u / (Real.exp u - 1) ^ 2 - 1 / u ^ 2) u := by
  have he : Real.exp u - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu))
  have hh : HasDerivAt Qaz
      (-1 / u ^ 2 - -Real.exp u / (Real.exp u - 1) ^ 2) u :=
    ((hasDerivAt_id u).inv hu.ne').sub
    (((Real.hasDerivAt_exp u).sub_const 1).inv he)
  convert! hh using 1
  ring
lemma Qe7 {u : ℝ} (hu : 0 < u) :
    Real.exp u / (Real.exp u - 1) ^ 2 - 1 / u ^ 2 ≤ 0 := by
  have he : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  apply sub_nonpos.mpr
  apply (div_le_div_iff₀ (sq_pos_of_pos he) (sq_pos_of_pos hu)).mpr
  simpa only [mul_one, one_mul, mul_comm] using Qe3 hu.le
lemma Qe6 : AntitoneOn Qaz (Ioi 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
  · exact fun u hu => (Qcf hu).continuousAt.continuousWithinAt
  · intro u hu
    exact (Qcf (by simpa using hu)).hasDerivWithinAt
  · intro u hu
    exact Qe7 (by simpa using hu)
lemma Qdz (a : ℕ → ℂ) (b : ℕ → ℝ) {Q : ℝ}
    (hQ : 0 ≤ Q) (hA : ∀ n, ‖∑ i ∈ range n, a i‖ ≤ Q)
    (hb : ∀ n, 0 ≤ b n) (hanti : Antitone b) (N : ℕ) :
    ‖∑ i ∈ range N, (b i : ℂ) * a i‖ ≤ Q * b 0 := by
  cases N with
  | zero => simpa using mul_nonneg hQ (hb 0)
  | succ N =>
    have he : (∑ i ∈ range (N + 1), (b i : ℂ) * a i) =
        (b N : ℂ) * (∑ i ∈ range (N + 1), a i) -
          ∑ i ∈ range N, ((b (i + 1) - b i : ℝ) : ℂ) * (∑ j ∈ range (i + 1), a j) := by
      simpa only [Nat.add_sub_cancel, Complex.real_smul] using
        (sum_range_by_parts b a (N + 1))
    rw [he]
    calc
      _ ≤ ‖(b N : ℂ) * (∑ i ∈ range (N + 1), a i)‖ +
          ‖∑ i ∈ range N, ((b (i + 1) - b i : ℝ) : ℂ) * (∑ j ∈ range (i + 1), a j)‖ :=
        norm_sub_le _ _
      _ ≤ b N * Q + ∑ i ∈ range N, (b i - b (i + 1)) * Q := by
        apply add_le_add
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb N)]
          exact mul_le_mul_of_nonneg_left (hA (N + 1)) (hb N)
        · apply (norm_sum_le _ _).trans
          apply sum_le_sum
          intro i _
          have hi : b (i + 1) ≤ b i := hanti (Nat.le_succ i)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hi)]
          have hh := mul_le_mul_of_nonneg_left (hA (i + 1)) (sub_nonneg.mpr hi)
          simpa only [neg_sub] using hh
      _ = Q * b 0 := by rw [← sum_mul, sum_range_sub']; ring
lemma Qfa (a : ℕ → ℂ) {Q t : ℝ}
    (hQ : 0 ≤ Q) (ht : 0 < t) (hA : ∀ n, ‖∑ i ∈ range n, a i‖ ≤ Q) (N : ℕ) :
    ‖∑ i ∈ range N, (Qaz (t * (i + 1 : ℕ)) : ℂ) * a i‖ ≤ Q := by
  let b : ℕ → ℝ := fun i => Qaz (t * (i + 1 : ℕ))
  have hb : ∀ i, 0 ≤ b i := by
    intro i
    exact Qe9 (mul_pos ht (by positivity))
  have hanti : Antitone b := by
    intro i j hij
    apply Qe6 (mul_pos ht (by positivity))
      (mul_pos ht (by positivity))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hij 1) ht.le
  exact (Qdz a b hQ hA hb hanti N).trans
    (mul_le_of_le_one_right hQ (by simpa only [b, Nat.cast_zero, Nat.cast_add,
      Nat.cast_one, zero_add, mul_one] using
      mrt_quadratic_remainder_le_one ht))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical Topology
noncomputable def Qan {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑' n : ℕ+, χ.zetaMul n * (Real.exp (-t * n) : ℂ)
lemma Qbg (t : ℝ) (n : ℕ) :
    (Real.exp (-t) : ℂ) ^ n = (Real.exp (-t * n) : ℂ) := by
  norm_cast
  rw [← Real.exp_nat_mul]
  congr 1
  ring
lemma Qb0 (u : ℝ) (hu : 0 < u) :
    (Real.exp (-u) : ℂ) / (1 - (Real.exp (-u) : ℂ)) =
      1 / ((Real.exp u : ℂ) - 1) := by
  have he : (Real.exp u : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_ne_zero u)
  have he1 : (Real.exp u : ℂ) - 1 ≠ 0 := by
    exact_mod_cast (ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)))
  rw [Real.exp_neg, Complex.ofReal_inv]
  field_simp
lemma Qef {q : ℕ} (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 0 < t) :
    Qan χ t =
      ∑' d : ℕ+, χ (d : ZMod q) / ((Real.exp (t * d) : ℂ) - 1) := by
  have he : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  calc
    _ = ∑' n : ℕ+, χ.zetaMul n * (Real.exp (-t) : ℂ) ^ (n : ℕ) := by
      exact tsum_congr (fun n => by rw [Qbg])
    _ = ∑' d : ℕ+, χ (d : ZMod q) * (Real.exp (-t) : ℂ) ^ (d : ℕ) /
        (1 - (Real.exp (-t) : ℂ) ^ (d : ℕ)) :=
      QdQ χ (Real.exp_nonneg _) he
    _ = _ := by
      apply tsum_congr
      intro d
      rw [Qbg]
      have hu : 0 < t * (d : ℕ) := mul_pos ht (by exact_mod_cast d.pos)
      have hh := Qb0 (t * (d : ℕ)) hu
      have hn : -t * (d : ℕ) = -(t * (d : ℕ)) := by ring
      rw [hn]
      calc
        _ = χ (d : ZMod q) * ((Real.exp (-(t * (d : ℕ))) : ℂ) /
            (1 - (Real.exp (-(t * (d : ℕ))) : ℂ))) := by ring
        _ = _ := by rw [hh]; ring
lemma Qeg {q : ℕ} (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun d : ℕ+ => χ (d : ZMod q) / ((Real.exp (t * d) : ℂ) - 1)) := by
  have hs := (QbP χ (Real.exp_nonneg (-t))
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))).prod
  apply hs.congr
  intro d
  rw [QbO χ (Real.exp_nonneg (-t))
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))]
  rw [Qbg]
  have hu : 0 < t * (d : ℕ) := mul_pos ht (by exact_mod_cast d.pos)
  have hh := Qb0 (t * (d : ℕ)) hu
  have hn : -t * (d : ℕ) = -(t * (d : ℕ)) := by ring
  rw [hn]
  calc
    _ = χ (d : ZMod q) * ((Real.exp (-(t * (d : ℕ))) : ℂ) /
        (1 - (Real.exp (-(t * (d : ℕ))) : ℂ))) := by ring
    _ = _ := by rw [hh]; ring
lemma Qch (f : ℕ → ℂ) (N : ℕ) :
    (∑ i ∈ range N, f (i + 1)) = ∑ n ∈ Icc 1 N, f n := by
  rw [range_eq_Ico, sum_Ico_add' f 0 N 1]
  simp only [Nat.zero_add, Finset.Ico_add_one_right_eq_Icc]
theorem Qee {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {t : ℝ} (ht : 0 < t) :
    ‖DirichletCharacter.LFunction χ 1 / (t : ℂ) - Qan χ t‖ ≤ q := by
  let a : ℕ → ℂ := fun i => χ ((i + 1 : ℕ) : ZMod q)
  have hA (N : ℕ) : ‖∑ i ∈ range N, a i‖ ≤ q := by
    change ‖∑ i ∈ range N, χ ((i + 1 : ℕ) : ZMod q)‖ ≤ q
    rw [Qch (fun n => χ (n : ZMod q)) N]
    exact Qa1 χ hχ N
  have hfinite (N : ℕ) :
      ‖(∑ i ∈ range N, χ ((i + 1 : ℕ) : ZMod q) / (i + 1 : ℕ)) / (t : ℂ) -
        ∑ i ∈ range N, χ ((i + 1 : ℕ) : ZMod q) /
          ((Real.exp (t * (i + 1 : ℕ)) : ℂ) - 1)‖ ≤ q := by
    have hh := Qfa a (Nat.cast_nonneg q) ht hA N
    convert! hh using 1
    congr 1
    rw [sum_div, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Qaz, a, Complex.ofReal_sub, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_one]
    simp only [mul_inv_rev]
    ring
  have hharm : Tendsto (fun N : ℕ =>
      (∑ i ∈ range N, χ ((i + 1 : ℕ) : ZMod q) / (i + 1 : ℕ)) / (t : ℂ))
      atTop (𝓝 (DirichletCharacter.LFunction χ 1 / (t : ℂ))) := by
    have he (N : ℕ) : (∑ i ∈ range N,
        χ ((i + 1 : ℕ) : ZMod q) / (i + 1 : ℕ)) =
        ∑ n ∈ Icc 1 N, χ (n : ZMod q) / (n : ℂ) :=
      Qch (fun n => χ (n : ZMod q) / (n : ℂ)) N
    simpa only [he] using (QdN χ hχ).div_const (t : ℂ)
  have hs := (summable_pnat_iff_summable_succ (f := fun d : ℕ =>
    χ (d : ZMod q) / ((Real.exp (t * d) : ℂ) - 1))).mp
      (Qeg χ ht)
  have hlam : Tendsto (fun N : ℕ => ∑ i ∈ range N,
      χ ((i + 1 : ℕ) : ZMod q) / ((Real.exp (t * (i + 1 : ℕ)) : ℂ) - 1))
      atTop (𝓝 (Qan χ t)) := by
    rw [Qef χ ht,
      tsum_pnat_eq_tsum_succ (f := fun d => χ (d : ZMod q) /
        ((Real.exp (t * d) : ℂ) - 1))]
    exact hs.hasSum.tendsto_sum_nat
  exact le_of_tendsto' ((hharm.sub hlam).norm) hfinite
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical Topology
lemma Qeh {q : ℕ} (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 0 < t) :
    Qan χ t = ∑' n : ℕ, χ.zetaMul n * (Real.exp (-t * n) : ℂ) := by
  have hh := tsum_zero_pnat_eq_tsum_nat (Qbb χ ht)
  simpa only [ArithmeticFunction.map_zero, zero_mul, zero_add, Qan] using hh
lemma Qep : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith [Real.exp_one_lt_three])
theorem Qfd {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ ^ 2 = 1) {t : ℝ} (ht : 0 < t) (K : ℕ)
    (hK : t * (K : ℝ) ^ 2 ≤ 1) :
    (K : ℝ) / 4 ≤ (Qan χ t).re := by
  let F : ℕ → ℝ := fun n => (χ.zetaMul n).re * Real.exp (-t * n)
  have hF (n : ℕ) : 0 ≤ F n := mul_nonneg
    (Qe2 χ hχ n) (Real.exp_nonneg _)
  have hs : Summable F := by
    simpa only [F, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] using (Complex.hasSum_re
        (Qbb χ ht).hasSum).summable
  have heq : (Qan χ t).re = ∑' n, F n := by
    rw [Qeh χ ht,
      Complex.re_tsum (Qbb χ ht)]
    simp only [F, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [heq]
  calc
    _ = ∑ _n ∈ Icc 1 K, (1 / 4 : ℝ) := by simp; ring
    _ ≤ ∑ n ∈ Icc 1 K, F (n ^ 2) := by
      apply sum_le_sum
      intro n hn
      have hnK : (n : ℝ) ≤ K := by exact_mod_cast (mem_Icc.mp hn).2
      have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
      have hsquare : t * (n : ℝ) ^ 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hnK 2) ht.le).trans hK
      have hexp : 1 / 4 ≤ Real.exp (-t * (n ^ 2 : ℕ)) := by
        apply Qep.trans
        apply Real.exp_le_exp.mpr
        push_cast
        linarith
      exact hexp.trans (le_mul_of_one_le_left (Real.exp_nonneg _)
        (Qfc χ hχ n hn0))
    _ = ∑ n ∈ (Icc 1 K).image (fun n : ℕ => n ^ 2), F n := by
      apply (sum_image ?_).symm
      intro a _ b _ hab
      nlinarith
    _ ≤ ∑' n, F n := hs.sum_le_tsum _ (fun n _ => hF n)
theorem Qe0 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) :
    1 / (64 * (q : ℝ)) ≤ ‖DirichletCharacter.LFunction χ 1‖ := by
  let t : ℝ := 1 / (64 * (q : ℝ) ^ 2)
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have ht : 0 < t := by dsimp only [t]; positivity
  have hscale : t * ((8 * q : ℕ) : ℝ) ^ 2 ≤ 1 := by
    dsimp only [t]
    push_cast
    field_simp
    norm_num
  have hlower := Qfd χ hsq ht (8 * q) hscale
  have herr := Qee χ hχ ht
  have hnorm : (2 * q : ℝ) ≤ ‖Qan χ t‖ := by
    have hre := (Complex.abs_re_le_norm (Qan χ t))
    push_cast at hlower
    have hle := (le_abs_self (Qan χ t).re).trans hre
    linarith
  have htri := norm_sub_le (DirichletCharacter.LFunction χ 1 / (t : ℂ))
    (DirichletCharacter.LFunction χ 1 / (t : ℂ) - Qan χ t)
  have hid : DirichletCharacter.LFunction χ 1 / (t : ℂ) -
      (DirichletCharacter.LFunction χ 1 / (t : ℂ) - Qan χ t) =
      Qan χ t := by ring
  rw [hid, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at htri
  have hdiv : (q : ℝ) ≤ ‖DirichletCharacter.LFunction χ 1‖ / t := by linarith
  have hh := (le_div_iff₀ ht).mp hdiv
  have heq : (q : ℝ) * t = 1 / (64 * (q : ℝ)) := by
    dsimp only [t]
    field_simp
  rwa [heq] at hh
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Metric
open scoped Classical
lemma QdD {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ}
    (hs : ‖s - 1‖ ≤ (1 / 4 : ℝ)) :
    ‖deriv (DirichletCharacter.LFunction χ) s‖ ≤ 12 * q := by
  have hd := (DirichletCharacter.differentiable_LFunction hχ).diffContOnCl
    (s := ball s (1 / 4))
  have hb : ∀ z ∈ sphere s (1 / 4 : ℝ), ‖DirichletCharacter.LFunction χ z‖ ≤ 3 * q := by
    intro z hz
    have hzdist : ‖z - s‖ = (1 / 4 : ℝ) := by simpa only [mem_sphere_iff_norm] using hz
    have hz1 : ‖z - 1‖ ≤ (1 / 2 : ℝ) := by
      have hh := norm_sub_le_norm_sub_add_norm_sub z s (1 : ℂ)
      linarith
    have hr : (1 / 2 : ℝ) ≤ z.re := by
      have hh := (Complex.abs_re_le_norm (z - 1)).trans hz1
      rw [Complex.sub_re, Complex.one_re] at hh
      linarith [(abs_le.mp hh).1]
    have hn : ‖z‖ ≤ (3 / 2 : ℝ) := by
      have hh := norm_sub_le_norm_sub_add_norm_sub z (1 : ℂ) 0
      simp only [sub_zero, norm_one] at hh
      linarith
    exact (QbJ χ hχ hr).trans (by
      have hh := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (2 * q : ℝ))
      nlinarith)
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 4) hd hb
  norm_num at hh ⊢
  linarith
lemma QdE {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ}
    (hs : ‖s - 1‖ ≤ (1 / 4 : ℝ)) :
    ‖DirichletCharacter.LFunction χ s - DirichletCharacter.LFunction χ 1‖ ≤
      (12 * q : ℝ) * ‖s - 1‖ := by
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (s := closedBall (1 : ℂ) (1 / 4))
    (fun z _ => DirichletCharacter.differentiable_LFunction hχ z)
    (fun z hz => QdD χ hχ
      (by simpa only [mem_closedBall_iff_norm] using hz))
    (convex_closedBall (1 : ℂ) (1 / 4))
  · exact mem_closedBall_self (by norm_num)
  · simpa only [mem_closedBall_iff_norm] using hs
theorem Qe4 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) {s : ℂ}
    (hs : ‖s - 1‖ ≤ 1 / (1536 * (q : ℝ) ^ 2)) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : 0 < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq
  have hr : 1 / (1536 * (q : ℝ) ^ 2) ≤ (1 / 4 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 1536 * (q : ℝ) ^ 2)).mpr
    nlinarith
  have hh := QdE χ hχ (hs.trans hr)
  have hl := Qe0 χ hχ hsq
  intro hz
  rw [hz, zero_sub, norm_neg] at hh
  have hu := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (12 * q : ℝ))
  have he : (12 * q : ℝ) * (1 / (1536 * (q : ℝ) ^ 2)) = 1 / (128 * q) := by
    field_simp
    ring
  rw [he] at hu
  have hlt : 1 / (128 * (q : ℝ)) < 1 / (64 * (q : ℝ)) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith
  exact (not_lt_of_ge (hl.trans (hh.trans hu))) hlt
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Metric Set Filter
open scoped Topology
noncomputable def QaG (s : ℂ) : ℂ :=
  -deriv riemannZeta s / riemannZeta s - (s - 1)⁻¹
lemma Qfm {s : ℂ}
    (hs : s ≠ 1) (hr : 1 ≤ s.re) :
    ContinuousAt QaG s := by
  have hd := (analyticOn_riemannZeta s hs).deriv.continuousAt
  have hz := (differentiableAt_riemannZeta hs).continuousAt
  exact (hd.neg.div hz (riemannZeta_ne_zero_of_one_le_re hr)).sub
    ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hs))
theorem Qfl (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 ≤ s.re → ‖s‖ ≤ B → s ≠ 1 →
      ‖QaG s‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := Erdos970.Qcj.bound
  have he : ∀ᶠ s : ℂ in 𝓝[({1}ᶜ)] 1, ‖QaG s‖ ≤ C₀ := by
    filter_upwards [hC₀] with s hs
    simpa only [QaG, Pi.sub_apply, Pi.neg_apply, Pi.div_apply,
      Pi.one_apply, norm_one, mul_one] using hs
  obtain ⟨r, hr, hlocal⟩ := Metric.mem_nhdsWithin_iff.mp he
  let K : Set ℂ := closedBall 0 B ∩ {s : ℂ | 1 ≤ s.re}
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) B).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  have hA : IsCompact (K \ ball (1 : ℂ) r) := hK.diff isOpen_ball
  have hcont : ContinuousOn QaG (K \ ball (1 : ℂ) r) := by
    intro s hs
    have hn : s ≠ 1 := by
      intro heq
      apply hs.2
      rw [heq]
      exact mem_ball_self hr
    exact (Qfm hn hs.1.2).continuousWithinAt
  obtain ⟨C₁, hC₁⟩ := hA.exists_bound_of_continuousOn hcont
  refine ⟨max 0 (max C₀ C₁), le_max_left _ _, ?_⟩
  intro s hs hn hs1
  by_cases hsr : s ∈ ball (1 : ℂ) r
  · exact (hlocal ⟨hsr, hs1⟩).trans ((le_max_left C₀ C₁).trans (le_max_right _ _))
  · have hm : s ∈ K \ ball (1 : ℂ) r := by
      exact ⟨⟨by simpa only [mem_closedBall, dist_zero_right] using hn, hs⟩, hsr⟩
    exact (hC₁ s hm).trans ((le_max_right C₀ C₁).trans (le_max_right _ _))
lemma Qfk (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 ≤ s.re → ‖s‖ ≤ B → s ≠ 1 →
      (-deriv riemannZeta s / riemannZeta s).re ≤ C + ‖(s - 1)⁻¹‖ := by
  obtain ⟨C, hC, hb⟩ := Qfl B
  refine ⟨C, hC, ?_⟩
  intro s hs hn hs1
  have h := (Complex.abs_re_le_norm _).trans (hb s hs hn hs1)
  have hi := (le_abs_self ((s - 1)⁻¹).re).trans (Complex.abs_re_le_norm _)
  have hc := (le_abs_self (QaG s).re).trans h
  dsimp only [QaG] at hc
  rw [Complex.sub_re] at hc
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
open scoped Classical
lemma QdO (q : ℕ) [NeZero q] (t : ℝ) :
    (1 / 2 : ℝ) ≤ Qaa q t := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  exact hlog2.trans ((Real.log_le_log (by norm_num)
    (by linarith [abs_nonneg t])).trans (QaH q t))
lemma Qfh {delta t : ℝ} (hd : 0 ≤ delta) :
    ‖((1 + delta : ℝ) : ℂ) + Complex.I * (t : ℂ)‖ ≤ 1 + delta + |t| := by
  calc
    _ ≤ |(((1 + delta : ℝ) : ℂ) + Complex.I * (t : ℂ)).re| +
        |(((1 + delta : ℝ) : ℂ) + Complex.I * (t : ℂ)).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = _ := by simp [abs_of_nonneg (show 0 ≤ 1 + delta by linarith)]
lemma Qfg {delta t : ℝ} (ht : t ≠ 0) :
    ‖((((1 + delta : ℝ) : ℂ) + Complex.I * (t : ℂ)) - 1)⁻¹‖ ≤ 1 / |t| := by
  rw [norm_inv, one_div]
  apply inv_anti₀ (abs_pos.mpr ht)
  have hh := Complex.abs_im_le_norm
    ((((1 + delta : ℝ) : ℂ) + Complex.I * (t : ℂ)) - 1)
  simpa using hh
lemma Qff {C Z Q H : ℝ}
    (hC : 0 ≤ C) (hZ : 0 ≤ Z) (hQ : 1 ≤ Q) (hH : 1 / 2 ≤ H) :
    4 * Z + 4 * C * H + 3072 * Q + H ≤ (8 * Z + 4 * C + 6200) * (Q * H) := by
  have hH0 : 0 ≤ H := le_trans (by norm_num) hH
  have hQH : H ≤ Q * H := by nlinarith only [hQ, hH0]
  have hQHhalf : 1 / 2 ≤ Q * H := hH.trans hQH
  have hCH := mul_le_mul_of_nonneg_left hQH hC
  have hZH := mul_le_mul_of_nonneg_left hQHhalf hZ
  have hQH' : Q ≤ 2 * (Q * H) := by nlinarith only [hH, hQ]
  nlinarith only [hQH, hQHhalf, hCH, hZH, hQH']
lemma Qfe {a b d Z C Q H delta eps D : ℝ}
    (hpos : 0 ≤ 3 * a + 4 * b + d)
    (ha : a ≤ Z + 1 / delta) (hb : b ≤ C * H - 1 / (delta + eps))
    (hd : d ≤ Z + 3072 * Q + H)
    (hcost : 4 * Z + 4 * C * H + 3072 * Q + H ≤ D * (Q * H)) :
    0 ≤ 3 / delta + D * (Q * H) - 4 / (delta + eps) := by
  calc
    0 ≤ 3 * a + 4 * b + d := hpos
    _ ≤ 3 * (Z + 1 / delta) + 4 * (C * H - 1 / (delta + eps)) +
        (Z + 3072 * Q + H) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num))
        (mul_le_mul_of_nonneg_left hb (by norm_num))) hd
    _ = 3 / delta + (4 * Z + 4 * C * H + 3072 * Q + H) -
        4 / (delta + eps) := by ring
    _ ≤ 3 / delta + D * (Q * H) - 4 / (delta + eps) :=
      sub_le_sub_right (add_le_add_right hcost _) _
theorem Qe1 [Fact DiskBounds] (T : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q],
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
      ∀ t beta : ℝ, |t| ≤ T →
        1 - c / ((q : ℝ) ^ 2 * Qaa q t) ≤ beta →
        DirichletCharacter.LFunction χ ((beta : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨C, hC, hchar⟩ := Qa2
  obtain ⟨Z, hZ, hzeta⟩ := Qfk (2 * |T| + 3)
  let D := 8 * Z + 4 * C + 6200
  have hDlarge : 6200 ≤ D := by dsimp [D]; linarith
  have hD : 0 < D := by linarith
  let b := 1 / (10 * D)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b / 4, by positivity, ?_⟩
  intro q _ χ hχ hχsq t beta ht hbeta hzero
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : 0 < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq
  let Q : ℝ := (q : ℝ) ^ 2
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith only [hq]
  have hQ0 : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  let H := Qaa q t
  have hHhalf : (1 / 2 : ℝ) ≤ H := QdO q t
  have hH : 0 < H := lt_of_lt_of_le (by norm_num) hHhalf
  let delta := b / (Q * H)
  have hd : 0 < delta := by dsimp [delta]; positivity
  have hdeq : delta = 1 / (10 * D * (Q * H)) := by dsimp [delta, b]; field_simp
  have hdsmall : delta ≤ 1 / (3072 * Q) := by
    rw [hdeq]
    apply one_div_le_one_div_of_le (by positivity)
    have hDH : 3072 ≤ 10 * D * H := by
      nlinarith only [hDlarge, hHhalf,
        mul_nonneg (show 0 ≤ D - 6200 by linarith only [hDlarge])
          (show 0 ≤ H - 1 / 2 by linarith only [hHhalf])]
    have hm := mul_le_mul_of_nonneg_right hDH hQ0.le
    nlinarith only [hm]
  have hd1 : delta < 1 := by
    have hh : 1 / (3072 * Q) ≤ (1 / 3072 : ℝ) := by
      apply (div_le_iff₀ (by positivity : 0 < 3072 * Q)).mpr
      nlinarith
    linarith
  have hbeta1 : beta < 1 := by
    by_contra! h
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using h) hzero
  let eps := 1 - beta
  have he : 0 ≤ eps := by dsimp [eps]; linarith
  have heu : eps ≤ delta / 4 := by
    change 1 - (b / 4) / (Q * H) ≤ beta at hbeta
    have heq : (b / 4) / (Q * H) = (b / (Q * H)) / 4 := by ring
    rw [heq] at hbeta
    dsimp only [eps, delta]
    linarith
  by_cases htiny : |t| ≤ 1 / (3072 * Q)
  · apply Qe4 χ hχ hχsq (s := (beta : ℂ) + I * (t : ℂ)) _ hzero
    have hn := Complex.norm_le_abs_re_add_abs_im ((beta : ℂ) + I * (t : ℂ) - 1)
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul,
      sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, zero_add, one_mul, Complex.one_im] at hn
    rw [abs_of_nonpos (by linarith : beta - 1 ≤ 0)] at hn
    have htwice : 2 * (1 / (3072 * Q)) = 1 / (1536 * Q) := by
      field_simp
      norm_num
    change ‖(beta : ℂ) + I * (t : ℂ) - 1‖ ≤ 1 / (1536 * Q)
    dsimp only [eps] at heu
    have hrpos : 0 ≤ 1 / (3072 * Q) := by positivity
    linarith only [hn, heu, htiny, hdsmall, htwice, hrpos]
  have ht0 : t ≠ 0 := by
    intro heq
    apply htiny
    rw [heq, abs_zero]
    positivity
  have hlarge : 1 / |2 * t| ≤ 3072 * Q := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (div_le_iff₀ (by positivity : 0 < 2 * |t|)).mpr
    have hu := (div_lt_iff₀ (by positivity : 0 < 3072 * Q)).mp (lt_of_not_ge htiny)
    nlinarith only [hu]
  have hnorm0 : ‖((1 + delta : ℝ) : ℂ)‖ ≤ 2 * |T| + 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + delta)]
    linarith [abs_nonneg T]
  have hz := hzeta ((1 + delta : ℝ) : ℂ) (by simp; linarith) hnorm0 (by
    intro heq; have := congrArg Complex.re heq; simp at this; linarith)
  have hinv : ‖(((1 + delta : ℝ) : ℂ) - 1)⁻¹‖ = 1 / delta := by
    rw [show ((1 + delta : ℝ) : ℂ) - 1 = (delta : ℂ) by push_cast; ring]
    simp [norm_inv, abs_of_pos hd, one_div]
  rw [hinv] at hz
  let s₂ : ℂ := ((1 + delta : ℝ) : ℂ) + I * ((2 * t : ℝ) : ℂ)
  have hs₂ : 1 < s₂.re := by dsimp [s₂]; simp; linarith
  have hnorm₂ : ‖s₂‖ ≤ 2 * |T| + 3 := by
    have hh := Qfh (t := 2 * t) hd.le
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
    have htt := ht.trans (le_abs_self T)
    dsimp only [s₂]
    linarith
  have hz₂ := hzeta s₂ hs₂.le hnorm₂ (by intro h; rw [h] at hs₂; norm_num at hs₂)
  have hi₂ := Qfg (delta := delta)
    (show (2 * t : ℝ) ≠ 0 from mul_ne_zero (by norm_num) ht0)
  have hp₂ := QbT (q := q) hs₂
  have hsquare : (-deriv (DirichletCharacter.LFunction (χ ^ 2)) s₂ /
      DirichletCharacter.LFunction (χ ^ 2) s₂).re ≤ Z + 3072 * Q + H := by
    rw [hχsq]
    have hlogq := QbR q t
    change _ ≤ Z + 3072 * Q + Qaa q t
    dsimp only [s₂] at hz₂ hp₂ ⊢
    linarith
  have hbetalow : 3 / 4 ≤ beta := by dsimp [eps] at heu; linarith
  have hc := (hchar q χ hχ t (1 + delta) (by linarith) (by linarith)).2
    beta hbetalow hbeta1.le hzero
  have hdist : 1 + delta - beta = delta + eps := by dsimp [eps]; ring
  rw [hdist] at hc
  have hp := QaZ χ (σ := 1 + delta) (by linarith) t
  have hcost : 4 * Z + 4 * C * H + 3072 * Q + H ≤ D * (Q * H) :=
    Qff hC.le hZ hQ hHhalf
  have hpos : 0 ≤ 3 / delta + D * (Q * H) - 4 / (delta + eps) := by
    exact Qfe hp hz hc hsquare hcost
  exact (not_lt_of_ge hpos)
    (Qa3 hD (mul_pos hQ0 hH) hdeq he heu)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
open scoped Classical
theorem QdW [Fact DiskBounds] : ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q), χ ^ 2 ≠ 1 →
    ∀ t beta : ℝ, 1 - c / Qaa q t ≤ beta →
      DirichletCharacter.LFunction χ ((beta : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨C, hC, hchar⟩ := Qa2
  obtain ⟨delta0, hd0, Z, hZ, hzeta⟩ := Erdos970.Qbl
  let D := 6 * Z + 6 * C + 1 + 2 / delta0
  have hD1 : 1 ≤ D := by
    have hdiv : 0 ≤ 2 / delta0 := by positivity
    dsimp only [D]
    linarith
  have hD : 0 < D := zero_lt_one.trans_le hD1
  have hDdelta : 2 ≤ delta0 * D := by
    have he : delta0 * (2 / delta0) = 2 := by field_simp
    have hm : 0 ≤ delta0 * (6 * Z + 6 * C + 1) := by positivity
    dsimp only [D]
    nlinarith only [he, hm]
  let b := 1 / (10 * D)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbsmall : b ≤ 1 / 10 := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity : 0 < 10 * D)).mpr
    linarith
  have hbdelta : b < delta0 / 4 := by
    dsimp [b]
    apply (div_lt_iff₀ (by positivity : 0 < 10 * D)).mpr
    nlinarith [hDdelta]
  refine ⟨b / 4, by positivity, ?_⟩
  intro q _ χ hχ2 t beta hbeta hzero
  have hχ : χ ≠ 1 := by intro he; simp [he] at hχ2
  let H := Qaa q t
  have hHhalf : 1 / 2 ≤ H := by
    have hlog2 : 1 / 2 ≤ Real.log 2 := by
      have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at hh ⊢
      exact hh
    exact hlog2.trans ((Real.log_le_log (by norm_num)
      (by linarith [abs_nonneg t])).trans (QaH q t))
  have hH : 0 < H := lt_of_lt_of_le (by norm_num) hHhalf
  let delta := b / H
  have hd : 0 < delta := div_pos hb hH
  have hdsmall : delta ≤ 2 * b := by
    apply (div_le_iff₀ hH).mpr
    nlinarith
  have hd1 : delta < 1 := by linarith
  have hdelta0 : delta < delta0 := by linarith
  have hbeta1 : beta < 1 := by
    by_contra! h
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using h) hzero
  let eps := 1 - beta
  have he : 0 ≤ eps := by dsimp [eps]; linarith
  have heu : eps ≤ delta / 4 := by
    change 1 - (b / 4) / H ≤ beta at hbeta
    have heq : (b / 4) / H = (b / H) / 4 := by ring
    rw [heq] at hbeta
    dsimp only [eps, delta]
    linarith
  have hbetalow : 3 / 4 ≤ beta := by dsimp [eps] at heu; linarith
  have hc := (hchar q χ hχ t (1 + delta) (by linarith) (by linarith)).2
    beta hbetalow hbeta1.le hzero
  have hs0 := (hchar q (χ ^ 2) hχ2 (2 * t) (1 + delta)
    (by linarith) (by linarith)).1
  have hh := mul_le_mul_of_nonneg_left (QbN q t) hC.le
  have hs : (-deriv (DirichletCharacter.LFunction (χ ^ 2))
      ((1 + delta : ℝ) + Complex.I * ((2 * t : ℝ) : ℂ)) /
      DirichletCharacter.LFunction (χ ^ 2)
        ((1 + delta : ℝ) + Complex.I * ((2 * t : ℝ) : ℂ))).re ≤ 2 * C * H := by
    calc
      _ ≤ C * (2 * H) := hs0.trans hh
      _ = _ := by ring
  have hz := hzeta delta hd hdelta0
  have hp := QaZ χ (σ := 1 + delta) (by linarith) t
  have hpoint : ((1 + delta : ℝ) : ℂ) = (1 : ℂ) + (delta : ℂ) := by push_cast; rfl
  simp only [Erdos970.logDerivZeta, ← neg_div] at hz
  rw [← hpoint] at hz
  have hdist : 1 + delta - beta = delta + eps := by dsimp [eps]; ring
  rw [hdist] at hc
  have hcost : 3 * Z + 6 * C * H ≤ D * H := by
    have hZm := mul_nonneg hZ (show 0 ≤ 2 * H - 1 by linarith)
    have hdm : 0 ≤ (2 / delta0) * H := by positivity
    dsimp only [D]
    nlinarith
  have hpos : 0 ≤ 3 / delta + D * H - 4 / (delta + eps) := by
    have hm := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 3))
        (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4))) hs
    have hexp : 3 * (1 / delta + Z) +
        4 * (C * Qaa q t - 1 / (delta + eps)) + 2 * C * H =
        3 / delta + (3 * Z + 6 * C * H) - 4 / (delta + eps) := by
      dsimp only [H]
      ring
    rw [hexp] at hm
    have hbound := hp.trans hm
    linarith only [hbound, hcost]
  have hdeq : delta = 1 / (10 * D * H) := by
    change (1 / (10 * D)) / H = 1 / (10 * D * H)
    field_simp
  exact (not_lt_of_ge hpos) (Qa3 hD hH hdeq he heu)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
open scoped Classical
theorem QdU [Fact AtTwo] [Fact DiskBounds] : ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ t beta : ℝ, 1 - c / ((q : ℝ) ^ 2 * Qaa q t) ≤ beta →
      DirichletCharacter.LFunction χ ((beta : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨cH, hcH, T, hT, hhigh⟩ := QdV
  obtain ⟨cL, hcL, hlow⟩ := Qe1 T
  obtain ⟨cN, hcN, hnonreal⟩ := QdW
  let c := min cH (min cL cN)
  have hc : 0 < c := lt_min hcH (lt_min hcL hcN)
  refine ⟨c, hc, ?_⟩
  intro q _ χ hχ t beta hbeta
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq2 : 1 ≤ (q : ℝ) ^ 2 := by nlinarith
  have hH := QaC q t
  have hden : Qaa q t ≤ (q : ℝ) ^ 2 * Qaa q t := by
    nlinarith
  by_cases ht : T ≤ |t|
  · apply hhigh q χ hχ t beta ht
    have hd : c / ((q : ℝ) ^ 2 * Qaa q t) ≤ cH / Qaa q t :=
      (div_le_div_of_nonneg_right (min_le_left cH (min cL cN)) (by positivity)).trans
        (div_le_div_of_nonneg_left hcH.le hH hden)
    linarith
  by_cases hs : χ ^ 2 = 1
  · apply hlow q χ hχ hs t beta (le_of_not_ge ht)
    have hd := div_le_div_of_nonneg_right
      ((min_le_right cH (min cL cN)).trans (min_le_left cL cN))
      (by positivity : 0 ≤ (q : ℝ) ^ 2 * Qaa q t)
    linarith
  · apply hnonreal q χ hs t beta
    have hd : c / ((q : ℝ) ^ 2 * Qaa q t) ≤ cN / Qaa q t :=
      (div_le_div_of_nonneg_right
        ((min_le_right cH (min cL cN)).trans (min_le_right cL cN))
        (by positivity)).trans (div_le_div_of_nonneg_left hcN.le hH hden)
    linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
open scoped Classical
variable {q : ℕ} [NeZero q]
lemma Qd1 (χ : DirichletCharacter ℂ q) (t : ℝ)
    {rho : ℂ} (hrho : rho ∈ Qao χ t) :
    |(Qaf t rho).im| ≤ |t| + 2 := by
  have hn : ‖rho‖ ≤ 7 / 8 := by simpa using hrho.1
  have hi := (Complex.abs_im_le_norm rho).trans hn
  have he : (Qaf t rho).im = t + (3 / 2 : ℝ) * rho.im := by
    simp [Qaf, Complex.mul_im]
  rw [he]
  calc
    _ ≤ |t| + |(3 / 2 : ℝ) * rho.im| := abs_add_le _ _
    _ = |t| + (3 / 2 : ℝ) * |rho.im| := by rw [abs_mul]; norm_num
    _ ≤ _ := by linarith
lemma Qd2 (χ : DirichletCharacter ℂ q) (t : ℝ)
    {rho : ℂ} (hrho : rho ∈ Qao χ t) :
    |t| ≤ |(Qaf t rho).im| + 2 := by
  have hn : ‖rho‖ ≤ 7 / 8 := by simpa using hrho.1
  have hi := (Complex.abs_im_le_norm rho).trans hn
  have he : t = (Qaf t rho).im - (3 / 2 : ℝ) * rho.im := by
    simp [Qaf, Complex.mul_im]
  calc
    _ = |(Qaf t rho).im - (3 / 2 : ℝ) * rho.im| := congrArg abs he
    _ ≤ |(Qaf t rho).im| + |(3 / 2 : ℝ) * rho.im| := abs_sub _ _
    _ = |(Qaf t rho).im| + (3 / 2 : ℝ) * |rho.im| := by
      rw [abs_mul]; norm_num
    _ ≤ _ := by linarith
lemma Qd3 (χ : DirichletCharacter ℂ q) (t : ℝ)
    {rho : ℂ} (hrho : rho ∈ Qao χ t) :
    Qaa q (Qaf t rho).im ≤
      2 * Qaa q t := by
  have hh : Real.log (|(Qaf t rho).im| + 2) ≤
      2 * Real.log (|t| + 2) := by
    calc
      _ ≤ Real.log ((|t| + 2) ^ 2) := by
        apply Real.log_le_log (by positivity)
        have h := Qd1 χ t hrho
        nlinarith [abs_nonneg t, sq_nonneg (|t|)]
      _ = _ := by rw [Real.log_pow]; norm_num
  have hq : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast NeZero.pos q)
  rw [QaI, QaI]
  linarith
lemma Qei {c T : ℝ} (hc : 0 < c)
    (χ : DirichletCharacter ℂ q)
    (hfree : ∀ t beta : ℝ, T ≤ |t| →
      1 - c / Qaa q t ≤ beta →
        DirichletCharacter.LFunction χ ((beta : ℂ) + Complex.I * (t : ℂ)) ≠ 0)
    (t sigma : ℝ) (ht : T + 2 ≤ |t|)
    (hsigma : 1 - c / (4 * Qaa q t) ≤ sigma)
    {rho : ℂ} (hrho : rho ∈ Qao χ t) :
    c / (6 * Qaa q t) ≤ ‖Qah sigma - rho‖ := by
  let v := Qaf t rho
  have hzero : DirichletCharacter.LFunction χ ((v.re : ℂ) + Complex.I * (v.im : ℂ)) = 0 := by
    have he : (v.re : ℂ) + Complex.I * (v.im : ℂ) = v := by
      apply Complex.ext <;> simp
    rw [he]
    exact QbA χ t hrho
  have hvt : T ≤ |v.im| := by
    have hh := Qd2 χ t hrho
    change |t| ≤ |v.im| + 2 at hh
    linarith
  have hv : v.re < 1 - c / Qaa q v.im := by
    by_contra! h
    exact hfree v.im v.re hvt h hzero
  have hH := QaC q t
  have hvH := QaC q v.im
  have hlog := Qd3 χ t hrho
  have hinv : c / (2 * Qaa q t) ≤ c / Qaa q v.im :=
    div_le_div_of_nonneg_left hc.le hvH hlog
  have hgap : c / (4 * Qaa q t) ≤ sigma - v.re := by
    have he : c / (2 * Qaa q t) =
        2 * (c / (4 * Qaa q t)) := by ring
    rw [he] at hinv
    linarith
  have hre : (Qah sigma - rho).re =
      (2 / 3 : ℝ) * (sigma - v.re) := by
    dsimp [Qah, v, Qaf]
    simp only [Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]
    norm_num
    ring
  calc
    _ = (2 / 3 : ℝ) * (c / (4 * Qaa q t)) := by ring
    _ ≤ (2 / 3 : ℝ) * (sigma - v.re) := mul_le_mul_of_nonneg_left hgap (by norm_num)
    _ = (Qah sigma - rho).re := hre.symm
    _ ≤ |(Qah sigma - rho).re| := le_abs_self _
    _ ≤ _ := Complex.abs_re_le_norm _
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
open scoped Classical
lemma QdS (q : ℕ) [NeZero q] (t : ℝ) :
    1 / 2 ≤ Qaa q t := by
  have hlog : 1 / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  exact hlog.trans ((Real.log_le_log (by norm_num)
    (by linarith [abs_nonneg t])).trans (QaH q t))
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
open scoped Classical
theorem QdT [Fact AtTwo] [Fact DiskBounds] : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ t sigma : ℝ, 1 - c / ((q : ℝ) ^ 2 * Qaa q t) ≤ sigma →
      sigma ≤ 2 →
      DirichletCharacter.LFunction χ ((sigma : ℂ) + Complex.I * (t : ℂ)) ≠ 0 ∧
      ‖deriv (DirichletCharacter.LFunction χ) ((sigma : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((sigma : ℂ) + Complex.I * (t : ℂ))‖ ≤
          C * (q : ℝ) ^ 2 * Qaa q t ^ 2 := by
  obtain ⟨c0, hc0, hfree0⟩ := QdU
  let c := min c0 (1 / 4)
  have hc : 0 < c := lt_min hc0 (by norm_num)
  have hcsmall : c ≤ 1 / 4 := min_le_right _ _
  have hfree : ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ t beta : ℝ, 1 - c / ((q : ℝ) ^ 2 * Qaa q t) ≤ beta →
      DirichletCharacter.LFunction χ ((beta : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
    intro q _ χ hχ t beta hb
    apply hfree0 q χ hχ t beta
    have hd := div_le_div_of_nonneg_right (min_le_left c0 (1 / 4))
      (mul_nonneg (sq_nonneg (q : ℝ)) (QaC q t).le)
    linarith
  let P := 1 / Real.log ((15 / 16 : ℝ) / (7 / 8))
  have hP : 0 < P := by dsimp [P]; exact one_div_pos.mpr (Real.log_pos (by norm_num))
  let A := Real.log (4 * Qab) / Real.log 2 + 1
  have hA : 0 < A := by
    have hK : 1 ≤ Qab := by
      unfold Qab
      exact le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)
    have hlog : 0 ≤ Real.log (4 * Qab) := Real.log_nonneg (by linarith)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [A]
    positivity
  let C := A * (2 * Qad + 6 * P / c)
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hA (add_pos (mul_pos (by norm_num) QaB)
      (div_pos (mul_pos (by norm_num) hP) hc))
  refine ⟨c / 4, C, by positivity, hC, ?_⟩
  intro q _ χ hχ t sigma hsigma hsigma2
  let Q : ℝ := (q : ℝ) ^ 2
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith
  have hQ0 : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  let H := Qaa q t
  have hH : 0 < H := QaC q t
  have hHhalf : 1 / 2 ≤ H := QdS q t
  have hsigma' : 1 - c / (4 * Q * H) ≤ sigma := by
    change 1 - (c / 4) / (Q * H) ≤ sigma at hsigma
    convert! hsigma using 1; ring
  have hsmall : c / (4 * Q * H) ≤ 1 / 8 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * Q * H)).mpr
    nlinarith
  have hsigmalow : 7 / 8 ≤ sigma := by linarith
  have hne : DirichletCharacter.LFunction χ ((sigma : ℂ) + I * (t : ℂ)) ≠ 0 := by
    apply hfree q χ hχ t sigma
    have hi : c / (4 * Q * H) ≤ c / (Q * H) :=
      div_le_div_of_nonneg_left hc.le (by positivity) (by nlinarith)
    change 1 - c / (Q * H) ≤ sigma
    linarith
  refine ⟨hne, ?_⟩
  let z := Qah sigma
  have hz : ‖z‖ ≤ 3 / 4 := by
    rw [show z = Qah sigma from rfl, Qah,
      Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith
  have hp : DirichletCharacter.LFunction χ (Qaf t z) ≠ 0 := by
    rwa [QaE]
  have hn : Qac χ t z ≠ 0 :=
    div_ne_zero hp (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num))
  have hf : ∀ v beta : ℝ, (-2 : ℝ) ≤ |v| →
      1 - (c / Q) / Qaa q v ≤ beta →
      DirichletCharacter.LFunction χ ((beta : ℂ) + I * (v : ℂ)) ≠ 0 := by
    intro v beta _ hb
    apply hfree q χ hχ v beta
    change 1 - c / (Q * Qaa q v) ≤ beta
    convert! hb using 1; ring
  have hd : ∀ rho ∈ Qao χ t,
      c / (6 * Q * H) ≤ ‖z - rho‖ := by
    intro rho hrho
    have hh := Qei (div_pos hc hQ0) χ hf t sigma
      (by linarith [abs_nonneg t]) (by
        change 1 - (c / Q) / (4 * H) ≤ sigma
        convert! hsigma' using 1; ring) hrho
    convert! hh using 1; ring
  have he := QdX χ hχ t hz hn
    (show 0 < c / (6 * Q * H) by positivity) hd
  have hcoef : 0 ≤ Qad + P / (c / (6 * Q * H)) := by
    exact add_nonneg QaB.le (div_nonneg hP.le (by positivity))
  have hlog := mul_le_mul_of_nonneg_left (QbQ q t) hcoef
  have htotal := he.trans hlog
  have hrecip : P / (c / (6 * Q * H)) = (6 * P / c) * (Q * H) := by field_simp
  change _ ≤ (Qad + P / (c / (6 * Q * H))) * (A * H) at htotal
  rw [hrecip] at htotal
  have hlinear : H ≤ 2 * Q * H ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hlinear
    (mul_nonneg hA.le QaB.le)
  have htotal' : ‖deriv (Qac χ t) z /
      Qac χ t z‖ ≤ C * Q * H ^ 2 := by
    dsimp [C]
    nlinarith only [htotal, hmul]
  rw [Qba χ hχ t z hp, norm_mul,
    QaE] at htotal'
  norm_num at htotal'
  apply (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1 : ℝ) ≤ 3 / 2)).trans
  simpa only [norm_div] using htotal'
end TPC
end OAI
namespace OAI
namespace TPC
open Set
open scoped Classical
theorem QdM [Fact AtTwo] [Fact DiskBounds] : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ (t : ℝ) (Y X : ℕ), 1 ≤ Real.log (Y : ℝ) → Y ≤ X →
      (q : ℝ) ^ 2 * Qaa q t ^ 2 ≤ Real.log (Y : ℝ) →
      |(∑ p ∈ primesUpTo X \ primesUpTo Y, characterTwist χ t p / (p : ℂ)).re| ≤ C := by
  obtain ⟨c, C, hc, hC, hstrip⟩ := QdT
  refine ⟨24 + 20 * Qag + C,
    by linarith [QaN], ?_⟩
  intro q _ χ hχ t Y X hY hYX hheight
  have hYpos : (0 : ℝ) < Y :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg Y)).mp (by linarith))
  have hlog : Real.log (Y : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hYpos (by exact_mod_cast hYX)
  have hX : 1 ≤ Real.log (X : ℝ) := hY.trans hlog
  have hLX : 0 < Real.log (X : ℝ) := by linarith
  have hLY : 0 < Real.log (Y : ℝ) := by linarith
  have hh : Qaa q (-t) = Qaa q t := by
    simp [Qaa]
  have hbound : ∀ sigma ∈ Ico (1 + 1 / Real.log (X : ℝ)) (1 + 1 / Real.log (Y : ℝ)),
      ‖logDeriv (LSeries (fun n : ℕ => (χ n : ℂ))) ((sigma : ℂ) - (t : ℂ) * Complex.I)‖ ≤ C * Real.log (Y : ℝ) := by
    intro sigma hsigma
    have hsigma1 : 1 < sigma := by linarith [one_div_pos.mpr hLX, hsigma.1]
    have hsigma2 : sigma ≤ 2 := by
      have hi : 1 / Real.log (Y : ℝ) ≤ 1 := (div_le_iff₀ hLY).mpr (by linarith)
      linarith [hsigma.2]
    have hleft : 1 - c / ((q : ℝ) ^ 2 * Qaa q (-t)) ≤ sigma := by
      have hd : 0 ≤ c / ((q : ℝ) ^ 2 * Qaa q (-t)) :=
        div_nonneg hc.le (mul_nonneg (sq_nonneg (q : ℝ))
          (QaC q (-t)).le)
      linarith
    have hnorm := (hstrip q χ hχ (-t) sigma hleft hsigma2).2
    rw [hh] at hnorm
    have hpoint : (sigma : ℂ) + Complex.I * ((-t : ℝ) : ℂ) =
        (sigma : ℂ) - (t : ℂ) * Complex.I := by push_cast; ring
    rw [hpoint] at hnorm
    have hs : 1 < ((sigma : ℂ) - (t : ℂ) * Complex.I).re := by simpa using hsigma1
    rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs] at hnorm
    have hscale : C * (q : ℝ) ^ 2 * Qaa q t ^ 2 ≤ C * Real.log (Y : ℝ) := by
      calc
        _ = C * ((q : ℝ) ^ 2 * Qaa q t ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hheight hC.le
    exact hnorm.trans hscale
  have hr := QbK χ (NeZero.pos q) t hY hYX hC.le hbound
  have he := QbS χ t hY hX hYX
  have ht := abs_add_le
    ((∑ p ∈ primesUpTo X \ primesUpTo Y, characterTwist χ t p / (p : ℂ)).re -
      (Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1 + (1 / Real.log (X : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖ -
        Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1 + (1 / Real.log (Y : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖))
    (Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1 + (1 / Real.log (X : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖ -
      Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1 + (1 / Real.log (Y : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖)
  rw [sub_add_cancel] at ht
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical Topology
def ModFivePrime (one : Bool) (p : ℕ) : Prop :=
  p.Prime ∧ if one then p % 5 = 1 else p % 5 ≠ 1
noncomputable def modFiveDensity (one : Bool) : ℝ := if one then 1 / 4 else 3 / 4
noncomputable def QaW (one : Bool) (p : ℕ) : ℝ :=
  if ModFivePrime one p then Real.log p else 0
noncomputable def modFiveTheta (one : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ Icc 0 ⌊x⌋₊, QaW one p
def QaM : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
    |modFiveTheta one x - modFiveDensity one * x| ≤
      C * x * Real.exp (-c * Real.sqrt (Real.log x))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qaj (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, c n
theorem Qcu (c : ℕ → ℝ) (α a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) - α * (∫ t in a..b, f t) =
      f b * (Qaj c b - α * b) -
      f a * (Qaj c a - α * a) -
      ∫ t in a..b, deriv f t * (Qaj c t - α * t) := by
  have hfc : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hfi : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    hdf.intervalIntegrable_of_Icc hab
  have hdmain : IntervalIntegrable (fun t => deriv f t * t) volume a b :=
    hdfi.mul_continuousOn continuous_id.continuousOn
  have hsum : IntervalIntegrable
      (fun t => deriv f t * Qaj c t) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact integrableOn_mul_sum_Icc c ha
      (hdf.integrableOn_Icc)
  have hAbel := sum_mul_eq_sub_sub_integral_mul c ha hab hf hdf.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab] at hAbel
  change (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) =
    f b * Qaj c b - f a * Qaj c a -
      ∫ t in a..b, deriv f t * Qaj c t at hAbel
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun x hx => (hf x (by simpa [Set.uIcc_of_le hab] using hx)).hasDerivAt)
    (fun x (_ : x ∈ Set.uIcc a b) => hasDerivAt_id x) hdfi intervalIntegrable_const
  simp only [id_eq] at hparts
  have hsplit : (∫ t in a..b, deriv f t * t + f t * 1) =
      (∫ t in a..b, deriv f t * t) + ∫ t in a..b, f t := by
    simp only [mul_one]
    exact intervalIntegral.integral_add hdmain hfi
  rw [hsplit] at hparts
  have herr : (∫ t in a..b, deriv f t * (Qaj c t - α * t)) =
      (∫ t in a..b, deriv f t * Qaj c t) -
        α * (∫ t in a..b, deriv f t * t) := by
    simp only [mul_sub, show ∀ t, deriv f t * (α * t) = α * (deriv f t * t) by
      intro t; ring]
    rw [intervalIntegral.integral_sub hsum (hdmain.const_mul α),
      intervalIntegral.integral_const_mul]
  rw [herr, hAbel]
  linear_combination -α * hparts
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qcy (c x : ℝ) (hc : 0 < c) (hx : 1 < x) :
    Real.exp (-c * Real.sqrt (Real.log x)) ≤ 24 / (c ^ 4 * Real.log x ^ 2) := by
  have hl : 0 < Real.log x := Real.log_pos hx
  have hsq := Real.sq_sqrt hl.le
  have hpow : (c * Real.sqrt (Real.log x)) ^ 4 = c ^ 4 * Real.log x ^ 2 := by
    calc
      _ = c ^ 4 * ((Real.sqrt (Real.log x)) ^ 2) ^ 2 := by ring
      _ = _ := by rw [hsq]
  have he := Real.pow_div_factorial_le_exp (c * Real.sqrt (Real.log x))
    (mul_nonneg hc.le (Real.sqrt_nonneg (Real.log x))) 4
  norm_num at he
  rw [hpow] at he
  have hmul := mul_le_mul_of_nonneg_right he
    (Real.exp_pos (-c * Real.sqrt (Real.log x))).le
  have hexp : Real.exp (c * Real.sqrt (Real.log x)) *
      Real.exp (-c * Real.sqrt (Real.log x)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [hexp] at hmul
  apply (le_div_iff₀ (by positivity : 0 < c ^ 4 * Real.log x ^ 2)).mpr
  nlinarith [hmul]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def reciprocalLog (x : ℝ) : ℝ := x⁻¹ / Real.log x
lemma Qbj {x : ℝ} (hx : 1 < x) :
    HasDerivAt reciprocalLog
      (-(Real.log x + 1) / (x ^ 2 * Real.log x ^ 2)) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hl0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hh := (hasDerivAt_inv hx0).div (Real.hasDerivAt_log hx0) hl0
  convert! hh using 1
  · field_simp
    ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
theorem Qfz (c : ℕ → ℝ) (α K F D a b : ℝ)
    (hK : 0 ≤ K) (hF : 0 ≤ F) (hD : 0 ≤ D)
    (ha : Real.exp 1 ≤ a) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hsize : ∀ x ∈ Set.Icc a b, |f x| ≤ F / x)
    (hdsize : ∀ x ∈ Set.Icc a b, |deriv f x| ≤ D / x ^ 2)
    (hE : ∀ x ∈ Set.Icc a b,
      |Qaj c x - α * x| ≤ K * x / Real.log x ^ 2) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) - α * (∫ x in a..b, f x)| ≤
      (2 * F + D) * K / Real.log a := by
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le ha
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hb1 : 1 < b := ha1.trans_le hab
  have hla : 1 ≤ Real.log a := by simpa using Real.log_le_log (Real.exp_pos 1) ha
  have hlap : 0 < Real.log a := Real.log_pos ha1
  have hxp (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 < x := ha0.trans_le hx.1
  have hlx (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 ≤ Real.log x :=
    hla.trans (Real.log_le_log ha0 hx.1)
  have hln (x : ℝ) (hx : x ∈ Set.Icc a b) : Real.log x ≠ 0 :=
    (zero_lt_one.trans_le (hlx x hx)).ne'
  have hbound (x : ℝ) (hx : x ∈ Set.Icc a b) :
      |f x * (Qaj c x - α * x)| ≤ F * K / Real.log a := by
    have hx0 := hxp x hx
    have hl0 := hln x hx
    rw [abs_mul]
    calc
      _ ≤ (F / x) * (K * x / Real.log x ^ 2) :=
        mul_le_mul (hsize x hx) (hE x hx) (abs_nonneg _) (by positivity)
      _ = F * K / Real.log x ^ 2 := by field_simp
      _ ≤ F * K / Real.log a := by
        apply div_le_div_of_nonneg_left (mul_nonneg hF hK) hlap
        have hm := Real.log_le_log ha0 hx.1
        nlinarith [sq_nonneg (Real.log x - 1), hlx x hx]
  have hderror (x : ℝ) (hx : x ∈ Set.Icc a b) :
      |deriv f x * (Qaj c x - α * x)| ≤
        (D * K) * (x⁻¹ / Real.log x ^ 2) := by
    have hx0 := hxp x hx
    have hl0 := hln x hx
    rw [abs_mul]
    calc
      _ ≤ (D / x ^ 2) * (K * x / Real.log x ^ 2) :=
        mul_le_mul (hdsize x hx) (hE x hx) (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hclog : ContinuousOn Real.log (Set.Icc a b) :=
    fun x hx => (Real.continuousAt_log (hxp x hx).ne').continuousWithinAt
  have hg : IntervalIntegrable (fun x : ℝ => (D * K) * (x⁻¹ / Real.log x ^ 2)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    exact ((continuousOn_id.inv₀ (fun x hx => (hxp x hx).ne')).div
      (hclog.pow 2) (fun x hx => pow_ne_zero 2 (hln x hx))).const_mul (D * K)
  have hi : |∫ x in a..b, deriv f x * (Qaj c x - α * x)| ≤
      D * K / Real.log a := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall (fun x hx => by
        rw [Real.norm_eq_abs]
        exact hderror x ⟨hx.1.le, hx.2⟩)) hg
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_inv_div_log_sq ha1 hb1] at hh
    apply hh.trans
    have hbnonneg : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr (Real.log_pos hb1).le
    simp only [div_eq_mul_inv]
    nlinarith [mul_nonneg (mul_nonneg hD hK) hbnonneg]
  rw [Qcu c α a b ha0.le hab f hf hdf]
  calc
    _ ≤ |f b * (Qaj c b - α * b)| +
        |f a * (Qaj c a - α * a)| +
        |∫ t in a..b, deriv f t * (Qaj c t - α * t)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) (le_refl _))
    _ ≤ F * K / Real.log a + F * K / Real.log a + D * K / Real.log a :=
      add_le_add (add_le_add (hbound b ⟨hab, le_rfl⟩) (hbound a ⟨le_rfl, hab⟩)) hi
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qak (t x : ℝ) : ℝ :=
  (1 - Real.cos (t * Real.log x)) * reciprocalLog x
lemma Qfq {x : ℝ} (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    |reciprocalLog x| ≤ 1 / x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl0 : 0 < Real.log x := zero_lt_one.trans_le hl
  unfold reciprocalLog
  rw [abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ hl0).mpr
  have hh := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hx0.le)
  simpa only [mul_one, one_div] using hh
lemma Qfp {x : ℝ} (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    |deriv reciprocalLog x| ≤ 2 / x ^ 2 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl0 : 0 < Real.log x := zero_lt_one.trans_le hl
  rw [(Qbj hx).deriv, abs_div, abs_neg,
    abs_of_pos (by positivity : 0 < Real.log x + 1),
    abs_of_pos (by positivity : 0 < x ^ 2 * Real.log x ^ 2)]
  calc
    _ ≤ (2 * Real.log x ^ 2) / (x ^ 2 * Real.log x ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (Real.log x - 1)]
    _ = _ := by field_simp
lemma Qci (t x : ℝ) (hx : 1 < x) :
    HasDerivAt (Qak t)
      ((t * Real.sin (t * Real.log x) / x) * reciprocalLog x +
        (1 - Real.cos (t * Real.log x)) * deriv reciprocalLog x) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hg := ((Real.hasDerivAt_cos (t * Real.log x)).comp x
    ((Real.hasDerivAt_log hx0).const_mul t)).const_sub 1
  have hh := hg.mul (Qbj hx)
  convert! hh using 1
  · rw [(Qbj hx).deriv]
    simp only [div_eq_mul_inv, Function.comp_def]
    ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qbq (t x : ℝ) (hx : 1 < x)
    (hl : 1 ≤ Real.log x) :
    |Qak t x| ≤ 2 / x ∧
      |deriv (Qak t) x| ≤ (|t| + 4) / x ^ 2 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hg : |1 - Real.cos (t * Real.log x)| ≤ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.neg_one_le_cos (t * Real.log x)]
  have hs : |t * Real.sin (t * Real.log x) / x| ≤ |t| / x := by
    rw [abs_div, abs_mul, abs_of_pos hx0]
    apply div_le_div_of_nonneg_right _ hx0.le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.abs_sin_le_one (t * Real.log x)) (abs_nonneg t)
  have hrec := Qfq hx hl
  have hdrec := Qfp hx hl
  constructor
  · unfold Qak
    rw [abs_mul]
    calc
      _ ≤ 2 * (1 / x) := mul_le_mul hg hrec (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  · rw [(Qci t x hx).deriv]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (|t| / x) * (1 / x) + 2 * (2 / x ^ 2) :=
        add_le_add (mul_le_mul hs hrec (abs_nonneg _) (by positivity))
          (mul_le_mul hg hdrec (abs_nonneg _) (by norm_num))
      _ = _ := by ring
theorem QcC (c : ℕ → ℝ) (α K a b t : ℝ)
    (hK : 0 ≤ K) (ha : Real.exp 1 ≤ a) (hab : a ≤ b)
    (hE : ∀ x ∈ Set.Icc a b,
      |Qaj c x - α * x| ≤ K * x / Real.log x ^ 2) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Qak t n * c n) -
      α * (∫ x in a..b, Qak t x)| ≤
        (8 + |t|) * K / Real.log a := by
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le ha
  have hx1 (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 < x := ha1.trans_le hx.1
  have hl (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 ≤ Real.log x := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (ha.trans hx.1)
  have hh := Qfz c α K 2 (|t| + 4) a b hK (by norm_num)
    (by positivity) ha hab (Qak t)
    (fun x hx => (Qci t x (hx1 x hx)).differentiableAt)
    (fun x hx => ?_)
    (fun x hx => (Qbq t x (hx1 x hx) (hl x hx)).1)
    (fun x hx => (Qbq t x (hx1 x hx) (hl x hx)).2) hE
  · convert! hh using 1
    ring
  · have hxn : x ≠ 0 := (zero_lt_one.trans (hx1 x hx)).ne'
    have hln : Real.log x ≠ 0 := (Real.log_pos (hx1 x hx)).ne'
    have hc : ContDiffAt ℝ 2 (Qak t) x := by
      unfold Qak reciprocalLog
      fun_prop (disch := assumption)
    exact (hc.derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qax (n : ℕ) : ℝ :=
  if n.Prime then Real.log n else 0
lemma QcH (n : ℕ) :
    Qax n = QaW true n + QaW false n := by
  by_cases hn : n.Prime <;> by_cases hr : n % 5 = 1 <;>
    simp [Qax, QaW, ModFivePrime, hn, hr]
lemma QcM (x : ℝ) :
    Qaj Qax x = modFiveTheta true x + modFiveTheta false x := by
  unfold Qaj modFiveTheta
  simp_rw [QcH, sum_add_distrib]
theorem QaM.QcL (hP : QaM) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ a x : ℝ, 2 ≤ a → a ≤ x →
      |Qaj Qax x - x| ≤
        (K * Real.exp (-c * Real.sqrt (Real.log a))) * x / Real.log x ^ 2 := by
  obtain ⟨c, C, hc, hC, htheta⟩ := hP
  refine ⟨c / 2, 48 * C / (c / 2) ^ 4, by positivity, by positivity, ?_⟩
  intro a x ha hax
  have hx : 2 ≤ x := ha.trans hax
  have hxp : 0 < x := by linarith
  have hap : 0 < a := by linarith
  have hx1 : 1 < x := by linarith
  have hsum : |Qaj Qax x - x| ≤
      2 * C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [QcM]
    have he : modFiveTheta true x + modFiveTheta false x - x =
        (modFiveTheta true x - modFiveDensity true * x) +
          (modFiveTheta false x - modFiveDensity false * x) := by
      norm_num [modFiveDensity]
      ring
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add (htheta true x hx)
      (htheta false x hx)).trans_eq (by ring))
  have hhalf : 0 < c / 2 := by positivity
  have hpoly := Qcy (c / 2) x hhalf hx1
  have hmono : Real.exp (-(c / 2) * Real.sqrt (Real.log x)) ≤
      Real.exp (-(c / 2) * Real.sqrt (Real.log a)) := by
    apply Real.exp_le_exp.mpr
    have hs := Real.sqrt_le_sqrt (Real.log_le_log hap hax)
    nlinarith
  have hexp : Real.exp (-c * Real.sqrt (Real.log x)) =
      Real.exp (-(c / 2) * Real.sqrt (Real.log x)) *
        Real.exp (-(c / 2) * Real.sqrt (Real.log x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply hsum.trans
  rw [hexp]
  have hb := mul_le_mul hpoly hmono (Real.exp_pos _).le (by positivity)
  have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * C * x by positivity)
  convert! hh using 1
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
open scoped Classical
lemma QcP (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in a..b, (y ^ 2)⁻¹) = a⁻¹ - b⁻¹ := by
  have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => -y⁻¹) ((y ^ 2)⁻¹) y := by
    intro y hy
    have hy' : y ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hy
    have hy0 : y ≠ 0 := (ha.trans_le hy'.1).ne'
    convert! (hasDerivAt_inv hy0).neg using 1
    simp
  have hc : ContinuousOn (fun y : ℝ => (y ^ 2)⁻¹) (Set.Icc a b) := by
    intro y hy
    have hy0 : y ≠ 0 := (ha.trans_le hy.1).ne'
    exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hy0)).continuousWithinAt
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hc.intervalIntegrable_of_Icc hab)
  linarith
lemma cosine_log_tail (T a b : ℝ) (hT : 0 < T) (ha : 0 < a) (hab : a ≤ b)
    (hTa : 1 ≤ T * a) :
    |∫ y in a..b, Real.cos (T * y) / y| ≤ 3 := by
  have hb : 0 < b := ha.trans_le hab
  have hpos (y : ℝ) (hy : y ∈ Set.Icc a b) : 0 < y := ha.trans_le hy.1
  have hu (y : ℝ) : HasDerivAt (fun y => Real.sin (T * y) / T) (Real.cos (T * y)) y := by
    have hh := ((Real.hasDerivAt_sin (T * y)).comp y ((hasDerivAt_id y).const_mul T)).div_const T
    convert! hh using 1
    · field_simp
  have hv (y : ℝ) (hy : y ∈ Set.uIcc a b) :
      HasDerivAt (fun y : ℝ => y⁻¹) (-(y ^ 2)⁻¹) y := by
    apply hasDerivAt_inv
    have hy' : y ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hy
    exact (ha.trans_le hy'.1).ne'
  have hcos : IntervalIntegrable (fun y => Real.cos (T * y) / y) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    exact (by fun_prop (disch := exact (hpos y hy).ne') :
      ContinuousAt (fun y => Real.cos (T * y) / y) y).continuousWithinAt
  have htail : IntervalIntegrable (fun y => Real.sin (T * y) / (T * y ^ 2)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    have hy0 := (hpos y hy).ne'
    exact (by fun_prop (disch := positivity) :
      ContinuousAt (fun y => Real.sin (T * y) / (T * y ^ 2)) y).continuousWithinAt
  have hvin : IntervalIntegrable (fun y : ℝ => -(y ^ 2)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    exact (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (hpos y hy).ne')).neg).continuousWithinAt
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun y (_ : y ∈ Set.uIcc a b) => hu y) hv
    ((by fun_prop : Continuous (fun y => Real.cos (T * y))).intervalIntegrable a b) hvin
  have heq : (∫ y in a..b, Real.cos (T * y) / y) -
      (∫ y in a..b, Real.sin (T * y) / (T * y ^ 2)) =
      Real.sin (T * b) / (T * b) - Real.sin (T * a) / (T * a) := by
    rw [← intervalIntegral.integral_sub hcos htail]
    convert! hparts using 1
    · apply intervalIntegral.integral_congr
      intro y _
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · field_simp
  have hendpoint (y : ℝ) (hy : a ≤ y) : |Real.sin (T * y) / (T * y)| ≤ 1 := by
    have hy0 : 0 < y := ha.trans_le hy
    rw [abs_div, abs_of_pos (mul_pos hT hy0)]
    apply (div_le_one (mul_pos hT hy0)).mpr
    exact (Real.abs_sin_le_one _).trans (hTa.trans (mul_le_mul_of_nonneg_left hy hT.le))
  have hg : IntervalIntegrable (fun y : ℝ => T⁻¹ * (y ^ 2)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    exact (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (hpos y hy).ne')).const_mul _).continuousWithinAt
  have hi : |∫ y in a..b, Real.sin (T * y) / (T * y ^ 2)| ≤ 1 := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun y : ℝ => Real.sin (T * y) / (T * y ^ 2))
      (g := fun y : ℝ => T⁻¹ * (y ^ 2)⁻¹) hab
      (Filter.Eventually.of_forall (fun y hy => by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hT (sq_pos_of_pos (hpos y ⟨hy.1.le, hy.2⟩)))]
        calc
          _ ≤ 1 / (T * y ^ 2) := div_le_div_of_nonneg_right (Real.abs_sin_le_one _)
            (mul_nonneg hT.le (sq_nonneg y))
          _ = _ := by simp [div_eq_mul_inv, mul_inv_rev, mul_comm])) hg
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, QcP a b ha hab] at hh
    have hsmall : T⁻¹ * a⁻¹ ≤ 1 := by
      rw [← mul_inv_rev]
      exact (inv_le_one₀ (mul_pos ha hT)).mpr (by nlinarith)
    have hnonneg : 0 ≤ T⁻¹ * b⁻¹ := by positivity
    nlinarith
  have htriangle := abs_sub (Real.sin (T * b) / (T * b)) (Real.sin (T * a) / (T * a))
  have htriangle' := abs_add_le
    (Real.sin (T * b) / (T * b) - Real.sin (T * a) / (T * a))
    (∫ y in a..b, Real.sin (T * y) / (T * y ^ 2))
  have hformula : (∫ y in a..b, Real.cos (T * y) / y) =
      (Real.sin (T * b) / (T * b) - Real.sin (T * a) / (T * a)) +
      (∫ y in a..b, Real.sin (T * y) / (T * y ^ 2)) := by linarith
  rw [hformula]
  linarith [hendpoint a le_rfl, hendpoint b hab]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma QcD (a b : ℝ) :
    mrtPrimeBand a b = (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
  ext p
  simp only [mrtPrimeBand, sievePrimesUpTo, mem_sdiff, mem_filter, mem_Iic, mem_Ioc]
  by_cases hp : p.Prime <;> simp only [hp, and_true, and_false, not_false_eq_true]
  omega
lemma QcJ (a b t : ℝ) :
    (∑ p ∈ mrtPrimeBand a b, (1 - Real.cos (t * Real.log p)) / p) =
      ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Qak t n * Qax n := by
  rw [QcD, sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hp : n.Prime
  · rw [if_pos hp, Qax, if_pos hp]
    have hl : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    unfold Qak reciprocalLog
    field_simp
  · simp [Qax, hp]
theorem QaM.QcI (hP : QaM) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ a b t : ℝ, Real.exp 1 ≤ a → a ≤ b →
      |(∑ p ∈ mrtPrimeBand a b, (1 - Real.cos (t * Real.log p)) / p) -
        (∫ x in a..b, Qak t x)| ≤
          (8 + |t|) * K * Real.exp (-c * Real.sqrt (Real.log a)) / Real.log a := by
  obtain ⟨c, K, hc, hK, htail⟩ := hP.QcL
  refine ⟨c, K, hc, hK, ?_⟩
  intro a b t ha hab
  have ha2 : 2 ≤ a := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hh := QcC Qax 1
    (K * Real.exp (-c * Real.sqrt (Real.log a))) a b t (by positivity) ha hab
    (fun x hx => by simpa only [one_mul] using htail a x ha2 hx.1)
  rw [← QcJ, one_mul] at hh
  convert! hh using 1
  ring
lemma QcB (a b t : ℝ) (ha : 1 < a) (hab : a ≤ b) :
    (∫ x in a..b, Qak t x) =
      ∫ y in Real.log a..Real.log b, (1 - Real.cos (t * y)) / y := by
  have hxp (x : ℝ) (hx : x ∈ Set.uIcc a b) : 0 < x := by
    rw [Set.uIcc_of_le hab] at hx
    exact (zero_lt_one.trans ha).trans_le hx.1
  have hd (x : ℝ) (hx : x ∈ Set.uIcc a b) := Real.hasDerivAt_log (hxp x hx).ne'
  have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc a b) :=
    continuousOn_id.inv₀ (fun x hx => (hxp x hx).ne')
  have hg : ContinuousOn (fun y : ℝ => (1 - Real.cos (t * y)) / y)
      (Real.log '' Set.uIcc a b) := by
    rintro y ⟨x, hx, rfl⟩
    have hx' : a ≤ x := by rw [Set.uIcc_of_le hab] at hx; exact hx.1
    have hn : Real.log x ≠ 0 := (Real.log_pos (ha.trans_le hx')).ne'
    exact (by fun_prop (disch := assumption) :
      ContinuousAt (fun y : ℝ => (1 - Real.cos (t * y)) / y) (Real.log x)).continuousWithinAt
  rw [← intervalIntegral.integral_comp_mul_deriv' hd hc hg]
  apply intervalIntegral.integral_congr
  intro x _
  unfold Qak reciprocalLog
  simp only [Function.comp_def, div_eq_mul_inv]
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
open scoped BigOperators Classical
theorem Qc1 [Fact Theta5] : QaM := Fact.out (p := Theta5)
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
def Qbm : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ u : ℝ, (Real.log X)^20 ≤ |u| → |u| ≤ 2*X →
    (1/10:ℝ)*Real.log (Real.log X) ≤
      ∑ p ∈ primesUpTo X, (1-|Real.cos (u*Real.log (p:ℝ)/2)|)/(p:ℝ)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qaq (a : ℝ) (X : ℕ) : ℕ :=
  ⌊Real.exp ((Real.log (X:ℝ))^a)⌋₊
lemma Qfi (x : ℝ) :
    sievePrimesUpTo x=primesUpTo ⌊x⌋₊ := by
  ext p
  simp only [sievePrimesUpTo,primesUpTo,mem_filter,mem_Iic,mem_range,Nat.lt_succ_iff]
lemma Qb9 (a : ℝ) (X : ℕ) :
    Qaw a X=primesUpTo X \ primesUpTo (Qaq a X) := by
  rw [Qaw,mrtPrimeBand,Qa5,Qfi]
  rfl
theorem Qb7 {a : ℝ} (ha : 0< a) (ha1 : a≤1) :
    ∀ᶠ X : ℕ in atTop, 1≤ Real.log (Qaq a X:ℝ) ∧
      Qaq a X≤ X := by
  have hlog : Tendsto (fun X:ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun X:ℕ => Real.exp ((Real.log (X:ℝ))^a)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop ha).comp hlog)
  filter_upwards [hlog.eventually (eventually_ge_atTop (1:ℝ)),
    hexp.eventually (eventually_ge_atTop (Real.exp 1+1))] with X hL hE
  have hX0 : (0:ℝ)< X :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg X)).mp (by linarith))
  have hf : Real.exp 1<(Qaq a X:ℝ) := by
    have hh := Nat.lt_floor_add_one (Real.exp ((Real.log (X:ℝ))^a))
    change _<(⌊Real.exp ((Real.log (X:ℝ))^a)⌋₊:ℝ)
    linarith
  have hf0 : (0:ℝ)< Qaq a X := (Real.exp_pos 1).trans hf
  refine ⟨?_,?_⟩
  · have hh := Real.strictMonoOn_log (Real.exp_pos 1) hf0 hf
    rw [Real.log_exp] at hh
    exact hh.le
  · have hp : Real.exp ((Real.log (X:ℝ))^a)≤(X:ℝ) := by
      calc
        _ ≤ Real.exp (Real.log (X:ℝ)) :=
          Real.exp_le_exp.mpr (Real.rpow_le_self_of_one_le hL ha1)
        _ = _ := Real.exp_log hX0
    have hh := (Nat.floor_le ((Real.exp_pos ((Real.log (X:ℝ))^a)).le)).trans hp
    exact_mod_cast hh
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
open scoped Classical
lemma Qb8 {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop,
      (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ a ≤
        Real.log (Qaq a X : ℝ) := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp := ((tendsto_rpow_atTop ha).comp hlog).eventually
    (eventually_ge_atTop (max 2 (2 * Real.log 2)))
  filter_upwards [hp] with X hX
  let A := (Real.log (X : ℝ)) ^ a
  have hA : 2 ≤ A := (le_max_left _ _).trans hX
  have hAl : 2 * Real.log 2 ≤ A := (le_max_right _ _).trans hX
  have hE : 2 ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
  have hf : Real.exp A / 2 ≤ (Qaq a X : ℝ) := by
    have hh := Nat.lt_floor_add_one (Real.exp A)
    change Real.exp A / 2 ≤ (⌊Real.exp A⌋₊ : ℝ)
    linarith
  have hf0 : 0 < (Qaq a X : ℝ) :=
    (div_pos (Real.exp_pos A) (by norm_num)).trans_le hf
  have hh := Real.log_le_log (div_pos (Real.exp_pos A) (by norm_num)) hf
  rw [Real.log_div (Real.exp_pos A).ne' (by norm_num), Real.log_exp] at hh
  change (1 / 2 : ℝ) * A ≤ _
  linarith
lemma Qeb {q : ℕ} [NeZero q] {L t : ℝ}
    (hL : 1 ≤ L) (hq : (q : ℝ) ≤ L ^ (1 / 125 : ℝ))
    (ht : |t| ≤ Real.exp (L ^ (1 / 3 : ℝ)))
    (hlog : Real.log L ≤ L ^ (1 / 3 : ℝ))
    (hthree : Real.log 3 ≤ L ^ (1 / 3 : ℝ)) :
    Qaa q t ≤ 3 * L ^ (1 / 3 : ℝ) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hqp : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hlogq := Real.log_le_log hqp hq
  rw [Real.log_rpow hL0] at hlogq
  have hE : 1 ≤ Real.exp (L ^ (1 / 3 : ℝ)) :=
    Real.one_le_exp (Real.rpow_nonneg hL0.le _)
  have he : |t| + 2 ≤ 3 * Real.exp (L ^ (1 / 3 : ℝ)) := by linarith
  have hl := Real.log_le_log (by positivity : 0 < |t| + 2) he
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hl
  rw [QaI]
  have hpow : 0 ≤ L ^ (1 / 3 : ℝ) := Real.rpow_nonneg hL0.le _
  linarith
lemma Qec : ∀ᶠ L : ℝ in atTop,
    ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ L ^ (1 / 125 : ℝ) →
    ∀ t : ℝ, |t| ≤ Real.exp (L ^ (1 / 3 : ℝ)) →
      (q : ℝ) ^ 2 * Qaa q t ^ 2 ≤ (1 / 2 : ℝ) * L ^ (3 / 4 : ℝ) := by
  have hl := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hp := (tendsto_rpow_atTop (show (0 : ℝ) < 101 / 1500 by norm_num)).eventually
    (eventually_ge_atTop (18 : ℝ))
  have hthree := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually
    (eventually_ge_atTop (Real.log 3))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hl, hp, hthree] with L hL hl hp hthree
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hL0 _), one_mul] at hl
  intro q _ hq t ht
  have hh := Qeb hL hq ht hl hthree
  have hH := (QaC q t).le
  have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hm := mul_le_mul (pow_le_pow_left₀ hq0 hq 2) (pow_le_pow_left₀ hH hh 2)
    (sq_nonneg _) (by positivity : 0 ≤ (L ^ (1 / 125 : ℝ)) ^ 2)
  have h₁ : (L ^ (1 / 125 : ℝ)) ^ 2 = L ^ (2 / 125 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have h₂ : (L ^ (1 / 3 : ℝ)) ^ 2 = L ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have he : (L ^ (1 / 125 : ℝ)) ^ 2 * (3 * L ^ (1 / 3 : ℝ)) ^ 2 =
      9 * L ^ (256 / 375 : ℝ) := by
    calc
      _ = 9 * (L ^ (2 / 125 : ℝ) * L ^ (2 / 3 : ℝ)) := by rw [mul_pow, h₁, h₂]; ring
      _ = _ := by rw [← Real.rpow_add hL0]; norm_num
  rw [he] at hm
  have hmul := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hL0.le (256 / 375))
  have hsum : L ^ (101 / 1500 : ℝ) * L ^ (256 / 375 : ℝ) = L ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hL0]
    norm_num
  rw [hsum] at hmul
  linarith
theorem Qex [Fact AtTwo] [Fact DiskBounds] : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ,
        |t| ≤ Real.exp ((Real.log (X : ℝ)) ^ (1 / 3 : ℝ)) →
        |(∑ p ∈ Qap X, characterTwist χ t p / (p : ℂ)).re| ≤ C := by
  obtain ⟨C, hC, htail⟩ := QdM
  refine ⟨C, hC, ?_⟩
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually Qec,
    Qb8 (show (0 : ℝ) < 3 / 4 by norm_num),
    Qb7 (show (0 : ℝ) < 3 / 4 by norm_num) (by norm_num)]
    with X hcost hlower hcut
  intro q hq hqX χ hχ t ht
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  change |(∑ p ∈ Qaw (3 / 4) X, characterTwist χ t p / (p : ℂ)).re| ≤ C
  rw [Qb9]
  exact htail q χ hχ t _ _ hcut.1 hcut.2 ((hcost q hqX t ht).trans hlower)
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
open scoped Classical
lemma Qdv {X t : ℝ} (hX : 1 ≤ X)
    (hL : Real.log 15 ≤ Real.log X) (ht : |t| ≤ 6 * X) :
    mrtVKLog (2 * t) ≤ 2 * Real.log X := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hh : |2 * t| + 3 ≤ 15 * X := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hl := Real.log_le_log (by positivity : 0 < |2 * t| + 3) hh
  rw [Real.log_mul (by norm_num) hX0.ne'] at hl
  exact hl.trans (by linarith)
lemma Qdy {q : ℕ} [NeZero q] {L t : ℝ}
    (hL : 0 < L) (hlogL : 1 ≤ Real.log L)
    (hq : (q : ℝ) ≤ L ^ (1 / 125 : ℝ))
    (hH : mrtVKLog (2 * t) ≤ 2 * L) :
    mrtVKWeight q (2 * t) ≤ 4 * Real.log L := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hlogq := Real.log_le_log hq0 hq
  rw [Real.log_rpow hL] at hlogq
  have hlogH := Real.log_le_log (mrt_VKLog_pos (2 * t)) hH
  rw [Real.log_mul (by norm_num) hL.ne'] at hlogH
  have htwo : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact hh
  unfold mrtVKWeight
  linarith
lemma Qdw {a : ℝ} (ha : (2 / 3 : ℝ) < a) :
    ∀ᶠ L : ℝ in atTop,
      512 * (Real.log L) ^ 2 * L ^ (2 / 3 : ℝ) ≤ (1 / 2 : ℝ) * L ^ a := by
  let ε := (a - 2 / 3) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hs := (isLittleO_log_rpow_atTop hε).bound (show (0 : ℝ) < 1 / 32 by norm_num)
  filter_upwards [hs, eventually_ge_atTop (1 : ℝ)] with L hs hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hL0 _)] at hs
  have hp : (L ^ ε) ^ 2 * L ^ (2 / 3 : ℝ) = L ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
    congr 1
    dsimp [ε]
    ring
  calc
    _ ≤ 512 * (((1 / 32 : ℝ) * L ^ ε) ^ 2) * L ^ (2 / 3 : ℝ) := by
      gcongr
      exact Real.log_nonneg hL
    _ = (1 / 2 : ℝ) * ((L ^ ε) ^ 2 * L ^ (2 / 3 : ℝ)) := by ring
    _ = _ := by rw [hp]
theorem Qdx {a : ℝ} (ha : (2 / 3 : ℝ) < a) (_ha1 : a ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
      ∀ t : ℝ, |t| ≤ 6 * X → 1 ≤ mrtVKLog (2 * t) →
        (1 / Real.log (Qaq a X : ℝ) ≤ mrtVKRadius (2 * t) / 16) ∧
        ((mrtVKWeight q (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) ≤
          Real.log (Qaq a X : ℝ)) := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloga : 0 < a := lt_trans (by norm_num : (0 : ℝ) < 2 / 3) ha
  filter_upwards [hlog.eventually (Qdw ha),
    hlog.eventually (eventually_ge_atTop (max (Real.exp 1) (Real.log 15))),
    Qb8 hloga,
    eventually_ge_atTop (1 : ℕ)] with X hdecay hL hcut hX
  intro q _ hq t ht hH
  let L := Real.log (X : ℝ)
  have hLe : Real.exp 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := (Real.exp_pos 1).trans_le hLe
  have hlogL : 1 ≤ Real.log L := by
    have hh := Real.log_le_log (Real.exp_pos 1) hLe
    simpa using hh
  have hHupper := Qdv (by exact_mod_cast hX)
    ((le_max_right _ _).trans hL) ht
  have hW := Qdy hL0 hlogL hq hHupper
  have hW0 : 0 ≤ mrtVKWeight q (2 * t) := zero_le_one.trans (Qa0 hH)
  have hW2 := pow_le_pow_left₀ hW0 hW 2
  have hHp : (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) ≤ 2 * L ^ (2 / 3 : ℝ) := by
    calc
      _ ≤ (2 * L) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (mrt_VKLog_pos _).le hHupper (by norm_num)
      _ = (2 : ℝ) ^ (2 / 3 : ℝ) * L ^ (2 / 3 : ℝ) := Real.mul_rpow (by norm_num) hL0.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (Real.rpow_nonneg hL0.le _)
  have hprod := mul_le_mul hW2 hHp (Real.rpow_nonneg (mrt_VKLog_pos _).le _) (sq_nonneg _)
  have hcost : 16 * ((mrtVKWeight q (2 * t)) ^ 2 *
      (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ)) ≤ Real.log (Qaq a X : ℝ) := by
    have hfirst : 16 * ((mrtVKWeight q (2 * t)) ^ 2 *
        (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ)) ≤ 512 * (Real.log L) ^ 2 * L ^ (2 / 3 : ℝ) := by
      nlinarith only [hprod]
    exact hfirst.trans (hdecay.trans hcut)
  have hW1 : 1 ≤ (mrtVKWeight q (2 * t)) ^ 2 := by
    nlinarith [Qa0 (q := q) hH]
  have hHp0 : 0 < (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (mrt_VKLog_pos _) _
  have hmass : 16 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) ≤
      Real.log (Qaq a X : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hW1 hHp0.le
    nlinarith only [hh, hcost]
  constructor
  · have hh := one_div_le_one_div_of_le (by positivity :
        0 < 16 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ)) hmass
    apply hh.trans_eq
    rw [mrtVKRadius, Real.rpow_neg (mrt_VKLog_pos _).le]
    ring
  · have hn : 0 ≤ (mrtVKWeight q (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) := by positivity
    nlinarith only [hcost, hn]
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Finset
open scoped Classical
lemma Qbd (t a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun y : ℝ => Real.cos (t * y) / y) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  intro y hy
  have hn := (ha.trans_le hy.1).ne'
  exact (by fun_prop (disch := assumption) :
    ContinuousAt (fun y : ℝ => Real.cos (t * y) / y) y).continuousWithinAt
lemma Qbe (t a b : ℝ) (ht : 0 ≤ t) (ha : 0 < a)
    (hab : a ≤ b) (hb : t * b ≤ 1) :
    0 ≤ ∫ y in a..b, Real.cos (t * y) / y := by
  apply intervalIntegral.integral_nonneg hab
  intro y hy
  have hy0 : 0 < y := ha.trans_le hy.1
  have hty : 0 ≤ t * y := mul_nonneg ht hy0.le
  have hty1 : t * y ≤ 1 := (mul_le_mul_of_nonneg_left hy.2 ht).trans hb
  apply div_nonneg _ hy0.le
  apply Real.cos_nonneg_of_mem_Icc
  constructor <;> linarith [Real.pi_gt_three]
lemma Qel (t a b : ℝ) (ht : 0 < t) (ha : 0 < a)
    (hab : a ≤ b) : -3 ≤ ∫ y in a..b, Real.cos (t * y) / y := by
  by_cases hta : 1 ≤ t * a
  · exact (abs_le.mp (cosine_log_tail t a b ht ha hab hta)).1
  by_cases htb : t * b ≤ 1
  · exact (by norm_num : (-3 : ℝ) ≤ 0).trans (Qbe t a b ht.le ha hab htb)
  let c := 1 / t
  have hc : 0 < c := by dsimp [c]; positivity
  have hac : a ≤ c := by
    dsimp [c]
    apply (le_div_iff₀ ht).mpr
    nlinarith only [le_of_not_ge hta]
  have hcb : c ≤ b := by
    dsimp [c]
    apply (div_le_iff₀ ht).mpr
    nlinarith only [le_of_not_ge htb]
  have htc : t * c = 1 := by dsimp [c]; field_simp
  have hhead := Qbe t a c ht.le ha hac htc.le
  have htail := (abs_le.mp (cosine_log_tail t c b ht hc hcb htc.ge)).1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Qbd t a c ha hac) (Qbd t c b hc hcb)]
  linarith
lemma Qek (t a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    -3 ≤ ∫ y in a..b, Real.cos (t * y) / y := by
  by_cases ht : t = 0
  · subst t
    exact (by norm_num : (-3 : ℝ) ≤ 0).trans
      (Qbe 0 a b (by norm_num) ha hab (by norm_num))
  have hcos (y : ℝ) : Real.cos (|t| * y) = Real.cos (t * y) := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_mul, Real.cos_neg]
  simpa only [hcos] using Qel |t| a b (abs_pos.mpr ht) ha hab
lemma QeF (a b t : ℝ) (ha : 1 < a) (hab : a ≤ b) :
    (∫ x in a..b, Qak t x) ≤
      Real.log (Real.log b) - Real.log (Real.log a) + 3 := by
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log (zero_lt_one.trans ha) hab
  have hlb : 0 < Real.log b := hla.trans_le hlab
  have h₁ : IntervalIntegrable (fun y : ℝ => 1 / y) volume (Real.log a) (Real.log b) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hlab
    intro y hy
    exact (continuousAt_const.div continuousAt_id (hla.trans_le hy.1).ne').continuousWithinAt
  have h₂ := Qbd t (Real.log a) (Real.log b) hla hlab
  have he : (∫ y in Real.log a..Real.log b, (1 - Real.cos (t * y)) / y) =
      Real.log (Real.log b / Real.log a) -
        ∫ y in Real.log a..Real.log b, Real.cos (t * y) / y := by
    rw [← integral_one_div_of_pos hla hlb, ← intervalIntegral.integral_sub h₁ h₂]
    apply intervalIntegral.integral_congr
    intro y _
    ring
  rw [QcB a b t ha hab, he, Real.log_div hlb.ne' hla.ne']
  have hh := Qek t (Real.log a) (Real.log b) hla hlab
  linarith
theorem QeS [Fact Theta5] : ∃ c K C : ℝ, 0 < c ∧ 0 ≤ K ∧ 0 ≤ C ∧
    ∀ a b t : ℝ, Real.exp 1 ≤ a → a ≤ b →
      -C - (8 + |t|) * K * Real.exp (-c * Real.sqrt (Real.log a)) / Real.log a ≤
        ∑ p ∈ mrtPrimeBand a b, Real.cos (t * Real.log p) / p := by
  obtain ⟨c, K, hc, hK, herr⟩ := Qc1.QcI
  obtain ⟨C, hC, hmass⟩ := Qb6
  refine ⟨c, K, C + 3, hc, hK, by positivity, ?_⟩
  intro a b t ha hab
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le ha
  have ha2 : 2 ≤ a := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hE := (abs_le.mp (herr a b t ha hab)).2
  have hM := (abs_le.mp (hmass a b ha2 hab)).1
  have hI := QeF a b t ha1 hab
  have he : (∑ p ∈ mrtPrimeBand a b, (1 - Real.cos (t * Real.log p)) / p) =
      (∑ p ∈ mrtPrimeBand a b, 1 / (p : ℝ)) -
        ∑ p ∈ mrtPrimeBand a b, Real.cos (t * Real.log p) / p := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  rw [he] at hE
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma QeB {X q : ℕ}
    (hX : 1≤ Real.log (X:ℝ))
    (hq : (q:ℝ)≤(Real.log (X:ℝ))^(1/125:ℝ))
    {p : ℕ} (hp : p∈Qap X) : q< p := by
  have hlower := (Qdt (Real.exp_pos _).le (Nat.cast_nonneg X) hp).1
  have hpow : (Real.log (X:ℝ))^(1/125:ℝ)≤(Real.log (X:ℝ))^(3/4:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hexp : (Real.log (X:ℝ))^(3/4:ℝ)<
      Real.exp ((Real.log (X:ℝ))^(3/4:ℝ)) := by
    linarith [Real.add_one_le_exp ((Real.log (X:ℝ))^(3/4:ℝ))]
  have hh : (q:ℝ)< p := lt_of_le_of_lt (hq.trans hpow) (hexp.trans hlower)
  exact_mod_cast hh
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
open scoped Classical Topology
lemma Qfj (c K : ℝ) (hc : 0 < c) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, |t| ≤ Real.exp (L ^ (1 / 3 : ℝ)) →
      (8 + |t|) * K * Real.exp (-c * L ^ (3 / 8 : ℝ)) / L ^ (3 / 4 : ℝ) ≤ 1 := by
  have hg := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 24 by norm_num)).eventually
    (eventually_ge_atTop (2 / c))
  have hd := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (c / 2) (by positivity)).comp
    (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 8 by norm_num))
  simp only [Real.rpow_zero, one_mul] at hd
  have hd' : Tendsto (fun L : ℝ => 9 * K * Real.exp (-(c / 2) * L ^ (3 / 8 : ℝ)))
      atTop (𝓝 0) := by simpa using hd.const_mul (9 * K)
  have he := hd'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hg, he] with L hL hg he
  intro t ht
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hsum : L ^ (1 / 3 : ℝ) * L ^ (1 / 24 : ℝ) = L ^ (3 / 8 : ℝ) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hm := mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hL0.le (1 / 3))
  rw [hsum] at hm
  have hsmall : L ^ (1 / 3 : ℝ) ≤ (c / 2) * L ^ (3 / 8 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ c / 2 by positivity)
    have heq : (c / 2) * (L ^ (1 / 3 : ℝ) * (2 / c)) = L ^ (1 / 3 : ℝ) := by field_simp
    rw [heq] at hh
    exact hh
  have hexp : Real.exp (L ^ (1 / 3 : ℝ)) * Real.exp (-c * L ^ (3 / 8 : ℝ)) ≤
      Real.exp (-(c / 2) * L ^ (3 / 8 : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hone : 1 ≤ Real.exp (L ^ (1 / 3 : ℝ)) :=
    Real.one_le_exp (Real.rpow_nonneg hL0.le _)
  have hmain : (8 + |t|) * K * Real.exp (-c * L ^ (3 / 8 : ℝ)) ≤
      9 * K * Real.exp (-(c / 2) * L ^ (3 / 8 : ℝ)) := by
    calc
      _ ≤ (9 * Real.exp (L ^ (1 / 3 : ℝ))) * K * Real.exp (-c * L ^ (3 / 8 : ℝ)) := by
        gcongr
        linarith
      _ = (9 * K) * (Real.exp (L ^ (1 / 3 : ℝ)) * Real.exp (-c * L ^ (3 / 8 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  have hden : 1 ≤ L ^ (3 / 4 : ℝ) := Real.one_le_rpow hL (by norm_num)
  exact (div_le_self (by positivity) hden).trans (hmain.trans he.le)
lemma Qce {q : ℕ} (hq : 0 < q) {p : ℕ}
    (hp : p.Prime) (hqp : q < p) (t : ℝ) :
    (characterTwist (1 : DirichletCharacter ℂ q) t p).re = Real.cos (t * Real.log (p : ℝ)) := by
  have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr (by
    intro h
    exact (not_le_of_gt hqp) (Nat.le_of_dvd hq h))
  have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop
  unfold characterTwist
  rw [MulChar.one_apply hu, one_mul, Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
    sub_zero, Real.exp_zero, one_mul]
theorem QeA [Fact Theta5] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
      ∀ t : ℝ, |t| ≤ Real.exp ((Real.log (X : ℝ)) ^ (1 / 3 : ℝ)) →
        -C ≤ (∑ p ∈ Qap X,
          characterTwist (1 : DirichletCharacter ℂ q) t p / (p : ℂ)).re := by
  obtain ⟨c, K, C, hc, hK, hC, hprime⟩ := QeS
  refine ⟨C + 1, by positivity, ?_⟩
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (Qfj c K hc hK),
    hlog.eventually (eventually_ge_atTop (1 : ℝ))] with X herr hL
  intro q hq hqX t ht
  have hL0 : 0 < Real.log (X : ℝ) := by linarith
  have hX0 : (0 : ℝ) < X :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg X)).mp hL0)
  let a := Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))
  have ha : Real.exp 1 ≤ a := Real.exp_le_exp.mpr (Real.one_le_rpow hL (by norm_num))
  have haX : a ≤ X := by
    rw [← Real.exp_log hX0]
    exact Real.exp_le_exp.mpr (Real.rpow_le_self_of_one_le hL (by norm_num))
  have hp := hprime a X t ha haX
  have he := herr t ht
  have hroot : Real.sqrt ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) =
      (Real.log (X : ℝ)) ^ (3 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
    norm_num
  simp only [a, Real.log_exp, hroot] at hp
  have hid : (∑ p ∈ Qap X,
      characterTwist (1 : DirichletCharacter ℂ q) t p / (p : ℂ)).re =
      ∑ p ∈ Qap X, Real.cos (t * Real.log (p : ℝ)) / p := by
    simp only [Complex.re_sum]
    apply sum_congr rfl
    intro p hp
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, Complex.div_ofReal_re]
    rw [Qce hq (QaQ hp)
      (QeB hL hqX hp) t]
  rw [hid]
  change -C - _ ≤ ∑ p ∈ Qap X, _ at hp
  linarith
theorem Qet [Fact Theta5] [Fact AtTwo] [Fact DiskBounds] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ,
        |t| ≤ Real.exp ((Real.log (X : ℝ)) ^ (1 / 3 : ℝ)) →
        -C ≤ (∑ p ∈ Qap X, characterTwist χ t p / (p : ℂ)).re := by
  obtain ⟨C₁, hC₁, hnon⟩ := Qex
  obtain ⟨C₂, hC₂, hprincipal⟩ := QeA
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  filter_upwards [hnon, hprincipal] with X hn hp
  intro q hq hqX χ t ht
  by_cases hχ : χ = 1
  · rw [hχ]
    exact le_trans (by linarith) (hp q hq hqX t ht)
  · have hh := (abs_le.mp (hn q hq hqX χ hχ t ht)).1
    linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QcN (a : ℝ) (ha : 0 ≤ a) :
    (1-a^2)/2+(1-a^2)^2/8+(1-a^2)^3/16 ≤ 1-a := by
  have h : 0 ≤ (a-1)^4*(a^2+4*a+5)/16 := by positivity
  nlinarith only [h]
lemma Qcz (x : ℝ) :
    (81/256:ℝ)-(175/512)*Real.cos (2*x)+(7/256)*Real.cos (4*x)-
      (1/512)*Real.cos (6*x) ≤ 1-|Real.cos x| := by
  have h := QcN |Real.cos x| (abs_nonneg _)
  have hsq : |Real.cos x|^2 = Real.cos x^2 := sq_abs _
  rw [hsq] at h
  have hfour : Real.cos (4*x) = 2*(2*Real.cos x^2-1)^2-1 := by
    rw [show 4*x=2*(2*x) by ring,Real.cos_two_mul,Real.cos_two_mul]
  have hsix : Real.cos (6*x) = 4*(2*Real.cos x^2-1)^3-3*(2*Real.cos x^2-1) := by
    rw [show 6*x=3*(2*x) by ring,Real.cos_three_mul,Real.cos_two_mul]
  rw [hfour,hsix,Real.cos_two_mul]
  convert! h using 1; ring
theorem QcO {ι : Type*} (P : Finset ι)
    (w θ : ι → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (E : ℝ)
    (h₁ : |∑ p ∈ P, w p*Real.cos (θ p)| ≤ E)
    (h₂ : |∑ p ∈ P, w p*Real.cos (2*θ p)| ≤ E)
    (h₃ : |∑ p ∈ P, w p*Real.cos (3*θ p)| ≤ E) :
    (81/256:ℝ)*(∑ p ∈ P, w p)-(95/256)*E ≤
      ∑ p ∈ P, w p*(1-|Real.cos (θ p/2)|) := by
  have hpoint (p : ι) (hp : p ∈ P) :=
    mul_le_mul_of_nonneg_left (Qcz (θ p/2)) (hw p hp)
  have hsum := sum_le_sum hpoint
  have hphase (p : ι) :
      2*(θ p/2)=θ p ∧ 4*(θ p/2)=2*θ p ∧ 6*(θ p/2)=3*θ p := by
    constructor
    · ring
    constructor <;> ring
  simp only [(hphase _).1,(hphase _).2.1,(hphase _).2.2,
    mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at hsum
  have hm (c : ℝ) (f : ι → ℝ) :
      (∑ p ∈ P, w p*(c*f p)) = c*(∑ p ∈ P, w p*f p) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  rw [hm,hm,hm,← sum_mul] at hsum
  have ha := (abs_le.mp h₁).2
  have hb := (abs_le.mp h₂).1
  have hc := (abs_le.mp h₃).2
  simp only [mul_sub,sum_sub_distrib]
  linarith only [hsum,ha,hb,hc]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
theorem QcA
    (hphase : ∃ K : ℝ, ∀ᶠ X : ℕ in atTop,
      ∀ u : ℝ, (Real.log X)^20 ≤ |u| → |u| ≤ 2*X →
      ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        |∑ p ∈ Qaw (27/40) X,
          Real.cos ((k:ℝ)*u*Real.log (p:ℝ))/(p:ℝ)| ≤ K) :
    Qbm := by
  obtain ⟨K,hphase⟩ := hphase
  obtain ⟨C,hC,hmass⟩ := Qca
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll := (Real.tendsto_log_atTop.comp hlog).eventually
    (eventually_ge_atTop (10240*((81/256)*C+(95/256)*K)))
  filter_upwards [hphase,hll,hlog.eventually (eventually_ge_atTop (1:ℝ))]
    with X hp hlarge hL
  intro u hu hux
  let P := Qaw (27/40) X
  have hs : (13/40:ℝ)*Real.log (Real.log X)-C ≤ ∑ p ∈ P, 1/(p:ℝ) := by
    simpa only [show (1:ℝ)-27/40=13/40 by norm_num] using
      hmass (27/40) (by norm_num) (by norm_num) X hL
  have hsum (k : ℕ) (hk : 1 ≤ k) (hk3 : k ≤ 3) :
      |∑ p ∈ P, (1/(p:ℝ))*Real.cos ((k:ℝ)*(u*Real.log (p:ℝ)))| ≤ K := by
    simpa only [P,div_eq_mul_inv,one_mul,mul_assoc,mul_comm,mul_left_comm] using
      hp u hu hux k hk hk3
  have h₁ := hsum 1 (by omega) (by omega)
  simp only [Nat.cast_one,one_mul] at h₁
  have h₂ := hsum 2 (by omega) (by omega)
  have h₃ := hsum 3 (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at h₂ h₃
  have hrep := QcO P (fun p => 1/(p:ℝ))
    (fun p => u*Real.log (p:ℝ)) (fun p _ => by positivity) K h₁ h₂ h₃
  have hsub : P ⊆ primesUpTo X := by
    intro p hp
    have hh : p ∈ sievePrimesUpTo (X:ℝ) := (mem_sdiff.mp hp).1
    rwa [Qa5] at hh
  have hfull : (∑ p ∈ P, (1/(p:ℝ))*(1-|Real.cos (u*Real.log (p:ℝ)/2)|)) ≤
      ∑ p ∈ primesUpTo X, (1-|Real.cos (u*Real.log (p:ℝ)/2)|)/(p:ℝ) := by
    have hh := sum_le_sum_of_subset_of_nonneg
      (f := fun p : ℕ => (1/(p:ℝ))*(1-|Real.cos (u*Real.log (p:ℝ)/2)|))
      hsub (fun p _ _ => mul_nonneg (by positivity)
        (sub_nonneg.mpr (Real.abs_cos_le_one _)))
    simpa only [div_eq_mul_inv,one_mul,mul_one,mul_comm] using hh
  apply le_trans _ hfull
  dsimp only [Function.comp_def] at hlarge
  have hll0 : 0 ≤ Real.log (Real.log (X:ℝ)) := Real.log_nonneg hL
  linarith only [hs,hrep,hlarge,hll0]
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
open scoped Classical
theorem Qal.power_prime_tail [Fact DiskBounds] (h : Qal)
    {a : ℝ} (ha : (2 / 3 : ℝ) < a) (ha1 : a ≤ 1) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧
      ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q],
        (q : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
        ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), T ≤ |t| → |t| ≤ 6 * X →
          |(∑ p ∈ Qaw a X, characterTwist χ t p / (p : ℂ)).re| ≤ C := by
  obtain ⟨C, T, hC, hT, ht⟩ := h.prime_tail
  refine ⟨C, max T (Real.exp 1), hC, lt_of_lt_of_le hT (le_max_left _ _), ?_⟩
  filter_upwards [Qdx ha ha1,
    Qb7 (lt_trans (by norm_num) ha) ha1] with X hp hc
  intro q _ hq χ t hheight htX
  have hTt : T ≤ |t| := (le_max_left _ _).trans hheight
  have hH : 1 ≤ mrtVKLog (2 * t) := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < |2 * t| + 3)).mpr
    have hh := (le_max_right T (Real.exp 1)).trans hheight
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  obtain ⟨hw, hb⟩ := hp q hq t htX hH
  rw [Qb9]
  exact ht q χ t _ X hc.1 hc.2 hTt hw hb
theorem Qal.liouville_distance [Fact Theta5] [Fact AtTwo] [Fact DiskBounds] (h : Qal) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X →
        (1 / 10 : ℝ) * Real.log (Real.log (X : ℝ)) - K ≤
          squaredDistance liouville (characterTwist χ t) X := by
  obtain ⟨C, T, hC, _, ht⟩ := h.power_prime_tail (by norm_num : (2 / 3 : ℝ) < 3 / 4)
    (by norm_num)
  obtain ⟨D, hD, hlo⟩ := Qet
  apply Qev (C + D)
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := (Real.tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp hlog)).eventually
      (eventually_ge_atTop T)
  filter_upwards [ht, hlo, he] with X ht hlo he
  intro q hq hqX χ t htX
  have hcast (p : ℕ) : ((p : ℝ) : ℂ) = (p : ℂ) := by norm_cast
  simp only [hcast]
  by_cases hs : |t| ≤ Real.exp ((Real.log (X : ℝ)) ^ (1 / 3 : ℝ))
  · have hh := hlo q hq hqX χ t hs
    linarith
  · let : NeZero q := ⟨Nat.ne_of_gt hq⟩
    have hTt : T ≤ |t| := he.trans (le_of_not_ge hs)
    have hXreal : (0 : ℝ) ≤ X := Nat.cast_nonneg X
    have h6 : |t| ≤ 6 * (X : ℝ) := htX.trans (by linarith)
    have hh := (abs_le.mp (ht q hqX χ t hTt h6)).1
    change -(C + D) ≤ (∑ p ∈ Qaw (3 / 4) X,
      characterTwist χ t p / (p : ℂ)).re
    linarith
theorem Qal.high_prime [Fact DiskBounds] (h : Qal) :
    Qbm := by
  obtain ⟨C, T, _, _, ht⟩ := h.power_prime_tail (by norm_num : (2 / 3 : ℝ) < 27 / 40)
    (by norm_num)
  apply QcA
  refine ⟨C, ?_⟩
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := ((tendsto_rpow_atTop (show (0 : ℝ) < 20 by norm_num)).comp hlog).eventually
    (eventually_ge_atTop T)
  filter_upwards [ht, he, hlog.eventually (eventually_ge_atTop (1 : ℝ))] with X ht he hL
  simp only [Function.comp_apply, Real.rpow_ofNat] at he
  intro u hu hux k hk hk3
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk3R : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
  have hu0 : 0 ≤ |u| := abs_nonneg u
  have hktu : T ≤ |(k : ℝ) * u| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    exact he.trans (hu.trans (le_mul_of_one_le_left hu0 hkR))
  have hktX : |(k : ℝ) * u| ≤ 6 * (X : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    have hXreal : (0 : ℝ) ≤ X := Nat.cast_nonneg X
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hh := mul_le_mul_of_nonneg_left hux hk0
    have hh' := mul_le_mul_of_nonneg_right hk3R (show (0 : ℝ) ≤ 2 * X by positivity)
    linarith
  have hq : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) :=
    Real.one_le_rpow hL (by norm_num)
  have hh := ht 1 (by simpa using hq) (1 : DirichletCharacter ℂ 1) ((k : ℝ) * u) hktu hktX
  have hid : (∑ p ∈ Qaw (27 / 40) X,
      characterTwist (1 : DirichletCharacter ℂ 1) ((k : ℝ) * u) p / (p : ℂ)).re =
      ∑ p ∈ Qaw (27 / 40) X,
        Real.cos ((k : ℝ) * u * Real.log (p : ℝ)) / (p : ℝ) := by
    simp only [Complex.re_sum]
    apply sum_congr rfl
    intro p hp
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, Complex.div_ofReal_re]
    rw [Qce (by norm_num) (QaQ hp)
      (QaQ hp).one_lt]
  rwa [hid] at hh
end TPC
end OAI
open Erdos970
theorem OMA.solution : OMA.R_oeis_a349229_R1_H1_R1_H4_R1.H3 := by
  intro hd ht hp hw
  letI : Fact DiskBounds := ⟨hd⟩
  letI : Fact AtTwo := ⟨ht⟩
  letI : Fact Theta5 := ⟨hp⟩
  exact ⟨OAI.TPC.Qal.high_prime hw,
    OAI.TPC.Qal.liouville_distance hw⟩
