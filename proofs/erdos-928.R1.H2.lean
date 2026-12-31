import OMAReductions.R_erdos_928_R1
import Mathlib
/-!
改编自 OpenAI/math (0364b3e06d1c3b91010358658966a9ae79491f15) 的 JointDickman。
单变量部分复用 lefttosolve2/open-math-agents 的 proofs/erdos-371.R1.H1.lean
中移植的 Dickman、Mertens 及有限容斥引理。
引入按重数计数的区间向量，证明各状态的极限分布，再用有限 Fourier 反演
把中心化相关估计转成有理阈值上的联合分布，最后以连续性逼近移动阈值。
-/
/-!
Fixed-cutoff smooth-count theorem for Left to Solve erdos-371 H1 (card t_35cb78e1).
Port,not an independent proof: adapted from OpenAI/math @ 3344da59991ed94f9ba711217b29c1d760badfa6
(OAI.NumberTheory.JointDickman.*,OAI.NumberTheory.Jacobsthal.Renewal.DickmanFiniteDecay),and
PrimeNumberTheoremAnd @ c39a751132c88b6e8080b74c74023fd95b3d8be0 (Erdos970.EulerMaclaurin,
Erdos970.MertensClassical; Mertens' second theorem). Declaration slice plus a new final assembly
`OAI.JointDickman.fixedSmooth_count_tendsto` (direct primeAvoidanceDegree_tendsto+bounded
inclusion-exclusion; no joint distribution). Checked against formal-conjectures FC pin with
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474,Lean v4.33.1.
-/
namespace Erdos970

open Finset Interval MeasureTheory

variable {𝕜:Type*} [RCLike 𝕜] {f:ℝ → 𝕜} {a b:ℝ}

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

lemma ZaE {f:ℕ → ℝ} {x:ℕ} (hx:1 ≤ x) (hf:f 1 = 0) :
    ∑ n ∈ Ioc 1 x,f n = ∑ n ∈ Ioc 0 x,f n:=by
  rw [(by rfl:Ioc 0 x = Icc 1 x),← add_sum_Ioc_eq_sum_Icc hx]
  simpa

theorem sum_log_le {x:ℝ} (hx:1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊,log n ≤ x*log x:=by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊,log x:=by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x:=by simp
  _ ≤ _:=by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)

lemma Zcy {a b:ℝ} (ha:1 ≤ a) (hab:a ≤ b) :
    ∫ t in a..b,log t ≤ log b*(b - a):=by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b,‖log t‖ ≤ log b:=by
    intro t ht
    rw [Set.uIoc_of_le hab,Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs,intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

theorem sum_log_ge {x:ℝ} (hx:1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊,log n ≥ x*log x - 2*x:=by
  have one_le_floor:1 ≤ ⌊x⌋₊:=by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊,log n:=by rfl
  _ = ∑ n ∈ Ico (1+1) (⌊ x ⌋₊ + 1),log n:=by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊,log ((n+1:ℕ)):=by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊,log t:=by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x,log t) - ∫ t in ⌊x⌋₊..x,log t:=by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add,intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x,log t) - log x:=by
    gcongr
    grw [Zcy (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x*log x - x - log x:=by simp only [integral_log,log_one,mul_zero,sub_zero,ge_iff_le,
    tsub_le_iff_right,sub_add_cancel,le_add_iff_nonneg_right,zero_le_one]
  _ ≥ _:=by linarith [log_le_self (by linarith:0 ≤ x)]

theorem Zbt {x:ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊,log n = ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d * ⌊x/d⌋₊:=by
  have : ∀ n:ℕ,log n = (Λ*zeta) n:=by simp [vonMangoldt_mul_zeta]
  simp_rw [this,sum_Ioc_mul_zeta_eq_sum,← Nat.floor_div_natCast]

noncomputable abbrev E₁Λ (x:ℝ):ℝ:=∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/d - log x

theorem Zbu (x:ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/d = log x+E₁Λ x:=by
    grind

theorem E₁Λ.ge {x:ℝ} (hx:1 ≤ x) :
    E₁Λ x  ≥ -2:=by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d/d  ≥ x*(log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d*(x/d):=by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d * ⌊x/d⌋₊:=by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x*log x - 2*x:=
    Zbt ▸ sum_log_ge hx
  _ = _:=by ring

theorem E₁Λ.le {x:ℝ} (hx:1 ≤ x) :
    E₁Λ x ≤ log 4+4:=by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d/d ≤ x*(log x+log 4+4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d*(x/d):=by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d*(⌊x/d⌋₊ + 1):=by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊,log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d:=by
    simp_rw [mul_add,mul_one]
    rw [Finset.sum_add_distrib,Zbt]
  _ ≤ x*log x+(log 4+4)*x:=by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _:=by ring

theorem Zbv {x:ℝ} (hx:1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/d - log x| ≤ log 4+4:=by
  grind [E₁Λ.le hx,E₁Λ.ge hx,log_nonneg]

theorem E₁Λ.bounded' : ∃ c > 0,∀ x ≥ 1,|E₁Λ x| ≤ c:=by
  exact ⟨log 4+4,(by positivity),fun x hx ↦ Zbv hx⟩

theorem E₁Λ.bounded:E₁Λ =O[atTop] (fun _ ↦ (1:ℝ)):=by
  simp only [isBigO_iff,norm_eq_abs,norm_one,mul_one,
    eventually_atTop]
  exact ⟨log 4+4,1,fun _ hx ↦ Zbv hx⟩

noncomputable abbrev E₁p (x:ℝ):ℝ:=∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p)/p - log x

theorem Zbw (x:ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p)/p = log x+E₁p x:=by
    grind

theorem E₁p.le_E₁Λ (x:ℝ) :
    E₁p x ≤ E₁Λ x:=by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have:0 ≤ Λ p:=vonMangoldt_nonneg
    positivity

theorem E₁p.le {x:ℝ} (hx:1 ≤ x) :
    E₁p x ≤ log 4+4:=by
    linarith [E₁Λ.le hx,E₁p.le_E₁Λ x]

noncomputable abbrev E₁:ℝ:=∑' p:ℕ,if p.Prime then (log p)/(p*(p-1)) else 0

lemma E₁.summand_nonneg (p:ℕ):0 ≤ if p.Prime then (log p)/(p*(p-1)) else 0:=by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p:ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl

theorem E₁.summable:Summable (fun p:ℕ ↦ if p.Prime then (log p)/(p*(p-1)) else 0):=by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3:ℝ)/2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num:0 < (1:ℝ)/2)]
    · have denom:(n:ℝ)*((n:ℝ) - 1) ≥ n^2/ 2:=by
        rw [sq,mul_div_assoc]
        gcongr
        suffices (n:ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc,← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n:ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity

private lemma Zbx :
    AntitoneOn (fun t ↦ log (t+2)/(t+2)^2) (Set.Ici 0):=by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have:(t+2) ≠ 0:=by simp; linarith
    fun_prop (disch:=grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have:(t+2)^2 ≠ 0:=by simp; grind
    fun_prop (disch:=grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch:=grind)) (by fun_prop) (by simp; grind),deriv_comp_add_const,deriv_log]
    simp
    field_simp
    simp only [mul_zero,tsub_le_iff_right,zero_add]
    rw [← log_rpow (by linarith),← log_exp 1,rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]

private lemma ZaX :
    ∀ t ∈ Set.Ioi 0,0 ≤ log (t+2)/(t+2)^2:=by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)

private lemma Zby :
    ∀ x ∈ Set.Ici 0,HasDerivAt (fun t ↦ (-log (t+2) - 1)/(t+2)) (log (x+2)/(x+2)^2) x:=by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f:=(fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c':=-1/(t+2)) (d':=(1:ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith:t+2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith

private lemma Zbz :
    Tendsto (fun t ↦ (-log (t+2) - 1)/(t+2)) atTop (nhds 0):=by
  have:Tendsto (fun (t:ℝ) ↦ t+2) atTop atTop:=by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g:=(fun t ↦ (-log t - 1)/t)) _ this
  convert! Tendsto.sub (f:=(fun t ↦ -log t/t)) (a:=0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp

private lemma ZbA :
    MeasureTheory.IntegrableOn (fun t ↦ log (t+2)/(t+2)^2) (Set.Ioi 0):=by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' Zby ZaX Zbz

private lemma Zcz :
    ∫ t in Set.Ioi 0,log (t+2)/(t+2)^2 = (log 2+1)/2:=by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' Zby ZaX Zbz]
  ring_nf

private lemma ZcA :
    Summable (fun (n:ℕ)↦ log (n+3)/(n+3)^2):=by
  let g:ℝ → ℝ:=(fun n ↦ log (n+2)/(n+2)^2)
  suffices Summable (fun (n:ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact Zbx.summable_of_integrableOn_Ioi_zero ZbA ZaX

private lemma ZcB :
    ∑' (n:ℕ),log (n+3)/(n+3) ^2 ≤ (log 2+1)/2:=by
  let g:ℝ → ℝ:=(fun n ↦ log (n+2)/(n+2)^2)
  calc
  _ = ∑' (n:ℕ),g (n+1:ℕ):=by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0,g x:=by
    exact Zbx.tsum_add_one_le_integral ZbA ZaX
  _ = _:=by
    exact Zcz

theorem E₁.le:E₁ ≤ (5*log 2+3)/4:=by
  unfold E₁
  calc
  _ = log 2/2 + ∑' (n:ℕ),if (n+3).Prime then log (n+3)/((n+3)*(n+2)) else 0:=by
    rw [← E₁.summable.sum_add_tsum_nat_add 3,(by rfl:range 3 = {0,1,2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2/2 + ∑' (n:ℕ),(3/2)*(log (n+3)/(n+3)^2):=by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact ZcA.mul_left _
    · split_ifs with h
      · grw [(by linarith:(n+2:ℝ) ≥ 2*(n+3)/3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2/2+(3/2) * ∑' (n:ℕ),log (n+3)/(n+3)^2:=by
    rw [tsum_mul_left]
  _ ≤ _:=by
    grw [ZcB]
    ring_nf
    rfl

theorem E₁.nonneg:E₁ ≥ 0:=
  tsum_nonneg E₁.summand_nonneg

theorem E₁Λ.le_E₁p_add_E₁ {x:ℝ} (hx:1 ≤ x) :
    E₁Λ x ≤ E₁p x+E₁:=by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d/d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p/p+E₁ by linarith
  simp_rw [vonMangoldt_apply,ite_div,zero_div,← sum_filter,Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x/log 2⌋₊,∑ p ∈ Ioc 0 ⌊x^(1/(k:ℝ))⌋₊ with Nat.Prime p,log p/(p^k:ℕ):=by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x/log 2⌋₊,∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p/(p^k:ℕ):=by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x/log 2⌋₊),∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p/(p^k:ℕ):=by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,(log p/p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x/log 2⌋₊),∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p/(p^k:ℕ):=by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _:=by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div,Nat.cast_pow,← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p/(p*(p - 1)):=by
      gcongr with p hp
      simp only [mem_filter,mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl:Ioc 1 (max 1 ⌊log x/log 2⌋₊) = Ico 2 (max 1 ⌊log x/log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have:(p:ℝ) ≠ 0:=by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _:=by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p

theorem E₁p.ge {x:ℝ} (hx:1 ≤ x) :
    E₁p x ≥ -2 - E₁:=by
    linarith [E₁Λ.le_E₁p_add_E₁ hx,E₁Λ.ge hx]

theorem ZcC {x:ℝ} (hx:1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p)/p - log x| ≤ log 4+4:=by
    rw [abs_le']
    refine ⟨ E₁p.le hx,?_ ⟩
    have:log 2 > 0:=by apply log_pos; norm_num
    have:log 4 = 2*log 2:=by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx,E₁.le]

theorem E₁p.bounded : ∃ c > 0,∀ x ≥ 1,|E₁p x| ≤ c:=by
  exact ⟨log 4+4,(by positivity),fun _ hx ↦ ZcC  hx⟩

noncomputable abbrev γ:ℝ:=(∫ t in Set.Ioi 2,E₁Λ t/(t*log t^2))+1 - log (log 2)

noncomputable abbrev E₂Λ (x:ℝ):ℝ:=∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/(d*log d) - log (log x) - γ

lemma Zbl {f:ℕ → ℝ} {x:ℕ} (hx:1 ≤ x) (hf1:f 1 = 0) (hf0:f 0 = 0) :
    ∑ n ∈ Ioc 1 x,f n = ∑ n ∈ Icc 0 x,f n:=by
  rw [ZaE hx hf1,← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa

private theorem ZbB {x:ℝ} (hx:2 ≤ x) (f:ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊,f n/log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊,f n)/log x + ∫ t in 2..x,(∑ n ∈ Ioc 1 ⌊ t ⌋₊,f n)/(t*log t^2):=by
  let g:ℕ → ℝ:=(fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊,(log n)⁻¹*g n
  · rw [← Zbl (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1):=by simp_all
    simp [g,this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f:=(fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx,mul_comm,← div_eq_mul_inv,← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← Zbl (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1):=by linarith
      simp [g,this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← Zbl (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1):=by linarith
      simp [g,this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have:log t ≠ 0:=by simp; grind
    fun_prop (disch:=grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have:log t ^2 ≠ 0:=by simp; grind
    fun_prop (disch:=grind)

private theorem Zax {x:ℝ} (c:ℝ) (hx:2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c/(x*log x^2)) (Set.Ioi x) MeasureTheory.volume:=by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have:log t ≠ 0:=by simp; grind
    have:DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t:=by
      fun_prop (disch:=grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)

private theorem ZaQ {x:ℝ} (hx:2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁Λ x/(x*log x^2)) (Set.Ioi x) MeasureTheory.volume:=by
  obtain ⟨c,hc1,hc2⟩:=E₁Λ.bounded'
  apply MeasureTheory.Integrable.mono (Zax c hx)
  · have h:Measurable (fun x:ℝ => ∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/d):=(show Measurable (fun n:ℕ => ∑ d ∈ Ioc 0 n,(Λ d)/d) from measurable_from_top).comp (by fun_prop:Measurable (fun x:ℝ => ⌊x⌋₊))
    exact Measurable.aestronglyMeasurable (by unfold E₁Λ; fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div,norm_eq_abs,norm_mul,norm_pow,sq_abs,abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

private theorem ZaF {x:ℝ} (hx:2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x/(x*log x^2)) (Set.Ioi x) MeasureTheory.volume:=by
  obtain ⟨c,hc1,hc2⟩:=E₁p.bounded
  apply MeasureTheory.Integrable.mono (Zax c hx)
  · have h:Measurable (fun x:ℝ => ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p)/p):=(show Measurable (fun n:ℕ => ∑ p ∈ Ioc 0 n with p.Prime,(log p)/p) from measurable_from_top).comp (by fun_prop:Measurable (fun x:ℝ => ⌊x⌋₊))
    exact Measurable.aestronglyMeasurable (by unfold E₁p; fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div,norm_eq_abs,norm_mul,norm_pow,sq_abs,abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

lemma deriv_log_log {x:ℝ} (hx:1 < x) :
    deriv (fun t ↦ log (log t)) x = 1/(x*log x):=by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind),deriv_log]
  field

lemma ZbC {x:ℝ} (hx:2 ≤ x) :
    ∫ t in 2..x,1/(t*log t) = log (log x) - log (log 2):=by
  rw [← intervalIntegral.integral_deriv_eq_sub (f:=fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    have:log t ≠ 0:=by simp; grind
    fun_prop (disch:=grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f:=(fun t ↦ 1/(t*log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
      have:log t ≠ 0:=by simp; grind
      fun_prop (disch:=grind)
    · intro t ht
      rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)

lemma ZbD {x:ℝ} (hx:2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1/(t*log t)) MeasureTheory.volume 2 x:=by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
  have:log t ≠ 0:=by simp; grind
  fun_prop (disch:=grind)

theorem E₂Λ.eq {x:ℝ} (hx:2 ≤ x) :
    E₂Λ x = E₁Λ x/log x - ∫ t in Set.Ioi x,E₁Λ t/(t*log t^2):=by
  unfold E₂Λ
  rw [← ZaE (Nat.le_floor (by grind)) (by simp)]
  conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field:Λ n/(n*log n) = (Λ n/n)/log n)]
  rw [ZbB hx]
  rw [ZaE (Nat.le_floor (by grind)) (by simp),Zbu]
  have : ∫ t in 2..x,(∑ n ∈ Ioc 1 ⌊t⌋₊,Λ n/n)/(t*log t^2) = ∫ t in 2..x,(1/(t*log t)+E₁Λ t/(t*log t^2)):=by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    rw [ZaE (Nat.le_floor (by grind)) (by simp),Zbu]
    field
  rw [this,intervalIntegral.integral_add]
  · rw [ZbC hx,add_div,div_self (by simp; grind)]
    unfold γ
    calc
    _ = E₁Λ x/log x+(∫ (x:ℝ) in 2..x,E₁Λ x/(x*log x^2)) -
      ((∫ (t:ℝ) in Set.Ioi 2,E₁Λ t/(t*log t^2))):=by ring
    _ = _:=by
      rw [← intervalIntegral.integral_interval_add_Ioi (ZaQ (by rfl)) (ZaQ hx)]
      ring
  · exact ZbD hx
  · rw [intervalIntegrable_iff,Set.uIoc_of_le hx]
    exact ZaQ (x:=2) (by rfl)|>.mono (by grind) (by rfl)

private theorem ZaM {x:ℝ} (c:ℝ) (hx:2 ≤ x) :
    ∫ t in Set.Ioi x,c/(t*log t^2) = c/log x:=by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m:=0) (f:=fun x ↦ - c/log x) ?_
      (Zax c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp

theorem E₂Λ.abs_le {x:ℝ} (hx:2 ≤ x) :
    |E₂Λ x| ≤ (log 4+6)/log x:=by
    have:0 < log x:=by apply log_pos; linarith
    rw [E₂Λ.eq hx,abs_le']
    constructor
    · grw [E₁Λ.le (by linarith)]
      have : ∫ t in Set.Ioi x,E₁Λ t/(t*log t^2) ≥ - 2/log x:=calc
        _ ≥ ∫ t in Set.Ioi x,(-2)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (Zax (-2) hx)
            (ZaQ hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _:=ZaM (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x,E₁Λ t/(t*log t^2) ≤ (log 4+4)/log x:=calc
        _ ≤ ∫ t in Set.Ioi x,(log 4+4)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (ZaQ hx)
            (Zax (log 4+4) hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _:=ZaM (log 4+4) hx
    grw [this]
    grind

section
open MeasureTheory Set

namespace LogZetaInteg

private noncomputable def c (d:ℕ):ℝ:=Λ d/(d*Real.log d)

private noncomputable def f (s:ℝ) (d:ℕ) (x:ℝ):ℝ:=
    c d*(Set.Ici (d:ℝ)).indicator (fun x => x^(-s)) x

@[simp] private lemma c_zero:c 0 = 0:=by simp [c]
@[simp] private lemma c_one:c 1 = 0:=by simp [c,vonMangoldt_apply_one]

end LogZetaInteg
end

section
open MeasureTheory Set

end

noncomputable def M:ℝ:=(∫ t in Set.Ioi 2,E₁p t/(t*log t^2))+1 - log (log 2)

theorem M.le:M ≤ (log 4+4)/log 2+1 - log (log 2):=calc
    _ ≤ (∫ t in Set.Ioi 2,(log 4+4)/(t*log t^2))+1 - log (log 2):=by
      unfold M; gcongr with x hx
      · exact ZaF (by norm_num)
      · exact Zax _ (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.le (by linarith)
    _ = _:=by rw [ZaM _ (by norm_num)]

theorem M.ge:M ≥ (-2 - E₁)/log 2+1 - log (log 2):=calc
    _ ≥ (∫ t in Set.Ioi 2,(-2 - E₁)/(t*log t^2))+1 - log (log 2):=by
      unfold M; gcongr with x hx
      · exact Zax _ (by norm_num)
      · exact ZaF (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.ge (by linarith)
    _ = _:=by rw [ZaM _ (by norm_num)]

noncomputable abbrev E₂p (x:ℝ):ℝ:=∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(1:ℝ)/p - log (log x) - M

theorem E₂p.eq {x:ℝ} (hx:2 ≤ x) :
    E₂p x = E₁p x/log x - ∫ t in Set.Ioi x,E₁p t/(t*log t^2):=by
  unfold E₂p
  rw [sum_filter,← ZaE (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n:ℕ):(if Nat.Prime n then (1:ℝ)/n else 0) = (if Nat.Prime n then log n/n else 0)/log n:=by
    split_ifs with h
    · have:log n ≠ 0:=by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [ZbB hx,ZaE (Nat.le_floor (by grind)) (by simp),← sum_filter]
  rw [Zbw]
  have : ∫ t in 2..x,(∑ n ∈ Ioc 1 ⌊t⌋₊,if Nat.Prime n then log ↑n / ↑n else 0)/(t*log t^2) = ∫ t in 2..x,(1/(t*log t)+E₁p t/(t*log t ^2)):=by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    rw [ZaE (Nat.le_floor (by grind)) (by simp),← sum_filter,Zbw]
    field
  rw [this,intervalIntegral.integral_add]
  · rw [ZbC hx,add_div,div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x/log x+(∫ (x:ℝ) in 2..x,E₁p x/(x*log x^2)) -
      ((∫ (t:ℝ) in Set.Ioi 2,E₁p t/(t*log t^2))):=by ring
    _ = _:=by
      rw [← intervalIntegral.integral_interval_add_Ioi (ZaF (by rfl)) (ZaF hx)]
      ring
  · exact ZbD hx
  · rw [intervalIntegrable_iff,Set.uIoc_of_le hx]
    exact ZaF (x:=2) (by rfl)|>.mono (by grind) (by rfl)

theorem E₂p.abs_le {x:ℝ} (hx:2 ≤ x) :
    |E₂p x| ≤ (log 4+6+E₁)/log x:=by
    have:0 < log x:=by apply log_pos; linarith
    rw [E₂p.eq hx,abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x,E₁p t/(t*log t^2) ≥ (- 2 - E₁)/log x:=calc
        _ ≥ ∫ t in Set.Ioi x,(-2 - E₁)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (Zax (-2 - E₁) hx)
            (ZaF hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _:=ZaM (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x,E₁p t/(t*log t^2) ≤ (log 4+4)/log x:=calc
        _ ≤ ∫ t in Set.Ioi x,(log 4+4)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (ZaF hx)
            (Zax (log 4+4) hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _:=ZaM (log 4+4) hx
    grw [this]
    grind

end Mertens
end Erdos970

-- Adapted from OpenAI/math@3344da59991ed94f9ba711217b29c1d760badfa6

namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.DelayConstruction

open MeasureTheory Filter
open scoped Topology

noncomputable def kernel (f:ℝ → ℝ) (t:ℝ):ℝ:=f (t - 1)/max 1 t

theorem ZbE {f:ℝ → ℝ} (hf:Continuous f):Continuous (kernel f):=by
  apply Continuous.div (hf.comp (continuous_id.sub continuous_const)) (continuous_const.max continuous_id)
  intro t
  change max (1:ℝ) t ≠ 0
  have h:=le_max_left (1:ℝ) t
  linarith

noncomputable def stepApprox (σ:ℝ):ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun u => 1+σ * ∫ t in (1:ℝ)..max 1 u,kernel (stepApprox σ n) t

theorem ZcD (σ:ℝ) (n:ℕ):Continuous (stepApprox σ n):=by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      have hk:=ZbE ih
      have hInt:Continuous (fun u:ℝ => ∫ t in (1:ℝ)..u,kernel (stepApprox σ n) t):=
        (intervalIntegral.differentiable_integral_of_continuous hk).continuous
      exact continuous_const.add (continuous_const.mul (hInt.comp (continuous_const.max continuous_id)))

theorem ZcE (σ:ℝ) (n:ℕ) {u:ℝ} (hu:u ≤ (n:ℝ)+1) :
    stepApprox σ (n+1) u = stepApprox σ n u:=by
  induction n generalizing u with
  | zero => simp only [Nat.cast_zero,zero_add] at hu; simp [stepApprox,max_eq_left hu]
  | succ n ih =>
      change 1+σ*(∫ t in (1:ℝ)..max 1 u,kernel (stepApprox σ (n+1)) t) =
        1+σ*(∫ t in (1:ℝ)..max 1 u,kernel (stepApprox σ n) t)
      apply congrArg (fun I:ℝ => 1+σ*I)
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (le_max_left (1:ℝ) u)] at ht
      have hmax:max 1 u ≤ (n:ℝ)+2:=by
        apply max_le
        · have hn0:=Nat.cast_nonneg (α:=ℝ) n
          linarith
        · push_cast at hu
          linarith
      have htbound:t - 1 ≤ (n:ℝ)+1:=by linarith [ht.2]
      unfold kernel
      rw [ih htbound]

theorem ZbF (σ:ℝ) {n m:ℕ} (hnm:n ≤ m) {u:ℝ}
    (hu:u ≤ (n:ℝ)+1):stepApprox σ m u = stepApprox σ n u:=by
  induction m,hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
      rw [ZcE σ m,ih]
      have hcast:(n:ℝ) ≤ m:=by exact_mod_cast hm
      linarith

noncomputable def delay (σ u:ℝ):ℝ:=stepApprox σ ⌈u⌉₊ u

theorem ZaY (σ:ℝ) (n:ℕ) {u:ℝ} (hu:u ≤ (n:ℝ)+1) :
    delay σ u = stepApprox σ n u:=by
  unfold delay
  have hceil:u ≤ (⌈u⌉₊ : ℝ)+1:=by have h:=Nat.le_ceil u; linarith
  rcases le_total n ⌈u⌉₊ with h | h
  · exact ZbF σ h hu
  · exact (ZbF σ h hceil).symm

theorem ZbG (σ:ℝ):Continuous (delay σ):=by
  apply continuous_iff_continuousAt.mpr
  intro u
  let n:=⌈u⌉₊ + 1
  have hu:u < (n:ℝ)+1:=by have h:=Nat.le_ceil u; dsimp [n]; push_cast; linarith
  have heq:delay σ =ᶠ[𝓝 u] stepApprox σ n:=by
    filter_upwards [Iio_mem_nhds hu] with x hx
    exact ZaY σ n hx.le
  exact (continuousAt_congr heq).mpr (ZcD σ n).continuousAt

theorem delay_initial (σ:ℝ) {u:ℝ} (hu:u ≤ 1):delay σ u = 1:=by
  rw [ZaY σ 0 (by simpa using hu)]
  rfl

theorem ZbH (σ u:ℝ) :
    delay σ u = 1+σ * ∫ t in (1:ℝ)..max 1 u,kernel (delay σ) t:=by
  let n:=⌈u⌉₊
  have hu:u ≤ (n:ℝ):=Nat.le_ceil u
  rw [ZaY σ (n+1) (by push_cast; linarith)]
  change 1+σ*(∫ t in (1:ℝ)..max 1 u,kernel (stepApprox σ n) t) = _
  apply congrArg (fun I:ℝ => 1+σ*I)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (le_max_left (1:ℝ) u)] at ht
  have hmax:max 1 u ≤ (n:ℝ)+1:=max_le (by have hn0:=Nat.cast_nonneg (α:=ℝ) n; linarith) (by linarith)
  have htbound:t - 1 ≤ (n:ℝ)+1:=by linarith [ht.2]
  unfold kernel
  rw [ZaY σ n htbound]

theorem ZcF (σ:ℝ) {u:ℝ} (hu:1 ≤ u) :
    delay σ u = 1+σ * ∫ t in (1:ℝ)..u,delay σ (t - 1)/t:=by
  rw [ZbH σ u,max_eq_right hu]
  apply congrArg (fun I:ℝ => 1+σ*I)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hu] at ht
  simp only [kernel,max_eq_right ht.1]

theorem ZcG (σ:ℝ) {u:ℝ} (hu:1 < u) :
    HasDerivAt (delay σ) (σ*delay σ (u - 1)/u) u:=by
  have hk:=ZbE (ZbG σ)
  have hInt:=intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 1 u)
    hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  have hPrim:=(hInt.const_mul σ).const_add 1
  have heq:delay σ =ᶠ[𝓝 u] (fun x => 1+σ * ∫ t in (1:ℝ)..x,kernel (delay σ) t):=by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    rw [ZbH σ x,max_eq_right hx.le]
  have hD:=hPrim.congr_of_eventuallyEq heq
  simpa only [kernel,max_eq_right hu.le,mul_div_assoc] using hD

end NumberTheoryLean.DelayConstruction

end

section

namespace NumberTheoryLean.DelayUniqueness

end NumberTheoryLean.DelayUniqueness

end

section

namespace NumberTheoryLean.Dickman

open MeasureTheory Filter
open scoped Topology

noncomputable def rho:ℝ → ℝ:=DelayConstruction.delay (-1)

theorem Zan:Continuous rho:=DelayConstruction.ZbG (-1)

theorem rho_initial {u:ℝ} (hu:u ≤ 1):rho u = 1:=DelayConstruction.delay_initial (-1) hu

theorem ZaR {u:ℝ} (hu:1 < u) :
    HasDerivAt rho (-rho (u - 1)/u) u:=by
  simpa only [rho,neg_one_mul] using DelayConstruction.ZcG (-1) hu

theorem rho_integral {u:ℝ} (hu:1 ≤ u) :
    rho u = 1 - ∫ t in (1:ℝ)..u,rho (t - 1)/t:=by
  simpa only [rho,neg_one_mul,sub_eq_add_neg] using DelayConstruction.ZcF (-1) hu

theorem ZcH {u:ℝ} (hu1:1 ≤ u) (hu2:u ≤ 2):rho u = 1 - Real.log u:=by
  rw [rho_integral hu1]
  have hInt:(∫ t in (1:ℝ)..u,rho (t - 1)/t) = ∫ t in (1:ℝ)..u,1/t:=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hu1] at ht
    change rho (t - 1)/t = 1/t
    rw [rho_initial (by linarith [ht.2])]
  rw [hInt,integral_one_div_of_pos (by norm_num) (by linarith),div_one]

noncomputable def primitive (u:ℝ):ℝ:=∫ t in (0:ℝ)..u,rho t

theorem ZbI:Continuous primitive:=
  (intervalIntegral.differentiable_integral_of_continuous Zan).continuous

theorem ZbJ (u:ℝ):HasDerivAt primitive (rho u) u:=
  intervalIntegral.integral_hasDerivAt_right (Zan.intervalIntegrable 0 u)
    Zan.aestronglyMeasurable.stronglyMeasurableAtFilter Zan.continuousAt

noncomputable def ZaN (u:ℝ):ℝ:=u*rho u - (primitive u - primitive (u - 1))

theorem ZcI:Continuous ZaN:=
  (continuous_id.mul Zan).sub (ZbI.sub
    (ZbI.comp (continuous_id.sub continuous_const)))

theorem ZcJ {u:ℝ} (hu:1 < u) :
    HasDerivAt ZaN 0 u:=by
  have hProd:=(hasDerivAt_id u).mul (ZaR hu)
  have hShift:=(ZbJ (u - 1)).comp u ((hasDerivAt_id u).sub_const 1)
  have hDiff:=hProd.sub ((ZbJ u).sub hShift)
  have hvalue:(1*rho u+id u*(-rho (u - 1)/u) - (rho u - rho (u - 1)*1)) = 0:=by
    dsimp only [id_eq]
    field_simp
    ring
  rw [hvalue] at hDiff
  convert! hDiff using 1

theorem ZcK:ZaN 1 = 0:=by
  have hp1:primitive 1 = 1:=by
    unfold primitive
    calc
      (∫ t in (0:ℝ)..1,rho t) = ∫ _t in (0:ℝ)..1,(1:ℝ):=by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num:(0:ℝ) ≤ 1)] at ht
        exact rho_initial ht.2
      _ = 1:=by simp
  have hp0:primitive 0 = 0:=by simp [primitive]
  simp only [ZaN,rho_initial (le_refl 1),one_mul,sub_self,hp1,hp0,sub_zero]

theorem ZaZ {u:ℝ} (hu:1 ≤ u) :
    u*rho u = ∫ t in u - 1..u,rho t:=by
  have hzero:ZaN u = 0:=by
    have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
      ZcI.continuousOn
      (fun x hx => ZcJ hx.1)
      (intervalIntegrable_const:IntervalIntegrable (fun _:ℝ => (0:ℝ)) volume 1 u)
    simpa only [intervalIntegral.integral_zero,ZcK,sub_zero] using hFTC.symm
  have hInt:=intervalIntegral.integral_add_adjacent_intervals
    (Zan.intervalIntegrable (μ:=volume) 0 (u - 1)) (Zan.intervalIntegrable (μ:=volume) (u - 1) u)
  change primitive (u - 1)+(∫ t in u - 1..u,rho t) = primitive u at hInt
  unfold ZaN at hzero
  linarith

theorem ZbK (b:ℝ)
    (hprev : ∀ t:ℝ,0 ≤ t → t ≤ b - 1 → 0 ≤ rho t):AntitoneOn rho (Set.Icc 1 b):=by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 1 b) Zan.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (ZaR hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(ZaR hx.1).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hprev (x - 1) (by linarith [hx.1])
      (by linarith [hx.2]))) (by linarith [hx.1])

theorem ZcL (n:ℕ) : ∀ u:ℝ,0 ≤ u → u ≤ (n:ℝ)+1 → 0 ≤ rho u:=by
  induction n with
  | zero =>
      intro u _ hu
      rw [rho_initial (by simpa only [Nat.cast_zero,zero_add] using hu)]
      norm_num
  | succ n ih =>
      intro u hu0 hu
      have hub:u ≤ (n:ℝ)+2:=by push_cast at hu; linarith
      have hmono:AntitoneOn rho (Set.Icc 1 ((n:ℝ)+2)):=
        ZbK _ (fun t ht0 htb => ih t ht0 (by linarith))
      by_cases hu1:u ≤ 1
      · rw [rho_initial hu1]; norm_num
      · have hu1' : 1 < u:=lt_of_not_ge hu1
        have hpoint : ∀ t ∈ Set.Icc (u - 1) u,rho u ≤ rho t:=by
          intro t ht
          by_cases ht1:1 ≤ t
          · exact hmono ⟨ht1,ht.2.trans hub⟩ ⟨hu1'.le,hub⟩ ht.2
          · rw [rho_initial (le_of_not_ge ht1)]
            have h:=hmono ⟨le_rfl,by linarith⟩ ⟨hu1'.le,hub⟩ hu1'.le
            simpa only [rho_initial (le_refl 1)] using h
        have hint:=intervalIntegral.integral_mono_on (by linarith:u - 1 ≤ u)
          (intervalIntegrable_const:IntervalIntegrable (fun _:ℝ => rho u) volume (u - 1) u)
          (Zan.intervalIntegrable (μ:=volume) (u - 1) u) hpoint
        have hconst:(∫ _t in u - 1..u,rho u) = rho u:=by simp
        rw [hconst,← ZaZ hu1'.le] at hint
        have hprod:0 ≤ (u - 1)*rho u:=by nlinarith
        exact nonneg_of_mul_nonneg_right hprod (by linarith)

theorem rho_nonneg (u:ℝ):0 ≤ rho u:=by
  by_cases hu:u ≤ 1
  · rw [rho_initial hu]; norm_num
  · apply ZcL ⌈u⌉₊ u (by linarith)
    have h:=Nat.le_ceil u
    linarith

theorem rho_antitone:Antitone rho:=by
  intro x y hxy
  by_cases hy:y ≤ 1
  · rw [rho_initial hy,rho_initial (hxy.trans hy)]
  · have hy1:1 < y:=lt_of_not_ge hy
    have hmono:=ZbK y (fun t _ _ => rho_nonneg t)
    by_cases hx:x ≤ 1
    · rw [rho_initial hx]
      have h:=hmono ⟨le_rfl,hy1.le⟩ ⟨hy1.le,le_rfl⟩ hy1.le
      simpa only [rho_initial (le_refl 1)] using h
    · exact hmono ⟨le_of_not_ge hx,hxy⟩ ⟨hy1.le,le_rfl⟩ hxy

theorem rho_half_step {u:ℝ} (hu:1 ≤ u):rho (u - 1/2) ≤ 2*u*rho u:=by
  have hconst:=intervalIntegral.integral_mono_on (by linarith:u - 1 ≤ u - 1/2)
    (intervalIntegrable_const:IntervalIntegrable (fun _:ℝ => rho (u - 1/2)) volume (u - 1) (u - 1/2))
    (Zan.intervalIntegrable (μ:=volume) (u - 1) (u - 1/2))
    (fun t ht => rho_antitone ht.2)
  have hvalue:(∫ _t in u - 1..u - 1/2,rho (u - 1/2)) = (1/2:ℝ)*rho (u - 1/2):=by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hvalue] at hconst
  have hsub:=intervalIntegral.integral_mono_interval (μ:=volume)
    (a:=u - 1) (b:=u - 1/2) (c:=u - 1) (d:=u)
    le_rfl (by linarith) (by linarith)
    (Filter.Eventually.of_forall (fun t => rho_nonneg t))
    (Zan.intervalIntegrable (μ:=volume) (u - 1) u)
  rw [← ZaZ hu] at hsub
  nlinarith

theorem ZcM {u:ℝ} (hu:2 ≤ u):rho (u - 1) ≤ 4*u^2*rho u:=by
  have h1:=rho_half_step (u:=u) (by linarith)
  have h2:=rho_half_step (u:=u - 1/2) (by linarith)
  have harg:u - 1/2 - 1/2 = u - 1:=by ring
  rw [harg] at h2
  calc
    rho (u - 1) ≤ 2*(u - 1/2)*rho (u - 1/2):=h2
    _ ≤ 2*(u - 1/2)*(2*u*rho u):=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (4*u*(u - 1/2))*rho u:=by ring
    _ ≤ 4*u^2*rho u:=mul_le_mul_of_nonneg_right (by nlinarith) (rho_nonneg u)

theorem ZbL {u:ℝ} (hu:u ≤ 2):0 < rho u:=by
  by_cases hu1:u ≤ 1
  · rw [rho_initial hu1]; norm_num
  · have hu1' : 1 < u:=lt_of_not_ge hu1
    rw [ZcH hu1'.le hu]
    have hlog2:Real.log 2 < 1:=by
      have h:=Real.log_lt_log (by norm_num:(0:ℝ) < 2) Real.exp_one_gt_two
      simpa only [Real.log_exp] using h
    have hlogu:=Real.log_le_log (show 0 < u by linarith) hu
    linarith

theorem rho_pos_upto (n:ℕ) : ∀ u:ℝ,u ≤ (n:ℝ)+2 → 0 < rho u:=by
  induction n with
  | zero => intro u hu; exact ZbL (by simpa only [Nat.cast_zero,zero_add] using hu)
  | succ n ih =>
      intro u hu
      by_cases hu2:u ≤ 2
      · exact ZbL hu2
      · have hu2' : 2 < u:=lt_of_not_ge hu2
        have hprev:0 < rho (u - 1):=ih (u - 1) (by push_cast at hu; linarith)
        have hbound:=ZcM hu2'.le
        by_contra hnot
        have hnonpos:rho u ≤ 0:=le_of_not_gt hnot
        have hprod:=mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*u^2 by positivity) hnonpos
        linarith

theorem rho_pos (u:ℝ):0 < rho u:=by
  apply rho_pos_upto ⌈u⌉₊ u
  have h:=Nat.le_ceil u
  linarith

theorem ZcN {u:ℝ} (hu:1 ≤ u):u*rho u ≤ rho (u - 1):=by
  have hInt:=intervalIntegral.integral_mono_on (by linarith:u - 1 ≤ u)
    (Zan.intervalIntegrable (μ:=volume) (u - 1) u)
    (intervalIntegrable_const:IntervalIntegrable (fun _:ℝ => rho (u - 1)) volume (u - 1) u)
    (fun t ht => rho_antitone ht.1)
  have hconst:(∫ _t in u - 1..u,rho (u - 1)) = rho (u - 1):=by simp
  rw [hconst,← ZaZ hu] at hInt
  exact hInt

end NumberTheoryLean.Dickman

end

section

namespace NumberTheoryLean.DickmanDecay

open MeasureTheory Filter
open scoped Topology
open Dickman

noncomputable def hazard (u:ℝ):ℝ:=rho (u - 1)/(u*rho u)

theorem ZcO {u:ℝ} (hu:1 < u):hazard u = -deriv rho u/rho u:=by
  rw [(ZaR hu).deriv]
  unfold hazard
  field_simp

theorem hazard_ge_one {u:ℝ} (hu:2 ≤ u):1 ≤ hazard u:=by
  unfold hazard
  apply (le_div_iff₀ (mul_pos (show 0 < u by linarith) (rho_pos u))).mpr
  simpa only [one_mul] using ZcN (u:=u) (by linarith)

theorem ZcP {u rate:ℝ} (hu:1 < u) (hrate:rate ≤ hazard u) :
    deriv rho u ≤ -rate*rho u:=by
  rw [ZcO hu] at hrate
  have h:=(le_div_iff₀ (rho_pos u)).mp hrate
  linarith

theorem ZbM (T rate a b:ℝ) (hT:2 ≤ T)
    (htail : ∀ t:ℝ,T ≤ t → rate ≤ hazard t) (ha:T ≤ a) (hab:a ≤ b) :
    rho b ≤ rho a*Real.exp (-rate*(b - a)):=by
  let H:ℝ → ℝ:=fun t => Real.exp (rate*t)*rho t
  have hCont:Continuous H:=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul Zan
  have hDeriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt H (Real.exp (rate*t)*(deriv rho t+rate*rho t)) t:=by
    intro t ht
    have ht1:1 < t:=by linarith [ht.1]
    have hExp:=((hasDerivAt_id t).const_mul rate).exp
    have hRho:=(ZaR ht1).differentiableAt.hasDerivAt
    have hProd:=hExp.mul hRho
    convert! hProd using 1
    simp only [id_eq,mul_one]
    ring
  have hMono:AntitoneOn H (Set.Icc a b):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hCont.continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (hDeriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hDeriv t ht).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hd:=ZcP (u:=t) (rate:=rate) (by linarith [ht.1]) (htail t (by linarith [ht.1]))
      linarith
  have hHb:H b ≤ H a:=hMono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  have hQ:rho b ≤ Real.exp (rate*a)*rho a/Real.exp (rate*b):=by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    dsimp [H] at hHb
    nlinarith
  calc
    rho b ≤ Real.exp (rate*a)*rho a/Real.exp (rate*b):=hQ
    _ = rho a*(Real.exp (rate*a)/Real.exp (rate*b)):=by ring
    _ = rho a*Real.exp (-rate*(b - a)):=by rw [← Real.exp_sub]; congr 1; congr 1; ring

theorem ZcQ (rate u:ℝ) (hrate:rate ≠ 0) :
    (∫ t in u - 1..u,Real.exp (-rate*(t - (u - 1)))) = (1 - Real.exp (-rate))/rate:=by
  rw [intervalIntegral.integral_comp_sub_right (fun t:ℝ => Real.exp (-rate*t)) (u - 1)]
  simp only [sub_self,sub_sub_cancel]
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hrate),integral_exp]
  simp only [mul_zero,mul_one,Real.exp_zero,smul_eq_mul]
  field_simp
  ring

theorem ZcR (T rate u:ℝ) (hT:2 ≤ T) (hrate:0 < rate)
    (htail : ∀ t:ℝ,T ≤ t → rate ≤ hazard t) (hu:T+1 ≤ u) :
    rate/(1 - Real.exp (-rate)) ≤ hazard u:=by
  have hu1:1 ≤ u:=by linarith
  have hcomp : ∀ t ∈ Set.Icc (u - 1) u,
      rho t ≤ rho (u - 1)*Real.exp (-rate*(t - (u - 1))):=by
    intro t ht
    exact ZbM T rate (u - 1) t hT htail (by linarith) ht.1
  have hCont:Continuous (fun t:ℝ => rho (u - 1)*Real.exp (-rate*(t - (u - 1)))):=by fun_prop
  have hInt:=intervalIntegral.integral_mono_on (by linarith:u - 1 ≤ u)
    (Zan.intervalIntegrable (μ:=volume) (u - 1) u)
    (hCont.intervalIntegrable (μ:=volume) (u - 1) u) hcomp
  rw [← ZaZ hu1,intervalIntegral.integral_const_mul,
    ZcQ rate u (ne_of_gt hrate)] at hInt
  have he:0 < 1 - Real.exp (-rate):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold hazard
  apply (div_le_div_iff₀ he (mul_pos (show 0 < u by linarith) (rho_pos u))).mpr
  rw [← mul_div_assoc] at hInt
  have hmul:=(le_div_iff₀ hrate).mp hInt
  nlinarith

theorem ZcS (L rate:ℝ) (hrate1:1 ≤ rate) (hrateL:rate ≤ L) :
    rate+Real.exp (-L) ≤ rate/(1 - Real.exp (-rate)):=by
  have hrate0:0 < rate:=by linarith
  have he0:0 < Real.exp (-rate):=Real.exp_pos _
  have hd0:0 < Real.exp (-L):=Real.exp_pos _
  have hle:Real.exp (-L) ≤ Real.exp (-rate):=Real.exp_le_exp.mpr (by linarith)
  have hden:0 < 1 - Real.exp (-rate):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  apply (le_div_iff₀ hden).mpr
  nlinarith [mul_nonneg (show 0 ≤ rate - 1 by linarith) he0.le,mul_nonneg hd0.le he0.le]

theorem ZcT (L:ℝ) (hL:1 ≤ L) (n:ℕ) :
    ∀ u:ℝ,(n:ℝ)+2 ≤ u →
      min L (1+(n:ℝ)*Real.exp (-L)) ≤ hazard u:=by
  induction n with
  | zero =>
      intro u hu
      simp only [Nat.cast_zero,zero_mul,add_zero,min_eq_right hL]
      exact hazard_ge_one (by simpa only [Nat.cast_zero,zero_add] using hu)
  | succ n ih =>
      intro u hu
      let d:=Real.exp (-L)
      let rate:=min L (1+(n:ℝ)*d)
      have hd:0 < d:=Real.exp_pos _
      have hr1:1 ≤ rate:=le_min hL (by have hn:=Nat.cast_nonneg (α:=ℝ) n; nlinarith)
      have hrL:rate ≤ L:=min_le_left _ _
      have htail : ∀ t:ℝ,(n:ℝ)+2 ≤ t → rate ≤ hazard t:=fun t ht => ih t ht
      have hboost:=ZcR ((n:ℝ)+2) rate u
        (by have hn:=Nat.cast_nonneg (α:=ℝ) n; linarith) (by linarith) htail
        (by push_cast at hu; linarith)
      have hgain:=ZcS L rate hr1 hrL
      have hstep:min L (1+((n+1:ℕ):ℝ)*d) ≤ rate+d:=by
        by_cases hcase:L ≤ 1+(n:ℝ)*d
        · have hr:rate = L:=min_eq_left hcase
          rw [hr]
          exact (min_le_left _ _).trans (by linarith)
        · have hr:rate = 1+(n:ℝ)*d:=min_eq_right (le_of_not_ge hcase)
          rw [hr]
          have hm:=min_le_right L (1+((n+1:ℕ):ℝ)*d)
          push_cast at hm ⊢
          linarith
      exact hstep.trans (hgain.trans hboost)

theorem ZcU (rate:ℝ) :
    ∃ T:ℝ,2 ≤ T ∧ ∀ u:ℝ,T ≤ u → rate ≤ hazard u:=by
  let L:=max 1 rate
  let d:=Real.exp (-L)
  have hL:1 ≤ L:=le_max_left _ _
  have hd:0 < d:=Real.exp_pos _
  obtain ⟨n,hn⟩:=exists_nat_ge ((L - 1)/d)
  have hreach:L ≤ 1+(n:ℝ)*d:=by
    have h:=(div_le_iff₀ hd).mp hn
    linarith
  refine ⟨(n:ℝ)+2,by have h:=Nat.cast_nonneg (α:=ℝ) n; linarith,?_⟩
  intro u hu
  have h:=ZcT L hL n u hu
  rw [min_eq_left hreach] at h
  exact (le_max_right 1 rate).trans h

theorem ZcV (rate:ℝ) :
    ∃ C:ℝ,0 < C ∧ ∃ T:ℝ,2 ≤ T ∧ ∀ u:ℝ,T ≤ u →
      rho u ≤ C*Real.exp (-rate*u):=by
  obtain ⟨T,hT,htail⟩:=ZcU rate
  refine ⟨rho T*Real.exp (rate*T),mul_pos (rho_pos T) (Real.exp_pos _),T,hT,?_⟩
  intro u hu
  have h:=ZbM T rate T u hT htail le_rfl hu
  have heq:Real.exp (-rate*(u - T)) = Real.exp (rate*T)*Real.exp (-rate*u):=by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq] at h
  simpa only [mul_assoc] using h

theorem ZcW (rate:ℝ) :
    Tendsto (fun u:ℝ => Real.exp (rate*u)*rho u) atTop (𝓝 0):=by
  obtain ⟨C,hC,T,_,hbound⟩:=ZcV (rate+1)
  have hUpper:(fun u:ℝ => Real.exp (rate*u)*rho u) ≤ᶠ[atTop]
      (fun u => C*Real.exp (-u)):=by
    apply eventually_atTop.mpr
    refine ⟨T,?_⟩
    intro u hu
    have h:=mul_le_mul_of_nonneg_left (hbound u hu) (Real.exp_pos (rate*u)).le
    have heq:Real.exp (rate*u)*(C*Real.exp (-(rate+1)*u)) = C*Real.exp (-u):=by
      calc
        _ = C*(Real.exp (rate*u)*Real.exp (-(rate+1)*u)):=by ring
        _ = _:=by rw [← Real.exp_add]; congr 1; congr 1; ring
    rw [heq] at h
    exact h
  have hLower:(0:ℝ → ℝ) ≤ᶠ[atTop] (fun u:ℝ => Real.exp (rate*u)*rho u):=
    Filter.Eventually.of_forall (fun u => mul_nonneg (Real.exp_pos _).le (rho_nonneg u))
  have hLimit:Tendsto (fun u:ℝ => C*Real.exp (-u)) atTop (𝓝 0):=by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  exact squeeze_zero' hLower hUpper hLimit

theorem ZcX:Tendsto rho atTop (𝓝 0):=by
  simpa only [zero_mul,Real.exp_zero,one_mul] using ZcW 0

end NumberTheoryLean.DickmanDecay

end

section

namespace NumberTheoryLean.DickmanFiniteDecay

open Dickman

end NumberTheoryLean.DickmanFiniteDecay

end

end Erdos970

end OAI

namespace OAI

/-!
# The continuous Dickman distribution function

Continuity and endpoint behavior of the Dickman function determine its
continuous distribution function and the limiting order probabilities.
-/

namespace JointDickman

open Filter Erdos970.NumberTheoryLean
open scoped Topology

noncomputable def dickmanCDF (t:ℝ):ℝ:=
  if t ≤ 0 then 0 else Dickman.rho (1/t)

@[simp] theorem ZcY:dickmanCDF 0 = 0:=by simp [dickmanCDF]

theorem ZcZ {t:ℝ} (ht:1 ≤ t):dickmanCDF t = 1:=by
  rw [dickmanCDF,if_neg (by linarith)]
  apply Dickman.rho_initial
  exact (div_le_one (by linarith:0 < t)).mpr ht

theorem Zda:ContinuousAt dickmanCDF 0:=by
  have hl:Tendsto dickmanCDF (𝓝[≤] (0:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≤ 0:=ht
    simp [dickmanCDF,ht']
  have hr:Tendsto dickmanCDF (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have h:=DickmanDecay.ZcX.comp
      (tendsto_inv_nhdsGT_zero:Tendsto (fun t:ℝ => t⁻¹) (𝓝[>] 0) atTop)
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t:=ht
    simp [dickmanCDF,not_le.mpr ht',one_div]
  have h:=hl.sup hr
  rw [nhdsLE_sup_nhdsGT] at h
  simpa [ContinuousAt] using h

theorem ZaS:Continuous dickmanCDF:=by
  apply continuous_iff_continuousAt.mpr
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have heq:(fun _:ℝ => (0:ℝ)) =ᶠ[𝓝 t] dickmanCDF:=by
      filter_upwards [eventually_lt_nhds ht] with x hx
      simp [dickmanCDF,hx.le]
    have h:Tendsto dickmanCDF (𝓝 t) (𝓝 0):=tendsto_const_nhds.congr' heq
    simpa [ContinuousAt,dickmanCDF,ht.le] using h
  · exact Zda
  · have heq:(fun x:ℝ => Dickman.rho (1/x)) =ᶠ[𝓝 t] dickmanCDF:=by
      filter_upwards [eventually_gt_nhds ht] with x hx
      simp [dickmanCDF,not_le.mpr hx]
    have hcomp:ContinuousAt (fun x:ℝ => Dickman.rho (1/x)) t:=
      Dickman.Zan.continuousAt.comp
        (continuousAt_const.div continuousAt_id (ne_of_gt ht))
    have h:=hcomp.tendsto.congr' heq
    simpa [ContinuousAt,dickmanCDF,not_le.mpr ht] using h

end JointDickman

end OAI

-- OAI.NumberTheory.JointDickman.Amplification.ArithmeticInputs

namespace OAI

namespace JointDickman

open Filter Finset
open scoped Topology

namespace PublishedInputs

def PrimeReciprocalMertensInput:Prop:=
  ∃ M C:ℝ,0 ≤ C ∧ ∀ x:ℝ,2 ≤ x →
    |(∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ)) -
      Real.log (Real.log x) - M| ≤ C/Real.log x

end PublishedInputs

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.MertensDischarge

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem Zdb (N:ℕ) :
    (Icc 2 N).filter Nat.Prime = (Ioc 0 N).filter Nat.Prime:=by
  ext p
  simp only [mem_filter,mem_Icc,mem_Ioc]
  constructor
  · rintro ⟨⟨hp,hN⟩,hprime⟩
    exact ⟨⟨by omega,hN⟩,hprime⟩
  · rintro ⟨⟨_,hN⟩,hprime⟩
    exact ⟨⟨hprime.two_le,hN⟩,hprime⟩

theorem Zba:PublishedInputs.PrimeReciprocalMertensInput:=by
  refine ⟨Erdos970.Mertens.M,Real.log 4+6+Erdos970.Mertens.E₁,?_,?_⟩
  · have hE:=Erdos970.Mertens.E₁.nonneg
    positivity
  · intro x hx
    rw [Zdb]
    exact Erdos970.Mertens.E₂p.abs_le hx

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.PrimeTupleBounds

namespace OAI

namespace JointDickman

open Filter
open scoped Topology BigOperators

def PrimeCountingUpperBound (C y:ℝ):Prop:=
  ∀ t:ℝ,y ≤ t → (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ C*t/Real.log t

noncomputable def largePrimeSet (N y:ℝ):Finset ℕ:=
  (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p:ℝ))

noncomputable def Zao (P:Finset ℕ) (h:ℕ) (N:ℝ):ℕ:=
  ((Fintype.piFinset fun _:Fin h => P).filter
    (fun f => (∏ i,(f i:ℝ)) ≤ N)).card

private theorem Zdc {α β:Type*}
    [DecidableEq α] [DecidableEq β] (A:Finset α) (B:Finset β)
    (Q:α → β → Prop) [∀ a,DecidablePred (Q a)] :
    (((A.product B).filter (fun ab => Q ab.1 ab.2)).card:ℝ) =
      ∑ a ∈ A,((B.filter (Q a)).card:ℝ):=by
  classical
  simp only [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  exact Finset.sum_product' A B (fun a b => ((if Q a b then 1 else 0:ℕ):ℝ))

theorem Zdd {P:Finset ℕ} {C y N r:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ y < (p:ℝ)) (hC:0 ≤ C)
    (hy:1 < y) (hN:0 ≤ N) (hr:0 < r)
    (hcount:PrimeCountingUpperBound C y) :
    ((P.filter (fun p:ℕ => r*(p:ℝ) ≤ N)).card:ℝ) ≤
      (C*N/Real.log y)*(1/r):=by
  classical
  have hlogy:0 < Real.log y:=Real.log_pos hy
  by_cases ht:y ≤ N/r
  · have hsub:P.filter (fun p:ℕ => r*(p:ℝ) ≤ N) ⊆ Nat.primesLE ⌊N/r⌋₊:=by
      intro p hp
      obtain ⟨hpP,hpN⟩:=Finset.mem_filter.mp hp
      apply Nat.mem_primesLE.mpr
      refine ⟨?_,(hP p hpP).1⟩
      apply Nat.le_floor
      exact (le_div_iff₀ hr).mpr (by simpa [mul_comm] using hpN)
    have hcard:((P.filter (fun p:ℕ => r*(p:ℝ) ≤ N)).card:ℝ) ≤
        Nat.primeCounting ⌊N/r⌋₊:=by
      have hc:=Finset.card_le_card hsub
      rw [Nat.primesLE_card_eq_primeCounting] at hc
      exact_mod_cast hc
    have hlog:Real.log y ≤ Real.log (N/r):=
      Real.log_le_log (lt_trans zero_lt_one hy) ht
    calc
      _ ≤ (Nat.primeCounting ⌊N/r⌋₊ : ℝ):=hcard
      _ ≤ C*(N/r)/Real.log (N/r):=hcount _ ht
      _ ≤ C*(N/r)/Real.log y:=
        div_le_div_of_nonneg_left (mul_nonneg hC (div_nonneg hN hr.le)) hlogy hlog
      _ = _:=by ring
  · have hemp:P.filter (fun p:ℕ => r*(p:ℝ) ≤ N) = ∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpP,hpN⟩:=Finset.mem_filter.mp hp
      have hpupper:(p:ℝ) ≤ N/r:=
        (le_div_iff₀ hr).mpr (by simpa [mul_comm] using hpN)
      exact ht ((hP p hpP).2.le.trans hpupper)
    rw [hemp]
    simp only [Finset.card_empty,Nat.cast_zero]
    positivity

private theorem Zde (P:Finset ℕ) (h:ℕ) (N:ℝ) :
    (Zao P (h+1) N:ℝ) ≤
      ∑ f ∈ Fintype.piFinset (fun _:Fin h => P),
        ((P.filter (fun p:ℕ => (∏ i,(f i:ℝ))*(p:ℝ) ≤ N)).card:ℝ):=by
  classical
  let A:Finset (Fin (h+1) → ℕ):=(Fintype.piFinset fun _:Fin (h+1) => P).filter
    (fun f:Fin (h+1) → ℕ => (∏ i,(f i:ℝ)) ≤ N)
  let B:Finset ((Fin h → ℕ) × ℕ):=
    ((Fintype.piFinset fun _:Fin h => P).product P).filter
      (fun fp:(Fin h → ℕ) × ℕ => (∏ i,(fp.1 i:ℝ))*(fp.2:ℝ) ≤ N)
  have hmap:Set.MapsTo (fun f:Fin (h+1) → ℕ => (Fin.tail f,f 0)) A B:=by
    intro f hf
    obtain ⟨hfP,hfN⟩:=Finset.mem_filter.mp hf
    have hall:=Fintype.mem_piFinset.mp hfP
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hall i.succ),hall 0⟩,?_⟩
    change (∏ i:Fin h,(f i.succ:ℝ))*(f 0:ℝ) ≤ N
    have hprod:=Fin.prod_univ_succ (fun i:Fin (h+1) => (f i:ℝ))
    rw [hprod] at hfN
    simpa only [mul_comm] using hfN
  have hinj:(↑A:Set (Fin (h+1) → ℕ)).InjOn
      (fun f => (Fin.tail f,f 0)):=by
    intro f hf g hg heq
    have htail:=congrArg Prod.fst heq
    have hzero:=congrArg Prod.snd heq
    ext i
    exact Fin.cases hzero (fun j => congrFun htail j) i
  have hc:(A.card:ℝ) ≤ B.card:=by
    exact Nat.cast_le.mpr (Finset.card_le_card_of_injOn _ hmap hinj)
  calc
    _ = (A.card:ℝ):=rfl
    _ ≤ (B.card:ℝ):=hc
    _ = _:=Zdc (Fintype.piFinset fun _:Fin h => P) P
      (fun (f:Fin h → ℕ) (p:ℕ) => (∏ i,(f i:ℝ))*(p:ℝ) ≤ N)

theorem ZbN {P:Finset ℕ} {C y N:ℝ} (h:ℕ)
    (hP : ∀ p ∈ P,p.Prime ∧ y < (p:ℝ)) (hC:0 ≤ C)
    (hy:1 < y) (hN:0 ≤ N) (hcount:PrimeCountingUpperBound C y) :
    (Zao P (h+1) N:ℝ) ≤
      (C*N/Real.log y)*(∑ p ∈ P,1/(p:ℝ))^h:=by
  classical
  calc
    _ ≤ ∑ f ∈ Fintype.piFinset (fun _:Fin h => P),
        ((P.filter (fun p:ℕ => (∏ i,(f i:ℝ))*(p:ℝ) ≤ N)).card:ℝ):=
      Zde P h N
    _ ≤ ∑ f ∈ Fintype.piFinset (fun _:Fin h => P),
        (C*N/Real.log y)*(1 / ∏ i,(f i:ℝ)):=by
      apply Finset.sum_le_sum
      intro f hf
      apply Zdd hP hC hy hN _ hcount
      apply Finset.prod_pos
      intro i _
      exact lt_trans (lt_trans zero_lt_one hy)
        (hP (f i) (Fintype.mem_piFinset.mp hf i)).2
    _ = (C*N/Real.log y)*(∑ p ∈ P,1/(p:ℝ))^h:=by
      rw [← Finset.mul_sum,Finset.sum_pow']
      congr 1
      apply Finset.sum_congr rfl
      intro f _
      simp only [one_div,Finset.prod_inv_distrib]

theorem Zdf {C y N:ℝ} (h:ℕ) (hC:0 ≤ C)
    (hy:1 < y) (hN:0 ≤ N) (hcount:PrimeCountingUpperBound C y) :
    (Zao (largePrimeSet N y) (h+1) N:ℝ) ≤
      (C*N/Real.log y)*(∑ p ∈ largePrimeSet N y,1/(p:ℝ))^h:=by
  apply ZbN h _ hC hy hN hcount
  intro p hp
  obtain ⟨hpP,hpy⟩:=Finset.mem_filter.mp hp
  exact ⟨(Nat.mem_primesLE.mp hpP).2,hpy⟩

theorem Zdg (h:ℕ) {c C K:ℝ}
    (hc:0 < c) (hC:0 ≤ C)
    (hcount : ∀ᶠ N:ℝ in atTop,PrimeCountingUpperBound C (N^c))
    (hrecip : ∀ᶠ N:ℝ in atTop,
      (∑ p ∈ largePrimeSet N (N^c),1/(p:ℝ)) ≤ K) :
    Tendsto (fun N:ℝ =>
      (Zao (largePrimeSet N (N^c)) (h+1) N:ℝ)/N)
      atTop (𝓝 0):=by
  have hlog:Tendsto (fun N:ℝ => Real.log (N^c)) atTop atTop:=
    Real.tendsto_log_atTop.comp (tendsto_rpow_atTop hc)
  have hlim:Tendsto (fun N:ℝ => C*K^h/Real.log (N^c)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop hlog
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with N hN
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  · filter_upwards [hcount,hrecip,eventually_gt_atTop (1:ℝ)] with N hCN hKN hN
    have hN0:0 < N:=lt_trans zero_lt_one hN
    have hy:1 < N^c:=Real.one_lt_rpow hN hc
    have hlogpos:0 < Real.log (N^c):=Real.log_pos hy
    have hsum0:0 ≤ ∑ p ∈ largePrimeSet N (N^c),1/(p:ℝ):=by
      apply Finset.sum_nonneg
      intro p hp
      positivity
    have hpowers:=pow_le_pow_left₀ hsum0 hKN h
    have hbound:=(Zdf h hC hy hN0.le hCN).trans
      (mul_le_mul_of_nonneg_left hpowers (by positivity))
    calc
      _ ≤ ((C*N/Real.log (N^c))*K^h)/N:=
        div_le_div_of_nonneg_right hbound hN0.le
      _ = C*K^h/Real.log (N^c):=by field_simp

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.PrimeIntervalSums

namespace OAI

namespace JointDickman

open Filter Finset
open scoped Topology

noncomputable def ZaB (x:ℝ):ℝ:=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊,1/(p:ℝ)

theorem Zdh (N:ℕ) :
    Nat.primesLE N = (Icc 2 N).filter Nat.Prime:=by
  apply Finset.ext
  intro p
  simp only [Nat.mem_primesLE,mem_filter,mem_Icc]
  constructor
  · rintro ⟨hle,hp⟩
    exact ⟨⟨hp.two_le,hle⟩,hp⟩
  · rintro ⟨⟨_,hle⟩,hp⟩
    exact ⟨hle,hp⟩

theorem ZbO
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ M:ℝ,Tendsto (fun x:ℝ => ZaB x - Real.log (Real.log x))
      atTop (𝓝 M):=by
  obtain ⟨M,C,_,hC⟩:=hM
  refine ⟨M,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hlim:Tendsto (fun x:ℝ => C/Real.log x) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  simpa [Real.norm_eq_abs,ZaB,Zdh] using hC x hx

theorem Zdi {N y:ℝ} (hy:0 ≤ y) :
    largePrimeSet N y = Nat.primesLE ⌊N⌋₊ \ Nat.primesLE ⌊y⌋₊:=by
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff]
  simp only [largePrimeSet,Finset.mem_filter,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpN,hp⟩,hpy⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    rintro ⟨hpy',_⟩
    exact (not_le_of_gt hpy) ((Nat.le_floor_iff hy).mp hpy')
  · rintro ⟨⟨hpN,hp⟩,hnot⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    by_contra h
    exact hnot ⟨Nat.le_floor (le_of_not_gt h),hp⟩

theorem ZbP {N y:ℝ} (hy:0 ≤ y) (hyN:y ≤ N) :
    (∑ p ∈ largePrimeSet N y,1/(p:ℝ)) = ZaB N - ZaB y:=by
  have hsub:Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊N⌋₊:=by
    intro p hp
    obtain ⟨hpy,hp⟩:=Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpy.trans (Nat.floor_mono hyN),hp⟩
  rw [Zdi hy]
  exact eq_sub_of_add_eq (sum_sdiff hsub)

theorem Zbm
    (hM:PublishedInputs.PrimeReciprocalMertensInput) {c:ℝ}
    (hc:0 < c) (hc1:c ≤ 1) :
    Tendsto (fun N:ℝ => ∑ p ∈ largePrimeSet N (N^c),1/(p:ℝ))
      atTop (𝓝 (-Real.log c)):=by
  obtain ⟨M,hrem⟩:=ZbO hM
  have hpower:Tendsto (fun N:ℝ => N^c) atTop atTop:=tendsto_rpow_atTop hc
  have hlim:=(hrem.sub (hrem.comp hpower)).sub_const (Real.log c)
  have heq:(fun N:ℝ =>
      (ZaB N - Real.log (Real.log N)) -
      (ZaB (N^c) - Real.log (Real.log (N^c))) - Real.log c) =ᶠ[atTop]
      (fun N:ℝ => ∑ p ∈ largePrimeSet N (N^c),1/(p:ℝ)):=by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with N hN
    have hN0:0 < N:=lt_trans zero_lt_one hN
    have hlog:0 < Real.log N:=Real.log_pos hN
    have hpN:N^c ≤ N:=by
      simpa using Real.rpow_le_rpow_of_exponent_le hN.le hc1
    rw [ZbP (Real.rpow_nonneg hN0.le c) hpN,
      Real.log_rpow hN0,Real.log_mul hc.ne' hlog.ne']
    ring
  simpa using hlim.congr' heq

namespace PublishedInputs

def ChebyshevPrimeCountingInput:Prop:=
  ∃ C:ℝ,0 ≤ C ∧ ∀ t:ℝ,2 ≤ t →
    (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ C*t/Real.log t

end PublishedInputs

theorem Zdj
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
    (hCheb:PublishedInputs.ChebyshevPrimeCountingInput)
    (h:ℕ) {c:ℝ} (hc:0 < c) (hc1:c ≤ 1) :
    Tendsto (fun N:ℝ =>
      (Zao (largePrimeSet N (N^c)) (h+1) N:ℝ)/N)
      atTop (𝓝 0):=by
  obtain ⟨C,hC,hcount⟩:=hCheb
  have hrecip:=Zbm hM hc hc1
  apply Zdg h hc hC
  · filter_upwards [(tendsto_rpow_atTop hc).eventually (eventually_ge_atTop (2:ℝ))] with N hN
    intro t ht
    exact hcount t (hN.trans ht)
  · have hb:=hrecip.eventually (Iio_mem_nhds (lt_add_one (-Real.log c)))
    exact hb.mono (fun _ hh => hh.le)

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.PrimeLogIntervals

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem Zdk {a b:ℝ} (ha:0 < a) (hab:a ≤ b) :
    Tendsto (fun x:ℝ => ∑ p ∈ largePrimeSet (x^b) (x^a),1/(p:ℝ))
      atTop (𝓝 (Real.log b-Real.log a)):=by
  have hb:0 < b:=ha.trans_le hab
  obtain ⟨M,hM⟩:=ZbO Zba
  have hlim:=((hM.comp (tendsto_rpow_atTop hb)).sub
    (hM.comp (tendsto_rpow_atTop ha))).add_const (Real.log b-Real.log a)
  have heq:(fun x:ℝ =>
      (ZaB (x^b)-Real.log (Real.log (x^b))) -
      (ZaB (x^a)-Real.log (Real.log (x^a))) +
        (Real.log b-Real.log a)) =ᶠ[atTop]
      (fun x:ℝ => ∑ p ∈ largePrimeSet (x^b) (x^a),1/(p:ℝ)):=by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have hx0:0 < x:=by linarith
    have hlog:0 < Real.log x:=Real.log_pos hx
    rw [ZbP (Real.rpow_nonneg hx0.le a)
      (Real.rpow_le_rpow_of_exponent_le hx.le hab),
      Real.log_rpow hx0,Real.log_rpow hx0,
      Real.log_mul hb.ne' hlog.ne',Real.log_mul ha.ne' hlog.ne']
    ring
  simpa only [sub_self,zero_add] using hlim.congr' heq

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.PrimeLogMeasure

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

noncomputable def finiteDirac (t:ℝ):FiniteMeasure ℝ:=
  ⟨Measure.dirac t,inferInstance⟩

noncomputable def Zag (c x:ℝ):FiniteMeasure ℝ:=
  ∑ p ∈ largePrimeSet x (x^c),
    (Real.toNNReal (1/(p:ℝ))) • finiteDirac (Real.log p/Real.log x)

open Classical in
theorem Zbn (c x:ℝ) (s:Set ℝ) :
    ((Zag c x) s:ℝ) =
      ∑ p ∈ largePrimeSet x (x^c),
        if Real.log p/Real.log x ∈ s then 1/(p:ℝ) else 0:=by
  classical
  unfold Zag
  induction largePrimeSet x (x^c) using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    simp only [sum_insert hp,FiniteMeasure.coeFn_add,Pi.add_apply,
      NNReal.coe_add,FiniteMeasure.smul_apply,smul_eq_mul,NNReal.coe_mul,ih]
    congr 1
    by_cases h:Real.log p/Real.log x ∈ s <;>
      simp [finiteDirac,Measure.dirac_apply,h]

theorem Zbb {x:ℝ} (hx:1 < x) {p:ℕ}
    (hp:0 < p) (a b:ℝ) :
    Real.log p/Real.log x ∈ Set.Ioc a b ↔ x^a < p ∧ (p:ℝ) ≤ x^b:=by
  have hx0:0 < x:=zero_lt_one.trans hx
  have hp0:(0:ℝ) < p:=by exact_mod_cast hp
  have hlog:0 < Real.log x:=Real.log_pos hx
  rw [Set.mem_Ioc,lt_div_iff₀ hlog,div_le_iff₀ hlog]
  constructor
  · rintro ⟨ha,hb⟩
    constructor
    · apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hx0 a) hp0).mp
      simpa only [Real.log_rpow hx0,mul_comm] using ha
    · apply (Real.log_le_log_iff hp0 (Real.rpow_pos_of_pos hx0 b)).mp
      simpa only [Real.log_rpow hx0,mul_comm] using hb
  · rintro ⟨ha,hb⟩
    constructor
    · have:=(Real.log_lt_log_iff (Real.rpow_pos_of_pos hx0 a) hp0).mpr ha
      simpa only [Real.log_rpow hx0,mul_comm] using this
    · have:=(Real.log_le_log_iff hp0 (Real.rpow_pos_of_pos hx0 b)).mpr hb
      simpa only [Real.log_rpow hx0,mul_comm] using this

theorem Zdl {c x a b:ℝ} (hx:1 < x)
    (hca:c ≤ a) (hb:b ≤ 1) :
    ((Zag c x) (Set.Ioc a b):ℝ) =
      ∑ p ∈ largePrimeSet (x^b) (x^a),1/(p:ℝ):=by
  classical
  rw [Zbn]
  trans ∑ p ∈ (largePrimeSet x (x^c)).filter (fun p:ℕ => Real.log p/Real.log x ∈ Set.Ioc a b),1/(p:ℝ)
  · symm
    convert sum_filter (s:=largePrimeSet x (x^c)) (p:=fun p:ℕ => Real.log p/Real.log x ∈ Set.Ioc a b) (f:=fun p => 1/(p:ℝ)) using 1
    congr 3
    funext p
    split_ifs <;> rfl
  apply sum_congr
  · ext p
    have hx0:0 < x:=zero_lt_one.trans hx
    have hcb:x^c ≤ x^a:=Real.rpow_le_rpow_of_exponent_le hx.le hca
    have hbx:x^b ≤ x:=by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le hb
    simp only [mem_filter,largePrimeSet,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨hpN,hp⟩,hpc⟩,hloc⟩
      obtain ⟨hpa,hpb⟩:=(Zbb hx hp.pos a b).mp hloc
      exact ⟨⟨Nat.le_floor hpb,hp⟩,hpa⟩
    · rintro ⟨⟨hpN,hp⟩,hpa⟩
      have hpb:(p:ℝ) ≤ x^b:=(Nat.le_floor_iff (Real.rpow_nonneg hx0.le b)).mp hpN
      exact ⟨⟨⟨Nat.le_floor (hpb.trans hbx),hp⟩,hcb.trans_lt hpa⟩,
        (Zbb hx hp.pos a b).mpr ⟨hpa,hpb⟩⟩
  · intros; rfl

theorem Zdm {c a b:ℝ}
    (ha:0 < a) (hca:c ≤ a) (hab:a ≤ b) (hb:b ≤ 1) :
    Tendsto (fun x => ((Zag c x) (Set.Ioc a b):ℝ))
      atTop (𝓝 (Real.log b-Real.log a)):=by
  apply (Zdk ha hab).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  exact (Zdl hx hca hb).symm

noncomputable def Zbo (c:ℝ):FiniteMeasure ℝ:=
  ⟨volume.restrict (Set.Ioc (Real.log c) 0),inferInstance⟩

noncomputable def Zaa (c:ℝ):FiniteMeasure ℝ:=
  (Zbo c).map Real.exp

theorem ZbQ {c a b:ℝ}
    (hc:0 < c) (hca:c ≤ a) (hab:a ≤ b) (hb:b ≤ 1) :
    ((Zaa c) (Set.Ioc a b):ℝ) = Real.log b-Real.log a:=by
  have ha:0 < a:=hc.trans_le hca
  have hb0:0 < b:=ha.trans_le hab
  have hpre:Real.exp ⁻¹' Set.Ioc a b = Set.Ioc (Real.log a) (Real.log b):=by
    ext t
    simp only [Set.mem_preimage,Set.mem_Ioc,← Real.log_lt_iff_lt_exp ha,
      ← Real.le_log_iff_exp_le hb0]
  have hsub:Set.Ioc (Real.log a) (Real.log b) ⊆ Set.Ioc (Real.log c) 0:=by
    intro t ht
    exact ⟨(Real.log_le_log hc hca).trans_lt ht.1,
      ht.2.trans (Real.log_nonpos hb0.le hb)⟩
  rw [Zaa,FiniteMeasure.map_apply _ Real.measurable_exp measurableSet_Ioc,
    hpre,Zbo,FiniteMeasure.mk_apply,Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.mpr hsub,Real.volume_Ioc]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log ha hab))

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.PrimeMeasureSupport

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem Zdn (c:ℝ) {x:ℝ} (hx:1 < x) :
    Zag c x (Set.Ioc c 1)ᶜ = 0:=by
  apply NNReal.coe_injective
  rw [Zbn,NNReal.coe_zero]
  apply sum_eq_zero
  intro p hp
  obtain ⟨hpm,hpc⟩:=mem_filter.mp hp
  obtain ⟨hpN,hp⟩:=Nat.mem_primesLE.mp hpm
  have hpx:(p:ℝ) ≤ x:=(Nat.le_floor_iff (by linarith:0 ≤ x)).mp hpN
  have hloc:=(Zbb hx hp.pos c 1).mpr
    (show x^c < p ∧ (p:ℝ) ≤ x^1 by simpa using And.intro hpc hpx)
  exact if_neg (by simpa only [Set.mem_compl_iff,not_not] using hloc)

theorem ZbR (μ:FiniteMeasure ℝ) {s:Set ℝ}
    (hμ:μ sᶜ = 0) {t:Set ℝ} (ht:MeasurableSet t):μ (t ∩ s) = μ t:=by
  have hnull:(μ:Measure ℝ) sᶜ = 0:=(μ.null_iff_toMeasure_null _).mp hμ
  have hr:(μ:Measure ℝ).restrict s = μ:=by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    exact hnull
  apply (ENNReal.coe_inj).mp
  simp only [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rw [← Measure.restrict_apply ht,hr]

theorem ZbS (μ:FiniteMeasure ℝ) {c:ℝ}
    (hμ:μ (Set.Ioc c 1)ᶜ = 0) (a b:ℝ) :
    μ (Set.Ioc a b) = μ (Set.Ioc (max a c) (min b 1)):=by
  rw [← Set.Ioc_inter_Ioc]
  exact (ZbR μ hμ measurableSet_Ioc).symm

theorem Zdo (c x:ℝ) :
    ((Zag c x).mass:ℝ) = ∑ p ∈ largePrimeSet x (x^c),1/(p:ℝ):=by
  rw [FiniteMeasure.mass,Zbn]
  simp

theorem ZaT {c:ℝ} (hc:0 < c) :
    Zaa c (Set.Ioc c 1)ᶜ = 0:=by
  rw [Zaa,
    FiniteMeasure.map_apply _ Real.measurable_exp measurableSet_Ioc.compl,
    Zbo,FiniteMeasure.mk_apply,
    Measure.restrict_apply (Real.measurable_exp measurableSet_Ioc.compl)]
  have he:(Real.exp ⁻¹' (Set.Ioc c 1)ᶜ) ∩ Set.Ioc (Real.log c) 0 = ∅:=by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro t ⟨ht,htc,ht0⟩
    apply ht
    change c < Real.exp t ∧ Real.exp t ≤ 1
    exact ⟨(Real.log_lt_iff_lt_exp hc).mp htc,by simpa using Real.exp_le_exp.mpr ht0⟩
  rw [he]
  simp

theorem Zbc {c:ℝ} (hc:0 < c) (hc1:c ≤ 1) :
    ((Zaa c).mass:ℝ) = -Real.log c:=by
  have he:=ZbR (Zaa c)
    (ZaT hc) MeasurableSet.univ
  simp only [Set.univ_inter] at he
  rw [FiniteMeasure.mass,← he,
    ZbQ hc le_rfl hc1 le_rfl,Real.log_one,zero_sub]

theorem Zdp {c:ℝ} (hc:0 < c) (hc1:c ≤ 1) :
    Tendsto (fun x => ((Zag c x).mass:ℝ)) atTop
      (𝓝 ((Zaa c).mass:ℝ)):=by
  rw [Zbc hc hc1]
  apply (Zbm Zba hc hc1).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  exact (Zdo c x).symm

theorem Zdq {c:ℝ} (hc:0 < c)
    (a b:ℝ) :
    Tendsto (fun x => ((Zag c x) (Set.Ioc a b):ℝ)) atTop
      (𝓝 ((Zaa c) (Set.Ioc a b):ℝ)):=by
  have he:(fun x => ((Zag c x) (Set.Ioc a b):ℝ)) =ᶠ[atTop]
      (fun x => ((Zag c x) (Set.Ioc (max a c) (min b 1)):ℝ)):=by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact congrArg ((↑):ℝ≥0 → ℝ)
      (ZbS _ (Zdn c hx) a b)
  rw [ZbS _ (ZaT hc) a b]
  by_cases hab:max a c ≤ min b 1
  · rw [ZbQ hc (le_max_right _ _) hab (min_le_right _ _)]
    exact (Zdm (hc.trans_le (le_max_right _ _))
      (le_max_right _ _) hab (min_le_right _ _)).congr' he.symm
  · have hempty:Set.Ioc (max a c) (min b 1) = ∅:=Set.Ioc_eq_empty_of_le (le_of_not_ge hab)
    have ht:Tendsto (fun x => ((Zag c x) (Set.Ioc (max a c) (min b 1)):ℝ))
        atTop (𝓝 ((Zaa c) (Set.Ioc (max a c) (min b 1)):ℝ)):=by
      simp only [hempty,FiniteMeasure.coeFn_def,measure_empty,ENNReal.toNNReal_zero,NNReal.coe_zero]
      exact tendsto_const_nhds
    exact ht.congr' he.symm

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.PrimeMeasureWeak

namespace OAI

namespace JointDickman
open Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem Zdr {μ:ℝ → FiniteMeasure ℝ} {ν:FiniteMeasure ℝ}
    (hν:ν ≠ 0)
    (hm:Tendsto (fun x => (μ x).mass) atTop (𝓝 ν.mass))
    (hi : ∀ a b:ℝ,Tendsto (fun x => μ x (Set.Ioc a b)) atTop (𝓝 (ν (Set.Ioc a b)))) :
    Tendsto μ atTop (𝓝 ν):=by
  have hm0:ν.mass ≠ 0:=ν.mass_nonzero_iff.mpr hν
  have hnz : ∀ᶠ x in atTop,μ x ≠ 0:=by
    filter_upwards [hm.eventually (eventually_ne_nhds hm0)] with x hx
    exact (μ x).mass_nonzero_iff.mp hx
  have hn:Tendsto (fun x => (μ x).normalize) atTop (𝓝 ν.normalize):=by
    apply (isPiSystem_Ioc (id:ℝ → ℝ) (id:ℝ → ℝ)).tendsto_probabilityMeasure_of_tendsto_of_mem
    · rintro s ⟨a,b,hab,rfl⟩
      exact measurableSet_Ioc
    · intro u hu x hx
      obtain ⟨a,b,hx',hsub⟩:=mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds hx)
      let b':=(x+b)/2
      have hxb:x < b':=by dsimp [b']; linarith [hx'.2]
      have hbb:b' < b:=by dsimp [b']; linarith [hx'.2]
      refine ⟨Set.Ioc a b',⟨a,b',hx'.1.trans hxb,rfl⟩,Ioc_mem_nhds hx'.1 hxb,?_⟩
      intro y hy
      exact hsub ⟨hy.1,hy.2.trans_lt hbb⟩
    · rintro s ⟨a,b,hab,rfl⟩
      have ht:=(hm.inv₀ hm0).mul (hi a b)
      rw [← ν.normalize_eq_of_nonzero hν] at ht
      apply ht.congr'
      filter_upwards [hnz] with x hx
      exact ((μ x).normalize_eq_of_nonzero hx _).symm
  exact (FiniteMeasure.tendsto_normalize_iff_tendsto hν).mp ⟨hn,hm⟩

theorem Zds {c:ℝ} (hc:0 < c) (hc1:c < 1) :
    Tendsto (Zag c) atTop (𝓝 (Zaa c)):=by
  have hm0:(Zaa c).mass ≠ 0:=by
    intro h
    have hz:=congrArg ((↑):ℝ≥0 → ℝ) h
    rw [Zbc hc hc1.le,NNReal.coe_zero] at hz
    have:Real.log c < 0:=Real.log_neg hc hc1
    linarith
  apply Zdr ((Zaa c).mass_nonzero_iff.mp hm0)
  · exact NNReal.tendsto_coe.mp (Zdp hc hc1.le)
  · intro a b
    exact NNReal.tendsto_coe.mp (Zdq hc a b)

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.PrimeProductMeasure

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem Zdt {ι:Type*} [Fintype ι]
    (μ:ι → FiniteMeasure ℝ) :
    FiniteMeasure.pi μ = (∏ i,(μ i).mass) •
      (ProbabilityMeasure.pi (fun i => (μ i).normalize)).toFiniteMeasure:=by
  apply FiniteMeasure.toMeasure_injective
  apply Measure.pi_eq
  intro s hs
  have he:(∏ i,(μ i).mass)*(∏ i,(μ i).normalize (s i)) = ∏ i,μ i (s i):=by
    rw [← prod_mul_distrib]
    exact prod_congr rfl (fun i _ => ((μ i).self_eq_mass_mul_normalize (s i)).symm)
  simp only [FiniteMeasure.toMeasure_smul,ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    ProbabilityMeasure.toMeasure_pi,Measure.coe_nnreal_smul_apply,Measure.pi_pi,
    ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact_mod_cast he

theorem Zdu {c:ℝ} (hc:0 < c) (hc1:c < 1) (h:ℕ) :
    Tendsto (fun x => FiniteMeasure.pi (fun _:Fin h => Zag c x)) atTop
      (𝓝 (FiniteMeasure.pi (fun _:Fin h => Zaa c))):=by
  have ht:=Zds hc hc1
  have hm0:Zaa c ≠ 0:=by
    intro hz
    have hm:=Zbc hc hc1.le
    rw [hz,FiniteMeasure.zero_mass,NNReal.coe_zero] at hm
    linarith [Real.log_neg hc hc1]
  have hn:=FiniteMeasure.tendsto_normalize_of_tendsto ht hm0
  have hp:Tendsto (fun x => ProbabilityMeasure.pi (fun _:Fin h => (Zag c x).normalize))
      atTop (𝓝 (ProbabilityMeasure.pi (fun _:Fin h => (Zaa c).normalize))):=
    ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr (fun _ => hn))
  have hm:=tendsto_finsetProd (univ:Finset (Fin h)) (fun _ _ => ht.mass)
  have hh:=hm.smul (ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp hp)
  simpa only [Function.comp_apply,← Zdt] using hh

theorem Zdv {Ω ι:Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω] [Nonempty Ω]
    {F:Filter ι} {μ:ι → FiniteMeasure Ω} {ν:FiniteMeasure Ω}
    (hμ:Tendsto μ F (𝓝 ν)) (hν:ν ≠ 0) {s:Set Ω}
    (hs:ν (frontier s) = 0):Tendsto (fun x => μ x s) F (𝓝 (ν s)):=by
  have hs' : ν.normalize (frontier s) = 0:=by
    rw [ν.normalize_eq_of_nonzero hν,hs,mul_zero]
  have ht:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
    (FiniteMeasure.tendsto_normalize_of_tendsto hμ hν) hs'
  have hh:=hμ.mass.mul ht
  simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using hh

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Amplification.AtomicProductMeasure

namespace OAI

namespace JointDickman
open Finset MeasureTheory
open scoped NNReal ENNReal

noncomputable def Zbd {Ω:Type*} [MeasurableSpace Ω] (t:Ω):FiniteMeasure Ω:=
  ⟨Measure.dirac t,inferInstance⟩

open Classical in
theorem ZbT {Ω:Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (t:Ω) (s:Set Ω):Zbd t s = if t ∈ s then 1 else 0:=by
  by_cases h:t ∈ s <;> simp [Zbd,Measure.dirac_apply,h]

theorem ZbU {Ω β:Type*} [MeasurableSpace Ω]
    (P:Finset β) (μ:β → FiniteMeasure Ω) (s:Set Ω) :
    (∑ p ∈ P,μ p) s = ∑ p ∈ P,μ p s:=by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih => simp only [sum_insert hp,FiniteMeasure.coeFn_add,Pi.add_apply,ih]

noncomputable def ZaU (P:Finset ℕ) (w:ℕ → ℝ≥0) (f:ℕ → ℝ):FiniteMeasure ℝ:=
  ∑ p ∈ P,w p • Zbd (f p)

noncomputable def Zbe (P:Finset ℕ) (w:ℕ → ℝ≥0) (f:ℕ → ℝ) (h:ℕ) :
    FiniteMeasure (Fin h → ℝ):=
  ∑ v ∈ Fintype.piFinset (fun _:Fin h => P),
    (∏ i,w (v i)) • Zbd (fun i => f (v i))

open Classical in
theorem Zdw (P:Finset ℕ) (w:ℕ → ℝ≥0) (f:ℕ → ℝ) (s:Set ℝ) :
    ZaU P w f s = ∑ p ∈ P,if f p ∈ s then w p else 0:=by
  rw [ZaU,ZbU]
  apply sum_congr rfl
  intro p hp
  rw [FiniteMeasure.smul_apply,smul_eq_mul,ZbT]
  split_ifs <;> simp

open Classical in
theorem ZbV (P:Finset ℕ) (w:ℕ → ℝ≥0) (f:ℕ → ℝ)
    (h:ℕ) (s:Set (Fin h → ℝ)) :
    Zbe P w f h s = ∑ v ∈ Fintype.piFinset (fun _:Fin h => P),
      if (fun i => f (v i)) ∈ s then ∏ i,w (v i) else 0:=by
  rw [Zbe,ZbU]
  apply sum_congr rfl
  intro v hv
  rw [FiniteMeasure.smul_apply,smul_eq_mul,ZbT]
  split_ifs <;> simp

theorem Zdx (P:Finset ℕ) (w:ℕ → ℝ≥0) (f:ℕ → ℝ) (h:ℕ) :
    FiniteMeasure.pi (fun _:Fin h => ZaU P w f) = Zbe P w f h:=by
  classical
  apply FiniteMeasure.toMeasure_injective
  apply Measure.pi_eq
  intro s hs
  have he:Zbe P w f h (Set.pi Set.univ s) =
      ∏ i,ZaU P w f (s i):=by
    rw [ZbV]
    simp only [Set.mem_pi,Set.mem_univ,forall_true_left]
    calc
      _ = ∑ v ∈ Fintype.piFinset (fun _:Fin h => P),
          ∏ i,if f (v i) ∈ s i then w (v i) else 0:=by
        apply sum_congr rfl
        intro v hv
        rw [Fintype.prod_ite_zero]
        split_ifs <;> rfl
      _ = ∏ i:Fin h,∑ p ∈ P,if f p ∈ s i then w p else 0:=
        by
          symm
          rw [prod_univ_sum]
      _ = _:=by simp only [Zdw]
  simp only [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact_mod_cast he

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Amplification.ChebyshevDischarge

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem Zdy (N:ℕ):Nat.primeCounting N ≤ N:=by
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc
    _ ≤ (Icc 1 N).card:=card_le_card (fun p hp =>
      mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le,(Nat.mem_primesLE.mp hp).1⟩)
    _ = N:=by simp

theorem ZbW:PublishedInputs.ChebyshevPrimeCountingInput:=by
  obtain ⟨x₀,hx₀⟩:=eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (by norm_num:(0:ℝ) < 1))
  let C:ℝ:=max (Real.log 4+1) (Real.log (max 2 x₀))
  have hC:0 ≤ C:=(by positivity:(0:ℝ) ≤ Real.log 4+1).trans (le_max_left _ _)
  refine ⟨C,hC,fun x hx => ?_⟩
  have hlog:0 < Real.log x:=Real.log_pos (by linarith)
  by_cases hxx:x₀ ≤ x
  · exact (hx₀ x hxx).trans (by
      apply div_le_div_of_nonneg_right _ hlog.le
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · have hpn:(Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ):=by
      exact_mod_cast Zdy ⌊x⌋₊
    have hp:(Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x:=
      hpn.trans (Nat.floor_le (by linarith))
    have hlC:Real.log x ≤ C:=
      (Real.log_le_log (by linarith) ((le_of_not_ge hxx).trans (le_max_right _ _))).trans
        (le_max_right _ _)
    apply (le_div_iff₀ hlog).mpr
    calc
      _ ≤ x*Real.log x:=mul_le_mul_of_nonneg_right hp hlog.le
      _ ≤ x*C:=mul_le_mul_of_nonneg_left hlC (by linarith)
      _ = _:=mul_comm _ _

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Amplification.FloorErrors

namespace OAI

namespace JointDickman

open Filter
open scoped Topology

theorem Zdz {N d:ℕ} (hN:0 < N) (hd:0 < d) :
    |((N/d:ℕ):ℝ)/N - 1/(d:ℝ)| ≤ 1/(N:ℝ):=by
  have hN' : (0:ℝ) < N:=by exact_mod_cast hN
  have hd' : (0:ℝ) < d:=by exact_mod_cast hd
  have hmod:((N % d:ℕ):ℝ)+(d:ℝ)*(N/d:ℕ) = N:=by
    exact_mod_cast Nat.mod_add_div N d
  have hsmall:((N % d:ℕ):ℝ) ≤ d:=by exact_mod_cast (Nat.mod_lt N hd).le
  have heq:((N/d:ℕ):ℝ)/N - 1/(d:ℝ) =
      -((N % d:ℕ):ℝ)/((N:ℝ)*d):=by
    field_simp
    nlinarith
  rw [heq,abs_div,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (mul_pos hN' hd')]
  apply (div_le_div_iff₀ (mul_pos hN' hd') hN').mpr
  nlinarith

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.DivisorProductMean

namespace OAI

namespace JointDickman

open Finset

theorem ZdA (D:Finset ℕ) (hD : ∀ p ∈ D,p.Prime) (n:ℕ) :
    (∏ p ∈ D,p) ∣ n ↔ ∀ p ∈ D,p ∣ n:=by
  refine ⟨fun h p hp => (dvd_prod_of_mem id hp).trans h,?_⟩
  intro h
  by_cases hn:n = 0
  · simp [hn]
  have hsub:D ⊆ n.primeFactors:=fun p hp => (hD p hp).mem_primeFactors (h p hp) hn
  exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)

open Classical in
theorem ZdB (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (b:ℕ → ℝ) (n:ℕ) :
    (∏ p ∈ P,if p ∣ n then 1+b p else 1) =
      ∑ D ∈ P.powerset,if (∏ p ∈ D,p) ∣ n then ∏ p ∈ D,b p else 0:=by
  have heq (p:ℕ):(if p ∣ n then 1+b p else 1) =
      1+(if p ∣ n then b p else 0):=by split_ifs <;> simp
  simp_rw [heq]
  rw [prod_one_add]
  apply sum_congr rfl
  intro D hD
  rw [prod_ite_zero]
  simp only [ZdA D (fun p hp => hP p (mem_powerset.mp hD hp))]

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.PrimeGeneratingMean

namespace OAI

namespace JointDickman
open Finset

noncomputable def ZaG (P:Finset ℕ) (z:ℕ → ℝ) (N:ℕ):ℝ:=by
  classical
  exact (∑ n ∈ Ioc 0 N,∏ p ∈ P,if p ∣ n then z p else 1)/(N:ℝ)

noncomputable def Zah (P:Finset ℕ) (N:ℕ):Finset (Finset ℕ):=by
  classical
  exact P.powerset.filter (fun D => (∏ p ∈ D,p) ≤ N)

noncomputable def ZaH (P:Finset ℕ) (z:ℕ → ℝ) (N:ℕ):ℝ:=
  ∑ D ∈ Zah P N,(∏ p ∈ D,(z p-1))/(∏ p ∈ D,p:ℕ)

theorem ZdC (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (z:ℕ → ℝ) (N:ℕ) :
    ZaG P z N = ∑ D ∈ P.powerset,
      (∏ p ∈ D,(z p-1))*((N/(∏ p ∈ D,p):ℕ):ℝ)/(N:ℝ):=by
  classical
  have heq (n:ℕ):(∏ p ∈ P,if p ∣ n then z p else 1) =
      ∑ D ∈ P.powerset,if (∏ p ∈ D,p) ∣ n then ∏ p ∈ D,(z p-1) else 0:=by
    convert ZdB P hP (fun p => z p-1) n using 1
    simp
  simp only [ZaG,heq]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro D _
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
  ring

theorem ZdD (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (z:ℕ → ℝ) (N:ℕ) :
    ZaG P z N = ∑ D ∈ Zah P N,
      (∏ p ∈ D,(z p-1))*((N/(∏ p ∈ D,p):ℕ):ℝ)/(N:ℝ):=by
  classical
  rw [ZdC P hP]
  symm
  apply sum_subset (filter_subset _ _)
  intro D hD hnot
  have hbig:N < ∏ p ∈ D,p:=by simpa only [Zah,mem_filter,hD,true_and,not_le] using hnot
  simp only [Nat.div_eq_of_lt hbig,Nat.cast_zero,mul_zero,zero_div]

theorem ZdE (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (z:ℕ → ℝ) {N:ℕ} (hN:0 < N) {C:ℝ} (hC:0 ≤ C)
    (hcoef : ∀ D ∈ Zah P N,|∏ p ∈ D,(z p-1)| ≤ C) :
    |ZaG P z N - ZaH P z N| ≤
      C*((Zah P N).card:ℝ)/(N:ℝ):=by
  classical
  rw [ZdD P hP,ZaH,← sum_sub_distrib]
  calc
    _ ≤ ∑ D ∈ Zah P N,
        |(∏ p ∈ D,(z p-1))*((N/(∏ p ∈ D,p):ℕ):ℝ)/(N:ℝ) -
          (∏ p ∈ D,(z p-1))/(∏ p ∈ D,p:ℕ)|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ _D ∈ Zah P N,C/(N:ℝ):=by
      apply sum_le_sum
      intro D hD
      have hDP:D ⊆ P:=mem_powerset.mp (mem_filter.mp hD).1
      have hd:0 < ∏ p ∈ D,p:=prod_pos (fun p hp => (hP p (hDP hp)).pos)
      have he:=Zdz hN hd
      calc
        _ = |∏ p ∈ D,(z p-1)| *
            |((N/(∏ p ∈ D,p):ℕ):ℝ)/(N:ℝ) - 1/(∏ p ∈ D,p:ℕ)|:=by
          rw [← abs_mul]
          congr 1
          ring
        _ ≤ C*(1/(N:ℝ)):=mul_le_mul (hcoef D hD) he (abs_nonneg _) hC
        _ = C/(N:ℝ):=by ring
    _ = _:=by simp only [sum_const,nsmul_eq_mul]; ring

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.PrimeSubsetCount

namespace OAI

namespace JointDickman
open Finset

theorem ZdF (P:Finset ℕ) (N h:ℕ) :
    ((Zah P N).filter (fun D => D.card = h)).card ≤
      Zao P h (N:ℝ):=by
  classical
  let S:=(Zah P N).filter (fun D => D.card = h)
  let T:=(Fintype.piFinset (fun _:Fin h => P)).filter
    (fun f => (∏ i,(f i:ℝ)) ≤ N)
  let f:Finset ℕ → (Fin h → ℕ):=fun D =>
    if hD:D.card = h then D.orderEmbOfFin hD else fun _ => 0
  have hs (D:Finset ℕ) (hD:D ∈ S):D ⊆ P ∧ (∏ p ∈ D,p) ≤ N ∧ D.card = h:=by
    obtain ⟨hDP,hcard⟩:=mem_filter.mp hD
    obtain ⟨hDP,hprod⟩:=mem_filter.mp hDP
    exact ⟨mem_powerset.mp hDP,hprod,hcard⟩
  have hmap:Set.MapsTo f S T:=by
    intro D hD
    obtain ⟨hDP,hprod,hcard⟩:=hs D hD
    simp only [f,dif_pos hcard]
    apply mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => hDP (D.orderEmbOfFin_mem hcard i)),?_⟩
    have he:(∏ i:Fin h,D.orderEmbOfFin hcard i) = ∏ p ∈ D,p:=by
      simpa only [prod_map,RelEmbedding.coe_toEmbedding] using congrArg (fun E:Finset ℕ => ∏ p ∈ E,p)
        (D.map_orderEmbOfFin_univ hcard)
    have her:(∏ i:Fin h,(D.orderEmbOfFin hcard i:ℝ)) = ((∏ p ∈ D,p:ℕ):ℝ):=by
      exact_mod_cast he
    rw [her]
    exact_mod_cast hprod
  have hinj:(S:Set (Finset ℕ)).InjOn f:=by
    intro D hD E hE hDE
    have hd:=(hs D hD).2.2
    have he:=(hs E hE).2.2
    have hiD:univ.image (f D) = D:=by
      simpa only [f,dif_pos hd] using D.image_orderEmbOfFin_univ hd
    have hiE:univ.image (f E) = E:=by
      simpa only [f,dif_pos he] using E.image_orderEmbOfFin_univ he
    rw [← hiD,← hiE,hDE]
  exact card_le_card_of_injOn f hmap hinj

theorem ZdG (P:Finset ℕ) (N J:ℕ)
    (hcard : ∀ D ∈ Zah P N,D.card ≤ J) :
    (Zah P N).card ≤ ∑ h ∈ range (J+1),Zao P h (N:ℝ):=by
  classical
  rw [card_eq_sum_card_fiberwise (f:=Finset.card)
    (t:=range (J+1)) (fun D hD => mem_range.mpr (by have:=hcard D hD; omega))]
  exact sum_le_sum (fun h _ => ZdF P N h)

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.OrderedPrimeSubsets

namespace OAI

namespace JointDickman
open Finset

noncomputable def Zay (P:Finset ℕ) (h:ℕ):Finset (Fin h → ℕ):=by
  classical
  exact (Fintype.piFinset (fun _:Fin h => P)).filter StrictMono

theorem ZaC {P:Finset ℕ} {h:ℕ} {v:Fin h → ℕ} :
    v ∈ Zay P h ↔ (∀ i,v i ∈ P) ∧ StrictMono v:=by
  classical
  simp only [Zay,mem_filter,Fintype.mem_piFinset]

theorem ZdH (P:Finset ℕ) (h:ℕ)
    (f:Finset ℕ → ℝ) :
    (∑ D ∈ P.powersetCard h,f D) =
      ∑ v ∈ Zay P h,f (univ.image v):=by
  classical
  symm
  apply sum_bij (fun v _ => univ.image v)
  · intro v hv
    obtain ⟨hvP,hvmono⟩:=ZaC.mp hv
    apply mem_powersetCard.mpr
    constructor
    · intro p hp
      obtain ⟨i,_,rfl⟩:=mem_image.mp hp
      exact hvP i
    · rw [card_image_of_injective _ hvmono.injective,card_univ,Fintype.card_fin]
  · intro v hv w hw he
    have hvmono:=(ZaC.mp hv).2
    have hwmono:=(ZaC.mp hw).2
    have hcard:(univ.image v).card = h:=by
      rw [card_image_of_injective _ hvmono.injective,card_univ,Fintype.card_fin]
    have hvord:=orderEmbOfFin_unique hcard (fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩) hvmono
    have hword:=orderEmbOfFin_unique hcard
      (fun i => by rw [he]; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩) hwmono
    exact hvord.trans hword.symm
  · intro D hD
    obtain ⟨hDP,hcard⟩:=mem_powersetCard.mp hD
    refine ⟨D.orderEmbOfFin hcard,?_,?_⟩
    · exact ZaC.mpr
        ⟨fun i => hDP (D.orderEmbOfFin_mem hcard i),(D.orderEmbOfFin hcard).strictMono⟩
    · exact D.image_orderEmbOfFin_univ hcard
  · intros; rfl

theorem ZdI {h:ℕ} {v:Fin h → ℕ} (hv:StrictMono v)
    (f:ℕ → ℝ):(∏ p ∈ univ.image v,f p) = ∏ i,f (v i):=
  prod_image hv.injective.injOn

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Amplification.GeneratingDegreeExpansion

namespace OAI

namespace JointDickman
open Finset

noncomputable def Zaj (P:Finset ℕ) (z:ℕ → ℝ) (N h:ℕ):ℝ:=by
  classical
  exact ∑ D ∈ P.powersetCard h,
    if (∏ p ∈ D,p) ≤ N then (∏ p ∈ D,(z p-1))/(∏ p ∈ D,p:ℕ) else 0

theorem ZbX (P:Finset ℕ) (z:ℕ → ℝ) (N J:ℕ)
    (hcard : ∀ D ∈ Zah P N,D.card ≤ J) :
    ZaH P z N = ∑ h ∈ range (J+1),Zaj P z N h:=by
  classical
  have hf:=sum_fiberwise_of_maps_to (g:=Finset.card) (s:=Zah P N)
    (t:=range (J+1)) (fun D hD => mem_range.mpr (Nat.lt_succ_of_le (hcard D hD)))
    (fun D => (∏ p ∈ D,(z p-1))/(∏ p ∈ D,p:ℕ))
  rw [ZaH,← hf]
  apply sum_congr rfl
  intro h hh
  have he:(Zah P N).filter (fun D => D.card = h) =
      (P.powersetCard h).filter (fun D => (∏ p ∈ D,p) ≤ N):=by
    ext D
    simp only [Zah,mem_filter,mem_powersetCard,mem_powerset]
    tauto
  rw [he,sum_filter]
  rfl

open Classical in
theorem ZbY (P:Finset ℕ) (z:ℕ → ℝ) (N h:ℕ) :
    Zaj P z N h = ∑ v ∈ Zay P h,
      if (∏ i,v i) ≤ N then (∏ i,(z (v i)-1))/(∏ i,v i:ℕ) else 0:=by
  classical
  rw [Zaj,ZdH]
  apply sum_congr rfl
  intro v hv
  have hm:=(ZaC.mp hv).2
  have hp:(∏ p ∈ univ.image v,p:ℕ) = ∏ i,v i:=prod_image hm.injective.injOn
  rw [hp,ZdI hm]

@[simp] theorem ZbZ (P:Finset ℕ) (z:ℕ → ℝ) {N:ℕ} (hN:0 < N) :
    Zaj P z N 0 = 1:=by
  classical
  simp [Zaj,hN.ne']

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Amplification.MarginalTupleDischarge

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem ZfS (h:ℕ) {c:ℝ}
    (hc:0 < c) (hc1:c ≤ 1) :
    Tendsto (fun N:ℝ =>
      (Zao (largePrimeSet N (N^c)) (h+1) N:ℝ)/N)
      atTop (𝓝 0):=
  Zdj Zba
    ZbW h hc hc1

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.BoundedPrimeSubsets

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem ZdJ (z:ℕ → ℝ) (hz : ∀ p,0 ≤ z p ∧ z p ≤ 1)
    (D:Finset ℕ) : |∏ p ∈ D,(z p-1)| ≤ 1:=by
  rw [abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun p _ => by
    rw [abs_le]
    constructor <;> linarith [(hz p).1,(hz p).2])

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Amplification.GeneratingFloorLimit

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem ZdK (P:Finset ℕ) (N:ℝ) :
    Zao P 0 N ≤ 1:=by
  classical
  exact (card_filter_le _ _).trans_eq (by simp)

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Amplification.MovingMonotoneLimit

namespace OAI

namespace JointDickman
open Filter
open scoped Topology

theorem ZdL {ι:Type*} {L:Filter ι}
    {F:ι → ℝ → ℝ} {G:ℝ → ℝ} {v:ι → ℝ} {u:ℝ}
    (hF : ∀ x,Monotone (F x)) (hlim : ∀ t,Tendsto (fun x => F x t) L (𝓝 (G t)))
    (hG:ContinuousAt G u) (hv:Tendsto v L (𝓝 u)) :
    Tendsto (fun x => F x (v x)) L (𝓝 (G u)):=by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hg : ∀ᶠ t in 𝓝[<] u,a < G t:=
      nhdsWithin_le_nhds (hG.tendsto.eventually (eventually_gt_nhds ha))
    obtain ⟨t,htg,htu⟩:=(hg.and self_mem_nhdsWithin).exists
    filter_upwards [(hlim t).eventually (eventually_gt_nhds htg),
      hv.eventually (eventually_gt_nhds htu)] with x hxa hxt
    exact hxa.trans_le (hF x hxt.le)
  · intro b hb
    have hg : ∀ᶠ t in 𝓝[>] u,G t < b:=
      nhdsWithin_le_nhds (hG.tendsto.eventually (eventually_lt_nhds hb))
    obtain ⟨t,htg,hut⟩:=(hg.and self_mem_nhdsWithin).exists
    filter_upwards [(hlim t).eventually (eventually_lt_nhds htg),
      hv.eventually (eventually_lt_nhds hut)] with x hxb hxt
    exact (hF x hxt.le).trans_lt hxb

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.PrimeProductBoundary

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

instance logarithmicPrimeMeasure_nullSingletons (c:ℝ) :
    NullSingletonClass (Zaa c:Measure ℝ):=by
  constructor
  intro t
  change (Measure.map Real.exp (volume.restrict (Set.Ioc (Real.log c) 0))) {t} = 0
  rw [Measure.map_apply Real.measurable_exp (measurableSet_singleton t),
    Measure.restrict_apply (Real.measurable_exp (measurableSet_singleton t))]
  apply measure_mono_null (t:={Real.log t}) _ (measure_singleton _)
  rintro y ⟨hy,_⟩
  have he:Real.exp y = t:=hy
  simpa only [Real.log_exp,Set.mem_singleton_iff] using (congrArg Real.log he)

theorem Zca (μ:Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n:ℕ) (a:ℝ) :
    (Measure.pi (fun _:Fin (n+1) => μ)) {t | ∑ i,t i = a} = 0:=by
  let E:Set (ℝ × (Fin n → ℝ)):={t | t.1 + ∑ i,t.2 i = a}
  have hE:MeasurableSet E:=by
    apply isClosed_eq _ continuous_const |>.measurableSet
    exact continuous_fst.add (continuous_finsetSum _ (fun i _ => (continuous_apply i).comp continuous_snd))
  have he:(MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1) => ℝ) 0) ⁻¹' E =
      {t | ∑ i,t i = a}:=by
    ext t
    change t 0 + ∑ i:Fin n,t ((0:Fin (n+1)).succAbove i) = a ↔ ∑ i,t i = a
    rw [Fin.sum_univ_succAbove t 0]
  rw [← he,(measurePreserving_piFinSuccAbove (fun _:Fin (n+1) => μ) 0).measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply_symm hE]
  have hf : ∀ t:Fin n → ℝ,(fun x:ℝ => (x,t)) ⁻¹' E = {a - ∑ i,t i}:=by
    intro t
    ext x
    change x + ∑ i,t i = a ↔ x = a - ∑ i,t i
    constructor <;> intro h <;> linarith
  simp only [hf,measure_singleton,lintegral_zero]

theorem ZdM (μ:Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n:ℕ) (a:ℝ) :
    (Measure.pi (fun _:Fin (n+1) => μ)) (frontier {t | ∑ i,t i ≤ a}) = 0:=by
  have hcont:Continuous (fun t:Fin (n+1) → ℝ => ∑ i,t i):=
    continuous_finsetSum _ (fun i _ => continuous_apply i)
  apply measure_mono_null (t:={t | ∑ i,t i = a}) _ (Zca μ n a)
  intro t ht
  have hh:=hcont.frontier_preimage_subset (Set.Iic a) ht
  change ∑ i,t i = a
  simpa only [frontier_Iic,Set.mem_preimage,Set.mem_singleton_iff] using hh

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.PrimeBoxBoundary

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem ZdN {Ω ι:Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μ:Measure Ω) (s:Finset ι) (E:ι → Set Ω)
    (hE : ∀ i ∈ s,μ (frontier (E i)) = 0) :
    μ (frontier (⋂ i ∈ s,E i)) = 0:=by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [mem_insert,forall_eq_or_imp] at hE
    rw [show (⋂ j ∈ insert i s,E j) = E i ∩ ⋂ j ∈ s,E j by ext x; simp]
    exact null_frontier_inter hE.1 (ih hE.2)

theorem ZdO (μ:Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (h:ℕ) (a b:Fin h → ℝ) :
    (Measure.pi (fun _:Fin h => μ))
      (frontier (Set.pi Set.univ (fun i => Set.Ioc (a i) (b i)))) = 0:=by
  have hsingle (i:Fin h):μ (frontier (Set.Ioc (a i) (b i))) = 0:=by
    by_cases hab:a i < b i
    · rw [frontier_Ioc hab]
      exact Set.Countable.measure_zero (Set.Finite.countable (Set.toFinite ({a i,b i} : Set ℝ))) μ
    · rw [Set.Ioc_eq_empty_of_le (le_of_not_gt hab)]
      simp
  have hi (i:Fin h):(Measure.pi (fun _:Fin h => μ))
      (frontier ((fun t:Fin h → ℝ => t i) ⁻¹' Set.Ioc (a i) (b i))) = 0:=by
    apply measure_mono_null ((continuous_apply i).frontier_preimage_subset _) _
    exact Measure.pi_eval_preimage_null _ (hsingle i)
  have he:Set.pi Set.univ (fun i => Set.Ioc (a i) (b i)) =
      ⋂ i ∈ (univ:Finset (Fin h)),(fun t:Fin h → ℝ => t i) ⁻¹' Set.Ioc (a i) (b i):=by
    ext t
    simp only [Set.mem_pi,Set.mem_univ,forall_true_left,Set.mem_iInter,mem_univ,
      Set.mem_preimage]
  rw [he]
  exact ZdN _ _ _ (fun i _ => hi i)

noncomputable def ZaV (h:ℕ) (a b:Fin h → ℝ) (u:ℝ):Set (Fin h → ℝ):=
  Set.pi Set.univ (fun i => Set.Ioc (a i) (b i)) ∩ {t | ∑ i,t i ≤ u}

theorem ZdP (μ:Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n:ℕ) (a b:Fin (n+1) → ℝ) (u:ℝ) :
    (Measure.pi (fun _:Fin (n+1) => μ)) (frontier (ZaV (n+1) a b u)) = 0:=
  null_frontier_inter (ZdO μ (n+1) a b) (ZdM μ n u)

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Amplification.SublevelContinuity

namespace OAI

namespace JointDickman
open Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem ZdQ {Ω:Type*} [MeasurableSpace Ω]
    (μ:FiniteMeasure Ω) {R:Set Ω} (hR:MeasurableSet R)
    {f:Ω → ℝ} (hf:Measurable f) {u:ℝ}
    (hu:(μ:Measure Ω) {t | f t = u} = 0) :
    ContinuousAt (fun v:ℝ => (μ (R ∩ {t | f t ≤ v}):ℝ)) u:=by
  classical
  let g (v:ℝ):Ω → ℝ:=(R ∩ {t | f t ≤ v}).indicator 1
  have hgmeas (v:ℝ):AEStronglyMeasurable (g v) (μ:Measure Ω):=
    (measurable_const.indicator (hR.inter (hf measurableSet_Iic))).aestronglyMeasurable
  have hbound (v:ℝ) (t:Ω) : ‖g v t‖ ≤ 1:=by
    simp only [g,Set.indicator_apply,Pi.one_apply]
    split_ifs <;> norm_num
  have hne : ∀ᵐ t ∂(μ:Measure Ω),f t ≠ u:=by
    rw [ae_iff]
    simpa only [not_not] using hu
  have hlim : ∀ᵐ t ∂(μ:Measure Ω),Tendsto (fun v => g v t) (𝓝 u) (𝓝 (g u t)):=by
    filter_upwards [hne] with t ht
    by_cases htR:t ∈ R
    · rcases lt_or_gt_of_ne ht with htu | hut
      · have he:(fun _:ℝ => (1:ℝ)) =ᶠ[𝓝 u] (fun v => g v t):=by
          filter_upwards [eventually_gt_nhds htu] with v hv
          simp [g,htR,hv.le]
        simpa [g,htR,htu.le] using tendsto_const_nhds.congr' he
      · have he:(fun _:ℝ => (0:ℝ)) =ᶠ[𝓝 u] (fun v => g v t):=by
          filter_upwards [eventually_lt_nhds hut] with v hv
          simp [g,htR,not_le.mpr hv]
        simpa [g,htR,not_le.mpr hut] using tendsto_const_nhds.congr' he
    · simp [g,htR]
  have h:=tendsto_integral_filter_of_dominated_convergence (μ:=(μ:Measure Ω))
    (fun _ => (1:ℝ)) (.of_forall hgmeas)
    (.of_forall (fun v => .of_forall (hbound v))) (integrable_const 1) hlim
  have he (v:ℝ):(∫ t,g v t ∂(μ:Measure Ω)) = (μ (R ∩ {t | f t ≤ v}):ℝ):=by
    exact integral_indicator_one (hR.inter (hf measurableSet_Iic))
  simpa only [ContinuousAt,he] using h

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Analysis.MellinSieveRemainder

namespace OAI

namespace JointDickman
open Finset
open scoped Classical ComplexConjugate

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.DickmanReciprocalIntegral

namespace OAI

namespace JointDickman
open MeasureTheory Set Erdos970.NumberTheoryLean

 theorem dickman_reciprocal_integral {c:ℝ} (hc:0 < c) (hc1:c ≤ 1) :
    Dickman.rho (1/c) = 1 - ∫ s in c..1,Dickman.rho (1/s-1)/s:=by
  have hu:1 ≤ 1/c:=(le_div_iff₀ hc).mpr (by simpa using hc1)
  rw [Dickman.rho_integral hu]
  congr 1
  rw [intervalIntegral.integral_of_le hu,intervalIntegral.integral_of_le hc1,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
  have he:(fun s:ℝ => s⁻¹) '' Icc c 1 = Icc 1 (1/c):=by
    ext t
    constructor
    · rintro ⟨s,hs,rfl⟩
      have hs0:0 < s:=hc.trans_le hs.1
      exact ⟨by simpa only [one_div,inv_one] using (one_div_le_one_div_of_le hs0 hs.2),
        by simpa only [one_div] using one_div_le_one_div_of_le hc hs.1⟩
    · intro ht
      have ht0:0 < t:=zero_lt_one.trans_le ht.1
      refine ⟨t⁻¹,⟨?_,?_⟩,inv_inv t⟩
      · have:=one_div_le_one_div_of_le ht0 ht.2
        simpa only [one_div,inv_inv] using this
      · simpa only [one_div,inv_one] using one_div_le_one_div_of_le zero_lt_one ht.1
  have hj:=integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun s (hs:s ∈ Icc c 1) => (hasDerivAt_inv (ne_of_gt (hc.trans_le hs.1))).hasDerivWithinAt)
    inv_injective.injOn (fun t => Dickman.rho (t-1)/t)
  rw [he] at hj
  rw [hj]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  have hs0:0 < s:=hc.trans_le hs.1
  simp only [abs_neg,abs_inv,abs_of_nonneg (sq_nonneg s),smul_eq_mul,one_div]
  field_simp

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.PrimeTupleDiagonals

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem ZdR (μ:Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {n:ℕ} (i j:Fin (n+1)) (hij:i ≠ j) :
    (Measure.pi (fun _:Fin (n+1) => μ)) {t | t i = t j} = 0:=by
  obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hij.symm
  let E:Set (ℝ × (Fin n → ℝ)):={t | t.1 = t.2 k}
  have hE:MeasurableSet E:=by
    have h1:Continuous (fun t:ℝ × (Fin n → ℝ) => t.1):=continuous_fst
    have h2:Continuous (fun t:ℝ × (Fin n → ℝ) => t.2 k):=
      (continuous_apply k).comp continuous_snd
    exact (isClosed_eq h1 h2).measurableSet
  have he:(MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1) => ℝ) i) ⁻¹' E =
      {t | t i = t (i.succAbove k)}:=by
    ext t
    rfl
  rw [← he,(measurePreserving_piFinSuccAbove (fun _:Fin (n+1) => μ) i).measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply_symm hE]
  have hf (t:Fin n → ℝ):(fun x:ℝ => (x,t)) ⁻¹' E = {t k}:=rfl
  simp only [hf,measure_singleton,lintegral_zero]

noncomputable def tupleDiagonal (n:ℕ):Set (Fin n → ℝ):=
  {t | ¬Function.Injective t}

theorem ZdS (n:ℕ) :
    tupleDiagonal n = ⋃ i:Fin n,⋃ j:Fin n,
      if i = j then ∅ else {t | t i = t j}:=by
  classical
  ext t
  simp only [tupleDiagonal,Set.mem_ofPred_eq,Set.mem_iUnion]
  constructor
  · intro ht
    obtain ⟨i,j,hij,hne⟩:=Function.not_injective_iff.mp ht
    exact ⟨i,j,by simp [hne,hij]⟩
  · rintro ⟨i,j,ht⟩
    by_cases hij:i = j
    · simp [hij] at ht
    · simp only [hij,ite_false,Set.mem_ofPred_eq] at ht
      exact fun hinj => hij (hinj ht)

theorem ZdT (μ:Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n:ℕ):(Measure.pi (fun _:Fin (n+1) => μ)) (tupleDiagonal (n+1)) = 0:=by
  classical
  rw [ZdS]
  apply measure_iUnion_null
  intro i
  apply measure_iUnion_null
  intro j
  split_ifs with hij
  · exact measure_empty
  · exact ZdR μ i j hij

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.PrimeTupleIntegral

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

open Classical in
theorem ZdU (c x:ℝ) (h:ℕ) (s:Set (Fin h → ℝ)) :
    ((FiniteMeasure.pi (fun _:Fin h => Zag c x)) s:ℝ) =
      ∑ v ∈ Fintype.piFinset (fun _:Fin h => largePrimeSet x (x^c)),
        if (fun i => Real.log (v i)/Real.log x) ∈ s then
          ∏ i,1/(v i:ℝ) else 0:=by
  have he:Zag c x = ZaU (largePrimeSet x (x^c))
      (fun p => Real.toNNReal (1/(p:ℝ))) (fun p => Real.log p/Real.log x):=rfl
  simp only [he,Zdx,ZbV,NNReal.coe_sum]
  apply sum_congr rfl
  intro v hv
  split_ifs <;> simp

theorem ZdV {x:ℝ} (hx:1 < x) {h:ℕ}
    (v:Fin h → ℕ) (hv : ∀ i,0 < v i) (u:ℝ) :
    (∑ i,Real.log (v i)/Real.log x) ≤ u ↔ (∏ i,(v i:ℝ)) ≤ x^u:=by
  have hx0:0 < x:=zero_lt_one.trans hx
  have hp : ∀ i,(0:ℝ) < v i:=fun i => by exact_mod_cast hv i
  have hprod:0 < ∏ i,(v i:ℝ):=prod_pos (fun i _ => hp i)
  rw [← sum_div,div_le_iff₀ (Real.log_pos hx)]
  rw [← Real.log_prod (fun i _ => (hp i).ne')]
  rw [← Real.log_rpow hx0,Real.log_le_log_iff hprod (Real.rpow_pos_of_pos hx0 u)]

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.MovingPrimeTuple

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem ZdW {A:ℝ} (hA:0 < A) :
    Tendsto (fun x:ℝ => Real.log (A*x)/Real.log x) atTop (𝓝 1):=by
  have ht:=(tendsto_const_nhds.div_atTop Real.tendsto_log_atTop :
    Tendsto (fun x:ℝ => Real.log A/Real.log x) atTop (𝓝 0)).const_add 1
  apply (show Tendsto (fun x:ℝ => 1+Real.log A/Real.log x) atTop (𝓝 1) by simpa using ht).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  rw [Real.log_mul hA.ne' (zero_lt_one.trans hx).ne']
  have hl:Real.log x ≠ 0:=(Real.log_pos hx).ne'
  field_simp
  ring

theorem ZdX {x y:ℝ} (hx:1 < x) (hy:0 < y) :
    x^(Real.log y/Real.log x) = y:=by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hx)]
  have he:Real.log x*(Real.log y/Real.log x) = Real.log y:=by
    field_simp [(Real.log_pos hx).ne']
  rw [he,Real.exp_log hy]

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.OrderedPrimeBoundary

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem Zbp (n:ℕ):IsOpen {t:Fin n → ℝ | StrictMono t}:=by
  classical
  have he : {t:Fin n → ℝ | StrictMono t} =
      ⋂ i:Fin n,⋂ j:Fin n,if i < j then {t | t i < t j} else Set.univ:=by
    ext t
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    constructor
    · intro ht i j
      split_ifs with hij
      · exact ht hij
      · exact Set.mem_univ _
    · intro ht i j hij
      simpa only [hij,ite_true,Set.mem_ofPred_eq] using ht i j
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  split_ifs
  · exact isOpen_lt (continuous_apply i) (continuous_apply j)
  · exact isOpen_univ

theorem ZdY (n:ℕ) :
    frontier {t:Fin n → ℝ | StrictMono t} ⊆ tupleDiagonal n:=by
  have hcl:closure {t:Fin n → ℝ | StrictMono t} ⊆ {t | Monotone t}:=
    closure_minimal (fun _ ht => ht.monotone) isClosed_monotone
  intro t ht hinj
  have hm:Monotone t:=hcl (frontier_subset_closure ht)
  have hs:=hm.strictMono_of_injective hinj
  have hnot:t ∉ interior {t:Fin n → ℝ | StrictMono t}:=ht.2
  exact hnot (by rw [(Zbp n).interior_eq]; exact hs)

theorem ZdZ (μ:Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n:ℕ):(Measure.pi (fun _:Fin (n+1) => μ))
      (frontier {t | StrictMono t}) = 0:=
  measure_mono_null (ZdY (n+1)) (ZdT μ n)

noncomputable def Zap (h:ℕ) (a b:Fin h → ℝ) (u:ℝ):Set (Fin h → ℝ):=
  {t | StrictMono t} ∩ ZaV h a b u

theorem Zea (μ:Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n:ℕ) (a b:Fin (n+1) → ℝ) (u:ℝ) :
    (Measure.pi (fun _:Fin (n+1) => μ)) (frontier (Zap (n+1) a b u)) = 0:=
  null_frontier_inter (ZdZ μ n)
    (ZdP μ n a b u)

theorem Zeb {c:ℝ} (n:ℕ)
    (a b:Fin (n+1) → ℝ) :
    Continuous (fun u:ℝ => ((FiniteMeasure.pi (fun _:Fin (n+1) => Zaa c))
      (Zap (n+1) a b u):ℝ)):=by
  apply continuous_iff_continuousAt.mpr
  intro u
  have he (u:ℝ):Zap (n+1) a b u =
      ({t | StrictMono t} ∩ Set.pi Set.univ (fun i => Set.Ioc (a i) (b i))) ∩
        {t | ∑ i,t i ≤ u}:=by
    exact (Set.inter_assoc _ _ _).symm
  simp only [he]
  apply ZdQ _
    ((Zbp (n+1)).measurableSet.inter (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)))
    (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
  exact Zca _ n u

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.OrderedSimplex

namespace OAI

namespace JointDickman
open Finset MeasureTheory
open scoped ENNReal

noncomputable def Zae (n:ℕ) (u:ℝ):Set (Fin n → ℝ):=
  {t | StrictMono t} ∩ {t | ∑ i,t i ≤ u}

theorem ZaO (n:ℕ) (u:ℝ) :
    MeasurableSet (Zae n u):=
  (Zbp n).measurableSet.inter
    (measurableSet_le (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)) measurable_const)

theorem Zcb (n:ℕ) (s u:ℝ) (t:Fin n → ℝ) :
    Fin.cons s t ∈ Zae (n+1) u ↔
      t ∈ Zae n (u-s) ∩ Set.pi Set.univ (fun _ => Set.Ioi s):=by
  simp only [Zae,Set.mem_inter_iff,Set.mem_ofPred_eq,
    Fin.strictMono_cons,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Set.mem_pi,Set.mem_univ,forall_const,Set.mem_Ioi]
  constructor
  · rintro ⟨⟨hmin,hmono⟩,hsum⟩
    exact ⟨⟨hmono,by linarith⟩,hmin⟩
  · rintro ⟨⟨hmono,hsum⟩,hmin⟩
    exact ⟨⟨hmin,hmono⟩,by linarith⟩

noncomputable def Zam (μ:Measure ℝ) (n:ℕ) (u:ℝ):ℝ:=
  (Measure.pi (fun _:Fin n => μ)).real (Zae n u)

theorem Zec (μ:Measure ℝ) [IsFiniteMeasure μ]
    (n:ℕ) (u:ℝ) :
    Zam μ (n+1) u =
      ∫ s,Zam (μ.restrict (Set.Ioi s)) n (u-s) ∂μ:=by
  let E:Set (ℝ × (Fin n → ℝ)):=
    (fun z => Fin.cons z.1 z.2) ⁻¹' Zae (n+1) u
  have hcons:Measurable (fun z:ℝ × (Fin n → ℝ) =>
      (Fin.cons z.1 z.2:Fin (n+1) → ℝ)):=by
    apply measurable_pi_lambda
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  have hE:MeasurableSet E:=(ZaO _ _).preimage hcons
  have he:(MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1) => ℝ) 0) ⁻¹' E =
      Zae (n+1) u:=by
    ext t
    change (Fin.cons (t 0) (fun i:Fin n => t i.succ):Fin (n+1) → ℝ) ∈ Zae (n+1) u ↔ t ∈ Zae (n+1) u
    have ht:(Fin.cons (t 0) (fun i:Fin n => t i.succ):Fin (n+1) → ℝ) = t:=by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [ht]
  unfold Zam
  rw [measureReal_def,← he,
    (measurePreserving_piFinSuccAbove (fun _:Fin (n+1) => μ) 0).measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply hE]
  rw [← integral_toReal (measurable_measure_prodMk_left hE).aemeasurable]
  · apply integral_congr_ae
    filter_upwards [] with s
    change ((Measure.pi (fun _:Fin n => μ)) ((fun t => (s,t)) ⁻¹' E)).toReal = _
    have hs:(fun t => (s,t)) ⁻¹' E =
        Zae n (u-s) ∩ Set.pi Set.univ (fun _ => Set.Ioi s):=by
      ext t
      exact Zcb n s u t
    rw [hs,← Measure.restrict_apply (ZaO _ _),Measure.restrict_pi_pi]
    rfl
  · filter_upwards [] with s
    exact measure_lt_top _ _

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.LogarithmicMeasureCalculus

namespace OAI

namespace JointDickman
open MeasureTheory Set

 theorem logarithmicPrimeMeasure_restrict_Ioi {c s:ℝ}
    (hc:0 < c) (hcs:c ≤ s) :
    (Zaa c:Measure ℝ).restrict (Ioi s) =
      (Zaa s:Measure ℝ):=by
  have hs:0 < s:=hc.trans_le hcs
  change (Measure.map Real.exp (volume.restrict (Ioc (Real.log c) 0))).restrict (Ioi s) =
    Measure.map Real.exp (volume.restrict (Ioc (Real.log s) 0))
  rw [Measure.restrict_map Real.measurable_exp measurableSet_Ioi,Measure.restrict_restrict]
  · congr 2
    ext t
    simp only [mem_inter_iff,mem_preimage,mem_Ioi,mem_Ioc,← Real.log_lt_iff_lt_exp hs]
    constructor
    · rintro ⟨hst,hct,ht⟩
      exact ⟨hst,ht⟩
    · rintro ⟨hst,ht⟩
      exact ⟨hst,(Real.log_le_log hc hcs).trans_lt hst,ht⟩
  · exact Real.measurable_exp measurableSet_Ioi

 theorem logarithmicPrimeMeasure_integral {c:ℝ} (hc:0 < c) (hc1:c ≤ 1)
    (f:ℝ → ℝ) :
    (∫ t,f t ∂(Zaa c:Measure ℝ)) = ∫ t in c..1,f t/t:=by
  change (∫ t,f t ∂Measure.map Real.exp (volume.restrict (Ioc (Real.log c) 0))) = _
  rw [Real.isOpenEmbedding_exp.measurableEmbedding.integral_map]
  rw [intervalIntegral.integral_of_le hc1]
  have hj:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (fun t (_:t ∈ Ioc (Real.log c) 0) => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn (fun t => f t/t)
  rw [Real.image_exp_Ioc,Real.exp_log hc,Real.exp_zero] at hj
  rw [hj]
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [abs_of_pos (Real.exp_pos t),smul_eq_mul]
  field_simp

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.LogarithmicMeasureScaling

namespace OAI

namespace JointDickman
open MeasureTheory Set

 theorem logarithmicPrimeMeasure_restrict_Iic {c u:ℝ}
    (hu:0 < u) (hu1:u ≤ 1) :
    (Zaa c:Measure ℝ).restrict (Iic u) =
      Measure.map Real.exp (volume.restrict (Ioc (Real.log c) (Real.log u))):=by
  change (Measure.map Real.exp (volume.restrict (Ioc (Real.log c) 0))).restrict (Iic u) = _
  rw [Measure.restrict_map Real.measurable_exp measurableSet_Iic,Measure.restrict_restrict]
  · congr 2
    ext t
    simp only [mem_inter_iff,mem_preimage,mem_Iic,mem_Ioc,← Real.le_log_iff_exp_le hu]
    constructor
    · rintro ⟨htu,hct,_⟩
      exact ⟨hct,htu⟩
    · rintro ⟨hct,htu⟩
      exact ⟨htu,hct,htu.trans (Real.log_nonpos hu.le hu1)⟩
  · exact Real.measurable_exp measurableSet_Iic

 theorem logarithmicPrimeMeasure_scale {c u:ℝ}
    (hc:0 < c) (hu:0 < u) (hu1:u ≤ 1) :
    Measure.map (fun t:ℝ => t/u)
      ((Zaa c:Measure ℝ).restrict (Iic u)) =
        (Zaa (c/u):Measure ℝ):=by
  rw [logarithmicPrimeMeasure_restrict_Iic hu hu1,
    Measure.map_map (by fun_prop:Measurable (fun t:ℝ => t/u)) Real.measurable_exp]
  have hp:(fun t:ℝ => t-Real.log u) ⁻¹' Ioc (Real.log (c/u)) 0 =
      Ioc (Real.log c) (Real.log u):=by
    ext t
    simp only [mem_preimage,mem_Ioc,Real.log_div hc.ne' hu.ne']
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  have hm:=(measurePreserving_sub_right (volume:Measure ℝ) (Real.log u)).restrict_preimage
    (s:=Ioc (Real.log (c/u)) 0) measurableSet_Ioc
  rw [hp] at hm
  change Measure.map (fun t:ℝ => Real.exp t/u) _ =
    Measure.map Real.exp (volume.restrict (Ioc (Real.log (c/u)) 0))
  rw [← hm.map_eq,Measure.map_map Real.measurable_exp (by fun_prop:Measurable (fun t:ℝ => t-Real.log u))]
  congr 1
  funext t
  simp [Real.exp_sub,Real.exp_log hu]

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.LogarithmicSimplexScaling

namespace OAI

namespace JointDickman
open Finset MeasureTheory Filter

 theorem orderedSimplexMass_restrict_upper (μ:Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ,0 ≤ t) (n:ℕ) (u:ℝ) :
    Zam (μ.restrict (Set.Iic u)) n u = Zam μ n u:=by
  unfold Zam
  rw [← Measure.restrict_pi_pi,measureReal_def,measureReal_def,
    Measure.restrict_apply (ZaO _ _)]
  congr 1
  apply measure_congr
  have hp : ∀ᵐ t:Fin n → ℝ ∂Measure.pi (fun _:Fin n => μ),∀ i,0 ≤ t i:=
    eventually_all.mpr (fun i => (Measure.tendsto_eval_ae_ae (i:=i)).eventually hμ)
  filter_upwards [hp] with t ht
  apply propext
  constructor
  · exact And.left
  · intro hr
    refine ⟨hr,?_⟩
    intro i _
    exact (single_le_sum (fun j _ => ht j) (mem_univ i)).trans hr.2

 theorem orderedTupleRegion_div {u:ℝ} (hu:0 < u) (n:ℕ) :
    (fun t:Fin n → ℝ => fun i => t i/u) ⁻¹' Zae n 1 =
      Zae n u:=by
  ext t
  have hm:StrictMono (fun i => t i/u) ↔ StrictMono t:=by
    constructor
    · intro h i j hij
      exact (div_lt_div_iff_of_pos_right hu).mp (h hij)
    · intro h i j hij
      exact (div_lt_div_iff_of_pos_right hu).mpr (h hij)
  simp only [Zae,Set.mem_preimage,Set.mem_inter_iff,Set.mem_ofPred_eq,
    hm,← sum_div,div_le_one hu]

 theorem logarithmicSimplexMass_scale {c u:ℝ}
    (hc:0 < c) (hu:0 < u) (hu1:u ≤ 1) (n:ℕ) :
    Zam (Zaa c) n u =
      Zam (Zaa (c/u)) n 1:=by
  have hμ : ∀ᵐ t ∂(Zaa c:Measure ℝ),0 ≤ t:=by
    have hs : ∀ᵐ t ∂(Zaa c:Measure ℝ),t ∈ Set.Ioc c 1:=by
      rw [ae_iff]
      exact (FiniteMeasure.null_iff_toMeasure_null _ _).mp (ZaT hc)
    exact hs.mono (fun t ht => (hc.trans ht.1).le)
  rw [← orderedSimplexMass_restrict_upper _ hμ n u]
  have hm:Measure.map (fun t:Fin n → ℝ => fun i => t i/u)
      (Measure.pi (fun _:Fin n => (Zaa c:Measure ℝ).restrict (Set.Iic u))) =
      Measure.pi (fun _:Fin n => (Zaa (c/u):Measure ℝ)):=by
    rw [Measure.pi_map_pi (fun _ => (by fun_prop:Measurable (fun t:ℝ => t/u)).aemeasurable)]
    congr 1
    funext i
    exact logarithmicPrimeMeasure_scale hc hu hu1
  unfold Zam
  rw [measureReal_def,measureReal_def,← hm,
    Measure.map_apply (by fun_prop) (ZaO _ _),orderedTupleRegion_div hu]

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.OrderedSimplexIntegrable

namespace OAI

namespace JointDickman
open MeasureTheory Filter

 theorem orderedSimplexMass_succ_integrable (μ:Measure ℝ) [IsFiniteMeasure μ]
    (n:ℕ) (u:ℝ) :
    Integrable (fun s => Zam (μ.restrict (Set.Ioi s)) n (u-s)) μ:=by
  let E:Set (ℝ × (Fin n → ℝ)):=
    (fun z => (Fin.cons z.1 z.2:Fin (n+1) → ℝ)) ⁻¹' Zae (n+1) u
  have hcons:Measurable (fun z:ℝ × (Fin n → ℝ) =>
      (Fin.cons z.1 z.2:Fin (n+1) → ℝ)):=by
    apply measurable_pi_lambda
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  have hE:MeasurableSet E:=(ZaO _ _).preimage hcons
  have he (s:ℝ):Zam (μ.restrict (Set.Ioi s)) n (u-s) =
      (Measure.pi (fun _:Fin n => μ)).real ((fun t => (s,t)) ⁻¹' E):=by
    unfold Zam
    rw [← Measure.restrict_pi_pi,measureReal_def,
      Measure.restrict_apply (ZaO _ _)]
    congr 2
    ext t
    exact (Zcb n s u t).symm
  simp_rw [he]
  apply Integrable.of_bound (measurable_measure_prodMk_left hE).ennreal_toReal.aestronglyMeasurable
    ((Measure.pi (fun _:Fin n => μ)).real Set.univ)
  filter_upwards [] with s
  rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
  exact measureReal_mono (Set.subset_univ _)

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.LogarithmicMeasureIntegrable

namespace OAI

namespace JointDickman
open MeasureTheory Set

 theorem logarithmicPrimeMeasure_integrable_iff {c:ℝ} (hc:0 < c) (hc1:c ≤ 1)
    (f:ℝ → ℝ) :
    Integrable f (Zaa c:Measure ℝ) ↔
      IntervalIntegrable (fun t => f t/t) volume c 1:=by
  change Integrable f (Measure.map Real.exp (volume.restrict (Ioc (Real.log c) 0))) ↔ _
  rw [Real.isOpenEmbedding_exp.measurableEmbedding.integrable_map_iff,
    intervalIntegrable_iff_integrableOn_Ioc_of_le hc1]
  have hj:=integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc
    (fun t (_:t ∈ Ioc (Real.log c) 0) => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn (fun t => f t/t)
  rw [Real.image_exp_Ioc,Real.exp_log hc,Real.exp_zero] at hj
  rw [hj]
  unfold IntegrableOn
  have he:(fun x:ℝ => |Real.exp x| • (f (Real.exp x)/Real.exp x)) = f ∘ Real.exp:=by
    funext t
    simp only [Function.comp_apply,abs_of_pos (Real.exp_pos t),smul_eq_mul]
    field_simp
  rw [he]

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.LogarithmicSimplexRecurrence

namespace OAI

namespace JointDickman
open MeasureTheory Set

noncomputable def Zal (n:ℕ) (c:ℝ):ℝ:=
  Zam (Zaa c) n 1

 theorem logarithmicSimplex_slice {c s:ℝ} (hc:0 < c) (hcs:c ≤ s) (hs:s < 1)
    (n:ℕ) :
    Zam ((Zaa c:Measure ℝ).restrict (Ioi s)) n (1-s) =
      Zal n (s/(1-s)):=by
  rw [logarithmicPrimeMeasure_restrict_Ioi hc hcs]
  exact logarithmicSimplexMass_scale (hc.trans_le hcs) (by linarith) (by linarith [hc.trans_le hcs]) n

 theorem logarithmicSimplex_succ {c:ℝ} (hc:0 < c) (hc1:c ≤ 1) (n:ℕ) :
    Zal (n+1) c =
      ∫ s in c..1,Zal n (s/(1-s))/s:=by
  rw [Zal,Zec,logarithmicPrimeMeasure_integral hc hc1]
  apply intervalIntegral.integral_congr_Ioo_of_le hc1
  intro s hs
  dsimp only
  rw [logarithmicSimplex_slice hc hs.1.le hs.2]

 theorem logarithmicSimplex_integrable {c:ℝ} (hc:0 < c) (hc1:c ≤ 1) (n:ℕ) :
    IntervalIntegrable (fun s => Zal n (s/(1-s))/s) volume c 1:=by
  have hi:=(logarithmicPrimeMeasure_integrable_iff hc hc1 _).mp
    (orderedSimplexMass_succ_integrable (Zaa c) n 1)
  apply hi.congr_uIoo
  intro s hs
  rw [uIoo_of_le hc1] at hs
  dsimp only
  rw [logarithmicSimplex_slice hc hs.1.le hs.2]

 theorem logarithmicSimplex_zero (c:ℝ):Zal 0 c = 1:=by
  have he:Zae 0 1 = Set.univ:=by
    ext t
    simp [Zae,StrictMono]
  simp [Zal,Zam,he,measureReal_def]

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.LogarithmicSimplexCutoff

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory

 theorem logarithmicSimplex_eq_zero {c:ℝ} (hc:0 < c) (n:ℕ)
    (hnc:1 ≤ ((n+1:ℕ):ℝ)*c):Zal (n+1) c = 0:=by
  have hs : ∀ᵐ t ∂(Zaa c:Measure ℝ),c < t:=by
    have hs' : ∀ᵐ t ∂(Zaa c:Measure ℝ),t ∈ Set.Ioc c 1:=by
      rw [ae_iff]
      exact (FiniteMeasure.null_iff_toMeasure_null _ _).mp (ZaT hc)
    exact hs'.mono (fun _ ht => ht.1)
  have hp : ∀ᵐ t:Fin (n+1) → ℝ ∂Measure.pi (fun _:Fin (n+1) =>
      (Zaa c:Measure ℝ)),∀ i,c < t i:=
    eventually_all.mpr (fun i => (Measure.tendsto_eval_ae_ae (i:=i)).eventually hs)
  have hz:(Measure.pi (fun _:Fin (n+1) => (Zaa c:Measure ℝ)))
      (Zae (n+1) 1) = 0:=by
    have ha : ∀ᵐ t:Fin (n+1) → ℝ ∂Measure.pi (fun _:Fin (n+1) =>
        (Zaa c:Measure ℝ)),t ∉ Zae (n+1) 1:=by
      filter_upwards [hp] with t ht hmem
      have hh:=sum_lt_sum_of_nonempty (s:=(univ:Finset (Fin (n+1))))
        univ_nonempty (fun i _ => ht i)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
      exact (not_lt_of_ge hnc) (hh.trans_le hmem.2)
    simpa only [not_not,Set.ofPred_mem_eq] using (ae_iff.mp ha)
  simp only [Zal,Zam,measureReal_def,hz,ENNReal.toReal_zero]

noncomputable def Zar (N:ℕ) (c:ℝ):ℝ:=
  ∑ n ∈ range (N+1),(-1:ℝ)^n*Zal n c

 theorem logarithmicAvoidance_zero (c:ℝ):Zar 0 c = 1:=by
  simp [Zar,logarithmicSimplex_zero]

 theorem logarithmicAvoidance_initial {c:ℝ} (hc:1 ≤ c) (N:ℕ) :
    Zar N c = 1:=by
  have hc0:0 < c:=zero_lt_one.trans_le hc
  induction N with
  | zero => exact logarithmicAvoidance_zero c
  | succ N ih =>
    rw [Zar,sum_range_succ]
    change Zar N c+_ = 1
    rw [ih,logarithmicSimplex_eq_zero hc0 N,mul_zero,add_zero]
    have hN:(1:ℝ) ≤ (N+1:ℕ):=by exact_mod_cast (Nat.succ_pos N)
    exact hc.trans (le_mul_of_one_le_left hc0.le hN)

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.LogarithmicAvoidanceRecurrence

namespace OAI

namespace JointDickman
open Finset MeasureTheory

 theorem logarithmicAvoidance_succ {c:ℝ} (hc:0 < c) (hc1:c ≤ 1) (N:ℕ) :
    Zar (N+1) c =
      1 - ∫ s in c..1,Zar N (s/(1-s))/s:=by
  have hi (n:ℕ):IntervalIntegrable
      (fun s => (-1:ℝ)^n*(Zal n (s/(1-s))/s)) volume c 1:=
    (logarithmicSimplex_integrable hc hc1 n).const_mul _
  have hs:(∫ s in c..1,Zar N (s/(1-s))/s) =
      ∑ n ∈ range (N+1),(-1:ℝ)^n*Zal (n+1) c:=by
    simp only [Zar,sum_div]
    simp_rw [mul_div_assoc]
    rw [intervalIntegral.integral_finsetSum (fun n _ => hi n)]
    apply sum_congr rfl
    intro n _
    rw [intervalIntegral.integral_const_mul,← logarithmicSimplex_succ hc hc1]
  rw [hs,Zar,sum_range_succ']
  simp only [pow_zero,logarithmicSimplex_zero,one_mul]
  have he:(∑ k ∈ range (N+1),(-1:ℝ)^(k+1)*Zal (k+1) c) =
      -(∑ k ∈ range (N+1),(-1:ℝ)^k*Zal (k+1) c):=by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    rw [pow_succ]
    ring
  rw [he]
  ring

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.LogarithmicAvoidanceDickman

namespace OAI

namespace JointDickman
open MeasureTheory Erdos970.NumberTheoryLean

 theorem logarithmicAvoidance_eq_dickman (N:ℕ) {c:ℝ} (hc:0 < c)
    (hN:1/c ≤ (N:ℝ)+1) :
    Zar N c = Dickman.rho (1/c):=by
  induction N generalizing c with
  | zero =>
    rw [logarithmicAvoidance_zero,Dickman.rho_initial (by simpa using hN)]
  | succ N ih =>
    by_cases hc1:1 ≤ c
    · rw [logarithmicAvoidance_initial hc1,Dickman.rho_initial]
      exact (div_le_one hc).mpr hc1
    · have hc1' : c ≤ 1:=(lt_of_not_ge hc1).le
      rw [logarithmicAvoidance_succ hc hc1',dickman_reciprocal_integral hc hc1']
      congr 1
      apply intervalIntegral.integral_congr_Ioo_of_le hc1'
      intro s hs
      dsimp only
      have hs0:0 < s:=hc.trans hs.1
      have hd:0 < 1-s:=sub_pos.mpr hs.2
      have he:1/(s/(1-s)) = 1/s-1:=by
        field_simp
      have hb:1/(s/(1-s)) ≤ (N:ℝ)+1:=by
        rw [he]
        have hinv:=one_div_le_one_div_of_le hc hs.1.le
        push_cast at hN
        linarith
      rw [ih (div_pos hs0 hd) hb,he]

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.OrderedPrimeTupleLimit

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem Zed {c:ℝ} (hc:0 < c) (hc1:c < 1)
    (n:ℕ) (a b:Fin (n+1) → ℝ) {v:ℝ → ℝ} {u:ℝ}
    (hv:Tendsto v atTop (𝓝 u)) :
    Tendsto (fun x => ((FiniteMeasure.pi (fun _:Fin (n+1) => Zag c x))
      (Zap (n+1) a b (v x)):ℝ)) atTop
      (𝓝 ((FiniteMeasure.pi (fun _:Fin (n+1) => Zaa c))
        (Zap (n+1) a b u):ℝ)):=by
  have hm0:(Zaa c).mass ≠ 0:=by
    intro h
    have he:=congrArg ((↑):ℝ≥0 → ℝ) h
    rw [Zbc hc hc1.le,NNReal.coe_zero] at he
    linarith [Real.log_neg hc hc1]
  have hne:(FiniteMeasure.pi (fun _:Fin (n+1) => Zaa c)) ≠ 0:=by
    apply (FiniteMeasure.mass_nonzero_iff _).mp
    rw [FiniteMeasure.mass_pi]
    exact prod_ne_zero_iff.mpr (fun _ _ => hm0)
  apply ZdL
    (F:=fun x t => ((FiniteMeasure.pi (fun _:Fin (n+1) => Zag c x))
      (Zap (n+1) a b t):ℝ)) _ _
    (Zeb (c:=c) n a b).continuousAt hv
  · intro x s t hst
    apply NNReal.coe_le_coe.mpr
    apply FiniteMeasure.apply_mono
    rintro y ⟨hym,hyb,hys⟩
    exact ⟨hym,hyb,hys.trans hst⟩
  · intro t
    apply NNReal.tendsto_coe.mpr
    apply Zdv (Zdu hc hc1 (n+1)) hne
    apply (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
    exact Zea _ n a b t

theorem Zee {x:ℝ} (hx:1 < x) {h:ℕ}
    (v:Fin h → ℕ) (hv : ∀ i,0 < v i) :
    StrictMono (fun i => Real.log (v i)/Real.log x) ↔ StrictMono v:=by
  have he (i j:Fin h):Real.log (v i)/Real.log x < Real.log (v j)/Real.log x ↔ v i < v j:=by
    rw [div_lt_div_iff_of_pos_right (Real.log_pos hx),
      Real.log_lt_log_iff (by exact_mod_cast hv i) (by exact_mod_cast hv j)]
    exact_mod_cast (Iff.rfl:v i < v j ↔ v i < v j)
  constructor <;> intro hm i j hij
  · exact (he i j).mp (hm hij)
  · exact (he i j).mpr (hm hij)

open Classical in
theorem Zef {c x:ℝ} (hx:1 < x) (h:ℕ)
    (a b:Fin h → ℝ) (u:ℝ) :
    ((FiniteMeasure.pi (fun _:Fin h => Zag c x)) (Zap h a b u):ℝ) =
      ∑ v ∈ Zay (largePrimeSet x (x^c)) h,
        if (∀ i,x^(a i) < v i ∧ (v i:ℝ) ≤ x^(b i)) ∧
            (∏ i,(v i:ℝ)) ≤ x^u then ∏ i,1/(v i:ℝ) else 0:=by
  rw [ZdU,Zay,sum_filter]
  apply sum_congr rfl
  intro v hv
  have hp : ∀ i,0 < v i:=by
    intro i
    have hvi:=Fintype.mem_piFinset.mp hv i
    exact (Nat.mem_primesLE.mp (mem_filter.mp hvi).1).2.pos
  have hm:=Zee hx v hp
  have hb:(fun i => Real.log (v i)/Real.log x) ∈ ZaV h a b u ↔
      (∀ i,x^(a i) < v i ∧ (v i:ℝ) ≤ x^(b i)) ∧
        (∏ i,(v i:ℝ)) ≤ x^u:=by
    simp only [ZaV,Set.mem_inter_iff,Set.mem_pi,Set.mem_univ,
      forall_true_left,Set.mem_ofPred_eq,Zbb hx (hp _),
      ZdV hx v hp u]
  simp only [Zap,Set.mem_inter_iff,Set.mem_ofPred_eq,hm,hb]
  split_ifs <;> simp_all

open Classical in
theorem Zcc {c A:ℝ}
    (hc:0 < c) (hc1:c < 1) (hA:0 < A) (n:ℕ) (a b:Fin (n+1) → ℝ) :
    Tendsto (fun x:ℝ =>
      ∑ v ∈ Zay (largePrimeSet x (x^c)) (n+1),
        if (∀ i,x^(a i) < v i ∧ (v i:ℝ) ≤ x^(b i)) ∧
            (∏ i,(v i:ℝ)) ≤ A*x then ∏ i,1/(v i:ℝ) else 0) atTop
      (𝓝 ((FiniteMeasure.pi (fun _:Fin (n+1) => Zaa c))
        (Zap (n+1) a b 1):ℝ)):=by
  apply (Zed hc hc1 n a b (ZdW hA)).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  rw [Zef hx,ZdX hx (mul_pos hA (zero_lt_one.trans hx))]

end JointDickman

end OAI
-- OAI.NumberTheory.JointDickman.Arithmetic.PrimeAvoidanceDegreeLimit

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology

 theorem orderedPrimeBox_full_mass {c:ℝ} (hc:0 < c) (n:ℕ) :
    ((FiniteMeasure.pi (fun _:Fin n => Zaa c))
      (Zap n (fun _ => c) (fun _ => 1) 1):ℝ) = Zal n c:=by
  have hs : ∀ᵐ t ∂(Zaa c:Measure ℝ),t ∈ Set.Ioc c 1:=by
    rw [ae_iff]
    exact (FiniteMeasure.null_iff_toMeasure_null _ _).mp (ZaT hc)
  have hp : ∀ᵐ t:Fin n → ℝ ∂Measure.pi (fun _:Fin n =>
      (Zaa c:Measure ℝ)),t ∈ Set.pi Set.univ (fun _ => Set.Ioc c 1):=by
    have ht:=eventually_all.mpr (fun i:Fin n => (Measure.tendsto_eval_ae_ae (i:=i)).eventually hs)
    exact ht.mono (fun t ht i _ => ht i)
  have he:Zap n (fun _ => c) (fun _ => 1) 1 =
      Set.pi Set.univ (fun _ => Set.Ioc c 1) ∩ Zae n 1:=by
    ext t
    simp only [Zap,ZaV,Zae,Set.mem_inter_iff]
    tauto
  change ((Measure.pi (fun _:Fin n => (Zaa c:Measure ℝ)))
    (Zap n (fun _ => c) (fun _ => 1) 1)).toReal = _
  rw [he,Measure.measure_inter_eq_of_ae hp]
  rfl

 theorem primeAvoidanceDegree_tendsto {c:ℝ} (hc:0 < c) (hc1:c < 1) (n:ℕ) :
    Tendsto (fun x => Zaj (largePrimeSet x (x^c)) (fun _ => 0) ⌊x⌋₊ (n+1))
      atTop (𝓝 ((-1:ℝ)^(n+1)*Zal (n+1) c)):=by
  have ht:=(Zcc hc hc1 zero_lt_one n
    (fun _ => c) (fun _ => 1)).const_mul ((-1:ℝ)^(n+1))
  rw [orderedPrimeBox_full_mass hc] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  rw [ZbY,mul_sum]
  apply sum_congr rfl
  intro v hv
  have hb (i:Fin (n+1)):x^c < v i ∧ (v i:ℝ) ≤ x:=by
    obtain ⟨hp,hlo⟩:=mem_filter.mp ((ZaC.mp hv).1 i)
    obtain ⟨hpx,_⟩:=Nat.mem_primesLE.mp hp
    exact ⟨hlo,(Nat.le_floor_iff (zero_lt_one.trans hx).le).mp hpx⟩
  have hbd:(∏ i,v i) ≤ ⌊x⌋₊ ↔ (∏ i,(v i:ℝ)) ≤ x:=by
    rw [Nat.le_floor_iff (zero_lt_one.trans hx).le]
    norm_cast
  have hi:(∀ i,x^c < v i ∧ (v i:ℝ) ≤ x^1):=by simpa using hb
  have hden:(∏ i,1/(v i:ℝ)) = 1/(∏ i,v i:ℕ):=by
    push_cast
    simp [one_div,prod_inv_distrib]
  simp only [hi,true_and,one_mul,hbd,zero_sub,prod_const,card_univ,Fintype.card_fin]
  split_ifs <;> simp_all [div_eq_mul_inv]

end JointDickman

end OAI


namespace OAI
open Filter Finset Module
open scoped Topology
namespace JointDickman
noncomputable def weightedMean {G:Type*} [Fintype G] (μ:G → ℂ) :
    (G → ℂ) →ₗ[ℂ] ℂ where
  toFun f:=∑ a,μ a*f a
  map_add' f g:=by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c f:=by simp [Finset.mul_sum,mul_left_comm]
noncomputable def productMean {G H:Type*}
    (μ:(G → ℂ) →ₗ[ℂ] ℂ) (ν:(H → ℂ) →ₗ[ℂ] ℂ) :
    (G → ℂ) →ₗ[ℂ] (H → ℂ) →ₗ[ℂ] ℂ where
  toFun f:=
    { toFun:=fun g => μ f*ν g
      map_add':=by intros; simp [mul_add]
      map_smul':=by intros; simp [mul_left_comm] }
  map_add' f g:=by ext h; simp [add_mul]
  map_smul' c f:=by ext h; simp [mul_assoc]
noncomputable def Zeg {G H:Type*} (s:Finset ℕ) (w:ℂ)
    (u:ℕ → G) (v:ℕ → H) :
    (G → ℂ) →ₗ[ℂ] (H → ℂ) →ₗ[ℂ] ℂ where
  toFun f:=
    { toFun:=fun g => w * ∑ n ∈ s,f (u n)*g (v n)
      map_add':=by intros; simp [mul_add,Finset.sum_add_distrib]
      map_smul':=by intros; simp [Finset.mul_sum,mul_left_comm] }
  map_add' f g:=by ext h; simp [add_mul,Finset.sum_add_distrib,mul_add]
  map_smul' c f:=by ext h; simp [Finset.mul_sum,mul_assoc,mul_left_comm]
private theorem Zeh {ι E:Type*} [Fintype ι]
    [AddCommGroup E] [Module ℂ E] (b:Basis ι ℂ E)
    (L:E →ₗ[ℂ] ℂ) (v:E) :
    L v = ∑ i,b.repr v i*L (b i):=by
  calc
    L v = L (∑ i,b.repr v i • b i):=congrArg L (b.sum_repr v).symm
    _ = _:=by rw [map_sum]; simp only [map_smul,smul_eq_mul]
theorem Zcd {ι E:Type*} [Fintype ι]
    [AddCommGroup E] [Module ℂ E] (b:Basis ι ℂ E)
    (Q:ℕ → E →ₗ[ℂ] ℂ) (L:E →ₗ[ℂ] ℂ)
    (h : ∀ i,Tendsto (fun N => Q N (b i)) atTop (𝓝 (L (b i))))
    (v:E):Tendsto (fun N => Q N v) atTop (𝓝 (L v)):=by
  simp_rw [Zeh b _ v]
  exact tendsto_finsetSum Finset.univ fun i _ => tendsto_const_nhds.mul (h i)
theorem Zei {ι κ E F:Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (b:Basis ι ℂ E) (c:Basis κ ℂ F)
    (Q:ℕ → E →ₗ[ℂ] F →ₗ[ℂ] ℂ) (L:E →ₗ[ℂ] F →ₗ[ℂ] ℂ)
    (h : ∀ i j,Tendsto (fun N => Q N (b i) (c j)) atTop (𝓝 (L (b i) (c j))))
    (v:E) (w:F):Tendsto (fun N => Q N v w) atTop (𝓝 (L v w)):=by
  have hb (i:ι):Tendsto (fun N => Q N (b i) w) atTop (𝓝 (L (b i) w)):=
    Zcd c (fun N => Q N (b i)) (L (b i)) (h i) w
  exact Zcd b (fun N => (Q N).flip w) (L.flip w) hb v
theorem Zej {G H:Type*}
    [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    (Q:ℕ → (G → ℂ) →ₗ[ℂ] (H → ℂ) →ₗ[ℂ] ℂ)
    (L:(G → ℂ) →ₗ[ℂ] (H → ℂ) →ₗ[ℂ] ℂ)
    (h : ∀ (χ:AddChar G ℂ) (ψ:AddChar H ℂ),
      Tendsto (fun N => Q N χ ψ) atTop (𝓝 (L χ ψ)))
    (f:G → ℂ) (g:H → ℂ) :
    Tendsto (fun N => Q N f g) atTop (𝓝 (L f g)):=by
  exact Zei (AddChar.complexBasis G) (AddChar.complexBasis H)
    Q L (by simpa only [AddChar.complexBasis_apply] using h) f g
theorem Zek {G H:Type*}
    [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    (s:ℕ → Finset ℕ) (w:ℕ → ℂ) (u:ℕ → ℕ → G) (v:ℕ → ℕ → H)
    (μ:G → ℂ) (ν:H → ℂ)
    (h : ∀ (χ:AddChar G ℂ) (ψ:AddChar H ℂ),
      Tendsto (fun N => w N * ∑ n ∈ s N,χ (u N n)*ψ (v N n)) atTop
        (𝓝 ((∑ a,μ a*χ a)*(∑ b,ν b*ψ b))))
    (f:G → ℂ) (g:H → ℂ) :
    Tendsto (fun N => w N * ∑ n ∈ s N,f (u N n)*g (v N n)) atTop
      (𝓝 ((∑ a,μ a*f a)*(∑ b,ν b*g b))):=by
  exact Zej
    (fun N => Zeg (s N) (w N) (u N) (v N))
    (productMean (weightedMean μ) (weightedMean ν)) h f g
theorem Zel {G H:Type*}
    [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    (s:ℕ → Finset ℕ) (w:ℕ → ℂ) (u:ℕ → ℕ → G) (v:ℕ → ℕ → H)
    (μ:G → ℂ) (ν:H → ℂ)
    (h : ∀ (χ:AddChar G ℂ) (ψ:AddChar H ℂ),
      Tendsto (fun N => w N * ∑ n ∈ s N,χ (u N n)*ψ (v N n)) atTop
        (𝓝 ((∑ a,μ a*χ a)*(∑ b,ν b*ψ b))))
    (A:G → Prop) (B:H → Prop) [DecidablePred A] [DecidablePred B] :
    Tendsto (fun N => w N * ∑ n ∈ s N,
      (if A (u N n) ∧ B (v N n) then (1:ℂ) else 0)) atTop
      (𝓝 ((∑ a with A a,μ a)*(∑ b with B b,ν b))):=by
  have hind (a:G) (b:H) :
      (if A a then (1:ℂ) else 0)*(if B b then 1 else 0) =
        if A a ∧ B b then 1 else 0:=by
    by_cases ha:A a <;> by_cases hb:B b <;> simp [ha,hb]
  simpa only [hind,mul_ite,mul_one,mul_zero,← Finset.sum_filter] using
    Zek s w u v μ ν h
      (fun a => if A a then 1 else 0) (fun b => if B b then 1 else 0)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
def Zas (a b:ℝ) (N n:ℕ):Prop:=
  ((OMA.S_erdos_928.P n):ℝ) ≤ (N:ℝ)^a ∧
    ((OMA.S_erdos_928.P (n+1)):ℝ) ≤ (N:ℝ)^b
def movingEvent (a b:ℝ) (n:ℕ):Prop:=
  ((OMA.S_erdos_928.P n):ℝ) ≤ (n:ℝ)^a ∧
    ((OMA.S_erdos_928.P (n+1)):ℝ) ≤ (n:ℝ)^b
noncomputable def Zac (P:ℕ → Prop) (N:ℕ):ℕ:=by
  classical
  exact ((Finset.Icc 2 N).filter P).card
noncomputable def Zaz (P:ℕ → Prop) (N:ℕ):ℝ:=
  (Zac P N:ℝ)/N
theorem Zem {P Q:ℕ → Prop} {N:ℕ}
    (h : ∀ n ∈ Finset.Icc 2 N,P n → Q n) :
    Zac P N ≤ Zac Q N:=by
  classical
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1,h n hn.1 hn.2⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem Zen (Q:Finset ℕ) {N:ℕ} (hN:N ≠ 0)
    (hQ : ∀ q ∈ Q,N < q):(∑ q ∈ Q,1/(q:ℝ)^2) ≤ 1/(N:ℝ):=by
  let M:=max N (Q.sup id)
  have hsub:Q ⊆ Ioc N M:=by
    intro q hq
    exact mem_Ioc.mpr ⟨hQ q hq,(le_sup (f:=id) hq).trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑ q ∈ Ioc N M,1/(q:ℝ)^2:=
      sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    _ ≤ 1/(N:ℝ) - 1/(M:ℝ):=by
      simpa only [one_div] using (sum_Ioc_inv_sq_le_sub (α:=ℝ) hN (le_max_left _ _))
    _ ≤ _:=sub_le_self _ (by positivity)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def primeBin (x:ℝ) (J k:ℕ):Finset ℕ:=by
  classical
  exact (Finset.Ioc ⌊x^((k:ℝ)/J)⌋₊ ⌊x^(((k:ℝ)+1)/J)⌋₊).filter Nat.Prime
def binCount (E:Finset ℕ) (n:ℕ):ℕ:=∑ p ∈ E,n.factorization p
theorem Zeo (E:Finset ℕ) (n:ℕ)
    (h : ∀ p ∈ E,¬p ∣ n):binCount E n = 0:=by
  exact Finset.sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd (h p hp)
section Labels
variable {ι R:Type*} [Fintype ι] [CommMonoidWithZero R]
noncomputable def binLabel (E:ι → Finset ℕ) (z:ι → R):ArithmeticFunction R:=
  ⟨fun n => if n = 0 then 0 else ∏ i,z i^binCount (E i) n,by simp⟩
@[simp] theorem Zep (E:ι → Finset ℕ) (z:ι → R) :
    binLabel E z 0 = 0:=by simp [binLabel]
theorem Zbf {n:ℕ} (hn:n ≠ 0) (E:ι → Finset ℕ) (z:ι → R) :
    binLabel E z n = ∏ i,z i^binCount (E i) n:=by simp [binLabel,hn]
end Labels
section Bounds
variable {ι:Type*} [Fintype ι] (E:ι → Finset ℕ)
theorem Zeq (z:ι → ℂ) (hz : ∀ i,‖z i‖ = 1)
    {n:ℕ} (hn:n ≠ 0) : ‖binLabel E z n‖ = 1:=by
  simp [Zbf hn,norm_prod,norm_pow,hz]
theorem Zer (z:ι → ℂ) (hz : ∀ i,‖z i‖ = 1) (n:ℕ) :
    ‖binLabel E z n‖ ≤ 1:=by
  by_cases hn:n = 0
  · simp [hn]
  exact (Zeq E z hz hn).le
end Bounds
section Interpolation
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
noncomputable def Zav {m:ℕ} (j:Fin m):ℝ:=((j:ℝ)+1)/((m:ℝ)+1)
theorem Zes {m:ℕ} (j:Fin m) :
    Zav j ∈ Set.Icc (0:ℝ) 1:=by
  constructor
  · unfold Zav
    positivity
  · unfold Zav
    apply (div_le_one (by positivity:0 < (m:ℝ)+1)).mpr
    exact_mod_cast Nat.succ_le_succ j.isLt.le
theorem Zet (m:ℕ) :
    Function.Injective (@Zav m):=by
  intro a b h
  apply Fin.ext
  have hden:(m:ℝ)+1 ≠ 0:=by positivity
  have heq:(a:ℝ)+1 = (b:ℝ)+1:=(div_left_inj' hden).mp h
  exact_mod_cast add_right_cancel heq
private theorem Zeu {m:ℕ} (v:Fin m → ℂ)
    (hv:Function.Injective v) (b t:ι → Fin m) :
    (∑ a:ι → Fin m,
      (∏ i,(Matrix.vandermonde v)⁻¹ (b i) (a i)) *
        ∏ i,v (a i)^((t i:Fin m):ℕ)) = if b = t then 1 else 0:=by
  classical
  have hinv:=Matrix.nonsing_inv_mul (Matrix.vandermonde v)
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv))
  calc
    _ = ∑ a:ι → Fin m,
        ∏ i,(Matrix.vandermonde v)⁻¹ (b i) (a i)*v (a i)^((t i:Fin m):ℕ):=by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.prod_mul_distrib]
    _ = ∏ i,∑ a:Fin m,
        (Matrix.vandermonde v)⁻¹ (b i) a*v a^((t i:Fin m):ℕ):=
      (Fintype.prod_sum (fun (i:ι) (a:Fin m) =>
        (Matrix.vandermonde v)⁻¹ (b i) a*v a^((t i:Fin m):ℕ))).symm
    _ = ∏ i,if b i = t i then (1:ℂ) else 0:=by
      apply Finset.prod_congr rfl
      intro i _
      simpa only [Matrix.mul_apply,Matrix.vandermonde_apply,Matrix.one_apply] using
        congrArg (fun A:Matrix (Fin m) (Fin m) ℂ => A (b i) (t i)) hinv
    _ = _:=by
      by_cases h:b = t
      · simp [h]
      · rw [if_neg h]
        obtain ⟨i,hi⟩:=Function.ne_iff.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
theorem Zev {m:ℕ} (v:Fin m → ℝ)
    (hv:Function.Injective v) (F:(ι → Fin m) → ℂ) :
    ∃ c:(ι → Fin m) → ℂ,∀ t:ι → Fin m,
      F t = ∑ a:ι → Fin m,c a * ∏ i,(v (a i):ℂ)^((t i:Fin m):ℕ):=by
  classical
  let V:=Matrix.vandermonde (fun j => (v j:ℂ))
  let c:(ι → Fin m) → ℂ:=fun a => ∑ b:ι → Fin m,
    F b * ∏ i,V⁻¹ (b i) (a i)
  refine ⟨c,fun t => ?_⟩
  symm
  calc
    _ = ∑ b:ι → Fin m,F b *
        ∑ a:ι → Fin m,(∏ i,V⁻¹ (b i) (a i)) *
          ∏ i,(v (a i):ℂ)^((t i:Fin m):ℕ):=by
      simp only [c,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = ∑ b:ι → Fin m,F b*(if b = t then 1 else 0):=by
      apply Finset.sum_congr rfl
      intro b _
      rw [show (∑ a:ι → Fin m,(∏ i,V⁻¹ (b i) (a i)) *
          ∏ i,(v (a i):ℂ)^((t i:Fin m):ℕ)) = if b = t then 1 else 0 from
        Zeu (fun j => (v j:ℂ)) (Complex.ofReal_injective.comp hv) b t]
    _ = F t:=by simp
end Interpolation
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def Zbq {ι:Type*} [Fintype ι]
    (J:ℕ) (k:ι → ℕ) (z:ι → ℂ) (N n:ℕ):ℂ:=
  binLabel (fun i => primeBin (N:ℝ) J (k i)) z n
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem Zat {x:ℝ} (hx:0 ≤ x) (J k p:ℕ) :
    p ∈ primeBin x J k ↔ p.Prime ∧
      x^((k:ℝ)/J) < (p:ℝ) ∧ (p:ℝ) ≤ x^(((k:ℝ)+1)/J):=by
  classical
  simp only [primeBin,Finset.mem_filter,Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hl,hu⟩,hp⟩
    exact ⟨hp,Nat.lt_of_floor_lt hl,
      (Nat.le_floor_iff (Real.rpow_nonneg hx _)).mp hu⟩
  · rintro ⟨hp,hl,hu⟩
    exact ⟨⟨(Nat.floor_lt (Real.rpow_nonneg hx _)).mpr hl,
      (Nat.le_floor_iff (Real.rpow_nonneg hx _)).mpr hu⟩,hp⟩
theorem Zew (E:Finset ℕ) (n:ℕ) :
    (∏ p ∈ E,p^n.factorization p) ∣ n:=by
  classical
  let f:ℕ →₀ ℕ:=n.factorization.filter (fun p => p ∈ E)
  have hf:f ≤ n.factorization:=by
    intro p
    simp only [f,Finsupp.filter_apply]
    split_ifs <;> simp
  have hsupp:f.support ⊆ E:=by
    intro p hp
    exact (Finset.mem_filter.mp (show p ∈ n.factorization.support.filter (fun p => p ∈ E) from hp)).2
  have heq:f.prod (fun p a => p^a) = ∏ p ∈ E,p^n.factorization p:=by
    rw [Finsupp.prod_of_support_subset f hsupp _ (by simp)]
    apply Finset.prod_congr rfl
    intro p hp
    simp only [f,Finsupp.filter_apply,if_pos hp]
  rw [← heq]
  exact Nat.prod_pow_dvd_of_le_factorization hf
theorem Zex (E:Finset ℕ) {n:ℕ} (hn:n ≠ 0)
    {q:ℝ} (hq:0 ≤ q) (hE : ∀ p ∈ E,q ≤ (p:ℝ)) :
    q^binCount E n ≤ (n:ℝ):=by
  calc
    q^binCount E n = ∏ p ∈ E,q^n.factorization p:=
      (Finset.prod_pow_eq_pow_sum E n.factorization q).symm
    _ ≤ ∏ p ∈ E,(p:ℝ)^n.factorization p:=
      Finset.prod_le_prod (fun p _ => pow_nonneg hq _)
        (fun p hp => pow_le_pow_left₀ hq (hE p hp) _)
    _ = ((∏ p ∈ E,p^n.factorization p:ℕ):ℝ):=by norm_cast
    _ ≤ n:=by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Zew E n)
theorem Zce (J:ℕ) (hJ:0 < J) (C:ℝ) :
    ∀ᶠ x:ℝ in atTop,∀ k:ℕ,1 ≤ k → ∀ n:ℕ,1 ≤ n →
      (n:ℝ) ≤ C*x → binCount (primeBin x J k) n ≤ J:=by
  have hJreal:(0:ℝ) < J:=by exact_mod_cast hJ
  have hroot:=(tendsto_rpow_atTop (div_pos zero_lt_one hJreal)).eventually
    (eventually_gt_atTop C)
  filter_upwards [hroot,eventually_ge_atTop (1:ℝ)] with x hxC hxone
  intro k hk n hn hnupper
  let q:ℝ:=x^((1:ℝ)/J)
  have hxpos:0 < x:=lt_of_lt_of_le zero_lt_one hxone
  have hq:1 ≤ q:=Real.one_le_rpow hxone (div_nonneg zero_le_one hJreal.le)
  have hprimes : ∀ p ∈ primeBin x J k,q ≤ (p:ℝ):=by
    intro p hp
    have hl:=((Zat hxpos.le J k p).mp hp).2.1
    have hexp:(1:ℝ)/J ≤ (k:ℝ)/J:=
      div_le_div_of_nonneg_right (by exact_mod_cast hk) hJreal.le
    exact (Real.rpow_le_rpow_of_exponent_le hxone hexp).trans hl.le
  have hpow:=Zex (primeBin x J k) (by omega:n ≠ 0) (le_trans zero_le_one hq) hprimes
  have hrootpow:q^J = x:=by
    simpa only [q,one_div] using Real.rpow_inv_natCast_pow hxpos.le (by omega:J ≠ 0)
  by_contra hcount
  have hjcount:J+1 ≤ binCount (primeBin x J k) n:=by omega
  have hmon:=pow_le_pow_right₀ hq hjcount
  have hbig:C*x < q^(J+1):=by
    rw [pow_succ,hrootpow]
    dsimp [q] at hxC ⊢
    nlinarith
  linarith
private theorem Zey (y:ℕ → ℝ) (a:ℝ) {d:ℕ}
    (hzero:y 0 < a) (hend:a ≤ y d) :
    ∃ k:ℕ,k < d ∧ y k < a ∧ a ≤ y (k+1):=by
  induction d with
  | zero => exact False.elim (not_lt_of_ge hend hzero)
  | succ d ih =>
    by_cases hd:a ≤ y d
    · obtain ⟨k,hk,hl,hu⟩:=ih hd
      exact ⟨k,Nat.lt_trans hk (Nat.lt_succ_self d),hl,hu⟩
    · exact ⟨d,Nat.lt_succ_self d,lt_of_not_ge hd,hend⟩
theorem Zcf {x:ℝ} (hx:0 ≤ x) {J r p:ℕ}
    (hJ:0 < J) (hr:r ≤ J) (hp:p.Prime)
    (hlow:x^((r:ℝ)/J) < (p:ℝ)) (hhigh:(p:ℝ) ≤ x) :
    ∃ k ∈ Finset.Ico r J,p ∈ primeBin x J k:=by
  let y:ℕ → ℝ:=fun i => x^(((r+i:ℕ):ℝ)/J)
  have hzero:y 0 < (p:ℝ):=by simpa only [y,Nat.add_zero] using hlow
  have hend:(p:ℝ) ≤ y (J - r):=by
    have hindices:r+(J - r) = J:=by omega
    change (p:ℝ) ≤ x^(((r+(J - r):ℕ):ℝ)/J)
    rw [hindices,div_self (by exact_mod_cast (Nat.ne_of_gt hJ):(J:ℝ) ≠ 0),
      Real.rpow_one]
    exact hhigh
  obtain ⟨i,hi,hlo,hhi⟩:=Zey y (p:ℝ) hzero hend
  refine ⟨r+i,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  apply (Zat hx J (r+i) p).mpr
  refine ⟨hp,hlo,?_⟩
  simpa only [y,Nat.cast_add,Nat.cast_one,add_assoc] using hhi
theorem Zcg {x:ℝ} (hx:1 ≤ x)
    {J r n:ℕ} (hJ:0 < J) (hr:r ≤ J) (hn:1 ≤ n) (hnx:(n:ℝ) ≤ x) :
    ((OMA.S_erdos_928.P n):ℝ) ≤ x^((r:ℝ)/J) ↔
      ∀ k ∈ Finset.Ico r J,binCount (primeBin x J k) n = 0:=by
  have hnzero:n ≠ 0:=by omega
  have hxzero:0 ≤ x:=le_trans zero_le_one hx
  constructor
  · intro hsmooth k hk
    apply Zeo
    intro p hp hpdiv
    obtain ⟨hpprime,hplower,_⟩:=(Zat hxzero J k p).mp hp
    have hpmax:(p:ℝ) ≤ (OMA.S_erdos_928.P n):=by
      exact_mod_cast (Finset.le_sup (f:=id) (Nat.mem_primeFactors.mpr ⟨hpprime,hpdiv,hnzero⟩):p ≤ OMA.S_erdos_928.P n)
    have hexp:(r:ℝ)/J ≤ (k:ℝ)/J:=
      div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_Ico.mp hk).1) (Nat.cast_nonneg _)
    have hpower:=Real.rpow_le_rpow_of_exponent_le hx hexp
    linarith
  · intro hcounts
    by_cases hone:n = 1
    · subst n
      simp [OMA.S_erdos_928.P,Real.rpow_nonneg hxzero]
    by_contra hsmooth
    have hm:OMA.S_erdos_928.P n ∈ n.primeFactors:=by
      obtain ⟨q,hq,he⟩:=Finset.exists_mem_eq_sup _
        (Nat.nonempty_primeFactors.mpr (show 1 < n by omega)) id
      unfold OMA.S_erdos_928.P
      rw [he]
      exact hq
    have hpprime:=Nat.prime_of_mem_primeFactors hm
    have hpupper:((OMA.S_erdos_928.P n):ℝ) ≤ x:=by
      have hpn:((OMA.S_erdos_928.P n):ℝ) ≤ n:=by exact_mod_cast Nat.le_of_dvd (by omega:0 < n) (Nat.dvd_of_mem_primeFactors hm)
      exact hpn.trans hnx
    obtain ⟨k,hk,hpmem⟩:=Zcf hxzero hJ hr hpprime
      (lt_of_not_ge hsmooth) hpupper
    have hpcount:0 < n.factorization (OMA.S_erdos_928.P n):=
      hpprime.factorization_pos_of_dvd hnzero (Nat.dvd_of_mem_primeFactors hm)
    have hle:n.factorization (OMA.S_erdos_928.P n) ≤ binCount (primeBin x J k) n:=
      Finset.single_le_sum (fun p _ => Nat.zero_le (n.factorization p)) hpmem
    rw [hcounts k hk] at hle
    omega
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Erdos970.NumberTheoryLean
open scoped Topology
theorem Zez (t:ℝ):0 ≤ dickmanCDF t:=by
  unfold dickmanCDF
  split_ifs
  · exact le_rfl
  · exact Dickman.rho_nonneg _
theorem ZeA:Monotone dickmanCDF:=by
  intro a b hab
  by_cases ha:a ≤ 0
  · simpa [dickmanCDF,ha] using Zez b
  have ha' : 0 < a:=lt_of_not_ge ha
  have hb:0 < b:=ha'.trans_le hab
  simp only [dickmanCDF,if_neg ha,if_neg (not_le.mpr hb)]
  exact Dickman.rho_antitone (one_div_le_one_div_of_le ha' hab)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
abbrev BinCountState (J:ℕ):=Fin (J-1) → Fin (J+1)
noncomputable def Zab (J:ℕ) (x:ℝ) (n:ℕ):BinCountState J:=
  fun i => ⟨min (binCount (primeBin x J (i.val+1)) n) J,
    (min_le_right _ _).trans_lt (Nat.lt_succ_self J)⟩
noncomputable def Zad (J:ℕ) (A x:ℝ) (r:BinCountState J):ℝ:=
  (((Ioc 0 ⌊A*x⌋₊).filter (fun n => Zab J x n = r)).card:ℝ)/(A*x)
namespace PublishedInputs
def FiniteBinDistributionInput:Prop:=
  ∀ J:ℕ,2 ≤ J → ∃ ν:BinCountState J → ℝ,
    (∀ r,0 ≤ ν r) ∧ (∑ r,ν r = 1) ∧
    (∀ A:ℝ,0 < A → ∀ r,
      Tendsto (fun x:ℝ => Zad J A x r) atTop (𝓝 (ν r))) ∧
    (∀ k:ℕ,0 < k → k < J →
      (∑ r with ∀ i:Fin (J-1),k ≤ i.val+1 → r i = 0,ν r) =
        dickmanCDF ((k:ℝ)/J))
end PublishedInputs
theorem Zch {J:ℕ} (hJ:0 < J) (A:ℝ) :
    ∀ᶠ x:ℝ in atTop,∀ n:ℕ,1 ≤ n → (n:ℝ) ≤ A*x →
      ∀ i:Fin (J-1),(Zab J x n i).val =
        binCount (primeBin x J (i.val+1)) n:=by
  filter_upwards [Zce J hJ A] with x hx n hn hnx i
  exact min_eq_left (hx (i.val+1) (by omega) n hn hnx)
theorem Zbg {G R:Type*} [Fintype G] [DecidableEq G]
    [CommSemiring R] (S:Finset ℕ) (v:ℕ → G) (f:G → R) :
    (∑ n ∈ S,f (v n)) = ∑ r:G,((S.filter (fun n => v n = r)).card:R)*f r:=by
  classical
  calc
    _ = ∑ n ∈ S,∑ r:G,if v n = r then f r else 0:=by simp
    _ = ∑ r:G,∑ n ∈ S,if v n = r then f r else 0:=sum_comm
    _ = _:=by simp only [← sum_filter,sum_const,nsmul_eq_mul]
theorem Zci
    {J:ℕ} (hJ:0 < J) (ν:BinCountState J → ℝ)
    (hν : ∀ A:ℝ,0 < A → ∀ r,
      Tendsto (fun x:ℝ => Zad J A x r) atTop (𝓝 (ν r)))
    (ζ:Fin (J-1) → ℂ) {A:ℝ} (hA:0 < A) :
    Tendsto (fun x:ℝ =>
      (∑ n ∈ Ioc 0 ⌊A*x⌋₊,binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ n)/
        (A*x:ℂ)) atTop
      (𝓝 (∑ r:BinCountState J,(ν r:ℂ)*∏ i,ζ i^(r i).val)):=by
  have ht:=tendsto_finsetSum univ (fun r _ =>
    ((Complex.continuous_ofReal.tendsto _).comp (hν A hA r)).mul_const
      (∏ i:Fin (J-1),ζ i^(r i).val))
  apply ht.congr'
  filter_upwards [Zch hJ A] with x hx
  symm
  have he : ∀ n ∈ Ioc 0 ⌊A*x⌋₊,
      binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ n =
        ∏ i,ζ i^(Zab J x n i).val:=by
    intro n hn
    have hn0:1 ≤ n:=(mem_Ioc.mp hn).1
    rw [Zbf (by omega:n ≠ 0)]
    apply prod_congr rfl
    intro i _
    rw [hx n hn0 ((Nat.le_floor_iff' (by omega:n ≠ 0)).mp (mem_Ioc.mp hn).2) i]
  rw [sum_congr rfl he,Zbg (Ioc 0 ⌊A*x⌋₊) (Zab J x)
    (fun r:BinCountState J => ∏ i,ζ i^(r i).val)]
  simp only [sum_div,Function.comp_apply,Zad,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_mul]
  apply sum_congr rfl
  intro r _
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def Zau {J:ℕ} (ν:BinCountState J → ℝ)
    (ζ:Fin (J-1) → ℂ):ℂ:=∑ r,(ν r:ℂ)*∏ i,ζ i^(r i).val
noncomputable def ZaI (J:ℕ) (ζ:Fin (J-1) → ℂ) (μ:ℂ)
    (A x:ℝ):ℂ:=
  (∑ n ∈ Ioc 0 ⌊A*x⌋₊,
    (binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ n-μ))/(A*x:ℂ)
theorem ZeB {J:ℕ} (ν:BinCountState J → ℝ)
    (hν : ∀ r,0 ≤ ν r) (hνone : ∑ r,ν r = 1)
    (ζ:Fin (J-1) → ℂ) (hζ : ∀ i,‖ζ i‖ = 1) :
    ‖Zau ν ζ‖ ≤ 1:=by
  unfold Zau
  calc
    _ ≤ ∑ r:BinCountState J,‖(ν r:ℂ)*∏ i,ζ i^(r i).val‖:=norm_sum_le _ _
    _ = ∑ r:BinCountState J,ν r:=by
      apply sum_congr rfl
      intro r _
      simp [norm_prod,norm_pow,hζ,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hν r)]
    _ = 1:=hνone
theorem ZeC {J:ℕ} (hJ:0 < J)
    (ν:BinCountState J → ℝ)
    (hν : ∀ A:ℝ,0 < A → ∀ r,
      Tendsto (fun x:ℝ => Zad J A x r) atTop (𝓝 (ν r)))
    (ζ:Fin (J-1) → ℂ) {A:ℝ} (hA:0 < A) :
    Tendsto (ZaI J ζ (Zau ν ζ) A) atTop (𝓝 0):=by
  have hmean:=Zci hJ ν hν ζ hA
  have hfloor:=(Complex.continuous_ofReal.tendsto (1:ℝ)).comp
    ((tendsto_nat_floor_div_atTop (R:=ℝ)).comp (tendsto_id.const_mul_atTop hA))
  have hh:=hmean.sub (hfloor.const_mul (Zau ν ζ))
  convert hh using 1
  · funext x
    simp only [ZaI,Zau,sum_sub_distrib,sum_const,
      nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,sub_div,Complex.ofReal_div,Complex.ofReal_natCast,
      Complex.ofReal_mul,Function.comp_apply,id_eq]
    ring
  · simp [Zau]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology
noncomputable def ZaP {ι:Type*} [Fintype ι]
    (J₁:ℕ) (k₁:ι → ℕ) (z₁:ι → ℂ) (J₂:ℕ)
    (z₂:Fin (J₂-1) → ℂ) (μ:ℂ) (N:ℕ):ℂ:=
  (∑ n ∈ range N,star (Zbq J₁ k₁ z₁ N n) *
    (Zbq J₂ (fun i:Fin (J₂-1) => i.val+1) z₂ N (n+1)-μ))/(N:ℂ)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
open scoped Fin.NatCast
noncomputable def Zaq {J:ℕ} (χ:AddChar (BinCountState J) ℂ)
    (i:Fin (J-1)):ℂ:=χ (Pi.single i 1)
theorem Zbh {J:ℕ} (χ:AddChar (BinCountState J) ℂ)
    (i:Fin (J-1)) : ‖Zaq χ i‖ = 1:=χ.norm_apply _
theorem Zcj {J:ℕ} (χ:AddChar (BinCountState J) ℂ) (r:BinCountState J) :
    χ r = ∏ i,Zaq χ i^(r i).val:=by
  have hn (n:ℕ):n • (1:Fin (J+1)) = (n:Fin (J+1)):=by
    induction n with
    | zero => simp
    | succ n ih => simp only [succ_nsmul,ih,Nat.cast_add,Nat.cast_one]
  have he:r = ∑ i:Fin (J-1),(r i).val • Pi.single i (1:Fin (J+1)):=by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply]
    simp only [Pi.single_apply,smul_ite,smul_zero,sum_ite_eq,mem_univ,ite_true]
    rw [hn,Fin.cast_val_eq_self]
  conv_lhs => rw [he]
  have hsum (s:Finset (Fin (J-1))) :
      χ (∑ i ∈ s,(r i).val • Pi.single i (1:Fin (J+1))) =
        ∏ i ∈ s,χ ((r i).val • Pi.single i (1:Fin (J+1))):=by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp only [sum_insert hi,prod_insert hi,χ.map_add_eq_mul,ih]
  rw [hsum]
  apply prod_congr rfl
  intro i _
  exact χ.map_nsmul_eq_pow _ _
theorem Zck {J:ℕ} (χ:AddChar (BinCountState J) ℂ)
    {x:ℝ} {n:ℕ} (hn:n ≠ 0)
    (hcounts : ∀ i:Fin (J-1),(Zab J x n i).val = binCount (primeBin x J (i.val+1)) n) :
    χ (Zab J x n) =
      binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) (Zaq χ) n:=by
  rw [Zcj,Zbf hn]
  apply prod_congr rfl
  intro i _
  rw [hcounts i]
theorem ZeD {J:ℕ} (χ:AddChar (BinCountState J) ℂ)
    (ν:BinCountState J → ℝ) :
    Zau ν (Zaq χ) = ∑ r,(ν r:ℂ)*χ r:=by
  simp only [Zau,Zcj]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem Zcl {R:Type*} [AddCommGroup R] (f:ℕ → R) (N:ℕ) :
    (∑ n ∈ Ioc 0 N,f n) = (∑ n ∈ range N,f n)+f N-f 0:=by
  have hs:insert 0 (Ioc 0 N) = range (N+1):=by
    ext n
    simp only [mem_insert,mem_Ioc,mem_range]
    omega
  have hh:=congrArg (fun S:Finset ℕ => ∑ n ∈ S,f n) hs
  rw [sum_insert (by simp),sum_range_succ] at hh
  apply eq_sub_iff_add_eq.mpr
  simpa only [add_comm] using hh
theorem ZeE {J:ℕ} (ζ:Fin (J-1) → ℂ)
    (hζ : ∀ i,‖ζ i‖ = 1) :
    Tendsto (fun N:ℕ => binLabel (fun i:Fin (J-1) => primeBin (N:ℝ) J (i.val+1)) ζ N/(N:ℂ))
      atTop (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (g:=fun N:ℕ => 1/(N:ℝ))
  · intro N
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (Zer _ ζ hζ N) (Nat.cast_nonneg N)
  · exact tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) 1
theorem ZeF
    {J:ℕ} (hJ:0 < J) (ν:BinCountState J → ℝ)
    (hν : ∀ A:ℝ,0 < A → ∀ r,
      Tendsto (fun x:ℝ => Zad J A x r) atTop (𝓝 (ν r)))
    (ζ:Fin (J-1) → ℂ) (hζ : ∀ i,‖ζ i‖ = 1) :
    Tendsto (fun N:ℕ => (∑ n ∈ range N,
      binLabel (fun i:Fin (J-1) => primeBin (N:ℝ) J (i.val+1)) ζ n)/(N:ℂ)) atTop
      (𝓝 (Zau ν ζ)):=by
  have hi:=(Zci hJ ν hν ζ (by norm_num:(0:ℝ) < 1)).comp tendsto_natCast_atTop_atTop
  have he:=ZeE ζ hζ
  have hres:=hi.sub he
  convert hres using 1
  · funext N
    simp only [Function.comp_apply,one_mul,Nat.floor_natCast,Complex.ofReal_natCast,Complex.ofReal_one,
      Zcl,Zep,sub_zero,add_div]
    ring
  · simp only [sub_zero,Zau]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology
theorem ZeG {ι:Type*} [Fintype ι] (E:ι → Finset ℕ) (z:ι → ℂ) (n:ℕ) :
    star (binLabel E (fun i => star (z i)) n) = binLabel E z n:=by
  by_cases hn:n = 0
  · simp [hn]
  · simp only [Zbf hn,star_prod,star_pow,star_star]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology
theorem Zcm (J:ℕ) (x:ℝ):Zab J x 0 = 0:=by
  funext i
  apply Fin.ext
  simp [Zab,binCount]
theorem Zcn (J:ℕ) (x:ℝ):Zab J x 1 = 0:=by
  funext i
  apply Fin.ext
  simp [Zab,binCount]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology
noncomputable def Zaw (J k:ℕ) (r:BinCountState J):Prop:=
  ∀ i:Fin (J-1),k ≤ i.val+1 → r i = 0
theorem Zco {J k n:ℕ} {x:ℝ} (hJ:0 < J) (hk:0 < k) :
    Zaw J k (Zab J x n) ↔
      ∀ i ∈ Ico k J,binCount (primeBin x J i) n = 0:=by
  have hzero (i:Fin (J-1)):Zab J x n i = 0 ↔
      binCount (primeBin x J (i.val+1)) n = 0:=by
    simp only [Zab,Fin.ext_iff,Fin.val_zero]
    omega
  constructor
  · intro h i hi
    have hi0:0 < i:=hk.trans_le (mem_Ico.mp hi).1
    let a:Fin (J-1):=⟨i-1,by have:=(mem_Ico.mp hi).2; omega⟩
    have ha:a.val+1 = i:=by dsimp [a]; omega
    have hh:=(hzero a).mp (h a (by rw [ha]; exact (mem_Ico.mp hi).1))
    rwa [ha] at hh
  · intro h i hi
    apply (hzero i).mpr
    exact h (i.val+1) (mem_Ico.mpr ⟨hi,by have:=i.isLt; omega⟩)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem ZeH (f:ℕ → ℂ) {C:ℝ} (_hC:0 ≤ C)
    (hf : ∀ n,‖f n‖ ≤ C):Tendsto (fun n => f n/(n:ℂ)) atTop (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (g:=fun n:ℕ => C/(n:ℝ))
  · intro n
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hf n) (Nat.cast_nonneg n)
  · exact tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) C
theorem ZeI {N:ℕ} (hN:1 ≤ N) (f:ℕ → ℂ) :
    (∑ n ∈ Icc 2 N,f n) = (∑ n ∈ range N,f n)+f N-f 0-f 1:=by
  have hset:insert 1 (Icc 2 N) = Ioc 0 N:=by
    ext n
    simp only [mem_insert,mem_Icc,mem_Ioc]
    omega
  have hh:=Zcl f N
  rw [← hset,sum_insert (by simp)] at hh
  linear_combination hh
theorem ZeJ (P:ℕ → ℕ → Prop) {L:ℂ}
    (h:Tendsto (fun N => (∑ n ∈ range N,if P N n then (1:ℂ) else 0)/(N:ℂ)) atTop (𝓝 L)) :
    Tendsto (fun N => (Zac (P N) N:ℂ)/(N:ℂ)) atTop (𝓝 L):=by
  let f:=fun N n => if P N n then (1:ℂ) else 0
  have hb (g:ℕ → ℕ):Tendsto (fun N => f N (g N)/(N:ℂ)) atTop (𝓝 0):=by
    apply ZeH _ (by norm_num:(0:ℝ) ≤ 1)
    intro N
    dsimp [f]
    split_ifs <;> norm_num
  have hh:=((h.add (hb id)).sub (hb (fun _ => 0))).sub (hb (fun _ => 1))
  simp only [add_zero,sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have he:=ZeI hN (f N)
  have hc:(Zac (P N) N:ℂ) = ∑ n ∈ Icc 2 N,f N n:=by
    simp [Zac,f]
  rw [hc,he]
  dsimp only [f,id_eq]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
noncomputable def realDensity (P:ℕ → Prop) (X:ℝ):ℝ:=
  (Zac P ⌊X⌋₊ : ℝ)/X
theorem ZeK {P:ℕ → Prop} {L:ℝ}
    (h:Tendsto (Zaz P) atTop (𝓝 L)) :
    Tendsto (realDensity P) atTop (𝓝 L):=by
  have hprod:=(h.comp (tendsto_nat_floor_atTop (α:=ℝ))).mul
    (tendsto_nat_floor_div_atTop (R:=ℝ))
  have heq:realDensity P =ᶠ[atTop]
      (fun X:ℝ => Zaz P ⌊X⌋₊ * ((⌊X⌋₊ : ℝ)/X)):=by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
    have hN:1 ≤ ⌊X⌋₊:=Nat.le_floor (by simpa using hX)
    have hN0:(⌊X⌋₊ : ℝ) ≠ 0:=by exact_mod_cast (show ⌊X⌋₊ ≠ 0 by omega)
    dsimp [realDensity,Zaz]
    field_simp
  have hlimit:Tendsto
      (fun X:ℝ => Zaz P ⌊X⌋₊ * ((⌊X⌋₊ : ℝ)/X))
      atTop (𝓝 L):=by simpa using hprod
  exact hlimit.congr' heq.symm
def JointDickmanLaw:Prop:=
  ∀ a b:ℝ,0 < a → a < 1 → 0 < b → b < 1 →
    Tendsto (realDensity (movingEvent a b)) atTop
      (𝓝 (Erdos970.NumberTheoryLean.Dickman.rho (1/a) *
        Erdos970.NumberTheoryLean.Dickman.rho (1/b)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem Zcp {δ a c:ℝ} (hδ:0 < δ) (hca:c < a) :
    ∀ᶠ x:ℝ in atTop,x^c ≤ (δ*x)^a:=by
  have ht:Tendsto (fun x:ℝ => x^(c - a)) atTop (𝓝 0):=by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hca)
  have hp:0 < δ^a:=Real.rpow_pos_of_pos hδ _
  filter_upwards [ht.eventually (gt_mem_nhds hp),eventually_gt_atTop (0:ℝ)]
    with x hx hxpos
  rw [Real.rpow_sub hxpos] at hx
  have hx':=(div_lt_iff₀ (Real.rpow_pos_of_pos hxpos a)).mp hx
  rw [Real.mul_rpow hδ.le hxpos.le]
  exact hx'.le
theorem ZeL {a b c d:ℝ} (ha:0 ≤ a) (hb:0 ≤ b)
    (hac:a ≤ c) (hbd:b ≤ d) {N n:ℕ}
    (hn:n ∈ Finset.Icc 2 N) :
    movingEvent a b n → Zas c d N n:=by
  have hnN:(n:ℝ) ≤ N:=by exact_mod_cast (Finset.mem_Icc.mp hn).2
  have hn0:(0:ℝ) ≤ n:=Nat.cast_nonneg _
  have hN1:(1:ℝ) ≤ N:=by
    exact_mod_cast (show 1 ≤ N by have:=(Finset.mem_Icc.mp hn); omega)
  rintro ⟨h₁,h₂⟩
  constructor
  · exact h₁.trans ((Real.rpow_le_rpow hn0 hnN ha).trans
      (Real.rpow_le_rpow_of_exponent_le hN1 hac))
  · exact h₂.trans ((Real.rpow_le_rpow hn0 hnN hb).trans
      (Real.rpow_le_rpow_of_exponent_le hN1 hbd))
theorem ZeM {δ a b c d:ℝ}
    (hδ:0 < δ) (ha:0 ≤ a) (hb:0 ≤ b) (hca:c < a) (hdb:d < b) :
    ∀ᶠ N:ℕ in atTop,∀ n:ℕ,δ*(N:ℝ) ≤ n →
      Zas c d N n → movingEvent a b n:=by
  have hc:=(tendsto_natCast_atTop_atTop :
      Tendsto (fun N:ℕ => (N:ℝ)) atTop atTop).eventually
    (Zcp hδ hca)
  have hd:=(tendsto_natCast_atTop_atTop :
      Tendsto (fun N:ℕ => (N:ℝ)) atTop atTop).eventually
    (Zcp hδ hdb)
  filter_upwards [hc,hd] with N hN₁ hN₂ n hn hf
  constructor
  · exact hf.1.trans (hN₁.trans (Real.rpow_le_rpow
      (mul_nonneg hδ.le (Nat.cast_nonneg N)) hn ha))
  · exact hf.2.trans (hN₂.trans (Real.rpow_le_rpow
      (mul_nonneg hδ.le (Nat.cast_nonneg N)) hn hb))
private theorem ZeN {P Q B:ℕ → Prop} {N:ℕ}
    (h : ∀ n ∈ Finset.Icc 2 N,P n → Q n ∨ B n) :
    Zac P N ≤ Zac Q N+Zac B N:=by
  classical
  unfold Zac
  calc
    _ ≤ (((Finset.Icc 2 N).filter Q) ∪ ((Finset.Icc 2 N).filter B)).card:=by
      apply Finset.card_le_card
      intro n hn
      obtain ⟨hnmem,hnP⟩:=Finset.mem_filter.mp hn
      rcases h n hnmem hnP with hnQ | hnB
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnmem,hnQ⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnmem,hnB⟩)
    _ ≤ _:=Finset.card_union_le _ _
theorem ZeO (δ:ℝ) (N:ℕ) :
    Zac (fun n => (n:ℝ) < δ*N) N ≤ ⌊δ*N⌋₊:=by
  classical
  unfold Zac
  have hsubset:(Finset.Icc 2 N).filter (fun n:ℕ => (n:ℝ) < δ*N) ⊆
      Finset.Icc 1 ⌊δ*N⌋₊:=by
    intro n hn
    obtain ⟨hnmem,hnlt⟩:=Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨by have:=(Finset.mem_Icc.mp hnmem).1; omega,
      Nat.le_floor hnlt.le⟩
  simpa using Finset.card_le_card hsubset
theorem ZeP {δ a b c d:ℝ}
    (hδ:0 < δ) (ha:0 ≤ a) (hb:0 ≤ b) (hca:c < a) (hdb:d < b) :
    ∀ᶠ N:ℕ in atTop,
      Zac (Zas c d N) N ≤
        Zac (movingEvent a b) N + ⌊δ*(N:ℝ)⌋₊:=by
  filter_upwards [ZeM hδ ha hb hca hdb]
    with N hN
  apply le_trans (ZeN (B:=fun n => (n:ℝ) < δ*N) ?_)
    (Nat.add_le_add_left (ZeO δ N) _)
  intro n _ hn
  by_cases hsmall:(n:ℝ) < δ*N
  · exact Or.inr hsmall
  · exact Or.inl (hN n (le_of_not_gt hsmall) hn)
theorem ZeQ {a b c d:ℝ} (ha:0 ≤ a) (hb:0 ≤ b)
    (hac:a ≤ c) (hbd:b ≤ d) (N:ℕ) :
    Zac (movingEvent a b) N ≤ Zac (Zas c d N) N:=
  Zem fun _ hn => ZeL ha hb hac hbd hn
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
noncomputable def fixedDensity (a b:ℝ) (N:ℕ):ℝ:=
  (Zac (Zas a b N) N:ℝ)/N
def RationalFixedScaleLaw:Prop:=
  ∀ c d:ℚ,0 < c → c < 1 → 0 < d → d < 1 →
    Tendsto (fixedDensity c d) atTop (𝓝 (dickmanCDF c*dickmanCDF d))
private theorem ZeR
    {f:ℕ → ℝ} {g h:ℕ → ℕ → ℝ} {l u:ℕ → ℝ} {L:ℝ}
    (hgl : ∀ k,Tendsto (g k) atTop (𝓝 (l k)))
    (hhu : ∀ k,Tendsto (h k) atTop (𝓝 (u k)))
    (hl:Tendsto l atTop (𝓝 L)) (hu:Tendsto u atTop (𝓝 L))
    (hgf : ∀ k,∀ᶠ n in atTop,g k n ≤ f n)
    (hfh : ∀ k,∀ᶠ n in atTop,f n ≤ h k n) :
    Tendsto f atTop (𝓝 L):=by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨k,hk⟩:=(hl.eventually (Ioi_mem_nhds ha)).exists
    filter_upwards [hgf k,(hgl k).eventually (Ioi_mem_nhds hk)] with n hn hn'
    exact hn'.trans_le hn
  · intro b hb
    obtain ⟨k,hk⟩:=(hu.eventually (Iio_mem_nhds hb)).exists
    filter_upwards [hfh k,(hhu k).eventually (Iio_mem_nhds hk)] with n hn hn'
    exact hn.trans_lt hn'
private theorem ZeS {δ a b c d:ℝ}
    (hδ:0 < δ) (ha:0 ≤ a) (hb:0 ≤ b) (hca:c < a) (hdb:d < b) :
    ∀ᶠ N:ℕ in atTop,
      fixedDensity c d N - δ ≤ Zaz (movingEvent a b) N:=by
  filter_upwards [ZeP hδ ha hb hca hdb,
    eventually_ge_atTop 1] with N hN hNpos
  have hpos:(0:ℝ) < N:=by exact_mod_cast (show 0 < N by omega)
  have hfloor:(⌊δ*(N:ℝ)⌋₊ : ℝ) ≤ δ*N:=
    Nat.floor_le (mul_nonneg hδ.le hpos.le)
  have hcount:(Zac (Zas c d N) N:ℝ) ≤
      Zac (movingEvent a b) N+(⌊δ*(N:ℝ)⌋₊ : ℝ):=by
    exact_mod_cast hN
  have hdiv:=(div_le_div_iff_of_pos_right hpos).mpr hcount
  have hfdiv:(⌊δ*(N:ℝ)⌋₊ : ℝ)/N ≤ δ:=
    (div_le_iff₀ hpos).mpr hfloor
  unfold fixedDensity Zaz
  rw [add_div] at hdiv
  linarith
private theorem ZeT {a b c d:ℝ}
    (ha:0 ≤ a) (hb:0 ≤ b) (hac:a ≤ c) (hbd:b ≤ d) (N:ℕ) :
    Zaz (movingEvent a b) N ≤ fixedDensity c d N:=by
  unfold Zaz fixedDensity
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast ZeQ ha hb hac hbd N) (Nat.cast_nonneg _)
theorem ZeU (hfixed:RationalFixedScaleLaw) :
    JointDickmanLaw:=by
  intro a b ha ha1 hb hb1
  obtain ⟨cl,_,hcl,hcllim⟩:=Rat.denseRange_cast.exists_seq_strictMono_tendsto_of_lt
    Rat.cast_strictMono.monotone ha
  obtain ⟨dl,_,hdl,hdllim⟩:=Rat.denseRange_cast.exists_seq_strictMono_tendsto_of_lt
    Rat.cast_strictMono.monotone hb
  obtain ⟨cu,_,hcu,hculim⟩:=Rat.denseRange_cast.exists_seq_strictAnti_tendsto_of_lt
    Rat.cast_strictMono.monotone ha1
  obtain ⟨du,_,hdu,hdulim⟩:=Rat.denseRange_cast.exists_seq_strictAnti_tendsto_of_lt
    Rat.cast_strictMono.monotone hb1
  let δ:ℕ → ℝ:=fun k => 1/((k:ℝ)+1)
  have hδ:Tendsto δ atTop (𝓝 0):=by
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hgl : ∀ k,Tendsto (fun N => fixedDensity (cl k) (dl k) N - δ k)
      atTop (𝓝 (dickmanCDF (cl k)*dickmanCDF (dl k) - δ k)):=by
    intro k
    apply Filter.Tendsto.sub _ tendsto_const_nhds
    apply hfixed
    · exact_mod_cast (hcl k).1
    · exact_mod_cast ((hcl k).2.trans ha1)
    · exact_mod_cast (hdl k).1
    · exact_mod_cast ((hdl k).2.trans hb1)
  have hhu : ∀ k,Tendsto (fixedDensity (cu k) (du k)) atTop
      (𝓝 (dickmanCDF (cu k)*dickmanCDF (du k))):=by
    intro k
    apply hfixed
    · exact_mod_cast (ha.trans (hcu k).1)
    · exact_mod_cast (hcu k).2
    · exact_mod_cast (hb.trans (hdu k).1)
    · exact_mod_cast (hdu k).2
  have hl:=((ZaS.tendsto a).comp hcllim).mul
    ((ZaS.tendsto b).comp hdllim)
  have hu:=((ZaS.tendsto a).comp hculim).mul
    ((ZaS.tendsto b).comp hdulim)
  have hnat:Tendsto (Zaz (movingEvent a b)) atTop
      (𝓝 (dickmanCDF a*dickmanCDF b)):=by
    apply ZeR hgl hhu (by simpa using hl.sub hδ) hu
    · intro k
      exact ZeS (by positivity) ha.le hb.le (hcl k).2 (hdl k).2
    · intro k
      exact Filter.Eventually.of_forall
        (ZeT ha.le hb.le (hcu k).1.le (hdu k).1.le)
  have hreal:=ZeK hnat
  simpa [dickmanCDF,not_le.mpr ha,not_le.mpr hb] using hreal
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology
theorem ZeV {J k l N n:ℕ}
    (hJ:0 < J) (hk:0 < k) (hkj:k < J) (hl:0 < l) (hlj:l < J)
    (hN:1 ≤ N) (hn:n < N) :
    (Zaw J k (Zab J (N:ℝ) n) ∧
      Zaw J l (Zab J (N:ℝ) (n+1))) ↔
      Zas ((k:ℝ)/J) ((l:ℝ)/J) N n:=by
  have hx:(1:ℝ) ≤ N:=by exact_mod_cast hN
  by_cases hn0:n = 0
  · subst n
    simp only [Nat.zero_add,Zcm,Zcn,Zaw,Pi.zero_apply,
      implies_true,true_and]
    simp [Zas,OMA.S_erdos_928.P,Real.rpow_nonneg]
  · have hn1:1 ≤ n:=by omega
    have hnN:(n:ℝ) ≤ N:=by exact_mod_cast hn.le
    have hsN:(n+1:ℕ) ≤ N:=by omega
    rw [Zco hJ hk,Zco hJ hl]
    exact and_congr
      (Zcg hx hJ hkj.le hn1 hnN).symm
      (Zcg hx hJ hlj.le (by omega) (by exact_mod_cast hsN)).symm
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem Zcq {c:ℚ} (hc:0 < c) (hc1:c < 1) :
    0 < c.num.toNat ∧ c.num.toNat < c.den ∧
      (c:ℝ) = (c.num.toNat:ℝ)/(c.den:ℝ):=by
  have hp:0 < c.num:=Rat.num_pos.mpr hc
  have hn:(c.num.toNat:ℝ) = (c.num:ℝ):=by
    exact_mod_cast Int.toNat_of_nonneg hp.le
  have he:(c:ℝ) = (c.num.toNat:ℝ)/(c.den:ℝ):=by rw [Rat.cast_def,hn]
  have hd:(0:ℝ) < c.den:=by exact_mod_cast c.den_pos
  have hlt:(c.num.toNat:ℝ) < c.den:=by
    apply (div_lt_one hd).mp
    rw [← he]
    exact_mod_cast hc1
  exact ⟨by omega,by exact_mod_cast hlt,he⟩
theorem ZeW {c d:ℚ}
    (hc:0 < c) (hc1:c < 1) (hd:0 < d) (hd1:d < 1) :
    ∃ J k l:ℕ,2 ≤ J ∧ 0 < k ∧ k < J ∧ 0 < l ∧ l < J ∧
      (c:ℝ) = (k:ℝ)/J ∧ (d:ℝ) = (l:ℝ)/J:=by
  obtain ⟨hcpos,hclt,hce⟩:=Zcq hc hc1
  obtain ⟨hdpos,hdlt,hde⟩:=Zcq hd hd1
  refine ⟨c.den*d.den,c.num.toNat*d.den,d.num.toNat*c.den,?_,
    Nat.mul_pos hcpos d.den_pos,Nat.mul_lt_mul_of_pos_right hclt d.den_pos,
    Nat.mul_pos hdpos c.den_pos,?_,?_,?_⟩
  · have hcd:2 ≤ c.den:=by omega
    have hdd:1 ≤ d.den:=d.den_pos
    nlinarith
  · simpa only [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hdlt c.den_pos
  · rw [hce]
    push_cast
    have hdn:(d.den:ℝ) ≠ 0:=by exact_mod_cast d.den_ne_zero
    field_simp
  · rw [hde]
    push_cast
    have hcn:(c.den:ℝ) ≠ 0:=by exact_mod_cast c.den_ne_zero
    have hdn:(d.den:ℝ) ≠ 0:=by exact_mod_cast d.den_ne_zero
    field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem Zcr {x:ℝ} (hx:1 ≤ x) {J k l:ℕ}
    (hJ:0 < J) (hkl:k < l):Disjoint (primeBin x J k) (primeBin x J l):=by
  apply disjoint_left.mpr
  intro p hp hq
  have hp':=(Zat (zero_le_one.trans hx) J k p).mp hp
  have hq':=(Zat (zero_le_one.trans hx) J l p).mp hq
  have hJr:(0:ℝ) < J:=by exact_mod_cast hJ
  have he:((k:ℝ)+1)/J ≤ (l:ℝ)/J:=by
    apply div_le_div_of_nonneg_right _ hJr.le
    exact_mod_cast (Nat.succ_le_iff.mpr hkl)
  have hb:=Real.rpow_le_rpow_of_exponent_le hx he
  exact (not_lt_of_ge (hp'.2.2.trans hb)) hq'.2.1
theorem Zcs {x:ℝ} (hx:1 ≤ x) {J:ℕ} (hJ:2 ≤ J)
    {p:ℕ} (hp:p ∈ largePrimeSet x (x^((1:ℝ)/J))) :
    ∃! i:Fin (J-1),p ∈ primeBin x J (i.val+1):=by
  obtain ⟨hp,hlo⟩:=mem_filter.mp hp
  obtain ⟨hpx,hprime⟩:=Nat.mem_primesLE.mp hp
  have hpx' : (p:ℝ) ≤ x:=(Nat.le_floor_iff (zero_le_one.trans hx)).mp hpx
  obtain ⟨k,hk,hpk⟩:=Zcf (zero_le_one.trans hx) (by omega:0 < J)
    (by omega:1 ≤ J) hprime (by simpa only [Nat.cast_one] using hlo) hpx'
  have hkl:=mem_Ico.mp hk
  let i:Fin (J-1):=⟨k-1,by omega⟩
  have hik:i.val+1 = k:=by dsimp [i]; omega
  refine ⟨i,by simpa only [hik] using hpk,?_⟩
  intro j hj
  by_contra hji
  have hv:j.val ≠ i.val:=fun he => hji (Fin.ext he)
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · exact (disjoint_left.mp (Zcr hx (by omega:0 < J) (by omega:j.val+1 < k))) hj hpk
  · exact (disjoint_left.mp (Zcr hx (by omega:0 < J) (by omega:k < j.val+1))) hpk hj
noncomputable def Zaf (J:ℕ) (z:Fin (J-1) → ℝ) (x:ℝ) (p:ℕ):ℝ:=by
  classical
  exact ∏ i,if p ∈ primeBin x J (i.val+1) then z i else 1
theorem ZeX (J:ℕ) (z:Fin (J-1) → ℝ)
    (hz : ∀ i,z i ∈ Set.Icc (0:ℝ) 1) (x:ℝ) (p:ℕ) :
    Zaf J z x p ∈ Set.Icc (0:ℝ) 1:=by
  classical
  unfold Zaf
  constructor
  · apply prod_nonneg
    intro i hi
    split_ifs
    · exact (hz i).1
    · exact zero_le_one
  · apply prod_le_one
    · intro i hi
      split_ifs
      · exact (hz i).1
      · exact zero_le_one
    · intro i hi
      split_ifs
      · exact (hz i).2
      · exact le_rfl
theorem ZeY {x:ℝ} (hx:1 ≤ x) {J:ℕ} (hJ:2 ≤ J)
    (z:Fin (J-1) → ℝ) {p:ℕ} (hp:p ∈ largePrimeSet x (x^((1:ℝ)/J))) :
    Zaf J z x p - 1 =
      ∑ i:Fin (J-1),if p ∈ primeBin x J (i.val+1) then z i-1 else 0:=by
  classical
  obtain ⟨i,hi,huniq⟩:=Zcs hx hJ hp
  have hnot (j:Fin (J-1)) (hji:j ≠ i):p ∉ primeBin x J (j.val+1):=
    fun hj => hji (huniq j hj)
  have hpw:Zaf J z x p = z i:=by
    unfold Zaf
    rw [prod_eq_single i]
    · simp [hi]
    · intro j hj hji
      simp [hnot j hji]
    · simp
  rw [hpw,sum_eq_single i]
  · simp [hi]
  · intro j hj hji
    simp [hnot j hji]
  · simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal
noncomputable def Zbi (J h:ℕ) (A x:ℝ)
    (r:Fin h → Fin (J-1)):ℝ:=by
  classical
  exact ∑ v ∈ Zay (largePrimeSet x (x^((1:ℝ)/J))) h,
    if (∀ i,v i ∈ primeBin x J ((r i).val+1)) ∧ (∏ i,v i) ≤ ⌊A*x⌋₊
      then ∏ i,1/(v i:ℝ) else 0
noncomputable def Zbr (J h:ℕ) (r:Fin h → Fin (J-1)):ℝ:=
  (FiniteMeasure.pi (fun _:Fin h => Zaa ((1:ℝ)/J)))
    (Zap h (fun i => ((r i).val+1:ℝ)/J)
      (fun i => ((r i).val+2:ℝ)/J) 1)
theorem ZeZ {J:ℕ} (hJ:2 ≤ J) {A:ℝ} (hA:0 < A)
    (n:ℕ) (r:Fin (n+1) → Fin (J-1)) :
    Tendsto (fun x => Zbi J (n+1) A x r) atTop (𝓝 (Zbr J (n+1) r)):=by
  have hJ0:(0:ℝ) < J:=by exact_mod_cast (show 0 < J by omega)
  have hc:0 < (1:ℝ)/J:=div_pos zero_lt_one hJ0
  have hc1:(1:ℝ)/J < 1:=(div_lt_one hJ0).mpr (by exact_mod_cast (show 1 < J by omega))
  have ht:=Zcc hc hc1 hA n
    (fun i => ((r i).val+1:ℝ)/J) (fun i => ((r i).val+2:ℝ)/J)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  unfold Zbi
  apply sum_congr rfl
  intro v hv
  have hp (i:Fin (n+1)):(v i).Prime:=
    (Nat.mem_primesLE.mp (mem_filter.mp ((ZaC.mp hv).1 i)).1).2
  have he:(∀ i,v i ∈ primeBin x J ((r i).val+1)) ↔
      ∀ i,x^(((r i).val+1:ℝ)/J) < v i ∧ (v i:ℝ) ≤ x^(((r i).val+2:ℝ)/J):=by
    apply forall_congr'
    intro i
    have hu:((r i).val:ℝ)+1+1 = ((r i).val:ℝ)+2:=by ring
    simpa only [hp i,true_and,Nat.cast_add,Nat.cast_one,hu] using
      (Zat (zero_le_one.trans hx) J ((r i).val+1) (v i))
  have hf:(∏ i,v i) ≤ ⌊A*x⌋₊ ↔ (∏ i,(v i:ℝ)) ≤ A*x:=by
    rw [Nat.le_floor_iff (mul_nonneg hA.le (zero_le_one.trans hx))]
    norm_cast
  simp only [← he,← hf]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology
open Classical in
theorem Zfa {x:ℝ} (hx:1 ≤ x) {J:ℕ} (hJ:2 ≤ J)
    (z:Fin (J-1) → ℝ) {h:ℕ} (v:Fin h → ℕ)
    (hv : ∀ i,v i ∈ largePrimeSet x (x^((1:ℝ)/J))) :
    (∏ i,(Zaf J z x (v i)-1)) =
      ∑ r:Fin h → Fin (J-1),
        if ∀ i,v i ∈ primeBin x J ((r i).val+1) then ∏ i,(z (r i)-1) else 0:=by
  calc
    _ = ∏ i:Fin h,∑ j:Fin (J-1),
        if v i ∈ primeBin x J (j.val+1) then z j-1 else 0:=by
      exact prod_congr rfl (fun i _ => ZeY hx hJ z (hv i))
    _ = ∑ r:Fin h → Fin (J-1),
        ∏ i,if v i ∈ primeBin x J ((r i).val+1) then z (r i)-1 else 0:=
      Fintype.prod_sum _
    _ = _:=by
      apply sum_congr rfl
      intro r hr
      rw [Fintype.prod_ite_zero]
      split_ifs <;> rfl
theorem Zfb {x A:ℝ} (hx:1 ≤ x) {J:ℕ} (hJ:2 ≤ J)
    (z:Fin (J-1) → ℝ) (h:ℕ) :
    Zaj (largePrimeSet x (x^((1:ℝ)/J))) (Zaf J z x) ⌊A*x⌋₊ h =
      ∑ r:Fin h → Fin (J-1),(∏ i,(z (r i)-1))*Zbi J h A x r:=by
  classical
  rw [ZbY]
  calc
    _ = ∑ v ∈ Zay (largePrimeSet x (x^((1:ℝ)/J))) h,
        ∑ r:Fin h → Fin (J-1),(∏ i,(z (r i)-1)) *
          (if (∀ i,v i ∈ primeBin x J ((r i).val+1)) ∧ (∏ i,v i) ≤ ⌊A*x⌋₊
            then ∏ i,1/(v i:ℝ) else 0):=by
      apply sum_congr rfl
      intro v hv
      rw [Zfa hx hJ z v (ZaC.mp hv).1]
      have hd:((∏ i,v i:ℕ):ℝ) = ∏ i,(v i:ℝ):=by norm_cast
      rw [hd]
      by_cases hprod:(∏ i,v i) ≤ ⌊A*x⌋₊
      · simp only [hprod,ite_true,and_true,sum_div]
        apply sum_congr rfl
        intro r hr
        by_cases hb : ∀ i,v i ∈ primeBin x J ((r i).val+1)
        · simp [hb,prod_inv_distrib,div_eq_mul_inv]
        · simp [hb]
      · simp [hprod]
    _ = _:=by
      rw [sum_comm]
      apply sum_congr rfl
      intro r hr
      rw [Zbi,mul_sum]
theorem Zfc {J:ℕ} (hJ:2 ≤ J)
    (z:Fin (J-1) → ℝ) {A:ℝ} (hA:0 < A) (n:ℕ) :
    Tendsto (fun x => Zaj (largePrimeSet x (x^((1:ℝ)/J)))
      (Zaf J z x) ⌊A*x⌋₊ (n+1)) atTop
      (𝓝 (∑ r:Fin (n+1) → Fin (J-1),(∏ i,(z (r i)-1))*Zbr J (n+1) r)):=by
  have ht:=tendsto_finsetSum univ (fun r _ =>
    (ZeZ hJ hA n r).const_mul (∏ i,(z (r i)-1)))
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  exact (Zfb hx hJ z (n+1)).symm
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem Zfd (h:ℕ) {A c:ℝ}
    (hA:0 < A) (hc:0 < c) (hc1:c ≤ 1) :
    Tendsto (fun x:ℝ =>
      (Zao (largePrimeSet x (x^c)) (h+1) (A*x):ℝ)/(A*x))
      atTop (𝓝 0):=by
  obtain ⟨C,hC,hcount⟩:=ZbW
  have hrecip:=Zbm Zba hc hc1
  have hreciple:=hrecip.eventually (eventually_lt_nhds (show -Real.log c < -Real.log c+1 by linarith))
  have hlog:Tendsto (fun x:ℝ => Real.log (x^c)) atTop atTop:=
    Real.tendsto_log_atTop.comp (tendsto_rpow_atTop hc)
  have hlim:Tendsto (fun x:ℝ => C*(-Real.log c+1)^h/Real.log (x^c))
      atTop (𝓝 0):=tendsto_const_nhds.div_atTop hlog
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg hA.le hx.le)
  · filter_upwards [hreciple,(tendsto_rpow_atTop hc).eventually (eventually_ge_atTop (2:ℝ)),
      eventually_gt_atTop (0:ℝ)] with x hrecipx hroot hx
    have hsum:0 ≤ ∑ p ∈ largePrimeSet x (x^c),1/(p:ℝ):=
      sum_nonneg (fun _ _ => by positivity)
    have hb:=ZbN (P:=largePrimeSet x (x^c)) (y:=x^c) (N:=A*x) h
      (fun p hp => ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩)
      hC (by linarith:1 < x^c) (mul_nonneg hA.le hx.le)
      (fun t ht => hcount t (hroot.trans ht))
    have hpow:=pow_le_pow_left₀ hsum hrecipx.le h
    have hlogpos:0 < Real.log (x^c):=Real.log_pos (by linarith)
    have hprod:=hb.trans (mul_le_mul_of_nonneg_left hpow
      (by positivity:0 ≤ C*(A*x)/Real.log (x^c)))
    calc
      _ ≤ ((C*(A*x)/Real.log (x^c))*(-Real.log c+1)^h)/(A*x):=
        div_le_div_of_nonneg_right hprod (mul_nonneg hA.le hx.le)
      _ = _:=by field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def ZaJ (Q:Finset ℕ) (N:ℕ):Finset ℕ:=by
  classical
  exact (Ioc 0 N).filter (fun n => ∃ p ∈ Q,p^2 ∣ n)
theorem Zfe (Q:Finset ℕ) (N:ℕ) :
    (ZaJ Q N).card ≤ ∑ p ∈ Q,N/p^2:=by
  classical
  have heq:ZaJ Q N =
      Q.biUnion (fun p => (Ioc 0 N).filter (fun n => p^2 ∣ n)):=by
    ext n
    simp only [ZaJ,mem_filter,mem_biUnion]
    aesop
  rw [heq]
  calc
    _ ≤ ∑ p ∈ Q,((Ioc 0 N).filter (fun n => p^2 ∣ n)).card:=card_biUnion_le
    _ = _:=by simp only [Nat.Ioc_filter_dvd_card_eq_div]
theorem Zff (Q:Finset ℕ) (N:ℕ)
    {K:ℕ} (hK:K ≠ 0) (hQ : ∀ p ∈ Q,K < p) :
    ((ZaJ Q N).card:ℝ) ≤ (N:ℝ)/K:=by
  have hcard:((ZaJ Q N).card:ℝ) ≤
      ∑ p ∈ Q,((N/p^2:ℕ):ℝ):=by
    exact_mod_cast Zfe Q N
  calc
    _ ≤ ∑ p ∈ Q,((N/p^2:ℕ):ℝ):=hcard
    _ ≤ ∑ p ∈ Q,(N:ℝ)/(p:ℝ)^2:=by
      apply sum_le_sum
      intro p _
      exact_mod_cast (Nat.cast_div_le (m:=N) (n:=p^2) :
        ((N/p^2:ℕ):ℝ) ≤ (N:ℝ)/(p^2:ℕ))
    _ = (N:ℝ) * ∑ p ∈ Q,1/(p:ℝ)^2:=by rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ ≤ (N:ℝ)*(1/K):=
      mul_le_mul_of_nonneg_left (Zen Q hK hQ) (Nat.cast_nonneg N)
    _ = _:=by ring
noncomputable def ZaA (E:Finset ℕ) (n:ℕ):ℕ:=by
  classical
  exact (E.filter (fun p => p ∣ n)).card
theorem Zfg (E:Finset ℕ)
    (hE : ∀ p ∈ E,p.Prime) {n:ℕ} (hn:n ≠ 0)
    (hsq : ∀ p ∈ E,¬p^2 ∣ n):binCount E n = ZaA E n:=by
  classical
  simp only [binCount,ZaA,card_eq_sum_ones,sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hd:p ∣ n
  · rw [if_pos hd]
    have hlo:=(hE p hp).factorization_pos_of_dvd hn hd
    have hhi : ¬2 ≤ n.factorization p:=by
      intro h
      exact hsq p hp (((hE p hp).pow_dvd_iff_le_factorization hn).mpr h)
    omega
  · rw [if_neg hd]
    exact Nat.factorization_eq_zero_of_not_dvd hd
noncomputable def Zak (J:ℕ) (x:ℝ):Finset ℕ:=by
  classical
  exact (Ioc ⌊x^((1:ℝ)/J)⌋₊ ⌊x⌋₊).filter Nat.Prime
theorem Zfh {J:ℕ} (hJ:0 < J)
    {A:ℝ} (hA:0 < A) :
    Tendsto (fun x:ℝ =>
      ((ZaJ (Zak J x) ⌊A*x⌋₊).card:ℝ)/(A*x))
      atTop (𝓝 0):=by
  have hpow:Tendsto (fun x:ℝ => x^((1:ℝ)/J)) atTop atTop:=
    tendsto_rpow_atTop (by positivity)
  have hK:=tendsto_nat_floor_atTop.comp hpow
  have hKr:Tendsto (fun x:ℝ => (⌊x^((1:ℝ)/J)⌋₊ : ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp hK
  have hlim:Tendsto (fun x:ℝ => 1/(⌊x^((1:ℝ)/J)⌋₊ : ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop hKr
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg hA.le (by linarith))
  filter_upwards [hK.eventually (eventually_ge_atTop 1),eventually_ge_atTop (1:ℝ)] with x hKx hx
  change 1 ≤ ⌊x^((1:ℝ)/J)⌋₊ at hKx
  have hxA:0 < A*x:=mul_pos hA (by linarith)
  have hbound:=Zff (Zak J x) ⌊A*x⌋₊
    (by omega : ⌊x^((1:ℝ)/J)⌋₊ ≠ 0)
    (fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1)
  calc
    _ ≤ ((⌊A*x⌋₊ : ℝ)/(⌊x^((1:ℝ)/J)⌋₊ : ℝ))/(A*x):=
      div_le_div_of_nonneg_right hbound hxA.le
    _ ≤ ((A*x)/(⌊x^((1:ℝ)/J)⌋₊ : ℝ))/(A*x):=by
      gcongr
      exact Nat.floor_le hxA.le
    _ = _:=by field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem Zbs (J:ℕ) (hJ:0 < J) (A:ℝ) :
    ∀ᶠ x:ℝ in atTop,∀ D ∈ Zah (Zak J x) ⌊A*x⌋₊,
      D.card ≤ J:=by
  have hJr:(0:ℝ) < J:=by exact_mod_cast hJ
  have hroot:=(tendsto_rpow_atTop (div_pos zero_lt_one hJr)).eventually
    (eventually_gt_atTop A)
  filter_upwards [hroot,eventually_gt_atTop (1:ℝ)] with x hxA hx D hD
  obtain ⟨hDP,hDN⟩:=mem_filter.mp hD
  have hDP:=mem_powerset.mp hDP
  let q:ℝ:=x^((1:ℝ)/J)
  have hq:1 ≤ q:=Real.one_le_rpow hx.le (by positivity)
  have hpow:q^D.card ≤ (∏ p ∈ D,p:ℕ):=by
    rw [← prod_const]
    push_cast
    apply prod_le_prod (fun _ _ => by positivity)
    intro p hp
    have hl:=(mem_Ioc.mp (mem_filter.mp (hDP hp)).1).1
    exact (Nat.lt_of_floor_lt hl).le
  have hN:((∏ p ∈ D,p:ℕ):ℝ) ≤ A*x:=by
    have hn:0 < ⌊A*x⌋₊:=by
      have hp:0 < ∏ p ∈ D,p:=prod_pos (fun p hp =>
        (mem_filter.mp (hDP hp)).2.pos)
      omega
    exact (by exact_mod_cast hDN:((∏ p ∈ D,p:ℕ):ℝ) ≤ (⌊A*x⌋₊ : ℝ)).trans
      (Nat.floor_le (zero_le_one.trans (Nat.floor_pos.mp hn)))
  have hqJ:q^J = x:=by
    simpa only [q,one_div] using Real.rpow_inv_natCast_pow (by linarith:0 ≤ x) (by omega:J ≠ 0)
  by_contra hcard
  have hmon:=pow_le_pow_right₀ hq (show J+1 ≤ D.card by omega)
  have hbig:A*x < q^(J+1):=by
    rw [pow_succ,hqJ]
    dsimp [q] at hxA ⊢
    nlinarith
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem Zbj (J:ℕ) {x:ℝ} (hx:0 ≤ x) :
    Zak J x = largePrimeSet x (x^((1:ℝ)/J)):=by
  ext p
  simp only [Zak,largePrimeSet,mem_filter,mem_Ioc,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hl,hu⟩,hp⟩
    exact ⟨⟨hu,hp⟩,Nat.lt_of_floor_lt hl⟩
  · rintro ⟨⟨hu,hp⟩,hl⟩
    exact ⟨⟨(Nat.floor_lt (Real.rpow_nonneg hx _)).mpr hl,hu⟩,hp⟩
theorem Zfi (P:Finset ℕ) (h:ℕ) {M N:ℝ} (hMN:M ≤ N) :
    Zao P h M ≤ Zao P h N:=by
  classical
  apply card_le_card
  intro f hf
  exact mem_filter.mpr ⟨(mem_filter.mp hf).1,((mem_filter.mp hf).2).trans hMN⟩
theorem Zfj (h:ℕ) {J:ℕ}
    (hJ:0 < J) {A:ℝ} (hA:0 < A) :
    Tendsto (fun x:ℝ =>
      (Zao (Zak J x) h (⌊A*x⌋₊ : ℝ):ℝ)/(A*x))
      atTop (𝓝 0):=by
  cases h with
  | zero =>
    have hlim:Tendsto (fun x:ℝ => 1/(A*x)) atTop (𝓝 0):=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hA)
    apply squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg hA.le hx.le)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      apply div_le_div_of_nonneg_right _ (mul_nonneg hA.le hx.le)
      exact_mod_cast ZdK (Zak J x) (⌊A*x⌋₊ : ℝ)
  | succ h =>
    have hc:0 < (1:ℝ)/J:=by positivity
    have hc1:(1:ℝ)/J ≤ 1:=(div_le_one (by positivity)).mpr (by exact_mod_cast hJ)
    have hlim:=Zfd h hA hc hc1
    apply squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg hA.le hx.le)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      rw [Zbj J hx.le]
      apply div_le_div_of_nonneg_right _ (mul_nonneg hA.le hx.le)
      exact_mod_cast Zfi (largePrimeSet x (x^((1:ℝ)/J))) (h+1)
        (Nat.floor_le (mul_nonneg hA.le hx.le))
theorem Zfk {J:ℕ} (hJ:0 < J)
    {A:ℝ} (hA:0 < A) :
    Tendsto (fun x:ℝ =>
      ((Zah (Zak J x) ⌊A*x⌋₊).card:ℝ)/(A*x))
      atTop (𝓝 0):=by
  have hlim:=tendsto_finsetSum (range (J+1)) (fun h _ =>
    Zfj h hJ hA)
  simp only [sum_const_zero] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg hA.le hx.le)
  · filter_upwards [Zbs J hJ A,
      eventually_gt_atTop (0:ℝ)] with x hx hx0
    have hb:((Zah (Zak J x) ⌊A*x⌋₊).card:ℝ) ≤
        ∑ h ∈ range (J+1),(Zao (Zak J x) h (⌊A*x⌋₊ : ℝ):ℝ):=by
      exact_mod_cast ZdG (Zak J x) ⌊A*x⌋₊ J hx
    simpa only [sum_div] using div_le_div_of_nonneg_right hb (mul_nonneg hA.le hx0.le)
theorem Zfl {J:ℕ} (hJ:0 < J)
    {A:ℝ} (hA:0 < A) (z:ℝ → ℕ → ℝ)
    (hz : ∀ x p,0 ≤ z x p ∧ z x p ≤ 1) :
    Tendsto (fun x:ℝ =>
      (ZaG (Zak J x) (z x) ⌊A*x⌋₊ -
        ZaH (Zak J x) (z x) ⌊A*x⌋₊) *
          (⌊A*x⌋₊ : ℝ)/(A*x)) atTop (𝓝 0):=by
  have hN:=tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hA)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (Zfk hJ hA)
  filter_upwards [hN.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0:ℝ)] with x hNx hx
  change 1 ≤ ⌊A*x⌋₊ at hNx
  have hn:0 < ⌊A*x⌋₊:=hNx
  have hnr:(0:ℝ) < ⌊A*x⌋₊:=by exact_mod_cast hn
  have hAx:0 < A*x:=mul_pos hA hx
  have hb:=ZdE (Zak J x)
    (fun p hp => (mem_filter.mp hp).2) (z x) hn (by norm_num:(0:ℝ) ≤ 1)
    (fun D _ => ZdJ (z x) (hz x) D)
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg ⌊A*x⌋₊ : (0:ℝ) ≤ (⌊A*x⌋₊ : ℝ)),abs_of_pos hAx]
  calc
    _ ≤ ((1*((Zah (Zak J x) ⌊A*x⌋₊).card:ℝ)/⌊A*x⌋₊) *
        ⌊A*x⌋₊)/(A*x):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hnr.le) hAx.le
    _ = _:=by field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def Zct (J:ℕ) (z:Fin (J-1) → ℝ):ℕ → ℝ
  | 0 => 1
  | n+1 => ∑ r:Fin (n+1) → Fin (J-1),
      (∏ i,(z (r i)-1))*Zbr J (n+1) r
noncomputable def ZaK (J:ℕ) (z:Fin (J-1) → ℝ):ℝ:=
  ∑ h ∈ range (J+1),Zct J z h
theorem Zcu {J:ℕ} (hJ:2 ≤ J)
    (z:Fin (J-1) → ℝ) {A:ℝ} (hA:0 < A) :
    Tendsto (fun x => ZaH (largePrimeSet x (x^((1:ℝ)/J)))
      (Zaf J z x) ⌊A*x⌋₊) atTop (𝓝 (ZaK J z)):=by
  have hJ0:0 < J:=by omega
  have hdegree (h:ℕ):Tendsto (fun x => Zaj
      (largePrimeSet x (x^((1:ℝ)/J))) (Zaf J z x) ⌊A*x⌋₊ h)
      atTop (𝓝 (Zct J z h)):=by
    cases h with
    | zero =>
      apply tendsto_const_nhds.congr'
      have hN:=(tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hA)).eventually
        (eventually_ge_atTop 1)
      filter_upwards [hN] with x hx
      change 1 ≤ ⌊A*x⌋₊ at hx
      exact (ZbZ _ _ hx).symm
    | succ n => exact Zfc hJ z hA n
  have ht:=tendsto_finsetSum (range (J+1)) (fun h _ => hdegree h)
  apply ht.congr'
  filter_upwards [Zbs J hJ0 A,
    eventually_gt_atTop (0:ℝ)] with x hcard hx
  rw [Zbj J hx.le] at hcard
  exact (ZbX _ _ _ J hcard).symm
theorem Zfm {J:ℕ} (hJ:2 ≤ J)
    (z:Fin (J-1) → ℝ) (hz : ∀ i,z i ∈ Set.Icc (0:ℝ) 1)
    {A:ℝ} (hA:0 < A) :
    Tendsto (fun x => ZaG (largePrimeSet x (x^((1:ℝ)/J)))
      (Zaf J z x) ⌊A*x⌋₊ * (⌊A*x⌋₊ : ℝ)/(A*x)) atTop
      (𝓝 (ZaK J z)):=by
  have herror:=Zfl (by omega:0 < J) hA
    (Zaf J z) (fun x p => ZeX J z hz x p)
  have hlim:=(Zcu hJ z hA).mul
    ((tendsto_nat_floor_div_atTop (R:=ℝ)).comp (tendsto_id.const_mul_atTop hA))
  have ht:=herror.add hlim
  simp only [zero_add,mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Zbj J hx.le]
  simp only [Function.comp_apply,id_eq]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem Zfn {ι:Type*} [Fintype ι] (P:Finset ℕ)
    (E:ι → Finset ℕ) (hE : ∀ i,E i ⊆ P) (z:ι → ℝ) (n:ℕ) :
    (∏ p ∈ P,if p ∣ n then ∏ i,(if p ∈ E i then z i else 1) else 1) =
      ∏ i,z i^ZaA (E i) n:=by
  classical
  calc
    _ = ∏ p ∈ P,∏ i,if p ∈ E i ∧ p ∣ n then z i else 1:=by
      apply prod_congr rfl
      intro p hp
      by_cases hpn:p ∣ n <;> simp [hpn]
    _ = ∏ i,∏ p ∈ P,if p ∈ E i ∧ p ∣ n then z i else 1:=prod_comm
    _ = _:=by
      apply prod_congr rfl
      intro i hi
      rw [← prod_filter]
      have he:P.filter (fun p => p ∈ E i ∧ p ∣ n) = (E i).filter (fun p => p ∣ n):=by
        ext p
        simp only [mem_filter]
        exact ⟨fun h => h.2,fun h => ⟨hE i h.1,h⟩⟩
      rw [he]
      exact prod_const _
theorem Zfo {x:ℝ} (hx:1 ≤ x) {J:ℕ} (hJ:2 ≤ J)
    (i:Fin (J-1)):primeBin x J (i.val+1) ⊆ largePrimeSet x (x^((1:ℝ)/J)):=by
  intro p hp
  obtain ⟨hprime,hpl,hpu⟩:=(Zat (zero_le_one.trans hx) J (i.val+1) p).mp hp
  have hJr:(0:ℝ) < J:=by exact_mod_cast (show 0 < J by omega)
  have hl:(1:ℝ)/J ≤ ((i.val+1:ℕ):ℝ)/J:=by
    apply div_le_div_of_nonneg_right _ hJr.le
    exact_mod_cast (show 1 ≤ i.val+1 by omega)
  have hu:(((i.val+1:ℕ):ℝ)+1)/J ≤ 1:=by
    apply (div_le_one hJr).mpr
    have hi:=i.isLt
    exact_mod_cast (show i.val+1+1 ≤ J by omega)
  apply mem_filter.mpr
  refine ⟨Nat.mem_primesLE.mpr ⟨?_,hprime⟩,?_⟩
  · apply Nat.le_floor
    exact hpu.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hu)
  · exact (Real.rpow_le_rpow_of_exponent_le hx hl).trans_lt hpl
theorem Zfp {x:ℝ} (hx:1 ≤ x) {J:ℕ} (hJ:2 ≤ J)
    (z:Fin (J-1) → ℝ) (n:ℕ) :
    (∏ p ∈ largePrimeSet x (x^((1:ℝ)/J)),if p ∣ n then Zaf J z x p else 1) =
      ∏ i:Fin (J-1),z i^ZaA (primeBin x J (i.val+1)) n:=
  Zfn _ _ (Zfo hx hJ) z n
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem Zfq {ι:Type*} [Fintype ι] [DecidableEq ι]
    {m:ℕ} (v:Fin m → ℝ) (hv:Function.Injective v) (F:(ι → Fin m) → ℝ) :
    ∃ c:(ι → Fin m) → ℝ,∀ t:ι → Fin m,
      F t = ∑ a:ι → Fin m,c a * ∏ i,v (a i)^(t i).val:=by
  obtain ⟨c,hc⟩:=Zev v hv (fun t => (F t:ℂ))
  refine ⟨fun a => (c a).re,fun t => ?_⟩
  have h:=congrArg Complex.re (hc t)
  simpa only [Complex.ofReal_re,Complex.re_sum,← Complex.ofReal_pow,
    ← Complex.ofReal_prod,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero] using h
noncomputable def ZaD (J:ℕ) (z:Fin (J-1) → ℝ) (A x:ℝ):ℝ:=
  (∑ n ∈ Ioc 0 ⌊A*x⌋₊,∏ i,z i^(Zab J x n i).val)/(A*x)
theorem Zfr {J:ℕ} (r:BinCountState J)
    (c:BinCountState J → ℝ)
    (hc : ∀ t:BinCountState J,(if t = r then (1:ℝ) else 0) =
      ∑ a:BinCountState J,c a * ∏ i,Zav (a i)^(t i).val)
    (A x:ℝ) :
    Zad J A x r = ∑ a:BinCountState J,
      c a*ZaD J (fun i => Zav (a i)) A x:=by
  classical
  have he:(((Ioc 0 ⌊A*x⌋₊).filter (fun n => Zab J x n = r)).card:ℝ) =
      ∑ n ∈ Ioc 0 ⌊A*x⌋₊,if Zab J x n = r then (1:ℝ) else 0:=by
    rw [← sum_filter]
    simp
  unfold Zad ZaD
  rw [he]
  simp_rw [hc]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro a ha
  rw [← mul_sum]
  ring
theorem Zfs (J:ℕ) (A x:ℝ) :
    (∑ r:BinCountState J,Zad J A x r) = (⌊A*x⌋₊ : ℝ)/(A*x):=by
  classical
  have he:=Zbg (Ioc 0 ⌊A*x⌋₊) (Zab J x) (fun _ => (1:ℝ))
  simp only [mul_one,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,Nat.sub_zero] at he
  simp only [Zad,← sum_div,← he]
theorem Zft (J:ℕ) (L:BinCountState J → ℝ)
    (hL : ∀ A:ℝ,0 < A → ∀ a:BinCountState J,
      Tendsto (fun x => ZaD J (fun i => Zav (a i)) A x)
        atTop (𝓝 (L a))) :
    ∃ ν:BinCountState J → ℝ,
      (∀ r,0 ≤ ν r) ∧ (∑ r,ν r = 1) ∧
      (∀ A:ℝ,0 < A → ∀ r,Tendsto (fun x => Zad J A x r) atTop (𝓝 (ν r))):=by
  classical
  have hc (r:BinCountState J) : ∃ c:BinCountState J → ℝ,
      ∀ t:BinCountState J,(if t = r then (1:ℝ) else 0) =
        ∑ a:BinCountState J,c a * ∏ i,Zav (a i)^(t i).val:=
    Zfq (@Zav (J+1)) (Zet _)
      (fun t => if t = r then 1 else 0)
  choose c hc using hc
  let ν (r:BinCountState J):ℝ:=∑ a,c r a*L a
  have hν (A:ℝ) (hA:0 < A) (r:BinCountState J) :
      Tendsto (fun x => Zad J A x r) atTop (𝓝 (ν r)):=by
    have ht:=tendsto_finsetSum univ (fun a _ => (hL A hA a).const_mul (c r a))
    convert ht using 1
    funext x
    exact Zfr r (c r) (hc r) A x
  refine ⟨ν,?_,?_,hν⟩
  · intro r
    apply ge_of_tendsto (hν 1 zero_lt_one r)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (by simpa using hx.le)
  · have hsum:=tendsto_finsetSum univ (fun r _ => hν 1 zero_lt_one r)
    have hfloor:=tendsto_nat_floor_div_atTop (R:=ℝ)
    simp only [Zfs,one_mul] at hsum
    exact tendsto_nhds_unique hsum hfloor
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem Zfu {J k:ℕ} {x:ℝ} (hJ:0 < J)
    (hk:0 < k) (hkJ:k < J) (hx:1 ≤ x) :
    primeBin x J k ⊆ Zak J x:=by
  intro p hp
  obtain ⟨hpp,hlo,hhi⟩:=(Zat (by linarith) J k p).mp hp
  have hJr:(0:ℝ) < J:=by exact_mod_cast hJ
  have hl:x^((1:ℝ)/J) ≤ x^((k:ℝ)/J):=
    Real.rpow_le_rpow_of_exponent_le hx
      (div_le_div_of_nonneg_right (by exact_mod_cast hk) hJr.le)
  have hu:x^(((k:ℝ)+1)/J) ≤ x:=by
    have he:((k:ℝ)+1)/J ≤ 1:=(div_le_one hJr).mpr (by exact_mod_cast hkJ)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx he
  exact mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨(Nat.floor_lt (Real.rpow_nonneg (by linarith) _)).mpr (hl.trans_lt hlo),
      (Nat.le_floor_iff (by linarith:0 ≤ x)).mpr (hhi.trans hu)⟩,hpp⟩
noncomputable def ZaL (J:ℕ) (x:ℝ) (n:ℕ):BinCountState J:=
  fun i => ⟨min (ZaA (primeBin x J (i.val+1)) n) J,
    (min_le_right _ _).trans_lt (Nat.lt_succ_self J)⟩
theorem Zfv {J n:ℕ} {x:ℝ} (hJ:0 < J)
    (hx:1 ≤ x) (hn:n ≠ 0)
    (hsq : ∀ p ∈ Zak J x,¬p^2 ∣ n) :
    Zab J x n = ZaL J x n:=by
  funext i
  apply Fin.ext
  change min (binCount (primeBin x J (i.val+1)) n) J = _
  have hs : ∀ p ∈ primeBin x J (i.val+1),¬p^2 ∣ n:=by
    intro p hp
    exact hsq p (Zfu hJ (by omega) (by have:=i.isLt; omega) hx hp)
  rw [Zfg _
    (fun p hp => ((Zat (by linarith) _ _ _).mp hp).1) hn hs]
  rfl
theorem Zfw {G:Type*} [DecidableEq G] (S B:Finset ℕ)
    (u v:ℕ → G) (r:G) (heq : ∀ n ∈ S,n ∉ B → u n = v n) :
    |(((S.filter (fun n => u n = r)).card:ℝ) -
      ((S.filter (fun n => v n = r)).card:ℝ))| ≤ (B.card:ℝ):=by
  classical
  have hc (f:ℕ → G):((S.filter (fun n => f n = r)).card:ℝ) =
      ∑ n ∈ S,if f n = r then (1:ℝ) else 0:=by simp
  rw [hc u,hc v,← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ S,|(if u n = r then (1:ℝ) else 0) -
        (if v n = r then 1 else 0)|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ S,if n ∈ B then (1:ℝ) else 0:=by
      apply sum_le_sum
      intro n hn
      by_cases hB:n ∈ B
      · simp only [hB,ite_true]
        split_ifs <;> norm_num
      · rw [heq n hn hB]
        simp [hB]
    _ = ((S ∩ B).card:ℝ):=by simp
    _ ≤ _:=by exact_mod_cast card_le_card inter_subset_right
noncomputable def Zbk (J:ℕ) (A x:ℝ) (r:BinCountState J):ℝ:=
  (((Ioc 0 ⌊A*x⌋₊).filter (fun n => ZaL J x n = r)).card:ℝ)/(A*x)
theorem Zfx {J:ℕ} (hJ:0 < J)
    {A:ℝ} (hA:0 < A) (r:BinCountState J) :
    Tendsto (fun x:ℝ => Zad J A x r - Zbk J A x r)
      atTop (𝓝 0):=by
  classical
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (Zfh hJ hA)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hden:0 < A*x:=mul_pos hA (by linarith)
  have hc:=Zfw (Ioc 0 ⌊A*x⌋₊)
    (ZaJ (Zak J x) ⌊A*x⌋₊)
    (Zab J x) (ZaL J x) r (by
      intro n hn hnot
      apply Zfv hJ hx (by have:=(mem_Ioc.mp hn).1; omega)
      intro p hp hd
      exact hnot (mem_filter.mpr ⟨hn,⟨p,hp,hd⟩⟩))
  simp only [Zad,Zbk,← sub_div,Real.norm_eq_abs,
    abs_div,abs_of_pos hden]
  exact div_le_div_of_nonneg_right hc hden.le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem Zfy (E:Finset ℕ) (hE : ∀ p ∈ E,p.Prime)
    {n:ℕ} (hn:n ≠ 0):ZaA E n ≤ binCount E n:=by
  classical
  have he:ZaA E n = ∑ p ∈ E,if p ∣ n then 1 else 0:=by
    simp [ZaA]
  rw [he,binCount]
  apply sum_le_sum
  intro p hp
  split_ifs with hpn
  · exact (hE p hp).factorization_pos_of_dvd hn hpn
  · exact Nat.zero_le _
theorem Zfz {J:ℕ} (hJ:0 < J) (A:ℝ) :
    ∀ᶠ x:ℝ in atTop,∀ n:ℕ,1 ≤ n → (n:ℝ) ≤ A*x →
      ∀ i:Fin (J-1),(ZaL J x n i).val =
        ZaA (primeBin x J (i.val+1)) n:=by
  filter_upwards [Zce J hJ A,eventually_ge_atTop (0:ℝ)] with x hx hx0 n hn hnx i
  apply min_eq_left
  exact (Zfy _
    (fun p hp => ((Zat hx0 _ _ _).mp hp).1) (by omega)).trans
    (hx _ (by omega) n hn hnx)
noncomputable def ZaW (J:ℕ) (z:Fin (J-1) → ℝ) (A x:ℝ):ℝ:=
  (∑ n ∈ Ioc 0 ⌊A*x⌋₊,∏ i,z i^(ZaL J x n i).val)/(A*x)
theorem Zcv (J:ℕ) (z:Fin (J-1) → ℝ) (A x:ℝ) :
    ZaD J z A x =
      ∑ r:BinCountState J,Zad J A x r * ∏ i,z i^(r i).val:=by
  rw [ZaD,Zbg (Ioc 0 ⌊A*x⌋₊) (Zab J x)
    (fun r:BinCountState J => ∏ i,z i^(r i).val)]
  simp only [sum_div,Zad]
  apply sum_congr rfl
  intros
  ring
theorem ZfA (J:ℕ) (z:Fin (J-1) → ℝ) (A x:ℝ) :
    ZaW J z A x =
      ∑ r:BinCountState J,Zbk J A x r * ∏ i,z i^(r i).val:=by
  rw [ZaW,Zbg (Ioc 0 ⌊A*x⌋₊) (ZaL J x)
    (fun r:BinCountState J => ∏ i,z i^(r i).val)]
  simp only [sum_div,Zbk]
  apply sum_congr rfl
  intros
  ring
theorem ZfB {J:ℕ} (hJ:0 < J)
    (z:Fin (J-1) → ℝ) {A:ℝ} (hA:0 < A) :
    Tendsto (fun x => ZaD J z A x - ZaW J z A x)
      atTop (𝓝 0):=by
  have ht:=tendsto_finsetSum univ (fun r _ =>
    (Zfx hJ hA r).mul_const (∏ i,z i^(r i).val))
  simpa only [Zcv,ZfA,
    ← sum_sub_distrib,← sub_mul,zero_mul,sum_const_zero] using ht
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ZfC {J:ℕ} (hJ:2 ≤ J)
    (z:Fin (J-1) → ℝ) (hz : ∀ i,z i ∈ Set.Icc (0:ℝ) 1)
    {A:ℝ} (hA:0 < A) :
    Tendsto (fun x => ZaW J z A x) atTop (𝓝 (ZaK J z)):=by
  apply (Zfm hJ z hz hA).congr'
  have hN:=(tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hA)).eventually
    (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop (1:ℝ),Zfz (by omega:0 < J) A,hN] with x hx hv hn
  change 1 ≤ ⌊A*x⌋₊ at hn
  have hn0:(⌊A*x⌋₊ : ℝ) ≠ 0:=by exact_mod_cast (Nat.ne_of_gt hn)
  unfold ZaW ZaG
  have he:(∑ n ∈ Ioc 0 ⌊A*x⌋₊,
      ∏ p ∈ largePrimeSet x (x^((1:ℝ)/J)),if p ∣ n then Zaf J z x p else 1) =
      ∑ n ∈ Ioc 0 ⌊A*x⌋₊,∏ i,z i^(ZaL J x n i).val:=by
    apply sum_congr rfl
    intro n hmem
    rw [Zfp hx hJ]
    apply prod_congr rfl
    intro i hi
    rw [hv n (mem_Ioc.mp hmem).1
      ((Nat.le_floor_iff (mul_nonneg hA.le (zero_le_one.trans hx))).mp (mem_Ioc.mp hmem).2) i]
  rw [he]
  field_simp
theorem Zcw {J:ℕ} (hJ:2 ≤ J)
    (z:Fin (J-1) → ℝ) (hz : ∀ i,z i ∈ Set.Icc (0:ℝ) 1)
    {A:ℝ} (hA:0 < A) :
    Tendsto (fun x => ZaD J z A x) atTop (𝓝 (ZaK J z)):=by
  have ht:=(ZfB (by omega:0 < J) z hA).add
    (ZfC hJ z hz hA)
  simpa only [sub_add_cancel,zero_add] using ht
theorem ZfD (J:ℕ) (hJ:2 ≤ J) :
    ∃ ν:BinCountState J → ℝ,
      (∀ r,0 ≤ ν r) ∧ (∑ r,ν r = 1) ∧
      (∀ A:ℝ,0 < A → ∀ r,
        Tendsto (fun x => Zad J A x r) atTop (𝓝 (ν r))):=by
  apply Zft J
    (fun a => ZaK J (fun i => Zav (a i)))
  intro A hA a
  exact Zcw hJ _ (fun i => Zes (a i)) hA
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def Zai (J k:ℕ) (i:Fin (J-1)):ℝ:=
  if k ≤ i.val+1 then 0 else 1
theorem ZfE (J k:ℕ) (i:Fin (J-1)) :
    Zai J k i ∈ Set.Icc (0:ℝ) 1:=by
  unfold Zai
  split_ifs <;> norm_num
theorem ZfF (J k:ℕ) (r:BinCountState J) :
    (∏ i,Zai J k i^(r i).val) =
      if ∀ i:Fin (J-1),k ≤ i.val+1 → r i = 0 then 1 else 0:=by
  classical
  by_cases hr : ∀ i:Fin (J-1),k ≤ i.val+1 → r i = 0
  · rw [if_pos hr]
    apply prod_eq_one
    intro i _
    unfold Zai
    split_ifs with hi
    · rw [hr i hi]
      simp
    · simp
  · rw [if_neg hr]
    push Not at hr
    obtain ⟨i,hi,hri⟩:=hr
    apply prod_eq_zero (mem_univ i)
    have hval:(r i).val ≠ 0:=by
      intro he
      apply hri
      exact Fin.ext he
    simp [Zai,hi,hval]
theorem ZfG {J:ℕ} (hJ:2 ≤ J)
    (ν:BinCountState J → ℝ)
    (hν : ∀ r,Tendsto (fun x => Zad J 1 x r) atTop (𝓝 (ν r)))
    (k:ℕ) :
    (∑ r with ∀ i:Fin (J-1),k ≤ i.val+1 → r i = 0,ν r) =
      ZaK J (Zai J k):=by
  classical
  have ht:=tendsto_finsetSum univ (fun r _ =>
    (hν r).mul_const (∏ i,Zai J k i^(r i).val))
  have hg:=Zcw hJ (Zai J k)
    (ZfE J k) zero_lt_one
  rw [show (fun x => ZaD J (Zai J k) 1 x) =
      (fun x => ∑ r:BinCountState J,
        Zad J 1 x r * ∏ i,Zai J k i^(r i).val) by
    funext x; exact Zcv _ _ _ _] at hg
  have he:=tendsto_nhds_unique ht hg
  rw [← he]
  simp only [ZfF,mul_ite,mul_one,mul_zero]
  exact sum_filter _ _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZfH (P:Finset ℕ) (z w:ℕ → ℝ)
    (hz : ∀ p ∈ P,z p = w p) (N h:ℕ) :
    Zaj P z N h = Zaj P w N h:=by
  classical
  unfold Zaj
  apply sum_congr rfl
  intro D hD
  have hsub:=(mem_powersetCard.mp hD).1
  congr 1
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [hz p (hsub hp)]
theorem ZfI (P Q:Finset ℕ) (hQP:Q ⊆ P) (z:ℕ → ℝ)
    (hz : ∀ p ∈ P,p ∉ Q → z p = 1) (N h:ℕ) :
    Zaj P z N h = Zaj Q z N h:=by
  classical
  unfold Zaj
  have hsub:Q.powersetCard h ⊆ P.powersetCard h:=by
    intro D hD
    obtain ⟨hDQ,hDh⟩:=mem_powersetCard.mp hD
    exact mem_powersetCard.mpr ⟨hDQ.trans hQP,hDh⟩
  symm
  apply sum_subset hsub
  intro D hDP hDQ
  obtain ⟨hDP,hDh⟩:=mem_powersetCard.mp hDP
  have hnsub : ¬D ⊆ Q:=fun hsub => hDQ (mem_powersetCard.mpr ⟨hsub,hDh⟩)
  obtain ⟨p,hp,hpQ⟩:=not_subset.mp hnsub
  have he : ∏ q ∈ D,(z q-1) = 0:=
    prod_eq_zero hp (by rw [hz p (hDP hp) hpQ]; ring)
  simp [he]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem Zcx {J k:ℕ} (hJ:2 ≤ J) {x:ℝ} (hx:1 ≤ x)
    {p:ℕ} (hp:p ∈ largePrimeSet x (x^((1:ℝ)/J))) :
    Zaf J (Zai J k) x p =
      if x^((k:ℝ)/J) < p then 0 else 1:=by
  classical
  obtain ⟨i,hi,huniq⟩:=Zcs hx hJ hp
  have hw:Zaf J (Zai J k) x p = Zai J k i:=by
    unfold Zaf
    rw [prod_eq_single i]
    · simp [hi]
    · intro j _ hji
      have hj:p ∉ primeBin x J (j.val+1):=fun hj => hji (huniq j hj)
      simp [hj]
    · simp
  rw [hw,Zai]
  obtain ⟨_,hpl,hpu⟩:=(Zat (zero_le_one.trans hx) J (i.val+1) p).mp hi
  have hJr:(0:ℝ) < J:=by exact_mod_cast (show 0 < J by omega)
  have he:k ≤ i.val+1 ↔ x^((k:ℝ)/J) < p:=by
    constructor
    · intro hki
      have hh:(k:ℝ)/J ≤ (i.val+1:ℕ)/J:=
        div_le_div_of_nonneg_right (by exact_mod_cast hki) hJr.le
      exact (Real.rpow_le_rpow_of_exponent_le hx hh).trans_lt hpl
    · intro hkp
      by_contra hk
      have hh:(((i.val+1:ℕ):ℝ)+1)/J ≤ (k:ℝ)/J:=by
        apply div_le_div_of_nonneg_right _ hJr.le
        exact_mod_cast (show i.val+1+1 ≤ k by omega)
      exact (not_lt_of_ge (hpu.trans (Real.rpow_le_rpow_of_exponent_le hx hh))) hkp
  simp only [he]
theorem ZfJ {J k:ℕ} (_hJ:0 < J) (hk:0 < k)
    {x:ℝ} (hx:1 ≤ x) :
    largePrimeSet x (x^((k:ℝ)/J)) ⊆ largePrimeSet x (x^((1:ℝ)/J)):=by
  have hr:(1:ℝ)/J ≤ (k:ℝ)/J:=by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg J)
    exact_mod_cast hk
  intro p hp
  obtain ⟨hp,hpc⟩:=mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,(Real.rpow_le_rpow_of_exponent_le hx hr).trans_lt hpc⟩
theorem ZfK {J k:ℕ} (hJ:2 ≤ J) (hk:0 < k) {x:ℝ} (hx:1 ≤ x)
    (N h:ℕ) :
    Zaj (largePrimeSet x (x^((1:ℝ)/J)))
      (Zaf J (Zai J k) x) N h =
    Zaj (largePrimeSet x (x^((k:ℝ)/J))) (fun _ => 0) N h:=by
  have hsub:=ZfJ (by omega:0 < J) hk hx
  rw [ZfI _ _ hsub]
  · apply ZfH
    intro p hp
    rw [Zcx hJ hx (hsub hp)]
    exact if_pos (mem_filter.mp hp).2
  · intro p hp hpQ
    rw [Zcx hJ hx hp]
    apply if_neg
    intro hpc
    exact hpQ (mem_filter.mpr ⟨(mem_filter.mp hp).1,hpc⟩)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Erdos970.NumberTheoryLean
open scoped Topology
theorem ZfL {J k:ℕ} (hJ:2 ≤ J) (hk:0 < k) (hkJ:k < J) :
    ZaK J (Zai J k) = Dickman.rho (1/((k:ℝ)/J)):=by
  have hJr:(0:ℝ) < J:=by exact_mod_cast (show 0 < J by omega)
  have hkr:(0:ℝ) < k:=by exact_mod_cast hk
  have hc:0 < (k:ℝ)/J:=div_pos hkr hJr
  have hc1:(k:ℝ)/J < 1:=(div_lt_one hJr).mpr (by exact_mod_cast hkJ)
  have hd (h:ℕ):Tendsto (fun x =>
      Zaj (largePrimeSet x (x^((1:ℝ)/J)))
        (Zaf J (Zai J k) x) ⌊x⌋₊ h)
      atTop (𝓝 ((-1:ℝ)^h*Zal h ((k:ℝ)/J))):=by
    cases h with
    | zero =>
      simp only [pow_zero,logarithmicSimplex_zero,mul_one]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      exact (ZbZ _ _ (Nat.floor_pos.mpr hx)).symm
    | succ n =>
      apply (primeAvoidanceDegree_tendsto hc hc1 n).congr'
      filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      exact (ZfK hJ hk hx ⌊x⌋₊ (n+1)).symm
  have ht:=tendsto_finsetSum (range (J+1)) (fun h _ => hd h)
  have hm:Tendsto (fun x => ZaH (largePrimeSet x (x^((1:ℝ)/J)))
      (Zaf J (Zai J k) x) ⌊x⌋₊)
      atTop (𝓝 (Zar J ((k:ℝ)/J))):=by
    apply ht.congr'
    filter_upwards [Zbs J (by omega:0 < J) 1,
      eventually_ge_atTop (1:ℝ)] with x hcard hx
    rw [one_mul,Zbj J (zero_le_one.trans hx)] at hcard
    exact (ZbX _ _ _ J hcard).symm
  have hp:=Zcu hJ (Zai J k) zero_lt_one
  simp only [one_mul] at hp
  rw [tendsto_nhds_unique hp hm]
  apply logarithmicAvoidance_eq_dickman J hc
  rw [one_div_div]
  apply (div_le_iff₀ hkr).mpr
  have hk1:(1:ℝ) ≤ k:=by exact_mod_cast hk
  nlinarith [hJr.le]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZfM:PublishedInputs.FiniteBinDistributionInput:=by
  intro J hJ
  obtain ⟨ν,hν0,hν1,hνlim⟩:=ZfD J hJ
  refine ⟨ν,hν0,hν1,hνlim,?_⟩
  intro k hk hkJ
  rw [ZfG hJ ν (hνlim 1 zero_lt_one) k,
    ZfL hJ hk hkJ]
  have hc:0 < (k:ℝ)/J:=div_pos (by exact_mod_cast hk)
    (by exact_mod_cast (show 0 < J by omega))
  simp only [dickmanCDF,not_le.mpr hc,ite_false]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem ZfN
    (hcorrel : ∀ (J:ℕ),0 < J → ∀ z w:Fin (J-1) → ℂ,
      (∀ i,‖z i‖ = 1) → (∀ i,‖w i‖ = 1) → ∀ μ:ℂ,‖μ‖ ≤ 1 →
      (∀ A:ℝ,0 < A → Tendsto (ZaI J w μ A) atTop (𝓝 0)) →
      Tendsto (ZaP J (fun i:Fin (J-1) => i.val+1) z J w μ)
        atTop (𝓝 0))
    {J:ℕ} (hJ:0 < J) (ν:BinCountState J → ℝ)
    (hν : ∀ r,0 ≤ ν r) (hνone : ∑ r,ν r = 1)
    (hνmean : ∀ A:ℝ,0 < A → ∀ r,
      Tendsto (fun x:ℝ => Zad J A x r) atTop (𝓝 (ν r)))
    (χ ψ:AddChar (BinCountState J) ℂ) :
    Tendsto (fun N:ℕ => (∑ n ∈ range N,
      binLabel (fun i:Fin (J-1) => primeBin (N:ℝ) J (i.val+1)) (Zaq χ) n *
      binLabel (fun i:Fin (J-1) => primeBin (N:ℝ) J (i.val+1)) (Zaq ψ) (n+1))/(N:ℂ))
      atTop (𝓝 ((∑ r,(ν r:ℂ)*χ r)*(∑ r,(ν r:ℂ)*ψ r))):=by
  let μ:=Zau ν (Zaq ψ)
  have hμ : ‖μ‖ ≤ 1:=ZeB ν hν hνone _ (Zbh ψ)
  have hcenter (A:ℝ) (hA:0 < A):=ZeC hJ ν hνmean (Zaq ψ) hA
  have hcor:=hcorrel J hJ
    (fun i => star (Zaq χ i)) (Zaq ψ)
    (fun i => by simpa only [norm_star] using Zbh χ i)
    (Zbh ψ) μ hμ hcenter
  have hfirst:=ZeF hJ ν hνmean (Zaq χ) (Zbh χ)
  have hh:=hcor.add (hfirst.mul_const μ)
  convert hh using 1
  · funext N
    simp only [ZaP,Zbq,ZeG]
    rw [div_mul_eq_mul_div,sum_mul,← add_div,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro n _
    ring
  · simp only [zero_add,μ,ZeD]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem ZfO
    (hcorrel : ∀ (J:ℕ),0 < J → ∀ z w:Fin (J-1) → ℂ,
      (∀ i,‖z i‖ = 1) → (∀ i,‖w i‖ = 1) → ∀ μ:ℂ,‖μ‖ ≤ 1 →
      (∀ A:ℝ,0 < A → Tendsto (ZaI J w μ A) atTop (𝓝 0)) →
      Tendsto (ZaP J (fun i:Fin (J-1) => i.val+1) z J w μ)
        atTop (𝓝 0))
    {J:ℕ} (hJ:0 < J) (ν:BinCountState J → ℝ)
    (hν : ∀ r,0 ≤ ν r) (hνone : ∑ r,ν r = 1)
    (hνmean : ∀ A:ℝ,0 < A → ∀ r,
      Tendsto (fun x:ℝ => Zad J A x r) atTop (𝓝 (ν r)))
    (χ ψ:AddChar (BinCountState J) ℂ) :
    Tendsto (fun N:ℕ => (∑ n ∈ range N,
      χ (Zab J (N:ℝ) n)*ψ (Zab J (N:ℝ) (n+1)))/(N:ℂ))
      atTop (𝓝 ((∑ r,(ν r:ℂ)*χ r)*(∑ r,(ν r:ℂ)*ψ r))):=by
  have hl:=ZfN hcorrel hJ ν hν hνone hνmean χ ψ
  have hsmall:=tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℂ) (1:ℂ)
  have hfull:=hl.add hsmall
  rw [add_zero] at hfull
  apply hfull.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Zch hJ 2),
    eventually_gt_atTop 0] with N hcounts hN
  have hp (n:ℕ) (hn:n ∈ range N) :
      χ (Zab J (N:ℝ) n)*ψ (Zab J (N:ℝ) (n+1)) =
      binLabel (fun i:Fin (J-1) => primeBin (N:ℝ) J (i.val+1)) (Zaq χ) n *
        binLabel (fun i:Fin (J-1) => primeBin (N:ℝ) J (i.val+1)) (Zaq ψ) (n+1)+
      (if n = 0 then (1:ℂ) else 0):=by
    have hnN:=mem_range.mp hn
    by_cases hn0:n = 0
    · subst n
      simp [Zcm,Zcn]
    · have hle:(n:ℝ) ≤ 2*(N:ℝ):=by exact_mod_cast (by omega:n ≤ 2*N)
      have hle' : (n+1:ℕ) ≤ 2*N:=by have:=mem_range.mp hn; omega
      rw [Zck χ hn0 (hcounts n (by omega) hle),
        Zck ψ (by omega) (hcounts (n+1) (by omega) (by exact_mod_cast hle')),
        if_neg hn0,add_zero]
  have he:=sum_congr rfl hp
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_range.mpr hN)] at he
  rw [he,add_div]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem ZfP
    (hcorrel : ∀ (J:ℕ),0 < J → ∀ z w:Fin (J-1) → ℂ,
      (∀ i,‖z i‖ = 1) → (∀ i,‖w i‖ = 1) → ∀ μ:ℂ,‖μ‖ ≤ 1 →
      (∀ A:ℝ,0 < A → Tendsto (ZaI J w μ A) atTop (𝓝 0)) →
      Tendsto (ZaP J (fun i:Fin (J-1) => i.val+1) z J w μ)
        atTop (𝓝 0))
    {J:ℕ} (hJ:0 < J) (ν:BinCountState J → ℝ)
    (hν : ∀ r,0 ≤ ν r) (hνone : ∑ r,ν r = 1)
    (hνmean : ∀ A:ℝ,0 < A → ∀ r,
      Tendsto (fun x:ℝ => Zad J A x r) atTop (𝓝 (ν r)))
    (P Q:BinCountState J → Prop) :
    Tendsto (fun N:ℕ => (∑ n ∈ range N,
      if P (Zab J (N:ℝ) n) ∧ Q (Zab J (N:ℝ) (n+1))
        then (1:ℂ) else 0)/(N:ℂ)) atTop
      (𝓝 (((∑ r with P r,ν r:ℝ):ℂ)*((∑ r with Q r,ν r:ℝ):ℂ))):=by
  have hc (χ ψ:AddChar (BinCountState J) ℂ):=
    ZfO hcorrel hJ ν hν hνone hνmean χ ψ
  have he:=Zel (G:=BinCountState J) (H:=BinCountState J)
    (fun N => range N) (fun N => 1/(N:ℂ))
    (fun N n => Zab J (N:ℝ) n)
    (fun N n => Zab J (N:ℝ) (n+1))
    (fun r => (ν r:ℂ)) (fun r => (ν r:ℂ))
    (fun χ ψ => by simpa only [one_div_mul_eq_div] using hc χ ψ) P Q
  simpa only [one_div_mul_eq_div,Complex.ofReal_sum] using he
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem ZfQ
    (hcorrel : ∀ (J:ℕ),0 < J → ∀ z w:Fin (J-1) → ℂ,
      (∀ i,‖z i‖ = 1) → (∀ i,‖w i‖ = 1) → ∀ μ:ℂ,‖μ‖ ≤ 1 →
      (∀ A:ℝ,0 < A → Tendsto (ZaI J w μ A) atTop (𝓝 0)) →
      Tendsto (ZaP J (fun i:Fin (J-1) => i.val+1) z J w μ)
        atTop (𝓝 0))
    (hBill:FiniteBinDistributionInput)
    {J k l:ℕ} (hJ:2 ≤ J) (hk:0 < k) (hkj:k < J) (hl:0 < l) (hlj:l < J) :
    Tendsto (fixedDensity ((k:ℝ)/J) ((l:ℝ)/J)) atTop
      (𝓝 (dickmanCDF ((k:ℝ)/J)*dickmanCDF ((l:ℝ)/J))):=by
  obtain ⟨ν,hν,hνone,hνmean,hCDF⟩:=hBill J hJ
  have hh:=ZfP hcorrel
    (by omega:0 < J) ν hν hνone hνmean (Zaw J k) (Zaw J l)
  have hkCDF:(∑ r with Zaw J k r,ν r) = dickmanCDF ((k:ℝ)/J):=by
    unfold Zaw
    convert hCDF k hk hkj using 1
    congr 3
  have hlCDF:(∑ r with Zaw J l r,ν r) = dickmanCDF ((l:ℝ)/J):=by
    unfold Zaw
    convert hCDF l hl hlj using 1
    congr 3
  rw [hkCDF,hlCDF] at hh
  have hjoint:Tendsto (fun N:ℕ => (∑ n ∈ range N,
      if Zas ((k:ℝ)/J) ((l:ℝ)/J) N n then (1:ℂ) else 0)/(N:ℂ)) atTop
      (𝓝 (((dickmanCDF ((k:ℝ)/J):ℝ):ℂ)*(dickmanCDF ((l:ℝ)/J):ℂ))):=by
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    congr 1
    apply sum_congr rfl
    intro n hn
    simp only [ZeV (by omega:0 < J) hk hkj hl hlj hN (mem_range.mp hn)]
  have he:=ZeJ (fun N => Zas ((k:ℝ)/J) ((l:ℝ)/J) N) hjoint
  have hr:=(Complex.continuous_re.tendsto _).comp he
  change Tendsto (fun N => (Zac (Zas ((k:ℝ)/J) ((l:ℝ)/J) N) N:ℝ)/N)
    atTop (𝓝 (dickmanCDF ((k:ℝ)/J)*dickmanCDF ((l:ℝ)/J)))
  simpa only [Function.comp_def,← Complex.ofReal_natCast,← Complex.ofReal_div,
    ← Complex.ofReal_mul,Complex.ofReal_re] using hr
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem ZfR
    (hcorrel : ∀ (J:ℕ),0 < J → ∀ z w:Fin (J-1) → ℂ,
      (∀ i,‖z i‖ = 1) → (∀ i,‖w i‖ = 1) → ∀ μ:ℂ,‖μ‖ ≤ 1 →
      (∀ A:ℝ,0 < A → Tendsto (ZaI J w μ A) atTop (𝓝 0)) →
      Tendsto (ZaP J (fun i:Fin (J-1) => i.val+1) z J w μ)
        atTop (𝓝 0))
    (hBill:PublishedInputs.FiniteBinDistributionInput):RationalFixedScaleLaw:=by
  intro c d hc hc1 hd hd1
  obtain ⟨J,k,l,hJ,hk,hkj,hl,hlj,hce,hde⟩:=ZeW hc hc1 hd hd1
  rw [hce,hde]
  exact ZfQ hcorrel hBill hJ hk hkj hl hlj
end JointDickman
end OAI

open OAI.JointDickman Filter Topology
theorem OMA.solution:OMA.R_erdos_928_R1.H2:=by
  intro corr
  have hfixed:RationalFixedScaleLaw:=
    ZfR corr ZfM
  have h:=ZeU hfixed
  refine ⟨dickmanCDF,ZaS,ZeA,ZcY,
    ZcZ le_rfl,?_⟩
  intro a b ha ha1 hb hb1
  have hlim:=(h a b ha ha1 hb hb1).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  simp only [dickmanCDF,not_le.mpr ha,not_le.mpr hb,if_false]
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  let P:=movingEvent a b
  let:DecidablePred P:=Classical.decPred P
  let S:=(Finset.Icc 2 N).filter P
  have hs:(Finset.Icc 1 N).filter (fun n:ℕ =>
      ((n.primeFactors.sup id:ℕ):ℝ) ≤ (n:ℝ)^a ∧
      (((n+1).primeFactors.sup id:ℕ):ℝ) ≤ (n:ℝ)^b) = S:=by
    ext n
    simp only [S,Finset.mem_filter,Finset.mem_Icc,P,movingEvent,OMA.S_erdos_928.P]
    rcases (show n = 1 ∨ n = 0 ∨ 2 ≤ n by omega) with rfl | rfl | hn
    · norm_num [Nat.prime_two.primeFactors]
    · simp
    · simp [show 1 ≤ n by omega,hn]
  simp only [Function.comp_apply,realDensity,Nat.floor_natCast,hs]
  rfl
